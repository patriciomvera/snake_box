import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x8206066810e0281bb4d3f1c086f18242080816202735783a381fe04180982900a3ce883a0028b39fe040809421f3588168356c167356416635620242e14722808c27f247a0221c7c71c1c6c15b0e7c14f05283910e28389051425e097430c0bfc2f90be0259085020808001ff04f0139 else (if page < 2 then 0x2974a65233c58e1644593163d48a82f20a080b43860e1431a0c643184ea13a74e9829650f143b08913a24e7d39e05c810003f93ac4ea80fb4e8d3a14e760a8827a093820e068816e04580a8bb346552864afd1914a04b81404cb70454cb7540212272de100c450e06739a89308272091 else 0x62513564d5d35f84360c182960324b256bf84320c0822603156dd5b948f1248491d24c56b165e457d16556120e882fa0a2826208781b604980bd01e406d029543101c40ad50e407502c543d028542d64240a950d596cf583d5cf62527549b5964e50395542e831cb8d2e64b8953f4b8a)) else (if page < 4 then 0x7b553b84efd3b64ef93bd4ed53bc4eed3ba71f137c4df93834dfd3844e21c697749c5b786dc60772de5d718ddcf7865201483d20748112034475132449111e4481a43691dd9975f5d1e64b5d7f62fd8be75e9d77685c0017061c4b648dbec62d1be762c5be56f917e96d717e665c5913 else (if page < 5 then 0x4d25ecc4e596de5b696c05aed67859ad65f594d64658455d056ed5ad5671588551149e50c92cf4a390313d90e9635bcd2929a4938237873e199c5990ef431e05d01027afdea17a91e6e7e39e207899e297e0dfc87771f1671ddc717d49bd67c3df7b6959a5b7c194d5534199561d5873 else 0x1274498125c4951250492123c48e122c488121c46d11b04671198465116845911544531148451113c44a111043b10e843710d443410cc42f132442712e0425128c49a11bc45c107843c1050413104040d103040a10144160f903e10f604cb13203ce12dc3cc1288499124046e0f14415))) else (if page < 9 then (if page < 7 then 0x47cd1e647491c946fd10f442d0fc43710d13facfe73f78fd73ee8fac3e8c6103e14f743c74f181828f0a3bb0ee018105fc17e85f717d8cdb334c6452cf8b2f2c4cb061798afc2b34ab928289c72644857214c5cb210c5c720805c6205c7ed1ee475f131c4be12d84b512c44a1128049e else (if page < 8 then 0x1fa07e61f947e41f687d81f587d51f507c71f107c11f007bf1ed07b01ebc7a71e987a21e7c79e1e747952150790211482b1e308211e2c7cb1dec7781dd87751da87591d556e0198968c196968819654c352fc64a52e14b2520947f191147751c06425158640503463d500463b4f94638 else 0x2a48a912a34a8b2a28a892a14a832d00b3029e8b0729e0ace29c4a0427cc9de27749da27509d327409c627149c226fc9ab26949a4267099a2650990263c98b262498825f897625c896627dc96e252494224f893d214884020fc82920a0825207c81e207081b2064815205081120247eb)) else (if page < 11 then (if page < 10 then 0x4f98caf479d10c44110fe43750ba3fa0fd83eb4fa4320cf863dd4f1a31ecf0b3bd8eed3b84c753ae0ea6381cc6d3804dfa31acddf31a0dd6319cdba36acd9c2cf0b2b2ca8b102c30b052c10b012bfcafa2be4af62bd0af32b64ad32b48acb2b1cac32b08ab72ad0ab12a8caa02a74a9c else 0x3acceb03abcea23a7ce9c3a6ce063800dff37e4df837d8de63794de33788dde3774ddb3768dd73750dd33744dd03728db936e0db536c8db136a8da93698da4368cda03668d983658d95364cd923644d8e36356e1336968d334968933456805300cc252cd48032ed47851c94575008cb2) else (if page < 12 then 0x44050fb43e90e4438d0e043690d943590d5434d0cf432d0c842d90b342bd0ae3f98fdc3f54fd43ee4fb83ed4fab3ea8fa83e9cfa53e88fa13e7cf9e3e70f9b3e08f7f3df0f7b3dc4f6e3db0f6b3c5cf0e3c24f083bd0ef33bc0eeb3ba8ee83b9cee23b7cede3b6ced93b60ebd3af0eb5 else 0x1b30d2346890ab1b28d214294d191afc0e31af45c00960255093c16004ec0f4035615685256ab5a1d67e59f54be52d94b152c14ae51f947651d546f51b946c51554545149451503140450013fd4fb93ea4f913e34f813df47c91e547911d047351c8471d1c447091be46f51ba46dd10a)))) else (if page < 19 then (if page < 16 then (if page < 14 then 0x7099da77965e486c65b377415e8b7835b2e781979173e1cce731dcbc6ab1a9d629589a5fa17da5f557c95e497725d99ac362e98ad5fd57e05f3d78f5de17675d6ce95597165835b8d6d590cd6c4f5cd244ec93b1590493756a15a31ced3ad02b92852958f4d48688c9390d13e1b446c7 else (if page < 15 then 0x7ca1e2d6a39a9678c51ff6aad7a73831ac069251176c2d94904997316c69caf5cd971534e50554129b3e48b57107ad5fbf761dd8b7629fd47625d2d7f19d2c7f05d027b99cb87381cdf7f11cde7eedfb77c91bfa7e55f227e4db6c6dadf7f6da9ee47b89a936c15b047df5f727db9755 else 0x72b40705f65883168cc563144010007401c1a711373fc4f23383d21329b8c5f3178b52553d57b5398a16217d63c58f562758995a1568156352183bf16f967b5a5d65700d804c50556a35a916fa5bc6150853e148851e1468512143850a141850213f84fa13c84ed2220a8453b5efde2c)) else (if page < 17 then 0x854c4d15864fd049b9693585dae533e51765c450231189a9401b9a91610525b3fddcb169e58f15cc029338e92825cd5ee11fbcd9d5a4036b636d61d8531b32385da8d28617b465a571c00dd9ac63a904b5dd4f3f409057d413126d5878c8d49d12a740be14a01cdca82e3d02140f400b else (if page < 18 then 0x4a843420d39054416d05741603650dc419405f42a406a01a506157885e59c8e78cd7a876f5c8d638d7a95e999b275c9e4478f55ae0759c026585d0b7105c90722580e6025c8b78f181e7a4de947a59955656dd385c2d9b77cad8fc73bd71e5c7588863f9e2b71b01c9019d6e96c342c6 else 0x2bc0071504d6915dd0e164e2ccf52e946e76f20d3734c122f387812e2decf356765c8c5fdcdac31fd78006c074408e423867451b51f81bf66da58f778457ba6215889794d7b55d3cbb2143451e19b52644141a4a082428a09cccfc610cb094fc92a849dd26f0da8cfb07401cd0b8d2a0))) else (if page < 22 then (if page < 20 then 0x5cd1547585154c66c1cc971e9cd90c596715bac2ec2dfd0d77031c143725cd44f881846dbd23f735c1796c59372077d02d6020dd558d554d52b1f6b3ddcf7858a0ff250594e7521d4883c94e1153a156548551393fcd4175540d88516545a733571273916ec552d552738cfbd40296f6 else (if page < 21 then 0x1601d355cedc2a657cb96020962406f4f5e2bc5b0c4f9d3e82175276541857f699832958e457e07304fb48a8384014067e5701295552615106905a55e35a7e404005f14c9e3565202b344b161b52ad3de01ec03917c467f54280600de403301a1abc07740d90556154138929b532d797 else 0x2b74aee20148be120d3586d1c55822fc0551399c22443446321b11934495cd54e3018f71601b7388d622366ce3b409d1505a588c2012cb243e6561c201ccf827bc36d64fcb97292c1f3853409858e966606201a109d18d96711a74284d55835a8d6949284d53aa87c3020c5791465ced)) else (if page < 24 then (if page < 23 then 0x5d281a30da037a0a7427513d52260d203340d74e4a2d6834148cc0df38712b911d52b81fc81a0014520e781053c2e3173944b87845ce9a8a2e0cb824469a452f1104238984e8227c89e53ec86b024cb5b01c88892dcd0202ee0f3b03dd1b63cccb11139c87a2ab0b0f4d652b33b55638 else 0x1c0cb7c436d01949248b72ddc6810d242e015488ec282cb3d51c4b443c6481662ec7ca5544858504148344b4dfc05257693875b3a07656e35a3c4ba10044180fa47811e089501d9540f3fa88235a2cfaf5520dfd382c85653c4fda117c4d25a48b4e2851e050cd85a15d2da611c01a8b) else (if page < 25 then 0xcc81dc0c9433f0db018e6a21a8913804f12380a4f066c1a2067d2440d685690b9da77078405e6a3cceb385419623a42dd13b010f0abd217158055f39940e72de9c5e1bc8e360590b2e210851f1ea0a6c140c5621570dd951753fc3f5945052a927515854c213a8cf133c02d71375056 else 0x21592f15d4913947834dd018d0d58bc06a152b74ad52b62f047f35cf56210c988972e9c19c488c20106741d4)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x86da1b686da1b686da1b686da1b63e70f9b86da1b686da1b641821b686da1b60c961b64ab21b640804f64b0032d86da1b686da1b686d9f5e86da1b637361b686da1b686da1b686d99b786da1b686da1b62ec21b602792b286d9e692ead0582eb21b615ed4b02f440852f480002eb4bd3 else (if page < 2 then 0x6ffa1b66aed29b86da1b686da1b686d903a86da1b686da1b639241c24b3903986da1b686da1b67a301de141e1b686d8bcc86da1b686d900886d8baa86da1b686da1b686da1b686da1b686da1b62ea21b655348a386da1b640ee1b6555e1b64b8a1b686d9a9886da1b686da1b686da1b6 else 0x86da1b686da1b613fe1b686da1b6471a1b686da1b64bd21b62ea5a9e86da1b62ec61b686d9b2186da1b686da1b686d80664ede1b686d954c86da1b686d8db086da1b64130b1986da1b686d94f286da1b613de1b686da1b686da1b686da1b686d8ad486da1b64efa1b676352e186da1b6)) else (if page < 4 then 0x86da1b686d8b827631c9686da1b686d8bd486da1b686d924e86da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686d9ac486da1b64ab61b686da1b64ed90d786da1b6486c00186da1b686d80734e261b613d52234114ba74ac504a14f21b686d92fd02761b6 else (if page < 5 then 0x86da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686d92ee86da1b686da1b686da1b686da1b679a21b6600e1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b64bbe1b686da1b6 else 0x86da1b686da1b686da1b686da1b686d9adc86da1b686da1b686d924b86da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b65fd21b686da1b686da1b686da1b686da1b686da1b686da1b6454a1b686da1b6))) else (if page < 9 then (if page < 7 then 0x86da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686d92ae86da1b686da1b686da1b686da1b686da1b686da1b686d92f386da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b6 else (if page < 8 then 0x86da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b62fbe1b686da1b6 else 0x86da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686d93c586da1b686da1b61b817e186da1b686da1b686da1b686da1b686da1b686da1b686da1b686d88a986da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b6)) else (if page < 11 then (if page < 10 then 0x86da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686d924c86da1b65f261b686da1b686da1b686da1b686da1b686da1b686da1b686da1b6 else 0x86da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b6) else (if page < 12 then 0x86da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b64ed21b686da1b686d92ea86da1b686d92f286da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b6 else 0x86da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b611d21b649361b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b6)))) else (if page < 19 then (if page < 16 then (if page < 14 then 0x86da1b686da1b686da1b686da1b686da1b686d9d874bb61b686da1b686da1b686da1b66b5e1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b6 else (if page < 15 then 0x86da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b640a21b686da1b686d92e822a21b686da1b686da1b686da1b686da1b686da1b64bc21b686da1b686da1b686da1b686da1b64bc61b686da1b686d99f91fe179c else 0x487a1b622a92ec86da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b6)) else (if page < 17 then 0x86da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686d92eb86da1b686da1b6 else (if page < 18 then 0x86da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686d855e86da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b6 else 0x86da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b6))) else (if page < 22 then (if page < 20 then 0x86da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b6 else (if page < 21 then 0x86da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b6 else 0x86da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b6)) else (if page < 24 then (if page < 23 then 0x86da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b6 else 0x86da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b6) else (if page < 25 then 0x86da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b6 else 0x21b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b686da1b6)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then (0x4dc2533708fcdc23337088cd816c03e01c00dc06402600b4d816c07601f00e006e0320134d816c07601f00e006e03200b4d816c07601f00e006e02600b4bc25b2f094cbc23b2f088ef01780ac04f780ac04e00f9684a65a119968447580ec05600bd602f015802f580ec05e02bd602f01680aef01680ac017d80bc05a02b94846652111d20290138027380dc05e027ce029013801f380dc052027dc052027003e701780a404f780a404e007dc05e029013c7c223fc0be03f00ffe01f00d805e3a111b601f00d802fb00f807403719088d701b806402f5c03e01900bee01f00c805fe01900b801e780bc03e00f9e02f007801ef00f803c00f3c05e011007cf00f804401f7807c02200fbc02200f003de011007802fe011007802e680b403a00d9a02d00880366807402200db403a011006cd016803401724052019004c9014804401324032011004d20190088026900c802400f48044012007,0xac30aad0a970a810a6b0a0709a3093f08db08c508af0899088308550828081207fc07e607b8078a075c072e070106d406be06a8067a064c061e05f005c305950568053b052504f704ca04b4048604590443041503e703ba038e03600332030502d702a9027c024f022201f601c8019a016c013f011100e300b50087005a002d0000) else (if page < 2 then (0x1f40ba04d00efd02e816c03b640ae04900cf10288124023c40a204d008f1028813c0234409e04d008f1028813c09b4f0a0d3c25f4f088d3819c06e02f014009e04a00753819c06e02f014009e0460076d026811401b7409a045006d1026811401bb40a204d022dd028813408bb409a04b022cf026812c017ac09e04d025db027813409764092045004e902c812408ba40a2049022d9028812408b9c09e047003e2815408a005c5026811400b8a0650268117140aa04d022e2812408a005c5032812408b8a05502481171409a049022d0426f41097d0425b41094d0423f4108ed0423341088d0010004101f00f0070030010608204082039c1040810407b8208102080ff0408203f01ce0810407e03dfe04101f807ff810407e02f8203f017807ff810407e0378203f01b807e080fc06e02ffe04101f80ee080fc07601f8203f01d80be080fc0760379d847e740ba03d00f807803b01900abd80fc07601b9b84be6e12d,0xb150ae70ab90a8b0a5d0a2f0a0109d309a5098f0979096308ff089b086d083f081107e307b507870759072b06fd06cf06a106730645061705e805b9058a055b052c04fd04ce049f04890473045d04470431041b040503ef038b035c032d02fe02cf02a002720244021601e801ba018c015e0130010200d400be005a002c00160000) else (0x4e824411a08b8103e81c40830207f0388106040fe07d020dfc2e37f0a0dfc25f7f088ff03d81bc07f0207f03d81defa171be8506fa129be8446040fa06d02ec081f40ea05dfe07b02d80eff81ec0d603bfa07b03580eff81f40f603bfe07d03d816ff81f40f606bfe07702b80dff81dc0ce037fe077033815ee214fb88506e212fb884b6e2129b8847ee2119b88447f81bc09e02fde06702780bff81bc0ce02ffe06f033813f781ac09e02ffe06f03580bff81bc0d604fe206f02780bff81c40de02ffe071037813f881bc0ce02fe206f033813ff81c40de067e206f03580bf881bc0d604ffe07103781afe81b409a02de206d02680b7e81c40da02dfa0710368137881b40d604dfa07103681af881a4092029e206903380a7881a40ce049af8517f817c09e01ffe05f02b807ef815c09e01ffe05f02b813ef816c09e01f,0x9ef09c0099109620933091d090708f108db08ad087e08680852083c082607f707c8079a076c073e071006e206b406860658062a061405fe05e805d205bc05a60590057a054c051e04f004c2049404660438040a03dc03ae03800352032402f602c8029a026c023e021001e201b401860158012a00fc00e600b8008a005c002e0000))) else (if page < 4 then (0x3a41a20c9062f2831410a045e506a831408b9a0c504281179419a0c5022ea833418a045c9062821408bca0c90628117541920c5022e6832418a04580030417c0bc05c02c0141820b105081070417a0a1020e082f4162041c105f8284083820bf05881070417e0bd020ff830417e09fff06082fc15f820bf057827ffc1820bf05be082fc16e09fc105f82dc15ffe0c105f82ef0417e0bb04fe082fc1760afc105f82ec16f7c0bc05d82c815409a01d7d02f81780bb05902a8075f40be05e02ec16409a01d7d02f81780bb0550268075f40be05d82c815409a01d5f02e016e0b2053025806dec0be05c02dc1640a601b7b02f81700b7059025806dec0b805b82c814c09601b7b02f81700b7053025806d820b10568247041620af048e082c415e0adef05882bc157620af055829ec415a0ab046f582ec15e0abbb05782ac117d60ad055822fac1760ad055f582bc15a0abe10608284123c20c10508267841820a104ef0830414209fdd04e826c11bb60bb04f826f6c13e09b045ed82ec13a09bbb04e826c117b609f04e826eec13e09d04deb82dc12e087d705b827c12f6e09f04b821ebc13e091047d6827412208d,0xd6e0d3f0d100ce10cb20c830c540c250bf60bc70b980b410b120ae30ab40a850a560a2709f809c9099a096b093c090d08de08af0880085107fb07a5074f06f906a3064d05f705a1054b04f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (if page < 5 then (0x19e0c5060813c08a041e283138a044fb03dfc81e7dc0efea075ef037f681b7ac0d7d2069e7033f081877c0bfba05ddb02dec81675c0afa2051cd026e48126fc07f7a03daf017d680b6ac0574e027a5012ce80766c037320199700bc9804e440231e00f8d006c3801e1400b0107c8384183fe0f707782fffc1f60f705fff83ec1b60bbf907b83d41b3f20f706b82dfe41ee0e705bff83e41ee0b7ff07c83dc1affe0f907b839ffc1de0cf057fc83a41ce0c9ff070837c13fc20df067827ffc1c20df067fc83841b2099f90708364193f20e106c835f841a20c9048f0834419e091e1068833c193dc0de068033c19408e02777037819e0ca063023809dbe0cf063823fa41920c5044e8832418a089,0x8690820080a07f407df07ca07b507a0078b07760761074c07370722070d06f806e306ce06b906a4068f067a06650650063b0626061105fc05e705d205bd05a80593057e05690554053f052a051504e504b604870458042903fa03cb039c036d033e030f02e002b102820253022401f501c601970168013900e3008d005e002f0000) else (0x1e00ce04801c009c010fe06602400fc04c0087e033012007c0260043301200730260043c019809003801300219c0cc0480138098010fe06402400fc0480087e032012007c0240043c019009003801200219c0c80480138090010cc06402400980480087f02e812007e01d0043f017409003e00e80219c0ba0480138074010cc05d024009803a0086402e812004801d0043f815c09003f00b8021f80ae04801f005c010f005702400e002e0086702b812004e01700433015c09002600b8021900ae048012005c010ba057024007402e0087e02b012007c01600433015809002600b0021fc0a804801f8050010fc05402400f80280087802a012007001400433815009002700a0021980a80480130050010c805402400900280085702a012002e0140043f014609003e0043f012007c0118043c01460900380043c01200700118043381460900270043301460900260042e814609001d0042b81460900170042b812002e0118042a01460900140043f813c09003f0078021f809e04801f003c010f004f02400e001e00866027812004c00f00432013c09002400780217409e04800e803c010a804f024005001e00851827812001e0087e026012007c00c0043c013009003800600215009804800a0030010fe04982400fc010fc04982400f8010fc04801f0026010f004982400e0010f004801c0026010ce049824009c010cc0498240098010c80498240090010ba0498240074010ae04800b80260109e049824003c010,0x111510cc1083103a0ffe0fb50f6c0f230eda0e910e480dff0db60d6d0d240cdb0c920c490c000bb70b6e0b250adc0a930a4a0a0109b8096f092608dd0894084b080207c6078a074e071206d6069a065e062205e605aa0561051804cf0486043d03f403ab036f032602dd02940258021c01e001a40168012c00f000b40078003c0000)))) else (if page < 9 then (if page < 7 then (0x1f80ba04981f0075e00ba04981c00759c0ba0498138075980ba0498130075900ba0498120075fc0b604981f806df80b604981f006de00b604981c006d980b6049813006d900b6049812006dfc0ae04981f805df80ae04981f005d5c09303980bbc015c09303800bb3815c09302700bb3015c09302600bb2015c09302400bb2015c048017004ee815c09301d00bad815c09301b00bbf815809303f00b3f015809303e00b3f015807c016004fc015809303800b33015809302600b32015809302400b320158048016004ff015007c014004fc0150070014004f3015004c014004f20150048014004ff012607c011f8024c0e0023cc0518130027f809e04981f003de009e04981c003d9c09e049813803d9809e049813003d9809e02600780279009e049812003d6c09e04980d803d5c09e04980b803dfc09c04981f80399009c04981200395c09c04980b8039fc09804981f8031f809804981f0031f809803e0060027e009804981c00319c09802700600279809804981300319809802600600279009804981200317409804980e80315809804980b0031380980498070031fc0fc04801f80f8010fc04801f00e6010fe07802400fc0700087e03c012007c0380043c01200730380043f819c09003f0138021f80ce04801f009c010ce04801cc09c010,0xf0d0ed10e950e590e1d0de10da50d690d2d0cf10cb50c790c3d0c0e0bd20b960b5a0b1e0ae20aa60a6a0a2e09f209b6097a093e090208c6088a084e081207d607a707780749070d06d106950659061d05e105a50569052d04f104b50479043d040103c50389034d031102d50299025d022101d8019c0153010a00ce0085003c0000) else (if page < 8 then (0x1e00ba04c01c0074018ce05d026009c03a00c6602e813004c01d00632017409802400e8031f80b604c01f006c018f005b02600e003600c6702d813004e01b00633016c09802600d8031900b604c012006c018fc05702600f802e00c7802b813007001700633815c09802700b8031980ae04c013005c018c8057026009002e00c7802b013007001600633015809802600b0031900ac04c0120058018fe05402600fc02800c7e02a013007c0140063c015009803800a00319c0a804c0138050018cc054026009802800c6402a01300480140062b815009801700a0031f80a304c01f0031f809803e008c031e00a304c01c00319c0a304c01380319c098027008c031980a304c013003198098026008c0315c0a304c00b8031f809e04c01f003c018f004f02600e001e00c67027813004e00f00633013c09802600780315009e04c00a003c018f004e02600e001c00c66027013004c00e0063f81f809303f01f3f81f807e03e004ff81e009303f01c3f81e007e038004ff01e009303e01c3f01e007c038004ff819c09303f013bf019c09303e013bf019c07c027004f381260730277803381260700277f033012607e0267e033012607c0267e03300f804c009e6024c0e604cf0066024c0e004cf006601c0098013ce066024c09c04cce0660138098013fc064024c0f8048fc06401f0090013f0064024c0e0048f006401c0090013cc064024c098048cc0640130090013,0x107910300fe70f9e0f550f0c0ec30e7a0e310de80d9f0d560d0d0cc40c7b0c320be90ba00b570b0e0ac50a7c0a3309ea09a10965092908ed08b10875083907fd07c10778072f06e6069d0654060b05c20586054a050e04d20496045a041e03e203a60377033b02ff02c302870258021c01e001a40168012c00f000b40078003c0000) else (0x3f815009e03f00a003df80a804f01f005001ef005402780e002800f6702a013c04e014007b3015009e02600a003d900a804f012005001eb6054027806c02800f5702a013c02e014007bf014609e03e007bc014609e038007bc013c070011807b3014609e026007b3013c04c011807ad814609e01b007aa013c028011807bf81f809c03f01f0039fc0f004e01f80e001cfe06702700fc04e00e7e033813807c0270073c019c09c0380138039fc0cc04e01f809801cfc06602700f804c00e7803301380700260073f819009c03f0120039f80c804e01f009001cf006402700e004800e66032013804c0240073f017409c03e00e8039980ba04e013007401cc805d027009003a00e7e02d813807c01b0073c016c09c03800d8039740b604e00e806c01cfe05702700fc02e00e7e02b813807c0170073c015c09c03800b80399c0ae04e013805c01ccc057027009802e00e7e02b013807c01600733015809c02600b00396c0ac04e00d805801ccc054027009802800e78028c13807000e54028c13802800e7f027813807e00f00733013c09c02600780396c09e04e00d803c01cae04f027005c01e00e7f03f013007e03e0063f81e009803f01c0031f80f004c01f00e0018fe06702600fc04e00c7e033813007c0270063c019c0980380138031fc0cc04c01f8098018fc06602600f804c00c6602600e604c00c7803301300700260063381980980270130031fc0c804c01f8090018fc06402600f804800c7803201300700240063301900980260120031f80ba04c01f0074018,0x11be1175112c10e3109a105110080fbf0f760f3a0efe0ec20e860e4a0e0e0dd20d890d400cf70cae0c650c1c0bd30b8a0b410af80aaf0a660a1d09d4098b094208f908b00867081e07d5078c074306fa06b10668061f05e305a7055e051504cc0483043a03f103a8035f031602cd0284023b01ff01b6016d012400db009200490000))) else (if page < 11 then (if page < 10 then (0x3301900a302601233019004c024008fc01740a303800ebf016c0a303e00dad814607301b7802d814607001b6602d814604c01b5d02d814603a01b7e02b814607c0177802b81460700176602b814604c0176402b81460480176402b809002e011dd02b814603a0175b02b81460360177e02b014607c0167e02b00f802c011f802b01460700166702b014604e0166602b014604c0166402b01460480166402b009002c011db02b01460360165702b014602e0167e02a014607c0147e02a00f8028011d4028c0e6028f0054028c0e0028f005401c0050023cc054028c098028cc0540130050023c8054028c090028c80540120050023ba054028c074028b6054028c06c028ae054028c05c028fe07e02780fc07c00f7f03c013c07e038007bf01e009e03e01c003df80ce04f01f009c01ef006702780e004e00f7f033013c07e026007bf019809e03e013003de00cc04f01c009801ece066027809c04c00f7f032013c07e024007bf019009e03e012003de00c804f01c009001ece064027809c04800f66032013c04c024007bf017409e03e00e803d980ba04f013007401ec805d027809003a00f7e02d813c07c01b007bc016c09e03800d803d980b604f013006c01ec805b027809003600f7e02b813c07c017007bc015c09e03800b803d980ae04f013005c01efc05602780f802c00f7802b013c070016007b3015809e02600b003d900ac04f012005801e,0x105210160fda0f9e0f620f330ef70ebb0e7f0e430e070dcb0d8f0d530d170cdb0c9f0c630c270beb0baf0b730b370afb0abf0a830a470a1809dc09a00964092808ec08b00874083807fc07b3076a072106d8068f064605fd05b4056b052204d90490044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000) else (0x3c016c0ac03800d8059980b6056013006c02cc805b02b00900360167e02b815807c01700b3c015c0ac03800b8059980ae056013005c02cc805702b009002e0167f03f015007e03e00a3f815007e03980a3f015007c03980a3f81e00a803f01c0051f80f005401f00e0028f005401cc0e0028fe06702a00fc04e0147e033815007c02700a33815007302700a3c019c0a80380138051fc0cc05401f8098028fc06602a00f804c0146602a00e604c01478033015007002600a3381980a80270130051fc0c805401f8090028fc06402a00f80480146402a00e604801478032015007002400a3301900a80260120051fc0ba05401f8074028fc05d02a00f803a0147802e815007001d00a3301740a802600e8051900ba0540120074028fe05b02a00fc0360147e02d815007c01b00a3c016c0a803800d80519c0b6054013806c028cc05b02a00980360145d02d815003a01b00a3f815c0a803f00b8051f80ae05401f005c028ae05401cc05c028f005702a00e002e0146702b815004e01700a33015c0a802600b8051900ae054012005c028ba05702a007402e0145b02b815003601700a3f81f80a303f01f3f81f807e03e008ff81e00a303f01c3f81e007e038008ff01e00a303e01c3f01e007c038008fc01460730387e033814607c0277e03380f804e011f803381460700277e033014607c0267e03300f804c011e6028c0e604cf0066028c0e004cce066028c09c04cf0064028c0e0048f006401c0090023,0x10ee10a5105c10130fca0f810f380eef0ea60e6a0e2e0de50d9c0d600d170cce0c920c490c000bb70b7b0b320ae90aa00a570a1b09d20989094008f708ae0865081c07d3078a074106f806af0666061d05d40598054f050604bd0474042b03e203a6036a032e02f202b6027a024b020f01d30197015b011f00f000b40078003c0000)) else (if page < 12 then (0x1f80b603e01cc06dfc0f005b01f80e0036fc07802d80f807001b7f033816c07e02700dbf019c0b603e013806de00ce05b01c009c036fe06602d80fc04c01b7e033016c07c02600db3016c07302600dbc01980b6038013006d9c0cc05b0138098036fc06402d80f804801b78032016c07002400db301900b6026012006df80ba05b01f0074036f005d02d80e003a01b6602e816c04c01d00db201740b602400e806dfc0fc05701f80f802efc05701f00e602efe07802b80fc0700177e03c015c07c03800bbf819c0ae03f013805df80ce05701f009c02ef006702b80e004e0177f033015c07e02600bbf01980ae03e013005d980ae039813005de00cc05701c009802ece06602b809c04c0177f032015c07e02400bbf01900ae03e012005d900ae039812005de00c805701c009002ece06402b809c04801766032015c04c02400bbf01740ae03e00e805de00ba05701c007402ecc05d02b809803a0176402e815c04801d00bbf016c0ae03e00d805de00b605701c006c02ece05b02b809c0360176602d815c04c01b00bbf81f80ac03f01f0059f80ac03e01cc059fc0f005601f80e002cfc07802b00f80700167f033815807e02700b3f019c0ac03e0138059e00ce05601c009c02cfe06602b00fc04c0167e033015807c02600b33015807302600b3c01980ac03801300599c0cc056013809802cfe06402b00fc0480167e032015807c02400b3c01900ac03801200599c0c8056013809002ccc06402b00980480166602e815804c01d00b3201740ac02400e8059f80b605601f006c02c,0x11e511a91160111710ce1085103c0ff30faa0f6e0f250edc0e930e4a0e010db80d6f0d260cdd0c940c580c0f0bc60b7d0b340aeb0aa20a590a1d09d4098b094208f908bd0874082b07e207990750070706be0675062c05e3059a0551051504cc0483043a03f103a8035f031602da0291024801ff01b6016d012400db009200490000) else (0x3d00afa025ea039ea033cc02b98097b01b80ced0148096a806402b900a8017a01900adc02758034017b006802fc01a00b9c02e007b802400f1404a0058a00d002f40396ec2357ff03f00fc07c039ff03f01e007e03e01c3f81e007e03981c3f01e007c03981c3f81f80ce03f01f009df80ce03e01cc09dfc0f006701f80e004efc07803380f80700277803380e60700277f03f019807e03e0133f819807e0398133f019807c0398133f81e00cc03f01c0099f80f006601f00e004cf006601cc0e004cfe06703300fc04e0267e033819807c0270133381980730270133c019c0cc0380138099fc0fc06401f80f8048fc06401f00e6048fe07803200fc0700247803200e60700247f033819007e0270123c019c0c80380138091fc0cc06401f8098048fc06603200f804c0246603200e604c0247803301900700260123f81f80ba03f01f0075fc0f005d01f80e003afc07802e80f807001d7e033817407c02700ebc019c0ba0380138075fc0cc05d01f809803afc06602e80f804c01d78033017407002600eb381980ba0270130075fc0c805d01f809003afc06402e80f804801d78032017407002400eb301900ba0260120075fc0fc05b01f80f8036,0xdda0dc70db40da00d8c0d790d660d460d260d050ce60cc70cb50c950c760c580c380c190bf80bd70bbf0ba70b6b0b220ae60aaa0a610a2509dc09930957090e08d20896084d080407c8077f073606fa06b10668062c05e305a7055e051504cc0483044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000))))) else (if page < 19 then (if page < 16 then (if page < 14 then (0x30417a09dc105e82b70417a0bbf906082e7d01780b80590290129ea095f5052fa82f7d416766095bb05b82ceb414a085ad0548296cc147560a3a7051cd824e5c1275608f045d582341174e097043d3823c10f2e08f043cb822410f8a0a5042e2823410b8a089042d1824e8c1172608ba3043c9821e2c10f4608593042c582161c10bec0d602bf606f035ef03681afb819c04fbc0ce027ee06f033e9033809f4819c08f9408a025da065022e903281175819fd816c037ec0be05bbe05d02dd902b805ec815408b4403201500980480228013e810407b0407a01d8203d016c101e80ee080e4033040720298203901bf500aca015,0x796077407520730070e06c506b0069b06860671065c063a061805f605e105cc05b705a2058d056b05490527050504e304c1049f047d045b04460431041c040703f203dd03c803b3039e0389036803470326030502e402c302a202810260023f021e020a01e901c801a701860165010e00ed00cc00ab008a00690048002700130000) else (if page < 15 then (0x10007e03841bc0da06c03501a00cc8003e41ec0e506282e3fc1f20f607903841be0b80497c83c81c20da06c824a000f907a039c1c20c905c7f03f017c0bc05d824c075f20e106082641279c09e048023c114086a804980a3fc1c20c104f824e000e106082f81780b80578246f81700b705702a0126036aa8093be050027c12608ea301980ac048023801abc144092048823c109e80c105d82dc148094f2077839019e0af0516782bc1440920478212ec14409f04d82181092e03700f806002f015009ae008003881b00d00500185c010007103701b009e04d0186f02f814009f04d025b0417604101dd102481140860427083781b80d80680307e41ea0e5eb06582afec1d60abef07582afec1de0ebed07582afbc1ce0a7f7077839fa41ce0a7ef074839f9418a0a5ed0728317c81d40e6072028bac147ce0a3eb073f2828fac1cbce0e5fb06d832f741b609bfb06e836f741b60cbdf06e836fdc1ae097df06b825fdc1be0d7d906b825fd41aa0c5d906a8317c81b40d606a024b6c127ae093db06bed83575c1abc80d4066032018a084,0xc810c100bc60b630b1a0ac30a6d0a3109e809c6098a092608d008b8087c083207e907a00757070e06c5066e061705b3056a053b04ff04b6049404720450042e040c03ea03c803a6038403620340031e02e202cd02b802a3028e027902640242022001fe01dc01ba0198017601540132011000ee00b2009d00880073005e00490000) else (0x7903b41cc0cd056828aaa021009e01f0078012e01600a9052023c10fb40ba04f026c115c80d406603201680ac054011004ab207203501980c80229581c80d4066032008b901680ac054011004801400600251c04401200500180094501100480140060024640e803c01c00c8048014c6c5f905b00db1b17e415c02ebf45d105600b2fd1744150028cbc63505d00eae9169c14409e011007ae916a4144022ba05a7051008ae8169c13c01edb46af06b03500ac054db06c306b015b581a1c19c04eb5057f04e0072d415fc130018e7c715073019b961c5c1cc066e5870307201938b1bb41c8064e046d906d016b761b0c1b405adb06af06a0153581a1c19804cb005550490240024010afc555049004bb51cfc1e40f003901c3ab1d041e0070eac72d07501aabf022810c08400500180095501140840050013441974190048ed474107901cbab83c80e5dac1fc07eed60fc03e714376f0236deb0344eae343e8832fe8632ee5e31be5c31ae362fde342fcdfa2e9df82e8da82c0da62bfdf810007f03e81b80bc03e01dc400e204d017808002200e00650010007102080f80780380100047981ac0c8063821a000f9072836018a0b8,0xd9f0d560d0a0cc10c850c160bcc0b820b130ac90a7f0a2809f609c409920960092e08e208b0087e084c080007ce079c076a0738070606d406a20670063e060c05da05a8055c052a04de04ac047a042103e203b0037e03590334030f02f702df02c702af0297027f0267024f0237021f020701ef01d701bf015b00f70086004a0000))) else (if page < 17 then (0x1d00e077401260900086af04981a80cc064ae04981a80cc0640175f010007d0398170079d041e00930387f024c0fc06a0330193e41ca0bc05c02b41272c02680f006002d01500938a0b701bd7e049022810c084e806ed03881bc0c802fb604800d8021fe0f2070837c1a8092aa802f00f803c009e40e106f835019e092f9074038419e0c906302238a0bb01df5638185c0100071036014008a030017ff83c81de0e4057828bc81c20df06a027c125ea0dc05002741194409f049024411e0849601c409a04101780b4017d58e0617004001c40c804f02680c0053f80c804e012008203dcf051027c12408f0424001c20de06a834018b980c805d0260074018e283301900ae05400b8051c507803301900930384b807c03701800bc0540290077e033017809d0498233a01bb40d4066032702358f203301900c504acb80dc03e01b80c005e02a014ff83e81f20f207082f816e092b4c09c00e6b02781300970437702f81600af055023b3013809004682281095500140060026f033817c0b705882ac14009f04d0243701780a004e82681197004001fc0e206c0278134061a00c50580280122085b802000e206e027813406002deac70303881bc0c802fb802000e206e0358134060011b802000e206e03401340617c04001f40e806c02e00f3ab1c0c0d40660324b80dc03e01800bc0477c04001f40f407103280f2fc08003f81cc0dc03eeac71707503980e206f017eec357d54042013c05e00f0027903981c80cd06082ec15a0a90516ec361817c09e01fe80717037813c05f0007d03d01d00e206e03601a0078030e407103501a4052022009002800c004,0x12c112a91277123811ef11a51173112a10e1108a106710280fdc0fad0f640f250edc0e860e630de30d9a0d510d150ccc0c750bf50bac0b630b190ad00a790a2f09cb09820943092b08ef088b0828080307c7077e073507030686063d05d90590052c04e0047c042503ce038f034502ee02a4024b023301e70177013800f9007c0000) else (if page < 18 then (0x5f810007f03d01b80bc03e8f017807c02000f805801d1e02f00f804001f00d003ae007103701b00d00500185c010007103701b00d0030b802000e206e03401400617004001c40dc06c02800c25c03e01800bc0540260074b80dc03e01800bc05400e880140060020008803801110018008002200e006002220050018008002200e0064600b003801000640280088c00e004001900b00500111002800c00400110060023141780a004e826810b8a0bc05802b41540858003ec1c20db06c0282000f907b03d01920b8ce057024011e08a0437803bc1d40e606702ba000e106f03701a00a0dc05e028013a0940466702b813c08f045021ab813c090047822810de00b105702b0150090fa07703b01d60ca0554001f20f607a03a01710007c83d81d00d805c5f010007d03d01b00b92803400c00520260047e03741b40d40660272f81600af055029811ddc0be05802bc1540a6fe06f83681ac0ce04f4001c20de06e03601410007083701b00d00506802c01400910470223401600a004882301110007083781b00d00504001f20f40740360171b00b805002641280888003fc1ec0ee06f02fa000ff07d03b81bc0be8003fc1f40f606f02fb7817c0a004f825811dbc0be050027c13408ef007483981c80c80545402601200890430213c01a20ce0660320121f80f007683a81c80ccec05e02c015a0a40467602f01600ad05502933015809c0468228109980ac0480234114084ea05d02b015608aec06082b415208c8003e41d00d506282e3fc1c20dc06c030413f1803a816004001900455400f804401e004e820fc04981f358824e3803b00f807403200c,0x12b71260120911b2115b110410ad10560fff0fa80f510efa0ea30e4c0df50d9e0d550d0c0cc20c780c2f0be60b9c0b530b0a0ac10a780a2f09e5099b0951090708be0875082c07e30799074f070606bd0673062905e00596054c050204b90470042703de0395034c030302ba0271022801ec01b00166011d00d300940062004a0000) else (0xfe04f024c08201e93048013c03e00f0025a7064024c09169c1e00930385d827c13a091042cb009a03c01780b4054029e2030408328038819c06e03001480928007d038810407c0290104780fe05b01d808003e0168003841bc0d006483041332e02780f806002f015009a5007103280e00600290135f010007d036016c09a03b9601f40e203b01780b405337023009802c00e004001efc07f03e81c409e03b00fdc00fe07d038814005e02dff07082f813e093048fc83841bc0dc0680283a01700b0054829010f980c805b02a006c0289601b0078030016808f6018a0b8050026410b1802c010403a0190046082840c001e00e00625406a01d00b805600a9501a807402c015802b0415a09d0498246e812604c02400eb9416c09801b0063f01f60ea05d026fc81be0dd06a025fb01780ad0518233f81ee0e606b02db9815c0a8053821ba815c0ac055822ba81740ae055822bf01f60ea06d02eb5816c09804b821b5013809804a8212000fe07a037017808203e01e00e00600208f01fc09e03e010007c03401196010405a02a01200740231802480e004001900b0052f808003e81e80aa04501e5c010007103601a009e030ff07083041780b80578247841900b804980a40220099701b807c03001780980171c02e00f004001d00a002e5807103600ec05e02d0127c839c1b00d006783241115e030017c0b4056027007ab007803001640ac0540245f810007f03d01d80dc03ebe02000fa07a03a01b00797c04001f40f407402e00f25c06e01f00c005e0260074b00d803c01800b40540249401a007003001480900112801c00c005202601200225806c01e00c005a0240065f810007f03b01b80bc03e,0x1354131812cf129d126b122f11d811b5115e110710b0105910020fab0f540efd0ea60e4f0df80daf0d660d1d0cd40c8a0c410bf70bae0b640b1a0ade0aa20a660a2a09ee09b20976093a08fe08c20886084a080e0784072006c90672061b05c4056e051804c1046a041303bd0366030f02b80261020a01b3015c010500ae00570000)))) else (if page < 22 then (if page < 20 then (0x57828813e0920478213b501c80d406603201680ac054ed46af03901a80cc064d6205a02b0153f81f80f90518243f01e00c105802b41470007083601a80cf0518283f81f80c105f02ec1477c04001f40e804d02280f001bd00e2a0a303f81c40dff80cc064028c0f97e8ba212c05602a00fa04d01e00c0019fe0f9078028c0e004101f807ffc1980be05181e0098036ff05d828c13e09d8003841bc0cf064828c14009da80518130090028ff07c82f816e0a3fc05181f009804888013c0600200088030011e80bc05c028c138098be02000fe07d0360170077ba0db05f02f01760a3f006002000e80680280110070030011c20db05d828013a094fe07e03c0146081020ca00e206501c00c0052008e8071505181c40de02fe1058024411c08c0445d107c828c1100480146ae0e281977601680ac054ce04981a80cc0640276ec06d03581a97e416c0ae01b00bb1b02d815c0360177140720192fd82b805d97c190048d120ce02768906601335703300997e015802cbf00a80146ae067013b6103500a997017403ac680b601b63405700bb430320091ac41ac0d402b0152fd02b015002c014687067033009c04cd600ce0660138099fc0f005f02c015e0a3aa808a043021381828fa083f014607ce046af02d01580a9c08d5e0d702d0153a01bb4147ac019c0ae02700bafc08003f81d80bc04f01b80bfa083f812607e,0xfdf0f960f300ee40eb20e760e2d0dd60d8d0d290cdd0ca10c210bbe0b680b2c0ac80a8c0a500a1409bd0974091d08d40859081007c70770072406db068f066a063805ef05bd057e053f051a04f504d004ab04860461043c041703f203cd03a80383035e033902fa02bb027c023d01f401c201aa0178013900fa00d5009600320000) else (if page < 21 then (0x5c010007f03881b009e030008c001f20f407803901b00c805c02a3e41ce0c805802a41480980480212000fc07083781b00d4068033013bf20f2072033c1920b705802bc15a0a204770235781fc0be05400fd540a7044010806e02f013c09a0450180080022004eac70303f81c40de0648c015c0920370100064011d00dda07d036819805bc507802780e004c024007b811abc127ac0cba1c50260123570714098048ba00a204c0062f808003e81cc0d803ced46af03881bc0c804fb802000fa0710370134060011f907903841760b7051027c132092aa8110028013406002000c804401dda8d5e07d03881b40cd7004001fc0e206b02680c00232801c00c0052023004554088013c09a0300100064023d00d5e17e03f81f40c805402781040774e06701fc0b6050027813408c00eaa811e03f817809e03e010007c03201100680122208003881b80a004902280e006002000c8052fc08003f81cc0dc05ebf02000fe07d037016c09e03eed45a705101680ac054e7c6ed8c00e00400190098023c01c80c005a02c81580a80480095d82b414009f04e8216000f907903841b80d006782801257e04001fc0fa06e02f00ec05fd58e0655409701b80c803e01800bc05200e002554088014009a02f01480800230007c83d81c20d505c7903841a80be05d827c13a092047554088014009e045018008002200cf605d82e016e0a604f80dbb51abc0d40660327e03380f806a033019009d980c803501980c804c024554088013c09a04501800a4040011002554088013c09a04501800800220060024d816c03e01c00dc04c013d6211807c83841b205401c00dc04001900a74037681fc0de064027f56381955025c06e03200f806002f0168038009c0c2fc12e07f039010007f03e81900bc04f01f00c005e00ed5e0f203901a80cc064011002800c004aa802f008803c009c20cf057828013e093ed46af09401a80d003801800bc052008880140060020008803800b10028013c060029010004400fda8e071e02f013c07c02000f80580237e04001fc0e604f01f7703781a00cf065021c09dd80c505e02b4154085,0x182b17c7175616e6167515eb159f14f814ac1455140913b2138d134e131c12ea12a0125411f01180110d10c1105d10130fad0f2d0ebc0e220d8a0d400cdc0c900c780c2e0bbf0b760b050aa10a0709a1095708e70874081e07df0789073306b3063305dc054f0503046903a8032802e902a0022001c90165014d00e9009f00490000) else (0xfe07e02b813c07c02080fc03dfc0fc04f02040e204100f7f03f01e009804081c40820189401c409203801800b4052019fe07e02401020710208043f81f809304081c4083c507f83e417c0bb05c02dc12de007d038814009204101800b4052011f003e81c40a004902080c005a02900cd702780e406e032017808203701800bc05a022010007c03201200700127812408a03801800b405202000e806402300070830417c0b80580277fc1f80f9060828c0f8036ba057024008203f01b80426010007102c010406e02d010007c03a019f005b02600e004101ce3407b02f81700b204b00dbfc1f20c105b828f8a0f907981077014007c03001780980400110070022000e106082f01700b0057827ea0130080034016008203e01e00c005202000c8023ab1c0caa812c09401c40d406601e00e006002d014ff033815c07e03881bc0d4064aaa0ae054028812402e01476a3961abc2e00e607202000e2064028013c060029e806ed03f81bc0c802fbf02000fe071033817807c037d620f003876a35785040d406602d015807803801900b40335f812403700c805c014004f2078028813c09203801a80cc06400f7f03f01e00ae04081f008202ed6206a0330193f81e009804081f40820189401c40ce04101b80a4049e40f0051027012407003501980c801c9701c40dc03e01b80bc05200ed006482c015a0a2050024812208ed6207f02f815003f0007d03d01b009a03c01800b404801daa802900c8028013d5cd6355023205c01e00dc060029012008003a01900275638181f40e206d0337f033015807e03e81c40db40070030010006402c014008803801155022005001800bc04001d00880225811e04f00f807803b01800b404802000f8058017e40e106b02ec14009d0490232000f907903841b80cf0500248123e40e106e835813a092ba00a204e0073811a1c19c07f02f81531a02b8150037013e362e882b8150037013f5638185f00fe07d03881bc0775f8120010c680c105880b8059e40ae05102600d406603200b803155022008404001fc0e205e027813408a0300100044009d58e0617003f81f40e204d02280c00230007d03881b809a03001000740239a0bc05802b41540a4,0x191c18b918631800179c174616fd1699161c159f14ba143113da1384132e12a4125b120211c61196111a10b610120f6b0f080eaf0e080dbc0d580d330c990c400bc30b600b2e0ad80a810a0409a0093008f108740835081d0783073706e1066505f2054d04ea0479043003fe03b20373032702c1029c025d01ed013900b900490000))) else (if page < 24 then (if page < 23 then (0xf206a033c1820be051027c13a09204255408802100a004f02280c00400110044001c40dc06802680f806002f013003a000fe07103381780a003e01800bc01d40078030010007403401400880380197403c01d80c805e02000f80580171802c015c06e02901000640237e04001fc0fa07603700f80771e02b813c07c02000f806401d2e037010407c02f015004401d2e03700dc06002f014807c01d7004001c40dc05002481040534004001c4082037016808003f1e02f00ec04001f00b003af808003f81f40e804d01dca00700300148098022005dc06c01d80dc05e02d014ff03381740ae027010407ffc0ae04f024008203f0087f033815c09e027010407ffc0ce04f026009c04101f80637817c0a004f82680b005001800800320110047f03f01e40f005702a014409804902400c804101f00c00400180080038009b60be05e02ec1640aa01d7142000f9073836017c0b805b82ca8007d038810407c03801000476183f81f80f203e017c09e01ff9079039019a0c805e02c015e0ad05482881300900427c83d41e40e406682f81780b805b82c015e0ad05100da800b605402600fa07102080f806002000c7c83c81de0e406683201820ad05482881300900427f83f01f20f207803901bc0d406082f815e0ad0497f02b412604101f807f8a0ff07c82f01700ad049810407e01fc680ff07c82f817009301b4001c20c105f02e015a091e283f01f20f0066830415806002080c00417004001c40dc06c02481140617009403c010007d038812408a04101c00c005a0298c044009204502080c005a02000e8064023e00a804001c40dc049022810407c03c01800a4040019f004001fc0fa071024811408203f01800b405202000ceec03f817c0a804fbe05c02300f004001fc0fa07103201800a8050026012408a04101800b404402000e00663c0f00510248120084038017809e03e010007c02c004e806ed05702000fe07d032015009e04101e00e006002000ff802b814409204801c003e00f0027f03f01e40f005702000fe070032015009e04101e00c004001f00cf4037685f825c0ae04001fc0fa06a032015009e03e018007f9f1c540de04f017eed31a03f81f80f0070830417c0b804f824c0e006402a010407003001075638185c01e008003f81f40e2050022810406002d9601b008a03c01800b400bfc0fc06082f812604c02400eae008003f81f40e2049022810405e02dfe07903841be0d404901f809c01e8003881b009204501c00c005a02000e80640234107802000fa071024811408202d0100074033f80f907903841a80ce06082f814409204201f009c03a01b00b803df80f2070837c1a809203e013803dcfc1fc0fc07902040e2041fe06402f8140093048812008203ffe07e02b010207102080b39f1c540d4066,0x1fb81f3b1ebb1e3e1dc11d451cd51c711c0d1ba91b451ae11a7d1a1919c2196b191418bf1869181317bd175a16c315d1157b150a14a61440138f12de125311af110b10c210440feb0f940f090ea50e000d750cc40c130bd40aba0a08094708d707ff073e06ff06170570051904b6043803c80331029901c1015100f8008800320000) else (0xe284d80ec04101d80dc02d7e03f81d80e205b01d807f1b15541980b6049013006d7003f81c40d806802080bef808003f81f40e806c01dca00ce04901800a4048019bf02000fe07a02b80dc03f1802c015c06e02000c80523c05e02080dc03e0190074b00d804101780b404800c8003881b809202901300463c07f02780bc04001f00d55507f028813807e00e55507e027812407c00f555078033014407002655507f028813c07e00f55507e02b014407c016555064026012404800c7583341600ad052022eaa82b814409801700635881a80cc06402d0152aa83f814409803f0062aa83f819009203f0122aa83f81980a203f0133e41ae0bb05b827c06d7e8b4e0f005401c005118012808003200f003dd828013e09d04602165006801b80bc05a029c9062830413a09904b4a006e02f01680a4011cfc1fc0fc03f01f39f83f81e007e03874107802400e0010ba409c048007002174813c09000f0042e9026012001800855504f026003c018ba409e04c007803174813c09c00f0072e9027013001c00c5a707e03200f8048aaa0fc05701f005d74019809802600639f83f01e007c03855506602b809802ed5e09302d01580a9d041e00a803800a2aa83f815007e0145d007e02600f8018a304801c40a204fe820f005701c005d74015c0900170042e80288120010d5e0f004981c2e8028813c01eba00a204e0073c81740b6059c7c19c08003f81c80dc06402f01500a004f02680f80440120075f81fc08003f81f40dc06402f015007c037011004bf01e40dd06a033c1980be051028013e0920427903901ac0d406403141780a004f8274128092b604001fc0ec06e02f00f8070037019005a000ff07c83c81dc0de06a02ec15e092,0x13ac135512fe12a5124e11f711a0114910f2109b10440fee0f970f4b0eff0eb30e670e1b0dcf0d860d3a0cee0ca20c560c0a0bc10b750b2b0ae20a980a4f0a0509c609870948090908ca088b084c080d07ce078f0750071106d206930654061505d605970558051c04dd049e046c043a040803d603a702db0236019f0108007e0000)) else (if page < 25 then (0x504100071037012408a030010004401de008003e81c40dc06801c00b4052008a8034014006002901200800320110076e02f00f806002f013008003e0160075701a007603801b80c005e02d014803a4007002d014809804001d0088038011fe0f907903901a80cf06082f8144092ff07c83b81c80de06a030417c0a20494a023009801800a404c02000c80580236c07602f013c07c037014807c032011e205c02680f005a0290100074035fc0fa07a038813407802d0148076800dc06002f00f806402801100471036013407802d0148080022008fa05002680c004001d00c8044011d58e0617c03f81f40e807103300ee2208003f81b80ae03e010007c01dda8d5e17004001fc0e204d0148047400f006e03001780b40540290067141f20eb06a02ec16e0ad04f824a5010007c836017007501800a401155025c06e01f00bc05a0290070012000ff07d83e41d60de06a02f81252903580f807803001780b404c024dc06c01f00f006e02f01680a8053780b003e010007c0320160070022b80fe04f01800bc05402000f806a0008203b01c00bc05a0240100032aa01f40e204d0180074032011aa812801800a404c019005001b8812406e02d014808002200cbe02000fe07d032811407803b9701fc09e03e01b80bc0520119701b809e03e01b80bc0520119701c40ce03e01b80c005e02aa801800a404c02000c805800bfc0fa07403881b009e03b00fff83841820bc05c02c013f3605b0104076037013005ae0080038819c0a002f014ca006e0300148090032007aaa0f2078027812407000f5d22aa83c013009203800625806c01800b404801d008d5505402881300920140062aa82a014409e014008803d2801b80bc05a02900c80465007102480dc05e029008cb00d804d01e00b4052011cc05401a80cc06402600a3c019807002d01580a804cf006401c00d406603201231b15541e00ae04901c005d9c0cc03501980c804e0267803380e006a033019009d7c03f81f40e807103580f25006802480dc05e029008eb02aa83f819c09203f013a3807d026808003a019008ca00d003701800bc05202494012406e03001780a40491c02e00ec04001f00e80323807d026808003a014008dc00fa07103701a00a0030,0x197f190118841807178b170e1691161415971519149c142d13be134f12e0127111fe118d111a10ab103a0fc90f560ee50e740e050d960d260cb60c500bea0b880b240ac00a5c09f80995093308dd0886082f07d8077f072606cf0676061d05c6056f051804c2046c041603bd0367031102ba0263020a01b3015c010500ae00570000) else (0x1c507e03e41e00e106683041600ad054028814209202080c0041f80f9078038419a0c10500104060020d106683141820ad054d7e08c04401c20c805c024c07003001780a404001f00e8064023f20f006703341820b005702b41520a204c024812007f024010407c03001000639f83f81f80f207802040830007102c014008203e01800800320110070022000fe06e02f010407c03b01c00c005e02000f803bf01f20f0070833418204101f80c0041fe0f907903901c20d406082f815e0a20496402e816c0ae024010407f900b6057027809004101fff032015c09e024010407ff80f9078038419a0c10248104060020fe057027813004101f8062000f907803901c20c805c02a01400990480213ab1c0c1cc0e40330192400dc05001f00dc05e029010006402200e8c03c015009c04801c00b003700f8066e810007a02080ec06e03001780b40414009e03801b80c003e01900a0044011c0c2fc17c07901fc0fa07102f00f80777e0aa80f906482dc15a08400c8044013e00ec07002d00f807403201600880226c12805b01d807c03701800a404c008,0xcad0be10b640b1b0a4d094e08f5085e07ba073d06b3065d060705b1053404de044603fa037002f2027501f9017900f9007e0000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1625 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<8537 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank) i else 0x200000000000000000000000000000000000000000000000001201000200002002000121060004000000000000000000020001000100000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<8538 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<8538 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<8538 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<8538 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<8538 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<8538 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<8538 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<8538 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<8538 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<8538 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<8538 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<8538 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<8538 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<8538 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<8538 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<8538 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<8538 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<8538 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<8538 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<8538 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<8538 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<8538 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<8538 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<8538 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<8538 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 25, refAt (1600+i.val)<8538 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1625) : refAt i<8538 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<8538, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1625) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<8538, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1625
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6eb0388c2d3c1141024384b98090e04f60243813e8090e01760243812a8090e03da0243837c8090e0486071181b081c460126071183b480dba048709730121c09ec0487027d0121c02ec048702550121c07b4048702330121c2b6c048706f90121c090c0e2308cd0388c1c3c0e23071103fdc06640ff706e703fdc08940ff7086d03fdc27740ff7083503fdc1dec0ff7077d03fdc28c40ff708ab03fdc31cc0ff7074103fdc235c0ff7073d03fdc1cdc0ff701bd03fdc1bbc11910711837c81c460466071180f681c4612e60711813d81c4604fa0711805d81c4604860711846681c460e1e0711812a81c4615d20711805081c460146071180f581c460e0a0711837881c460df60711838881fee0efa07fb811281fee0e8e07fb82e381fee0e7603e683a3c02340e8f009302ef41cee086a073b82ba81cee0b96073b816b81cee02320b0e8388c09540e2302330388c25cc0e230adb0388c09f40e2306f90388c07dc0e230a7d0388c1c040e2308650388c1de40e2306bd0388c1adc0e2306b90388c31cc0e23089d0388c0a8c0e2308d50388c1b9c0e23071f041a41c3e04aa070f812c81c3e0652070f80cc81c3e0df601ea8121c25cc0487027b0121c09f4048700bb0121c0954048701ed0121c08cc04870adb0121c1be4048706fd0121c090c0e1f01990387c07a40e1f02590387c1b9c0e1f02250387c20d40e1f077b0387c1df40e1f0a310387c22ac0e1f07410387c1c040e1f089b0387c1ba40e1f06cd044c4090e12e60243813d8090e04fa0243805d8090e04aa024380f68090e04660243837c8090e0e1e0243812181c460b8e0711804d81c4601260711831e81c460bda0711811581c46044a077c8387c1be40e1f09730387c09f40e1f02330387c1c140e1f02550387c0f9c0e1f07030387c024c0e1f022b0387c250c0e1f022503be41c16042a0705824f81c160f020c928381c0f9c0e07009b02094127e042a09508121c1bf4048709730121c09ec0487027d0121c02ec048700a10121c028c048702550121c07b4048702330121c2b6c048706f90121c090c093f049f0381c08ac0e0707490381c1df40e0707810381c07f40e0701fb0381c1cd40e0702230381c08940e0707790381c21940e0706e70381c06340e0708a30381c1d440e0706d3049840636031a070380ca81c0e125e070385c681bda0dcf06e70381c024c0e070099024841b9e091206e7804a816a2045706fd0115c08cc045709730115c2b6c0457027d0115c1be4045708390115c07dc045707010115c2194045706bd0115c1ba404570c710115c31cc0457089d0115c2354045708b10115c1de4045707210115c1c7c045708a70115c20d40457022b0373c1cec0dcf06f70373c1cc40dcf0b8d0373c068c0dcf074f00e14127e04f6049f813e8127e0176049f812a8127e15b6049f84fb8127e04b2049f81948127e0c4e049f80038127e01f2049f824f81b9e0f0206e780fd81b9e04be06e783bc81b9e10ae06e780ca82d52093f027b024fc09f4093f00bb024fc0ca4093f0259024fc2b6c093f01f7024fc1c04093f0857024fc28ec093d0627816b8189e013602fc824fc09ec093f027d024fc02ec093f0329024fc0964093f09ad024fc2034093f00bf024fc2b6c093f0007024fc03e4093f036d024fc1734093f0457024fc1904093f07a9024fc2f44093f066b024fc2a84093f07ad024fc21a41491036d812a80db615b6036d804b80db60136036d82d480db6179e036d837580db618b2036d838680db60e62036d80ca80db6169e036d812f82d520653032901b6c173406db008d030840ca601220329804d816ca0547089d0151c2364054708d50151c22c4054708a30151c1c840ef1025980fc80966095a0259804d8122203f3009900fcc02740b9901f78388807de0e1e0a7c80fac1c0c03eb070500fac22ec109101ed8133807b612e601ed856d807b604fa01ed813d807b604b201ed80f6807d603ee01f580fc807d6166e01f5864b807d6194201f58657807d6033201f580cf807d6033601f580f4807d6033a01f58426807d613ea01f581b6807d60dce01f5853d807d60ffe01f58404807d6111e01f5811c807d603ea02a381c380a8e071602a3819480a8e066202a3818b80a8e050e02a384a280a8e02fa02a3834480a8e0f0a02a380578220203eb026700fac25cc03eb0b3700fac32bc03eb01e900fac0db403eb06e700fac2b6c03eb09f500fac09f403eb027b00fac07dc03eb019f00fac067403eb01ed00fac07e403eb0a7b00fac1cc403eb0bdb00fac1bf403eb0a8100fac1d1c03eb026d00fac093403eb0b4900fac2d0c03eb0cad00fac325c03eb019b00fac213403eb01e300fac066403eb0ca100fac096403eb0a6500fac203403eb0a4100fac07d4054706f90151c1d34054709570151c1fec0547026b0151c16ec054702ed0151c0a8c093f0689024fc32a4081102a3865380a8e0546049f80548127e0b7a049f85df8127e0c4a049f82508127e016e049f80138127e027a08ee8176c219418e102a3865380a8e015202a3805b80a8e029602a3824f80a8e05aa02a3815180bb605da062780138189e025e08ee82ddc25cc0b77027d02ddc09ec0b77027f02ddc21840411049f824f816ee01ea05bb8491816ee11ea05bb8351816ee02560ad0824fc16ec093f0627024fc127c12f7001d04bdc04b411dd036d813380db612e6036d859b80db6195e036d80f480db613ea036d80ce80db603c6036d80cd80db6033e036d80cc80db61942036d864b80db60dfa036d813e80db604f6036d80fb80db603da036d812c80db60466036d856d80db60df2036d865880db61106036d81c380db60ede036d81c580db612f6036d819480db60662036d818b80db6050e036d853380db60d0e036d84b780db6123e036d83c580db60cd6036d83cb80db60156036d805680db6129e036d847280db61956036d812f80db60056036d84cf80db614fa036d85a380db2196302670658c25cc19630b370658c32bc196301e90658c27d41961) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1ad8375806b6179e01ad83ff806b60e1a01ad8515806b6035a0b508447c0244111f060f0447c150c111f0b2d02c24220604f60881813e822060176088184248220603ee088183808220610720881812a8220615b608818212822060e2208088424c0bf4109305990424c190c1093055d0424c03e415dd0809804e82026012e04908212c1fec084b009d0212c120c084b02a50212c12ac084b04250404c0464161d07ff837581ffe044e07ff811481ffe0e6207ff838681ffe03520b5083fdc0bf40ff7059903fdc190c0ff7045703fdc0464161d07f9804e81fe6012204988388c09f40e2306cd0388c1ae40e2308e10388c234c0e230a990388c1c840e2302110388c08a40e2307f90388c231c0e23) (ReplayFast.packedGroup 2 0x234e04aa08d3831e8234e013a08d380488234e012e08d382548234e0c1a08d380d6817b21103027d0440c07dc110309f70440c09ec110300bb0440c095411030adb0440c2124110300910440c025c110308810469c223c11a701ad0469c14dc11a705f10469c2cb40af9))))
def a0 : List (Nat × Nat) := [(198,0x7a03c81b60d405e02e016c0a404f826c130084), (214,0x7c83c81c80d405f02f01760b805b82c415e0a204f8248074036), (246,0xfc07c83c01c20cd0608104060020), (250,0x8003f81c20d5068033818a09e), (251,0x10007c83c01c80d506403141700a8), (252,0x3f81980ae026010407e01f), (277,0x3fc1f20f007203841980c806082f815a0a80500248120041), (289,0x1f80f907803841900c105702a012004902080fc060020), (300,0x3f81980ae04f013008203f), (337,0x10007c83c81e00e106f03381980c805f02b814009f0490240114086), (374,0x3fc1f20f207703901c20d406082f8144092), (404,0x3f81980ba057013008203f), (438,0x1c508003e41c80de06a03301760b805702b41440a004f82480fe050026010407e0300100064022008), (530,0x1fc0fc06602b013c09c04802000e204c024811408203f01c00c0040019), (591,0x3e41c20c505c0280132085), (733,0x3c81dc0e106a034019e0ca060824811c041), (787,0x7f033015c090026010407e010), (883,0x33016c0ae04f013008203f), (897,0x7f033015c098026010407e018), (898,0x4001f20f0070832018a0b80540280132090), (903,0x4001fc0e106603041700b0057013008203f), (904,0x7142000f907903c01c80e106402f81780b805b82a014009e04e8250124085), (925,0x7e033015c0ac04e0240100071026012408a03801800b8040019), (931,0x3301740b6026010407e02f), (1020,0x33017409e03f813008203f), (1021,0x7f03f01980ac04e024010007e038813009204501c00c0040019), (1023,0xf907b83c81c80d405f02f01760b7057828812403a), (1028,0x33016c09e03f813008203f), (1060,0x1fc0fc07803301580a804801f80e204c0248104060019), (1088,0xe284001fc0fc07c83c01c80e106603201780b805882bc1580a80500248120080038812408203f01c00c0040019), (1095,0xfc07803301740ac05402000fe071026012408a04101f80c0040019), (1129,0xfe07c83c81e00e406a03301780b805882bc144092038013008203f)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2330248c25cc09230adb0248c09f40923027b0248c1be40923088f0248c1ca4092307270248c1df4092307810248c07f4092301fb0248c088c092302250248c0854092307790248c219409210737812a81cde0e6e073d84ad81cf606c2073d804c80cd20e6f019f039bc09540e6f0233039bc25cc0e6f0adb039bc09f40e6f027b039bc1be40e6f0737039ec1ca40e7b077d039ec1e040e7b01fd039ec07ec0e7b0225039ec1de40e7b0865039ec1b9c0e7b05a9039ec214c0e7b0195045141cde04aa0737811981cde0df20737859c81cde033e073784b981cde15b60737813e81cde03ee0737838081cde10ca0737835e81cde18e20737836b81cde0dce073782d481cde0e9e0737837d81afa0b53074702d4c16cc0b53008b02d441b5e044a06d7843681b5e106a06d783a081b5e0e6206d7839e81b5e0e6e06d780de81b5e0dde08c880c1c09540307023300c1c1be4030700a100c1c2ce40307097300c1c09ec0307027d00c1c02ec030700a300c1c07b403070183036bc0e4c0daf076f036bc1dcc0daf0399036bc0d3c0daf039b036bc2cb406350183812a8060e04660183837c8060e1672018380cf8060e12e60183813d8060e04fa0183805d8060e15b60183836b8060e0ed6018380d98060e0df6018384c98060e0306074583b081d160e020745839281d160efa074583c081d1603f60745810881d160ef20745849d81d160e460745842b81d1611460745845281d160326074580c281d320e4707f90391c18440e47008f025641c0603ee070080c1c1b2c0307082300c1c1b340307049f00c1c271c0307025b00c1c060c0e4707f90391c104c0e47063d0391c16640e4706430391c2bbc0ab906d7812a81b5e046606d7837c81b5e167206d780cf81b5e12e606d7856d81b5e04fa06d7813d81b5e04b206d7819481b5e0e9e06d7837d81b5e13e206d7835f81b5e0f0206d780fe81b5e03f606d783bc81b5e10a606d7842b81b5e032a08a2835fc09f40d7f01f7035fc1c040d7f0857035fc1adc0d7f06b9035fc127c0d7f0977035fc069c0d7f0243035fc1de40d7f08c1045c4090e0e0e024380ca8090e1262075080d3c21b4034f06eb00d3c2f3c034f070d00d3c0654034f0b5100d3c0714034f0745049b4028612e600a1813d8028604fa00a1805d8028604aa00a180f680286048600a1844080286014201a781a78069e072601a781448069e0ede01a7846c80e62014309730050c07b4014302550050c090c014308810050c09ec0143027d0050c02ec014300a100d3c08cc034f0adb00d3c1be4034f01a7035fc223c0d7f0729035fc1c9c0d7f077d035fc1e040d7f01fd035fc07ec0d7f0223035fc08940d7f0779035fc21940d7f01af035fc08540d7f0ae9035fc12440d7f0199035fc081c0d7f0b81035fc087c0d7f06bf036bc164c0daf040d036bc0bdc0daf0557036bc114c0daf0aeb031841afe0bbe06bf804a81afe090606bf823b81afe054a06bf846c812aa0bbf086702efc14dc0bbf05f102efc23640af90491812a8124603d60491837d81246040e049184ff81246114a04918451812461262049180c9812460dae04918448822fa040f01e50103c177c040f0095024c40796011601e5804781242035f097300d7c2b6c035f027d00d7c09ec035f088f00d7c07ec035f086500d7c1be4035f023300d7c1e04035f077900d7c1df4035f022500d7c088c035f073500d7c07f4035f074900d7c1c9c035f072500d7c1ca4035f088100d7c0794035f01e900d7c1c14035f020700d7c24bc035f06f700d7c2e34035f074f00d7c08b4035f0b8100d7c06bc0d7f021f035fc070c0d7f089d035fc1c8411a9020780f48081e03ca020784b98081e15b6020784328081e04660207813e8081e04f60207854c8081e12b20207844e8081e0eb60207813f8081e043e020785c08081e1152020784a08081e0e46020784138081e040e06bf844981afe0d7e07828447c08cc111f09730447c2b6c111f027d0447c1be4111f01f70447c1c04111f06bd064f4220604660881837c822060dfa088180d88220615d2088080d3c090c034f097300d3c09ec034f027d00d3c02ec034f00a100d3c028c034f01ed00d3c08cc034f06f900d3c069c111f01990447c066c111f01e90447c079c111f019d0447c2204111f088f0469c18f411a7009d02544223e135e088f83ce8223e0f32088f83ca8223e0f22088f82128223e07c2088f82088223e07aa088f846c82eda1103027d0440c09ec110306e90440c1ccc110301fd0440c1cd4110308990440c225c110306d9041641ba603ee06e9838081ba60dd20881846f822060d9a088180d0822061136089880d3c25cc034f027b00d3c09f4034f00bb00d3c028c034f025500d3c07b4034f023300d3c1be4034f070500d3c069c110301eb0440c1bec110306fd0440c2204111f063d0447c02440c19088184d7822060f3a088183cc822060f2a088183c8822061102088f81f08223e0822088f81ea8223e11b20bb68440c223c109101a7837c8069e12e601a7813e8069e046601a783828069e13ee01a781218069e04f601a7805d8069e014201a780518069e04aa01a780f68069e15b601a780f28069e036201a784408069e0e4a01a783a48069e0efa01a783c08069e03fa01a780fd8069e0e6a01a781088069e0ef201a7849d8069e034e08d3831e8234e013a08d380488234e095208d383068234e13fe08d3842b8234e032a08a280d3c25cc034f027b00d3c09f4034f00bb00d3c26bc034f079d00d3c1e64034f079500d3c1e44034f01a70469c0f8411a704110469c0f5411a708d905db4069e12e601a7813d8069e04fa01a7805d8069e014601a7812a8069e109201a780488069e111e01a783758069e0ebe01a785a88069e125e01a780d38234e11260a9c8440c09f4110307050440c27dc1103027b0440c02ec110309af0440c1e74110307990440c1e54110307910440c2b6c110301f70440c234c110308810470c0f8411c304110470c0f5411c30bb7046cc03e415e1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2d5039bc21140e6f03e5039bc001416a905b18311816c60c1205b1804d816c20c47008d0311c02440b850603812a8180e0466060384b98180e15b60603813e8180e04f60603837c8180e0c46060381c18180e013a060380488180e012e0603804d8180e093a0603830181cde0bca073782dc81cde03320737837d81cde0dd60737852d81cde03d6073780c181cde0e92073780fe81cde03f60737839a81cde0dee073784ff81cde145e092e80c1c07dc035900a1812a8028603da00a181198028612e600a1813e8028604f600a1837c80286017600a180508060e033e0183859c8060e03060737839b81cf60ed6073d80d981cf60df6073d824881cf612b6073d81bc81cf6011e03348248c09540923) (ReplayFast.packedGroup 2 0x737856d81cde19320737842b81cde0b620737831181cde04aa0737843681cde0dd6073785e781cde18b20737838681cde0e62073780ca81cde169e073780e281cde04be0737838f81cde12b20737812d81cde0e6e073d804d81cf605e6073d820481cf60aa6073d800282d520e6f))))
def a1 : List (Nat × Nat) := [(80,0x7e03e41e00e1064030415004902080fc060020), (193,0x8003e41e40f0072032018a0be05e02ec1700b705882bc1500a204f8248074036), (211,0x38a0f9079035017c0bc05d82dc15c0ac04f824811403a), (215,0x3fc1f80f907803841980c806082f81620af0540248120041), (242,0x33016c09e026010407e03b), (259,0x3301740b604f013008203f), (289,0xde06d82f81760b6050027c130086), (584,0x7f83e41e00e106603201820b005782b01500a0049013008203f), (724,0x3301740b6057013008203f), (728,0x3f81900ba057012008203f), (751,0xfc078033016c0ac05402400e204c024810406c030), (769,0xfe07c83c01c20cc06403041500a2026012008203f), (785,0x3f81900ae024010407e03b), (863,0x38a10007e03e41e40f007203841980c805f02f01760b805702b01500a004f824812203a), (875,0x1c508003fc1f20f207783901c20be05c02dc144092), (884,0x2000fc07c83c01c80cc06403141780b805802bc15a0a8), (896,0x2000f907803901980c806282e0150084), (913,0x3f81980ba04f013008203f), (923,0x1c508003f81f20e407083501980c805e02e016e0ae05682a01440a004c024812004802080fc060020), (1088,0x1c507e03e41e00e106603201820be05782b4150090), (1095,0xff07c83c01c80e106603201820be05782a0124041), (1132,0xf003e81c409204101800b4052011)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x287814380dde095a0377824480dde17660377823b80dde09520377809682cba066308310198c1c4c066307070198c1c5c066308c1045c406de037601b780db80cc60dde0331849c80cc60e7208c88143c27dc050f09ad0143c2034050f0a410143c329c050f02750143c089c050f02290143c24e4050f070d0143c20c4050f02610143c06fc050f06ef0143c29f4050f025f0143c060c050f040d0143c155c050f063d0143c306c050f0b230143c002c050f002d0143c041c1899018383458060e0326018380888060e0306028780508104a032702c500c9c14a4032703d500c9c03e40327000700c9c00741949018383458060e0d0e018380888060e0152018380ba8060e0142018381f38060e08220183809682dc20143000b056a4021603da00858119802160df20085812a802160142008580428060e0306019381438064e0ed60193837d8064e0326033184ad80cc606ee0331804780cc20327023300c9c1be40327025500c9c1dac032706ff00c9c1bec032701b300c9c2ce40327019f00c9c028c0327097300c9c2b6c0327027d00c9c09ec0327088f00c9c1ca40327077d00c9c1e04032701fd00c9c07ec0327022300c9c08940327025f00c9c08540327077900c9c1d840327086500c9c0e1c032708a300c9c22940327019301c5c24c40717089501c5c1b44138d0387817080e1e0b060387830280e1e088a038782ee80e1e108e038785718125a05c3008b0170c023c091d028780c180a1e013e0287812a80a1e12e60287837c80a1e11020287817080a1e070e028781a680a1e0ede028781c580a1e050e044b81c18112e0232044b848f8319205c309730170c095405c301830170c220405c3009f0170c028c05c302330170c09f405c306f90170c223c05c301af0170c1df405c307810170c2ba405c302250170c097c05c302150170c0b84089701990225c112c090307450240c02540901044b830e8112e0b0e044b8225812460806049182f28124615c6049c8170c1be405c302330170c25cc05c3027d0170c095405c301830170c223c05c307810170c085405c3077d0170c089405c301af0170c220405c3009f0170c124405c301eb0170c1d1405c306fb0170c022c05c10183812a8060e0466018384b98060e15b60183813e8060e04f60183837c8060e08a20183864d8060e193a018380cc8060e0436018383b68060e0e9e0183837d8060e03060603859c8180e0d7e060383948180e0f02060380fe8180e0ef2060384298180e032a08a280c1c08cc030706f900c1c09540307045100c1c326c0307019900c1c3274030706fb00c1c07ac030701830466411460466045184b98114615b60451813e811460df2045181128114610da045184ee811460efa04518518811460ed20451836b80bb20307025500c1c08cc0307097300c1c2b6c0307027d00c1c1be4030706fd00c1c1024030701830228c066408a301e90228c326c08a309f50228c089408a3077b0228c1df408a306d70455410260d760409843881c02030706f900c1c25cc0307027d00c1c08cc0307070500c1c095403070adb00c1c09ec0307022b00c1c1df40307078100c1c07ec0307022500c1c1de40307086500c1c326c03070c9d00c1c06540307024300c1c1d44030706d304514021601420085804f8021601460085812a8021603da008581198021612e60085813e8021604f60085837c8021603060085859c802160812008583b58021603660085837d802160dfe008584c9802160c060085806280216018600858042811460b0604518302811460a8204518304811460c0e045184d181146088a0451800a81146023204518338811460f5e0451807f8114618d204518481811460f4204518635811460d3a045180b78114602aa045180a38114610360451808782f5a010b00910042c18bc010b062b0042c154c010b058f0042c1144010b011d0042c19c4010b00ff0042c2abc010b0085063541026033e0409812a81026160a04098119810260df20409859c8102612e60409856d8102604fa0409813d81026193204098311810260b620409837d8102613e20409835f810260f02040980fe8102603f6040983bc8102610a60409842b81026032a08a280c1c02840307009f00c1c0954030701ed00c1c25cc030706f900c1c27dc0307060300c1c1cdc0307088100c1c10240307018303b9c0e1c0ee7034d03b9c1dbc0ee7038b03b9c0a1c0ee7011903b9c247c18c90409804f810260332040980ce8102609020409804e810220307097300c1c09540307088100c1c27dc0307060300c1c027c0307023300c1c2b6c0307027d00c1c09ec030706f900c1c1c140307040900c1c02440307009700c1c0b840307009d00c1c1bec030701eb00c1c12040307074500c1c1bac0307018303b9c1d240ee701fd03b9c07ec0ee7073503b9c1bdc0ee709ff03b9c28bc125d074582bd81d1607de074582f381d160bd20745843381d1612aa0745808c81d16000a0c648240c26cc090307990240c1e54090307910240c128c09030bb30240c1284090304750240c2ee40903048103a2c04740e8b0005063240b860b0602e1817081d160c0a074582a081d160c0e0745842381d1602320745800283192081302f30204c18bc0813040903a2c18ac0e8b055303a2c163c0e8b011d03a2c001418c9073d825281cf6092e073d804e81822094b00910252c023c09490737805081cde04aa073780f681cde0466073784b981cde0df20737864c81cde03320737831181cde0b620737837d81cde03d6073783ba81cde119a073782d881cde0c460737864c81cde13ee0737812a81cde15b60737813e81cde04f60737839b81cf60e4a073d83be81cf60f02073d80fe81cf603f6073d810881cf60ef2073d842b81cf61276073d80ca81cf60dd6073d845181cf60392073d8425820a20e6f05b1039bc09f40e6f0705039bc32640e6f09f7039bc09540e6f0adb039bc07dc0e6f0701039bc215c0e6f06b7039bc28ec0e6f0737039ec090c0e7b0779039ec23041171) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x19301c5c0444071700a101c5c0f9c07170bb701c5c104c0717001d01c5c04b41569033184d780cc60f3a033183cc80cc61372033182f980cc607e2033182f680cc612aa0331809682cba050f027d0143c1c04050f06b70143c07dc050f08390143c1c14050f0adb0143c09ec050f00bb0143c26b4050f080d0143c2904050f0ca70143c0304050f00bd0143c21b4050f07110143c0cc4050f01b70143c089c050f09390143c06fc050f028701c5c1bbc07170a7d01c5c097c071706eb01bbc16cc06ef054301bbc0b8c06ef084701bbc126406ef060d01bbc007406ef00f901bbc00241949028784d680a1e101a0287852080a1e194e028784d780a1e0f3a028783cc80a1e0f2a028783c880a1e0d16) (ReplayFast.packedGroup 2 0x44b805c8112e0166044b84d78112e0f3a044b83cc8112e120e044b84618112e0cea044b85488112e00e6044b801582ea2066305f10198c1a4406610445835c8111611360445849a828020717068501c5c02a4071700b701c5c26bc0717079d01c5c1e640717079501c5c1e440717))))
def a2 : List (Nat × Nat) := [(66,0x3f01f20f007083201820a802080fc060020), (80,0xa804c02000d0058024810407c03c01800a4040019), (193,0x3f81f80cc05702a013009004001d80e2058026012408203e01d80c004001f), (201,0x6602b815009804802000e2058026012408203e01800a004001f), (219,0x4001f20f605f02e016e0ae054025810c036), (323,0x1c508003f81f80f907803901c20cc06402f81780b805b82b81500a004f024812004902080f8060020), (368,0x32016c09e024010407e03b), (408,0x1fc0fc07803301900b605702a0130080026012408a04101f00d8060020), (443,0x1e00cc06402e815c0a804f026012008002c013009204101f00e8060020), (451,0x3c01980c805d02d815809e04e0260100058024010407e020), (453,0x1fc0cc05702a013009004001c40b004c024810407c03c01b80c004001f), (516,0x4001f20f0066032018a0bc05c02b4150093), (546,0x3f01e00ea072033018a0bc05d02b815a085), (549,0xa0833016c0ae05402600ec06802600f807003701800a403e008), (552,0xff07c83841820be05b82b8150041), (594,0x3f819009e024010407e03b), (926,0x3f81900ba04f012008203f)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x345808c80d160d120b0e8083c1e0414f900fb80868064a001309f70004c25cc00130adb0004c07b40013027b0004c09f4001300bb0004c26b40013080d0004c290400130ca70004c26bc0013079d0004c1e64001307950004c0304001300850004c08cc001306f90004c1bf4001304090004c041c001301990004c1c14001300cf0004c03ec001307810004c07ec0013025f0004c1de4001308570004c0024068b02c501a2c130c068b03450247c1f8c091f05290247c0f54091f00f90247c001c091f07db0247c3294091f078b0247c1eec142500098086800260d22000983458002605f600098208800260c1e0009807c800260012048f80ca82d52021b01110086c1a1c021b09af0086c1e74021b07990086c1e54021b07910086c02a4021b00a10086c052c021b03e70086c2edc021b04130086c04b4021b00f905b4403ee04f600fb813e803ee017600fb8060803ee15b600fb84d6803ee101a00fb8520803ee194e00fb84fb803ee0e0a00fb8067803ee081200fb84d7803ee0f3a00fb83cc803ee0f2a00fb80fb803ee0e0200fb842b803ee0d9a00fb807d804360662010d834280436036e010d805480436021a048f80558123e058a048f82618123e068a048f83f18123e0a52048f81ea8123e01f2048f80038123e0fb6048f84768123e0f16048f83dd8284a036f069100dbc1a3c036f068b00dbc183c036f0bc9022a404360176010d806080436135a010d8406804361482010d865380436019e010d8088804360d0a010d805f804360152010d805580436016e010d80a5804360902010d812080436114a010d811d80436021a01b783aa806de04de01b78500806de049a01b78420806de05ae01b78004823b2021b01110086c0334021b00f90086c028416a500cf82e38033e0c7600cf82068033e05ee00cf82ab8033e17c600cf83488033e0d1200cf80058033e142600cf80548033e015600cf84768033e019e010d80668028201f7027d007dc102401f70adb007dc07dc01f70857007dc1c1401f709f7007dc09ec01f700bb007dc26b401f7080d007dc290401f70ca7007dc26bc01f7079d007dc1e6401f70795007dc030401f700fb0086c0434036f02c500dbc130c036f055b00dbc1574036f034500dbc1f8c036f052900dbc0f54036f069100dbc04b4036f07db00dbc1a24036f00a900dbc31fc036f078b00dbc1eec1425010d84368043604fa010d8380804360d6e010d80fb804361072010d82048043613ee010d856d8043604f6010d805d80436135a010d8406804361482010d8653804360d0e010d8086806de036e048f81208123e030e048f85c28123e0902048f80548123e12de048f834781152090301110240c1a1c090309af0240c1e74090307990240c1e54090307910240c052c090304470240c0f9c09030bb70240c104c090300f90240c04b416d1044780598111e015a044780058111e124e044783408241a021b027d0086c20e4021b027b0086c02ec021b0adb0086c089c021b02290086c1cc4021b0b850086c3164021b04470086c16cc021b06110086c211c021b068f0086c04b4165d00fb8436803ee04fa00fb8380803ee0d6e00fb80fb803ee0e0a00fb8204803ee15b600fb813d803ee017600fb84d6803ee101a00fb8520803ee194e00fb805f803ee017a00fb842e803ee088a00fb8395803ee04da00fb8450803ee127200fb8143803ee04ea00fb807d80436058a010d82ad804360aba010d860e804360a52010d807c8043602b2010d809680436021a048184888120602ee0c008143c06f4050f06ef0464403ee0d1600fb84d6803ee101a00fb8520803ee194e00fb8343803ee015200fb80ba803ee04ea00fb8114803ee0e1a00fb8130803ee01f6028781f380a1e08220287820980a1e025a0b70807dc1a1c01f700a9007dc05a401f700b3007dc02b401f70111007dc002c01f70a3f007dc028401f70b2f007dc230c01f70a53007dc097c01f700fb0143c1ab4050f08b90143c28a4050f07f70143c098c050f087703d34041e0dfa010784b98041e15b6010780f68041e04f60107813e8041e0176010784d68041e101a010785208041e194e0107805f8041e010a010781198041e0df20107808380a1e0336028780f480a1e033a0287822580a1e0716028780d580a1e0e4e0287839980a1e0e92028780fe80a1e03f60287839a80a1e112e0287849780a1e11320287836c80a1e0ebe093480d5c1c04035706cd00d5c1b3c035708df00d5c22640357073f044d4041e0df2010784b98041e04fa010781198041e03da0107837e8041e0812010784fb8041e15b60107813d8041e0176010784d68041e101a010785208041e194e010780608041e017e0107805e8041e010a010783828041e03d6010782258041e0716010781438041e0e92010783be8041e0f02010780fe8041e03f60107839a8041e04ea010781148041e04be010783bc8041e04c2010780d58041e0306010782068041e0aae0107831e8041e16460107860d8041e0016010780168041e020e0c4c80d5c1bf40357097300d5c09ec0357027d00d5c02ec0357037700d5c1bac0357075f00d5c2d440357092f00d5c06ac1539038b81c580cc2089709af0225c1e74089707990225c1e54089707910225c12b4089704890225c2ecc089704770225c12ac089704a90225c04b408970691059740e2e0d0a038b81c58112e0cfe044b83488112e0ab6044b831d8112e0b96044b817d8112e0822044b800e8112e01f2044b80048112e00560aa281c5c1a14071700a901c5c02cc0717014b01c5c12040717038b0225c112c091f00d30247c0344091f00cd0247c23d4091f07550247c1aac091f06b10247c2af4091f0c1d0247c1efc091f08c30247c1e6c091f0797054941206016604818056812060b8e048182068120605ee048182ab81206007e04818015831ba089706850225c02a40897014b0225c0e2c089700d30225c0344089700cd0225c23d4089707550225c1ac40897044b0240c157409030c1d0240c04e40a51) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1bf83c0806fa091f09af0247c1e74091f07990247c1e54091f02c50247c156c091f09990247c0f54091f042d0247c0464091f0689058740d160d22034583468165a037f011100dfc1a1c037f00fb00dfc02a4037f025f00dfc034c037f00b300dfc1204037f0a7d00dfc230c037f024100dfc1bbc037f024b00df4094e0df2025381198094e0012025384668094e15d2025384fb8094e12e60253856d8094e03da0253813d8094e04fa0253805d8094e135a025384068094e1482025386538094e135e025383ce8094e0f32025383ca8094e0182025380428094e0e0a025380f58094e019e025383788094e04a60345808380d1604be0345808680d16058a034582ad80d161332034581ea80d16085a) (ReplayFast.packedGroup 2 0x984fb8002612e60009856d8002603da0009813d8002604fa0009805d80026135a00098406800261482000986538002601820009805f80026010a00098119800260df200098004806fe119a01bf8574806fe04a601bf80cc806fe033a01bf8225806fe019e01bf81c5806fe10da01bf81a2806fe01f601bf812f806fe091e))))
def a3 : List (Nat × Nat) := [(4,0x3f81f80f907803841900c105f02b81500900248104060020), (103,0x1f80f006602b81500a204c0240100070026012408a04101f00c0040004), (125,0xfe06602b815009804802000e2058026012408203e01e00c004001f), (131,0x10007c83d01e00d806403141700a8), (134,0xfe06602b815009804802000e2058026012408203e01e00c0052020), (213,0x10007e03e41e00e4066032018a0bc05c02c015a0a8), (219,0xfc066028013e08c042813008203d), (323,0x10007c83d81d00be05c02dc14c036), (418,0x1f80cc056013008203d), (453,0x7f03f01e00cc06402d815c0a804c0240100064026012408a04101f00c004001f), (547,0x14103401240700300148080032016), (549,0xfe07e03c01980ae0540278130080026012408a04101f00c004001e), (576,0x5041fc0cc0570260120080038813009204101800a4040016), (583,0x7e03301580a804e0260120080038813009204502080c0050020)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x19900c6c063416a9020d84d680836101a020d8106808560d22021582f8808560f4e021582e5808560c7e0215817d80856007e021583d68085610d20bea8106c0444041b06870106c26bc041b079d0106c1e64041b07950106c1e44041b00a90106c0284041b00b30106c0f9c041b0bb70106c308407e101bf837c806fe12e601bf813e806fe046601bf837e806fe081201bf8115806fe03d201aa8068c08cc01a306f90068c0674037d000980048034612e600d1856d8034603da00d1813d8034604fa00d1805d80346135a00d1840680346148200d1865380346010a00d18119803460df200d1806880836033e020d80d980836042a020d80ef8083603b2020d80e68083603a6020d85c680836048e020d841c808360e02020d8374808360d96020d8366808360d9e020d841180836068a020d84e3808360dee020d812d80836041a0253811d8094e04e60253812980cc6081a0331831e80cc60c1a0331825480cc615c2033182f680cc60c620331805480cc600560331808480cc601620b648129c26bc04a7079d0129c1e6404a707950129c094c0663055b0198c1574066309990198c150c066304770198c155406630119061b4094e068a025383438094e0222025380868094e0152025380698094e0166025380a58094e120e025385b48094e0ce2025382cc8094e025605908123c1c94048f077d0123c1e04048f0211049d40856001202158068808560366021584b98085615b6021580f68085604f60215813e808560176021584d680856101a0215852080856194e021580428085604660215837c808561672021583b58085615d2021581a2808560de2021580838085604be021580da80856081a021582ab8085608a6021583448085600160215805480856015a094e80dac0d14036b09af00dac1e74036b079900dac1e54036b010d00dac156c036b099900dac0f54036b042d00dac1a24036b0b0d005440436068a010d8343804360222010d8054804360142010d805980436029600fa8068c002401a309730068c09ec01a3027d0068c030401a300bf0068c02f401a300bb0068c021401a301ed0068c08cc01a302670068c2b6c01a306f90068c0344021b06fd0086c06c4021b08810086c06ac021b01d30086c1c94021b077d0086c1e04021b0211049d40346135a00d1840680346148200d1865380346068a00d18086803460b2600d1831d80346081a00d1831c803460aae00d18338803460d1200d18005803460f5600d18054803460f6e00d1805680346016600d1805a8034602d200d184838034617ea00d18068806d614da01b5841e806d6111201b58484806d60d6a090e8086c0d14021b09ad0086c2034021b0a410086c329c021b09af0086c1e74021b07990086c1e54021b010d00dac0b14036b04c300dac156c036b055d00dac2664036b03d500dac123c036b00f900dac1a24036b024700dac02a4036b00ad00dac052c036b0169059440436068a010d84d680436101a010d852080436194e010d8343804360222010d8054804360156010d8059804360296010d807d804361092010d800580436165e010d857c804360142010d82238043614a6010d846180436023e010d8092804360b2a010d816780436019a010d83308043611c6010d8476804360cc60a148004c25cc0013027b0004c09f4001300bf0004c02ec001300850004c07b4001302330004c2b6c001306f90004c0024021b019f0086c06fc021b010d00dac1bf4036b0b3900dac06d4042b01ab010ac1c94042b0727010ac1ccc042b077d010ac1e04042b0735010ac225c042b0899010ac0844042b06d9010ac24ec042b01cb049a406fe042a01bf824f806fe0f0207008086c0d14021b09ad0086c2034021b0a410086c329c021b010d00dfc171c037f059300dfc18ec037f040d00dfc18e4037f055700dfc19c4037f068900dfc1eac037f00a900dfc1edc037f00b300dfc02d4037f0bf500dfc29b4037f083d00dfc015c12110183843183152021b03450086c26bc021b079d0086c1e64021b07950086c04340307055b00c1c15740307099900c1c14a4030703d500c1c2c4c0307068900c1c052c0151010d81a2804360d0e010d8054804360166010d80a58043601f6010d85978043615f2010d82cc80436025a0574807dc1a1c01f703e1007dc2ccc0821000984b98002615b6000980f68002604f60009813e800260176000984d680026101a0009852080026194e0009806080026010a00098119800260df2000984fb80026001200fb80f0803ee03be00fb80f1803ee0e0a00fb8067803ee01f6010d80ea804360662010d80868060e0356018383928060e0efa018383c08060e0422093a8086c1a14021b09af0086c1e74021b07990086c1e54021b03450086c02a4021b014b0086c0434030702c500c1c156c0307055d00c1c26640307052900c1c03e412b9010d8342804360152010d8059804360222010d80868060e01a6018384838060e1186018383388060e007e0574807dc25cc01f7027b007dc07b401f70085007dc09f401f700bb007dc030401f70adb007dc26b401f7080d007dc290401f70ca7007dc27dc01f706f9007dc08cc01f70009007dc078c01f70705007dc033c01f701df007dc078401f700bf007dc112c01f7038b007dc072c01f7086d007dc03ec0307077d00c1c1e040307027500c1c097c0307018301bb403ee017600fb805f803ee071600fb8060803ee13ee00fb8067803ee135e00fb83ce803ee0f3200fb83ca803ee017a00fb80d5803ee068a00fb807d806fe04be01bf8069806fe01a201bf8066806fe14fa01bf8377806fe04e601bf80df8094e0ab6025382ae8094e1332025382948094e0a860253808c8094e025a025380ac8200a037f068700dfc02a4037f00b300dfc052c037f017500dfc1204037f090700dfc230c037f0a5300dfc2da4037f075500dfc19a4037f024100dfc1a5c037f067100dfc092c037f06ad00dfc1ac4037f01b900dfc1664037f059500dfc1614037f07f700dfc09d417f9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x45100c6c09ec031b00bd00c6c02ec031b008500c6c08cc031b0adb00c6c1be4031b06fd00c6c1024031b01bf00c6c1ca4031b074900c6c1df4031b078100c6c07f4031b01fb00c6c1cd4031b027500c6c097c031b077900c6c2194031b026100c6c0634032700a700c9c064c041b05c70106c1034041b02f70106c155c041b05ed0106c306c041b003f0106c2dcc041b002f0106c01ec00e1019384d68064e02fa019382ad8064e0be2019383d38064e0b960193817d8064e0822019380888064e1412019386078064e13160193802882dca031b097300c6c09ec031b027d00c6c0304031b00bf00c6c02ec031b00cf00c6c0834031b02c500c6c0f54031b019300c6c03e4031b000700c6c11dc031b) (ReplayFast.packedGroup 2 0x64e0bbe019380be8064e0b2e019382ad8064e05f60193822a8064e001e0c428069c034c0327050700674034e068a00d382ef8034e091e00d380da8034e0d0a00d380888034e01a6019380548064e0166019380a58064e11860193807d8064e007e073a80c6c25cc031b027d00c6c07b4031b00d100c6c0024031b))))
def a4 : List (Nat × Nat) := [(4,0xfe07e03e41e00e106403041500980248104060020), (104,0xf907803841980c80628304150099), (105,0x3f01e00cc05b02b81580a804e0260120080026012408a04101f00c0040004), (125,0xb804a01f80f006602b0130080038813009204502080c0052018), (134,0xfc07803301580a804c02000e2058026012408a04101f00c0052020), (193,0x55409701b807c02f01680a403e004), (198,0x3f01f20f007083201820be05702b41500900248104060020), (201,0x3f01e00cc05b02b015009c04802040e204c0248104060020), (218,0xfc07803301580a804e026010007102c013009204502080f8060020), (223,0x1fe0fc07c83c01c80e106603201820be05682a0120041), (291,0x8003f81f20e507083141700b6)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbd8015802f600fe00768005c26bc0017079d0005c1e64001707950005c002c017b055b005ec2664017b0529005ec14dc017b0543005ec11dc017b0053005ec322c017b0b67005ec056c017b00b7005ec30ec1839000b81a28002e0d0e000b80888002e021a000b80548002e019a000b80a58002e01f6000b83aa8002e0be2000b808c815f2000f00070005c25cc0017027d0005c07b4001700d10005c00240017027b0005c0304001700bb0005c0214001702330005c1be400170b390005c0d14001700bd0005c033c001701b30005c2484001707290005c1df4001707810005c2ba4001706fb0005c08940017025f0005c034c001705930005c18ec0017040d0005c155c00170be30005c2b84001705ed0005c114c0017060d0005c19c40017000b007cc19ac01f3094f007cc19cc01f300ad007cc2aa401f307eb007cc0584015100d384b98034e04f600d3813e8034e017600d380da8034e014e00d380be8034e0b2e00d382ad8034e082200d3822a8034e001600d3857c8034e00a2094e805ec07b4017b0973005ec09ec017b027d005ec02ec017b0007005ec08cc017b06f9005ec2ce4017b0345005ec0344017b0009005ec26b4017b080d005ec02fc017b00bd0069c021401a70adb0069c114401a700d3007cc171c01f30593007cc103401f30843007cc18e401f30557007cc17b401f3003f007cc19c401f3000b007cc1eac01f30c07007cc1edc01f30051007cc314401f3087f007cc29bc01f3083d007cc1e8c01f30c1b007cc09a401f30261007cc1de401f30781007cc07dc01f308a1007cc1f5c01f3022304634034e01a600f98053803e612e600f9813e803e603da00f98068803e6001200f98228803e604f600f9805d803e6000e00f98119803e60df200f9859c803e6068a00f984d6803e6101a00f9805f803e6017a00f98042803e615b600f980be803e60b2e00f981cc803e60ab600f982f8803e60f4e00f984f5803e60b9600f9831f803e6082200f98338803e6141200f983d6803e6007e00f98005803e615f200f98434803e600a200f98036803e618a200f983ab803e614de00f9841e803e6049a00f98029803e6131600f98134803e60c1e00f98130803e60df600f983bc803e60f0200f9853e803e603ee00f98176803e60e6200f98377803e60e8201c68069c25cc01a7027d0069c07b401a700d10069c002401a704510069c09ec01a700bb0069c001c01a702330069c1be401a70b390069c0d1401a700850069c034c01f305c7007cc164c01f30557007cc2b8401f305ed007cc19c401f300a9007cc02cc180d00d380f68034e12e600d3813d8034e04fa00d3805d8034e000e00d381198034e0df200d3859c8034e068a00d384d78034e0f3a00d383cc8034e0f2a00d3805f8034e01a200d380428034e15b600d38069803e60ab600f984cc803e6135200f98294803e60ab200f981ea803e6023200f983c9803e60f5600f98344803e60f2e00f98054803e60f3600f980a5803e60f7e00f9859a803e6103e083a8069c07b401a709730069c09ec01a7027d0069c02ec01a700070069c08cc01a706f90069c2ce401a703450069c034401a700090069c021401a70adb0069c1a1c01a7010d0069c02a401a7025f0069c033401a7014b0069c1e0401a70b690069c07dc01a707010069c09c401a706bd0069c1aec05d9000784b98001e04fa000780f68001e01a2000780048001e04f6000780608001e0176000781198001e0df2000780038034e03b600d384408034e068a00d380678034e0e5200d383be8034e0f0200d381128034e04be00d38069803e601f2016382c98058e0c76016382068058e10860163817b8058e0aae016385f18058e0bda016383388058e0016016380d78058e15d2016382298058e129e016385548058e00c2016380b1830a201f300d3007cc25cc01f3027d007cc07b401f300d1007cc002401f306f9007cc08cc01f30007007cc033c01f3077d007cc089401f301db007cc220401f3027b007cc02ec01f3017d007cc064c01f30399007cc06bc15d100d384b98034e04fa00d380f68034e01a200d380048034e0df200d381198034e000e00d380678034e0efa00d381128034e04f600d3805d8034e03b600d384408034e068a00d380428034e01a600f982c9803e6081a00f98421803e605ee00f98570803e6035e00f98054803e615d200f98055803e6015a00f985988114a01a706f90069c08cc01a709730069c09f401a701ed0069c034401a700090069c001c01a700cf0069c1e0401a7025f0069c076c01a708810069c09ec01a700bb0069c021401a701b50069c043401a70ae90069c1dbc035d00cf80ed8033e046600cf84b98033e04fa00cf837c8033e111e00cf835d81c02000f09730003c09f4000f01ed0003c0344000f00090003c09ec000f00c10003c02ec000f00850003c08cc000f06f90003c034c000f01dd0003c0784000f01df0003c075c000f01d10003c0634000f00070067c029c019f00cf007cc171c01f30593007cc103401f30507007cc0bdc01f30557007cc2f8c01f305ed007cc183401f3003f007cc308c01f30a13007cc014c01f3006d04784033e0bbe00cf80be8033e0b2e00cf82ad8033e0b9600cf817d8033e095600cf83078033e022200cf800e831da000f00070067c141c019d000781a28001e0bbe000783428001e0152000780558001e01f6000781628001e0a52000781ea8001e08ee0007807c8001e000e01fd800e823b201f7014b007dc02cc01f70685007dc044401f700fb00fec2be403fb044700fec00ac0905018d80d5806360e4e018d8399806360e6a018d844b806361132018d836c824d201a709730069c09f401a701ed0069c034401a700090069c09ec01a700c10069c02ec01a700850069c08cc01a706f90069c114401a7018d0069c233401a70ae90069c034c03fb00a700fec064c03fb05c700fec164c03fb040d00fec141c03fb02f700fec155c03fb0be300fec17b403fb045300fec00fc03fb000b00fec284c18e9) (ReplayFast.packedGroup 3 0x90005c08d40017066d0005c1c04001708e70005c097c0f0100098509828d2000f09730003c09f4000f01ed0003c0344000f00850003c08cc000f027b0003c1be4000f00bb0003c0304000f00090003c001c001701dd0005c0784001701df0005c076c001701d70005c07440017018d0005c002c00a705c70029c164c00a7040d0029c141c00a705570029c2f8c00a70ae10029c17b400a7060d0029c12a400a7003f0029c218c00a700530053c19cc014f002b0053c01dc014f008304784002e12e6000b813d8002e04fa000b805f8002e0176000b80058029e014e00bd80be802f60b2e00bd82ad802f60be200bd82e5802f6082200bd8307802f6095600bd8088802f6007e00bd85e3802f60ce6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb83488002e12de000b83d78002e0f56000b83438002e1076000b80568002e0166000b805a8002e016e000b83cb8002e0f26000b83c78002e0fb6000b83c58002e0f76000b80058014e05d60053859c8014e0b0e0053808c8014e0ce2005384848014e00ae0053802a8014e15a6005385568014e021e09068005c0014001709cb0005c207c0017) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xb80428002e0466000b856d8002e0df2000b83108002e09fe000b81c08002e09fa000b84d78002e0c3e000b82a58002e0706000b830e8002e0806000b83df8002e0b72) (ReplayFast.packedGroup 0 0xb80038002e133a000b84b98002e04fa000b80f68002e01a2))))))
def a5 : List (Nat × Nat) := [(3,0x3f01f20f007083201820a80248104060020), (4,0x3ab1c0caa812e037019007c03001780a4022004), (5,0xfc07c83c01c20c806082f815c0a80260104060020), (103,0x3fc1f20f007203841980c806082bc150041), (198,0x2000fc07c83c01980c806282f01740b805802b815a0a8)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcd825f803360ede00cd8260803360a9e00cd83488033602fa00cd808b803360f2600cd83ed803360d1200cd83d580336015200cd83cb803360f1600cd805680336016a00cd805b80336029600cd83d7803360f7600cd8428803360f4200cd841580336107600cd840f8033610b600cd850c8033601c200cd85e58240a018300530060c25cc0183027b0060c09f40183000b0060c0314018300070060c26740183079f0060c203401830a410060c021401830adb0060c0304019b00a50066c2c1c019b017d0066c1144019b05c10066c1634019b062d0066c1e9c019b05e90066c19c4019b011b0066c1eb4019b08690066c313c019b00570066c27ec019b09710066c043c019b01450066c018c019b08f90066c0384120500c180298030612e600c1813d8030604fa00c1800580306018a00c1800380306133a00c183cf80306101a00c180f68030601a200c180428030615b600c1805e80306016a00c180a580306018200cd82e0803360b1a00cd8316803360f4e00cd8346803360ce200cd808d803360f5a00cd84818033610d200cd8070823ca018301690060c052c018300b90060c02d4018300b30060c1a1c018309730060c09ec0183027d0060c0314018300c70060c2b6c018306910060c045c01830a610060c1eac018300bf0060c1144018300670060c0f7c018303170060c2f74018303e50060c0fbc018306710060c21440183082b0060c2f0c0183003f0060c240c0183065f0060c27bc01830679003b4019e0f56006780a58019e016a006780598019e0d0e006784ce8019e0f3e006780608019e019a006783388019e12ea006784288019e12a6006784818019e00ae006780708019e11e6006786188019e00ce00d3850a8034e000609048066c02dc019b00b30066c02b4019b09b30066c1e64019b07950066c1354019b07e50066c26ac019b034d0066c0d2c019b04d70066c15ec019b07db0066c1e4c019b003f0066c1e2c019b07970066c1eec019b07af0066c1e84019b083b0066c207c019b0a350066c2474019b082b0066c2f2c185d00c1805a80306016600c184d9803060f3200c181ae8030609d200c182738030606be00c183f3803060ae600c184dc803060f1e00c1833880306185e00c183ed80306120600c183c580306001a00c183dd820aa017f0117005fc1a44017f099d005fc1e7c017f00bf0060c0304019b06710066c25d4019b09030066c015c019b00e10066c2574019b0c310066c1ea4145100c1808b80306135600c182c7803060f2600c180968030617f200c183cb8030611e600c18087803060f5e00c1806e803060f4200c184628030602aa0abc805fc045c017f0691005fc267c017f05c3005fc15cc017f0797005fc19c4017f07af005fc240c017f07a1005fc0384017f0b19041d402f60d0e00bd8054802f612de00bd83468163200a709730029c09ec00a7027d0029c002c00a700c70029c001c00a7099d0029c1e7c00a7080d0029c290400a701ed0029c034400a700850029c08cc00a70adb0029c1be400a706fd0029c2ce400a704090029c014c017b0405005ec0bbc017b0385005ec2e9c017b0ac7005ec16f4017b0503005ec1404017b054d005ec1a24017b0005005ec1a44017b07a1005ec1ebc017b0797005ec1e4c017b078f005ec1f6c017b078b005ec1eec017b0a13005ec02ec017b00ab005ec013c017b0079005ec02a4017b0ca7005ec1144017b01bf005ec179c017b077d005ec00fc017b02750640402ee146600bb8070823aa00a706f90029c25cc00a7027d0029c08cc00a701ed0029c1bf400a704090029c2ce400a7027b0029c002c00a700c70029c001c00a709b30029c1e6400a707950029c034400a700850029c014c01770527005dc154401770343005dc1f8c017703d3005dc12fc017702c3005dc130401770691005dc05f4017707db005dc1a24017700f7005dc1e140177078b005dc02ac017707bb005dc284c14b10053837c8014e12e60053813e8014e0466005380f68014e0dfa005382048014e16720053813d8014e0016005380628014e018e005380038014e133a005383cf8014e101a005380688014e010a0053856d8014e00a600bb8228802ee037e00bb8394802ee0efa00bb83c0802ee03f600bb813a802ee044600bb812f802ee0ef200bb805d802f602fa00bd82e0802f60bd200bd8203802f6071200bd8316802f60f4e00bd85d6802f605e200bd801f802f60f5a00bd83c5802f601ee00bd8002802f610d200bd83dd802f614260ad8805dc25cc0177027d005dc09ec017700c3005dc02ec017b00bd005fc02ac017f00ad005fc02cc017f00b9005fc05a4017f00c1005fc02fc019b05e90066c0bc4019b003f0066c0014190100bf8343802fe0d2200be8060c26cc018307990060c1e54018307910060c2f7401830bb70060c03dc146500bf84d9802fe0f3200bf805f80306172a00c18433803060f1e00c185488030600e200c183c980306005e00c183cb80306133600c183d081eba017f00f7005fc0014017f08e3005fc222413dd00bd8343802f6015200bd84b7802f60d1600bd8426802f60c0e00bd80cd802f6139e00bd80c8802f6045a00bd837680712017705c1005dc0b54017703e5005dc1a440177096f005dc03dc01770005005dc02ac017700ad005dc05a4017708e3005dc222413dd005384ce8014e0f3e005384068014e1482005386538014e13ee00538029802ee014e00bb808b802ee12de00bb8055802ee029600bb80b4802ee017600bd85ca802f605e600bd83c7802f6025a00bd85fc802f60f2600bd8479802f6021e00bd83cb802f601ba00bd83d7802f6118a00bd83d0802f602aa0abc805dc03dc01770a5d005dc28cc0177012d05e94029e133a00a783cf8029e0c5e00a781c48029e0f4e00a785d68029e05e200a7862e8029e0f1600a7807b8029e027e00a783dd828ca00a705c10029c16fc00a702d50029c267c00a705c30029c25bc00a707ab0029c1e5c00a7014b0029c1ebc00a70a850029c20ec0f41) (ReplayFast.packedGroup 3 0x3f0031c033400c700550031c003400c70c4f0031c316c00c709090031c09c400c7026b0031c018c00df006f0069c223401a70c230069c25a401a708650069c0bb401a70a8d0069c189401a708a90069c1e0401a7019f0069c2a6c01a7071f03bc40336105600cd855680336158600cd86178033600a200cd803f8033611ca00cd833b801da00af0671002bc02cc00af00b5002bc25d400af00570066c0154019b0c190066c2ab4019b004304824030600a600c184b98030604f600c1813e80306001600c1806280306018e00c1800380306136600c183cc803060f2a00c180f68030601a200c180428030615b600c18060803360a4e00cd82a880336068600cd84cc80336135200cd83f18033607a6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb0029c031c00a700c50029c014c00c700c10031c101400c703850031c210c00c70ba70031c2b1c00c705bd0031c140c00c705010031c153400c7058b0031c1a2400c706910031c1e8400c706710031c047400c707af0031c1e5c00c707930031c1e3c00c707db0031c1e2c00c707bb0031c015c00c700a90031c329c00c704510031c179c00c7) (ReplayFast.packedGroup 1 0x1700070005c26740017079f0005c203400170a410005c25cc0017027d0005c07b4001700d10005c0214001702330005c2b6c0017027b0005c1be40017))))
def a6 : List (Nat × Nat) := [(5,0x7e03e41e00e1064030417c0ae0540104060020), (43,0x15502820f006401c00c804d02400f007003001780b4052019), (51,0x2820f206402d815c0ac04001c80e206c032013409004502080f80780300148080032004), (83,0xfe07e032012409004001f00e204d02400bc052020), (93,0x155022004d02280c005e029010004401c008), (94,0xa003f01900ac04001c409004101f00c0052020), (95,0x1d582f817009603f81e00c805702b010007d038819009a0480228104060029), (102,0x15f8aa80b604900f807003701800a404c0240100064014004)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5384f48014e04c60053807f8014e10aa0a968006c002c001b01df0006c0784001b00070006c26cc001b07990006c1e54001b09730006c09f4001b01ed0006c0344001b00850006c2b6c001b027b0006c003400a700490029c031c00a700c50029c014c00af0527002bc154400af0343002bc266400af09a9002bc1f8c00af03d3002bc12fc00af054d002bc1dbc00af04c1002bc153c00af0691002bc05f400af0117002bc1e4c00af07db002bc1a2400af07ab002bc02a400af0797002bc1e2c00af00ad002bc02d400af00b7002bc052c00af07af002bc1eec00af0851002bc1e8400af082b002bc20ec00af081f002bc216c00af0a19002bc038400af0bcb04814014e12e60053813d8014e04fa005380628014e018e005384ce8014e0f3e005384068014e1482005383438014e00a6005782028015e070a005784218015e174e005785638015e0b7a005782818015e0a02005782c58015e0d22005783d08015e0ce2005783d78015e0f2e005783c98015e0f1e005783ed8015e0f16005783dd8015e00ae0061805480186194e006180ee8018603ae006180e8801860942006182f3801860c0a0061801580186007e006183398018616ea00cc8029c25cc00a7027b0029c09f400a700c50029c267400a7079f0029c203400a70a410029c014c00c30b070030c05f400c301d70030c074400c305c10030c163400c3062d0030c1e9c00c305e90030c181c00c3011b0030c1eb400c3086905af4014e12e60053813d8014e04fa005380628014e018e0053805e8014e016a00538029801860b82006182c680186080e00618316801860d1a0061833880186023600618033801861232006180e58181a00a701690029c052c00a700b50029c25cc00a7027b0029c09f400a700c50029c031c00a706910029c045c00a70a610029c1eac00a700bf0029c075c00a701d10029c019c00a703f90029c0f7c00a7096301f2400360466000d837c800360356000d80c6800360e4a000d83be800360f02000d80e8800360396000d8108824ea001700070005c26cc001707990005c1e54001709730005c09f4001701ed0005c0344001700850005c08cc00170adb0005c09ec001706f90005c002c001b00530006c0124001b00c50006c030c001b000d0030c154400c309a90030c1f8c00c303d30030c12fc00c3054d0030c130400c3054f0030c1a4400c3017d0030c1e4c00c307db0030c1a2400c307ab0030c02a400c307970030c1e2c00c300ad0030c02e400c3014b0030c05a400c307af0030c1e8400c3083b0030c282400c300630030c1ea400c300cf0030c1df400c307810030c07ec00c302750030c088c00c302250030c266c00c309550030c00bc00c30a1d0030c19dc00e5000d84b98003604fa000d813d8003603da000d80428003601a2000d8003800360016000d8029800360092000d806180036133a000d83cf80036101a000d8520800360466000d856d800360df2000d834380036001a00618202801860c52006185d3801860b16006183d5801860d220061808e801860f6e0061843f801860f460061803780186016a0061803080206010200c1805480306194e00c18067803060efa00c183c08030603f600c1813a80306044600c181128030604be00c183eb803060bce00c180178030617e200c1833b801ca00df06710037c307c00df09030037c0bbc00df00150037c06cc00df0ae90226400360d0e000d84b98003604fa000d813d8003603da000d80428003601a2000d8003800360016000d8029800360092000d806180036133a000d83cf80036101a000d8520800360466000d856d800360df2000d8006801be014a006f8583801be02fa006f8067801be0b1a006f8203801be0f4e006f83be801be0f02006f80fd801be0236006f8504801be04ea006f8111801be044a006f812f801be0f46006f83eb801be0bd2006f8017801be00de00c1803080306010200c185f8803060cee00728037c19c400df0c1f0037c240c00df02f10037c005400df01b30037c2ba4089d000d84b98003604f6000d80f680036010a000d813e8003601a2000d8003800360016000d8029800360092000d8119800360df2000d805e80036016a000d805c800360296000d80b480036001a006f82c6801be0d1a006f8338801be0236006f860f801be1206006f8178801be002a006f80d9801be15d2044e8006c25cc001b027b0006c09f4001b00c50006c0944001b099d0006c1e7c001b02330006c2b6c001b06f90006c1a44001b01170006c2984001b006f0006c19c4001b09530006c21bc001b09030006c038c001b00e10006c0034018308c50060c1d54018308f30060c09e4018306b30060c09ac0183010f0060c09c40183088d0060c21ec01830a290060c1fcc0183094b0060c0564018307a90060c21941151006f84b9801be15b6006f8348801be022e006f8530801be0f56006f813e801be04f6006f8061801be018a006f84d9801be0f32006f83ca801be01a2006f8119801be0df2006f826a801be07be006f83f2801be1356006f81a6801be09ae006f83ed801be0f26006f83c5801be0f2e006f83d7801be0f42006f841d801be1412006f8427801be0b12006f8031801be0f52006f8067801be043e006f810b801be0efa006f80fd801be1702006f813a801be044a006f8111801be0fc2006f83f4801be1336006f801782ffa00c701170031c2a1400c70a710031c2a3400c708f30031c1dac00c700dd0031c1bec00c709d503f0401260c420049827f8012607020049827e80126135e004982a58012607060049830e801260806004983488012602fa004984b7801260f5e0049834380126015a0049805980126016a004980b4801260f2e004983c9801260f1e004983ed801260f16004983dd801260b0e0049808c801260ce20049858b80126120600498484801260cce0049841580126155a004984e580126120a004980248018e0cc2006385128018e11ca0063835a8018e0d06090e8029c08cc00a706f90029c2ce41101) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x6e90024c1af4009306bb0024c08d4009306cd0024c1b3c009300490029c1bdc00a702730029c014c00af0551002bc266400af054d002bc154c00af0475002bc150400af0955002bc045c00af0b67002bc05a417ed005381398014e133a005383cf8014e101a005385208014e0d0e005380298015e174e005782c58015e177e005783028015e0d220057808e8015e17ee005780b4802a200a709b30029c1e6400a707950029c02f400a700b10029c02cc00a700b50029c05a400a70053002bc163400af0407002bc0e2400af0bad002bc128c00af0607002bc17a400af068d002bc19c400af078b002bc00ac00af0a9f002bc30bc00af07bb04154014e04e6005383488014e022e005384f78014e1032) (ReplayFast.packedGroup 2 0x3c07b4000f02330003c25cc000f0adb0003c09f4000f027b0003c1be4000f00850003c0344000f00070005c2674001709b30005c1e7c001707990005c2034001707950005c29040017000b0006c0784001b01df0006c078c001b000d0024c076c009301d90024c0734009301d30024c329c00930b8d0024c091c009308390024c1c040093))))
def a7 : List (Nat × Nat) := [(3,0x1f80f907803841900c10540104060020), (49,0x7563819978c6a57e0be05c02000e106082f81700af04001fc0fa071032013408a030)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x49859c8012604260049812b8012612e60049856d8012613ee004980248015e010a0057802b8033614c200cd805f80336018200cd83d48033605fa00cd85e8803360be600cd83d680336000a00cd801f80336139600cd85b08033610d200cd850982ad2018306910060c08cc018306f90060c04b401830bf90060c23cc0183026b0060c096c018308af0060c231c018302730060c09d4018308190060c2404018302630060c09940e9500bf816b802fe0b9a00bf8002802fe139600bf862b802fe182200668042c02dc010b00b30042c26bc010b079d0042c1e64010b07950042c1e44010b031b0042c0f9c010b03190042c0f0c010b0ba90042c104c010b03f10042c2edc010b07dd0042c2a44010b012d0042c2ad4010b0b610042c1f3c010b07bb05094015e0226005784b98015e04f6005783518015e04de005781198015e0df20057859c8015e13ee005780ba8015e02d20057805c8015e016e005780598015e0d0e005781278015e04ae0057856d8015e00ce0057802b80216025a0085803780216102a0085840880216162a008583d58021601020085801f80216106e0085848e802161292008583f98021612e2008580a8802160cea00748040c02dc010300b30040c26bc0103079d0040c1e64010308670040c268401030bfb0040c1e5c01030a670040c20ec01030abd0040c00240103004305b04019e135e006783ce8019e0f32006784cf8019e13720067816b8019e0f2e006780028019e14ce0067855e8019e021e006780238230a0093096f0024c05a40093014b0024c02cc009306910024c084c009302570024c08cc009309730024c09ec009306f90024c21b4009307690024c012400cf00670040c0f9c01030ba90040c104c0103078f0040c2fe4010307930040c09ac010306a10040c043c010307970040c22bc01030a670040c09cc01030c11055e4019e0d22006785308019e0d0e006784d68019e101a006781198019e0df20067859c8019e0dfa006784b98019e04fa0067813d8019e03e6006780f88019e0426006780f78019e04ae0067856d8019e010200678033802160f520085817e802160f5a008580028021613960085862b8021610d20085840c8021611e6008581318021604b60085807a802160e9600858430818da00cf06910033c2b6c00cf027b0033c2fe400cf026b0033c1a8400cf08af0033c231c00cf06ef0033c09cc00cf02270033c08a400cf0bf70033c304400cf07310033c1c3400cf00670042c068c16a1008184d7802060f3a008183cc80206042600818119802060df2008183f380206174a0081816b802060b9a008186428020614fe0081862b802060b8a0081840c8020610c2008181058020604c6074a8024c1be4009309730024c21b4009307690024c25bc009300b70024c02cc009306870024c26bc0093079d0024c1e64009307950024c1e44009302330024c2ce4009302570024c2b6c0093027b0024c1a8c009301130024c0124010303e70040c103c010303190040c0f0c01030ba90040c104c01030bb70040c1eac010307dd0040c1e3c0103012d0040c1f3c010307930040c1eec010307970040c299c0103083b0040c2af4010300090040c010c16c1004980898012612e60049813d801260d4600498137801260df200498436801260ed2004984b78012602ea004980b4801260166004983438012604660049859c801260dfa0049813e8012603e2004981098012603de0049812b8012604ce0049856d8012600920081802b8020600de00818033802060dd6008185a7802060e62008180d18020616a200818386802060452008180de802060376008180c4824e200df012d0037c1a4400df06fd0037c25cc00df027d0037c09ec00df01f30037c07c400df02130037c08cc00df0adb0037c1be400df0b710037c018400df02750037c066c00df01e90037c236c00df08c70037c1bcc00df021d0037c225c00df08990037c1cc400df01a504164019e05c6006784d18019e000a006785338019e157a006780878019e008608c28030c04b400c302130030c014c00c30b710030c09cc00c30275046d4015e0226005784d68015e0f520057817e8015e14ae005780028015e021e0a0e8029c04b400a701590029c28dc00a7090d0029c099400a70263045c4012602260049813d801260d46004984b78012602ea004980a580126016600498056801260d220049834380126135e004983ce801260f320049813e8012603e60049812b8012615b6004982e480126133e004983f380126174a0049816b801260b9a004983d5801260f2e004986428012614ce0049841d80126157a0049853880126021e0049856a801261802004984838012611860049834a8012601ea00498340801260cba00498357801260d2600498472801261202004984888012602160049834b801260d360049855882452001706fd0005c001c001702130005c25cc0017027d0005c09ec001701ef0005c07b4001702330005c2b6c001706f90005c0034001702590005c0ca4001701990005c1d3c001707750005c215c001708b10005c07fc001702010005c22bc001706f50005c22b40017000b0024c171c0093009b031e400360426000d84b98003604fa000d813d8003603de000d81198003615b6000d837c8003608a2000d8373800360b52000d80cc800360436000d83b6800360e9e000d84588003603fe000d845780036118e000d8377800360446000d83868003611ba000d80ca80712001700a30005c1a1c001709ad0005c08cc001706f90005c2ce4001706fd0005c25cc0017027d0005c09ec001701f30005c07c4001702130005c07bc00170adb0005c27dc001702590005c0ca4001706270005c1c0c001701990005c1d3c001707750005c0014001708570005c22c40017025b0005c07fc0017020b0005c0db4001708af0005c18dc001706410005c1ea400170bd10005c1734001706ef0005c1eb400170b7d0005c024c001706590005c013c0017013f0005c17cc001709cb0005c2d3c1599) (ReplayFast.packedGroup 3 0x25813e8009604f6002580f88009603de0025812b8009615b6002586398009605da0025813880096102a002583ee800960f1a0025804080096007e0025855a80096143e0025848e80096019a0025817a800960f7a0025801283112019b00b70066c00fc019b091d0066c2ad4019b08150066c02cc019b00050066c30f4019b0b610066c006c019b08c30066c18cc1001008182f7802060f560080802bc25cc00af027d002bc09ec00af01f3002bc07c400af01ef002bc2b6c00af04eb002bc0d8400af0ba5002bc0b5c00af0c73002bc001400af05c5002bc03d416f9004984b78012602ea004980b48012602960049805b80126016600498348801260d0e004984d680126101a00498119801260df2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd18396803460e5e00d1819e803460a1200d1815a8034609e600d1849e8034613ea00d183d580346105a00d180f480346101e00d184f080332019f09ad0067c1db4019f02890067c0dbc019f087b0067c0cd4019f01290067c007416d50025805c80096016e00258059800960d0e002584d7800960f3a002583cc800960f2a002583c88009612e6) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xd1837e8034612e600d1813e8034604f600d180f98034603e200d180f78034615b600d18137803460d4600d18089803460f8e00d180678034610ca00d18012803460d8e) (ReplayFast.packedGroup 0 0x346016e00d1834380346135a00d1840680346046600d1837c803461672))))))
def a8 : List (Nat × Nat) := [(5,0x3f01f20f0070830417c0ae05682a009804101f80c0052020), (6,0xff07c83841980c906082f81780ae054013008203f), (18,0x2820ff07c83841980c906082f816c0a204902400e206a032013008203e01800bc052019), (36,0xfe07e03e41c20cc064830417c0ae05682a013008003e81c409804101f00c0052020), (41,0x2fc17c08003841b00a004001fc0fa07403880f007602f), (43,0x11007f83e41980c906082f815c090038813008203001700a4040019), (48,0xbf05f02000f907083241700a004001fc0fa07101f00f007602f), (51,0x7142500cc05b02b8120071035019009804801800b8052019), (55,0x5f82f80f907603841980c906082b414409004001fc0fa07102080f807602f), (64,0x38a141079033016c09204801b80d4064026012007c03801b00c005e029), (66,0xa083f81980b605702a014409804801c409803e01c00c0052018), (95,0x38a17c09404001fc0f906c03301700b605702400fa071026012007803801800b8052019), (96,0xbf05f02e00f9070836018208003f81f40e206c02080f806002f), (102,0xa0833819807103701a809803e01c00dc06002f0148064024011), (103,0x4b81fe0e1066030416c09304801c40d406402600c005e029), (104,0x2820ff07e03e41e00e106603241820be05b02b40fa071036813008203e01800bc052019)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8650067c086c019f02170067c0c6c019f036f0067c0cd4019f038f0067c009c17dd006581098019612e60065813e8019604f6006580f78019604660065856d801960df2006580328033e018200cf840c8033e073600cf81398033e0e1a00cf838a8236a00cb02650032c09f400cb027b0032c07c400cb01ef0032c095c00cb06a30032c2a9400cb01190032c26ac00cb034f0032c1e4c00cb08610032c215c00cb07970032c164400cb04830032c299c00cb00270032c285c1075002581328009606c2002585d28009607ce002582ba8009610c20025842b80096023200258338800960b8a0025824480096162e00258481800961212002583fe8009611fa00258014800960cce082a8007c1a1c001f01ed0007c0124001f03450007c001c001f010d0007c02a4001f00b50007c02cc001f00ab0007c042c001f02330007c1be4001f08cd0007c2ba4001f00250007c165c001f05cb0007c1044001f02fb0007c1154001f06710007c0014001f000f0032c241400cb09290032c019411d5002583438009601520025805a80096135e002583ce800960f32002583ca800960f22002581098009604ae002580888009601fa0025822880096004a00cf80aa8033e056a00cf807082eda004b00b70012c25cc004b027b0012c1a8c004b01130012c033c00490155805a805560166015580aa8056e01c2015b826c8056e184604f280aac0f8402ab03b300aac19c41851002584b98009604f6002583518009602260025808c8009607c20025826c8009201fb0687007ec02a401fb0175007ec05a401fb014b007ec03f402ab02cf00aac0bf402ab01190060403f60d0e00fd8054803f602ea00fd80b4803f6029600fd805a803f6016600fd8056803f6046600fd84b9803f60df200fd807e805560182015582cc8055608ae01558338830a201fb0687007ec09ec01fb0aa5007ec046401fb09ab007ec0f8401fb0431007ec1e4c01fb0005007ec19ac01fb094f007ec1e5c01fb0c57007ec239401fb0695007ec1a5c01fb0a67007ec27e401fb0157007ec03f41219011182ba8044605ae0111821a80446023201118338830a2021b02130086c25cc021b027d0086c09ec021b01ef0086c095c021b02330086c2b6c021b06f90086c0034021b02590086c0ca4021b070f0086c0664021b074f0086c2334021b0b150086c083c021b085704584003608a2000d8006804360df605a88024c1a1c009301ed0024c26b40093080d0024c2904009300070024c042c009309730024c09f40093027b0024c07c4009302130024c07bc009302570024c08cc00930adb0024c1be400930b390024c002c009300490086c2c1c021b017d0086c1144021b00d30086c0e64021b07a70086c172c021b09db0086c1044021b02fb0086c17c4021b07310086c31cc021b02ed0086c0014021b026d0086c18d4021b02710086c0344021b006d061e4042e0426010b84b98042e04fa010b813d8042e03de010b81198042e15b6010b837c8042e033a010b807f8042e12d6010b845b8042e0e36010b849f8042e178a08c0807fc07fc01ff0201007fc22bc01ff06f50456403ee10c200fb8105825aa01f3083b007cc2af401f30c91007cc304401f3027303bb4038e017200e380598038e12e200e380238038e02a200e3833a801d20093000b0024c08cc009306f90024c2ce4009306fd0024c25cc0093027d0024c09ec009300070024c07c4009302130024c07bc009302570024c07b400930adb0024c012401c703990071c1e9c01c705cb0071c276c01c704110071c0bec01c70a090071c001401c7083b0071c038c01f305f1007cc00fc01f30051007cc190c01f30c73007cc0bb401f30995007cc09c401f300f5007cc008415b10051801f80146072e005181cc801460a160051812b8014613b6005184b9801460f4e0051850480146107600518533801460f2e005183c9801460f1e005183ed801460f16005183dd801460d0e005180968014600a200f98054803e6016600f9805b803e616c200f9850982ad200a3003f0028c001400a302570028c276c00a303990028c1a1c00a309730028c09f400a3027b0028c07cc00a301ef0028c19f400a3067f0028c1a3c00a309050028c115400a30051007cc01b401f308e5007cc30fc01f3002b007cc18d401f30b7f02554038e0c7e00e3856d8038e0f4e00e383d68038e0cb200e3812b8038e13b600e383438038e135a00e384068038e04fa00e3813d8038e03e600e380f88038e03de00e3802b8038e015200e380598038e139600e383e38038e01a200e3834f8038e0f9600e3810e8038e044e08c68068c272c01a30a0f0068c043c1451005784368015e07320057856d8015e0d1e005783458015e08aa005783078015e0dd6005785a78015e0e62005780d18015e0392005785a88015e031e005783868015e0e9a005781148015e031201ba8024c002c009301ed0024c26bc0093079d0024c1e64009307950024c1e44009302330024c1be400930b390024c25cc0093027d0024c09ec009300070024c07c4009301ef0024c2b6c0093096f0024c02dc00930049002bc114400af00570068c0c6c01a303e70068c0f1401a303f10068c2edc01a30c730068c0bb401a3040b0068c09c41879005784b78015e02d2005780598015e0156005783488015e04660057837c8015e1672005781098015e12e60057813e8015e04f6005780f78015e03da0057856d8015e00ae00d180688038e01c200e383648038e056a00e384fa8038e10ca00e380028038e03d200e3862b8038e117200e381318206201c306f90070c08cc01c302130070c034c01c300b70070c02cc01c306870070c25cc01c3027d0070c09ec01c301f10070c2b6c01c307310070c09b401c300e10071c0a2401c700cf0071c0014139500e184b98038615b600e1837c80386046600e181098038601a600e1813e8038604f600e180f8803860e6200e1813680386029600e180f780386004a00e18176803860d4200e18138823da01a7021d0069c0884118d) (ReplayFast.packedGroup 3 0xf813e8003e04f6000f80f78003e04ae000f81198003e15b6000f837c8003e0152000f80588003e016e000f80078033e033e00cf81078033e116200cf845b8033e04ca00cf81318033e0e3600cf806780386073200e183d3803860b9600e184308038610ae00e18432803860e1a00e18504803860c6a00e18255803860c8600e1838a80386107600e1809780386004e00e185f480386125a00e1846d8038614ce00e1847780386194600e181228038604f200e1837780386134600e1812680702019f02650067c1a1c019f00a90067c05d4019f01690067c052c019f00b70067c02d4019f00b10067c25cc019f027d0067c09ec019f01f30067c07bc019f0adb0067c0094019f00650067c1144019f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xf80868003e001e00e185838038602fa00e18228803860b2e00e181cc803860b9600e184ed80386082200e182f88038610ca00e186398038605da00e1831a8038604e200e180678038605f600e180cf80386041e08b08067c308c019f006d061e4003e03da000f80038003e0092000f80868003e068a000f83438003e0216000f81098003e12e6) (ReplayFast.packedGroup 1 0xf80f68003e135a000f84068003e1482000f80038003e0216000f84b98003e04fa000f813d8003e03e2000f81098003e03de000f812b8003e0466000f856d8003e0092))))
def a9 : List (Nat × Nat) := [(6,0x7f83e41c20cc064830417c0ae054013008203f), (7,0x1f80f907803841820be05702a00e204c02080c0052020), (18,0x12c08f03c81c20df06a033015c0ac04c02100fa071026011407c03c01800b8052020), (40,0x7e03c81980c906082f810007f03e01c409804101f00dc06002f0148080032011), (43,0x7142000fc07c83901b00d406602f81780b805b82b414408403e013008203d), (50,0x5f82f817009703f81f20e106f83681980c906082b010007d038817009804101f00f006002f), (103,0x6e02780f806e02f01680a4032011), (104,0xed46af09401c40d403801800bc052008), (105,0x4001fe0f907383601920b8), (113,0x2820b603f81c40ce03e01c00dc060029), (124,0x1d58d6217c08003e41c80e106482e00fe07d03881980c803c), (125,0x10007903841a80cf0648304132092), (127,0x10007c83601a20c906282e0140099), (133,0x7e03e41c20cc0648304132041), (134,0x1f80f907803841980c906082f815c0ac054013008203f)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x76d007ec2cf4065900c9837c80326046600c981098032603da00c980568032601a600c9859c803260dfa00c980858032612e600c9813e8032604f600c980f98032603e200c980f78032615b600c984328032600da00c98363803260dc600c98372803260e5e00c984fa8032609c600c9844d8032603d200c9804580326127a00c9845c8032609ca00c980e480326032e082c8036c25cc00db0adb0036c219400db009f0036c028c00db027b0036c09f400db00c70036c08cc00db06f90036c31cc00db02ed0036c1cc400db02710036c1d0400db0a5d0036c2a0c00db08a70036c01b4019304370064c088c0193019b0064c2a64117100ad8119802b60df200ad859c802b60dfa00ad84cf802b60f2e00ad83cd802b60f3e00ad8051802b6021600ad84b9802b604fa00ad813d802b603e600ad80f8802b6042600ad80f7802b615b600ad84fb802b600de00ad80568032601ee00c98006803260f4e00c985d58032607da00c982ed8032618ba00c9800280326013a00c9809f8032616fa00c9857f803260ba200c980cc80326041600c985c3828e2015b0adb0056c2d6c015b0b950056c0b7c015b078f0056c0244015b00970056c26ec015b02d30056c1bac015b0c590056c2d3c0e61006f81b5801be0122006f83ba80d6a001b00f70006c042c001b02130006c25cc001b027d0006c09ec001b01ef0006c08cc001b0adb0006c003400df08610037c082c00df08b10037c29e400df01990037c325400df00050037c318c00df043d0037c02740841000d807b80036022e000d804f800360146000d84b98003604f6000d813e80036018a000d8063800360466000d837c80036001a006f8036801be14ba006f8412801be02420ad08036c04fc00db01450036c05ac00db0a230036c2f6400db00050036c276400db0c5704f7400360466000d84b98003615b6000d85ae800360ba6000d85ac8003607d2000d804b800360332000d842b80036000a000d82d5800361172000d863180036179e000d854c810da001701ed0005c001c0017010b0005c25cc0017027d0005c09ec001701f10005c084c001701ef0005c095c001702330005c2b6c001709af0005c1e74001707990005c1e540017000b0006c155c001b055b0006c1314001b09a90006c1f8c001b05290006c1564001b076f0006c0f54001b06910006c05f4001b07930006c1eac001b06890006c1e5c001b0a670006c20ec001b0a090006c003400db00a90036c02dc00db014b0036c05a400db01750036c01b400df09990037c046400df00c10037c216c00df07a90037c096c00df08650037c31cc00df08b10037c155400df019f0037c03d41729006d812b801b612e6006d84d4801b60f26006d83cb801b614ce006d841d801b61412006d856d801b60ab2006d83d5801b60ab6006d80be801b60ede006d84d7801b60f3a006d83cc801b60f2a006d83f1801b6098a006d813e801b604f6006d80f8801b603de006d8119801b60df2006d859c801b6172a006d8036801be0f52006f8639801be05da006f82aa801be04e2006f807a801be001e006f8553823ca00db09af0036c1e7400db07990036c1e5400db07e30036c131400db02330036c1be400db0b390036c2e5400db06fd0036c095c00db09730036c26a400db07930036c1e5c00db0a670036c20ec00db0adb0036c156400db07ab0036c156c00db017d0036c1dbc00db027d0036c09ec00db01f10036c084c00db01ef0036c04b400db00c10036c09bc00db06a30036c044c00db0aa70036c01bc00db07c90036c150c00db07b50036c068c00db000f0036c155400db08610036c082c00db077f0036c1d2c00db071f0036c1c840385000f807a8003e0042000f86008003e0d52090a8006c0034001f009b03d44002e03da000b84d68002e101a000b85208002e000e000b80858002e12e6000b813e8002e04f6000b80f88002e0426000b80f78002e0466000b856d8002e001e000b82e38002e081a000b85c98002e0a0e000b8005801b60b26006d8086801b600da00ad8653802b608a200ad8432802b618e600ad8176802b60bda00ad8318802b604e200ad8067802b605ee00ad80cf802b6041e08b08036c095c00db09730036c2b1c00db0a670036c1e5c00db07930036c1e3c00db0adb0036c07b400db06390036c1eac00db07b70036c21fc00db063b0036c1a4400db05070036c2f8c00db09ad0036c2e4c00db06870036c084c00db027d0036c09ec00db01ef0036c08cc00db00a90036c02dc00db01750036c02b400db02f70036c067c00db020f0036c22dc00db08b10036c1c6c00db08650036c218400db08570036c22ec00db063d0036c18c400db0b910036c04f400db01830036c291400db00c904c44002e000e000b812b8002e12e6000b80078002e158e000b85338002e0f2e000b83c98002e0f1e000b80f68002e0c76000b83488002e0a0e000b84d68002e1726000b80858002e081a000b82e38002e0d0e000b84068002e1482000b813e8002e04f6000b80f88002e0426000b80f78002e0466000b856d8002e0df2000b859c8002e0016006d85ca801b6000a006d8056801b60152006d8653801b608a2006d8069801b610ca006d8639801b605da006d82f6801b60e62006d8318801b604e2006d83a0801b6007e006d861e801b6114e006d8036803f6010600fd813a83202015b01ed0056c042c015b040d0056c0014015b06390056c25cc015b0adb0056c26b4015b080d0056c2904015b07b90056c141c015b0be30056c2e4c015b06870056c09f4015b027b0056c07c4015b02130056c07bc015b02330056c09dc015b00ad007ec038401fb0631007ec012401fb0271007ec04f401fb02ed03d4403860c7200e184d680386172600e181c88038604ae00e181338038610c200e18105803860efe00e1853c8038604c200e18229803860cd600e184a78038611ca00e1834a803860d2e0a3c8024c02dc009300ab0024c0084009309d90024c242c00930b6d0024c196c009300410024c199c1055) (ReplayFast.packedGroup 3 0x9730056c09ec015b027d0056c002c015b00c50056c07b4015b00070056c042c015b01f10056c084c015b01ef0056c08cc015b0adb0056c1be4015b06fd0056c2ce4015b00ad0064c1144019300d30064c03f40193010d0064c03dc019300c90088c1e9c02230bab0088c1764022303ed0088c13bc022307ad0088c31cc022306590088c174402230acd0088c04fc14a1010d837c804360466010d81098043601a6010d84da804360f22010d84b98043604fa010d813d8043603e2010d80f78043615b6010d81588043610ce010d8176804360e62010d804580436012a010d8572804360e82010d83a1804361772010d80e1804361116010d80ca80436031608c0807ec1bf401fb0973007ec1be401fb))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd84cf800360f2e000d83cd800360f3e000d80518003612e6000d813d8003604fa000d800580036018a000d80038003603da000d81198003615b6000d837c80036047a000d84668003613ee000d857480036001a00c981938032606ce00c985348032606d600c98541803260f560a708056c267c015b07970056c1e6c015b079f0056c028c015b) (ReplayFast.packedGroup 0 0x36015a))))
def a10 : List (Nat × Nat) := [(5,0x7e03e41e00e106082f815c0a80260104060020), (6,0x1fc0fc07c83c01c20c105f02b815007d038810407e03001700a4040011), (7,0x5c025c07d03881b80ce04f01f00c005e011), (36,0x5540a081b809e04502080f806002f0148080022008), (54,0x3fc1f20e607203841b00d406082f815c0a204c02480fa071026810407e03001700a4040011), (55,0xfe07e02f81780ae049810407e02e), (86,0x7e03e41e00e106082f815c0ad05401c408203f01800b8052020), (112,0x8c04001f80f207803841b00d40678330192078038013008a04101c0080032008), (134,0xff07e03e41c20cc064830417c0bc05b02b812409002080fc05c010)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1558453805561116015586318055604460155854c810e2021b010d00aac0d9402ab009b01d6404360426010d84b98043604fa010d813d8043603de010d81198043615b6010d837c80436021a015580aa8056e011a015b804d8056e0132015b830c8056e096a015b837d8056e0332015b842b8056e03d6015b80b08233202ab097300aac09f402ab027b00aac07bc02ab05d700aac027402ab009100aac122c02ab05b500aac066402ab085700aac1bec02ab01eb00aac05841199010d84b98043604fa010d813d8043603e2010d81098043603de010d81198043615b6010d837c804361672010d84fb8043600da010d8046804360136010d8049804360132010d830c804360bfa010d825a804360dd6010d862c80436169e07308036c2b6c00db05d70036c027400db00910036c025c00db048b0036c16d400db05ad0036c316400db06eb0036c2d3c0e61000d8051800360d0e000d84b98003604f6000d813e800360016000d80628003603da000d8003800360216000d80f8800360426000d80f7800360466000d856d800360df2000d8006801b60126006d804c801b600da010d82288043601a6010d84d0804360f2e010d83cd804360f3e010d80888043610ca010d80b08043610ce010d807b80436021a015583d38055615ce015581fb805560bfe015583d6805560e620155863980556000a0155832c8055604da015582fb8055601a2015580a282b32021b000d0086c024c021b006d0086c1144021b02330086c001c021b02130086c25cc021b0adb0086c09f4021b027b0086c07bc021b00990086c0444021b08650086c0584021b08670086c07c4021b06f90086c034c021b000b0086c0314021b09a10086c1e5c021b079b0086c1e7c021b080d0086c1f1c021b015b0086c0234021b009f0086c028c021b010d00aa40586033e01618107822c202ab023d00aac055402c308cd05744056e04e2015b81768056e0e5e015b827b8056e0f56080e80aac045c02ab0a5d00aac2a0c02ab014700aac307c085d011183b680cba021b06f90086c08cc021b02130086c034c021b01ed0086c042c021b09730086c09f4021b027b0086c07c4021b01ef0086c2b6c021b08650086c03f4021b06c30086c27d4021b04650086c13c4021b01e90086c222c021b02430086c278c118100fd8432803f6046600fd837c803f6167200fd8433803f60dfa00fd8398803f605da00fd8629803f604e200fd83a1803f6114e00fd8541803f6044600fd8386803f601fa010d8445804361172010d80cd8108a01fb0a99007ec1c8401fb01c3021f401b6001a006d804c801b60126006d804d801b6011a006d8003801b60426006d84b9801b604fa006d813d801b603de006d8119801b600da00fd85e0803f60c0200fd830d803f615fe00fd8520803f60df600fd8375803f6033200fd85e7803f6137a00fd846e803f6032a01c48036c1be400db000d0036c026c00db00930036c044400db009f0036c028c00db000b0036c001c00db02130036c25cc00db027d0036c09ec00db01ef0036c07b400db02330036c2b6c00db006d007ec043401fb0155007ec067c01fb020f007ec22c401fb08b7007ec098c01fb071b007e4055601360155804680556119a015585ad8055605d2015580cc805560df601ea8086c045c021b00990086c026c021b009f0086c028c021b09730086c09ec021b027d0086c031c021b010b0086c084c021b01ef0086c08cc021b0adb0086c08f4021b09f70086c02b4021b0b110086c043402ab020b00aac167c02ab041900aac001418c9011183b480dd200db02330036c1be400db0b390036c27dc00db00930036c026c00db008d0036c25cc00db027d0036c09ec00db01f10036c084c00db01ef0036c2b6c00db006d0088c219c02230b5b0088c0ba402230c590088c1bac02230b4f0398401b60466006d837c801b61672006d84fb801b60132006d8049801b60136006d8051801b612e6006d813d801b604fa006d8063801b60216006d80f8801b60426006d80f7801b615b6006d8056801b61622006d8086801b60416006d8036817e2021b08b10086c29e4021b01990086c3254021b0be10086c311c084d00ad807b802b6025e00ad8010802b614ba00ad809f802b6144600ad8476802b6000a0bd48036c2b6c00db0b5d0036c2d6400db06eb0036c316400db0b4f0398400360146000d84b98003604f6000d813e800360016000d806280036000e000d80f8800360426000d80f78003603da000d81198003615b6000d837c80036133e000d83cb800360f36000d83cf80036101a000d83e380036015a000d8006801b608a2006d8069801b6021a006d8036804460f4e011182bc804460bb201118277804460b5e011183d6804460ce201118639804460cb2011182e8804460f960111807880446159a011180a282ae2021b076d0086c0d64021b00950196401b60df2006d8119801b60426006d8069801b60216006d84b9801b604fa006d813d801b603e2006d80f7801b615b6006d8432801b600da010d806480436033e010d8107822c20193010d0064c219c019306fb0572401b6022e006d804f801b600da00c981e08032609a200c9800283192001b00ad0006c001c001b02130006c25cc001b027d0006c09ec001b01ef0006c08cc001b0adb0006c1be4001b000d0064c0da4019305db0064c0274019300910064c2bfc019305b70064c0664019308570064c1bec019308b10064c07ac0193020f046640036015a000d804f800360146000d800580036000e000d81098003612e6000d813e8003604f6000d80f78003603da000d81198003615b6000d837c80036001a00c9806480446033e011181078044611620111845b8044604c60111838d8044611820111837f8044600de00fd808b803f6042600fd8430803f610ae00fd845d803f616b200fd838a803f601e200fd846d803f6118e00fd8139803f604d600fd840c803f602d607548064c233401930b5b0064c0b7c019301990064c0244019301eb0064c1bec05a5) (ReplayFast.packedGroup 4 0x10d84fb80436136a010d83c88043612e6010d813d8043604fa010d8062804360216010d81098043603de010d81198043615b6010d837c804360d22010d808b8043612de010d8057804360156010d8059804360296010d80b480436021a0155816f80556176e0155814180556055e01558412805560fba0155816c805560f1a01558430805560416015583de805560e960155853c8055604c6015585dd80556103201558335805561236015585568315a021b01170086c03dc021b0a5d0086c1d54021b026b0086c043c021b08af0086c09cc021b090f0086c27bc021b06b30086c238c021b00050544400360016000d800380036001a010d80868055608a2015580aa8056e06ca015b804980dc202ab06f900aac08cc02ab021300aac034c02ab097300aac09f402ab027b00aac07c402ab01ef00aac2b6c02ab086500aac055402b7008d00adc024c02b7009900adc178402b7049300adc13d402b706fb00adc066402b702ed00adc1cc402b708b100adc1d0402b7074300adc07fc02b701c700adc1bbc115d01558119805560426015584b98055615b60155813e8055604f6015580f78055610ca015580b0805560df20155806980556158e015583d0805560f3a015583cc8055603da015580858055603e2015582ea8055607d601558276805560fce015582d68055605b6015586398055605da01558398805560f1e0155804a80556000a015582e7805560e82015585c88055601e6))
def a11 : List (Nat × Nat) := [(6,0xfc07c83c01c20c105f02b815004101f80c0052020), (54,0x38a10007f03e41e00e406c035017c0b805702b4144092038010407e02e), (86,0x7f028813008003f01f40e204f026811406002f0148080022004), (100,0x7f83f01f20e106603241820be05b02b812409002080fc05c010), (126,0x3fc1f20f207303901c20d806a030417c0b6056828812408003e81c409a03a01b00c004001e), (134,0x7f03f01f20e106603241820ae049024010007d038813408203e01800b8052020), (136,0x3fc1c20c105b024c06c01e), (176,0x4001c20de06c0324182091)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1918056806460316019183438064612e60191813d8064604fa019180638064604660191837c80646047a0191807b806460292019184fb80646119a0191857480646031e0191805480646015601918519806460f0e0191800982f7a031f068f00c7c1a340865018b84b98062e04fa018b813d8062e03e2018b80628062e136e018b80638062e03da018b80858062e0466018b856d8062e0df2018b859c8062e13ee018b80c58063e160e018f857b8063e02f6018f857d8063e1482018f807b8063e0292018f81d78063e0a3e018f80028063e101a018f84768063e0f3e018f80348063e0f36018f83cb8063e0f26018f83c78063e0fb6018f83c58063e0f76018f80c68063e15b2018f85b68063e0086018f80208063e1602018f802d820aa031b012900c6c048c1601018b81198062e0df2018b859c8062e13ee018b83d38062e1412018b841d8062e0f42018b83ce8062e0f32018b83ca8062e0f22018b84b98062e04fa018b813d8062e0186018b80638062e03e6018b81098062e03de018b856d8062e0316018d8187806360522018d814d80636057a018d85ca80636025a018d83ee806360f1e018d83c6806360f26018d83de806360f2e018d83cd806360f3e018d80c68063e10ce018f801f8063e031e019185dc8064603320191842b806461162019180ff806460416019184638064606060191854a8064604ea01918405806461306019180b982ad2031f086300c7c29d4031f002b063c4063612e6018d813e8063604f6018d80f880636018a018d83cf80636101a018d83e3806360f4e018d856d80636061a018d83d6806360cb2018d8504806361076018d83d0806360f3a018d83cc806360f2a018d83c8806360186018d80638063603e6018d81098063603de018d8119806360df2018d80c68063e1772018f80cc8063e10ae018f84588063e04b6018f80ff8063e0416018f84638063e0606018f854a8063e044e018f84058063e16f207ca80c6c1e9c031b0adb00c6c0c34031b07ad00c6c1964031b012d00c6c2824031b068700c6c09f4031b027b00c6c030c031b00c700c6c218c031b0a7500c6c328c031b02e700c6c1bac031b0b4f00c6c1f2c031b010f00c6c010c16f5018b81198062e0df2018b859c8062e13ee018b84b98062e04fa018b813d8062e03e2018b80628062e136e018b80638062e01ee018b80a48062e0312018b85e08062e083e018b80028062e11da018b809f8062e1862018b85808062e0246081c80c4c25cc0313027b00c4c062401c9014981098052612e60149813e8052604f6014980f78052604660149856d805260df20149811d80526003a01498010805261426014985848052617ca014980cc80526114a01498458805261172014984518052603fe0149839080526118e0149838c81c3201cb012d0072c03dc01cb07a70072c03940293013f00a4c0524031708ed00c5c2ad40317000501fb40396025a00e5807b8039618ba00e58479803960f3e00e580728062e0f36018b83c38062e0f2e018b80348062e156a09a080c4c04b4031300f700c4c1e9c0313068700c4c25cc0313027d00c4c09ec031300c300c4c0314031301f100c4c084c031301ef00c4c08cc03130adb00c4c1be40313018900c5c062c031b014b00c6c04fc031b00a900c6c28cc031b068f00c6c1a2c031b0be500c6c0664031b085700c6c09f4031b027b00c6c07c4031b021300c6c07bc031b08b100c6c22e4031b01ff00c6c231c031b022700c6c08a4031b073100c6c2a64031b0c5902244062e01ee018b83438062e15b6018b813d8062e18ba018b84798062e1036018b83cf8062e01ca018b81358062e0f36018b84638062e0f2e018b81138062e0f26018b83988062e0f1e018b85318062e1722018b80028062e18b2018b84718062e1346018b80558062e0d1600a880c4c04b4031300f700c4c1e9c03130a0900c4c20ec031307a100c4c1e740313079900c4c1e540313079100c4c00740313018900c5c04fc0317014900c5c28cc031708ed00c5c20540317000500c5c1f740317032100c5c1f3c0f750189800e80626025a0189807b8062611e6018986188062614aa0189840d8062601ca01898135806260f0e018984638062602e20189862f806260452018984088062613fa0189813081c32009b00f70026c02ac009b00b70026c052c009b08ed0026c242c009b004d040d402b612e600ad813e802b604f600ad80f8802b6018a00ad84db802b6018e00ad8085802b6042600ad80f7802b6046600ad856d802b60df200ad8348802b602fa00ad808b802b612de00ad8057802b6015600ad80a5802b602d200ad80ba802b614c200ad8060802b60f5200ad83d6802b602c600ad8094802b6024600ad84e4802b6145200ad8568802b6015a018983cf8062610c2018983cd8062602c2018983cb80626172a018983c981e3a02c7096f00b1c052c02c7011700b1c05f402c708f300b1c206c02c700dd00b1c09ac02c7015b00b1c09cc115d00ad83d4802b6141200ad841d802b601ee00ad8519802b6015a016385ea8058e181a016386058058e10c2016381058058e14f20be680aac1a1c02ab021300aac25cc02ab027d00aac09ec02ab01ef00aac07b402ab023300aac2b6c02ab06f900aac267c02ab079700aac1e6c02ab079f00aac203402ab0a4100aac329c02ab015500b1c067c02c7020f00b1c2ce402c7016100b1c22dc02c7086100b1c098c02c7071b00b1c1c3402c7071500b1c236c02c7027300b1c056c02c705db00b1c15e402c705d100b1c1a3402c7011b00b1c209402c7014b00544056e0d22015b808b8056e12de015b80b48206202ab099f00aac1e5c02ab079b00aac1e7c02ab068700aac25cc02ab027b00aac09f402ab00c700aac042c02ab01f300aac07bc02ab0adb00aac27dc02ab010d00aac1e9c02ab0bab00aac0fb402ab05db00aac0b7402ab0c5d00aac03dc02ab014b00aac04fc02ab0a5900aac02a402ab0a2300aac221c02ab068f00aac174402ab048d00aac2dfc0875) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x19780cf8065e041e019780b08065e116e0197838d8065e127e019783868065e0e2a0197846d8065e118e019783778065e04d6019780c88206a0327012d00c9c2f04031901918343806460296019180a28064601520191833e806460d1a01918604806461356019180dd81fa2002b0191000ac001c002b000b000ac0034002b0155000ac07b4002b00ad000ac062c002b07a7000ac2824002b083b000ac1e84002b079d000ac1e64002b0795000ac1e44002b0687000ac08cc002b06f9000ac27dc002b08cd000ac0af4002b0a8d000ac0b44002b0ae9000ac1f74002b07d1000ac1a34002b0671000ac046c002b001500c9c02a4032700b505f640646000e0191800580646001a019180aa8064603da) (ReplayFast.packedGroup 2 0x1584b98005604fa0015813d80056000e001580f88005600160015806280056136e001580068005602aa001580f680056015a001580c9800560316001583d38005614120015841d800560f42001583ce800560f32001581098005603de001581198005615b60015837c80056002a))))
def a12 : List (Nat × Nat) := [(10,0x7f03f01f20f0070830417c0ae054024810007102080c0052020), (38,0xa082000e206e02680f806002f014808002200e), (86,0x1fc0fc07c83841980c906082b812407d038813408203e01800bc052020), (114,0x7e02d813008003f81f00e204d02280f806002f014808002200e), (164,0xfc07c83841920c105f02480f8041017804401e004), (170,0x1fc0fc07c83c01c20c906082f815c092038813408203e01800b8052020), (173,0x10007d03a01c40b804d02080f8052020), (177,0x2000f906c02e00fa071037013408a04101f00c0052020), (196,0x1f80f907083241820ad051026012408003f81f00e204d02080f806002f014808002200e), (197,0x3f81f80f907803841920c105f02b412407c038813408203e01800bc052020), (198,0x73e38a81c40de02f), (199,0x1f80ac04e01f008203d), (200,0x31b05c41ec0be05c02c815809604001a008203e01800bc052020), (201,0x1c541fc0fc03e01c40de02f)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3a70020c29040083080d0020c1e7c0083079b0020c1e5c008307930020c1e3c008307db0020c1e2c008307bb0020c04cc00830041002dc0c2400b7019f002dc083c00b70b39002dc058400b701a5002dc22dc00b705a1002dc099400b70857002dc269c00b7071b002dc24fc00b708c1002dc2a6400b70b91002dc009c00b70715002dc2bb400b708db002dc1bbc15bd004184b98010604fa0041813d8010603e20041806280106136e0041806380106029200418002801060176004180348010616da00418485801060086004180208016e1602005b802d820aa02670133009cc04e4160100dd837c8037612e600dd856d80376046600dd81098037603da00dd808580376003600dd813e8037604f600dd80f880376018a00dd84db80376018e00dd80f78037601ba01ab855d806ae194e01ab80bc806ae139a01ab8520806ae075601ab8328806ae0a3601ab8406806ae0f3e01ab83cd806ae0f2e01ab83c9806ae0f1e01ab83ed806ae0f1601ab83dd806ae035601b58185806d6033e01b58107806d6167201b580b0806d6034a01b5845b806d60b4601b58132806d610ae01b58324806d60e3601b5849f806d6118201b5854c806d6096a01b58013806d6163a01b5838a806d615da01b5846d806d60dde0ade80d5c25cc0357027d00d5c09ec035701f100d5c0314035709b700d5c031c035701ef00d5c001403570a1300d5c02ec0357003700d5c01a403570c0b00d5c117c0357019b00d5c06940357064900d5c2c7403570b6d00d5c242c0357004300d5c010403570b0100d5c016c105501a5843080696041608b0806ec1a4401bb06f9006ec25cc01bb0adb006ec08cc01bb0213006ec07b401bb010b006ec006c01bb0687006ec09f401bb027b006ec030c01bb00c5006ec031c01bb01ef006ec02a401bb00af006ec02ac01bb00b3006ec05a401bb00dd00d2c0674034b019f00d2c083c034b0b3900d2c0584034b08b700d2c2184034b085700d2c098c034b071b00d2c1c34034b071500d2c236c034b027300d2c2064034b011d00d2c168c034b03e300d2c166c034b0b210242406760d22019d80548067602ea019d805880676158e019d83d0806760f3a019d83cc806760f2a019d83c88067603da019d8085806760426019d84b98067604fa019d813d8067603de019d81198067615b6019d837c8067613ee019d818580676177a019d85ca80676176e019d843f806760f1e019d83c9806760f2e019d83cd806760f3e019d8406806761596019d806f80676033a01a584308069610ae01a5817f80696164a02a680cec2e54033b078f00cec1e4c033b079700cec1e6c033b079f00cec2ef4033b087f00cec22c4033b077f00cec0664033b026100cec0a9c033b098b00cec2c8c033b0a7500cec00b411f900df81098037e03fe00df81058037e118e00df854a8037e04ea0900806ec2b1c01bb07a1006ec1e7401bb0799006ec1e5401bb0791006ec09ec01bb027d006ec031c01bb0213006ec07bc01bb019d006ec068c01bb0005006ec000401bb0c2b006ec288401bb0a33006ec105401bb00dd006fc037c034b086100d2c2064034b0a7900d2c1a0c034b0c0301da4068e18ae01a384f78068e11c601a3806e8068e01be081880cec2b1c033b07a100cec1e74033b079900cec1e54033b079100cec09f4033b027b00cec096c033b01ff00cec28cc033b08af00cec30ac033b027300cec0014033b09ef04714062e04e2018b809e8062e0266018b809c8062e1826018b84308062e0416018b84588062e0efe018b83a58062e14f2018b80cc8062e0e3e018b838e8062e0e42018b81318062e156e018b85608062e0412018b85018062e0022018b86058062e180a018b84678062e0db6018b80e180ffa00370687000dc25cc0037027d000dc09ec003700c3000dc0314003700c7000dc07bc0037099f000dc175c003705d5000dc2e64003703eb000dc1e5c00370179000dc1a440037079b000dc02a40037079f000dc02bc003700ab000dc02d4003700b7000dc05a400370175000dc20340037001b00c5c0b6c0317019f00c5c083c03170b3900c5c0584031708b700c5c15dc0317086100c5c215c0317026300c5c19c40317011d00c5c21bc031705cf00c5c122c031708c500c5c1ad4163d001b85638006e0f42001b83ce8006e0f32001b860b8006e1816001b85118006e0872001b82e78006e0336001b84308006e041608b0800ac0034002b0973000ac09ec002b027d000ac002c002b00c5000ac031c002b01ed000ac001c002b010b000ac07cc002b0213000ac07bc002b0233000ac2b6c002b06f9000ac0054003706c9000dc1b04003706c5000dc1c240037070b000dc1d9c00370af5000dc26f4003700a5000dc03b400370163000dc1e9c003703b1000dc0d0400370a09000dc29a40037079f000dc1e6c00370797000dc1e4c0037078f000dc1f6c0037078b000dc0554003709a1000dc00640037087d000dc067c0037020f000dc2ce4003708b7000dc2f7c003708c1000dc046c00370b5f000dc1bfc0037077504d14006601ca0019800c8006e003607b280aac21b40ed100ed8096803b6130208688052c267c014b036b0052c0da4014b03670052c1e5c014b01630052c1eac014b079b0052c29c4014b0a6903cf40056001a001584b98005604fa0015813d80056000e001580f78005600160015806180056134a001580f880056018a001584db80056018e001580f6800560216001580f9800560426001581198005615b6001580aa80056015a001580c58005603260015800a80296014a00ed8583803b602f600ed8581803b615f600ed84e6803b6148200ed81d7803b60a3e00ed8406803b60f3e00ed83cd803b60f2e00ed83c9803b60f1e00ed83ed803b60f1600ed83dd803b6032e00ed857b803b6033e00ed8107803b602c200ed845b803b604ca00ed8430803b610ae00ed838d803b60c9a00ed857e803b60f8600ed8078803b6101600ed80c1803b601aa00ed8076803a2032f011b00cbc001418c9) (ReplayFast.packedGroup 3 0x1584b98005604fa0015813d8005600160015806180056018a0015806380056000e001580f98005603de0015837c80056002a001b800d8008e0d82002383628008e0e12002383858008e10ea002384bc8008e1726002381b28008e075a002381d48008e02aa002384de8008e0f16002383cf8008e02f2002383488008e06e2002385658008e0f36002380548008e007e002383cb8008e016e0023848e8008e1636002384858008e0f6600238011825fa00370973000dc09f40037027b000dc07c4003700c5000dc26dc003700c7000dc07b40037010b000dc084c003701ef000dc08cc00370adb000dc1be40037001b0020c0374008305170020c193c0083041b0020c194c00830ba70020c14640083))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2385048008e0f5a002386398008e000a0023841d8008e0cb2002384c28008e0f96002385288008e021e002380238008e009e08c2800dc08cc00370973000dc2b6c0037027b000dc1be400370691000dc05f40037096f000dc058c003700ab000dc02cc00370169000dc09c4003702ed000dc0f04003702b1000dc0014034500158006800560d0e) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1b80628006e15b6001b84cf8006e0f2e001b83cd8006e0f3e001b84068006e0f8e001b800d8008e0f4e002385d58008e0bb2002381f68008e09de002382d78008e05ba) (ReplayFast.packedGroup 0 0x6e12e6001b813d8006e04fa))))))
def a13 : List (Nat × Nat) := [(10,0xfe07e03e41e00e106082f815c0a802080c0052020), (12,0x2bf03f016c098045021810808003f81f00e204d02280f806002f0148080022004), (13,0x3fc1f80f907303901c20d806a030417c0b60570260124090038813408203e01800b8052020), (82,0x4001fc0fc07c83c81b00b8057024c0e2064026811408203e01800b8052020), (111,0x1c08d0e17e08003e41c20d1064831417008003f81b80a803e), (118,0x1bb41fc09303881bc0c802f), (153,0x73e38a81fc0de02f), (170,0x71417c0b805b82b8150093), (197,0x4702000fc07903c01c20d806a03301920c105f02f015c0a204c024812007f03e81c00de06402680bc040011), (203,0x38813407802d0148080032011), (206,0x3f81f80f907803841920c1057024812008003e81c00c805402080f80700300178080020004), (209,0x17c09404402000f906c02e010007d02681140780300148080022008), (210,0x10007903841b00d40678324140092)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15856d800560df20015800a8006e011a001b804d8006e0126001b804c8006e0a92001b829f8006e08fe001b837d8006e0dd6001b80cc8006e10ae001b85e78006e034a001b845c8006e03d6001b80b08006e0e1a001b83908006e10520b50800ac1dbc002b0213000ac25cc002b027d000ac09ec002b01ef000ac08cc002b0adb000ac1be4002b0533000ac0274002b0091000ac025c002b0471000ac1494002b0523000ac0664002b0857000ac2f3c002b06fb000ac1bac002b01a5000ac22e4002b01eb000ac0584002b070d000ac1c84002b082905a84003612e6000d813e8003604f6000d80038003603de000d8005800360186000d84d280036018a000d80f6800360216000d80f8800360426000d811980036001a0015800a8006e08a2001b800d80406027201018384804060e160101818f8040610ea010185c98040606ca010183b68040606e2010184de8040600820101843f80406134e0101819c80406007e010183e38040600560101801380406100a0101863c80406020a010180808066e0f8a07d4809cc07b40273001b009cc1be402730233009cc084c027300d3009cc25cc0273027d009cc09ec027300c3009cc0314027300c7009cc042c027301f3009cc07c4027301ef009cc2b6c02730865009cc05840273013900cdc06ac0337027100cdc066c036b041b00dac1464036b05fb00dac0c24036b0c7300dac0524036b064700dac03cc191d019b84b98066e15b6019b813e8066e04f6019b80f78066e03e2019b80f98066e03da019b80858066e0186019b800d8066e0356019b81388066e018a019b837c8066e0466019b81098066e01a6019b84328066e02c2019b809c8066e0d0e019b83488066e036a019b83618066e0d8e019b83978066e0576019b81e58066e09ea019b84c88066e11ae019b80028066e13e6019b81058066e0082019b80cc8066e033601bf80f4806fe03ce01bf83a5806fe185a01bf8215806fe13ea01bf84e9806fe005601bf826e806fe190604fa80dac25cc036b0adb00dac2194036b0ac700dac1e84036b079d00dac1e64036b079500dac1e44036b068700dac09f4036b027b00dac030c036b00c500dac031c036b023300dac31cc036b073100dac09b4036b0c5300dac229c036b027500dac088c036b070d00dac0984036b01bd00dac06d4037f02b900dfc2ef4037f028d00dfc2edc037f086700dfc2e54037f02ff00dfc1f74037f087f00dfc00fc037f078f00dfc1e34037f079300dfc1ef4037f079700dfc202c037f079b00dfc242c037f079f00dfc020c037f098b00dfc00bc00e101b58563806d60f4201b583ce806d60f3201b583ca806d60f2201b580da806fe185601bf81fa806fe082a01bf8511806fe00d20c3c80dac0014036b01b500dfc03cc037f002100dfc318c037f0c8f0220406f6033601bd854c822e2036b064500dac304c036b05f500dac269c036b07ab00dac010c036b07b700dac21fc036b098b00dac00bc036b007100dac01ec036b007f0637406ae046601ab8109806ae10ca01ab80b0806ae05da01ab8455806ae115201ab8361806ae0d8e01ab815d806ae079601ab828a806ae09ea01ab813a806ae044601ab84c8806ae0f5601ab8386806ae0f6e01ab8130806ae11ba01ab838f806ae130e01ab80cc806ae0e9601ab8406806ae138201ab8616806ae041601ab84d3806ae020a0c6c809cc219402730ac7009cc1e840273079d009cc1e6402730233009cc267c02730b99009cc305c027303eb009cc13b4027305ad009cc0b6c02730797009cc31cc027302ed009cc1cc402730005009cc1e6c027305cf009cc1d040273026d009cc1e7c02730a51009cc229c0273080d009cc013c02730079009cc09d40273083d009cc011c1901001b837c8006e0466001b81098006e01a6001b84b98006e04fa001b813d8006e03de001b80618006e134a001b80628006e0216001b80f88006e15b6001b800d804e60d9201398384804e60e16013983b6804e60e6201398136804e600820139805d804e601ba013980b1804e60f4e01398191804e606e60139819d804e6074601398504804e6007e01398015804e6004e0139863c804e6020a01398080804e60f8a07d4806ec04a401bb012f04df402ee06d200bb843c802ee06c600bb80938058a0083020b0020c085c0efd001b837c8006e0466001b81098006e01a6001b83438006e12e6001b813e8006e04f6001b80f88006e018a001b84db8006e0186001b80638006e03e6001b80f78006e15b6001b84328006e02c2001b800d801060046004183d38010614120041841d801060f42004183ce801060f32004183ca801060f2200418020802ee017600dd854680376052200dd814d80376057a00dd843380376057e00dd83c5803760fba00dd801f8037618e600dd8176803760e6200dd83c680376060600dd83a0803760f7a00dd840580376114e00dd855a8037604ea00dd811180376010600dd83868037600e200dd813080376005e0a42805dc25cc01770adb005dc09f40177027b005dc07bc017701f1005dc0314017709b7005dc084c01770023005dc010401770233005dc219401770161005dc1be4017700d3005dc031c017700f7005dc0524017700bb006ec13e401bb0c8f01e7402ee01ee00bb83d3802ee141200bb841d802ee0f4200bb83ce802ee0f3200bb83ca802ee0f2200bb84b9802ee04f600bb813e802ee018a00bb8063802ee15b600bb8639802ee0e6200bb8136802ee00b600bb8190802ee079a00bb81fb802ee082e00bb83ee802ee156a00bb83e7802ee00d200bb83dd8288a00b70005002dc323c00b70ad9002dc268400b70043002dc1e5c00b70a29002dc1e7c0f35004181388010605da004184c682722004709730011c2b6c004708650011c08cc0047027b0011c1be4004706910011c05f4004701170011c25bc004701630011c05a4004702710011c0bb4004708ab0011c22a4004702230011c09e40047070d0011c243c004708dd0011c09cc0047019b0011c079c13ad) (ReplayFast.packedGroup 3 0x105813e80416018a0105804d804060d22010184b98040604f6010180808041601520105833d804160d120105814b8041607ae0105807b8041600420105852e80416027e010580b58041613de08e88080c045c0203014b0080c05a4020301750080c1d4c02030a5d0080c03040609009b80968026e02460ad0800dc1dbc003709a9000dc25cc0037027d000dc09ec003701ef000dc26d400370533000dc1f9c00370531000dc14bc003703d1000dc1f8c00370799000dc1a4400370117000dc1eac00370689000dc1e74003700a9000dc1e840037014b000dc20ec00370825000dc2a140037052b000dc2e5c0037019f00d2400560ede001581098005612e60015813e8005604f6001580f7800560466))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x19b80ba8066e14ba019b806080b32027309a9009cc1e4c02730797009cc1e6c0273079f009cc04b402730123009cc04a4027307a9009cc15bc13f5010584b98041604f6) (ReplayFast.packedGroup 0 0x19b808b8066e12e6019b813d8066e04fa019b80628066e0272019b80a58066e02d2))))
def a14 : List (Nat × Nat) := [(6,0x7e03e41e00e106082f815c0a802080c0052020), (10,0x3f81f20e1064830417c0ae054010407e028), (13,0x8003f81f80f207083601920c105702a0130080038813408203e01800b8050020), (17,0x1fe0f907203841b00d406082f813009203e81c409a04101f00c0052020), (32,0x2000ff07e03841b40d806a033c1980c9), (45,0x1da816c09003701a80c805001f00c005e029010006402200e), (77,0x3f819c0ae03881bc0c802f), (93,0x4001f80f906c03381700ae04981c40d4064026811408203e01800b8052020), (110,0x33812607103781a80c802f), (128,0x7f03e41c20d8067030415009804802000fa071037013408203e01800bc050020), (130,0x7f03e41c20d8067030415c0a804c024010007d038813408203e01800bc050020), (156,0x3f8150071037819005e028), (205,0x14107f03e41c20d806082a012008003e81c409a04101f00c005e028), (222,0x10007903841bc0d806b030413a092)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x12384768048e1416012385298048e0cb6012383318048e0fda012383498048e0cde0123834a8239a020b0c010082c23cc020b026b0082c043c020b01130082c22bc020b08c70082c2af4020b06f10082c1ffc020b0a6704d14026612e60099813e8026604f6009980f88026603de009981198026615b60099837c80266132e0099831b802660f360099804e8026601220099804b80266094e009984d1802660bd6009980cc802660df6009980d6807aa0127039b0049c02441629008d80cf80236041e008d80d98023602c2008d845b8023615d2008d838d82302009702710025c027c009700a30025c1a1c0097010b0025c084c009702330025c25cc00970adb0025c09ec009709f70025c01ac0097004b0046c190c011b012b031a401ae12e6006b813e801ae04f6006b80f9801ae03de006b813f801ae10c2006b8105801ae0eb6006b83bf801ae0e96006b838e808220097000d0025c1a8c009706a50025c1a84009700150025c241c0097002f0025c0014009702fd0025c04ac05e9002f8209800be0256040a800ac0034002b0145000ac059c002b0923000ac204c002b016f031b40036135a000d8006800560256001583d48297a001b06370006c2654001b01250006c047c1579000b80f68002e000e000b80858002e12e6000b813e8002e04f6000b80f88002e0426000b80f78002e0466000b856d8002e0df2000b800580036018a000d8006800561352001583b7800560f26001583cb800560f36001583cf80056101a001583e380056002a002f8228800be01a6002f8432800be02c2002f8046800be005e004b85638012e0ad2004b82968012e07b2004b82648012e1742004b829d8012e0592004b83d08012e18e6004b81768012e0e62004b832c8012e0f3a004b82af8012e04e2004b83a08012e0f96004b83cc8012e0042004b84538012e0096006b83ca801ae0446006b8485801ae0fc6006b80de801ae00d60093860582a5a005f02330017c084c005f076f0017c25cc005f0adb0017c09f4005f027b0017c07bc005f08650017c0584005f06f90017c034c005f04510017c07c4005f00c50017c26a4005f07930017c1e5c005f079b0017c1e7c005f080d0017c1f1c005f00c30017c031c005f00930017c0264005f00fd0017c1e9c005f02cb0017c15b4005f03db0017c133c005f053d0017c2824005f07ad0017c0524005f06890017c0bb4005f07310017c1e8c005f06590017c1d04005f07cb0017c229c005f004b0017c09d4005f02230017c242c005f07d70017c020c005f002f0038403f60ede00fd84b9803f615b600fd80be803f6019200fd80a5803f614ba00fd8057803f6055a0c728064c05f4019306910064c02a40193068905a2402be022e00af852e802be0ea602c6804cc1dbc01330271004cc048c01330129004cc0bb4013307cb004cc1cbc013304cb004cc1eac0f69009383b78024e12e60093856d8024e0972009382988024e07a2009381608024e05da009380be8024e022e009383448024e01ee009385a68024e04e2009380a5823ca011b00150046c1144011b000d0046c02340127052d0049c024c0a75008d8051802360466008d8003802360426008d8006802360ede008d84b98023615b6008d813e8023604f6008d80f780236002a008d84328023602c2008d837c8023601a6008d8228802360016008d80f88023603da008d805780236011a0099804980266013200c9829a80326097600c9829e8032608e600c9837d8032601fa00c98466830d2015f00a30057c08cc015f02130057c1dbc015f09730057c2b6c015f027d0057c09ec015f01ef0057c2194015f01610057c1144015f010b0057c07c4015f04b90057c2b3c015f05310057c0f44015f00c90057c31cc015f02ed0057c045c015f00f70057c14ac015f02710057c23cc015f013f052840056001a001584d4800560f26001583cb800560f36001583cf80056101a00158520800560ede001584b98005604fa0015813d8005600160015806180056018a001580f680056000e00158085800560426001580f78005604660015856d800560df20015865380056002a00af8082802be158e00af82b4802be0ad600af8296802be07b200af81a3802be099200af85d0802be0f4200af8348802be0d1200af843f802be159600af83ce802be015200af83cc802be015e01ab8055806ae02ea01ab83ca806ae01be01ab83f1806ae179a01ab83c5806ae0f7601ab80bb806ae059201ab80cf806ae02c201ab80d2806ae10ae01ab82af806ae164a047a80bbc302c02ef0a5100bbc2e3c02ef07d300bbc218414f10105800a8041612e60105813e8041604f6010580618041603de010584d4804160f26010583cb804160f36010583cf804160f82010583b780416018a010581098041604660105856d804160df20105800d80416027201058082805de033e01778107805de02c2017780d2805de116e01778132805de10ae01778131805de0e3601778386805de0e2a0177846d805de118e01778139805de04d60177840d805de0286017780bb806ae02d601ab80cd806ae0f4e01ab82b8806ae0ac601ab823e806ae141201ab847f806ae17d201ab834e81f120337069100cdc045c1031010584b98041604f60105813e80416018a0105856d8041604660105810980416002a0105800d804160272010584d4804160f26010583cb804160f36010583cf804160ede010580638041613ee010580828066e0f4e019b81658066e0ada019b81a48066e099a019b81ed8066e1412019b807b8066e0292019b841d8066e0f42019b83ce8066e0f32019b83ca8066e0fc6019b83ed8066e0f16019b83dd8066e14b2019b80348066e027e019b84858066e103a019b840d8066e0d5209fa8082c25cc020b027b0082c09f4020b00c50082c04e4020b076f0082c084c020b01ef0082c2b6c020b06910082c045c020b010500cdc21840337020b00cdc1d2c0337026300cdc066c035700a900d5c19ec0357068900d5c20640357029700d5c05ac14b9) (ReplayFast.packedGroup 3 0x1298171804a610ce012980cc804a610ae012984ff804a6114601298452804a6030a07588082c26b4020b00a30082c1a1c020b09730082c09ec020b00f50082c0414025307a90094c104c025301230094c3004025308f30094c043c14ad0105807a80416135e010583ce804160f32010583ca804160f2201058051804160d0e010581198041612e60105856d8041604f60105837c80416013a0105804880416012e01058082804a60246012981f8804a61766012981fd804a603320129842b804a613fe01298451804a6114a012980c281d62020b0c010082c23cc020b01050094c043c025301130094c268402530abd0094c299c0f2d012380028048e02820123809f8048e028a0123851f8048e13b2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x27b0082c1be4020b00f50082c0414028306a300a0c23cc0283014500a0c272c0283096700a0c00140283024b00a0c2ea40283041300a0c1e3c0283009d00a0c02440283009700a0c1fa402830bb300a0c0fec02830a2b00a0c1bec0ffd012984b9804a604fa0129813d804a603e6012980f7804a605fa0129804e804a601220129804b804a6054a) (ReplayFast.packedGroup 1 0x82c26bc020b079d0082c1e64020b07950082c1e44020b00a30082c1a1c020b09730082c2b6c020b))))
def a15 : List (Nat × Nat) := [(5,0x3f01f20f0070830417c0ae0540104060020), (6,0x3f819c0cc03881bc0c804c), (10,0x2520fe067033010007d03881bc0d806802600fc078030), (23,0x7f033819809803881bc098018), (37,0xfe07e03e41c20cc064830415e09204801c40de04c02080fc060029), (53,0x2000fc07903b81c20d806783301920c10578288124041), (70,0x8003f01c20d806a03301920c105f02e015e091), (73,0x1fc0fc066030417c093026012008203f), (76,0x3f81f20e106703301920c105f02bc144092027013008203f), (87,0x5c019c0a804802000fa0710370134060028), (100,0x2800b605402600fa07102080f8060020), (126,0x3fc1f20e406a030417c0b6054026012007d03881b809a04101f00c0050020), (130,0x1fc0f907203841b00d4066030417c0af051026012408403e81c40dc04f026012008203f01800a4040011), (145,0x171032014009e04c02401140700300148080032011), (148,0x3f81e40e106603241820be0578288124090026010407e010), (187,0xd606872e8155023811008003f01e40e106c03501a00cc05102480fa04d0180080032011), (205,0xbe02000fa074038817009a041)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x10580828067e12fe019f80788067e0332019f83b28067e0476019f80ca8067e050a019f81bf8067e062a019f852e8067e000a019f809f823b2032b06fb03ba40616064a018581d880616052a018580cb806161506018581ab806160656018580d882ba2020b009d0082c0244020b097f0082c0664020b0a110082c0dec020b06fb03ba400e6013200398025800e60df200398119800e612e60039813e800e604f6003980f7800e6042600398046800e613ee0039804f800e60d0e00398085800e603e6003980f8800e615b600398035800e6020a00398078800e6030a003980ca800e6083e00398187800e6000a003980cb800e60b4e0039837e800e6036200398574800e615ae00398230800e6096e00398008800e60cd60039800f800e615460039801c82742032b010b00cac1be4032b023300cac25cc032b027d00cac09ec032b01ef00cac084c032b008d00cac27dc032b004b00cac0264032b01f100cac07cc032b0adb00cac01ac032b010500cac0614032b07a900cac2824032b083b00cac1e84032b079d00cac1e64032b00c700cac027c032b00a300cac045c032b075300cac04fc032b014500cac05ac032b018700cac2e54032b078f00cac06ac032b02e900cac067c032b07e900cac0254032b02ab00cac0664032b085700cac27fc032b08b900cac228c032b0a2f00cac0654118101ab84b9806ae04fa01ab813d806ae018601ab85ca806ae0f1e01ab83c9806ae0f2e01ab83cd806ae0f3e01ab83e0806ae0f5201ab8504806ae014601ab8047806ae12ca01ab8155806ae0f8a01ab80cc806ae10ae01ab84ff806ae117201ab83908228a033f016f01744061e1446018780d18061e000a0bd480c2c027c030b00a300c2c25cc030b027d00c2c09ec030b01f300c2c07c4030b021300c2c07bc030b023300c2c2b6c030b06f900c2c0274030b009100c2c025c030b018500c3c067c030f018700d5c0b9c0357086700d5c0aa4035706fb00d5c06b415ad019f81198067e0df2019f81fb8067e077e019f82008067e0df6019f80d682b5a030f023300c3c1be4030f019700c3c061c033f058100cfc1254033f06fd00cfc06c415ad018781198061e033e018780cc8061e10ae018784ff8061e1172018784518061e114a018783908061e030e070c80cfc1be4033f0be500cfc126c033f0a5100cfc1bec033f013f00cfc1ffc033f081b00cfc09ac118d0185804b8061601220185804e806160146018584b98061604fa0185813d8061603e6018581098061603de018581198061615b60185808b806160ea6018580b58061602ce018584338061602de018581508061603320185842b8061613fe0185845c80616114601858452806160e42018580c381c3202df009f00b7c028c02df097300b7c09f402df027b00b7c07c402df01ef00b7c2b6c02df06f900b7c1bec02df06eb00b7c1ffc02df0b4f00b7c236c02df073100b7c09cc02df01a900b7c243c02df027900e34059e01460167808b8059e0ea6016780b58059e028a0167809f8059e12e60167813d8059e04fa016780638059e013e016781098059e03de016781198059e04ce0167856d8059e0df2016785418059e1446016780d18059e000a016785da8059e129a0167842b8059e1172016784588059e04c6016780ff8059e033601678139822ba020b009f0082c08cc020b06f90082c269c020b080d0082c2904020b01670082c2f04020b03050082c04140831016784d88059e0f3a016783cc8059e0f2a016783c88059e13ee016781288059e0466016784b98059e15b60167837c8059e013a016780488059e012e016785858059e02ce016f85dc805be05ca016f8433805be0332016f837d805be035a01ea80b3c26c402cf079d00b3c1e6402cf079500b3c1e4402cf009f00b3c028c02cf023300b3c25cc02cf0adb00b3c09ec02cf06f900b3c2a0c02cf0a5d00b3c04fc02cf014500b3c05ac02cf01a300b3c001402cf0b5700b3c0fcc02cf03fd00b3c2ebc02cf085700b3c2f3c0379009984b98026604f60099813e8026600960099806280266013e0099837c802660466009980f7802660426009980468026602160099856d802660132016783858059e0282016780948059e0416016783bf8059e0432016784bf8059e013a0167859f8059e064a0167814a8059e032e035680a0c04ac0283012100a0c049c10e5012981cf804a6074a012984d3804a60f5601298092804a6023e0129840b829a201330973004cc09f40133027b004cc07c40133004b004cc0314013309b7004cc1be401330233004cc07bc01330213004cc0234013309f7004cc042c01330adb004cc01ac01330129004cc02640283012b00a0c04840283012700a0c2f0416010099804c81932025309730094c09ec0253027d0094c03140253009f0094c0944025302330094c1be40253012900a0c03c40283012b00a0c04840283012700a0c1ea402830a2900a0c1e7c0283079b00a0c1e5c0283079300a0c1e3c02830a6300a0c2e540283000500a0c065c02830c6300a0c2a2c02830ae905c7404a612e60129813d804a604fa01298062804a6013e01298119804a60df20129804c804a60832012981828041601ee0105800280416032e01058631804160b3e0105822e8041603620ae8804cc25cc0133027d004cc09ec013301f1004cc07bc01330233004cc2b6c013306f9004cc027401330091004cc025c01330125004cc047c01330abd004cc1f4c0133079b004cc1e5c013309a3004cc1e4c013309a1004cc1bec0133078f004cc2e44013301ad056b4012e0df2004b81198012e12e6004b813e8012e04f6004b80f78012e0426004b80468012e13ee004b80858012e03e6004b80f88012e04ae004b856d8012e0126004b80258026602520099803580266013201058082805060c860141804e8050601220141804b80506095601418307805060be2014180cc8050610ae014184ff8050611460141845280506030a07588035c25cc00d7027d0035c09ec00d701f10035c1d7400d5) (ReplayFast.packedGroup 3 0x4e100c2c065c079d0167804f8059e01460167808b8059e14ba016780b380616028e0185804a80616183e04d28082c0f24020b02b70082c065c09b5009984b98026615b60099813e8026604f6009980f88026603de0099864f802660e5e00998371802660dc20099843280266042600998119802661152009985c080266117a009984998026603d208dc8025c263c0097083b0025c1b0c009709730025c279400970a670025c022c009700950025c268c009704690025c278c009701990025c222c009702430460400e6013e00398051800e60df200398119800e612e60039813e800e604f6003980f7800e6042600398046800e6021600398025800e601320039801c80416030a0105804e804160122))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4b813d8012e03de004b81098012e011a004b80858012e03e2004b812b8012e15b6004b813b8012e193e004b84328012e0d86004b856e8012e1682004b80258041601320105813880416043e010580828059e02ce018584338061601160185804a8061605660185814e80616033201858445806160486018584f18230202cf009f00b3c059c030b) (ReplayFast.packedGroup 0 0x12e03da004b801c8012e013e004b837c8012e0466004b84b98012e04fa))))
def a16 : List (Nat × Nat) := [(28,0x3f81f80f907083301920c105f02bc0e204101f80c0052020), (37,0x3f01f20f007083241820be05782480e204101f80c0052020), (53,0x10007e03c81c20d806783301920c10578288124041), (76,0x3fc1f80f907703841920c105f02bc124041), (148,0x7f03c819c09303881bc0c804e), (160,0x1fc09303881bc0c804f), (183,0x17c08003e41b00c906082f81760b7057828812407d036010407e03a), (195,0x2f812808804001fc0f906c02e014409804001f80fa04f02681140780300148080022004), (202,0x3f81f80c105f02ec12603a)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc5000bc031c002f0233000bc2b6c002f06f9000bc03dc002f00170047c058c011f07a70047c2f04011f04170047c3174011f00050047c04fc011f08e30047c004c011f00110047c1674011f045b0047c06c415d1001784d38005e101a001785208005e0002001783d38005e1782001783258005e0f5a001780928005e023e083c8000c03dc000306910000c045c0003096f0000c02ac000300b30000c052c000301690000c1d5400030a610000c068c0003026b0000c001400030001000bc22bc002f031d000bc1064002f03c7000bc09cc002f011f000bc2004002f09ef000bc005c11d1004f80038013e0016004f837c8013e0466004f80f68013e12e6004f813e8013e04f6004f80f78013e0426004f80468013e13ee004f80a38013e15b6004f80358013e0072004f80858013e03e6004f84d68013e135e004f84068013e0f3a004f85208013e0f32004f86538013e0f2a004f83c88013e0096004f80278023e1772008f81dc8023e0666008f82558023e08ce008f807a8023e000a008f84b78023e0fbe008f80558023e0f16008f83dd82df2009f09af0027c1e74009f09f70027c1a1c009f09730027c09f4009f027b0027c07c4009f0adb0027c1be4009f002f0027c0bec009f02fd0027c2e54009f06910027c25bc009f012b0027c0424009f078f0027c24b4009f01750027c1e4c009f02790027c0564009f09010027c1f84009f02750027c1bec009f08db0027c231c009f06ef0027c0874009f01c70027c06a40e61002f84d6800be0cae002f800f800be01ea002f80178013e009e008f83d38023e0822008f83218023e1696008f85048023e000a008f86528023e11da008f834a8023e007a008f80b88023e18be008f84958023e11fe008f834e8262a009f00f50027c007c009f09ad0027c25bc009f00ab0027c02c4009f014b0027c2834009f08ed0027c23a4009f0a0b0027c3004009f08f30027c0014009f06a10027c043c009f01130027c103c009f03c30027c104c009f0a150027c19941255002f8006800be005e004f83528013e0d420c7a8025c25cc00970adb0025c07b4009709ad0025c203400970a410025c329c009706870025c09440097010b0025c09f40097027b0025c07c4009702130025c08cc009706f90025c18d4009702f50025c18cc0097040b0025c265c009706370025c2654009706910025c25bc009707ab0025c00140097079b0025c20ec009700b30025c052c009701690025c1e5c009709cb0025c315c0097000d0025c03e4009707c90025c30440097010f0025c1ed4009708f70025c31f4009709070025c09bc009705910025c2a2c009702490025c1bf4009701a1044b400e6001600398003800e60df20039801c8012e0096004f80278023e1726008f83b68023e0f3e008f80c28023e0f3607968027c00e4009f06f90027c08cc009f01ed0027c25cc009f027d0027c09ec009f01ef0027c084c009f008d0027c042c009f01f10027c2b6c009f0c9f0027c0264009f05070027c0aec009f05190027c0f2c009f0add0027c279c009f04f50027c087c009f00050027c11b4009f008b0027c143c009f04fb0027c03cc009f09e30027c318c0855004b80038012e0016004b801c8012e0096004f81d68013e0122004f80ca80df2009706f90025c08cc009701ed0025c001c009709730025c09f40097027b0025c07bc009702130025c002c0097008d0025c27dc009700390025c2b1c009707a10025c1e74009707990025c1e54009707910025c027c009700a30025c042c00970adb0025c01ac0097004b0027c025c009f008f0027c051c009f02a70027c30b4009f04b30027c0ef4009f0b910027c11ac009f00f30027c2944009f00050027c1f7c009f004f00b2c017c02cb016500cfc318c033f083300cfc315c033f0ae900cfc27bc033f01b104f44051e12e60147813e8051e04f6014780f98051e0426014780f78051e04660147856d8051e0df2014780cc8051e10ae014784ff8051e11620147845c8051e1146014784528051e03fe014783908051e118e0147838c81c32026304b50098c04dc0263013105604023e0072008f837c8023e0466008f80f68023e12e6008f813e8023e04f6008f80f78023e0426008f80468023e13ee008f856d8023e00d6008f804b8023e0096008f81288023e0216008f804a8023e013a008f80478051e177e0147820e8051e0ca6014782fe8051e06160147830c8051e1482014780028051e01e60147800f8051e101a014786318051e11da014783cf8051e08be014780b28051e0f36014785748051e02de014783cb8051e023a0a8a804bc25cc012f027d004bc09ec012f01f1004bc07bc012f0233004bc2b6c012f06f9004bc1924012f009d004bc0244012f009700a3c12bc028f061300a3c17d4028f06fb00a3c06b415ad004b84b98012e04fa004b813d8012e03e2004b80f78012e04ae004b81198012e15b6004b837c8012e0c7a004b804e8012e0122004b804b8012e14d6004b83068012e0bda004b837d8012e035a0ad6801cc027c007300a3001cc1be400730233001cc07b400730973001cc09f40073027b001cc07bc00730213001cc02340073010b001cc07c400730257001cc2b6c007300390025c034c0097004b00a3c1b24028f06dd00a3c1c2c028f088300a3c1db4028f073100a3c0104028f07a100a3c09b4028f079d00a3c1e64028f010500a3c0314028f016700a3c0614028f079700a3c1e6c028f079f00a3c29a4028f087b00a3c21fc028f010f00a3c049c028f088500a3c206c028f013f00a3c0514028f014700cfc05ac033f019f00d5c21f40357028100d5c1e3c0357009500d5c023c035707e900d5c2bcc0fc1019f808b8067e0466019f837c8067e1506019f860f8067e0346019f80028067e0622019f81898067e03620ae880c2c1b24030b079300c2c2cec030b078f00c2c02541721016784418059e0fa60167819b8059e0f360167804a8059e0f2e0b3a8082c220c020b0a670082c0cd4020b07970082c02541675) (ReplayFast.packedGroup 3 0x9180be8024612de009180b1802460156009180598024602d2009180958061a002f0973000bc09ec002f027d000bc0314002f06f9000bc08cc002f01ed000bc07bc002f0213000bc0234002f010b000bc07c4002f0adb000bc26c4002f09a7000bc1e74002f080d000bc1e64002f0a41000bc1e54002f0ca7000bc1e44002f008f000bc005c01230bb30048c12c4012300050048c1a440123096f0048c02ac012300b30048c05a40345008f84fb8023e0426008f85ca8023e060a008f81808023e0606008f83c78023e0f56008f83488023e12de008f80b18023e0f26008f80b48023e024a008f83cb8023e01f2008f83e981e6a002f09a7000bc2034002f0a41000bc25cc002f027b000bc09f4002f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb9d004fc0f34013f078f004fc1f74013f0793004fc1f3c013f0797004fc1eec013f079b004fc2a1c013f079f004fc04fc18b9003180bd800c60d0e00318002800c6194a00318476800c60062009f801e8027e02e2009f862f8027e147e009f847d8027e148e009f847f8027e0d3a0a3c804bc049c012f012b004bc0484012f0bc10580402460d22) (ReplayFast.packedGroup 1 0x4fc1e9c013f0a09004fc20ec013f07a1004fc1e74013f0799004fc1e54013f0791004fc007c013f00f1004fc05ec013f0031004fc0c84013f))))
def a17 : List (Nat × Nat) := [(0,0x2000fe07c836019c0b804c02000fa071037813809a04502080f8060029010007c022004), (11,0x3f81f80f9078038419c0c906082f815e09e038813809a04101f00c0052020), (23,0x3f81f80f2067033015009804001c409e04c022810407c030014808003e011), (24,0xfe07803881b80c005e02a014009004101f00c005202000f806402200e), (28,0x7e03e41e00e106082f815004101f80c0052020), (37,0x1fc0fc07c83c01c20ce064830415e090038813809804101f00c0052020), (39,0x3f81f80f907803841820be05402480e204c02080c0052020), (71,0x2000fe07e03e41e40e407083381920b804801c40c804e026811408203e01800a4040010), (72,0x4001fc0f906c02e014409803e81c409e04d022810407c0300148080022004), (75,0x1c541fc0fc03e01c40de04f), (79,0xfc051026012408403f81f00f007103701800bc054027813409004502080f8060029010007c022004), (130,0xe283fc1f20cc05f02e013c093026012008203f), (152,0x3f81e40f00510278124070037819009e01e), (163,0x1f20e1064830417c0af051027c124041), (179,0x1fe0f906702f817009e049813808203f), (194,0x63407f83e417c0b804f024c08203f)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3128016c06c4005b01a10417400a60636002981cc800a60512002981c7800a6066a00298002800a612de0029807a800a6003e00298055823b2004706f90011c08cc004701ed0011c25cc0047027d0011c09ec004701ef0011c084c0047008d0011c042c004701f10011c2b6c00470c9f0011c2194004700990011c2d04004702710011c087c004700290011c008c005b02bf0016c1384005b03cf0016c1a34032d0029826c800a60a1a00298282800a60232002980be800a612de002985cd800a6029608f2800bc00e4002f0687000bc1be4002f0233000bc07b4002f0007000bc25cc002f027d000bc09ec002f01ef000bc084c002f000b000bc0234002f010b000bc005c005300290016c0c7c005b03ad0016c0e4c005b03a90016c0a3c005b00050016c05e4005b06910016c02a4005b00ab0016c02cc005b016900d1400a60df200298119800a603da002984b9800a604fa0029813d800a603de00298109800a6011a002984fb800a60216002980f9800a604ae0029856d800a600d6002980a3800a6009e00298063800a601860029806d800a6005a0029828b800a6083600298329800a6174e002981d3800a6061200298259800a6000a00298520800a601e600298084800a6003e00298476800a6007a00298075800a6125600298503800a616de002980148049e13820127806a8049e006a012785268049e01d2012783f78049e026e07628016c25cc005b027d0016c09ec005b00c30016c031c005b0ac70016c1e84005b079d0016c1e64005b07950016c1e44005b06870016c1a44005b01270016c0c2c005b02b90016c2ef4005b028d0016c0a64005b0b950016c0a9c005b01790016c1f74005b087f0016c1e3c005b01090016c02a4005b078d0016c1e4c005b00b10016c1ef4005b07970016c2c9c005b07fd0016c1e6c005b00290016c00b4028b08fb00a2c1e7c028b082b00a2c00d41315012783488049e12e60127813d8049e04fa012780638049e04660127837c8049e01e6012780908049e1576012780bc8049e000a0127825a8049e18c60127800f8049e08be012784768049e15d20127802f8049e0362012782d18049e023a0c1e8090c1a4402430ac70090c1e840243079d0090c1e64024307950090c1e44024306870090c02a4024300ab0090c02cc024301690090c288c024301a30090c0014185500db83438036e0c9200db83238036e05fe00db820a8036e02f200db83488036e000a00db80548036e015600db80598036e02d201a28027c1a1c009f027b0027c18f4009f02f70027c18ec009f040d0027c2f8c009f06310027c29ac009f01790027c1a44009f00050027c0424009f00a90027c02ac009f00b10027c2764009f065b05254005e00720017837c8005e0466001780f68005e000e001784b98005e04fa0017813d8005e03de001781098005e0016001780468005e0216001780f98005e04ae001781338005e04ee0017800b8013e0dbe004f83608013e0dba004f857a8013e113e004f80278036e018e00db80628036e018600db80908036e04fe00db80788036e028200db80b18036e076200db81918036e052600db80028036e024a00db84bf8036e033200db83b28036e0ea200db811d8036e04ca00db84768036e01d600db809f8036e01d200db806d82092024b097d0092c04240061012184b98048604fa0121813d8048603e2012180f7804860e120121838580486137a01218062804860f8e0121857a804860d0e012180858048604260121809080496110a012581d8804960646012581d18049605260125832c80496000a0125810580496122e012583e580496021e012580928049e1036012780a58049e028a012780548049e0cfa09068090c25cc0243027b0090c09f4024300c50090c2bd40243070b0090c27dc0243010b0090c07c4024302130090c07bc024302330090c2b6c024306f90090c25bc024301630090c02ac024300b30090c02d40243014b0090c05a4024301290090c082c024309170090c1dfc024307310090c09b4024301210093c0a54024f087d0093c0494024f078f0093c21ec024f07930093c1e7c024f079b03cb4048604260121810580486122e0121808b804860d22012183848048612e60121813e8048604f6012180f88048604660121856d804860df20121807b8048603460121860f804860eaa012180028048604d60121818980486118e0121842f8048603620121849d80486040a0a768027c2bd4009f09730027c2b6c009f027b0027c1be4009f09ad0027c0e6c009f031b0027c2c54009f03950027c0e64009f02890027c29a4009f00050027c1a2c009f01590027c1eac009f096f0027c02cc009f01690027c05d4009f0c570027c2a3c009f0c870027c2494009f0c610027c2434009f0b710027c1a64009f014f05d14005e0df2001781198005e03da001780038005e12e60017813e8005e04f6001780f78005e0426001780058005e011a001784fb8005e0072001780858005e03e6001780f88005e04ae001781338005e15b6001780358005e028e001780278005e018e001780628005e0186001784db8005e134a0017800b80486023e0121857e804861722012183c7804860f26012183cb804860f36012183cf804860146012180b1804860f4e0121815480486096e012185f280486077e0121862e80486027e0a50808fc03c4023f09f7008fc027c023f0af7008fc2e54023f078f008fc1e4c023f0797008fc1e6c023f079f008fc028c023f0163008fc1e9c023f030f008fc0c34023f029b008fc0a44023f0b4b008fc0af4023f0a09008fc20ec023f07a1008fc1e74023f0799008fc1e54023f0791008fc1f74023f078d008fc1ef4023f07fd008fc2e2c023f0b6f008fc23f4023f08fb008fc262c023f0029008fc00d4105500a380958028e0f520a5e804fc03c4013f0277004fc007c013f0091004fc2d2c013f0097004fc027c01470bc10051c107c01470a410051c0014014708ed0051c00f4014700eb0051c2dbc014700e90051c03541381) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x130014c307c0053005f04ec4008e0df2002381198008e000e002381098008e002e002380698008e0072002380f68008e12e60023813e8008e04f6002380f78008e0016002380468008e0216002380f88008e15b600238011800a60d9200298360800a60d8a00298385800a60ece002983b6800a610b200298398800a60082002983b8800a60052004f80168013e009e012781918049e0526012785ef8049e0d1a01968027c220c009f07a10027c1e74009f07990027c1e54009f06910027c05f4009f01170027c25bc009f00ab0027c02cc009f00b50027c052c009f01690027c013c024f087d0093c0a2c024f09e90093c248c024f09ef0093c09ac024f027304574013e0346004f860f8013e000a) (ReplayFast.packedGroup 2 0x2706f90009c08cc002701ed0009c25cc0027027d0009c09ec002701ef0009c084c0027008d0009c042c002701f10009c2b6c00270c9f0009c2194002700990009c141c002702bb0009c1464002703cb0009c2d040027021f0009c1a44002700050009c13740027050f0009c04740027))))
def a18 : List (Nat × Nat) := [(9,0x3fc1f80f907803841920c105f02bc12407002080c0052020), (11,0x7f03f01f20f0070830417c0a802080c0052020), (17,0x7e03e41e00e106082f815007102080c0052020), (22,0x3b81d60c105f02bc15a08e), (79,0x71536184001fc0fc07c83c81b00ce05c028813009204201c40c0054027813409004502080f8060029010007c022004), (81,0xd5e0fe03881bc0c804f), (109,0x4001fc0fc07c83c01b00ce05c0260120070027013408a04101f00c0052020), (143,0x71536184001fc0fc07c83c81b00ce05c026012409004201c40c806002a013c09a048022810407c030014808003e004), (144,0x8003e41e00d805c026012408003e81c009e04d022810407c0300148080022004), (146,0x4982400fe07803881b80c0054028013c09004101f00c005202000f8064022004)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf70011c008c00530b070014c05ec00530afb0014c2afc0053018d0014c1934005300210014c047c00530c8f0014c2bf4005301d503004008e01ee002384b98008e04fa0023813d8008e03de002380618008e134a002380f88008e018a002384db8008e018e002384fb8008e15b6002381198008e0426002380f18008e034a0023812a8008e03e60023812b8008e04ce0023837c8008e00460029808f800a6012e00298014800e603aa003980e7800e610ae00398458800e603fe00398463800e604ea0039802f800e614460039801c801ae1756006b8002801ae0042006b80728107a00bf07a7002fc1a1c00bf00ab002fc05c400bf013f002fc02a400bf081b002fc207400bf068b002fc043c00bf061b0027c2404009f0a050027c2cac009f07ad041e400e6144600398476800e600420baa8014c25cc0053027d0014c09ec005301f10014c0314005309b70014c025c005300c70014c1234005304b70014c2f94005300210014c288c005301890014c01a400530c5502434008e01ee002383d38008e14120023841d8008e0ba2002384d38008e0fa6002383268008e0742002382888008e0f360023862e8008e0f2e0023809f8008e0f26002385198008e0f1e002383dd8008e0fb6078a800bc05f4002f00ad00864004e13ee001383438004e0016001380f18004e04aa001384b98004e04fa0013813d8004e000e001380f88004e04260013812b8004e03da001381198004e15b60013837c8004e135a001384068004e1482001386538004e00260017817d8005e05f20017816b8005e05fa001785ca8005e0d22001784b78005e0f56001783c78005e0296001780b48005e02ea001783c98005e0182001780308005e0f2e001783518005e05c6001785338005e01f2001780e58005e01c608668009c26b40027080d0009c1e94002702550009c042c002709730009c2b6c0027027b0009c004c002f05cb000bc1044002f0193000bc18d4002f0021000bc03d4002f002f000bc323c002f04ab000bc07540be1001384fb8004e0d0e0013812a8004e0216001381098004e04ae001381198004e12e60013856d8004e04f60013837c8004e0d22001384b78004e0156001380598004e02d2001380098005e01ea001780178005e002e002380ea8008e010a0023805f8008e000a00238010823b2002f0489000bc0ee4002f0021000bc001411d9001380ba8004e02d2001380a58004e0d22001383438004e03c60013812a8004e0426001381198004e0df2001382e28004e0816001384cb8004e0c6e001381c68004e00c2001383cd8004e025a001380608004e0c16001383cb8004e0226001380e58004e019a09a08005c07b4001700070005c042c001709730005c09f40017027b0005c07cc001701f10005c084c001701ef0005c095c001702330005c2b6c001706f90005c002c0027008d0009c004c002f076f000bc005c00470c9f0011c0264004706c30011c1b1c004704c90011c133c004709df0011c2b74004702ad0011c09c40047089f0011c21ac0047017d0011c12ec004700fd0011c2a0c004709c50011c1e2c0047008b0011c0254004704290011c1f64004709e3025e4005e0026001784d48005e0f26001783cb8005e0f36001783cf8005e101a001785208005e0ede0017837c8005e0466001780f68005e000e001784b98005e04fa0017813d8005e03de001781098005e0016001780468005e02160017856d8005e13ee001786538005e00d6001780a38005e002e002382b48008e0aae002381ec8008e068e002382b38008e1742002382638008e0592002385df8008e0abe0023823d8008e0d22002380628008e0186002383448008e10fe002380798008e14360023804e8008e02120023800f8008e125a002385c58008e02ae002385b78262a002f09f7000bc09f4002f027b000bc07cc002f01ef000bc095c002f0adb000bc005c004700c70011c0314004700c30011c008c00530029001cc0b34007302cb001cc0a5c007302c7001cc04ac00730691001cc1a24007300af001cc052c0151002984d4800a60f26002983cb800a60f36002983cf800a6101a002983d2800a601ee00298014800e60f4e003982b8800e60ada003981a4800e6099a003981ed800e60ac60039823e800e6012e00398504800e602120039800f800e60f46003985c5800e616de00398503800e617de003983eb800e604820039829e800e604520039846d800e60dde01ba8014c03dc005309a90014c1e4c005307970014c1e6c0053079f0014c1dbc005306910014c045c00530029001cc028c00730753001cc052c0073013f001cc05ac00730b4d001cc19ec00730689001cc27bc00730c270516400a61352002983c9800a60f2e002983cd800a60aca002981eb800a60ac2002983e9800a60d12002983d5800a61076002985a6800a602960a848011c26a4004707930011c1e5c0047079b0011c1e7c004700230014c028c00530029001cc00ec007300af001cc00e4009f02cd0027c0274053d003b82b8800ee013a047c801cc04fc0073014d001cc294400730a73001cc0f740073003b01db400a6173e0029804e800a608c60c248011c15940047009d023c4005e1352001783c98005e0f2e001783cd8005e0aba001785338005e058a001782ad8005e07aa001784cb8005e08ee0017841d8005e1556001783488005e0d12001780958005e01ea0017804e8005e02120017800f8005e0152001780778005e0296001780738005e14fe0017847a8005e0d4e0aa68009c1be4002702330009c07b4002700070009c25cc0027027d0009c09ec002701ef0009c084c0027000b0009c02340027010b0009c07c400270adb0009c005c002700d30009c008c002700130014c1b24005306c10014c1b140053070b0014c0c7c00530b930014c1db4005303930014c0ea40053028f0014c2164005307310014c0104005300050014c269c005303390014c1dc4005306910014c03cc0053001f0014c00b4005308ed0014c0d440053005f0014c0474183d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1784d28005e002e002383d38008e14120023841d8008e0f42002383ce8008e0f32002383ca8008e0f2200238011800a6057a0029857b800a605ba00298546800a6172a00298181800a6061e00298148800a60fba00298097800a60f16002983c7800a6023e002983c6800a60fbe002983c9800a60f7a002980ea800a610ae002983cb800a6101600298433800a61162002983cd800a6156a002980b98037a004701ed0011c001c0047000b0011c0954004709730011c2b6c004702330011c09f40047027b0011c07bc004702130011c078c004701a50011c004c004700170011c030c004709a50011c07c4004700c50011c26dc004700c70011c042c004701f30011c095c004702670011c1be40047) (ReplayFast.packedGroup 2 0x4e12e60013856d8004e0466001380038004e04fa0013813d8004e03de001381098004e0016001380f18004e034a0013812a8004e03da001380858004e03e6001380f88004e04ae001381338004e0df2001384fb8004e0026001780638005e018a001780618005e136e))))
def a19 : List (Nat × Nat) := [(5,0x1f80f907803841820be0540104060020), (9,0x3f81f80f907803841820ae054024812007102080c0052020), (29,0x7f03f015009e03e010407e028), (39,0x76a0bf03c810007f03b01b80d4066032015009e03e)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17800b800860f4e002184ed80086082200218321800860c6a00218255800860c1e002182f88008614120021809580086021200218017800860d16002183398008600560021841d80086125a0021817d800860152002185c18008614ce002180af8008602ba00218107800860ec2002180718008602a6002183cb80086156600218562800860f2609aa800bc25cc002f0adb000bc07b4002f09ad000bc2034002f0a41000bc329c002f0013000bc002c002f01e3000bc0784002f0255000bc09f4002f027b000bc001c002f01f3000bc084c002f01ef000bc08cc002f06f9000bc1a44002f096f000bc05a4002f00170010c083c004301610010c22dc004302630010c1c6c0043070d0010c2304004307150010c236c004308c70010c09cc004302030010c2064004308b30010c22d4004301190010c0604004304d903b04005e00160017812a8005e12de001780ba8005e0156001784b98005e15b6001780f68005e135a001784068005e1482001786538005e0026001780e68005e03b2001781198005e000e0017813e8005e04f6001780f78005e0426001780f18005e034a001780858005e03e6001784fb8005e00960017800b80086054a0021817e8008612be02e2800bc26bc002f079d000bc1e64002f0795000bc1e44002f00f5000bc00bc002f0bb3000bc0ccc002f0467000bc1f7c002f0005000bc1e2c002f07bb05be4004e12e60013856d8004e0466001380038004e04fa0013813d8004e03de001381098004e0016001380f18004e034a001380f08004e04aa001380f68004e0216001380f98004e03e20013837c8004e00260017800b80086018e00218062800860186002184db80086134a00218010800960a2e0025820d800960baa0025832980096174e0025828c80096074e0025832380096148200258406800961656002583cf800960f36002583cb800960f26002583c7800960fb6002583c5800960f760025840580096004a00298184800a6041e002980b0800a6116e0029842b800a60e3600298259800a60e1a00298460800a60f860029838a800a6118e00298101800a61166002980bf800a60302002983d8800a60b420029802a800a6006a0c4a8012c2c74004b00050012c03cc004b0a230012c2b64004b00eb0012c010c004b00e90012c035c1601002184b98008604fa0021813d80086000e002180f88008615b6002181198008603da00218109800860216002180058008600260021800b80086018a002184db80086018e002180f78008603c6002180d2800860d0e002180f08008604aa0021837c800860042002581078009602c20025845b8009604ca0025842b8009604c60025838d80096127e002583868009611820025838a8009611b600258463800960dde002581398009604060025810e8009611660025845a800960472002580bf8009603020025811d8009611a20025836a800960d8600258012800a6157600298653800a602f2002983e6800a60bae002981d5800a60ca20029828d800a60c920029825a800a60b460029809d800a615da002980dc817f2004b06910012c2b1c004b07a10012c1e74004b07990012c1e54004b00a90012c02c4004b00b50012c05a4004b09e90012c2064004b0a630012c2e44004b011d0012c2fbc004b01b902bf4008612e60021813e8008604f6002180038008603e20021856d800860466002180f6800860426002180858008600160021800980086002e0021806280086136e002180f78008603c6002180d28008604aa0021837c8008601b600218012800861576002186538008602f200218185800860bae00218010800a6000a00298079800a6163a00298647800a611da0029856c800a60bfa00298034800a60086002980e5800a616da00298580800a600b206188012c1be4004b09730012c09ec004b02330012c001c004b02130012c07b4004b010b0012c002c004b02550012c2b6c004b00130012c005c004b027d0012c07bc004b01e30012c0694004b00db0012c030c004b00c50012c031c004b06870012c0484004b019d016d4005e12e60017813e8005e04f6001780f78005e03c6001780d28005e0d0e0017812a8005e04ae001782e38005e0c7a0017831d8005e081a001782838005e17c6001783188005e02f20017809e8005e0d22001780548005e0162001780ba8005e002e0025817b8009602c2002581328009610ae002583c48009614d60025830680096004e002585f780096039605ec800bc00140091001384b98004e15b6001381198004e000e0013813e8004e04f6001380f78004e0426001380058004e03c6001380d28004e03c20013812a8004e03da001380858004e03e20013837c8004e0026001781078005e02c20017845b8005e04ca0017842b8005e04c60017838d8005e127e001783868005e11820017812e8005e0e2a0017846d8005e118e001783778005e04e6001781358005e04060017810e8005e11660017845a8005e02fe001780c08005e0476001784688005e0daa001783618005e046e001783988005e04da0017800b80096018e00258062800960186002584db80096004600258012800a6160e002980bd800a615f60029855f800a615fa00298581800a6031a002981d7800a60a3e0029832a800a615da002980dc81802004b06870012c0094005300f10014c025c005308f50014c052c0053014d0014c02a4005300e90014c1a34005300d50014c0364005303530014c137c005305a503f8400960ba2002585138009601360025802182dea0047017d00ad4005e000e001781198005e0df20017846d8005e0dde001783438005e00160017812a8005e03da001780858005e12e60017856d8005e135a001781a28005e101a001785208005e194e001780548005e016e0017800b8008e0b960023831a8008e025e0023855a8008e037205f0800bc1a1c002f00a9000bc05d4002f0169000bc052c002f00b7000bc02d4002f00b1000bc25cc002f027d000bc09ec002f01f3000bc07bc002f0adb000bc01940049) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x96f0000c05a4000300010010c083c004301610010c22dc004302630010c1c6c0043019b0010c1c34004302730010c1c5411b5000184b78000602960001808b8000602fa000184db8000604260001812b8000604ce000184fb8000600020021841280086023e0021804880aaa0003096f0000c05a4000300b30000c02ac000302130000c058c0003017d0000c1a440003008f0000c0004004301a30010c00140775001780058005e0026001780e98005e039a001780ec8005e12e60017856d8005e0466001780038005e04fa0017813d8005e03de001781098005e03c6001780d28005e0d0e001780f08005e04aa001780f68005e0216001780f98005e04ae001784d68005e101a001785208005e194e) (ReplayFast.packedGroup 2 0x2183d3800860d0e002184d380086011e00218326800860c2a0021862e800860d16002180a5802a2000309730000c09f40003027b0000c07bc000300c30000c2694000300c50000c031c00030adb0000c08cc000302130000c0694000301f30000c07c4000306f90000c05f40003))))
def a20 : List (Nat × Nat) := [(0,0x1fc0fc07c83841920c1050027813009203e81c409a04101f00c0052020), (9,0xfe07e03e41e00e106082b815009202080c0052020), (11,0x1fc0fc07c83c01c20c105402480e204c02080c0052020), (16,0x8003f81f80f907903901c20ce06482e817009004001f00e2064027013408a04101f00c0052020), (17,0x7d03a01c40b804d02080f8052020)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc5000ec030c003b09a5000ec0074003f07a7000fc0ec4003f0323000fc0dfc003f0373000fc2824003f068b000fc19cc003f002b000fc02a4003f00b1000fc02e4003f096d000fc01cc003f07c5000fc054c0fa9001d81098007602c6001d8011800760282001d8131800760252001d8105822da00330777000cc24ec11b5001784d68005e07360017818d8005e0732001781bc8005e06de001783488005e12de001780ac8005e0056001780588005e02d2001780ba8005e17e6001784928005e12da0ba28009c25cc00270adb0009c09f40027027b0009c001c002701ef0009c0004002707090009c1c2c002709bd0009c290400270ca70009c08fc002706870009c002c002702550009c07b40027010b0009c084c002702330009c004c002f0365000bc0eb4002f031f000bc0cfc002f0875000bc2e4c002f0393000bc0ea4002f09c3000bc030c002f0691000bc2b2c002f09a5000bc02a4002f0175000bc005c0033039d000cc082c0033077f000cc099400330a37000cc2e240033037d000cc072c06e1001781d48005e0d22001784b98005e1726001784e18005e10ea0017843f8005e067e001781d68005e0e16001783848005e047e0017812a8005e1642001785228005e0672001783e28005e03aa001783ea8005e06e20017808182e22002709730009c09f40027027b0009c07bc002707090009c1c2c002709bd0009c1a1c002701e30009c077c002702550009c042c002702130009c095c002702330009c099c00270adb0009c1be4002702770009c004c002f00c5000bc030c002f00a5000bc03b4002f0163000bc1e9c002f03b1000bc0c8c002f0a09000bc29a4002f079f000bc1e6c002f0797000bc1e4c002f078f000bc005c0033020b000cc1dfc003308b7000cc099400330219000cc23040033097f000cc20fc00330239000cc0064003b087d000ec251c003b0355000ec1a34003b0671000ec046c003b00a9000ec02d417d90019807b80066003a0030800bc25cc002f027d000bc09ec002f01ef000bc1c24002f070b000bc26f4002f00c5000bc03b4002f0687000bc078c002f01df000bc07cc002f0257000bc099c002f03a3000bc005c0033020f000cc0584003308b7000cc22ec003308c1000cc073c00330947000cc20fc0033037f000cc0d5400330239000cc19c41891001780788005e0682001783648005e0f4e001785048005e14d2001783cf8005e0f36001783cb8005e0f26001783c78005e0fb6001783c58005e0646001781d88005e12e60017813e8005e04f6001780618005e018e001783628005e0d820017812a8005e172a001780928005e0032001780ea825fa002706870009c078c002702550009c084c002702570009c08cc002709730009c2b6c002706f90009c26b4002703610009c0e6c002703950009c0e6400270a690009c1eac002706910009c25bc0027014b0009c05a4002701750009c0304002700610009c2a9c002709450009c072c002700e301b7400060d0e000180058000603c60001812a8000603da00018003800060216000184b98000604fa0001813d8000603e6000180f8800060426000180f78000604ae000181198000615b6000180d2800060026000180ec80006039a000180e98000600020017800b8007e018e001f80628007e136e001f800f800860a2e0021820d800860ca6002185d3800860a32002181d3800860c8e00218259800860c2e002182fd80086148200218084800860d160021833980086005600218406800860f3e002183cd800860f2e002183c9800860f1e002183ed800860f16002183dd800860ffa002185f78008601620021803e800860112002180548008618660021803980086008e002180228008602da002185808008610560021802e8021a003f0973000fc09f4003f027b000fc001c003f01ef000fc2b6c003f01ed000fc095c003f000b000fc0954003f0687000fc08cc003f0213000fc078c003f01a5000fc004c003f01d9000fc0734003f0001000fc005c003f00c3000fc2694003f00c7000fc074c003f01e1000fc042c003f01f3000fc1be4003f0691000fc007c0043020f0010c0584004308b70010c1c6c0043070d0010c1c54004308db0010c231c004302730010c080c004308b50010c1d840043051d0010c2734004304fb0010c02a40043016905b14007e13ee001f806d8007e0042001f855d8007e194e001f80bc8007e1482001f81858007e096a001f82fe8007e01e6001f800f80096000a002584038009611da0025801e82fba004306910010c2b1c004307a10010c1e74004307990010c1e54004307910010c1a1c004300a90010c0484004300b10010c0c2c004302990010c219c00430bb90010c00ac0043010905934005e04f6001784d68005e0c7a0017831d8005e0c72001783188005e14d6001783068005e101a001780bc8005e0d22001783d58005e0212001780ac8005e0152001783db8005e125a001780b48005e18820a1a8000c002c000300130000c074c000301cd0000c0764000309730000c2b6c000302330000c001c0003027d0000c09ec000301ef0000c084c000301e30000c0694000301e10000c0954000301ed0000c042c000301f30000c07c4000306f90000c005c000300c70000c0314000300c30000c26dc000309a50000c0004004300210012c083c004b01610012c22dc004b02650012c1c6c004b070d0012c2304004b07150012c231c004b02030012c22cc004b08b50012c0604004b023b0012c1d84004b05210012c2734004b046f0012c13e4004b04e10012c2634004b03cf0012c144c004b09ed0012c2fbc004b0143041040086136e002181098008604ae002181338008613ee002180108009602f60025857b8009615fa0025804f81932004307a70010c28240043083b0010c1e840043079d0010c1e64004307950010c1e44004309b70010c1a1c004302130010c095c004302670010c0084004b011f0012c2ee4004b0bb30012c2f94004b049b0012c2944004b068b0012c02ac0151) (ReplayFast.packedGroup 3 0x5590009c0f54002705550009c299c002706910009c1eac002706890009c20ec002700a90009c052c002701690009c05d4002700610009c0304002705430009c2a9c002701cf0009c072c002704770009c14dc002701090564400060016000180f18000604aa000180f680006000e000180858000612e60001813e8000604f6000180f78000604660001856d800060df200018343800060002001383848004e0e16001384de8004e1482001386538004e0026001780ec8005e039a001780e98005e12fe0017800c8005e04e60017800b80076075a001d81c9800760752001d81be800760d22001d85b18007602d200a8800bc1c24002f0019000bc09cc002f070b000bc1a1c002f01ef000bc005c003b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x17845b8005e04c60017838d8005e0e1a0017838a8005e11b6001784638005e04e6001781358005e0336001780b5823da002709a90009c1e4c002707970009c25cc00270adb0009c08cc0027027d0009c09ec002701ef0009c084c002701e30009c1dbc002701a50009c09540027010b0009c095c002706f90009c14a40027055d0009c156c0027) (ReplayFast.packedGroup 1 0x1784b98005e15b6001781198005e04fa0017813d8005e03de001781098005e0ede001780d28005e0df20017808b8005e0202001781078005e02c2))))
def a21 : List (Nat × Nat) := [(0,0x3f81f80f907803841820a802080c0052020), (9,0xfe07e03e41c20cc064830417e0ae05402000e204c02080c0050020), (11,0x3f81f20e106483041500a004c02000fa071037013408203e01800bc050020), (12,0x10007f03e41e80e106b03241700b6)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7a10010c1e74004307990010c122c004309b90010c0fac004302db0010c10e4004300050010c19ac1911001b82e78006e082a001b82578006e0bea001b817f8006e08b2001b80028006e0cd60c66800bc25cc002f027d000bc09ec002f01ef000bc095c002f05c7000bc18ec002f040d000bc0e4c002f0507000bc2f8c002f0a6b000bc1834002f05ed000bc1a44002f002b000bc0694002f0865000bc19cc002f003f000bc2dd4002f0c39000bc30cc002f0631000bc0584002f08b1000bc20ac002f0079000bc0bdc002f025b05054004e03a2001380eb8004e03b6001380ee8004e03c60013812a8004e0216001381098004e12e60013813e8004e04f6001380f78004e04660013856d8004e0df2001380098005e018a0017800b8006e0f4e001b85048006e003600218384800860e160021819d8008606d200218442800860646002181bf8008606e60021853480086137a002180208008600560021801f80086134e00218434800861866002180138008601060b6a800dc1be400370973000dc09ec0037027d000dc2b6c00370233000dc005c003707a7000dc28240037083b000dc1e840037079d000dc1e6400370795000dc1e44003700c7000dc1a1c003701f3000dc084c003701ef000dc069400370865000dc0584003708b1000dc096c003701ff000dc231c00370275000dc088c003701bd000dc006c0043001d0010c0084004b012f0012c009400530bb30014c2f94005304950014c2ee40053080b064740096004e00258012800a6007e002985b5800a601060029803a800a600e200298339800a6005604008012c0fdc004b05e30012c110c004b08670012c0044004b066b0012c00cc16ed002182d78008605ba002181f680086091a0021821d80086000a0021833583222003f0bab000fc288c05b9001d8347800760d160448800dc174400370417000dc12c4003705f7000dc0c0c0037045b000dc00140037066b06334005e018a001781098005e01a6001780f88005e03de001780b18005e002e001b84328006e042e001b83648006e0e62001b81368006e01ba00ba800bc084c002f08b1000bc22e4002f01ff000bc098c002f08af000bc09cc0045001383438004e03a2001380eb8004e03b6001380ee8004e03c60013812a8004e0216001381098004e12e60013813e8004e04f6001380f78004e04660013856d8004e0026001781cc8005e0b96001782088005e0956001783078005e0be2001780d28005e0056001783398005e007e0017831a8005e00ee001780978005e004e0017804182daa002701d70009c076c002701dd0009c09540027010b0009c084c002709730009c09f40027027b0009c07bc002702330009c25bc002700b70009c004c002f070b000bc220c002f0361000bc0cd4002f036f000bc0104002f0995000bc04bc002f002705b54004e02d2001380a58004e016e001380598004e02fa001383488004e135a001384068004e0d0e0013837c8004e0466001381098004e01a6001380eb8004e03b6001380f18004e04aa001384b98004e04fa0013813d8004e03e2001380f78004e04ae0013856d8004e034a001384328004e02c2001384588004e11720013812d8004e03fe001381318004e115e001384638004e10ee001381398004e0462001381178004e0446001383d58004e1032001383868004e04de001383518004e02260013838e8004e0f8e001380098005e002e001b86188006e025e001b83e58006e0102001b83da8006e106e001b81268232a002f006701f34004e0b8a00138618830520003000b0000c078c000302550000c07b4000300070000c042c000302130000c25cc0003027d0000c09ec000301ef0000c08cc00030adb0000c1be4000300010009c26a40027076f0009c1e4c002701a50009c1e5c0027079b0009c1e7c0027080d0009c290400270ca70009c004c002f01d9000bc0734002f01d3000bc005c00370569000dc155c00370ba1000dc15ac0037055f000dc151400370ae1000dc1a44003700c5000dc030c00370a4f000dc05d40151001784d48005e0f26001783cb8005e0f36001783cf8005e03e20017800b8006e018a001b80618006e0036001d83d3800760ae2001d82b68007607b6001d82b18007608fa001d82a3800760a7a001d852f800760d12001d8084800760d16001d8339800760056001d8496800761706001d80ae8007602be001d80a88007602a609fc800dc26a400370793000dc1e5c0037079b000dc1e7c00370691000dc045c003700c9000dc052c00370169000dc05d400370a61000dc1eac0037001b000ec1ea4003b0565000ec297c0ea5001b808b8006e1352001b83c98006e0f2e001b83cd8006e104a001b83e98006e0a72001b823c8006e01f2001b855882b22002f055d000bc156c002f0555000bc11dc002f0543000bc0324002f017504af4004e12e60013856d8004e0002001384d48004e0f26001383cb8004e0f36001383cf8004e101a001385208004e194e001381198004e000e0013813e8004e04f6001380f78004e0426001380058004e03c6001383b78004e034a0013812a8004e03da001380858004e0026001782b48005e0aae001782968005e07b2001781a38005e1742001782638005e0ad6001782af8005e0d22001780628005e0186001783448005e10fe001785928005e1596001780548005e152a0017823d8005e02ea001780ea8005e1712053a8009c26a4002707930009c1e5c0027079b0009c1e7c002709730009c2b6c002702330009c09f40027027b0009c07bc002702130009c078c0027076f0009c0694002702550009c042c002701f30009c004c002f00c7000bc0314002f00c3000bc006c002f009b000bc005c003b07a7000ec15c4003b056d000ec0d24003b04cd000ec133c003b0563000ec2824003b00f1000ec20ec003b0a95000ec1e84003b079d000ec1e64003b0795000ec1f8c003b07db000ec1e2c003b07bb000ec202c003b0b79000ec27ec003b0115000ec035c003b0753000ec053401d1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x380058000e03c6000380008000e03ba000380ed8000e03ae000380e88000e00260003800b8000e018a000380638000e0df2000380698000e04aa000380f98000e03e2000380f78000e0d22000380028000e0d92000383608000e0d8a000383848000e0e160003819c8000e06ca0003818f8000e10ea000384bc8000e1726000381be8000e06e2000383988000e137a000380208000e0056000383c58000e134e000383398000e007e000381368000e16ea000386198000e0f66000380138000e107a0003800180046019609608002c25cc000b027d0002c09ec000b00c30002c0314000b00c70002c2b1c000b07a10002c1e74000b07990002c1e54000b07910002c1a1c000b02130002c07bc000b02570002c08cc000b02670002c2b6c000b06f90002c09dc000b01a50002c2194000b01610002c22c4000b08b90002c096c000b01ff0002c098c000b08c70002c09d4000b02230002c06f4000b001b0002c0084000b00250002c0044000b03bd0002c0a9c000b0bb10002c001418c500118563800460f42001183ce800460f32001183ca800460f22001180148004605320011861580046076a001181ff80046144600118008800be006e0c048014c009c0053003f0014c00ac005300710014c01ec0053007d0014c01fc005300830014c323400530b6f0014c31bc00530b6b0014c244c005302b90014c0c1c005301350014c04ec0fe9002581fa8009610ce0025822080096000a0c628010c2b1c0043) (ReplayFast.packedGroup 1 0xe12e60003813d8000e04fa0003856d8000e0466000380f68000e000e000381098000e0216))))
def a22 : List (Nat × Nat) := [(0,0x1fc0fc07c83c01c20c10540104060020), (1,0x3f01f20f0070830415007d02080c0052020), (9,0xff07e03e41c20cc064830417e07102080c0052020), (11,0x4001fe0fc07903c01c20d806603241820ba05b02b81500a004f02600e004c02080c0052020), (14,0x1f80ba04e01f008203d), (15,0x11007e02b812007c027813408a03001700a4040004)]
def s23 := carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits4 (runProg 6 (evenMask 34) (s22,get4 s22 0) p22).1 a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step22 {f : Nat → Bool} (h : Good4 f s22) : Good4 f s23 := splice4 h ok22

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p23 : Prog := ReplayFast.packedGroup 1 0xb002b0002c2904000b003f0002c191c000b0c330002c201c000b00270002c01f417dd
def a23 : List (Nat × Nat) := [(2,0x1cf8d860fc078033816c07c038010407603701780a403e019)]
def s24 := carry4 6 s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits4 (runProg 6 (evenMask 34) (s23,get4 s23 0) p23).1 a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step23 {f : Nat → Bool} (h : Good4 f s23) : Good4 f s24 := splice4 h ok23

theorem allReplay {f : Nat → Bool} (h : Good4 f s0) : Good4 f s24 := by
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
  have h24 := step23 h23
  exact h24

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1625 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1625 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1625 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1625 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1625 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1625 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1625 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1625 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1625 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1625 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1625 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1625 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1625 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1625 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1625 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1625 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1625 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1625 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1625 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1625 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1625 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1625 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1625 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1625 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1625 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1625 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1625 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1625 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1625 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1625 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1625 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1625 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1625 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1625 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1625 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1625 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1625 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1625 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1625 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1625 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1625 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1625 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1625 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1625 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1625 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1625 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1625 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1625 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1625 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1625 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1625 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1625 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1625 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1625 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1625 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1625 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1625 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1625 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1625 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1625 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1625 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1625 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1625 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1625 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1625 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1625 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1625 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1625 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1625 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1625 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1625 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1625 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1625 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1625 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1625 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1625 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1625 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1625 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1625 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1625 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1625 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1625 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1625 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1625 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1625 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1625 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1625 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1625 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1625 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1625 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1625 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1625 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1625 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1625 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1625 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1625 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1625 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1625 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1625 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1625 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1625 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1625 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1625 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1625 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1625 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1625 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1625 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1625 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1625 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1625 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1625 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1625 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1625 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1625 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1625 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1625 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1625 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1625 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1625 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1625 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1625 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1625 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1625 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1625 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1625 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1625 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1625 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1625 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1625 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1625 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1625 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1625 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1625 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1625 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 54, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1625 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<8630) : outRef i%2≠0 → outRef i/2<1625 ∧ newAt (outRef i/2)=i := by
  by_cases he0_67 : i<4288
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
    · by_cases he33_50 : i<3200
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
              · by_cases he48_49 : i<3136
                · have h := routePg48 ⟨i-3072,by omega⟩
                  rw [show 3072+(i-3072)=i by omega] at h
                  exact h
                · have h := routePg49 ⟨i-3136,by omega⟩
                  rw [show 3136+(i-3136)=i by omega] at h
                  exact h
      · by_cases he50_58 : i<3712
        · by_cases he50_54 : i<3456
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
              · have h := routePg53 ⟨i-3392,by omega⟩
                rw [show 3392+(i-3392)=i by omega] at h
                exact h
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
        · by_cases he58_62 : i<3968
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
              · have h := routePg61 ⟨i-3904,by omega⟩
                rw [show 3904+(i-3904)=i by omega] at h
                exact h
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
              · by_cases he65_66 : i<4224
                · have h := routePg65 ⟨i-4160,by omega⟩
                  rw [show 4160+(i-4160)=i by omega] at h
                  exact h
                · have h := routePg66 ⟨i-4224,by omega⟩
                  rw [show 4224+(i-4224)=i by omega] at h
                  exact h
  · by_cases he67_101 : i<6464
    · by_cases he67_84 : i<5376
      · by_cases he67_75 : i<4800
        · by_cases he67_71 : i<4544
          · by_cases he67_69 : i<4416
            · by_cases he67_68 : i<4352
              · have h := routePg67 ⟨i-4288,by omega⟩
                rw [show 4288+(i-4288)=i by omega] at h
                exact h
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
              · have h := routePg74 ⟨i-4736,by omega⟩
                rw [show 4736+(i-4736)=i by omega] at h
                exact h
        · by_cases he75_79 : i<5056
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
              · by_cases he82_83 : i<5312
                · have h := routePg82 ⟨i-5248,by omega⟩
                  rw [show 5248+(i-5248)=i by omega] at h
                  exact h
                · have h := routePg83 ⟨i-5312,by omega⟩
                  rw [show 5312+(i-5312)=i by omega] at h
                  exact h
      · by_cases he84_92 : i<5888
        · by_cases he84_88 : i<5632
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
              · have h := routePg87 ⟨i-5568,by omega⟩
                rw [show 5568+(i-5568)=i by omega] at h
                exact h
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
    · by_cases he101_118 : i<7552
      · by_cases he101_109 : i<6976
        · by_cases he101_105 : i<6720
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
              · have h := routePg104 ⟨i-6656,by omega⟩
                rw [show 6656+(i-6656)=i by omega] at h
                exact h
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
      · by_cases he118_126 : i<8064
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
              · have h := routePg125 ⟨i-8000,by omega⟩
                rw [show 8000+(i-8000)=i by omega] at h
                exact h
        · by_cases he126_130 : i<8320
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
              · have h := routePg129 ⟨i-8256,by omega⟩
                rw [show 8256+(i-8256)=i by omega] at h
                exact h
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
              · by_cases he133_134 : i<8576
                · have h := routePg133 ⟨i-8512,by omega⟩
                  rw [show 8512+(i-8512)=i by omega] at h
                  exact h
                · have h := routePg134 ⟨i-8576,by omega⟩
                  rw [show 8576+(i-8576)=i by omega] at h
                  exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<8630 → wantedMask (newAt (0+i.val))=get4 s24 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<8630 → wantedMask (newAt (64+i.val))=get4 s24 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<8630 → wantedMask (newAt (128+i.val))=get4 s24 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<8630 → wantedMask (newAt (192+i.val))=get4 s24 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<8630 → wantedMask (newAt (256+i.val))=get4 s24 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<8630 → wantedMask (newAt (320+i.val))=get4 s24 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<8630 → wantedMask (newAt (384+i.val))=get4 s24 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<8630 → wantedMask (newAt (448+i.val))=get4 s24 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<8630 → wantedMask (newAt (512+i.val))=get4 s24 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<8630 → wantedMask (newAt (576+i.val))=get4 s24 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<8630 → wantedMask (newAt (640+i.val))=get4 s24 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<8630 → wantedMask (newAt (704+i.val))=get4 s24 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<8630 → wantedMask (newAt (768+i.val))=get4 s24 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<8630 → wantedMask (newAt (832+i.val))=get4 s24 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<8630 → wantedMask (newAt (896+i.val))=get4 s24 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<8630 → wantedMask (newAt (960+i.val))=get4 s24 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<8630 → wantedMask (newAt (1024+i.val))=get4 s24 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<8630 → wantedMask (newAt (1088+i.val))=get4 s24 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<8630 → wantedMask (newAt (1152+i.val))=get4 s24 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<8630 → wantedMask (newAt (1216+i.val))=get4 s24 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<8630 → wantedMask (newAt (1280+i.val))=get4 s24 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<8630 → wantedMask (newAt (1344+i.val))=get4 s24 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<8630 → wantedMask (newAt (1408+i.val))=get4 s24 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<8630 → wantedMask (newAt (1472+i.val))=get4 s24 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<8630 → wantedMask (newAt (1536+i.val))=get4 s24 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 25, newAt (1600+i.val)<8630 → wantedMask (newAt (1600+i.val))=get4 s24 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1625) : newAt i<8630 → wantedMask (newAt i)=get4 s24 i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
