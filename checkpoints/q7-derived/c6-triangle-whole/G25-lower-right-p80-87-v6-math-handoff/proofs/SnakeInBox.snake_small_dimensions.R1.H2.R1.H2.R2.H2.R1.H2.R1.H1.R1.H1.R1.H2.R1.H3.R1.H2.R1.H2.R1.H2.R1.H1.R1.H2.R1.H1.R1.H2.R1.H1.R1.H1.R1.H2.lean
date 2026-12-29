import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x402cb4340411668506136849e10c234ce6d8502126842e0ce1b38d3a1b8c6d284d2125842a0cd35660cc0c1427d3a3027c3a102793a0e108832cd5d0578d5383287040bec26d09b08f423cc2691c2c1531bf03a20e481440954384000437d04e824e0bc42eb0ba824207e01f107c012d else (if page < 2 then 0x15e14de53761608512110834d54650583750de83790eac30c0c2d3fd0c293f90c253f84fdc2880a1d498524148f08542144fd02134fc53f008493eb4fa9426058d41d50720ae03d940103cd3fe4ff00f04fd53f3855214c850a13784a210d84020eb8340b8f46e52bb4bf11b52ce8b40 else 0x851a13c84b211284120ef835559b5675024409502640dd56540e55673d6cf5a3d954f13d914f03d8d4ef5b00e533961482862e161851613b844610383ba0d45644b542d895542d9155628c4a3a28c14e728e160222a08af51e857d15dc57651d857a15e54e115f057b551057551c9471)) else (if page < 4 then 0x4f253cb4f553cc4f593da73f5e747af9f0248ad23948c522e45411426addac57791ac977ade3a7881e1864cde176389db361c986f76c5a697075a8a70d1c9d71fdc7871ddbe16f7d9f467c199d664598c66298da633d8404e513964e721af8696164841a0d7585126a868e18c858a150 else (if page < 5 then 0x58b961957e95e656854f252193134b0d0433d9ce9a3974d6a348ccd92da090d1c7c6b216083b00c4021b05a5f6b7d260537c4df1d7b3202981b9e7e7945e077831d067189c687ed1ad96b7152666b19ab7e05f807df5fc67de9f797e3940b5029414502541350494085045410503dd11 else 0x2c04afb1744aec1738a9c2a249d9272899b25c882e20787fb1ef04a8129049d1268493124048f12284871218485120447e117445a112c448110043d10e442d10a84bc10704a0118840910184050fac4bb0f044aa0efc49f4e35f714fa17645d197425ca17235b816d25b196ba5ab569b))) else (if page < 9 then (if page < 7 then 0x1e5c8201d696f018f165118d96465900634545062d541c62b53ec62a534c627531062552ec62452a86235188621187d44e5115217482920044a4607448511a181910e181510043dc603434cfdf3f60fcd3eecfad3e90f773c68f0c17b4f023bb4ee23ae8ea91788cd3191863e330cb0a else (if page < 8 then 0x2b74ada2b64ad22b40acf2b34acc2b18ac42b0cac12aa4aa62a68a962a54a922a1ca842a0ca8029f0a7329b0a612974a592c30a4e2bf0aee2928aca2aaca9e27189b826b89a726909a2267499625f097025ac963257094927689cb26f89aa267091a20007ff1fd87f41fb47b91ed87b4 else 0x3640d7d5c556f133256e85948cc1591d64132fd51532e950832e14fc32dd4d432cd4cc53194bc32c14ab32bd45c32a944632a143c486120b48051ed4790c8f448911c3239110323510143e10ec322cfe93f64fce3e24f1c3c34f033bb8ee33b20e04319cdf73770af62bd0aea2b94ae4)) else (if page < 11 then (if page < 10 then 0x3f54fc93f10fb93ed8fb23eacfa93ea0fa73e98fa23e7cf853e0cf823e00f743dc4f703db8f0a3c20efe3becef43bc4eeb3ba4ee53b90ee03b74edb3b68ec53b00eb83ad8eb53acceb23a98ea037d4ded37a0de2377cdda375cdd53750dd03734dc836d4db0369cda43688da13658d93 else 0x591163d58e550b541550353e54f653254c253014b952dd4b652a14a652954a35165454514944c5125443510544050e543650d543148211fe47ed1f347c11ea47a11e747991e1477d11f44611164429108441d0fe43ed0fa43d10f143c10ee43b50e943990e5438d0d043390cd432d0ca) else (if page < 12 then 0x61598035fad0c55c3970d3a58e985b0ce97527d6c15afcd6635a142d5aa8d675a9d6a5347940550114035b116ab2431606242949c50a540002892ba28a8f5049108a139191621ac4d221ab4d1d471c6ac34710c6346d0c343090c0344c69f16a0280092023f050413504c21f987c56e5 else 0x5e70bed34d0be941b90636f3577851c1e2c78adfcc81ea07881d9dc67539d7775d9d758175c8e80f5fc980edbf98089f897e1db216e51b936e4a01880517c772e5e497bf9eed6ea1bc67679f307669eae7661d917595d5d7549d516ec9b826ce9b2b643d90761798506d45930648986b)))) else (if page < 19 then (if page < 16 then (if page < 14 then 0x57fd5fe57095c1536802d0ec85a75bfd6be5af403651a570b5c3175987ca1eb87aa1e9879e1e687961e4878e1e287861e0877e1de87761dc87661d687321b800ed766703428f2dcd8357b3ded07535b026c819e05d405807fa1fba5d3db6e6070e096d31b2e6e6917a2e04b2b6cc5da2 else (if page < 15 then 0x4159702f5cf423169db453d503315994b4419529c30d5561321cc444a9103f3cc595c6cfc80887b406c30ccb5740a9d4301a579d0111cd46a8e0500048c5531300101678686563d29042f507c343d1583fc8f25383123d2900c59316069b599d5ac576553d063169d5a8d6a45a3968d else 0x65cdd875e197856275a4b78a59757b39ede018057e5d4410867adb9c0f783f787d840f20dc4c459e47ea6d0c9e52c6529d5bedb4133cd77940c8456709c0675e452893fe9d4764b179b4ac88d94bf835d65494ec59f61ef3854b2a27b165460a4909679578400dc4cb2815961549dda3)) else (if page < 17 then 0x7be0bc72840882194129203890692fa0b5009e026266e47e84a9d29e540835c2fb0bea33d43350d0107441c10710d5c36306242920ab017a6799ed86e8981d797c1a068e1823784d9817ba5ee47b8960c812df3e70199ca61f5da40b6d9467b85f387ce5f3b67399d5628dd7d7f45976 else (if page < 18 then 0x5370f27383953f570d666580123f4568ff451ad63652b54ae06c44c675ed75423115a87619d7a1938bd270808df59881623298e134f7414c2de065a4a5c9f30694f370ad40d43378290048c8ea19b4f57780d676431186d31e5aaf6529cb169d41a3476dc896fdd96e128983060c5832 else 0xad5a633721f40d50558016c51d018c2a159ed4ff148d80800e45d814bc0616bcc31a01d00d2336814b34d40cd193171a87dc4d45e7d6732f655a456a4291757d3be0c2154a2d24abf55b956f4ec5c9f3719c6e50e1ce405e434c1b0d03d606169c56a96328044f7b5a3d46a54f94db))) else (if page < 22 then (if page < 20 then 0x38856fe4188af03e687e338acd3659f12a933c9068270c35f87c0f282f98cf849b16a1219021d4a85a9a279d25e35941dc3a544c828287281d0475f3ab966513b050676144d901dc56301f8abe2839b9b35c143d50f88384a987052cd156015a064b71145142be431c14e44eb0424661 else (if page < 21 then 0xb7436c0d3ce4d2c90bc6061c4675e892385e91b132d2d1be44e0ba73ca4b21416595f66d44e701d806b40a40ec2c8d1da5a7c05e6f5808a015805d01d40735574e22023da825ead10f44adb0c446cf3f55acf401448eca46d8f3c548152c4e4539075b153a54793de061105c1440e4e else 0x5314f1b2b20aed2d688706aa11bf6a90e626f30e1b6f241ca629883f27744ad10383dd2b2c764249063a5190fb13fad6f326b15a537e88313f6dd9f27084c55be8b1a27a1ea64450cdd69580530154b154f09b15017035a0d6c8b95e68f4701282632de5a3a1c1818a310c2602844344)) else (if page < 24 then (if page < 23 then 0x4bb9dce5a043120c60b7c064106122143322ebc3266c3db100d98e273849b0d0a55a6d1564f3b148054839a19d70df8a0b3995d7e197105222f4be31b4ce3421c8afa20749c958fc54b52c54513f5d4a415284da33a4ce841bc6e443d884b13546630cec53b3d5165053a457f29dcb09 else 0x2e7cf3e5ee88864c1d54c2f512ff2f4102b38f4bcf34a0d6b2dc52b938500ea6bd8b29390cb5b46dda810fb5c2311940710fe121d4510b742dd5a666a493d22ead3d14159d7f218ddea2e35d700c6d3d0413c08e74400656a440924ae19e74bf538f4adc3202ddc55e7b552b44545253) else (if page < 25 then 0xd9ce2a4414b8342d1635441913258d13052a3db126c50a822eb4bd83df4bce2f7d9ba5eb17b6027cb6c2e6cb9a0d1ddf538e852214843235ea82cd108ce3841697b5416cbdc1cd95220f2d0502dc0be23da4e3b2834bd32c88b7e2ded15f30c84ed56615997788bda1dd10454160740 else 0x21fc2e913bb4c0140d6bf4ace43bd40e1d08ba82ecd2e82e55b1b5e20b883fd5ddd2cf52e96c69d55488dddb4f4d15c45490212e3111354d0b846c592f32e99d41)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c32e2a1c3870e1c3870d03a597a1c340ec3fd870d41b870d4f1870cb45870e1c32c64bc74eecb755244bcb870e1c357d4b8b447e1c344e51db35414f601bc0922d5000001f006043b11380140b912e40b8e2e3cb8c else (if page < 2 then 0x870e1c3870e1c3870e1c30c9a1c32eea1c3870e1c3870e1c30d5d3df870e1c3870e1c3870e1c3870d3c9870e1c35da21c3748e1c3870e1c30ca031c870d77d870e1c3870c059870d3de870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c301394ee870e1c3870e1c3 else 0x870e1c301561c3870cb67870caa0870e1c3870dda3870e1c347e61c3870d3e0870e1c3870e1c3870c321870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c36b721c3870e1c3870e1c3870e1c3870e1c32da61c3870e1c3870e1c340761c3870e1c30c921c3)) else (if page < 4 then 0x870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870c078870c356870e1c3870e1c3870e1c3870cdef870e1c3870e1c3870e1c3870c364870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870da5c else (if page < 5 then 0x870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870d0ce870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3 else 0x870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3))) else (if page < 9 then (if page < 7 then 0x870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870cb9d870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3 else (if page < 8 then 0x870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c340de1c3870e1c3870e1c3870e1c3870e1c3 else 0x870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3)) else (if page < 11 then (if page < 10 then 0x870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3 else 0x870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3) else (if page < 12 then 0x870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3 else 0x870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3)))) else (if page < 19 then (if page < 16 then (if page < 14 then 0x870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3 else (if page < 15 then 0x870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3 else 0x870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3)) else (if page < 17 then 0x870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3 else (if page < 18 then 0x870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3 else 0x870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3))) else (if page < 22 then (if page < 20 then 0x870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3 else (if page < 21 then 0x870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3 else 0x870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3)) else (if page < 24 then (if page < 23 then 0x870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3 else 0x870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3) else (if page < 25 then 0x870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3 else 0x870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then (0x2080fc06e02f8203f01d807e080fc07602f8203f01d80de7612f9d84b6761299d847e740ba01f00f0076032015006a740ba03d00f807803b01900aa6e12f9b84a66e11f9b84466c0b601f00e006e032013005a6c0b603b00f8070037019009a6c0b603b00f8070037019005a6c0b603b00f8070037013005a5e12d9784a65e11f978447780bc056027968447680b405600dd602f015802f580ec05e02bec05e02b005eb01780b4057780b405600bec05e02d015ca423f29088e701b80bc04fb80bc04e007dc05e029013c7c2237c03e01b00bdd00e806c01b6c03e01b005f601f00d802ed807c03a01bec03e01d00dfc03a01b005d701b807c02fb807c02e007dc03e01900bef02780bc01f3c05e01f007cf017803c00f3c05e00f005cf017804401f3c03e011007de01f008803ef008803c00f7804401e00b9a02d00880366807402200db403a011006cd008803401724052011004c900c804401348064022009c8044012007,0xb320b040ad60aa80a7a0a640a4e0a380a2209be095a0944092e09180902089e083a07d60772075c07460730071a06ec06d606a8067a064c061f05f105c405970581056b053d051004e304cd049f04710443041603e803bb038f03610334030702d902ab027d024f022101f301c60199016c013e011000e300b500870059002c0000) else (if page < 2 then (0x28813c09a011e205102781370814409e04da785069e12fa7847e9e111e206f028813e9c0ce03701780a004f025011a9c0ce02f014009e04a023003a9c0ce03701780a004f025003a9c0ce03701780a004f023003b7814409e00fda04d0228036e813408a00dda05d02681168813408a00dba05102681166812c08a00dda04d0258116e8134096045d604f025802ed813c09600bd605b027812f5813c09a04bb604f026812f4812408a009b2049022802748164092045a2049022802748144092045b205102481164811c08a009d20490238116c812408e045ce057027811e7812408e007ce04f024811eb813c092047a28437140ca045002e281940aa045c5026811400b8a0650268117140aa04d022e2812408a005c5032812408b8a05502481168213ba084de8212fa084b682129a0847e8211da0846682111a0020008203e01e00e0060020c104081040738208102080f70410204101fe0810407e0398203f017807e080fc06e01f,0xb4a0b1c0aee0ac00aaa0a940a7e0a680a3a09d60972090e08aa087c084e082007f207c407960768073a070c06de06b006820654062605f805ca059c056e0540051204e404b60488045a042c03fe03d003ba038b035c032d02fe02cf02a002710242022c0216020001ea01d401be01a80192017c011800e900ba008b005c002e0000) else (0xb884bee212db884a6e211fb88476e2119b88447881bc0d2051e206f03681477819c09e02fde06b02780bf881bc09e02fe206f03380bf881bc0ce04fe206f03580bf881bc0d604ffa06d02680b7881b409a02dfa07103680b7e81c40da04dfa06d03580b7e81b40d604de206d03580b7881b40d604dfa07103681af881a4092029e206903380a7881a40ce049b0853ec2141b084bec212db0847ec211db08466c2111c205d02c81470817c09e01fc205f02b807f0817c0ae04fc205f02d807f0817c0b604ffa05d0268077e81840ba01dc205d0268077e81840ba04dc205d02d8077e81840ba05bc20590248067081640ae019c205902b8127881840a2011e2051024804708144092011e206102881278814409a011c20510268047881840a204de205102780470814409e011e2061028813e8813c092011e205102781270814409e049,0xa180a0209ec09d609c009aa0994097e0950092208f408c60898086a083c080e07e007b207840756072806fa06cc069e06700642061405e605b805a2058c05760560054a0534051e050804da04ac047e0450042203f403c60398036a033c030e02e002b202840256022801fa01cc019e01700142011400e600b8008a005c002e0000))) else (if page < 4 then (0x6082c4142041c105e8284083820bd05881070417e0a1020e082fc162041c105f82f4083fe0c105f827ffc1820bf057ff830417e0b7ff06082fc1777c0bc05d82c815409a01d7d02f81780bb05902a8075f40be05e02ec16409a01d7d02f81780bb0550268075ec0be05c02dc1640a601b7b02f81700b7059025806d820b10548247041620ad048e082c415a0a9c105882bc123820b105782a7041620af056f582ec15e0abeb05782b41575e0ad055822eec15e0ad055f482a414e089e905882a414fce0af053821edc1520a7043f382bc1520a7c10508264123820a104e82670414209f048e0828413e099c1050827c13bb60bb04f826f6c13e09d04ddd827c13a09bd9050826412fae09f04c825f3c15e091047e7827c12208fcd056827411b9a0ad04882373413a091046d6827412208dc90548264113920a90488226a4132089043c081c40c20418103e81840830207d0388106fa171be8586fa141be8476fa111fa07b0368177e81ec0b603bb88586e214fb88506e2137,0xbc70b980b690b3a0b0b0adc0aad0a7e0a4f0a2009f1099b094508ef0899084307ed07be078f07600731070206d306a406750646061705e805b9058a055b052c04fd04ce049f04700441041203e303b403850356032702f802c9029a026b023c020d01de01af018001510122010c00f600e000ca00b4008600580042002c00160000) else (if page < 5 then (0x37c0bfba05dd902ceb815f440a39a04dc9024df80fef407b5e02fad016d580aea40534e027a5012d1808e7c03f3601b9700bca8056440231e00f8d006c480261c00f0107f83e4183fe0fb07b82fffc1f60f706fff83ec1b60bbff07d83ac177fe0f907b82dffc1f20f706bff83e41ee0e7ff077833c15fda0eb06682b7e41d20c9054fc83a41ce0a9ff06f833c13ff20d90648267e41b20d704cfc83641ae0c9d10678324123a20cf0668247b81bc0cf065031811c04edd066831411ba20cd0628237b41a20cd062ee834419a0c5d1066832c18bd60db067832fa41a20c9062ec83441920c5d1067832418fca0c504281175418a085022f2835418a045cd062821408bca0cd06281175419a0c5022e4831410a045e5064831408baa0c90628117341920c5022c001820be05e02e01600a0,0x9860971095c09470932091d090808f308de08c908b4089f088a08750860084b08360821080c07f707e207cd07b807a3078e07790749071a06eb06bc068d065e062f060005d105a205730544051504e604b704880459042a03d403a503760347031802e902ba028b025c022d01fe01cf01a001710142011300e400b5008600570000) else (0x9e04981cc03de009e04981c003de009e0380078027c009e049818003d9809e02600780276c09e04980d803d5c09e04980b803df809c04981f0039e009c04981c00399009c04981200396c09c04980d8039f809804981f0031e009804981c00319809804981300316c09804980d8031f80f004801f00e0010f004801cc0e0010fc07002400f80600087803801200700300043f019c09003e0138021e00ce04801c009c010e006702400c004e0087e033012007c0260043c01980900380130021c00cc0480180098010ce066024009c04c0087e032012007c0240043c01900900380120021e00ba04801c0074010cc05d024009803a0087802b812007001700433015c09002600b8021f80ac04801f0058010f005602400e002c0086402b01200480160043c015009003800a0021980a80480130050010fc05182400f8010fc04801f0046010e005182400c0010ba0518240074010fc04f02400f801e00878027812007000f00438013c0900300078021c009c0480180038010fc04982400f8010fc04801f0026010f004982400e0010f004801c0026010e004982400c0010cf062830409e045020f14189c50227f81ffec0f7f2079f703bfa81d7bc0dfda06deb035f481a79c0cfca065,0xe4c0e1d0de10da50d690d2d0cf10cb50c790c3d0c010bc50b890b4d0b110ad50a8c0a500a0709be0975092c08e3089a0851080807bf0776072d06e4069b0652060905c00577052e04e5049c0460042403e803ac0363031a02d10288024c021001d40198015c011300fd00e700d200bd00a80093007e00690054003f002a00150000)))) else (if page < 9 then (if page < 7 then (0x7e02b013007c0160063c01460980380063c013c0980380078031f80f004981f00e1f80f003e01c0027f80e004981f00c1f80e003e0180027c00930398183c01c00930380183c01c0070030004ff019c09303e013bf019c07c027004fc019c093038013bc019c070027004f8019c093030013b8019c060027004ff019809303e0133f019807c026004fc01980930380133c0198070026004f80198093030013380198060026004f3819809302701333819804e026004ff019009303e0123f019007c024004fc0190070024004f801900930300123381900930270123f017409303e00ebc017409303800eb8017409303000ebf016c09303e00dbf016c07c01b004ed812607301b7802d812607001b7802d80e0036009f002d812606001b7002d80c0036009e702d812604e01b6602d812604c01b6402d8090036009dd02d812603a01b57024c0e602ef0057024c0e002ee0057024c0c002ece057024c09c02ecc057024c09802ec8057024c09002eb6057024c06c02efc056024c0f802cf0056024c0e002cf005601c0058013e0056024c0c002ccc056024c09802cc8056024c09002cb6056024c06c02cae056024c05c02cfc05401f0050013fc04981f0047f80a303e004fc0146070009f0024c0c0023fc04f024c0f801e,0xebf0e760e3a0df10db50d790d3d0d010cd20c960c5a0c1e0be20ba60b6a0b2e0af20ab60a7a0a3e0a0209c6098a094e091208d6089a085e082207e607aa076e073206f606ba068b064f061305d7059b055f052304e704ab047c0440040403c8038c0350031402d8029c0260022401e801ac0170013400f800c9009a006b003c0000) else (if page < 8 then (0x1f80ce04f01f009c01ef006702780e004e00f70033813c060027007bf019809e03e013003d9809e039813003de00cc04f01c009801ee006602780c004c00f67033013c04e026007bf019009e03e012003d9009e039812003de00c804f01c009001ece064027809c04800f7e02e813c07c01d007bc017409e03800e803df80b604f01f006c01ef005b02780e003600f7002d813c06001b007b2016c09e02400d803df80ae04f01f005c01ef005702780e002e00f7002b813c060017007b3015c09e02600b803d6c0ae04f00d805c01efc05602780f802c00f6402b013c048016007bf015009e03e00a003de00a804f01c005001ec8054027809002800f7e028c13c07c00f7e02780f802300f78028c13c07000f70028c13c06000f66027809802300f64028c13c04800f5d028c13c03a00f5b028c13c03600f7e03c013807c0380073c01c009c0380180039e00ce04e01c009c01cfc06602700f804c00e78033013807002600738019809c03001300399c0cc04e013809801cf006402700e004800e7802e813807001d0073f016c09c03e00d8039980b604e013006c01cfc05702700f802e00e6602b813804c01700732015809c02400b0039f80a304e01f0039e00a304e01c0039c00a304e0180039980a304e0130039900a304e0120039e009e04e01c003c01cf006702600e004e00c7003381300600270063c019809803801300319c0cc04c0138098018f006402600e004800c7e02d813007c01b00638016c09803000d8031980b604c013006c018,0x117d113410eb10a21059101d0fd40f8b0f420ef90ebd0e740e2b0de20d990d500d070cbe0c750c2c0be30b9a0b510b080abf0a760a2d09e4099b095f092308e708ab086f083307f707bb0772072906e00697064e060505bc0573052a04e10498044f040603bd03810345030902cd0291024801ff01b6016d012400db009200490000) else (0x6602b815004c01700a3f01580a803e00b0051f80a303e01cff01e00a303e01c3f01e007c038008fc01460730387e038014607c0307e03800f8060011f0028c0e6060f0070028c0e0060f007001c00c0023fc067028c0f804efc06701f009c023f0067028c0e004ef006701c009c023e0067028c0c004ee0067018009c023fc066028c0f804cfc06601f0098023cc05181cc099e00cc05181c0099c00cc0518180099c00cc03001300479c0cc05181380999c0cc0270130047900a30398123c0190070024008f381900a302701233819004e024008f301900a30260123f01740a303e00ebc01740a303800eb801740a303000eb301740a302600eb201740a302400ebf016c07c01b008ed814607301b7802d814607001b7802d80e0036011f002d814606001b7002d80c0036011e702d814604e01b6602d814604c01b6402d814604801b6402d8090036011fe02b814607c0177802b81460700177002b81460600175d02b814603a0177e02b014607c0167802b01460700167002b01460600166602b014604c0166402b01460480165d02b014603a0167e02a014607c0147e02a00f8028011f802a01460700146602a014604c0147e03c013c07c038007bc013c073038007bf01c009e03e018003dc009e039818003de00e004f01c00c001e,0xef30eaa0e610e320df60dba0d8b0d4f0d130ce40ca80c6c0c300bf40bb80b7c0b400b040ac80a8c0a5d0a2109e509a9096d0931090208c6088a084e081207d6079a075e072206e606aa067b063f060305c7058b054f051304d7049b045f042303e703ab036f033302f702bb027f0243020701cb018f0153010a00ce008500490000))) else (if page < 11 then (if page < 10 then (0x3f01e00ae03e01c005df80e005701f00c002ef007002b80e00600177e033815c07c02700bbc019c0ae038013805dc00ce057018009c02efc06602b80f804c0176602b80e604c01778033015c07002600bb801980ae030013005d9c0cc057013809802efc06402b80f804801778032015c07002400bbf01740ae03e00e805de00ba05701c007402ee005d02b80c003a0176602e815c04c01d00bbf016c0ae03e00d805de00b605701c006c02ee005b02b80c00360176602d815c04c01b00bbf01e00ac03e01c0059e00ac03981c0059f80e005601f00c002cf007002b00e00600167e033815807c02700b3c019c0ac0380138059f80cc05601f009802cf006602b00e004c01670033015806002600b3381980ac0270130059f80c805601f009002cf006402b00e004801667032015804e02400b3301900ac0260120059f80ba05601f007402ccc05d02b009803a0167e02d815807c01b00b3c016c0ac03800d8059c00b6056018006c02ccc05b02b00980360166402d815804801b00b3f015c0ac03e00b8059980ae056013005c02cfc07802a00f80700147e038015007c03000a3c01c00a80380180051f80ce05401f009c028f006702a00e004e0147e033015007c02600a3c01980a80380130051c00cc0540180098028ce06602a009c04c0147e032015007c02400a3c01900a803801200519c0c80540138090028fc05d02a00f803a0146602e815004c01d00a3f016c0a803e00d8051c00b6054018006c028cc05b02a00980360146402d815004801b00a3f015c0a803e00b8051e00ae05401c005c028,0x122611dd1194114b110210b9107010270feb0fa20f590f100ec70e7e0e350dec0da30d5a0d110cc80c7f0c360bed0bb10b680b1f0ad60a8d0a4409fb09b20969092008d7088e084507fc07b3076a072106d8068f064605fd05b4056b052204d90490044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000) else (0x7e03800f80730307e03c01c007c0380183c01c00730380183f019c07c039813bf01e00ce03e01c009de00ce03981c009df80e006701f00c004ef007003380e00600277e03300f80730267e03c019807c0380133c01980730380133f01c00cc03e0180099c00cc0398180099e00e006601c00c004cfc06703300f804e0266703300e604e02678033819807002701338019c0cc0300138099f80c803e01cc091f80f006401f00e0048f006401cc0e0048fc07003200f80600247803801900700300123f019c0c803e01380919c0c80398138091e00ce06401c009c048fc06603200f804c0246603200e604c0247803301900700260123381980c80270130091f80f005d01f00e003afc07002e80f806001d78038017407003000ebf019c0ba03e0138075e00ce05d01c009c03afc06602e80f804c01d78033017407002600eb801980ba03001300759c0cc05d013809803afc06402e80f804801d78032017407002400ebf016c07c03980dbf01e00b603e01c006de00b603981c006df80e005b01f00c0036e005b01cc0c0036f007002d80e006001b7e033816c07c02700dbc019c0b6038013806dc00ce05b018009c036fc06602d80f804c01b6602d80e604c01b78033016c07002600db801980b6030013006d9c0cc05b0138098036fc06402d80f804801b6402d80e604801b78032016c07002400db381900b6027012006df80ba05b01f0074036f005d02d80e003a01b7002e816c06001d00db301740b602600e806d900ba05b0120074036,0x1163112710de10a21066101d0fe10f980f4f0f130eca0e8e0e450e090dc00d770d3b0cf20ca90c6d0c240be80b9f0b560b0d0ad10a880a3f0a0309ba0971092808df0896084d080407bb0772072906e00697064e061205c9058d0544050804bf0476042d03e4039b035f031602cd0284023b01ff01b6016d012400db009200490000)) else (if page < 12 then (0x24c10f4608593042f3019f7039f5039eb02580af781ac057ec0de06bda06b015ed035812fd81b40d7bc0da06bce047013ef033809f7819c08fdc0de067d2067013f7034819f781a40cf9408a025ea065022ed03281174819408bcc0d7cc0cfec0b601bf605f02ddd02d806ee816c097640ae047ba055022d100c8054026012008a004fa04101ec101e8076080f405b0407a03b8203900cc101c80a6080e406fd402bd404be8057d012f501cf2015e404bd406798097d019f2033ec06e033b4052025e806402b5009cb015802eb006802fc01a00b9c01e0078e009003dc012007e8072ddd86d9fc07801f00e6070,0x76a07550740072b0717070306ef06ce06ad068c066b064a0629060805e705c605a50584056305420521050004df04be049d0489047504540433041203f103d003af03580337031602f502d402b302920271025d024902360223020f01fc01e901d501c201af019c017c015c013d012b010a00ea00cc00ac008b006c0054003c0000) else (0x5782881240910478212c008003081780b80500104b80dc03e01800bc054026b001840bc05c02c01400417004001c40d806802800c2e008003881b80d804f02680c37817c0a004f826812d440920450218109c50268127ec1d60abef07582afbc1d60cbfb07783afec1da0ebef07683afbc1ce0a7f207503981c80a2eb051f3828f94147ce0e5df06d826fec1be0dbdf06d832fec1ba0dbdf06b825fdc1b20d7f506a8317641aa0c5f206d03581a8092db049eb824f54127b60d5d706af203501980c806282130417a09dc105e82b70417a0bbf906082e7d01780b80590290129ea095f5052fa82f6f414bea0b3b3052d682a414b660a3ab051d3828e941473a09904ad9824e6c1272e093ab046822e3c11a08ba704b821e9c11e087a3049d1822e4c11746087,0x92f08e6088f083807e1078a072606dd06a1067e065c063a061805f605d405b205900554053f052a0515050004de04bc049a047804560434041203f003b4039f038a03750360034b030202e002be029c027a0231021c020701f201dd01c801b30191017c01670152013d011b010600f100dc00ba009800760054003f002a00150000))))) else (if page < 19 then (if page < 16 then (if page < 14 then (0x70236c83680b5bb0d860da02d6da35883500a9b60d5e0d402a6b0343833009960012408a043021002400a0030012c015541240900090042bf1554124012eac74107801c3ab1cb41d406ae8071707501aabf022810c0840050018009a20cba0c802476a3a083c80e5d5c1e4072ed60fc03e70236deb0344eae343e8832fe8632ee5e31be5c31ae362fde342fcdfa2e9df82e8dd02d4da82c0da62bfcea261cc224dc9a22fc5e21bff03d1c985ff55010c0840030012758400101b80c104e826813310038813405e020008803801940038818408203e01e00a4041cc0d6064031c10d0007c83941b00c505c4001f20f60728314171fe0f2077839019e0a2ff079037c1a809f0497f83c81be0d4067824bb817c0b0057829811dc507e039412607ce0064024c0e2051008f141ca0cde28394193c507e033019009303e7502b81580ab049e7027812008f045021aa0126028ff06782bc13e093ff06f030413e099049d54049e082dc082037e206e03601840bc058028010405a020b002000c205c027813404001fd805c0280132093f507402c01520a6,0xca30c710c3f0c0d0bdb0ba90b360aea0ab80a860a540a2209c9099709650940091b090308eb08d308bb08a3088b0873085b0843082b081307fb07e307cb07b3079b0783076b0754073d06fe06d9069d063905d50599054f050504bc0473042a03e103a4035b0338031502cb028f0246022401e8019f0187015800dc0078003c0000) else (if page < 15 then (0x554042802800d780b005682a814808cb002000c205e02e012408a020b802000e206e027813406002ddd80ff079037c1a80cf0117903a81c80b7054829f8019c06a03301900c004eeac70303881bc0c802fb802000e206e0358134060011e006601a80cc0640300132e008003881b80d004d0185f010007d03a01b00b803cfc07203781a80cc06402700b8045d58e06071037819009f2e03700f806002f011fe03e01ec0d406603201680457c04001f40f407103280f3ab1c5c1d40e603881bc05f2c038819407602f016e082741340990466682f014009d049f2038013006a03301900c0018dd86afaa808402780bc01e004f007203501a40cc06402400a0045bb0d8605f027807fa01c5c0de04f017f903b41cc0cd056828aaa021009e01f00780133c144092048823c1090c02600b002000d0050013801be0da06b033813d9a0c1056828c123f80fb077837f901a80cc06401100480140060025bc0e406a03301900454503901a80cc0640117202d01580a8022009002800c004ac81c80b405602a004a8207401e00e006402400a4361fc83400a1e80e9417c0bc01f00f3a41bd82c8065bd0d44160030d4064e0a40126362fc82d806d8d8bf20ae0175fa2e882b00597e8ba20a801465e31a82e8075748b4e0a204f008803d748b520a20115d02d382880457f0b54128014e046ed07001836d1abc1ac0d402b01536c1b0c1ac056d60687067013ad4047022001c008e8071507503980d4066e7c715073019b961c5c1cc066e5870307201938b1bb41c8064,0x11971165111c10b810540ffb0fb20f5c0f100eac0e560dff0da80d390ced0ca30c410bea0b910b470b0b0acf0a6c0a540a080999095a091b08d20886083d07e6079d0761073206c30679062f05c00576051f04ed04a204710440040f03dd03ab03790347031502c9029702650234020201b601840152011400c80096006400320000) else (0x7602f01600ad0520233b01780b005682a8149980ac04e0234114084cc056024011a08a0426c030413a0990446c02e0132093048f903bc1d20e4055f6030415a0a90464001f20e806a83141710007f83e41e80e706c02e2aa007c02200f0027803301900610288047a083f012607cafc09300e804401a006ae04f024c12008fd62093ba00c1050824c030010ba00c1050824c038010e80703ba00c1050824c03c010ba00980498062e8024c120010d5e09303501980c9f20e006c824c0c004800c6e03341760ad04e824ee8027012601cba009e049807af808003e81cc0b803ce820f004981c3f01c00bc05002741272c02680f006002d0150092bf024811408604274037681c40de064017db024006c01080030417c0b004e8266aa00bc03e00f0027903b81c80be05802bc1520a20490238109c505d80efab1c0c2e008003881b00a004501800bffc1e40ef07202bc145dc0be05802bc13608ba204f824812208f0427e032013804802080f6740ba03d00f807602a00d5d02d815c09302080fe5c03e01b80c005e02a014803bf01980bc04e824c119c50328137a01bb40d4066032702358cb80dc03e01b80c005e02a014d8010006102c013c09202000fda604e00738a0fc070033019007c0306b02781300970436602e814609e04e0130037dc0be05802bc15408ecc04e024011a08a042554005001800918030812407001900a00463806102a80ec03e01ddc05e028013a09a04677037819e0cd063023809d9e0be05802bc1540a6,0x114b110210b9107010270feb0faf0f730f370eed0e960e570e0e0ddc0d900d540d3c0cf00ca40c8c0c400c0e0bdc0b9d0b470afe0acc0a9a0a500a1e09d5097e093f08f308c4087a083b07b1078e070e06c5067c063305ea0593054a04e6049d047a043b042303bf035b033602df02a3024d020401bb0189013200e8009f00490000))) else (if page < 17 then (0x3f01f60ea06d02ebe81e80e206102f0134078020b002000e206102f013404001db002000c205e02781240400198c012407002000c80580297c04001f40f405502280f23807d030811404001d002dc010007103601a009e030b002000c205c02b81400416003e818409e04d020807e5c06e01f00c005e026005c700b803c010007402800bd006483041520a0048823ab007802c81580a804800c5f010007d03d01d00d803cbe02000fa07a03a01700796e03f01c00de06a033013a5c06e01f00c005e02600758010006102f01600a0020b002000c205c02c01400412c03600f006002d01500923c05e01f008003e0160074780bc03e010007c03400eb802000e206e03601a00617004001c40dc06802800c2e008003881b80d80500184b807c03001780a804c00e9701b807c03001780a801d1002800c0040011007002220050018008002200e0064700b803c010007402800c8801400600200088030011dc0c105d82bc15a08e8003e41ec0f406482e3701780a004e82681299c0ae048023c114086f007783a81cc0ce0574600b002000c8058011e00e00688338190090ce057027812008f0437d03b81d80eb06502abb01b80d006683281190007c83d81e80e805c4001f20f607a03601710007c83d81d00d805c5f010007d03d01b00b90007f83e81ec0ee06f4001fe0fa07b03b817dc00d906b0350190098de05f027c1340960476802c012208e0460223b817c0b005782a814d2c03600c005a02a0066802c01400910470232000f907a03a01b00b88003fc1ec0ee06f02fa000ff07d03b81bc0be8003fc1f40f606f02fb7817c0a004f825811dbc0be050027c13408eb805802a414c0a40447402e01600a90530293f01e00ed0750390199d80bc05802b415408c,0x141613da1378131412b01259120211ab115410fd10a6104f0ff80fa20f4b0ef40e9d0e460def0d980d410cea0c930c3c0be50b8e0b370ae00a890a3209db0984092d08e4089a0851080807bf0775072c06e3069a0651060705bd0573052904df0495044c040303ba0371032702de0294024a020001b6016d012400db009200490000) else (if page < 18 then (0x1ab819804cbf00ac0165f805400a357033809db081a8054db60e00306db06d016b2e02e80758d016c036c680ae01768606401238b03901c0064030687067033009c04cd600ce0660138099bb023006102d00dc0400190045800518240021c0c147d041f80a303e4780c205701f00dc04001f00d70235781680ac054fc07803a81c80bc05802b41540a4e806ed051eec009f0235785801a808003e81840bc054028012408a020f4060828c13a099e284e80f403e01e00ec06e01ad5e0e004981826c0b603b00f8070037019001f8a0f0038013009002396013407802f01680a8053c406081065006803380c0052011003d000fa07102080f80520208c016006e02000f80640297c04001f40d806102a80f23807d02a80ec04001f00ec600b0037010007c032008b802000e204f02680bc05b1c02e00f003e01d00c80325803c01800b4054011002ca009203801800a404c024880124060020008803801937023009802c00e004001ec207a02f01700b604a00d4700b803b010007c03a014be02000fa074030813405b0007c83d01b00c9054fe024c0f806a0330192f808003e81e80b8033e805c02c01520a4043cb00d803c01800b40479a0bc05682a8152091d006082a41320910467603341820ad05482777019a0c104e82681231802c010403a0190045d024c09804801d7e03ec1d40ba04df9037c1ba0d404bf602f015a0a30465d007002400c0010e605702a014e086e605b02a014e086e605b02b814e086,0x110110dc10b71092106d104810230ffe0fd90fb40f8f0f6a0f2b0eec0ead0e470e150dfd0dcb0d670d280cb80c930c7b0bd40b980b340b020a9e0a5409fd09da0983092c08d5087e082707d00779072206cb0674061d05c6056f051804c10477042e03e4039b0351030802bf0276022d01e301a7016b012f00f300b40078003c0000) else (0x1e40f003901c00b405602a004801400600276a2d382880b405602a740376808f9f1bb7811abc22208003701840bc054028013c09a045010003af812c04001f40c204d01780b4023d58e0655409702b80dc06401f00ec06002f0070012aa04400a004d01780a4040011aa804f008803c00955022005002781140600200088033b51abc0d40660327e03380f806a033019009d550282080030817809e04902280c0040011e806282e01600ad0548216aa044009e04d02280c004001100300126c0b601f00e006e026009d8010007d030816009a020008d54017804401e004f907903681b209904944009e049018008003201100757e088022810c084027812406002d010004400910027811406002d010004400bda8d5e02388013c092030010004400f2e02780f807603001780b404d1002800c00400110070017811abc027c08d5e073ed47038f017809e03e010007c02c011af051027c12408f04270307201c80d406603270235799742c00d406402000fa06102f01500a004501076a03901a80cc06402d01580a9ac40b405602a4001840bc05c02800c00400110070033f01e00c105802b4147dc0c1057828c11c041be02000fa074026811407800de046af030817c0a804fff07c83c014607002080fc03f4609e026012003dd58e2e0a303881bc09fd00146071037813ff01e00e00518204083fe0bb051827c13b500a30260120051fe0bc05d828c13e09afc05181f0098048ff06782bc14609f88013c06002000880300111e030816c07c03b010007c01d1e02f00f807602000f807402dd00e2a0a303881bc05fab838a085d5c1c5032eec02d01580a9d001c006a03301900c1bb01b40d606a63605b02b806c02ee280e403265f064012344833809da2419804c,0x1415138b133f131a1302124e11dd113610d01091101e0fdf0f890efc0ea60e260dcf0d6b0d2c0ce30c7f0be50b810b5c0b050aa10a4a0a250a0009e80984093b08ef083b07d507a3072606dd0694063005e40581054504f904ba0471043503f903b00374033802e1027d021901cd01a801830151010500d30094006f004a00250000)))) else (if page < 22 then (if page < 20 then (0x756381955025812803881a80cc03c01c00c005a029d620f00385c0100071037019c0c20490187903c014409e04901c00d4066032007bf01e00e005702040f80410177e03c01c009804081f0082018a082f015c0ad04882000e206702080f806e03001780a65c07103580f8076030017809b5881a80cc064be03c01c009c04001f40e607001e4a00e206702080dc052024b802000e2068033818409e030f2078028813809203801a80cc06400e4b80e206e01f00dc05e029007757358f5638185f025808003e81c40cc03b01800bc05b6004001c40c205c02d813c0412c03e81c407602f0168093ab1c0c2f808003e81c40cc05c01df5638181f40e206d0335041b80bc04e82300c205701f00dc04001f00cd5404801c40c203801800a404c024010004401c00abe01f40f40740360184079e40e606682f015a0a90510246e8028813801cbe02000fa07102d81340778d015c0a801b809eaa009c01a00a004e3405702b007602bafc0900085f023808003e816c07602000edd2060828814201e00e0062e803041440a104900700317401820a2050824803c018c680c105880b8059ac41c0060d5c5540e284400a004f0180080032011aa807d03601840a003c01800b404802000e8047341780b005682a8149c007d03881840920380100074032011aa814e08802100dc05e027813408a0300100044009d58e0617004001f40e206e0320124060011e406402d01580a804c0240114024004e283c013c070026012003dc08d5e16007002000fa071028013c08a02000ef02357824f1b17441d80bb01700b0051ac0cba1c50260123570714098048ba00a204c0062f808003e81cc0d803ce046af0b0038010007d02d015004001d00bcd80ce05701f00e006e032013007fb51abc0e206f032013ee008003e81c40dc04d0180046aa004fe41920b005482901336008f044017009e04c825010006102780f806002000f8046e915541e00a204f02480e001eaa8110028013406002000c804401d2c0360134078030016809002355022004f02680c0040019008d54026804401a0068882000e206e028012408a0380180080032014,0x185f17b81793172f16b2164f15ec153a14d614a4143313dc137812fb1297127f11e51181112a10b7106b0fd30f2c0ed50e720e400de90daa0d6b0d2c0d070ca30c4a0bf10b980b590b340ab40a1a09d1095408ad082007a4074d06b3068e063505f605c40592054804bb044a03fe039a03820339027a021401a1013d00d700980000) else (if page < 21 then (0x28207d030813408203001680325c07103580f8076030017803a5c06e01b80c005e02900f803ae008003881b80a004902080a680080038810406e02d010007fe81d00e206102f013407802088014005a0200088038011f80ba048010407a010d806402e01500a004c8250120084db05f02f01760b205500ebe41e40ef07203341900c105682a41440980480213fc1f80f907903c01c80de06a030417c0af056824b8a0ff07c82f01700ad049810407e01fff07c82f817009804981040738d01fe0f905f02e0126036e283f01f20f0066830415806002080c0041d58e065540a082100dc06c032013c08a03e01e00c005e02deac7032aa02000dc06c032011408203e01e00e006002f016808003f7004001c40dc06c0248114061b80c104e8264119a00cd06082a41440a0049024411d550220090042014009e04501800b4040019008d5408f83380dc04f02481140600200088013c015c0a204902400e001f00780139f1c540de04f017cb00d804501e00c005a0058803f019c0a204902400f8071027012406002d010007fe81820aa049813009003ae7c715035019ab8144092048021009e01f008003c009c507f83e417c0bb05c02dc12dbb0aa805401b807c0360170027402aa03fc1e40e006f835019c0a204901b80c806002a014009e04902080c005e0220100038009d00aa814e07003380dc06403001780a8050027812401c004aa814e08803380dc050027812408a030010004400955019c08404001c40dc06c02f014009e04501800b404001100274007001c40de064030013ffc1e40e406082f815e0a2049024410806c03400f007003001680a69c12e08f03380e406e02f01500a004f024810405e02000f8012000c105f02e016009d048ff83c81c80be05802bc1520a20490244109fe0f907002f817009303000dbfc1f80f9060828c0f8036ff07c83c81c80de06a030417c0af051024b1a03fc1f20f005f02e012607001b7142e00fc04982000e206e027812406002de2832015c09303881bc09f7007e024c10007103701900a004901800b6000e206e028013c09204502080dc06002d010007c023f80ba056010407a02cf005b02600e004101cdf02e010007c83d817008003e81e80e204f01e00c005b0007d83e41ec0f207703781b80d406783281780ba05c028013c09d049023009d0007f83e81f20f207703b01c80dc06a033c1940c805d02b815809e049024009d0007f83e81f20f207703b01c80de06e035019e0ca06403041780ac054824011804e020c001fe0fc07c83c81e00ee07203801bc0d4068033c19a0c806082f01580920420138083fe0f906082dc1470007f83e81f20f207703901bc0d4068033c19a0c80277d83c81dc0e607203781ac0d006783201440860277141f20f3020ee02800f806002f013008002200e0045c00e206e03601a009e0490184401e00ce056028813c092038014009203001000780237007802000e206e0308124082029,0x217e211a20b620521fee1f8a1f281ed11e881e181dc21d1e1c7a1bfc1b991b401ab519f4191918b518791809176f16e21672163315dc152a14d414a2142513c1135b1225116410bd0fef0f960ebe0df20d9b0d110cae0c580bce0b5b0ad00a7909ee093d08f408ab07f906f905f904df03c5038902d7023302030187012300710000) else (0x555078033014407002655507e02b014407c016555064027812404800f555070028813c06000f70235781840be05400fc600c205501b807c033d00c906082a4148091b4c0f9064824c082039fc078030415a0a3048cb00fa06501800b4055f20c905482981320969401a006e02f01680a72418a0c104e826412d2801b80bc05a0290047c83241520a605202223805c0208074034019ba00fc04e01f0039d041e00900380042e9027812001e0085d204c0240030010b4e0c804f012003d74813c09800f0062e9027813801e00e76a03501980c8013b4e0fc06401f009169c1980ae02600baaa83f015c07c01773f07e03c00f8070ba00cc04e0130039abc12605a02b0153a083c01500700145d007e02600f8018e820f005701c005dd00c105682a414d7401c009c0300072e80288120010d5e0f004981c2e8028813c01eba00a204e0073c81740b6059db024c0ca036e06023de05f027c1260919702b80e406e03200f806e03001780b402400e0026b12aa04781a805e02a00f804001f00e8038009e40de06a033c17c0a2050027c13208e042007bfc1f20f2072035019e0c105102841240418003fc1f20f207703781a80bb057824aaa04b80dc06701f00ec06002f0070012000e206e034013407c030017809801d0007103701b00a003e01800bc04c00ee205c028013409402d0100074035bc0d705f02ec1440a004f82381097c09602000fa07103781ac06002de406a03200dc05e02700900280097403c01d80c805e02000f80580177408003d010407603701800a8041a80cf06082f813e0960490246c008003e81840ae02000e805e2007103080c00400110070023f01e00ee06f03501900ac0229700f8076030017809802200bb001f40e206102c014004001d8f017807c03b010007c03a00e,0x147b142f13e31397134b12ff12b5126c122011d7118d114410fa10b11067101e0fd40f950f560f170ed80e990e5a0e1b0ddc0d9d0d5e0d1f0ce00ca10c620c230be40ba50b690b2a0af80ac60a940a620a330a0409ec09b0090b087107da075006d2065205d5055804e9047904080399032902b9025601f2018e012c00c800640000))) else (if page < 24 then (if page < 23 then (0x1980ba05b027809804101fc001f20f007203541900c505c02a3ab1c0c1cc0e40330192200c104e826813209601800800300110074801b80a003e01b80bc05202000c804401d7408003d010407603701800bc05a020a004f01c00dc06001f00c8050022008eac7030b802000fa0710370140092030e046af0b002000c205e0280134040019dc05e01f00c005e026010007c02c00ea082000e206e030817809a04501800836013407c03b01800bc05a026008803bfc1f20f2072035019e0c105f0288125fe0f907703901bc0d406082f81440928003e81c40dc05001f00ec05e02d00755404001c40ca05001e00e005a029dc06c01f00f006e02f01680a80530007f83901a80cf05f02dc144092dc03e01d80c005e02d01200380190006082f816c0ae05482641231104001f40c204d01800b40237c09602000fa06b01d80c005b55022004f02480c005a020008cb80dc04f01f00dc05e029008cb80e206701f00dc06002f01579036c19e0c105f027c13a08eaa81100278114060020008803ef811c04001f40b603b0100076f812c03e81e80e204101680abc81de0e705c02c01560a90524600c204901c00dc03e01900a7d03a01c40dc06102680f00616104001f40f405c01000740356003e81c40c205702680826c0b602080ec06e02600b5c0100071033814005e029b002000c205c02b807c0335541e40f004f02480e001eba4555078026012407000c5d22aa83c01380920380072aa83c81e00e004901c00c128038812406e02f0148047c019807002d01580a804cf006401c00d406603201231b15541e00ae04901c005d9c0cc03501980c804e0264a00d004901b80bc0520118e01f409a02000e80640232803400dc06002f01480925004901b80c005e0290125c00fa07103701a00a0030e284d80ec04101d80dc02d8d8aaa0cc05b02480980368e017008203b00f80740331e030813c07c01f00b00463005802b80dc04001900a4780bc04101b807c03200e8003881b80920290130046e007d03881a00a0041016d5507e038012407c0305f00fa07a038818409be00ce06401840a2011aaa0ac051027805801eaaa0fc04f02480f801e,0x189d184717d6178a16ff167515f8157c14fc147c1400138213061289120c118f111c10ad103c0fcd0f690f050ea10e3b0dd70d730d100caa0c460be20b7f0b1b0ab90a5509fe09a7095008f908a0084707ee0795073e06e80692063905e3058c053504de0487043003d90380032902d2027b022401ce0177012b00e10098004c0000) else (0x3f01f20cd06082dc15a0a9051024810007c03881b80a004101f00c0041da8d5e17004001c40dc064030812408a030016fc83c81c80cd05e02ec1700b005682a4144092042702357858010007d030814009e02000ce3405b02b808203fdd806102f815009fbb02c008003e81840bc054028012408a020c680ae051027808203fe046af0b0035010007d03081500a004f0248114041d001c007103781900c002feac7030b802000fa0710370140060029e04160078035019c09004001f40e006102f015009c04902280825006502280e006002901363405b02b8150027f004001c40dc061024810407c03c0148083f01ea0f2073036c19a0c105d02880f804101ecb00fa07101e00c005a02a014ca008a03801800a404c005f507903901ac0d4064031418209f04e824b811abc2c008003081600a0045010007fa084d81e40f005b02b80e003e01c00dc053bb00c205f02a007fc016c0a803801040730006082f81700af04e8247a084001e40f006082f81700af038007002100078036c19a0c105f02b815009d04cc001f80f006082f817007c038010407a010aa8110028012406002f0148080022004ba010006082f81700ad0510070021e40e006c83501900be05e02ec15e0a2050027c12408401d4001f20f607402f81700b704b00dbe81c40dc050024810407c0290107801f40e206e030812408203e01480836c19a0c104e82641230006082f81700ad05002476c1820be05e02ec1640aa020fe03e41e00e10608104060020ff07b83d41d00c105f82e0152041fa07403881b80b80500268104061d00e605c02d81600ae0548292820b603b016007c03801b808003e019f907283141700b605802b8153f40e2068028013408203e01e00e0060020d4066032018a0a38801c4092030010006402200ef707a83a01820bf05c02b8152041a084001f20d805c02000fa071037013408a03c018756381955010007d03701b00c804d022810407c03001780b404001f0024001820be05c02b41520a0b0009204800bc03e0120078012000f906a033018a0c105f02a414c0a0048c401f80ae04801f009e04d02280c005c0290100013f017409c03e010407bdc0eb06082f815e0ad04763407f83e417c0b804f024c08203fbe02000fa074038817009a041fc05602700f804101ed04100071037013407c03001780a40400110074001f40e807102e013408203e0148082e012e03e81c40dc06702780f806002f008c001fe0f907383601920b8fc06602b009804101ec001f20f607402f81700b705300db2016c09e024010407e03b,0x1d361c511bb71b131a931a541a151988193c1895183c17bc16ee1697165815ce153714d3147c13f2137212e512a6125d1206117910fb10700ff00f7d0ebf0e4e0ddf0d620d190cc20c5f0bfc0b8c0b1d0aba0a3c09d90950091408b00840079b06b3065c05f6056b04c6047d042703b403500307026f01f20167011000c700560000)) else (if page < 25 then (0x75638184b80e206e03200f807603701800bc01d3609402d80fc07803781a80c804902080f807603701800bc053c80e005b01a80cc06403000db901c00ba05b02b810007d03781900c004101f00c005c0209b02d80de06701f00e006e032f2070033815c07103781900c1c00ce05b02b80e206f03000dbfc1f20f207203781a80c105f02dc14409201b7f83e41e40e4070035019c0c105f02b812407103781900c18d02000ff07c83c819e0c505c02b814404101ff141fe0f907903b81c80e006a030417c0a2049018007403600f7f83f01f20f207803901a80cd06403141820be05782b41250007f83e41e40ee06a033c1760af0497f83e41e40ee07203801a80c105f02b8124060017007bf81f80f907803040820300105801e00cd060824c10007d03801840bc0490228083c0182093038010407202ed5e160064030412608003e81840bc05002401140417402c00cd060824c10007d03081780a00490106c832418a0b0050024411de40ee072030417c0bb05782881240910427c83241820bb05682a414409d0490212aa02000e206e033814009a03e01800bc0520048003e81e00e206f03201840a804d02401040720300140082000fa071037018409a04101f00c00410007d03881840bc04d02080f8060020ed40f204001c40de06403081700a805001f00c005e023010007c01d0007c83d81920c505c02c0153d002e00e004001c40dc064030014009a030014f402aa03f01d00e006082e015c0a904001f00e206e030014009a04101f00c0040011e8055407e03a01c00c105c02b815207c03881b80c0050026810407c03b0180080023d00c105c02b415206e02800f806002f010004401d9e0c905802b41440a004902441090007d038817009a04101f00c005a0200065f807403801920c103000b00500109403b81a00c1057824411c0710340194082030014dc0100071032814008a030f906482ec1700b005682a414409d0490212e008003881b80ca04501858010006102f015408a020ba00fc07c83301920c105d82b412408403e0130038018f207703901bc0d4068033c1920a2049023809df20ce066032418204e02600a00300108003e81e80e20650280114078030eac70304001f40e206e028010407c0300148083811abc2e208003e81c40c20540268083a01bb4c6817005d82000e206e032014009a03001774037685c010007103701900a004d01800a7811abc2f816008e02000fa06102f81500a003c0100077811abc2c008003e81840bc054028012408a020aa8141078033819009003801840bc04802280f806002d010007fc81e00d405b028813c09204802000fa07003081780a8050024811406c0300168083c81e00d406402d815809e04001f40e006102a014008a04101800b00417402300cf06683041520a2049024410806102480e006f7c0b804b010007d03c01c80e2050024011408203001680a0045c08d5e16008c02000fa061028012406e02000c8047c81dc0e4064030417c0af054828812408403881840a39c0c804801c40c2051fc07c83c81e00e4066830415e0ad054d8010006102a814008a020bf017c06082b014408003e81d00e206e03081400780300120062e00fc05b02b010007c03881b80c8061024811406c030b803341820b805682a414409204001c40dc05002481140617401b80c10510230038018,0x26032569249d243a237c231822b5225221bb20fd20631f971ed91e5b1daa1d471ca21c4c1ba51b0b1ab51a2b19ae1914185617d9175c1681161d15831474136512c1125111c7115410af10580fce0f770f200e6c0dd50d580ce80c4e0bce0b270a9a09e6094c087e0772068d05d9050d046603b5036c02ef029801ca011800590000) else (0x3ab1c0cba0554079037c1a80ce06082e0144092048021010007d03881b00c205e028013c08a03c01800b404001f008fe03e41e00c806082480fa07102481040600208003fc1e40f007303801ac0d406783301900c10578288124084020e3405b028813c04101fff83e41e40f007703901900c506082bc14409f0490117fc1f20f207203501820af051027c1259c0cc05102780e206f032013003d9c0cc05b01c40de06402600dbfc1f20f2078039019e0c8062830415e0a20490116e803c81be0dc06a03041700a20490070031f80f907803201820ae04901f40e2041018008344871419808003e81c40dc0610180083fc1f20c806082dc15c092024010407f0007f83b81980c805f02d80fa07103501980c8061024010407c0300107141fe0f907903b81820b704968033c1600a2050024812208c0426b10b004d816c08003e81a80d206403081500a004f01f00e006e02f0106342bf04d825c12805b02b815009204201b809e04501f00e006e030017f403981820b805b02b815a0a9c6813609402d815c0a803f01e00cc06402a013009004502080f8076037018007ffc1f20ee06683201820ae049012008203fe283fc1f20f207703341820b70497e03c01820ad054828ffc1f20f707903bc1c80d405f02f01760a204f8248075d80c105682a8153f40c105f02ec16e0aa020c001f20f6077839c17c0b805b80da000f907b03c01cc0e406402f81700b705702a006d9c0cc03881bc0c804c017f5638184d81740b604001e80de06402080f80760370180083c81c80b6057028c0e206f03200dbfc1f80f907903b81c80de06a033c19a0c806283041740b005682a414404ee040d406402d815c0a204f02000fa06102a014008a04101800b8041c507f83e41e40ee06f83501820be05b824bfc1f20cd06082b8124071037819008203ffc07c83c01900c104901f40e206002080c0041fe0fc07c83c81e00e006a03301900c506082bc15a0a2,0x163614bf1428134f1303125211d511651102105e0fd10f3a0eba0e3d0d570cf30c830b9b0ab30a50094e08c40853080a0759071d06c7065605b1055b049a042a0338025d01d2014800b10000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1637 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<8700 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank) i else 0x40000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000080104002010000040005001120021002400180201001200180020000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<8701 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<8701 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<8701 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<8701 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<8701 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<8701 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<8701 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<8701 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<8701 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<8701 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<8701 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<8701 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<8701 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<8701 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<8701 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<8701 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<8701 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<8701 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<8701 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<8701 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<8701 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<8701 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<8701 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<8701 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<8701 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 37, refAt (1600+i.val)<8701 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1637) : refAt i<8701 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<8701, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1637) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<8701, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1637
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x20701cec09c4073b0b6701cec080c073b019701cec16f4073b024d01cec18c4073b02bb01cec1454073b04d901cec31cc073b051d01cec0564073b008301cec01ec073b067501cec0f7c073b050501cec31ac073b019501cec1a94073b063301cec326c073b083d01cec2034073b028d01cec0a4c10c502bb814c80aee052e02bb810380aee040a02bb812680aee0c6202bb812180aee195a02bb863880aee107a02bb864a80aee0d4a02bb831280aee03c202bb80f180aee0c9a02bb830580aee110a02bb83c980aee047202bb81198209a050305bd0140c318c0503024d0140c2edc050308c30140c0a64050306310140c320c05030cb50140c331c05030281015dc283c05770429015dc16c4057702bb01cec0e74077b044501dec2ea4077b010d01dec2eac077b028503f740e760b7a039d80cb80e76198e039d863180e760502039d850780e760852039d82d880e76176e039d864180e76196a039d815d80e76011a039d80c880e760306039d804a80e761186039d850480e76089a039d837180e7611be039d836f80e760cb2039d847580e760db6039d83a980e7603e2039d812680e760532039d814b80e7604ea039d810580e7618d2039d820a80e7602b6039d845d80e760726039d822480e76047a039d848e80e760d46039d849a80e761022039d849680e7604aa039d812080e7615ee039d842a80e76004e071081c9c19640727010701c9c30dc0727084d01c9c24ac0e0102bb846f80aee0c3e02bb830e80aee11d602bb836d80aee03e202bb80cb80aee118602bb814b80aee00f202bb804080aee087602bb81de80aee0c6602bb849080aee124a02bb80f480aee123a02bb812e80aee072602bb814980aee089202bb809480aee167e02bb80838269a05030cc70140c318c05030cb50140c07c40503026d0140c320c050301970140c16f40503024d0140c2edc050308c30140c2824050302990140c0a5c050306310140c0aec0503039d0140c195c0503028101e7c0854079f021101e7c1aac079f06a901e7c3204079f064b01e7c207c079f024301e7c1914079f0cc501e7c0cb4079f06e701e7c1b4c079f06cf01e7c23bc079f08fd01e7c16c4079f015b01e7c0f24079f008d01e7c0264079f018301e7c0644079f03cf01eec313c07bb084d01eec041c0a8903cf80cb80f3e052a03cf814580f3e152a03cf865780f3e02ca03cf82a280f3e021a03dc81e4c1b4c079308ef01e4c07c407930cc301e4c01e40793094301e4c1a94079301bb01e4c2024079301b7047840e760576039d866380e7618c6039d865a80e7603e2039d864180e76032e039d82de80e76049a039d85db80e761186039d850480e760532039d814b80e760c62039d83d880e761972039d866080e76195a039d819680e760dce039d836980e7611de039d866180e760b62039d804680e760306039d81ce80f260c7603c9831e80f260c9203c9832380f26042603c985be80f260fde03c983a080f260fda03c9860780f26050a03c9840780f260cbe03c985d580f26161603c9833280f260cda03c9864c812ea073b05bd01cec065c073b08c301cec2824073b0c6301cec32d4073b07b101cec32b4073b0cc701cec320c073b02bb01cec0a5c073b029901cec32e4073b032d01cec1b9c073b06d301cec23bc073b05b101cec3304073b0cc301cec0234073b018301cec1b3c073b08eb01cec07c4073b0bb701cec3204073b0a2901cec09fc073b08fd01cec3134073b015b01cec1524073b06f701cec1514073b087101cec1b8c073b079d01cec041c073b05d101cec1d941099032d814c80cb6052e032d836e80cb61202032d865980cb61206032d83ce80cb613c6032d805481d9205770cc7015dc318c05770cb5015dc07c405770c83015dc065c057705bd015dc0934057708c3015dc282405770299015dc0a5c05770631015dc09d40577020b015dc08340577020f015dc31a405770a29015dc2d9c05770cbf015dc1ec40577027f015dc321c0577032d015dc16c4057703c9015dc023405770095015dc026405770145015dc060c05770191015dc0fa4057702bb01cec041c073b0c0f01cec3034073b04bd01cec1244073b01d901cec19fc073b0bdf01cec09a40f1d02bb813f80aee120a02bb836a80aee0da202bb833e80aee109a02bb813e80aee025202bb80ad80aee097a02bb839080aee079e02bb81ce80aee196e02bb85e880aee004602bb858980aea07d307b101f4c07c407d3026d01f4c16f407d3029501f4c0fa407db010701f6c05bc07db017101f6c303c07db0c0d01f6c12f407db0a35024840fa604fe03e9847580fa60db603e980cb80fa60b7a03e9846180fa6052e03e9833e80fa6186e03e9813e80fa6025203e981ee80fa602c203e980b280fa613de03e984d080fa60da603e9836780fa60d9603e9847e80fa6196e03e980ad80fa617f203e984cd8250207bb019701eec111c07bb054f01eec12f407bb0b0b01eec2a5407bb05d903b340f260b6203c9848280f26032e03c982de80f26118603c9814b80f26170203c9866180f26010203c9838e80f260da603c981f480f2615f603c981f680f2615ae03c981e780f2618ae03c984d080f26020e03c9837180f260d8a03c980ad80f26138a03c983ce80f26079203dd83b280f76109a03dd851c80f7602e6095481e4c2b5c079306c501e4c27140793015b01e4c041c0793090501e4c1b54079306d101e4c1b34079305d701e4c30dc07930b6101e4c26d40793017301e4c0f2407bb0ad301eec295407bb01d701eec1eec15a9032d83d880cb6120a032d836a80cb603e2032d80cb80cb60b7a032d846180cb6052e032d847780cb6065a03dd828780f76084e03dd825680f760a1603dd81ee812160e4a04858369812160dc604858083812160d96048584d0812160e2e048583ce812160d8a04858378812161992048580ec81216145e0485862b81216090a050182808332e0b660ccb85b08332e00fa0ccb83b28309a199301070664c056c1993027f0664c33240f79) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x6750153c03f4054f06cb0153c060c054f01730153c0654054f07170153c22fc054f008d0153c1b14054f04890153c169c054f05b50153c1bc4054f0bb30153c24cc054f03830153c1d44054f012b0153c1ac4054f02330153c0684054f07f70153c2d64054d039d846180e760532039d814b80e76040e039d810180e76040a039d80cb80e760b7a039d812680e761412039d831880e7604e2039d85b380e76073a03bd803f80ef600f203bd804080ef609da03bd827a80ef609c203bd81eb80ef618ca03bd80ac80ef601fa03bd831980ef60d4a03bd814580ef6193603bd842680ef6107a03bd840680ef6032a03bd814680ef60526086281cec230c073b029901cec0a5c073b020501cec2824073b) (ReplayFast.packedGroup 2 0x153c230c054f02990153c0a5c054f02050153c2824054f02070153c2d9c054f039d0153c26e4054f06dd0153c1b64054f06d50153c0824054f02030153c065c054f05bd0153c0934054f02bb0153c1454054f04d90153c31cc054f051d0153c0ccc054f042f0153c1c94054f00ab0153c0564054f))))
def a0 : List (Nat × Nat) := [(320,0x3f01f20f0064030412407d0388104060020), (339,0x7f83e41c00c906082f815c0a204901f40e206002080d8060020), (349,0xe283fc1f20f2064830417c0b70570288124036), (406,0xd121c5067033010007d0388184060020), (457,0x1d58dda17005182000e206c030813c08a030), (462,0x1fe0f907003241820ae05102480fa071030010407e030), (484,0xcb80ff079036c1a80c105b02bc144099049021008203f), (1636,0x1d58e065d02aa03c81be0d406703041700b6051024812008404001f40e2061027811407803601800b404001f)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x355847880d5618ae0355844380d56002e035584a280d56108a0355842980d56161e0355812d80d56001a0355812e80d560eaa035585bc82aea00bf0599002fc273400bf06fd002fc243c00bf0653002fc009c00bf0821002fc0a3c00bd02d5846180b56052e02d5814c80b56015602d584dc80b5608be02d581b080b560e1a02d581fd80b560dae02d5836980b560d9e02d5836580b560e2e02d5836280b560de202d581aa80b5618ae02d5816a80e760222039d83f580e76108e039d842280e7610aa039d82c38260a06ab08f901aac1d4c06ab071301aac26e406ab070d01aac1b5c06ab05b101aac23c406ab059901aac323c06ab0c7701aac17bc0ee50333814c80cce052e0333810180cce04e6033384cf80cce0ace033382ae80cce0ea60333837180cce0eca07128154c07c4055309b90154c1b74055306d90154c1b54055301970154c230c055302990154c0a5c055305150154c1474055305250154c23bc055303330154c10bc055307250154c02ac055300a90154c0564055300fd0154c1b8c055306d30154c1b2c055306d70154c1c5c055306db0154c1b14055307530154c1bc4055307130154c1d94055306750154c309c055301730154c0614055304890154c26bc055301d70154c28bc0f7902a784dc80a9e0dba02a7836c80a9e032e02a7846180a9e053202a7814b80a9e198602a7836980a9e0dae02a784d080a9e0db602a7838680a9e015602a7805480a9e02b202a783a980a9e0e2602a7815380aa600f202a9804080aa60e3a02a9820180aa615f202a9862b80aa60dc602a9815480d560eca035584c980d5602e6035580c2826ba054f0cc30153c1b4c054f06d70153c1b6c054f07530153c1c4c054f0aad0153c230c054f02970153c0a64054f00a90153c02ac054f09b90153c1b74054f06d90153c1b54054f03df0153c1494054f03330153c1c94054f007d0153c1b8c054f06cb0153c1414054f07650153c1c5c054f0c570153c19d4054f06c50153c221c054f01730153c0614054f06f104d74096613720259836e809660db20259836a809660da2025983668096611860259814c80966052e0259810480966040e0259810280966032e025982de80966049a02598504809660c62025981ce80966054e025980fb8096603f2025980f98096603de025980f68096606aa0259814d809660d460259835380966077a025982d880966011a02598048809660136025980c18096603220259812c80f3e186603cf81e780f5e02b203d785d180f5e132603d7842680f5e04f603d7810c80f5e046603d7806e80f5e185a03d785c880f5e0e8a03d782d780f5e055203d7845e82b62079f029901e7c0a5c079f020701e7c080c079f020501e7c09cc079f099f01e7c159c079f04ed01e7c0fcc079f053501e7c1d4c079f06e301e7c1c4c079f0c7f01e7c0954079f001501e7c30b4079f022d0167409660b7a025980cb809660b62025980468096603220259804e8096603da025980f78096603e6025984618096605320259814b80966040e0259812c80f3e015603cf805480f3e014e03cf80ac80f3e18f203cf84cd80f3e02c603cf80b380f3e128203cf838980f3e0ea603cf846980f3e0db603cf836b80f3e0da603cf847880f3e0d9e03cf82cc80f3e139a03cf836580f3e121e03cf855a80f3e004e03cf854880f3e15260b3a812cc064404b30099012cc025c04b305b1012cc07bc04b308c3012cc282404b301ed012cc2ac404b301f5012cc0a6404b30297012cc080c04b30273012cc065c04b305bd012cc093404b30631012cc267c04b30567012cc13b404b30535012cc1d4c04b306e3012cc058c04b30167012cc166404b30713012cc1db404b309e1012cc175c04b305d5012cc174404b3075f012cc131404b30b1f012cc1cc404b30293012cc126404b3025901e7c208c079f023901e7c2e94079f0621031740ef6137203bd836e80ef60db203bd836a80ef6041203bd810180ef6032e03bd81ef80ef60a2a03bd826c80ef60a4a03bd847780ef6066603bd821780ef60e4a03bd828280ef6015603bd805480ef602b203bd837180ef60da603bd836580ef60dae03bd838b80ef60db603bd836280ef60ea603bd837880ef60e2603bd83dc80ef60ee203bd85d080ef612e603bd825880ef602fe03bd861f80ef61326088681aac230c06ab029901aac0a5c06ab020701aac080c06ab019701aac16f406ab0a0901aac18c406ab03bd01aac16c406ab008d01aac060c06ab038301aac31d406ab038d01aac0d54079f0159033a40ef6137203bd836e80ef60db203bd836a80ef607be03bd828a80ef609b203bd863980ef60a3a03bd819980ef6085e03bd839280ef60a0a03bd800f80ef6015603bd805480ef602b203bd836580ef60cea03bd838b80ef602fe03bd836280ef614fa03bd837880ef6153e0c7a8153c0e74054f08c30153c0a64054f02970153c081c054f02030153c0814054f01970153c16f4054f024d0153c2824054f06310153c2d9c054f02a701dec16c4077b008d01dec060c077b038301dec31bc077b038d01dec0d54077b0159033a40d560322035580c180d56013a0355804d80d5601320355804b80d560d12035582d880d5613720355846180d5605320355814b80d5604120355810180d5604e6035582de80d5614120355814880d56133e035584d080d560ace0355822980d5606aa03bd827680ef60ea603bd836980ef60dc603bd838980ef60d9e03bd836580ef60e2e03bd836280ef6194e03bd837880ef604ce03bd811c80ef6077a03cf808580f3e187603cf80ad8297a077b027301dec065c077b08c301dec0a5c077b084d01dec304c077b09d901dec2e241875038d80c880e360306038d804880e3611ea038d810180e36040a038d80cb80e360b7a038d82ae80e3611f2038d805380e3602b2038d85d180e36109a038d813d80e360466038d811780e3601ba038d81c680ef60e2203bd85c880ef60b5e0b1081c1c0a5c070705d301c1c1e84070705d101c1c21c40ab9) (ReplayFast.packedGroup 3 0x2d581d680b560f1e02d5829a80b56005602d5813480b560b32006e8078c09b401e302890078c053c01e3015b0078c276401e306ed0078c131401e309bb0078c0a0c01e30b950078c074401e30c990078c206401e3060904414017e1186005f80cb8017e0532005f814b8017e0406005f82de8017e04e6005f81038017e0412005f80f88017e0f62005f813f8017e054e005f81548017e0b62005f80468017e0306005f81c18017e0322005f804e8017e012a005f80478017e040a005f81998017e014e005f80ac8017e11ee005f84cd8017e0dc6005f816a8017e01e2005f80b08017e02ca005f83b28017e0e26005f83a98017e0db6005f836b8017e0da6005f83678017e0d96005f855a8017e00be))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb67002fc32b400bf027f002fc0a9c00bf02a9002fc16c400bf008d002fc027c00bf0183002fc0e0c00bf005f0078c0e3401e300f10085c05640ce900f184dc803c6133e00f184d0803c60ace00f181f9803c60ea600f18369803c60dc600f18389803c60e0600f180788042e109a010b808580b3e059e02d580ec80b5617a202d5833f80b5618ae) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x297002fc082400bf0207002fc080c00bf0205002fc09cc00bf0197002fc16f400bf024d002fc282400bf0631002fc096400bf01f1002fc32fc00bf07b1002fc28a400bf) (ReplayFast.packedGroup 0 0xbf08c3002fc0a6400bf))))))
def a1 : List (Nat × Nat) := [(47,0xff07c83801920c105102480fa0710300104060020)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2cf813980b3e032e02cf814880b3e059e02d5805480b56014e02d5862680b5605aa033380b180cce0666035580b380d5613de035584a080d560dba0355857b80d560db20355855a80d560daa0355839281b2a066701250199c065c066705bd0199c17d4066707c90199c2e2c066701910199c3144011902d5848480b5607a602d5836a80b56025e02d5809980b560db202d5849d81b72059f08ef0167c1b4c059f08c30167c0a64059f02970167c080c059f02730167c065c059f05bd0167c0934059f0a090167c18c4059f04d70167c1464059f05030167c2684059f01630167c059c059f06e30167c1e74059f09ef0167c30dc059f0c290167c060c059f017d0167c0654059f02930167c22fc059f09e10167c208c059f04870167c12bc059f023f0167c08e4194902a7813b80a9e023202a7861680a9e0e8a07bc80d0c23bc034306d300d0c1b5c034308c300d0c0a640343029700d0c080c0343027300d0c065c0343024d00d0c28240343063100d0c0cb4034306d900d0c1b540343071d00d0c24240343072500d0c042c034306cb00d0c313c03430ab500d0c14640343051300d0c26840343001f00d0c1b8c0343010700d0c1e7403430b6300d0c309c034304af00d0c121c0343023900d0c32940343023f0624402c6118600b1814c802c6052e00b18104802c6040e00b18101802c6040a00b18139802c6032e00b182de802c6049a00b18504802c60c6200b185b3802c6065a00b1836c802c601e200b180d0802c60b6200b18344802c6011a00b1804b802c6013600b1804e802c6028a00b180c1802c6054e00b18627802c6186600b1805880b3e020e02cf860480b3e163602cf842680b3e050a02cf80a780b3e02b602cf815480b3e0ec602cf865480b3e134202cf836980b3e0d9e02cf836580b3e11fa02cf838b80b3e0d8a02cf865380b3e03b602cf865280b3e047e0c488154c065c055308c30154c23b4055304f10154c12a4055306d30154c1b8c055309a10154c1e74055309ef0154c309c055302830154c329408fd00b18461802c6052e00b180cb802c60b7a00b1814c802c6040600b18102802c6141200b18103802c616ce00b18196802c60db200b18078802c6034200b182d8802c6011a00b180c1802c604e600b18153802c6186600b18627802c6013600b1804c802c6012e00b18104802c6049a00b18318802c611ce00b18472802c609d600b181a8802c6089e00b1836b802c60f3a00b184f1802c60da600b18381802c60d9e00b18365802c60e2e00b18362802c60de200b18154802c616ca00b18167802c6109a00b18428802c604ee00b1808c802c6059a00b1805880b56156a02d583d680b56037a02d5843380b56177602d5824b80b5611fa02d583cd80b56029602d58023827fa016302cd0058c16f40163008d0058c0644016308bb0058c239c016306d70058c1b4c016306cf0058c1b2c016308e50058c278c0163079d0058c024c016308c30058c0a5c01630a5d0058c23f401630bc70058c2eec016301290058c21cc016301c10058c1da4016305bf0058c0e24016305af0058c02c405ab08b3016ac21a40e8502cf847380b3e0dae02cf836980b3e0d9e02cf836580b3e11ca02cf84f180b3e0f3a02cf827580b3e030602cf80cb80b3e051202cf80a780b3e02b602cf84ec80b3e0dda02cf847e80b3e0cd602cf831a80b3e193202cf824b80b3e167202cf84f980b3e02320ab88154c065c05530c4f0154c0d440553044f0154c239c055306d70154c1b4c055306cf0154c1b2c055307170154c1b14055306f10154c2394055309e30154c1e74055308c30154c0a5c055305bd0154c16c40553008d0154c060c05530c330154c05140553009b0154c0254055300930154c09fc055306a50154c30c4055303f10154c0aa4059f084d0167c2974059f01190167c23f4059f0bc70167c21cc059f07b9055340aa60d9602a980ad80aa613b202a9847e80aa6007a02a9842e80aa6002a02a983dc80aa610e60bc68153c16f4054f01970153c16c4054f008d0153c0644054f01830153c025c054f08c30153c2824054f0b670153c0934054f02970153c18c4054f028b0153c2d94054f027f0153c3134054f02a70154c041c055301690154c0584055301650154c30dc055308ed0154c27bc055309a1036940a9e11ce02a7847280a9e09d602a7836b80a9e0f3a02a784f180a9e02ce02a7864880a9e0da602a784ec80a9e0bae02a782ea80a9e0ba202a7861b80a9e0d9e02a7858f80a9e0ed202a7808c80a9e0d9602a7847d80a9e025202a7816680a9e158e02a780ef828c2034308c300d0c065c0343029900d0c0a5c0343020300d0c081403430a0900d0c081c03430b6700d0c0cb4034306d900d0c03c4034306d500d0c16f40343063100d0c0aec034308ef00d0c2424034306d300d0c1b5c0343010b00d0c313c034306f700d0c239c0343079d00d0c278c0343010700d0c309c0343048700d0c08e40343025900d0c21340343018300d0c06540343008d00d0c169c034305b500d0c1da40343038100d0c04a40343023300d0c0684054f07f701d14096611de02598369809660dae0259837b8096613c6025983ce8096602b6025984ec80966095e0259814183292021702990085c0a5c021701690085c058c021701670085c239c0217070d0085c02a413dd00f1836a803c6118600f1814c803c6052e00f18103803c6040a00f18126803c6141200f18318803c601e2010b83448042e00fe010b803c8042e0102010b85fb8042e0e46010b838e8042e0d96010b83198042e156a010b83528042e16ca010b864d8042e101a010b83338042e048e010b832f8042e0c8a010b811782e1a01e306d50078c230c01e302990078c0a5c01e302070078c081401e3024d0078c282401e306310078c0aec01e308ef0078c242401e307250078c020c01e3007b0078c1b2c01e3071d0078c2ad401e306330078c1a9401e30b650078c326c01e3080d0078c199c01e302470078c197c01e306450078c08bc170d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1a380948068e163e01a3808c8068e098601a383658068e127601a385638068e059a01a386158068e034609d680d0c02c4034301ed00d0c07bc034301f300d0c07dc0343027100d0c230c0343029900d0c0a5c0343020900d0c081c0343020300d0c08140343027300d0c065c0343024d00d0c28240343063100d0c23bc034306d300d0c0684054f029b0153c1a8c054f06a70153c0a9c059f02cf016ac313c05ab04d7016ac146405ab0503016ac268405ab06e3016ac1e7405ab0c27016ac121c05ab0239016ac312405ab0259016ac08fc05ab084d016ac329405ab0bb1016ac05f405ab04af016ac098c13b902cf847780b3e0da602cf836b80b3e0db602cf846180b3e053202cf814b80b3e040e) (ReplayFast.packedGroup 2 0x68e032201a380c18068e013201a3804b8068e053201a3814b8068e040601a384738068e07e201a384728068e09d601a382998068e0dae01a383ce8068e13c601a386488068e02ce01a383698068e13b601a382eb8068e015a01a382e88068e186e01a383ad8068e0d9e01a3813e8068e0242))))
def a2 : List (Nat × Nat) := [(88,0x1fe0f9064830417c0ae05102480fa0710308104060020), (120,0x19781fe0f9064830417c0ae051024808203f), (133,0x1a1c38a0ce06601c40de02f), (208,0x1fe0f9064830415c0a204901f40e206102080d8060020), (209,0x1c50a083e419c0c906082f01740ae04f02000fa071037818409c04c01f00dc060020), (300,0x7403301820b805b02b815207d03881b4098036), (340,0xf207403301820b805b02b80fa07103701a80c8050026012008203e01800b8058020)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16f814c805be052e016f8101805be040a016f8504805be040e016f8058805be03e2016f85b3805be065a016f836c805be0daa016f8514805be04fe016f83d8805be195a016f865f805be0412016f8139805be0b7a016f8126805be0c62016f8477805be0e4a016f8369805be0d96016f855a805be0342016f803e805be189a016f828c805be0a26016f858b805be1342016f8371805be020e016f83ce805be02de01a386138068e090e01a3811c8068e03ae01a385178068e0f6e01a386248068e199201a3811f8068e095e01a3832f8068e0c6a01a3855e8068e0c4201a380e88068e0c1201a383be8068e0c1a067080b7c065c02df0c4d00b7c144c02df010700b7c07c402df08c300b7c0a5c02df016f00d1c32ec034707bd00d1c30dc034701d900d1c28bc0347018300d1c22fc090d01a1814c80686052e01a1810280686040e01a1865f806860f6201a1865680686040601a180f88068616ce01a18196806860db201a1836a806860e4a01a1836580686156a01a18477806860da601a1851480686041201a1813980686049a01a18318806860e3a01a183198068618ae01a183de80686034201a3828c8068e0a2601a3858b8068e134201a383718068e0f3a01a386648068e095e01a380ea8068e107e01a380e68068e103201a383048068e0ce201a383d78068e0c1a01a380f58068e0c46077c80d0c04640343027f00d0c05640343012500d0c29d40343087d00d0c19f4034305ad00d0c0a340343029300d0c05040343083d00d0c261c0343024100d0c23f40343064500d0c07340343065500f2405be0232016f8196805be0db2016f836a805be0e4a016f8365805be11de016f8369805be0532016f814b805be0a26016f865d805be1342016f800b805be015a016f861b805be02e6016f80c3805be108a016f833e805be10b6016f8129805be04fa016f8090805be0252016f8600805be023a093a8058c230c016302990058c0a5c016302090058c081c016302030058c0814016301970058c16f40163024d0058c2824016306310058c02c402df027100b7c07bc02df01ed00b7c068402df05b100b7c023402df009b00b7c060c02df02a700b7c068c02df090100b7c0a6c02df06a300b7c1a9c02df06d900b7c1b5402df06d100b7c05bc055302a9015bc0b04056f0277015bc0464056f0c2d015bc0954056f0745015bc2794056f085d015bc2124056f0ab9015bc0b14056f02b70167c0994059f00430167c1c84059f0239055e40b060c6202c1812680b0604e202c182d880b06054e02c182de80b06032e02c1804680b06030602c180a280b06013a02c1804b80b0603da02c180f780b06118602c1814c80b06052e02c1810180b06163602c1842680b06050a02c180a780b0602b602c1816a80b06050602c1801e80b06167202c182ed80b0600c202c182cc80b06096e02c1865281232055308c30154c0a64055302970154c0a6c055302090154c081c055302030154c0814055302730154c0aa4058302770160c046405830c2d0160c1d14058102a9846180aa6052e02a980cb80aa6186602a9858d80aa6109a02a9814280aa6029e02a980ad80aa202df08c300b7c0a6402df029700b7c080c02df063100b7c093402df00b100b7c09c402df01a100b7c16c402df02a700b7c240402df06d900b7c1b5402df06d100b7c1b3402df0a0900b7c081c02df01a300b7c1a9c02df020500b7c1a8c02df029b00b7c16f402df019700b7c023402df019100b7c060c02df014500b7c027402df009700b7c025402df01ed00b7c07bc02df01f300b7c07e402df01f500b7c082402df027300b7c0b3c02df016300b7c059c02df02d500b7c09dc02df011900b7c05bc06670c2d0199c22ec066702550199c1d1406670ab90199c2b6c066702c50199c1b2c066709190199c1b3c066706d30199c26840667093b0199c009c06670133042a40b5603da02d580f780b5603e602d580fb80b5604e202d5813980b56049a02d5814a80b56118602d5814c80b56052e02d5831880b56052202d5860480b56186e02d584f780b56134202d5836980b5611e202d5836780b560d9602d5855a80b56194602d5811c80b56189202d5814780b56176a02d5858c80b56114602d5801180b560466099c8167c16c4059f02990167c0a5c059f02030167c09cc059f01970167c2824059f08ed0167c13c4059f03d50167c137c059f06d30167c1b8c059f05990167c2684059f0c770167c1e74059f09db0167c09f4059f01210167c1704059f01290167c24ec059f039f0167c009c059f08db0167c2c64059f025d0167c0a3c059f083b0167c18b4107901a383188068e049a01a380588068e04e201a380d08068e0b6201a381538068e0b7a01a380cb8068e011a01a380c18068e028a01a3804e8068e013601a3804b8068e03da01a380f78068e03e601a380fc8068e03ea01a380fb8068e118601a3814c8068e052e01a381048068e040601a381398068e141201a380d180b3e186602cf816780b56020e02d5860480b56163602d5842680b56050a02d5814480b56029e02d580ad80b56055202d583b180b56195202d584d080b560da602d5836780b560d9602d5847e80b56156a02d5838b80b56003e02d5836280b56109202d5865380b5604d20c988167c16c4059f08c30167c0a64059f02970167c081c059f02030167c0934059f06310167c239c059f03f10167c2394059f04eb0167c0d44059f044f0167c14cc059f06d70167c1e74059f09e30167c31fc059f06d30167c0954059f00150167c1b3c059f02cd0167c1b2c059f0c590167c1c5c059f0b870167c1b14059f0b7b0167c1bc4059f003d0167c1ee4059f0b3b0167c2f74059f0023061540a9e0b7a02a780cb80a9e011a02a780c880a9e028a02a780ac80a9e021a02a7809280a9e175602a7842c80a9e0ed202a7814280a9e04f602a781468204a0347018300d1c09cc0347029700d1c068c054f01070153c05a4054f01610153c0594054f0c370153c23b4054f09ef0153c26840da5) (ReplayFast.packedGroup 4 0x11c0a5c004702990011c081c004702050011c07c400470a290011c09fc00470c310011c1ec400470cad0011c2d9c00470cbf0011c080c004702730011c0934004706310011c19f40047085b0011c30dc0047027d0011c0484004701290011c09ec00470cbd0011c2e1c0047065f0011c0a1c004701a30011c0594004709ef0011c2684004706d30011c1b3c004706cb0011c2b1c00470cb70011c2f44004700230154c2514157101a384728068e164a01a3849d8068e0bbe01a382f18068e004e005c80d0c230c0343019700d0c2824034301f100d0c2d9c0343032d00d0c1b64034306d500d0c1b44034306cd00d0c28a40343027f00d0c1ec403430cad00d0c32fc0343026d00d0c16f40343024d00d0c0a640343029700d0c330c0343007900d0c020403430b7f00d0c1b4c03430ab500d0c0efc034302f700d0c0fdc0343071b00d0c0fc40343063300d0c315c034309a100d0c1b8c034306c500d0c041c034309c500d0c1e74034306f100d0c068403470cbd00d1c068c055301730154c0614055301870154c2d2c055300eb0154c03a40553067d0154c30c40553085b0154c1714055305c3049d4068e109a01a385f58068e051201a380ad8268a0343027f00d0c1ec4034300ad00d0c30dc03430c2900d0c1bec0343018700d0c0a4c0343067d00d0c20840343012100d0c08fc034308f300d0c197c0343065500d0c074c03c9016f8461805be032e))
def a3 : List (Nat × Nat) := [(17,0x1c50b8058026c11e07f83e41e40c906082bc14409204001f40e206f030814009803e01c00dc060020), (88,0xff07c83241820ae05102480fa0710308104060020), (183,0xff07c83241820a204901f40e206102080d8060020), (208,0x7f83e41c80d4066030415e0a204902100fa071030813009004101f80dc060020), (339,0x8003e417007d038818409a04101f00e0060020)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6a300c5c1e0403170c6700c5c24d40317092d00c5c203c031701fb00c5c07fc031701d900c5c095403170af700c5c214c0317087f00c5c22340317064f00c5c1fe40317078503c8405c6082e017184dd824da02df08c300b7c267c02df01f100b7c237c02df061f00b7c187402df019700b7c0a5c02df007900b7c020402df043d00b7c24b402df063300b7c248402df092500b7c247402df01e900b7c097402df039500b7c114402df029300b7c04a402df010700b7c2cfc134d012b8136804ae11be012b8130804ae052a012b8215804ae086e012b8477804ae0152012b8053804ae02b2012b8086804ae0dc6012b8369804ae0dae012b836d804ae0ea6012b8612804ae0726012b833b804ae109a012b8216804ae0bb2012b83b3804ae123a012b82f7804ae0772012b857b821f201630c630058c017c016301f10058c2edc016302810058c008c01630a0f0058c237c016308c30058c0a64016302970058c081c016302030058c0814016301970058c0a5401630a090058c11540163046f0058c1c4c016304310058c02a4016306e30058c1d4c016305b10058c23a4016306db0058c1b5c016306d30058c02c40257012b00b7c037c02df00dd00b7c044402df0c3d00b7c0ac402df0aef020c404ae0b7a012b80cb804ae011a012b80c8804ae0306012b804c804ae02b2012b8461804ae052e012b814c804ae0152012b8136804ae04c2012b830e804ae0c36012b85d5804ae109a012b82ec804ae0516012b8495804ae1032012b83b3804ae152a09ba8058c237c016307130058c1d4c016306db0058c1b5c016306d30058c1b3c016308c30058c0a64016302970058c029c016308f70058c283c016304310058c07c40163061f0058c187401630a090058c01e4016300810058c10fc016303c10058c18cc016309210058c249401630a6d0058c2474016306a50058c0974016303970058c1bf4016304610058c29a40163012b0058c0334016300fd0058c2a6411f9005f85db8017e18c6005f81408017e0046005f83008017e1186005f814c8017e052e005f81048017e0c0a005f83e08017e0d8a005f85078017e11be005f830f8017e0c3a005f81038017e0406005f81028017e032e005f81268017e1412005f83188017e00be00b18058805be0b62016f80b7805c6014e017180ac805c6021a01718153805c604e2017185fb805c600f20171803f805c60da60171820f805c60dae01718319805c614da0171836d805c60c8a01718612805c6048201718117805c60cee017181428209a02df08c300b7c0a5c02df029900b7c282402df019700b7c080c02df020700b7c318c02df0a0f00b7c2edc02df005f00b7c02c402df05b100b7c237c02df079d00b7c098402df065d00b7c196c02df061900b7c09cc02df05bd00b7c18c402df099f00b7c2b3402df045900b7c268402df075300b7c01fc02df06e300b7c1b4c02df008d00b7c1b3c02df009700b7c026402df009b00b7c060c02df019100b7c1b2c02df06c900b7c1b1c02df016f00b8c1c0402e3075d00b8c05c40317011900c5c238403170aef00c5c23f40317015b00c5c2934031708bb00c5c2144031705bf00c5c0a1403170af300c5c102c0317079b00c5c052c03170047039b405c60cba0171832d805c60eba01718426805c61636017180a7805c602b601718142805c60dda0171820b805c6194a01718382805c61672040a80b7c186402df027300b7c175c02df05d100b7c30dc02df0b1f00b7c046402df092300b7c238402df02390579402c611be00b18215802c611de00b18054802c6014e00b180ac802c6021a00b18369802c6191a00b18426802c60dae00b1861281b6a00bf08df002fc197400bf065b002fc065c00bf05bd002fc230c00bf0299002fc0a5c00bf0455002fc11bc00bf0421002fc1c4c00bf0431002fc02a400bf0159002fc1b8c00bf0753002fc16c400bf007f002fc23a400bf06db002fc023400bf075d002fc1b5c00bf0183002fc264c00bf06d3002fc213400bf02b1002fc1b3c00bf00df002fc037400bf0aef002fc30f411f9002384618008e05320023814b8008e040e002381018008e040a002380cb8008e0b7a002381268008e1412002383188008e00be002380588008e03e20023865f8008e0f62002385148008e16ce002386568008e04fe002381968008e0db2002380b78008e004601718626805c614ea0171843e805c619860171803c805c6051a01718149805c60e3a0171841e805c60c6601718120805c6047e01718322805c60cbe0171832a805c603a601e48011c05bc004705b10011c230c004702990011c0a5c004702050011c2824004702070011c02c4004701f10011c2d9c00470a290011c1ec400470cbf0011c0824004702030011c09cc004701970011c16f40047024d0011c18c4004701a10011c02340047009f0011c0514004701830011c008c02e3017100c5c041c0317011900c5c239c031703f100c5c0b34031706d700c5c076403170bd100c5c19fc03170c5700c5c23c4031703ab00c5c1e3c0317059900c5c00ac031702690037405c604fe017183d8805c6032e0171833e805c610b60171858d805c6109a0171813d805c6050a01718144805c602b6017180c5805c6170e01718413805c60cbe01718120805c6049201718322805c60ca201718417805c604d2017180e9805c603a201718547812da004708c30011c0a5c004701970011c0a64004702070011c0814004700b10011c2824004701f10011c28a40047027f0011c16f40047016f0011c16c4004702730011c080c004702090011c06840047008d0011c051400470c310011c0644004701830011c0274004700970011c0254004700930011c2d9c004707b10011c32fc0047024d0011c18c40047002300b8c09dc02e3010700b8c046402e3017100d1c0fc40347056100d1c0d44034702cd00d1c076403470bd100d1c28bc0347067f00d1c315c034703ab00d1c125c0347053300d1c21cc0347091700d1c270c03470a8b00d1c30e41355) (ReplayFast.packedGroup 3 0xa0900c5c24d40317081900c5c0954031701d900c5c07540317017100c5c1a4c031706a500c5c2a840317041300c5c0abc0317000f00c5c2d5c10890171848e805c618ce03ba80b7c230c02df029700b7c0a6402df0a0900b7c318c02df05bd00b7c065c02df028100b7c080c02df0bb700b7c008c02df0a0f00b7c017c02df00b100b7c04ac02df05b100b7c07c402df026d00b7c237c02df079d00b7c197402df061d00b7c186c02df060500b7c082402df020500b7c09cc02df024d00b7c267c02df045900b7c268402df075300b7c1b8c02df06d300b7c05bc02e3008d00b8c025402e3018300b8c064402e3017100c5c09ac0317015b00c5c22ec0317039300c5c11440317023d00c5c24740317))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb180f8802c60162012b8095805be0b62016f80b78062e014e018b80ac8062e021a018b81538062e00f2018b80408062e031601a1814580686168201a1842680686051a01a1861280686107a01a1836d80686048201a1836b806860c8a01a18478806860c660a6c80c5c07c40317061d00c5c186c0317060500c5c18040317024d00c5c230c0317) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x2384618008e14120023814c8008e052e002383188008e0b7a002380cb8008e0502002381028008e0406002380118017e0c3a005f830f8017e11be005f85078017e00be) (ReplayFast.packedGroup 0 0x8e18c6002381268008e176e))))))
def a4 : List (Nat × Nat) := [(17,0x1f80f9078030412407d0388104060020), (184,0x8003fc1f20f2077035019e0af051824807401e)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1a181498284a025705b10095c1b84025709470095c23b4025703db0095c1394025706d30095c16dc025705990095c1b5c0257008d0095c1b6c0257009d0095c051402570bd90095c31dc025700c70095c25ac025705e7033b4045e022e012b80b1804ae02ce012b80b4825a2022f06e1008bc23b4022f04f9008bc1b4c022f0995008bc1b6c0dad00cb80588032e118600cb814c8032e052e00cb81068032e040600cb81058032e004600cb86318032e049a00cb80658045e0226011780838045e0a22011782a88045e03de0b5c8065c230c01970a090065c318c019700230065c0a64019702970065c080c0197012b0065c02c40197020f0065c08340197020b0065c1b84019709470065c1e74019706dd0065c1b64019706d50065c18c4019701170065c032c0343051100d0c0cf40343043900d0c1374034308ef00d0c1c94034300a100d0c028c034300a500d0c1b4c034306cb00d0c1b5c0343071700d0c1b6c034306c500d0c1bc4034301a100d1c05fc0347018500d1c061c034701a300d8c2d9c036301f300d8c07b4036303e300d8c1424036307b900d8c29f403630a9f04b54068e11de01a383698068e0dae01a3836d8068e0dc201a384a38068e0a4201a384988068e0ea201a3842d8068e017600e880d0c230c0343029700d0c0a640343020300d0c1444034300a300d0c29e403430c0500d0c300c091500cb808b8032e118600cb85048032e18c600cb80118032e053200cb814b8032e040600cb80958032e016200cb81078032e041a00cb81058032e049a00cb835a8032e0d8600cb83608032e0d7e00cb835e8032e176e00cb83188032e03de00cb81218032e193e00cb85ae8032e18e200cb864a8032e04fe00cb839e8032e0d4a00cb832f8032e192600cb83318032e0cd600cb83348032e17fe00cb864b8032e019601a180c18068602e601a180bf80686030e01a1842d806860cfa01a1813d8068604fa01a1841380686105201a18314806860c5601a18316806860c4a01a180f08068603c601a18326806860c1601a1813280686039201a180e5806860c8a01a183c980686040201a185f080686038201a1804680686106601a18418806860b3601a182d1806860b4a01a1839780686105a01a1835d8068604a601a18396806860e5601a18394806860e4e01a1835c806860e2a01a180d08068e09d201a382a88068e098201a384a7814c20343029900d0c0a5c034300a500d0c03240343070b00d0c2104034302d900d0c2914055900cb86318032e03de00cb84618032e141200cb864f8032e053200cb814b8032e041a00cb81058032e18e200cb839e8032e0c6200cb81268032e048600cb864a8032e0cbe00cb83358032e192e00cb80118032e040600cb80958032e022e00cb86498032e17fe00cb83348032e0cc600cb81438032e0d4a00cb813f8032e16ba00cb80588032e041e00cb85db8032e109e00cb81428032e170600cb85e18032e105600cb84138032e04ca00cb80e28032e0c9a00cb84458032e0f2600cb83148032e04f600cb80d88032e10b600cb81008032e027200cb80a18032e028e00cb80ef8032e106600cb84168032e04a600cb80658068609d201a182a880686098201a184a7814c2019702970065c30dc0197084f0065c0a64019700a50065c27ec019700bd0065c032c0343096900d0c03a40343091b00d0c29140559012b8370804ae0532012b814b804ae0516012b8656804ae0a22012b826e804ae11de012b8051804ae02c6012b80b3804ae0da6012b84b5804ae0db606d6808bc02c4022f08c3008bc0a64022f0297008bc083c022f020d008bc080c022f020b008bc008c022f06e1008bc251c022f079d008bc1b74022f06d9008bc1b54022f0c63008bc2824022f0271008bc2d9c022f01170095c05bc025700a10095c02940257012b00d0c06140343018700d0c062c0343033d00d0c10e4034304dd00d0c2fdc0343072500d0c1484034306d300d0c1b2c034306d700d0c1c5c034306db00d0c1b140343093100d0c1bc40343085b00d0c1d44034300bb00744062e04e2018b84618062e0532018b814b8062e041a018b81058062e0dc2018b84a38062e0f3a018b836e8062e0db2018b81268062e1412018b83188062e0486018b864f8062e18e2018b864a8062e0e7a018b83528062e0cbe018b85f88062e0cd6018b864b8062e0e3a018b803d8062e00fa03da80b7c32c40a21012b808b804ae109e012b8142804ae1186012b814b804ae186e012b8370804ae0c62012b84fd804ae14f2012b8095805be180a016f86018122a025702710095c230c025702990095c0a5c0257020d0095c080c0257020b0095c093402570a090095c18c4025702430095c327c02570c710095c2e0c02570c950095c324c025706a50095c1dd402570bf10095c0a1c025706d30095c25ac025706db036b4045e11860117814c8045e052e011781018045e0516011786428045e01460ca08058c230c016302990058c0a5c0163020f0058c0834016302030058c082c016300230058c1b8401630c630058c2edc01630a090058c15fc016305550058c13f401630a610058c1b94016300a30058c2fb40163005f0058c16c40163007f0058c02c4022f0277008bc045c025701030095c0b74025705730095c0774025701a70095c2a8c195500b18461802c6052e00b1814c802c6040600b182aa802c6014a00b18106802c6041600b18504802c60c6200b18058804ae0306012b80b9804ae030a012b8046804ae0b76012b82db804ae0256016f80f681502025706e10095c251c025707130095c1d4c025706db0095c1b5c025706d30095c1b3c025706cb0095c2c240257024d0095c18c402570b670095c15cc02570a3b05e3402c6118600b1814c802c6052e00b18101802c60aaa00b18601802c614f204a4802fc0a6400bf0297002fc083400bf0203002fc082c00bf024d002fc18c400bf0527002fc07bc00bf0243002fc327c00bf0b5d002fc325400bf0c93002fc20dc00bf0749002fc19ac1931) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x20b0095c008c02570c630095c282402570c850095c045c02570b670095c07cc025701ed0095c0684025704e50095c04ac034705b700d1c060c011901a1863180686118601a1814c80686052e01a1810580686141201a181068068616ce01a180f68068603ea01a180fb806860d4601a1814d80686051601a18051806860d1201a182d880686041e01a1810180686004601a1837080686049a01a1814a80686176e01a181488068602c601a180b38068612d601a1836d806860dae01a183698068611e201a18367806860b6e01a1836580686011a01a1804880686012e01a1804e8068618fa01a1847d80686182a01a186458068611fa01a185088068616ea01a1811080686044601a1810f80686044a) (ReplayFast.packedGroup 2 0x68614f201a1846180686052e01a1814c80686014601a18344806860dc201a184a3806860f3a01a1836e806860db201a1836a8068600fe01a185fb806860e4601a18241806860da601a18601806860dae01a1847e8068617fa06da8095c230c025702970095c0a64025700a30095c032c025706890095c16c4025700b10095c08340257))))
def a5 : List (Nat × Nat) := [(47,0xe283fc1f80f907903c01c00cd06082b815a0a204901f00c0036), (88,0x1f80f907803341820ae05102481000710300104060020), (101,0x1f80f907803341820ae051024810007102080d8060020), (139,0x3f019c0ae03e01c40de064), (149,0x7e03e41e00cd06082b814409204001c40de0500248104060020), (183,0x7f83f01f20c806082b812407c024010407e036), (197,0xff07e03e419a0c105b82b814409203e010407e036), (208,0x5c01f80cd06082e015c0a204902000f807103701840a004902080fc06e030)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x297006ac0a6401ab00a3006ac23fc01ab06e1006ac213401ab084f006ac29e401ab0bfd006ac0a2401ab0285006ac127401ab04c9006ac076c01ab07f1006ac326401ab0621006ac259401ab060f006ac22740ce100cb80898032e11fe00cb83708032e128e00cb82b18032e017a00cb80c28032e030e00ee805ec044c017b084d005ec213c017b09fb005ec031c017b00bd00e2402c6004600b18631802c6049a00b185db802c6118600b18504802c6053200b1814b802c6041600b18101802c6041a00b18107802c6016200cb80658035604ee00d5808980356020e00d5808c803560aa200d581658035616ce00d5835180356154600d583538035603ee00d580fa80356195600d580d382842019700cb006ac1a2401ab05b1006ac02c401ab08c3006ac0a6401ab0297006ac083c01ab020d006ac080c01ab020b006ac008c01ab06e1006ac251c01ab079d006ac318c01ab0a09006ac18c401ab012b006ac267c01ab09a1006ac2b3c01ab04e9006ac1d4c01ab06d3006ac1b1401ab007f006ac068401ab00d500e4c060c0393017b00e4c05fc0393018100e4c02340393026f00e4c16dc039305b900e4c14c4039304c100e4c07b403930b6700e4c154403930ca700e4c076c17f500d5846180356053200d5814b80356041600d5810180356041a00d582d88035609d200d583a98035600fe00d580d0803560d1200d5837080356128e00d5812680356141200d5831880356109e00d581428035601aa01c985b38072603e601c980f68072607de01c98298807260b6e01c982cc80726011a01c9804e80726028a01c985ec8072604f601c9841380726102601c9814780726176a01c985f28018201ab0753006ac230c01ab0299006ac0a5c01ab020d006ac30dc01ab0701006ac082c01ab0203006ac16c401ab04e9006ac01fc01ab01a1006ac213c01ab0285006ac1b8401ab0a09006ac156c01ab06e5006ac161401ab0689006ac251c01ab024d006ac18c401ab0551006ac068c01ab0531006ac07b401ab08c3006ac0a6401ab0297006ac080c01ab0631006ac093401ab06e1006ac251c01ab0689006ac13a401ab0a09006ac156c01ab06e5006ac161401ab020b006ac083401ab05b1006ac1d4c01ab007f006ac068401ab084f006ac0a1401ab0c37006ac1c0401ab0551006ac068c01ab0531006ac213401ab0289006ac1b3c01ab06cb006ac0d3401ab0acf006ac1b1401ab06f1006ac06c401ab008d006ac16a401ab05bb006ac16e401ab07ab006ac130401ab0bc7006ac225401ab0257006ac006401ab0495006ac2f9401ab0b39006ac2d4401ab09d5006ac25ac01ab0143006ac03dc01ab00d500e4c3024039309310075406c60c6601b1803f806c6049a01b18461806c6141201b1814b806c60c6201b1804d806c6028a01b18604806c6126201b1842d806c604f601b18413806c6102601b18120806c6047e01b18312806c60c8a01b18382806c6177201b1813482d3a0347007f00d1c16c4034705b700d1c16640347008d00d1c02740347014500d1c30240347093100d1c216c0347027b00d1c209c0347028f00d1c08fc0347006100d1c00f40e0901a1837080686118601a18504806860ab601a1837280686052e01a180b4806860f7e01a182a880686186e01a185b380686030601a180f680686011a01a182db814c2025700cb0095c16c4025700b10095c230c025702990095c0a5c0257020d0095c080c0257020b0095c008c02570c630095c28240257012b00d0c06840347029b00d1c2d9c034706a300d1c1a9c0347027100d1c07dc034701ed00d1c068c0363018300d8c05ec0363008d00d8c16a4036305b700d8c16e403630a1d00d8c139403630c8b00d8c2c74091d01a384618068e053201a3814b8068e041601a385048068e041a01a380d08068e16ce01a380f68068e03e601a380fb8068e04e201a383538068e0d4601a3814d8068e014601a382d88068e041e01a381018068e0c6201a3853c8068e034601b180d8807260db601c9836b807260da601c98478807260d9e01c982db807260d9601c9847d80726011a01c9855a80726191601c9804880726013601c984e380726182a01c9842480726002a0ab880d8c27ec03630a7900d8c2134036308c300d8c0a5c0363029900d8c028c036306e100d8c2ff40363096b00d8c17b4036305e900d8c2a3c036304b900d8c300c091d01a1846180686052e01a1814c80686014201a182d880686041e01a18106806860dc201a184a380686141201a1831880686034201b180c1806c602f601b180c2806c6030e01b180d88072600fe01c980468072604de01c982d4807260b6e01c982dc80726163a01c980e48072e01de01cb836d8072e0dae01cb83698072e11e201cb83678072e11fa01cb847d8072e03b60bfa8077c24c401df085b0077c19f401df00bb0077c046c01df00ef00e5c171411b101c9831880726094201c9829e80726099a01c980ed82fea036306e100d8c251c036308ed00d8c13e4036306d300d8c1b5c036306db00d8c24c40363085b00d8c19f4036300bb00d8c046c036300ef00d8c171411b101a1846180686052e01a1814c80686014a01a1805180686014201a18344806860b6201a18107806860dc201a1842680686109e01a1853c8068613f601a1806380686017a01a180d0806c6034601b180d880726038a01c9836d807260dae01c98369807260d9e01c983658072611f601c986018072611fa01c982dc8072602a601c980468072615a201c9804d80726013a01c980a2807260ec601c9842d807260e2e01c9809880726025a01c9836280726127a01c98378807260bee01c982fc807260ea201c9846480726109201c9802281e2a038b094700e2c25ac038b093100e2c17ac038b085b00e2c051c01dd01b18370806c611f201b18250806c617fa01b1860181332034706e100d1c251c0347079d00d1c1b74034706d900d1c1b54034708ed00d1c1c8c0347048300d1c1b4c03470c0300d1c1b5c034708fd00d1c2ff40db5) (ReplayFast.packedGroup 3 0x17581fc805d60a720175857b805d60f72017582db805d6011a0175804a805d612320175842a805d6004e08d8806ac1b8401ab0947006ac1e7401ab06f7006ac1b5c01ab06d3006ac1b3c01ab06cb006ac230c01ab0a09006ac15bc01ab06e5006ac23fc01ab0753006ac13cc01ab024d006ac0a6401ab0297006ac18c401ab00a1006ac028c01ab07bf006ac032c01ab0c6d006ac035402eb018300bac05d40343017b00d0c04ac0343051b00d0c16c40343008d00d0c16a4034305ab00d0c16ec034305b700d0c2e1403430b1d00d0c14e40343049d00d0c07b403430bc700d0c2e7c0343078904df404ae049a012b814c804ae0c62012b8121804ae195a012b835481a9a01ab0113006ac230c01ab))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x169806a805a611d601698103805a6040a016981ae805a608b60169836b805a60da601698367805a60d960169838b805a60d8a01698378805a61412016982b7805a60dca0169847f805a60ea601698279805a60516016980b4805d60f7e01758656805d60ac601758056805d6015e0175828d805d617ee017585b3805d60b62017580f9805d603da) (ReplayFast.packedGroup 0 0x5a611860169814c805a6052e01698370805a6128e016983ce805a60dee))))
def a6 : List (Nat × Nat) := [(88,0x1f80f907803341820ae05102481000710260104060020), (94,0x1da8d5e17006702000e206e03201840a804f0248114060020), (101,0x3f019c0cc04001f00e206e03201840a804c0248114060020), (106,0xff07e03e41980c1057028812408003e01c40c204c0248104060020), (119,0xe046af0b0053819c08003701840a8050027812408a020), (149,0x1c507f83e41e40cf06082dc144092), (180,0xff07e03e41980c1057028812408003e01c40de0610260104060020), (209,0x72c38b9c08d5e10007f83e41d00b805b02000c2050027811408203b01b80c005e020), (216,0x1cb0e2e70235785041fe0f907403501820be05d8248100071030814009e04101b80c005e020)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x89006ac099c01ab0239006ac312401ab0c43006ac090401ab023f006ac30ec01ab070f006ac1c1401ab0aa9006ac00f401ab006b04cb402260dc2008984a3802260e26008983a9802260db60089836b802260da60089827e80226094a008985f28022613ca008985b68022600ae008985208214a00b708c3002dc0a5c00b70299002dc02ac00b70bb7002dc13f400b70275002dc1e5400b70209002dc1d4400b700fd002dc01fc00b706e1002dc251c00b70713002dc1d4c00b706db002dc1b5c00b706d3002dc1b3c00b700a7002dc081400b708f7002dc02a400b70a09002dc15fc00b706e5002dc2fb400b70373002dc318c00b7024d002dc18c400b7005b0044c1294011302390044c022401ab04d1006ac2aa401ab0057006ac015401ab0103006ac0b7401ab01df006ac035402970af300a5c189c04010103800781ac20113026b0044c31041875005b84618016e052e005b814c8016e0156005b813a8016e0f2a005b81048016e0ea2005b807e8016e0112005b803f8016e014e005b81028016e11ee005b80548016e17da005b84f28016e00ae005b802a8016e00b2005b802d8040e12e20103816e8040e01aa010385dd8040e09a2010385748040e118a010380a58040e008e090c806ac1b8401ab0947006ac1c4c01ab01bd006ac070401ab0405006ac27d401ab074d0587402c609fa00b18461802c6141200b1813a802c60f2a00b18045802c600fe00b18344802c60b6200b18238802c60dc200b184a3802c60e2600b183a9802c60db600b1836b802c60da600b18367802c60d9600b1838b802c60d8a00b1814b802c6053200b18054802c60afe00b18372802c617da00b18104802c6040e00b18102802c6161200b181b9802c6015600b18318802c601aa00b185b3802c60ae600b1807e802c60ea200b180588040e02f6010380bf8040e0302010386538040e13ca010385548040e047201038622830ea01ab007f006ac16c401ab0373006ac15fc01ab08c3006ac0a5c01ab0299006ac02a401ab00ab006ac07cc01ab01ed006ac101401ab0541006ac1ee401ab05b7006ac023401ab009b006ac217401ab0849006ac29f401ab00490549402c6118600b1814b802c6053200b18054802c609fa00b185f6802c60ed600b18142802c60dc200b184a3802c60e2600b183a9802c60db600b1836b802c60da600b18367802c604ea00b183ca802c601fa00b1845a802c6188e00b18252802c6188a0c3a8045c149c011701ef015d4017e0046005f83708017e128e005f86318017e176e005f84618017e1412005f814c8017e052e005f80588017e010e005f80458017e0336005f84fb8017e08e2005f82bf8017e1612005f82b48017e0e26005f85308017e0dca005f81018017e041e005f83a98017e0c6a005f802f803560aaa00d5836d80356122200d5834480356014a00d5836b8035617da00d58369803560d9e00d58365803560e2e00d5836280356020600d582b98035601aa017583a8805d602f6017580bf805d6030201758653805d61092017580ed805d60c4201758134826ca020706e10081c230c02070a090081c15fc020706e50081c251c020707130081c1d4c020709110081c2fb4020702970081c0a64020702030081c1554020700a50081c083c0207020d0081c082c02070b090081c11c40207029b0081c1ddc02070b670081c1a9c02070aa30081c07dc020701f30081c07b4020704050081c322c020707b90081c1294020709e50081c016402070b2d0081c0b740207022b0081c069c195500d5846180356053200d5814b80356041600d58101803560aaa00d580508035611ee00d5837080356141200d582bf803560dca00d584a3803560e2600d583a980356122200d585f680356014a00d58344803560c6a00d5810780356041a00d585848035608e200d58318803560ae600d58081803560ea200d5851f8035601aa01758252805d603b601758310805d6136601758134805d61092017580b4805d601ee017585b2805d6147a017580f9805d60e9a040480b4c188402d301db00b4c1fcc02d30b45065240356020600d5831a80356029a00d584f280356140a00d5802a8035600b200d5814480356179200d5858f8035605ba00d5813180356034e00d580ee81ffa016300230058c1b84016309470058c1e7401630c630058c093401630bb70058c230c01630a090058c0a64016302970058c18c4016300b1006ac23fc01ab06f7006ac15a401ab056f006ac13cc01ab0753006ac1b9401ab0585006ac035402d308eb00b4c081402d3020700b4c082402d3016900bac05d4034305b100d0c1a240343007f00d0c06840347056300d1c1a8c03470b6700d1c1a9c034701f300d1c07b4034703f900d1c14e4034705b700d1c16640347008d00d1c02740347014500d1c060c03470c3300d1c1c04034701a300d8c09dc0363011900d8c30b40363074501694068e17b201a384278068e04f601a381428068e170e01a384138068e0e0a01a381478068e007a006080d0c13cc034308c300d0c2824034306e100d0c251c0343079d00d0c1bdc034300d500d0c23ac0343017500d0c01fc0343068900d0c16c40343016900d0c0a640343029700d0c08240343045b00d0c1b5c034306d300d0c1b3c034306cb00d0c1c5c034306c500d0c18c4034301a100d1c060c0347017b00d1c05fc0347018100d1c023403470ca700d1c16ec034705b700d1c2e14034701db00d1c0ec403470c35029c40686020e01a1803f806860d1201a182d880686118601a1814c80686052e01a1810480686040e01a18102806860dc201a184a3806860f3a01a1837b806860dae01a18369806860d9e01a1836580686141201a182b7806860dca01a182c28068611fe01a183a980686049a01a1831880686109e01a1861b80686050a01a1838080686034601a1829c8068603da01a180d880686011a01a182dd80686170a01a181d880686185e01a185e38068618aa01a1812b80686003201a185bb8127202eb051b00bac07bc0575) (ReplayFast.packedGroup 3 0x14b80548052e0dc2014b85048052e0afe014b83728052e17da014b813a8052e0f2a014b83188052e01aa014b82528052e04720c42806ac279401ab005504b840226045a008983a2830b200b70bb7002dc13f400b7007f002dc1a2400b705b1002dc1b8400b70947002dc1c4c00b70753002dc1b6c00b706d7002dc1b4c00b706cf002dc230c00b70297002dc0a6400b700a9002dc09d400b70795002dc081c00b708e9002dc029c00b70205002dc23dc00b70a09002dc15fc00b706e5002dc2fb400b70585002dc082400b70583002dc0dcc00b700ab002dc318c00b7024d002dc18c400b700fd002dc1d4400b7005b0044c07dc011301f30044c07b4011304050044c15040113074d0044c16640113))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5b84a38016e18c6005b85db8016e1412005b82388016e1612005b83898016e09fa005b83ca8016e040a005b81038016e0412005b80458016e0162005b802d8052e0ae6014b83bb8052e16ce014b83538052e03e6014b80f68052e080a014b82a08052e0f72014b80448052e05ba014b80888052e09fa014b803f8052e1186014b814b8052e0532) (ReplayFast.packedGroup 0 0x5b84618016e052e005b814c8016e00be005b80558016e04ea005b80118016e0dc2))))
def a7 : List (Nat × Nat) := [(45,0x7e03e41e00c105702881240710300104060020), (47,0x7e03e41e00c105702881240710260104060020), (68,0x7903b81c80de06a033c1920a2049024410804e), (106,0x2aa01c40dc05002680f806e02f014808002200e), (129,0x8801c409a02f016808002200e), (180,0x1e40ef07203041700b605702b41560a9)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7f0070c16c401c3010d0070c066c01c30c530070c00e401c309e50070c2a6c01c3009b0070c050c01c3006b0070c03840383015100e0c02340383086f00e0c277c0383059d00e0c24f4038305f7003040686014e01a1837080686049a01a183188068615fa01a180d080706034601c180d880706047201c180ed80706194a01c1811f83122036306e100d8c251c0363079d00d8c1b74036306d900d8c1b54036306d100d8c0c2c0363040f00d8c1c7c036306f100d8c1c5c0d8901a380868068e007201a384f28068e153601a380a18068e00d601a380708068e12c201a384378068e13be01a383788068e12fa06c480d0c1b840343094700d0c1e74034306dd00d0c1b64034306d500d0c1b44034306cd00d0c00640343001f00d0c2c040343018100d0c0acc034302a300d0c1bcc03430719036340606037a0bba80bac16e402eb08b500bac060c011900d5803f803560b6200d5808680356033600d5846180356053200d5814b80356014e00d58337803560dc200d584a3803560f3a00d5836e8035611d600d581a680356159e00d58373803560db600d58362803560da600d58498803560de200d583678035616d600d5836580356011a00d582dd803560b7200d5826080356178e00d5800c8035601aa017584bb805d6092a017584c4805d6137e0b9e80b7c16c402df00b100b7c01fc02df08c300b7c0a5c02df029900b7c02a402df011700b7c043402df019b00b7c029c02df06e100b7c251c02df079d00b7c23e402df070d00b7c0da402df046700b7c1b5c02df06d300b7c1b3c02df06cb00b7c1c5c02df06c500b7c1bc402df016f00bac07cc02eb01ed00bac0ffc02eb053d00bac2bdc02eb05b700bac2dac0119016f8370805be128e016f83ce805be0e1a016f836b805be0da6016f8367805be1186016f8504805be0af2016f8372805be06d2016f8337805be0aa2016f803f805be052e016f814c805be0152016f808b805be0d12016f8055805be049a016f8318805be02de0175847d805d60472017580ba8060602f6018182668060603b60181865280606047e0c4880bdc057402f70aa900bdc05fc1099017584ae805d60f720175816c805d607fe017580ef805d615e6017580de805d60c4e020080b7c1b8402df094700b7c1e7402df070d00b7c1b5c02df06d300b7c1b3c02df06cb00b7c23e402df075300b7c01fc02df05b100b7c230c02df029700b7c0a6402df00a900b7c02ac02df0c5300b7c308402df003900b7c25a402df018300b7c05cc02df017f00b7c19ec02df008d00b7c25c402df004700b7c16ec02df0bc70266402c6118600b1814b802c6053200b18054802c6022e00b18086802c6033600b18053802c60dc200b184a3802c611da00b1827c802c60da600b1836b802c60db600b18498802c616d600b18058805be04e2016f80f6805be011a016f82db81392016306e10058c251c016308c30058c0a64016302970058c029c016308ed0058c1b4c016306d70058c1b6c016309310058c1e74016306dd0058c1b64016306d50058c1c8c016306cb0058c19bc016304e90058c082401630acb0058c02ac0163024d0058c18c4016300f10058c0234016305bb0058c16dc016305b90058c0e84016304e50058c12ac01630c550058c2f1c016304830058c095c0163096f0058c25dc1731008b802d8022e0336008b84618022e0532008b814b8022e00be008b80538022e0152008b83378022e0046008b83708022e128e008b86318022e049a008b85048022e0c62008b8045802c60162016f8095805be0a22016f8296805be11de016f8102805be040e016f8372805be0da6016f85b3805be0dae016f8138805be03ee016f80f9805be03da016f836d805be07c6016f8284805be0ea6016f857b805be0b6e016f83df805be16d6016f8046805be0d5e016f82da805be0916016f81c2805be0472016f8624805be0466016f85da8204a016308c30058c282401630c630058c008c0163005f0058c19bc0163008b0058c016c0163010d0058c066c016302990058c0a5c016300a70058c02a4016300ab0058c1b84016309470058c1e74016306dd0058c1b64016306d50058c0934016306310058c045c016300b100b7c082402df014b00b7c14b402df033d00b7c10e402df08ef00b7c1c9402df052100b7c1b9402df06d300b7c1b2c02df06d700b7c1c5c02df06db00b7c1b1402df093100b7c1bc402df0b6b00b7c1d4402df097700b7c05d402df027100b7c07dc02df01ed00b7c05bc02f7050900bdc122c02f705b700bdc08e402f70c4900bdc023402f70bb500bdc16d402f708a300bdc08cc070901758461805d6052e0175814c805d6015601758504805d6029601758290805d60cde01758045805d604120175819e805d6087201758370805d6128e017583ce805d60dba0175836c805d60daa01758392805d60d960175838b805d60d8a01758378805d60ea201758477805d60da60175836b805d60db601758296805d60dca01758054805d6022e01758126805d60c6201758078805d602de01758245805d60472017580ba805ee0f7a017b85ac805ee03be017b8518805ee070a017b81d2805ee0b6a017b82dd8023202eb0c4100bac040c0969016f83a9805be18a6016f8610805be12d6016f80c2805be019e00ea80a5c07bc057500b18011802c6118600b1814b802c6053200b1802f802c6015200b1808b802c6141200b18631802c60cde00b18045802c600b600b180cd802c6014e00b18370802c6128e00b183ce802c60dba00b18126802c60c6200b18475802c60dce00b18288802c602de00b182a8802c60db600b18369802c603de00b18121802c6195a00b18498802c60d9e00b18354802c6192a00b185b5802c60cbe00b18649802c60cc600b18333802c60cd600b1864c802c6192e00b1847e802c60a6200b182dc802c6116a00b18021802c6011a00b180be802c60b4607c28045c1b84011709470045c1e74011706dd0045c1b64011706d50045c13a4011709090045c07bc0575) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xe100e0c0704039308fd00e4c11f40393072100e4c1b3c039306d300e4c1b5c039306db00e4c24c403930b6b00e4c25dc0393008d00e4c2e3c039301c500e4c2ae4039301df0518407160ea201c584d7807160d6201c580c28071601ca067480e0c230c0383029900e0c0a5c0383020900e0c09340383063100e0c0704038b023900e2c076c038b0ca500e2c08fc189101c1846180706052e01c1814c80706015601c183a880706021a01c180cd80706014e01c183ce807060dba01c1836c807060daa01c183688070611f601c1838f807060d9e01c18369807060dae01c1836d80706126201c185b58070612ee01c18046807060b7601c185e380706135e01c1835880706030a01c18072819d201c3) (ReplayFast.packedGroup 2 0x1ab019b006ac16c401ab00b1006ac01fc01ab016f006ac05d401ab08c3006ac0a5c01ab0299006ac02a401ab0117006ac1a2401ab010d006ac029c01ab00ab006ac1b8401ab0947006ac1e7401ab06dd006ac1b6401ab06d5006ac1b4401ab024d006ac18c401ab00d500d0c0824034301a100e0c1d440383))))
def a8 : List (Nat × Nat) := [(69,0x7e03e41e00c1057028812407102080d8060020), (88,0xff07e03e419c0c1057028812407c038818409a04101c00c005c020), (106,0xff07e03e419c0c105f02b814409203e01c40c204d02080dc060020), (112,0x1da8aa80b603881b80c806102a013c09a04502080dc06002f014808001c004), (165,0x7141fe0f907903241820b70570288124036), (183,0xff07e03e419c0c1057028812407c038818409c04d02080dc060020), (186,0x2000e204f026810407c03801800bc05a020), (189,0x5702000e407103701900a004d01f00dc06002f016804801c004), (192,0x4001820be05c02b413e091), (209,0x76a2aa82d814409204001c40dc06102a013c09a04501f00e006e03001780a404000e), (216,0x15541f80a805102480f8028), (226,0x155022008404001c40dc05e027813408a0300178080022004)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x151814c80546052e015183188054601420151805180546014a015184ca8054615a20151836d8054612260151847f805460dae0151810580546041a01518634805460da60151851480546197e015183678054619860151813f805460d960151847e80546156a0151853b80546012a0151804e80546028a0151842d805460cfa0151843c8054602360151813e80546196e0151809180546127a015184be805460bee015182fc805460d8a01518464805460de2015183c5805460e8e015180148214a0163008b0058c008c016300530058c016c0163019b0058c318c016301f10058c1b84016309470058c1e740163024d0058c230c01630a090058c0a64016302970058c18c4016305630058c1544016308f90058c1c340163020b0058c083401630c690058c0284016301130058c1b5c01630a290058c32fc016304cd0058c1b4c0163027f0058c0ffc01630a770058c1b3c0163008f0058c0514016306cb0058c292c0163085b0058c19f401630bd10058c046c01630adf0058c048c11b1008b80118022e00a6008b802d8022e0336008b84618022e1412008b86318022e01aa008b80f88022e0dc2008b84a38022e0532008b814b8022e0a36008b84778022e0416008b81018022e041a008b86348022e0da6008b865c8022e011600b18288802c60dae00b18058805460142015180518054602260151836d80546180a015180c280546030e00ee806ac093401ab0299006ac18c401ab0243006ac32b401ab06a903d8402c6053200b1814b802c60ac600b18290802c6041a00b183d88327a011706e10045c0a64011702970045c0a2c01170cad0045c1444011708ef0045c1484011700a30045c1b4c011709950045c1b6c0dad005b86318016e03e2005b85db8016e1186005b85048016e0532005b814b8016e0ad2005b85308016e0416005b81018016e041a0c688029c008c00a706e10029c251c00a70c630029c093400a708c30029c282400a702990029c0a5c00a706310029c0a4400a7005f0029c19bc00a700ab0029c02a400a700a70029c016c00a7019b0029c043400a7008b0029c16c400a706890029c02c400a7029b0029c035400a7007f0029c05bc00a701f30029c07b400a7005300a8c045c02a3006100a8c058c02a3020500a8c081c02a3020900a8c1a8c02a306a700a8c022402a301c100a8c1b5c02a306db00a8c1d4c02a3094900a8c254c02a306e500a8c068402a3015100e4c0234039301c9050e405460136015180c18054610ba015183b580546109a0151801e8054602a2074e80e4c18c4039305b700e4c29c40393048f00e4c08e4188101c183698070611e201c18367807060b6e01c1836580706011a01c1855c80706011e01c180c1807060d6201c180728213202c7019b00b1c1b8402c7094700b1c23ac02c703ef00b1c14c402c706db00b1c2bdc02c705b700b1c2dac01190061812a8018600c2016381028058e040e016383518058e0d4e016386168058e04360163810c8058e042e016385c38058e104e016381148058e0cbe016381208058e043a06448030c0d3400c30acf0030c0fbc00c306c50030c1bc40f710053803f8014e0b62005380868014e03360053814c8014e052e005380538014e0152005383378014e052a005381458014e02c6005380b38014e12d60053836d8014e12260053836b8014e11d6005383698014e11e2005381028014e040e005383678014e0b6e005382cc8014e0d46005383658014e011a005380448014e156a005380478014e012a0053804e8014e013e005380a28014e15720053800a8014e0d620053848c8014e01c6005386258014e10de005383b08014e150e005380368014e00a6006080b7c01fc02df068900b7c16c402df08c300b7c0a5c02df029900b7c02a402df00ab00b7c19bc02df06e100b7c251c02df079d00b7c1b7402df024d00b7c282402df063100b7c038402df08eb00b7c0d3402df055b00b7c2b3c02df06e700b7c1b6c02df06e500b7c1b1402df06d300b7c1d4c02df058500b7c1bc402df06cf00b7c1efc02df011700b7c23f402df016f00e0c0684038308fb00e0c076c03830bad00e0c2d9c0383070100e0c19240383064700e0c1fbc038307ed00e0c0a140383070500e0c00f4153901a183df8068613ca01a180bf8308202df095d00b7c1ee402df02cb00b7c060407dd011782dc8045e02ba011780468045e0306084c8070c081401c3020705b340356118600d5814c80356052e00d5814d80356014e00d58055803560cde00d5837080356128e00d583ce803560dba00d5836c803560daa00d5850480356159600d582748035611da00d5839180356040a00d5810380356041200d58369803560d9600d583518035616ce00d58353803560dae00d581388035603e600d580f680356011200d5836d8035607b600d5827280356157200d5857b803560b6e00d583f580356011a00d5804780356028a00d584228035601c6067c8058c1a24016305b10058c066c016308c30058c0a64016302970058c029c016300a90058c02ac0163066f0058c1b840163024d0058c18c4016301170058c02c401ab007f006ac05bc01ab0175006ac035401c301f70070c07cc01c301ed0070c068401c3001b0070c0384038301a300e0c07040393023900e4c31240393028f00e4c08fc03930bb500e4c3294039308a300e4c0f4403930a1d00e4c09ec0393023300e4c023403930baf01bf40706033601c1824780706079a01c182db80706026a01c185b5802320347019b00d1c0fbc0347053100d1c04d4034705b700d1c2dac0119001b800d8068e003a01a383bf81d42034300d500d0c07b4034301f300d0c07dc0343019b00d0c16c4034300b100d0c01fc0343016f00d0c05d4034308c300d0c0a5c0343029900d0c02a40343011700d0c1a24034300a700d0c19bc034306e100d0c09340343063100d0c2bf403430b0100d0c04d40343001f00d0c2dac034301a300d0c0234034301b100d0c16dc0343053100d0c08e403430c4900d0c08fc1949) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xb18504802c618c600b1806a802c603e200b18370802c6128e00b183ce802c60dbe00b18126802c6053200b1814b802c60c6200b18058802f6020e00bd80a8802f6017a00cb84cf8032e134200cb82a58032e0da600cb81058032e041a00cb86348032e145200cb865f8032e098200cb813f8032e07de00cb86618032e14ee00cb804e8032e028a00cb80c18032e10b600cb86048032e186600cb84268032e109e00cb813d8032e02a600cb81428032e12d600cb84138032e0bb600cb82ee8032e048200cb802e8032e004e0710805ec02c4017b0151005ec008c017b0053005ec016c017b0107005ec022c017b019b005ec230c017b0a09005ec318c017b00d5005ec07c4017b06e1005ec0a64017b0297005ec0284017b00a3005ec032c017b020b005ec0834017b020f005ec31a4017b0cbf005ec02f402c706db00b1c1b5c02c706d300b1c1b3c02c70cc300b1c1b2c02c708fd00b1c2ad402c705b900b1c287c02c70be300b1c2ae402c708fb00b1c0764145d00bd8083802f6128e00bd805e8058e030a016380c3803ba02a3002300a8c014c02a3005b00a8c041c02a3008b00a8c066c02a30c6300a8c07c402a306e100a8c230c02a30a0900a8c0a6402a3029700a8c054402c7099f00b1c152c02c7099500b1c082c02c7020d00b1c31a402c70c3700b1c32fc02c704c100b1c060c02c70a7701f74054602ca015180b080546020e015182d8805460336015184618054614120151806a8054603e2) (ReplayFast.packedGroup 0 0x2c6011600b182d8802c6004600b18029802c600b600b180cd802c61186))))
def a9 : List (Nat × Nat) := [(13,0x55402780bc01e004), (41,0x3f01f20f006082b81440920388104060020), (45,0x7e03e41e00c105782480f80600260104060020), (48,0x2000ff07e03e41e40cf06282e014409e04901f009c04802280bc01e004), (69,0x7e03e41e00c105102480e204c02080d8060020), (88,0xfc07c83c019c0c806082881240710260104060020), (106,0x1c507f83e41e40c105b82bc144092), (112,0x3fc1f20f2067832418a0c105f0288124045), (139,0x2000e206e028013408203e01c00c005a020), (208,0x74037682000e2064028013407c03701800bc05200e), (209,0xfc06402e813c07c03881b80c204f026812008a04101f00e0060020), (224,0x65c05d028812008003881b80a004d022810407c03801800bc04000e)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17983a3805e618ae017984bb805e6057e017984c2805e6135e01798560805e601ea017980a3805e60c2e098c80b7c230c02df029700b7c0a6402df00a900b7c02ac02df06e100b7c251c02df079d00b7c1b7402df06d900b7c1b5402df06d100b7c1b3402df007900b7c020402df0cc300b7c2c0402df03d100b7c0f1402df071b00b7c0f9c02df06d300b7c057402df06c500b7c315c02df06d700b7c271402df06db00b7c26541471000383188000e11860003814b8000e14120003814c8000e0156000380548000e014e000381038000e0412000380cd8000e024e000382d88000e021a000383708000e0c6a000380ea8000e0196000381008000e04aa0003833f8000e0006016f836b805be0db6016f84ca805be16d6016f80b7805e6011a0179803c805e60102017980b180f9a02df06e100b7c251c02df08c300b7c0a5c02df029900b7c029c02df025500b7c25dc02df067f00b7c075402df063500b7c1e7402df06dd00b7c1b6402df05b700b7c058c02df071d00b7c2e5c02df0a7100b7c1b3c02df07bb00b7c211402df06cb00b7c2b0402df00db00b7c2dbc02df014700754058e039a0163840c8058e0c12016383388058e0f5e016383068058e03d60163831181df2000705b10001c230c000702990001c0a5c000702090001c18c4000706d30001c1b3c00070cc30001c1b2c00070ab50001c2ae4000701510001c0234000705ab0001c16ec000705b70001c2b7c000709bf0001c23c400070c350001c2dcc00070003047d40546011e015180a280546108a0151807181a12024f010d0093c1b84024f09470093c1e74024f06dd0093c1b64024f06d50093c0cf4024f04390093c23bc024f07250093c0f8c024f06d30093c1b2c024f06d70093c1c5c024f06db0093c1b14024f09950093c1bc4024f07470093c25dc024f00fd0093c12d4024f07790093c0614024f01870093c03ac024f00d70342403f611de00fd8369803f60dae00fd836d803f60f3a00fd836e803f60db200fd836a803f60e4a00fd8365803f60c6a00fd80ea803f6019600fd8100803f60cfe00fd83de803f6017a00fd8422803f6001a09be8067c0434019f019b0067c09fc019f06e10067c251c019f079d0067c1484019f08f90067c1c34019f03ff0067c1b5c019f06d30067c1b3c019f06cb0067c033c01fb04cd007ec29dc01fb0145007ec19f401fb0b6f007ec21ec01fb027d065b4033e06d200cf82338033e0dc200cf84a38033e0f3a00cf83868033e0dae00cf83698033e0d9e00cf83658033e0e2e00cf83628033e0de200cf847c8033e0c6a00cf80ea8033e019600cf81008033e04aa00cf833f8033e05b200cf805e8033e137e00cf80938033e001a0938805ec2dbc017b013904c4402e60dc200b984a3802e60afe00b98584802e60e2600b98293802e60ae600b98202802e60dca00b9807e802e6010200b983a3802e6146e00b98058802e601ea00b98074802e601d600b98066802e6019e00b98487802e60172090c8058c215401630a4104294022e1186008b814c8022e052e008b85db8022e18c6008b80298022e00b6008b80198022e014e008b80548022e0cde008b813a8022e0046008b83708022e128e008b81268022e1412008b83188022e0f2a008b84758022e0aa2008b80868022e0db6008b84ca8022e1262008b8045802c6042200b18355802c6190200b1813d802c6098200b180ae81a1a011708c30045c2edc01170c630045c014c0117005b0045c00cc0117066f0045c008c011706e10045c251c0117079d0045c1b74011706e70045c1b4c011706cf0045c1b2c011702750045c1e540117019b0045c1544011702970045c0a64011700a90045c23ac011706db0045c2654011700a70045c24c401170b6b0045c1d4c01170a090045c156c011706e50045c0354011705110045c16c40117010d0045c07c40117026d0045c0934011706310045c1ec401170cc10045c0fbc01170cc30045c29dc011701a30045c0234011709bb0045c1304011706330045c20fc01170c230045c16ec011702010045c0954011701790045c2c3c137d005b80f88016e049a005b84618016e1412005b814c8016e052e005b83188016e01c2005b865c8016e0cae005b834d8016e042a005b81088016e0d52005b8120833120067008b0019c16c4006700230019c014c0067005b0019c066c006708c30019c282400670c630019c0354006701f10019c1b84006709470019c1e74006706df0019c0934006702990019c0a5c006706310019c02c4006702730019c0814006702030019c081c006702090019c267c006709a10019c28a40067035d0019c116c006705630019c32fc006707b10019c1b4c0067027f0019c041c006703f90019c330c006706cf0019c1b2c006707170019c1b14006706f10019c02f4006709950019c00cc02a30b8500a8c132402a3008d00a8c027402a3014500a8c060c02a3085b00a8c213402a3084f00a8c09ec02a3015300a8c0a1402a3096b00a8c209c02a305db00a8c177402a3024100a8c017402a3002700a8c30240e2100338370800ce128e003383ce800ce118600338139800ce134200338369800ce0d9e00338365800ce05320033814b800ce041200338103800ce0406003382d8800ce141200338318800ce0c6a003380ea800ce040200338065800ce04aa0033833f800ce05a6003380a8800ce011a00338047800ce012a003380a2800ce108a00338429800ce161e0033833e800ce006609be80a8c1b8402a3094700a8c1e7402a308c300a8c09cc02a309a100a8c1b4c02a306cf00a8c1b2c02a3029900a8c0a5c02a3020900a8c080c02a305b100a8c16ac02a305bb00a8c16dc02a303b100a8c26fc02a3053900a8c2dcc02a3000300a8c3154093900cb80ea8032e0d4200cb83c78032e172a00cb80e78032e0cbe00cb80e3819c2017b0107005ec0a64017b0297005ec02b4017b00af005ec30dc017b0747005ec05e4017b0187005ec2154017b0853005ec19f4017b0027005ec171c11b1) (ReplayFast.packedGroup 3 0x17984ca805e60da60179836d81b5a02cb05b100b2c043402cb019b00b2c09fc02cb08c300b2c0a5c02cb029900b2c02a402cb06e100b2c05e402cb06db00b2c1b5c02cb06d300b2c1b3c02cb06cb00b2c23f402cb05b900b2c057402cb0a7700b2c045c02cb008f00b2c026402cb014500b2c058402cb016500c2c226c030b068500c2c21ec030b0ad100c2c1c5c030b027d00c2c1e5c030b06c500c2c32dc030b0bd100c2c1bc4030b0a5504e2405e6021a017980cd805e611860179814c805e6052e01798053805e6015201798055805e60dc2017984a3805e60f3a0179836e805e60db20179836a805e60da2017984ca805e616d60179808b805e6011a0179857e805e60e420179850e805e6171e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3814b8000e0c62000380298000e03e20003806a8000e00b6000380198000e0156000380548000e014e000380458000e040a000381038000e0412000385148000e197e000383d88000e04fe0003805c8000e0336000380868000e019e000380938000e0b62000380018059602de016580b2805e6156a017981e8805e60d960179808b805e60d9e) (ReplayFast.packedGroup 0 0x380118000e0dc2000386318000e049a000385db8000e1186000385048000e0532))))
def a10 : List (Nat × Nat) := [(1,0x1f80f907803041440920388104060020), (45,0x1fe0f9078038019e0c10578288124041), (88,0x1bb0aa811e02f015007c037010007c01c004), (94,0x702357955010006102f014009a030010006402200e), (101,0x3c81dc0e406082f815e0ad051024811c084), (126,0x7022aa04402000f207703901820be05c02d815e0ad051024810808003081780a004d01b00c004000e), (168,0xa082000c2050027813408a030010007c02200e), (177,0x7702f81780bb05802bc15a0a2049023c10803a)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa3001fc1b6c007f0753001fc1c04007f074b001fc1c34007f0b67001fc2a8c007f06a3001fc09c4007f01f7001fc07cc007f01ed001fc02e4007f03e1001fc322c007f07bd001fc2bdc007f0bd3001fc0454007f008d001fc0514127d002380018008e18c6002381268008e176e002384618008e14120023814c8008e052e002383188008e0aca002382358008e0af6002385978008e14c20023827d8008e0416002381018008e041a002381078008e0dc6002382a98008e0dde002380528008e0fb6002383898008e0ea60023836d8008e0dae002383698008e0d9e002383658008e0e2e002383628008e0046003f82d8800fe0d12003f803f800fe00a6003f8200800fe03e6003f8352800fe0302003f85b3800fe16ca003f816d800fe0ae2003f8145800fe020a003f8039800fe1476003f801f8019600aa006580328030e194e00c385cf8030e03760a6a8039c25bc00e700f30039c03dc00e708ad0039c254400e708490039c163c0f15005385db8014e00060053827d8014e1186005385048014e18c6005385308014e00460053803f8014e0d12005382d88014e08d6005382bd8014e0dc6005383778014e0fb6005383898014e0ea60053836d8014e0dae005383698014e0d9e005383658014e0e2e005383628014e05320053814b8014e0416005381018014e0aa6005380508014e11ee005380528014e0c6a005381078014e041a005385978014e0f7200538029801ce00e600c3814d8030e16ce00c383538030e154600c383bb8030e03ee00c380f68030e017200c386458030e05b600c382518030e17ca00c380038030e14f600c385038030e00b200c3806182c8a00e704fb0039c1ee400e707530039c1b6c00e706d70039c1b4c00e705710039c1d3400e700b10039c010400e700570039c019c00e70a530039c329c00e708490039c0b6c00e70269044c4014e176e005380018014e09f6005384618014e052e0053814c8014e0406005382a98014e014a005385048014e165e005383dc8014e18c6005385308014e00460053803f8014e0d12005382d88014e0af6005383718014e0dde005383ed8014e0e26005383a98014e0db60053836b8014e0da6005381068014e0146005384748014e0142005381078014e0416005382358014e049a0053814a8014e0522005381458014e0e96005382b88014e16ce005385518014e0eee005380fb8014e03da0053829f8014e1916005382cc8014e0946005385f28014e00a60073805c801ce05b6007385e4801ce04ee00738061801ce141a00738591801ce052600738034801ce00e600cf84668033e14820062805cc08ac01730745005cc069c10290053803f8014e007e0053802a8014e00ca005383d28014e0be20c7c8011c18d4004702990011c0a5c0047020d0011c080c0047024d0011c18c4004705230011c07bc004702430011c32b40047012b0011c325400470c930011c20dc004707490011c076c004706210011c19ac0ff9000386318000e176e000384618000e05320003814b8000e0046000380018014e124e005385078014e1456005382398014e11ba005382d88014e11aa005383a98014e0db60053836b8014e00a600b9805c8033e014e00cf80868033e018e00cf820e8033e02ba00cf806780346078e00d1848e8034608d200d184948034617ea00d1833a80346022e00d180c38034600f200d1843d8034611e200d1849280e6a019f010d0067c230c019f02990067c0a5c019f00a70067c2374019f08d50067c16c4019f00810067c2f54019f01170067c29dc019f028b0067c24a4019f008f0067c0514019f09350067c11a4019f067d0067c0954019f01ad0067c038c019f0845015a4031e03aa0936805cc318c01730023005cc000c01730bb7005cc249c01730a0f005cc28ac01730473005cc014c017301f1005cc2374017308d5005cc16c401730659005cc230c01730a09005cc0a6401730297005cc11740173091f005cc082c01730203005cc31a4017300a1005cc044c017308f7005cc1074017305b9005cc02e4018f03c70063c2474018f04690063c24a4018f0bf50063c033c018f00790063c0234018f01450063c060c018f085b0063c031c109d00cf84618033e052e00cf814c8033e014200cf846e8033e11aa00cf85fa8033e125200cf832c8033e0ea600cf84888033e120e00cf836d8033e0dae00cf832e8033e0cb600cf830f8033e0c3a00cf84788033e0c6600cf84908033e124a00cf85dc8033e03d200cf812e8033e073600cf837e8033e052600cf80918033e0ef600cf80c38033e115200cf84fd8033e01a20708805cc044c017308c3005cc0a5c01730299005cc028401730081005cc2f5401730a77005cc025401730145005cc060c0173085b005cc19f4017300c7005cc046c0173084f005cc243c0173028b005cc171c01730935005cc095410a50053846e8014e11aa005383a98014e0db60053836b8014e0da6005383678014e0d96005383648014e0d8e0053832c8014e1186005384888014e120e005382d88014e060e0053823d8014e04c20053832e8014e0c0a005382fe8014e05320053814b8014e084a005385fb8014e122a00538029802e604ea00b98055802e6021a00b98401802e6022e00b9820e802e60c6a00b98577802e6193a00b98444802e6056a00b98208802e617ca00b98129802e60f1a00b98045802e6078e00b98492802e6088600b982db802e6011a00b9804d802e6030600b985c6802e610d600b984f8802e6167200b9800981cea01170b9d0045c29ec0117005503584014e0cb2005384618014e11ba0053846a8014e0ea6005384888014e120e005382128014e122a0053836d8014e0dae005383698014e17ee0053832e8014e0cb60053848f8014e0226005380198014e083a005382dc8014e011a005380c18014e109a005384fd8014e02a607088019c247c0067045d0019c2374006708d50019c1d4c006706db0019c1b5c006706d30019c1cfc00670c9d0019c0ad4006704110019c2f941619) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x53836b8014e0db60053814b8014e0532005380018014e0a2e005381018014e0a1a005380528014e0142005382948014e0dc6005383778014e0fb6005381078014e041a005381058014e09b60053801f8014e0b7a005380118014e0332005380298033e07c200cf80618033e15ee00cf814d8033e16ce00cf83538033e154600cf83518033e03ee00cf80f68033e017200cf86458033e0f7a00cf85e98033e022a00cf80468033e028a093e8061c23bc018706d30061c1b5c018706db0061c14a4018701990061c147c018701350061c040401870bef0061c04fc018701430061c051c14650065831a80196049a0065814c801960c62006580f7801960486006586568019605760065835480196192a00658649801960cbe006580ed801960c4200658331801960cd607fc8029c27f400a706dd0029c1b6400a708c30029c282400a702710029c03c400a70bf10029c1b4c00a706d70029c1bdc00a700530032c136c00cb008301f04014e05320053814b8014e041a0053831a8014e049a005383188014e0486005386568014e192a005386498014e0cbe005383a48014e03b6005383108014e0cd607fc801fc16f4007f0023001fc0664007f0003001fc27f4007f0c63001fc230c007f0a09001fc0a64007f0297001fc0a2c007f0cad001fc136c007f0529001fc145c007f08ef001fc1b8c007f020b001fc080c007f020d001fc083c007f06d3001fc1bbc007f050d001fc1b5c007f07db001fc0284007f) (ReplayFast.packedGroup 0 0x5384618014e1412005386318014e00ca005384778014e0da6))))
def a11 : List (Nat × Nat) := [(1,0xfc07c83c01820920388104060020), (17,0xfc07c83c01820ae05102480c004c02080f0060020), (25,0x7e03c01820b605702b414608003e01c40dc04c), (31,0x3f01f20f006082b815a0a204901f40de04c02080d8060020), (41,0x3f01f20f006082b815a0a204f02480fa04c02080d8060020), (50,0xe283fc1f20f2078030416e0ae0568288124036), (57,0x155029e06e027812407c0300178080022004), (69,0x2c00248120071037013406e03001780a404001f0090044018004), (92,0xcf06682c015a0a20500248122084), (97,0xe040f006a033816c07d03801b80c20540248114082036017808003e004), (99,0x1f80f006082bc15a0a3)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2c9009bc124c026f0015053d4049e0136012784fe8049e0dba0127836c8049e0daa012783688049e05320127814b8049e014a012785288049e14f60127815c8049e022a00068091c230c024702990091c0a5c0247020d0091c082c024705bd0091c0664024705b10091c01940247008d0091c0514024700f90091c026c024706890091c18d4024700530091c033c024704e70091c007c024708490091c29ec024702690091c124c02470c990091c076c024706210091c08ec11ad00cf80cc8033e026a00cf86188033e020200cf83cc8033e01c600cf805d8033e003e00e88056c16f4015b00230056c0664015b003f0056c16c4015b00030056c0194015b008d0056c0644015b009d0056c0254015b06890056c318c015b08c30056c2824015b02990056c0a5c015b028b0056c033c015b02730056c0814015b02030056c081c015b02090056c267c015b09a90056c2bfc015b056b0056c13bc015b07530056c1b8c015b06ef0056c1f6c015b00210056c157c015b00e10056c1a8c015b01ed0056c0224015b05370056c0b44015b05990056c0054015b0c770056c2464015b00290056c02b4024708750091c17bc0f3d0029857b800a616560029801382152004308c30010c09cc0043099f0010c1d4c004302990010c0a5c004302030010c04d4004300210014c05b40053016b0014c2c3c005308550014c214c0053079f0014c0e2c0053025b0014c0094005300af0014c2b9c0053078b0014c00a4075d00cf81458033e0b7a00cf80118033e033200cf801f8033e0b6200cf80018033e00ca00cf80468033e011e00cf86318033e118600cf85048033e053200cf814b8033e019e0123814d8048e0246012784d48049e07b20127859a8049e07ea012780528049e0416012781068049e041e012783518049e16ce012785518049e03ee012780f68049e0172012786458049e0556012781e58049e022a0bc88091c16f4024700230091c06640247003f0091c16c40247008d0091c0514024700950091c000c024708c30091c2824024702990091c0a5c024701230093c2bfc024f08ff0093c15ac024f04ef0093c151c024f06e30093c0284024f00a50093c1bbc024f07b90093c1f6c024f0af70093c1dec024f08550093c0484024f002705954048e11860123814c8048e052e0123814d8048e0516012382de8048e0046012380cc8048e007e012382d88048e011a0123804e8048e01360123804b8048e011e012383448048e0006012386318048e052a012385048048e0522012381058048e041a012381078048e0d46012385b38048e1546012380fb8048e03da0123805c8048e1916012380828048e0246012784638049e0aae012782978049e0592012782498049e0b320127800a8049e0072012783d28049e18ee012785f38049e0be20127839c8217a024705bd0091c0664024705b10091c02340247009d0091c026c024700970091c1a24024709fd0091c1b74024706d90091c1b54024706d10091c230c024702990091c0a5c024700a30091c029402470a510091c048c024f011500034048e0572012381638048e0f4a012382f8831f2000f01450003c023c000f08ad0003c211c000f02530003c0324000f00070091c0014024708590091c1c7c0247027d0091c04a41801010584fe804160dba0105836c804160daa0105814c80416052e010585938041609ce010581618041609020105805280416022a010583f580416000e08468067c230c019f0a090067c0a64019f02970067c014c019f00d10067c039c019f020d00674039e053200e7814b8039e135200e781ec8039e014600e780b68039e02d609f88068c23fc01a3056b0068c13bc01a305470068c1d4c01a306e30068c05b401a3016b0068c028c01a306ef03cf4033e026a00cf82de8033e033200cf82d88033e00ca00cf80468033e012e00cf804a8033e118600cf814b8033e019e00d1813b80346020200d185828034601ce00d1827380346059200d185878034602da00d180b580346034e00d181c380346165200d1844b803460bae00d182e880346163e04928067c230c019f02990067c0a5c019f020b0067c0664019f05bd0067c16c4019f00650067c0234019f01450067c04d4019f0c310067c0a2c019f00950067c023c019f06890067c18d4019f0a090067c18c4019f067d0067c09f4019f01290067c0344019f00a30067c033c020b0b650082c07e4020b00e30082c0084020b016d0082c05ac020b08530082c279c020b025d0082c06a40f0900e380cc8038e157e00e383ed8322201a304e70068c0ea401a300210068c06a401a30a590068c2c3c070d00cf809a8033e0cfa00cf80948033e04fa00cf842d8033e041600cf86188033e13fa00cf836e8033e0db200cf836a8033e014600cf843c8033e17e600cf80648033e196e00cf83808033e0d9600cf83918033e0e9600cf80108033e02da00cf80b58033e10a600cf84238033e13ce00cf812e8033e11260adc8032c020400cb007f01ec4014e0b62005380cc8014e0b7a005384fe8014e11860053814c8014e052e005382a68014e09ee005382af8014e11f2005383868014e0aea005381fe8014e01420053803f8014e04160053836b8014e0dc6005380468014e0da6005383778014e0122005380a28014e0d9e005383ed8014e0d960053857b8014e17d2005383bd8014e11a2005380d38014e04fa005380948014e026e005380628014e116e0c00801fc16f4007f0023001fc0664007f0003001fc27f4007f06dd001fc1b64007f06d5001fc318c007f024d001fc230c007f0a09001fc0a64007f0297001fc18c4007f003f0029c019400a705290029c145c00a704330029c23bc00a703370029c1c9400a706e30029c082c00a702030029c083400a706d30029c1b2c00a706ef0029c143400a706d70029c1c5c00a707db0029c028400a700a50029c1b6c00a706c50029c1bc400a700530067c07cc019f01810067c2d9c019f07bd0067c147c019f01150067c2fbc019f01390067c051c1475) (ReplayFast.packedGroup 4 0x5380568014e0b7a005380118014e03320053801f8014e0b62005380018014e00ca005380468014e13fa0053836e8014e0db20053836a8014e0da2005386318014e1186005385048014e05320053814b8014e020a005384d48014e07b2005382038014e156a0053859a8014e07ea005380528014e0dc6005383658014e0416005381068014e041e005383778014e0d9e005383ed8014e0da60053836b8014e0db6005380298048e0536012383538048e0d46012385b38048e1546012380fb8048e03da0123805c8048e1916012381558048e022a012384ae8001a00a708c30029c0a5c00a702990029c028400a705bd0029c066400a705b10029c019400a7008d0029c051400a700f90029c014c01df01010077404160b7a010580118041603320105801f804160b62010580018041600ca0105804680416028a0105804a804161186010585048041605320105814b80416020a0123857f8048e11fe012382b58048e09de012382a38048e0dc6012380508048e014a012383778048e0f72012383ed8048e00520123857b8048e0242077a8082c02b4020b05bd0082c008c020b01990082c00fc020b05b10082c000c020b00650082c0234020b009b0082c023c020b0c630082c230c020b0a090082c0a64020b02970082c082c020b020d0082c083c020b01230082c0a6c020b06a70082c1a8c020b0b670082c2a8c020b01f70082c07b4020b00b90082c322c020b01050093c049c026f))
def a12 : List (Nat × Nat) := [(3,0x17e82820c1054028810007d0308140092045018008002200e), (16,0x7402aa04781e00c906081c00de061027813008203e01b80bc04001f), (20,0x1c08d5e11e07803300e006102d015009803e01b808003e00e), (31,0x1f80f9078030415c0ad05102480fa04c02080d8060020), (41,0x3f01f20f0064030415c0ad051027812407d0260104060020), (50,0x3c015c09e038010407e037), (86,0x3f01f20f006082b815a0a204f02480fa06f0260104060020), (103,0x1600a703c01a80ce06402d815c0a204f01f40e006e030813c09204502080c004001f), (104,0x3c81e00cc064031415c070037813c098045), (113,0xf006a032016c0ae05102780fa07003081500a004502080c005c020), (115,0xe283c81e00ae0510278124070037813c09801e), (119,0x702357858029c0ce04001b80c2054027812408a020)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x165805f8059601060165808080596053201658052805960142016582de805960006016580b2805be05be016f82d1805be011a016f804a805be0136016f807c828ca02cb08c300b2c0a5c02cb029900b2c028402cb020d00b2c082c02cb019900b2c000c02cb0c6300b2c093402cb0bb700b2c282402cb063100b2c20cc02cb012300b2c090c02cb0cad00b2c31c402cb0c9500b2c1cf402cb065f00b2c198c02cb066900b2c19ac02cb0c9700b2c0b1c02cb02bd00b2c010c02cb0b5b00b2c212402cb025300b2c050c02cb082d00b2c09f40ef500bf8080802fe01e600bf842d802fe027200bf80a3802fe108e00bf805f803a201e700c90079c02ec01e708470079c03cc01d10123860c812ca021301010084c0a5c021302990084c028c0213003f0084c0294021300a10084c083c0213020d0084c082c021309fd0084c1b74021306d90084c1b540213024d0084c18c402130b270084c2afc021308ed0084c136c021303d90084c1f6c021306d30084c07bc021302430084c32b4021301350084c1d1c021306d70084c3254021306db0084c197c021307530084c2fbc021302870084c051c0213079f0084c02d401d1005384618014e1412005386318014e00060053814b8014e0532005380518014e007e005380528014e041a005381058014e13fa005381268014e0c620053827b8014e0e1a0053828f8014e07fa005381b28014e08c60053836b8014e03de005381218014e195a005386388014e0106005383698014e192a0053813f8014e0e7a005383678014e0cbe005383658014e0cd60053838b8014e192e005383628014e0a76005383788014e138e005383dc8014e10920053804d8014e00ae005380a18014e011a005385408014e0ef6005382da8014e04fa0cb6801fc0a2c007f0cad001fc136c007f0529001fc23bc007f051f001fc05b4007f016b001fc1b8c007f06d3001fc1bbc007f06d7001fc1e7c007f0753036d4001e0b7a000780118001e0332000780018001e13fa0007836e8001e0db2000786318001e049a000784618001e14120007814c8001e052e000783188001e007e000782d88001e00a6000780f98001e03020007800380426040a0109810180426040e010980788042601c2010983528042616ca0109857f8042609de010981688042611ca01098046804260516010980848048e0032012380478048e0136012384238048e108a0123842e8048e1092012382c782722000f06310003c0934000f01f30003c0604000f05b10003c0664000f05bd0003c27f4000f08c30003c2824000f02990003c0a5c000f00070091c151c024709a10091c23ac024708c70091c0d2c024704e70091c0b24024700ad0091c0574024706d30091c1c340247007f0091c2c14024700190091c0a2c024706cf0091c0234024706cb0091c023c0247009b0091c1c5c024708450091c25340247085d0091c2124024706c50091c163c0247003b0091c1bc40f15000783188001e049a000780f98001e03020007812f8001e0b62000780cc8001e0b7a000784fe8001e0dba0007836c8001e0daa000783688001e1186000785048001e05320007814b8001e014a000780918001e02ba0007857f8001e11fe0007837b8001e0ad6000782778001e05a2000784ae8001e0dae000783718001e00fe000783f48001e0da6000783778001e011a000783678001e0fb6000780488001e028a00078003805960d960165860880596137a0b9e80aec082c02bb020d05b34048e11860123814b8048e0532012380528048e0c62012381268048e03e6012380c08048e0b62012380cc8048e0b7a012384fe8048e1412012380828048e0246015d857f8057609de015d81688057611ca015d803f805760fd2015d80468057600e6015d8047828ea024708c30091c0a5c024702990091c0294024700a10091c18c40247024d0091c07cc024701810091c097c024705b10091c0664024705bd0091c27f4024706dd0091c1b64024706d50091c1b44024706cd0091c28240247020b0091c08340247020f0091c02b40247012300aec040402bb012700aec01fc02bb008d00aec026c02bb076300aec1c6402bb06c700aec04dc02bb085d00aec099402bb003b00aec00e402bb015d00b2c0a7c02cb06f300b2c0ae402cb06b700b2c076c02cb062100b2c29ac02cb019d040340576011e015d800380576108e015d80ed805760c42015d81288201a026f0019009bc006c026f029f03794049e0202012784fe8049e0dba0127836c8049e0daa012785938049e157e012784768049e0586012783ed8049e0da60127836b8049e0db6012785f78049e0272012780a3828ea024708c30091c0a64024702970091c083c0247020b0091c0284024705b10091c0664024705bd0091c27f4024706dd0091c1b64024706d50091c1b44024706cd0091c2824024706310091c13dc024708f90091c15d4024702d70091c01fc024706e30091c04540247008d0091c1bbc024700930091c0244024701450091c0644024707db0091c2fa402470c110091c307c0247038f0091c2704024703b30091c2e7c024706170091c2f340247095b05374041613fa0105814580416015a0105806882392015b01f30056c082c015b020d0056c1a9416c90053801f8014e0b62005382de8014e0046005380cc8014e0006005384fe8014e18c6005384618014e14120053814c8014e052e005380328014e011a0053804a8014e012e0053804d8014e013a005380568014e00a60105813980416040a0105810180416040e010581048041613420105846380416135201058277804160da601058367804160d960105838b804160d8a010580828048e0abe012383538048e0d46012380448048e05a20123800a8048e14f60123842e8048e0936012381328048e04720abc8082c27f4020b08c30082c09cc020b09a10082c1b4c020b02990082c0a5c020b02030082c13bc020b02090082c1a24020b05b10082c04d4020b001f0082c329c020b0b0f0082c076c020b06210082c263c0715) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x135009fc020c027f0101009fc230c027f0a09009fc318c027f0003009fc0a5c027f0299009fc028c027f003f009fc0294027f00a1009fc0834027f020b009fc0664027f05bd009fc0934027f0bb7009fc18c4027f0243009fc32b4027f0c71009fc3254027f0c93009fc1cf4027f065f009fc077c027f0287009fc19ac027f0a31009fc325c027f0179009fc04fc030b014300c2c051c030b019300c2c27b414650179800f805e6026a01798080805e613fa0179836e805e60db20179836a805e60da201798366805e60f32017983bd805e6017601798094805e601d2017984f3805e61662017981d3805e601ee0a9e80b7c2f4c02df0b59050d4059611860165814b8059603320165809a80596003e) (ReplayFast.packedGroup 2 0x61c230c01870a090061c318c018700030061c16f4018700230061c0664018700070061c014c018701090061c0a5c018702990061c028c0187003f0061c0294018700a10061c082c018700c3009fc07bc027f013f00b24030e0a5200c38061805e60dc60179837781f6a027f))))
def a13 : List (Nat × Nat) := [(3,0xfc07c83c01820ae056828812407d0260104060020), (31,0x1c507f83e41e40f0067030415c09203801bc0c8036), (41,0x7e03e41e00ce066830415c0ac0510278124080030813809204101e00d8060020), (86,0x3fc1f20f2077033418a0c1051027c124045), (95,0x6702000dc06102f013c092045018008002200e), (97,0x3f01f20f006703341900c1057028813c09203e813009204101b00c004001f), (121,0x6701b80bc059028013c092045018008002200e), (130,0x7f83e41e40f0067032018a0c1057028813e09203801bc098045), (132,0x1c507f83e41e40f006703341820ae051027812408003e81c00c204f02480d805c020), (145,0xf2078035016c0ac051027812409004001f40e006102f01500a004902280d8060020), (147,0x3c01a80ce057024812008003e81c00dc06102a013c09204501800b8040004), (155,0x580078024812007002780bc01e004), (174,0x3fc1f20f2067833418a0c105f0288124045), (183,0x2000f006082f816c0ae04881c0082039)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa10067c16c4019f01990067c16f4019f0abf0067c23b4019f01270067c1f6c019f06d30067c06f4019f07ad0067c1b5c019f08090067c1b6c019f0bef0067c0514019f008d0067c01e4019f04e30067c2a5c019f01b70322402de118600b7814b802de053200b78052802de014600b78050802de041600b782d8802de033200b782de802de13fa00b7827b802de11f200b78386802de0aea00b781b2802de08c600b78265802de00fe00b7837c802de0dae00b78371802de011a00b78369802de0dde00b78049802de012e00b7804d802de028a00b780c8802de0d9e00b783ed802de155200b78365802de04aa00b7838b802de0d8a00b78378802de12ba00b7816b802de037a00b78404802de016e00cf860e8033e183e00cf81d98033e036600cf80da8033e0a7600cf837f8033e03120b74805bc09dc016f00c5005bc295c016f0ae5024f4014e13fa0053814c8014e052e0053805b8014e15fe0053847f8014e0ad6005382778014e0a8e0053828b8014e0dc6005380508014e014a005380958014e0dde005384728014e0fb60053800d8014e12620052805bc07cc016f09fd005bc1b74016f06d9005bc1b54016f020b005bc0834016f020f005bc02b4016f015d005bc1a94016f028b005bc31c4016f04db005bc14a4016f0433005bc23bc016f0337005bc1c94016f050d005bc147c016f06e3005bc1b4c016f06cb005bc0284016f00a5005bc0404016f06ef005bc1b5c016f0717005bc1f6c016f06db005bc1b14016f0931005bc3074016f06f1005bc051c016f0751005bc03a4016f00eb005bc02cc016f00b70067c2364019f00d303c54002e0b7a000b80118002e0332000b80018002e18c6000b84618002e1412000b814c8002e052e000b80058033e15fe00cf81fa8033e11fe00cf82b58033e09de00cf82a38033e010600cf83718033e014200cf80528033e0dde00cf83dc8033e0fb600cf857b8033e00a600cf82d88033e011a00cf804a8033e028a00cf80148033e0242077a8029c15ac00a706e30029c1bbc00a707db0029c161400a702970029c0a6400a700a30029c028400a708ff0029c1d4c00a709fd0029c093400a706310029c145c00a701ef0029c090c00a70cad0029c04ac00a706a90029c325400a7028b0029c239400a707010029c1c1400a701010029c02d400a70c1d0029c051c01d1000b80038002e0b7a000b80118002e0332000b80018002e18c6000b81268002e176e000b84618002e1412000b814c8002e052e000b83188002e0416000b81068002e041e000b80298002e0b62000b83448002e00ca000b80468002e011e000b80a28002e019e000b814d8002e0d46000b80ae8002e0d4e000b85518002e03ea000b80f68002e1422000b813b8002e0442000b81118002e043e000b81128002e0456000b86048002e182e000b80718002e142a000b81498002e0496000b85ba8002e142e000b82978002e074e000b81f28002e058e000b80528002e14a2000b8005822b2019f05bd0067c0664019f00650067c16c4019f008d0067c0644019f01450067c0254019f08c30067c0a64019f02970067c082c019f024d0067c2824019f06310067c033c01cf099f0073c0fac01cf05570073c139c01cf054d0073c04d401cf001f0073c1b8c01cf0c310073c2c3c01cf08550073c214c01cf06ef0073c0e1c01cf00270073c1f6c01cf06df0073c236401cf07110073c048401cf05cb0073c090401cf02310073c218401cf028d04144033e0b7a00cf80cc8033e00ca00cf82d88033e011a00cf80a28033e01f200cf804d8033e012a00cf80488033e011e00cf83448033e118600cf814c8033e052e00cf81078033e041600cf80508033e014600cf80528033e018600cf80808033e182e00cf80718033e019e00e782038039e166a00e7817d8039e01ce010983a882aa2019f08c30067c0a5c019f02990067c0284019f020b0067c0404019f00e30067c028c019f01990067c04d4019f001f0067c033c021307990084c2fcc0213077b0084c214c0213016d0084c05ac021300c90084c09f4021301290084c09740213079f0084c211c021309e70084c224c15b900c3847c8030e0aea00c381fe8030e0df200c383718030e0dde00c383ed8030e15ee00c3860e8030e0ef600c385f48030e018200c380628030e024200c380948030e116e00c3837f8030e076600c385de80e3a00a708c30029c0a6400a702970029c083c00a7020d0029c082c00a700070029c16f400a700230029c066400a700030029c318c00a7024d0029c2edc00a70a090029c014c0187029b0061c04ac018706a30061c0574018706a70061c14a4018708ef0061c1434018703e10061c07d4018706e30061c1b4c018700a10061c2844018706ef0061c1b5c018702770061c08ac018707db0061c1b6c01870af700914014e11860053814c8014e052e005381068014e0416005380038014e0b7a005380118014e0332005380018014e13fa005386318014e049a005385048014e0c62005380298030e134200c382868030e07d600c382738030e097e00c382a68030e0da600c380f78030e048600c386568030e18e200c386588030e026a00c3800f8030e0d9e00c3864a8030e051600c3839e8030e0d9600c3832f8030e0cd600c3864b8030e0a5e00c380218030e109200c3804d8030e00ae00c380468030e10a600c385408030e0b6a00c3812e8030e075200c3865b8030e070e00c3811381d6200a708c30029c0a6400a702970029c083c00a7020d0029c082c00a700070029c16f400a700230029c066400a700030029c318c00a7024d0029c282400a706310029c028400a700a30029c029400a7003f0029c014c018701010061c0424018700c3009fc101c027f0ab5009fc0f84027f0b35009fc1b8c027f06cb009fc07bc027f0243009fc32b4027f0c71009fc1d44027f06ef009fc1b3c027f0c95009fc09fc027f07db009fc1b4c027f065f009fc1b5c027f0287009fc1b6c027f09f9009fc2fbc027f00b5009fc051c01d1) (ReplayFast.packedGroup 3 0x109831b80426037201098456804260402010980ef80b7a01cf05cf0073c011c01cf004d0073c0c5c12fd00e380808038e10b600e3805d803a201a709fd0069c1b7401a706d90069c1b5401a706d10069c1b3401a707630069c1c6401a706c70069c040401a702550069c006c01a701370069c06f401a7080b0069c096c01a700d30071c1b4c01c706d70071c1b6c01c70bef0071c1f6c01c706ef0071c2f5c01c70ac30071c1b8c01c701df0071c28c413d900d383b18034e13fa00d3836e8034e0db200d3836a8034e0da200d383668034e0d9e00d383658034e0e2e00d383628034e0de200d386538034e0b2600d385ac8034e10ee0b328067c0404019f08c30067c0a5c019f02990067c0294019f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x398052800e6016e00398067800e600fe00398046800e6011e00398048800e6012e0039804d800e6013a0039807c800e6028a003980c8800e601a600398424800e610ba0039801d800e6007a0039801c8013e01c6004f80968013e17ea004f80988013e01ce004f83cf8013e0dde004f85618013e0dc6004f84f68013e09a6004f84cd8013e009e) (ReplayFast.packedGroup 1 0xe611860039814c800e6052e00398107800e6041600398344800e60b62003980cc800e60b7a00398050800e60146))))
def a14 : List (Nat × Nat) := [(5,0x1f80f907803201820ae051027812407d0260104060020), (28,0x8003c81e00e006f033819a0c105f02e015c0ac051027c12407d03801b80c204902080dc060020), (41,0x38a0ff07c83c81e00c806082b814409f04902000fa070030813006c020), (97,0x5802300f2078035019c0cd060827810007d03801840a804e024811406e020), (113,0xb0053819c08003701840bc04f024811404000e)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1984d78006604720c3a8005c230c001702990005c0a5c001700a70005c02a4001700ab0005c19bc001705bd0005c27f4001706dd0005c1b64001706d50005c093400170a090005c002c00330125000cc066400330019000fc07cc003f001f0010c08240043014b0010c03c4004300e10010c14a4004304330010c23bc004303370010c1c940043003f0010c147c004306e30010c1b4c004306cb0010c03ec004306ef0010c1b5c004307170010c1f6c004306db0010c1b14004309310010c1bc40043067d0010c0514004301390010c051c0043008d0010c26bc0043016f03de4007e0032001f80f98007e0332001f80928007e1186001f814c8007e052e001f80538007e0152001f80558007e0cde001f84fe8007e0dba001f81268007e1412001f83188007e11d6001f83738007e0aae001f81a58007e0896001f82738007e0a1a001f836d8007e0da6001f83718007e0486001f86568007e0256001f86588007e0ea6001f83678007e0dde001f83548007e192a001f86498007e0516001f82a68007e0e02001f83658007e0b0a001f83ed8007e106e001f83828007e01f6001f84988007e0e2e001f83338007e0cd6001f833e8007e0d8a001f864b8007e027a001f80a18007e0de2001f84788007e009e0a9e800cc066400330125000cc230c00330299000cc0a5c003300a7000cc02ac003305bd000cc27f4003306dd000cc1b64003306d5000cc282400330019000fc0814003f0207000fc0824003f014b000fc136c003f0529000fc10cc003f08ef000fc0cdc003f0725000fc0f84003f06e3000fc1b4c003f06cb000fc020c003f06ef000fc1b5c003f0717000fc1f6c003f06db000fc1b14003f0af7000fc1bc4003f07b9000fc007c0043029b0010c1a8c004306a70010c0224004307bd0010c043c004309390010c19f4004300e50010c0514004301930010c1da4004305a700464007e11de001f83698007e0dae001f836d8007e1186001f814c8007e052e001f80538007e1412001f82948007e0dc6001f83778007e0fb6001f857b8007e09b6001f80418007e0332001f80928007e0152001f82de8007e007e001f828f8007e01f6001f84368007e028a001f80a38007e0326001f80468007e01d6001f82d38007e01b20768800cc230c00330297000cc0a64003300a9000cc19bc0033024d000cc282400330631000cc23ac00330557000cc139c0033050d000cc0fac003306db000cc1b8c003301ef000cc090c00330cad000cc04ac00330cb1000cc1d4c003306ef000cc1aa400330c95000cc0a2c0033054d000cc161400330701000cc03ec0033086d000cc04d40033001f000cc1c1400330143000cc051c0033085d000cc179401d1000b82a98002e029605228003c16f4000f00030003c27f4000f0c630003c0934000f08c30003c2824000f02990003c0a5c000f06310003c008c000f01990003c001c0017000b000cc09cc00330205000cc080c00330207000cc08240033099f000cc2684003308c7000cc2bfc0033056b000cc13bc003304c7000cc1d4c003306d3000cc1b8c003306cf000cc1bbc003306cb000cc1c5c003306c5000cc00e4003305b1000cc1a2400330021000cc01fc0033008d000cc07cc003306a5000cc024c00330097000cc026c0033009d000cc038400330b65000cc23940033028b000cc329c003300190017c2124005f085d0017c0114005f00470017c00ec005f003d0017c1e2c005f00af03cf400660032002f800d800be05a2002f8439800be03be002f851880eba004308c30010c2824004300390010c16c4004302730010c231c004309fd0010c2684004306d30010c1b3c004306cb0010c1c5c004306c50010c0a64004302970010c080c004304ef0010c15ac004303590010c2bfc004302090010c081c004302050010c0664004305bd0010c26a400430bf10010c0234004300950010c025c004300990010c026c0043009d0010c027c004301910010c0084005f055f0017c0384005f06a30017c1a9c005f01ed0017c0224005f05370017c0b44005f05990017c010c005f0b550017c01bc005f00150017c22c4005f0aed0017c212c005f002f0549400860d12002182d8800861186002185048008605320021814b800860406002182b5800860dc6002183778008613fa00218139800861342002183698008609de002181048008600420053809a8014e003e005386538014e10ba005385878014e10aa005381328014e07160053812d82baa00730299001cc0a5c00730203001cc052c0a2d000b80038002e0b7a000b80118002e0332000b80018002e18c6000b81268002e176e000b84618002e1412000b814c8002e052e000b83188002e00160039812f800e603e600398029800e60b620039801c802de15fe00b781ac802de0ad600b78277802de0a8e00b78263802de00fe00b78051802de014a00b78046802de013600b7807c802de028a00b7805b8033e046a00cf80678034e051600d383538034e155200d3810a8034e042200d383558034e0d5200d3812a8034e12ba00d381208034e05a200d3840f8034e037a0aa48067c2044019f080f0067c0904019f023f0067c0a4c019f00cf0069c091401a702470069c197c01a7021103224033e16ea0536805bc15ac016f06e3005bc1bbc016f07db005bc151c016f00a1005bc23fc016f09fd005bc0414016f00ef0472400e6118600398504800e6033200398029800e60d12003982d8800e603e6003982de800e613fa00398126800e605320039814b800e60c6200398105800e6041e00398056800e602ba00398352800e605160039801c802de134200b78463802de069600b78273802de097e00b782a6802de0da600b7803f802de0d9e00b78046802de0d9600b78049802de012e00b7804d802de013a00b7838b802de0d8a00b78378802de194e00b78027802de109200b7842e802de008a00b78023802de007600b7801e802de0f1600b7805782ca2009f00190027c006c009f02c90027c21cc009f01df0027c28c40751) (ReplayFast.packedGroup 3 0x23812d8008e0046002f85cd800be0cc2002f830582202004707db0011c1c4c004707530011c1b6c004706d70011c1b4c004704fb0011c128c00470be50011c2d7c00470ae90011c0174004700470011c176c12190021820080086052e0021814c8008601560021827d8008600360021836d800860dae00218369800860d9e00218365800860cde002182a9800860c62002180c08008605b60021807f80086003e0021842e8008600aa002184db8008612e2002184de80086173e04a2800fc0994003f09cb000fc08e415790019800d800660ea60019836d800660dae00198369800660d9e001983a68006601620019801b8006600820019802b8006600ce0019807a8006614f600198653800661552))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8e9000cc029c00330205000cc23dc00330209000cc13ec00330b2f000cc0db4003300ab000cc09d40033024d000cc1d2c0033001b000cc0064004304010010c07cc004306a50010c2d94004300210011c133c0047015f0011c2aa4004700550011c01640047006b0011c008c005f02db0017c03fc005f000f04b64008e037a002383d68008e1016) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x7db000cc1c4c00330753000cc1b6c003306d7000cc1b4c003306cf000cc1b2c00330717000cc1b1400330297000cc0a64003300a9000cc19bc00330553000cc081c0033) (ReplayFast.packedGroup 0 0x33046b000cc15ec003306e3000cc1bbc0033))))))
def a15 : List (Nat × Nat) := [(3,0x7e03e41e00c1057028812407d0260104060020), (5,0x3fc1f20f0070030415c0a204901f40e004d02080d8060020), (12,0x38a0ff07c83c81e00e006082d815c0a204901f40e0060027813407c03c01c00dc060020), (15,0x31a03e41920c105702b406e027)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x90006c07cc001b06a50006c0384001b00f10006c2d94001b008d0006c0a2c001b009b0006c0274001b01450006c0644001b07c90006c1b8c001b06ef0006c1614001b07db0006c0034003b0763000ec0094003b00fb000ec19f4003b0859000ec21bc003b012d000ec2fd4003b027b000ec1c04003b0b87000ec1c14003b003d000ec2584003b085d000ec21ac003b001d039a400960136002583b1800960332002582de80096024a002580c8800960f920025846180096052e0025814c800960152002580558009613fa00258318800960e1a002581b2800960dae00258369800960d9e00258365800960e2e00258362800960de2002580128009e15520027842e8009e003e04ca8012c27f4004b070d0012c1b5c004b06d30012c1b3c004b01910012c0274004b01990012c1a24004b05b10012c230c004b02970012c0a64004b00ab0012c0954004b095d0012c0b5c004b01810012c06f4004b08fd0012c202c004b0a7f0012c2294004b025b0012c1634004b05a10012c018c004b058b03c54003611da000d827b800360da6000d807d800360dae000d833e80036126206da8004c230c001302990004c0a5c001306310004c28240013024d0004c0084001302090004c081c001302050004c0664001301250004c16c4001300a70004c02ac0013066f0004c16f4001302910004c01940013008d0004c023c001300950004c0514001301910004c1f24001306e30004c1bbc001307db0004c009c001300310004c00bc001300e10004c1a8c001306a70004c07b4001300890004c0024001b00250006c0aac001b010f0006c2574001b095f0006c2114001b09890006c211c001b027b0006c00340073037b001cc0944007307f701c84009613220025809280096003200258528800960db60025836b800960da600258478800960d9e0025848c800960d960025855c80096021e002584af80096131200258437800960e6608648004c230c00130a090004c0664001305bd0004c0494001305b10004c01940013008d0004c0644001307c90004c1b8c001306ef0004c05140013009d0004c0264001300950004c023c001306890004c0a64001302970004c029c001300ab0004c27f4001306dd0004c1b64001306d50004c1b44001306cd0004c262c00130a510004c00e4001306db0004c1b5c001306d30004c23c4001306cf0004c2464001306cb0004c2ae40013010f0004c25d4001308450004c19f40013086f0004c23f4001300090012c2f54004b001f0012c25ec004b09610012c2cec004b0025039a400e60fb6003983a9800e612960039857b800e612f60039833e800e60e3200398087800e60d8e06f28018c03ec006306850018c19f400630ab50018c24c4006306cb0018c1b6c006306cf0018c1b5c0da5002f84fe800be11f2002f8386800be07fa002f81b2800be08c6002f836b800be0032002f8369800be0de2002f8367800be0d8a002f836581c5a004f01990013c0494004f08ed0013c0f64004f06d30013c21b4004f06d70013c13dc004f06db0013c1a8c004f06a70013c2bdc004f00890013c19f4004f010f016140086033200218092800860d12002182d88008611860021814c80086052e0021805380086015200218055800860cde002182de8008613fa0021836e8008611d600218373800860aae002181a580086089600218273800860db600218369800860dc60021803f800860ea600218367800860dde00218046800860d96002183ed80086012a0021804d80086013a002180a28008603220021838b800860d8a002183788008600320021855a8008603e6002180108009e004e002f8011800be04fe002f811a800be0cfa002f807d81532004f08490013c2174004f003b0013c00f4004f078b0013c01341651002381458008e101e002381498008e104a0023844f8008e02aa0023863b81e7a004301f30010c06440043009d0010c01fc004301990010c1a24004305b10010c230c004302970010c0a64004300ab0010c19bc004302550010c006c0043095d0010c1534004302c90010c08d4004301810010c06f4004304bf0010c202c00430a7f0010c22940043025b0010c1634004305a10010c018c0043058b03c5400660f720019857b8006610aa0019842980066004a00198013800660f160019801882362001f000b0007c1a24001f05b10007c230c001f02990007c0a5c001f00a70007c02a4001f00ab0007c19bc001f05bd0007c0934001f0a090007c18c4001f057b0007c2cbc001f04fb0007c154c001f06e30007c01fc001f02050007c081c001f02090007c1bbc001f08e90007c1614001f07db0007c1c4c001f07530007c1b6c001f06d70007c1b4c001f00190007c15c4001f00e10007c1a8c001f06a70007c07dc001f01f30007c07b4001f00890007c1004001f053f0007c0b6c001f0a510007c003c004300210011c00f4004709cb0011c1c140047023f0624400860b320021803f8008610ba002180358008600ee0021859d80086004a00218520800860f1600218024801ba001f053f0007c1664001f08c30007c2824001f057b0007c1b8c001f06ef0007c1f6c001f07130007c1d4c001f06db0007c1b5c001f06d30007c13ec001f007f0007c19bc001f05530007c0a64001f02970007c029c001f00a90007c02ac001f05bd0007c0084001f04cf0007c271c001f015f0007c003c00470b690011c205c004705e30011c01d40047090d0011c17bc00d90021829f800860b3200218461800861412002182bd800860dc600218377800860fb600218389800860ea60021836d800860dae002183698008609f60021803f800860d12002182d880086003e002180108008e00d60023803b8008e18ee0023859d8008e121a002385208008e0bde002382f881ea2004305990010c13ec0043084b0010c2a14004305f10010c1e2c0043090d0010c093c004300250010c0a0c004305d90010c178400430c770010c2204004300690010c22ac004308c10010c0944004304a30010c188415c5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x981058002606ee0009823b800260db60009836b800260da600098367800260d960009838b800260d8a000983788002609fe0009812680026141200098318800260a56000980f780026048600098656800260316000980958002618e20009864a800260516000982bb8002604fe0009839e800260e0e0009832f8002602020009800d80026016a000983358002601d20009864b8002601ee0009854f8150a000f00030003c27f4000f06dd0003c1b64000f0c630003c0934000f0bb70003c230c000f0a090003c0a64000f02970003c18c4000f05bd0003c001c001300ab0004c02a4001300a70004c002c001305b10004c1a240013000f0004c0494001301990004c0084001302050004c081c0013) (ReplayFast.packedGroup 2 0x360b32000d863b80036148e000d82f7800360be2006c8005c0ddc001705810005c2b24001705770005c040400170a4f0005c03ac0017085d0005c2124001705f30005c1644152500098461800261592000984bc800260ea6000984888002605320009814b800260ada0009810680026120e000984cf80026014a))))
def a16 : List (Nat × Nat) := [(3,0x3f01f20f006082b814409203e8104060020), (4,0x3fc1f80f9078030415c0a204901f00e0061026010406c030), (5,0xe2a14e09703f01e00ce03e01c00c806102f012407c03701800bc01c004), (6,0x39f1c5427413605d02d80de03e01e00ec070037), (12,0x3811abcaa811e030815007c037017808003e004), (17,0xe806ed0be04d82000ff06f02f816c08003e81bc0c805c02680f8070037), (24,0x1c082c00a204f02000c205c02a013c09a020)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17800b800960052002585878009610aa0025842980096133a0025812d80096005a002585738273a002f0aff000bc1d1c002f00170012c21cc004b02d10012c2f44139d0021846180086052e0021814c8008614120021863180086000e002183d880086003a002182de800860012002182d8800860016002180cc80086001e0021804680086028a0021804880086176e0021802d8008603e2002180018008600420025801380096145200258012800be04fe0c308013c1ec4004f001d0013c07c4004f024d0013c18c4004f020b0013c084c004f0b7d0013c2bfc004f03f50013c151c004f01d70013c28bc004f01350013c259c05a10025846180096052e0025814c8009614120025863180096000e002583d880096003a002582de800960012002582d8800960016002580cc80096001e00258046800960322002580a280096012a0025804980096176e0025802d8009603e2002580018009613fa00258126800960c62002585148009604fe002580128009e0a8e002784cf8009e1342002784638009e1352002782ab8009e0696002781078009e18d2002783698009e0dc60027825f8009e0d9e002783778009e0d96002783ed8009e0e2e002783628009e0de20027860d8009e17a20027862b8009e0752002782978009e1692002784cc8245a004b0c630012c001c004b01f10012c230c004b0a090012c28a4004b027f0012c0a5c004b02990012c000c004b0bb70012c016c004b00090012c002c004b01990012c16f4004b05b10012c003c004b008d0012c0244004b01450012c1ec4004b001d0012c0084004b008f0012c0354004b024d0012c18c4004b01010012c1dec004b08790012c216c004b027d0012c0484004b01290012c0324004b011b0012c32dc004b0b2b0012c1b2c004b0c690012c1b3c004b0c170012c1b4c004b06d70012c1b6c004b0bef0012c1f6c004b0bcf0012c280c004b00170539400860abe002182a6800860416002180508030a001f00090007c318c001f00070007c07c4001f00030007c0934001f0bb70007c230c001f0a090007c0a64001f02970007c18c4001f00790007c0204001f000f0010c1a640043069b0010c0854004302110010c1aac004306a90010c14dc004303f50010c0904004306330010c2f14004301bb040f4003e000e000f86318003e1186000f85048003e0532000f814b8003e0f62000f8007800761982001d8102832fa001f08c30007c2824001f00070007c318c001f07b10007c0a5c001f02990007c000c001f0bb70007c016c001f00090007c0204001f000f000ec01e4003b0087000ec002c003b00d5000ec07c4003b09a9000ec0fd4003b0cc3000ec0f94003b0407000ec09cc003b00a1000ec0404003b020b000ec083c003b0c69000ec1b4c003b0c57000ec1b8c003b06d7000ec0aac003b06ef000ec1b6c003b0a03000ec1f6c003b013905f74003e0abe000f81fe8003e0416000f8106832fa00170c630005c07c4001700030005c2edc001708c30005c2824001702990005c0a5c001705650005c29840017020b0005c080c0017020d0634400260b7a000985db8002618c6000980038002600b6000984618002614120009806a8002603e2000980018002605320009814b800260a2e00098477800260a4600098294800260a3e000981058002604060009810680026041e00098634800260da6000980cc800260dc60009851480026197e00098286800260f6200098259800260dae000983778002604fe000981f080026014200098080800260db6000983ed800261832000984688002603b2000985178002618ae000980a28002617a6000982838002600fa008c8003c000c000f0c630003c0934000f0bb70003c230c000f0a090003c0a64000f02970003c18c4000f00070004c2b240013057d0004c11dc001303770004c13fc001309790004c1d4c001306db0004c2444001306d70004c1b4c001306cf0004c1b2c001307170004c1b14001306f10004c00240017066f0005c02ac001700a70005c1564001702070005c241c0017000b0007c16c4001f06890007c01fc001f001d0007c0a6c001f00e10007c07cc001f01ed0007c1024001f00610007c150c001f0bd50007c02c4001f05b70007c015c001f00670007c01c4001f000d0007400761592001d84bc8007609fe001d82bb8007601f6001d85278007617ea001d800d80076001e001d80a18007601ee001d80758007601d2001d80668007601ae001d8487800760b8606788007c2b24001f09790007c1d4c001f06db0007c1b5c001f06d30007c13fc001f03770007c1604001f085d0007c2aa4001f001f026a4002e0296052a8004c000c001300070004c0ddc001304770004c2b24001309790004c1d4c001306db0004c1b5c001306d30004c1b3c001306cb0004c1c5c001306c50004c1bc4001308c30004c2444001304ff0004c2edc0013057d0004c318c0013024d0004c2824001302990004c0a5c001306310004c15b40013099f0004c082c0013020d0004c0284001300a50004c241c001300090005c01fc0017000f0005c1024001701f30005c02b400170b670005c0a2c001705770005c040400170bf50005c006c0017000b000ec050c003b00f7000ec03ac003b00e9000ec02ec003b00b3000ec19e4003b05c504874002e09fe000b82bb8002e0036000b81bb8002e0b02000b8005800761552001d80398007609aa001d80c080b82001f00030007c001c001f04ff0007c318c001f0bb70007c15f4001f00090007c01fc001f06890007c16c4001f08c30007c2b24001f09790007c1d4c001f09110007c0a64001f02970007c15b4001f020d0007c241c001f099f0007c0294001f00a10007c0ddc001f04770007c1b6c001f06d70007c1b4c001f06cf0007c1b2c001f07170007c1b14001f06f10007c2824001f07b90007c2f54001f00b10007c015c001f00670007c01c4001f00f50007c002c001f015d0007c07b4001f05430007c16dc001f000d0007c2124001f0a9f0007c012c148d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2990004c0a5c001300090005c16c40017000b0007c003c002f0199000bc0234002f0145000bc005c004306990010c1a6c004302110010c23fc0043056b0010c2394004305470010c1b8c004300a10010c0404004306ef0010c1f6c17dd001782de8005e0012001782d88005e000e001780058005e0332001780078005e011a001780a28005e012a001780498005e176e001786318005e00b6001780f88005e0006001784fe8005e049a001784618005e14120017814c8005e052e001783188005e0f620017800e8005e0042001781398005e0406001781048005e133e001784d08005e1352001782b58005e11ca001783698005e026a001783718005e0d9e001786188005e0dde001783658005e0fb6) (ReplayFast.packedGroup 2 0x7c0764001f0bd10007c19fc001f0c570007c1e3c001f03b50007c14fc001f02690007c00ac001f059900374002e12c6000b84b68002e108e000b806d8002e0b1200ec8004c16f400130bb70004c318c001300070004c016c001300030004c27f4001308c30004c28240013))))
def a17 : List (Nat × Nat) := [(3,0x1f80f9078030415c0a20490104060020), (4,0x3f01f20f0060828812407d0260104060020), (5,0xaa814e08803380bc050027813408a030010004401c004), (7,0x13a08003c81e00ee07203801820be05c02bc14409204882100e006001f00f006e01f), (14,0xff07c83c81e00ee07203141820af051027c124045)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x24d0010c1194004300210012c0304004b01150012c0314004b08e10012c2bbc004b0a8d0012c23f4004b025b0012c2b94004b08350012c1034004b0b5901be4008618c6002184618008614120021814c80086052e002180048008600060021822b80086041600218232800860d460021823c80086176e0021823680086124e0021850780086086a0021823a800860dc6002183778008611aa002182d8800860b7a002183a9800860db60021836b800860da6002185fb80086011a002184cf80086014200218007800860786002180f98008611ee00218052800860406002180a280086013600218211800860d9e00218365800860d92002183638008612220021818280086049a0021801080096004a002784708009e15de002780d58009e11fa0027800e8009e05160aa88012c0514004b008f0012c22b4004b08470012c094c004b00c90012c0014004b08590012c0df4004b027d0012c04a4004b0a5901cc4008608ea00218371800860dde0021846a800860ea60021836d800860dae00218369800860d9e00218365800860d9200218363800860b0600218182800860c0a00218300800860bfa0021812a8008600220021847080086151a0021801080096024200258094800960dfa002585a680e62004308590010c21bc0043011f0010c1c3c004301af01be4004600220021800981bd2003b065b000ec1804003b0811000ec1e0c003b024103564005e0142001780a28005e01220017823a8005e0dc6001783778005e11aa0017832c8005e17e6001783bd8005e018a001780908005e0252001784878005e11c6001781cc8005e04f2001781be8005e17b608ce8007c0514001f00910007c1d4c001f06db0007c1b5c001f06d30007c1b3c001f06cb0007c1b24001f06c70007c2f54001f0bf30007c1dec001f00c10007c0454001f00c50007c09f4001f01290007c22dc001f08e10007c0e64001f037d0007c069414b1000980018002618c60009812680026176e000984618002614120009814c80026052e0009831880026000e000980f88002601aa0009802d800260012000f85648003e0afa000f823b8003e06ee000f82958003e0aee000f84bc8003e0ea6000f836d8003e1226000f836b8003e0da6000f83678003e0d96000f838b8003e0d8a000f83788003e001e001783378005e0156001780538005e01f6001782ac8005e17ea001781028005e040e0017865f8005e0f62001782048005e1986001783a38005e01620017801b8005e00e20017807a8005e0016001781708005e1796001780ec8005e17a20017833f8005e18ae001783c78005e076e001782a18005e04d2001780158005e0b32006e8007c000c001f00090007c0ddc001f04770007c2b24001f09790007c1d4c001f06db0007c1b5c001f06d30007c1b3c001f06cb0007c1c5c001f06c50007c1bc4001f08c30007c244c001f0a090007c318c001f00070007c0354001f052b0007c16c4001f0bb70007c016c001f05770007c15f4001f01f10007c0a64001f02970007c15b4001f099f0007c082c001f02030007c0834001f0c690007c0284001f00a50007c32fc001f07b10007c1354001f0bf50007c1024001f0cc30007c1d1c001f00b10007c00dc001f00410007c2d4c001f02e10007c0764001f0a2f0007c19fc001f06a10007c129c001f02650007c165c115d000985db8002618c6000980038002600b6000984618002614120009806a800260006000984fe800260dba000981268002605320009814b800260c62000982de800260012000f83378003e001e0017834c8005e042a001781088005e0d56001783548005e0aa6001782868005e0dce001782a68005e04f6001781208005e0332001780928005e0b620017807d8005e0c8a0017840f8005e10b2001781e48005e028a008c8007c230c001f02990007c0a5c001f00a70007c19bc001f05bd0007c016c001f0a090007c0354001f01f10007c0934001f06310007c1ec4001f001d0007c003c002f0199000bc0494002f00170010c0084004b05b10012c0234004b01450012c0644004b07c90012c1b8c004b06ef0012c1f6c004b00310012c0ff4004b08f90012c1534004b0af70012c0824004b067d0012c043c004b00df0012c0b5c004b0a7f0012c19fc004b00cb02654008603320021846180086052e0021814c80086015600218337800860b7a002184fe800860dba0021836c800860daa002182948008608660021819b800860e4a0021828f800860a1a002181f0800860dc6002183658008601f6002181048008610da0021809a800860dde0021838b80086028a0021809c800860326002183ed800860d8a00218046800860de2002182d3800860e8e002184528008601fa04b2800bc0494002f0199000bc230c002f0297000bc0a64002f0a09000bc1ec4002f001d000bc02ac002f066f000bc16f4002f00d5000bc07c4002f09fd000bc1b74002f0cc3000bc1b4c002f06d7000bc1b9c002f06db000bc1c34002f0205000bc0824002f0753000bc03ec002f0a29000bc09fc002f067d000bc04e4002f0147000bc064c002f07c9000bc1b8c002f06ef000bc1f6c002f097b000bc252c002f00170010c01e4004300810010c0f9400430b350010c315c004302ab0010c25bc0015001784618005e05320017814b8005e0cde001784fe8005e0dba001786618005e0da6001783738005e04120017836b8005e0e1a001780558005e0db20017836a8005e0e4a001781f08005e0d960017803e8005e0e2e001782838005e0d8a0017862b8005e0de2001783de8005e0e8e000a8007c230c001f02970007c0a64001f0a090007c1ec4001f001d0007c029c001f00ab0007c19bc001f005b0007c0354001f01f10007c0934001f06310007c15ec001f0b2f0007c148c001f05710007c1004001f05530007c1b8c001f00810007c0814001f02090007c1bbc001f0a290007c1d1c001f07db0007c09fc001f07130007c02c4001f00370007c01c4001f00f50007c003c002f02db000bc03fc0015) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x4750010c1b8c004306ef0010c2354004307530010c1b6c004306d70010c1b4c004306cf0010c1b2c004306c90010c1b1c004305830010c318c00430a0f0010c10d4004305b10010c11e4004305bd0010c2edc004309270010c11b40043024d0010c0a64004302970010c18c400430bf70010c0234004301450010c0644004300210013c19bc004f00a70013c0494004f08eb0013c0814004f08f70013c0094004f067d0013c21bc004f090f0013c1c3c004f05c90013c0904004f08610013c0a3410790025823c8009611860025814b80096021e0025806f8009611c20025853f8009615de041a8010c2edc004300090010c249c004300030010c318c00430a0f0010c10d4004305b10010c11e4004305bd0010c230c00430a090010c11d4004306e30010c1bbc004308d50010c1d4c004306db0010c1b5c004306d30010c2fdc0043008d0010c11b4004302990010c0a5c004304570010c267c0043020b0010c080c004300a10010c003c004303c30010c005c00430bf50010c318c004300030010c0024004308c30010c0a5c004304790010c2edc0043046d0010c249c00430a0f0010c10d400430a090010c11d4004306e30010c1bbc004308d50010c16c4004305bd0010c1d4c004306db0010c1b5c004306d30010c2fdc0043008d0010c115c0043099f0010c0a64004300a10010c003c004303c30010c07cc0043020b0010c025c004300910010c108c004306cf0010c1b2c004306c90010c1b1c0043) (ReplayFast.packedGroup 0 0x4300090010c000c004308c30010c28240043))))
def a18 : List (Nat × Nat) := [(4,0xfc07c83c01820a20490104060020), (7,0x37605041e00cd060828c10007d03801840a804902280dc04001f), (8,0xb00092045021810802f009004401e004), (11,0x5041e40f006a032018a0c1051827c12408003e81c00c205e024811406e020), (14,0x8003fc1f20ee06f033c19a0c805f028c11c04e), (16,0xfc07c83c01820ae0490104060020), (18,0x2c005041f80f0060828c0e00610288134082030)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6a70020c197c0083080f0020c0a1c008306650020c19b400830a0b0020c1f4c008302250020c0524008309fb0020c200400830b0b0020c059c0619003f8179800fe05fe003f8371800fe0ee20b70801ec0284007b003b001ec23fc007b00a1001ec00ec007b06db001ec1b5c007b06d3001ec1b3c007b06cb001ec097c007b0273001ec1904007b05ff001ec181c007b024d001ec0834007b0c5b001ec09fc007b0135001ec23e4007b06a7001ec2044007b080f001ec08fc007b06ad001ec282c007b0783001ec08ac0fc5003b801c800ee025e003b809982b120073067d001cc216c00730121001cc046c158900378344800de0336003783f0800de0dba0037836c800de0daa0037830a800de0c2200378301800de0bfe00378309800de0c0e00378126800de118600378504800de05320037814b800de0c6200378138800de00fe0037803c800de0102003785fb800de0f4e00378190800de065200378391800de05e600378369800de0c66003780f3800de03d600378101800de041a00378371800de0d960037836b800de134200378122800de0db600378089800de0d2a0037832f800de134a003780c0800de047e00378017800de04fe0037811a800de18b600378191800de030e0037851182dc2005f081d0017c2044005f06a7041c400a60b7a0029800b800a6033600298004800a60fc20029836e800a618c6002985db800a6118600298504800a605320029814b800a60052002f8017800de03ea003780fc800de03e6003780f7800de03da003783e2800de05ea00378197800de063a00378477800de067600378557800de065600378175800de040600378369800de0dc600378094800de0dce0037836b800de02260037836d800de134a003783b8800de16e2003780bb800de030600378453800de0b4a008c8017c00a4005f05bd0017c066c005f07e10017c1b74005f06d90017c1b54005f06150017c1844005f06070017c0934005f08c30017c2824005f06310017c298c005f00270017c1b4c005f032f0017c0c74005f033b0017c2abc005f07250017c1b5c005f09a10017c1b8c005f06cb0017c1b6c005f01130017c2694005f07710017c2efc005f0b710017c1a44005f01830017c05fc005f01870017c0654005f008d0017c316c005f05a30017c169c005f05b50017c2994005f027f0017c301c005f0b590017c1a34005f06350017c076c005f06210017c1f54005f0ab50017c26cc005f00150017c09a41091002980cd800a60fc20029836e800a60db20029836a800a60c2a00298308800a60c2600298461800a614120029814c800a6052e00298318800a604e200298531800a60da60029836b800a613420029836d800a60dee00298051800a60226002984d2800a6041a00298381800a6004e0029818e800a6067600298392800a60f4e0029803d800a60dc600298365800a60c66002980f3800a603d6002983b8800a6052600298122800a616e20029834a800a60dda002980ca800a6029e00298412800a604fa00298094800a60f9e07cc8013c090c03c1002581388009614c6002583f0800960dba0025836c800960c22002580418009600fa0025818e800961486071c800bc0024002f063f000bc1904002f0643000bc242c002f0c63000bc0934002f0bb7000bc230c002f0a09000bc0a64002f0297000bc18c4002f0371000bc0dd4002f08cb000bc1c4c002f0357000bc1b8c002f05bd000bc065c002f06db000bc2444002f099f000bc080c002f020d000bc2984002f06d7000bc18d4002f06d3000bc1b3c002f06cb000bc003c002f05b1000bc1a24002f00170012c07c4004b0c0b0012c0754004b06910012c0804004b00210012c01e4004b05990012c0234004b00910012c0094004f069d0013c0304004f00c50013c1f7c004f08b703ec40096032e002582d8800960b7a002580468009603060025804e80096029a002585e0800960cee0025863b82762004306150010c184c004303410010c073403d5001782d88005e032e001782de8005e06e2001783718005e0c7e001783208005e0c86001784858005e0e26001783038005e064a001783b88005e00fe001780468005e03060017852d8005e135a001784ec8005e053a001781418005e13e6001784e881a42001f06310007c28b4001f01ef019a4002618c6000985db800261186000985048002605320009814b800260006000980048003e0c3a000f830f8003e08f2000f82368003e08ea000f84938003e141e000f82de8003e0dc6000f821a8003e0dde000f82d88003e11aa000f83a98003e0db6000f836b8003e0da6000f83678003e0042000f80f88003e018e000f847e8003e001e001780538005e024a001780af8005e002e002581e180096123a002582328009617ea0025807d800960cfa002580a28009603260025804680096104a0025803c80096052600258220800960c6601e8800bc000c002f0bb7000bc0024002f046d000bc11e4002f0c63000bc249c002f0021000bc003c002f0125000bc230c002f0299000bc0a5c002f00a7000bc2824002f0475000bc1b8c002f06ef000bc2354002f0753000bc1b6c002f06d7000bc1b4c002f06cf000bc1b2c002f06c9000bc1b1c002f0a0f000bc10d4002f05b1000bc16f4002f092f000bc2f54002f008d000bc0514002f0025033e4003e03e2000f84618003e1412000f823a8003e0dc6000f83778003e11aa000f83a98003e141e000f821a8003e0b62000f82de8003e0c3e000f830e8003e0532000f814b8003e08ae000f84cf8003e0416000f81018003e0142000f80078005e07860017848e8005e08ca001780808005e17ea001785f98005e002e002780468009e00f2002782208009e0c66002784908009e124a002780f48009e04ba002781cc8009e05260027809482cfa001f08c30007c0a5c001f02990007c2824001f04750007c1b8c001f06ef0007c2354001f07530007c267c001f00a10007c115c001f0a0f0007c10d4001f05b10007c16f4001f092f0007c003c0119) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x8ff0021c1b5c008706d30021c1b3c008706cb0021c2ad400870c5b0021c09fc0087068d0021c2aac0087081d0021c1f5c008707d50021c0954174d004180898010611860041814b801060532004180518010601420041813980106033600418320801060c2200418301801060bfe004182fd801060c7e0041830980106049a00418504801060c62004184d28010600720041813f80106007e004183468010615560041840e801060ce60041840f801061072004180ff8010603fa0041814d80106008200438355818e2008305ff0020c180c00830aab0020c1844008306130020c2074008308390020c044c008300a30020c09cc0083019b0020c1904008306070020c08340083002f0020c08fc0083) (ReplayFast.packedGroup 2 0x870c090021c184c0087067d0021c216c00870c5d0021c09f4008701210021c04a4008702030021c2b14008707cd0021c0474008706b3017240106025e0041809982b12007b019b001ec1844007b0613001ec181c007b08c3001ec2824007b0299001ec0a5c007b0113001ec00f4008300410021c1b6c0087))))
def a19 : List (Nat × Nat) := [(4,0x7e03e41e00c10490104060020), (7,0x3fc1f20e0060824c0c0036), (11,0x1f80f907803040e20600260104060020), (16,0x7002f81780af056824c0c003a), (18,0x38a0ff07c82e015c09302080fc06c01f), (19,0x7f83e417c0b805b82c812c036), (20,0x7e03e41e00c105701f40e204c02080d8060020), (23,0x4001fe0f607903901bc0be057028813e09a04b0240114086), (27,0x1fe0f906082b812607d038818409804101f80dc060020), (28,0x1abc2c009304001f40c205e02a0140092020), (29,0x1abc2c009304001f40c2054028012404001f), (30,0x2e016008803fc1f20e006082f815c09303e81c40c204c0248104060020), (31,0xe0617007902b813c09304001f40e2064028012406001e), (32,0xd5e093030817c0a801f), (33,0x1abcba0160062830412608003e81840bc050026012008a020)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9e9001bc00dc008f06e30023c1c34008f0c8f0023c1a3c05e9003f82de800fe03e2003f80cd800fe0c22003f8309800fe0c0e003f8318800fe007e004783678011e14c60047801e8011e0d96004782d88011e1556004783468011e0ce6004783ea8011e0fae004780dc8011e13620ab2801fc16f4007f01f1001fc066c007f07e1001fc1b74007f06d9001fc181c007f024d001fc230c007f0a09001fc0a64007f0297001fc18c4007f06d3001fc1b5c007f06f7001fc0834007f07b1001fc2044007f080f001fc090c007f023f001fc197c007f0245001fc1c74007f0037001fc0234007f0a65001fc16c4007f068d017a400de0c2200378309800de010a0037803c800de05ea00378555800de0d1a00378339800de0f7a00378171800de0372003784d880baa006b0017001ac044c006b05bd001ac318c006b0029001ac07c4006b019b001ac0024006b0631001ac097c006b0035001bc0514006f003d001bc1b4c006f0037001fc1b5c007f09a5036d400f614c6003d85c9800f60b62008c801bc2ab4006f0c63001bc0024006f0017001bc066c006f0029001bc044c006f0035001bc064c006f0141001bc061c006f0145001bc230c006f0297001bc0a64006f00a3001bc16f4006f01f1001bc09b4006f07e1001bc1b74006f06d9001bc1b54006f0615001bc1844006f0607001bc0a54006f0a09001bc18c4006f06d3001bc1b5c006f06f7001bc0834006f0037001ec0234007b08bf001ec168c007b05a7001ec16d4007b05b1001ec1a44007b0027001ec302c007b033b001ec1c94007b030f001ec301c007b06e3001ec2c2c007b0a95001ec1d94007b05d903b3400de0fc20037836e800de0db20037830a800de0c2200378309800de118600378318800de01020037803e800de004e0037838e800de0c66003780f3800de03d600378533800de052600378134800de168e030e801ac097c006b08c3001ac0a5c006b0299001ac0284006b05bd001ac07c4006b0607001ac0934006b0a09001ac18c4006b003b001ac1b6c006b08ff001ac1b5c006b020d001ac1b4c006b07b1001ac1b3c006b0a63001ac2e4c006b06cb001ac16c4006b008d001ac316c006b009d001ac027c006b027f001ac2044006b080f001ac0a3c006b023f001ac0a4c006b065f001ac0914006b08f1001ac2c64006b00350466400a6002e00298004800a60d1600298631800a6176e00298318800a6005200378370800de1596003781af800de128e003784d2800de0db60037836b800de0da60037801b800f6067e003d80f78298a006f06e1001bc251c006f09a5001bc1b6c006f06d7001bc1b4c006f06cf001bc1b2c006f063f001bc1904006f0643001bc242c006f07e7001bc230c006f0911001bc1efc006f0299001bc0a5c006f0203001bc0d3c006f0113001bc066c006f05b1001bc01fc006f0037001ec0234007b026f001ec16ac007b05bb001ec0bc4007b004d001ec1d5c007b01b9001ec06fc007b0301001ec0ba4007b0015001ec2604174d0037831f800de0c8200378321800de1216003783f3800de118600378370800de128e003784d2800de1222003783df800de0226003780cd800de0136003780c1800de14f200378427800de109a003784fd800de144200378348800de050a00378450800de0636003780ed800de0c4200378402800de0bda00378132819ea005705b10015c230c005702990015c0a5c005702030015c0d3c005701130015c066c00570a770015c02340057031b0015c09bc005705bb0015c16dc005702f10015c0d14005707570015c1f3c005701bf0015c09f4005702e90015c047c10b10029800b800a6033600298004800a60fc200298303800a618c6002985db800a6118600298504800a605320029814b800a60c62002982de800a60052002b82d8800ae006e002b8046800ae0126002b804a800ae028a002b80c1800ae0322002b801e800ae03ea002b80fc800ae03e6002b80f6800ae0f8a002b801f800ae133e002b84d0800ae111e002b8369800ae0d9e002b8365800ae0f96002b8559800ae0056004785a48011e11720047846d82b12007f019b001fc181c007f00a1001fc028c007f0113001fc00fc008f06db0023c1b5c008f06d30023c23c4008f06cf0023c1b2c008f07cb0023c2acc008f01290023c2a0c008f0b150023c09ec008f068303eb400fe0226003f84d2800fe0076003e801ec066c007b05b1001ec16f4007b0037001ec0234007b0191001ec060c007b0145001ec0264007b0091001ec023c007b0093001ec1f84007b0607001ec0934007b08c3001ec0a64007b0297001ec18c4007b003d0023c267c008f09a10023c1b4c008f06cf0023c23b4008f06cb0023c0004008f02770023c041c008f01190023c1f54008f004d0023c04a4008f00470025c012c009f08fd0027c06041569004b83f08012e1186004b84d08012e0da6004b83678012e0d96004b83ea8012e133e004b80cd8012e049a004b83188012e0096004f81898013e1776004f80168013e15ea07de8026c1f34009b07dd0026c18dc0f89004b83f08012e1186004b84d08012e0da6004b83678012e0d96004b83ea8012e133e004b82de8012e0336004b83208012e0bfe004b831f8012e0c0e004b81268012e1412004b814c8012e052e004b83188012e0406004b81068012e068e004b80228012e0092004b813f8012e008e004b86188012e005a03108024c184c0093027d0024c04a40093089301764011e02b6004784128011e0ed2004781498011e0b5a004784ee8011e10ae0047813482922005b07d50016c181c005b0bc70016c2eec005b01290016c1f7c005b0b370016c2b84005b002d0562401160d4e004585068011610220045811f8282a000306070000c269400030aad0000c1c5c000306c50000c1844000306130000c3024000300430000c09fc000300410000c2ad40003068d0000c2aac0003081d0000c19cc000307d70000c1f54000302550000c06e400030a890000c211400030ab30000c00040fc9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x8f90023c1f54008f07d70023c0954008f008f04ac400de022600378461800de052e0037814c800de0142003780f8800de033600378308800de0c2600378303800de00720037813f800de007e00378047800de006e004783678011e0d960047855a8011e1556004783468011e103a004783ea8011e0fae0047812a82e9a006f003f001bc060c006f009d001bc2694006f08c3001bc0a5c006f0299001bc028c006f01f1001bc066c006f07e1001bc1b74006f06d9001bc181c006f024d001bc2824006f06d3001bc1b5c006f06f7001bc0834006f07b1001bc2044006f080f001bc090c006f023f001bc0a4c006f065f001bc0a1c006f0245001bc1f4c006f071d001bc1734006f0149001bc27ec006f) (ReplayFast.packedGroup 2 0x11e0c2a004783088011e004e02f4801bc044c006f01f1001bc066c006f0611001bc184c006f0607001bc00dc008f06db0023c23fc008f06d70023c1b4c008f06cf0023c1b2c008f0c5b0023c2ad4008f027f0023c1a3c008f0aab0023c1a34008f081d0023c00fc008f))))
def a20 : List (Nat × Nat) := [(0,0x1abcba016008803fc18a0c105f024c10007d03881840a004c0240114060020), (20,0x1f80f9078030415c0710260104060020), (21,0x5802800fc066830412607c038818408203e01b80c004001f), (22,0x6af2e8058023810006082f81700ad04982000fa06102a010403e010), (26,0x7e03e41e00c103e81c409804902080c004001f), (27,0xb003fc1f20e006082bc12607d038818409804902080c004001e), (30,0x6340a003fc1f20be05c027812608002080f0060020), (31,0x14007f83e41c00de06082bc12607d038818409804902080c004001e), (34,0x8003fc1f20f207203781ac0d4068033c19a0c805f028810c04e), (35,0x7f83e417c0b804f024c06c01e), (36,0xcd064030412609103e81840ba048), (38,0x17401f80e0060824c038010)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5855b800160db60005836b800160da6000583e3800160fb600058308800160c26000583188001604fe0005800b8001605fa000580f980016155600058346800160ce600058513800160542000581738001614ca000580dc8001600fe0005808f80016000a002b8046800ae05de002b804882242002f0643000bc1904002f012f000bc04cc002f06ff03874000600120001831f800060c82000183218000612160001830a800060c2600018631800061186000185048000605320001814b80006002e000180cd800060052000180f8800060002002b834f800ae0dc2002b83f3800ae06be002b84a3800ae0406002b84d2800ae069e002b8488800ae014a002b8380800ae0056002d8180800b60d1e002d81b5800b6005a003f81a2800fe007e004383198010e03ce004380f58010e030e004381228010e039a004383758010e0636004380b082892005b06310016c0024005b0c630016c07c4005b06e10016c251c005b09a50016c1b6c005b06d70016c1b4c005b0a630016c16c4005b019b0016c16dc005b00790016c00b40119003f8303800fe0612003f8370800fe128e003f84d2800fe0db6003f836b800fe0da6003f8367800fe0d96003f838b800fe0d8a003f8089800fe0f62003f83f3800fe03e2003f830a800fe0c06003f82ff800fe0bf6003f8309800fe049a003f8318800fe068a003f8319800fe03ce003f80f5800fe048a003f80e6800fe0cbe003f8375800fe0636003f811f800fe02a6003f80b0800fe1022003f8426800fe04fe003f80b9800fe10b6003f843c800fe12ae003f813d800fe05d2003f83fa80a92005706310015c002400570c630015c07c4005706e10015c251c005709a50015c1b6c005706d70015c1b4c00570a630015c16c4005708c30015c0a64005702970015c080c0057034f0015c066c005706130015c097c005700810015c00b40057003d0015c29dc0057002b001fc16ac007f05bb001fc0c6c007f013b001fc2d0c007f02f1001fc0ba4007f01a903ac400b60c62002d8004800b618c6002d80f8800b60dc2002d84a3800b6134a002d836d800b60dae002d8369800b614c6002d8344800b61186002d814c800b6052e002d8101800b6069e002d8089800b61222002d834f800b60336002d830a800b60c26002d8303800b6049a002d8504800b6013a002d80c1800b6005a003f8348800fe1816003f80eb800fe0636003f8510800fe006a003f81a2800fe0c66003f80f3800fe048a003f832f800fe047e003f80e1800fe046e003f8340820aa006b05b1001ac1b84006b0947001ac2694006b0911001ac1ed4006b0599001ac31dc006b08a1001ac17bc006b05f10547400b60306002d804e800b6012e002d82d8800b60226002d80cd800b6029a002d8500800b60cee002d82f3800b61142002d863b800b60b3e09ea8000c318c000300290000c07c4000300170000c066c000300090000c1f84000306150000c184c000306070000c2edc000308c30000c0a64000302970000c18c4000305bd0000c00d4000309a10000c1b4c000306cf0000c298c000306cb0000c16c40003002d0000c2ad40003068f0000c00dc000301070000c0004007f0145001fc0504007f0193001fc0234007f0079001fc223c007f0633001fc079c007f01eb001fc0734007f0293001fc09a4007f0b47047e400de068e0037810180d4a000307e10000c230c000309a10000c1b4c000306cf0000c1b2c0003099f0000c07c40003019b0000c0a64000302970000c302400030001001bc010c006f008f001bc0144006f018d001bc012c006f012d001bc04c41589002d83f0800b61186002d84d0800b60da6002d8367800b60d96002d84cf800b60b7a002d80f8800b60336002d8303800b6049a002d8504800b60532002d814b800b60c62002d812f800b6007a002d8049800b6011e002d804c800b6028a002d8000800b604ee002d8083800b60232002d83ea800b6009a002d80ec800b617a2002d8094800b6006e002d8475800b60406002d8103800b606a6002d83d8800b6035a002d83c7800b604d2002d801f800b6107e002d80168015e0f0e08f0801fc180c007f05fb001fc0c4c007f07fb001fc2f7c007f081b001fc067c0d21003783f0800de1186003784d0800de0da600378367800de0d960037814b800de0532003780cd800de133e003780f8800de0c62003782de800de04be0037801e800de011e003780a2800de00020037808c800de0faa003780ec800de020e0037813b800de03220037804c800de012600378320800de0bfe0037831f800de0c0e00378126800de14120037837b800de0e1a00378101800de041a0037811e800de008a003780d6800de04fe003783c7800de186200378134800de005a00378188800de02b6003783b4800de0b5a0856801ac16f4006b0c63001ac00a4006b01f1001ac005c006b019b001ac0024006b0615001ac184c006b024d001ac2edc006b08c3001ac2824006b0299001ac0a5c006b0631001ac028c006b0113001ac00d4006f0037001fc0514007f0187001fc0504007f0193001fc00fc00af004b002bc015400af06db002bc1b5c00af06d3002bc1b3c00af0a63002bc16c400af008d002bc01e400af08f1002bc18cc00af01e7002bc07ac00af0293002bc092400af01cd002bc286411f9005584d28015600a6005583718013a009705bd0025c07c4009707e10025c1854009706130025c18c40097004b002ac1b3c00ab0a63002ac00f400ab05b1002ac1a3c00ab008d002ac1c3400ab0079002ac1b5c00ab08f1002ac18cc00ab01e7002ac07ac00ab0293002ac09a400ab01cd002ac2d1c11f9004b83f08012e0da6004b8025801560dae0055834781c3200a705cf0029c17340fa5004f83b282dc2009705bd0025c07c4009707e10025c1b74009706d90025c1a2c009706150025c184c009706070025c18c4009700470025c16c40097008d0025c01e40097071d0025c18cc009701e70025c07ac009702930025c09a4009701cd0025c2d1c1605) (ReplayFast.packedGroup 3 0x2d80c9800b6011a002d803c800b60686002d8319800b603ce002d80f5800b6048a002d8149800b604d2002d80e6800b60dd6002d818c800b602ae002d84e9800b60b5a08568015c1f1c005707db0015c190c005706410015c005c005702fd0015c1a3c005703670015c04b4005701310015c1bfc0e1d0005855b800160db60005836b800160da6000582de8001603320005846180016052e0005831880016000a002b8630800ae028a002b8015800b605fa002d80f9800b6144e002d82d8800b600fe008c8015c2adc005706db0015c1b5c005706d30015c18c40057025f0015c020c0057003d0015c0234005701ef0015c16c406710005831f8001611860005814b800160532000580508001611ee))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1863180006176e000184618000605320001814b800060c62000180008001606de000583e380016156e000581bc8001606b6000580cc800160db60005848880016133e000582de80016041a0005836b800160e0200058050800160da60005847b80016000a002d8193800b618be002d80f8800b6144e002d8015800b618c2002d80a2800b60282) (ReplayFast.packedGroup 0 0x600120001831f800060c82000183218000612160001830a800060c26))))
def a21 : List (Nat × Nat) := [(0,0x7e03e41e00c10260104060020), (11,0xe046c304981840be01f), (21,0x36183fc1e00af04981c00c205f), (26,0x38a13607e02d812608003e01bc08203e01d80dc060020), (27,0x33818a0930270130090045), (37,0xbe05002580ff07c830415e09304001f40e204e02080c004001e), (39,0x1d58e0617004001f40e2064028013c092030), (41,0x357824c0e6064), (42,0x35785c01e409304001f40e2064028013c092030)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x3f80ac800fe0c2a003f8308800fe14c6003f8013800fe008e003f8369800fe0676003f8347800fe0dae003f8371800fe0662003f836d800fe134a003f83b2800fe0cea003f80c3800fe167a003f84ef82b12007b0271001ec16f4007b08c3001ec0a64007b0297001ec029c007b07e1001ec1b74007b06d9001ec1854007b0613001ec18c4007b025f001ec01f4007b0b93001ec1c74007b06d3001ec18cc007b01e7001ec1b5c007b0293001ec1b6c007b0041043e400be0c62002f8126800be1186002f8337800be052e002f814c800be0152002f8053800be005a002f8138800be0b7a002f830a800be0c22002f8301800be0bfe002f8309800be0c0e002f8504800be004a002f801e800be0d12002f803f800be00f2002f83d3800be063e002f8179800be0c66002f80f3800be03d6002f8122800be040e002f8149800be0d2a002f832f800be10fa002f80c0800be047e002f813f800ba007b0271001ec0434007b0159001ec065c007b0615001ec1844007b0613001ec230c007b0a09001ec0a5c007b0631001ec298c007b0027001ec1b4c007b031d001ec0cec007b07a7001ec1b5c007b007b001ec1b8c007b0633001ec079c007b06db001ec0a4c007b09a5001ec2c1c007b019503d9400b6032e002d8148800b6054e002d8627800b60b660c508012c02040049000580ac80016032e000582de8001611860005814b80016053200058054800160c7e00058320800160c8600058485800160c2a0005830980016049a000585048001606e20005838980016001e00058371800160b620005834480016000a002d80f8800b6005a003d817c800f60d1e003d81b1800f60eca003d833a800f60306003d80be800f6032a003d8046800f600f2003d81a0800f60c66003d80f3800f603d6003d8010800f60526003d8134800f6168e03148016c0934005b000f0016c16c4005b06890016c0014005b01f10016c09b4005b08cb0016c1b6c005b06d70016c1b4c005b06cf0016c1b2c005b08c30016c0a64005b02970016c19bc005b03490016c081c005b0a090016c0dc4005b06e30016c18fc005b06410016c190c005b090b0016c1c4c005b03030016c065c005b05bd0016c02a4005b06310016c097c005b00810016c00f4005b00930016c060c005b01910016c00b4007f00df001fc0374007f0111001fc2e44007f004d001fc16bc1085002d80ac800b6032e002d82de800b6052a002d85d5800b6109a002d83b2800b60bb2002d83b3800b616f6002d82f7800b6047e002d8431800b6051a083c8002c232c000b06db0002c1b5c000b06d30002c1b3c000b06cb0002c230c000b0a090002c0dc4000b06e30002c18fc000b06410002c190c000b090b0002c1c4c000b01590002c065c000b05bd0002c0a5c000b02990002c02a4000b066f0002c18c4000b03250002c2fdc000b07710002c0234000b00930002c060c000b0ba30002c1ecc000b09930002c1f44000b00df0002c0374000b004d0002c16541085) (ReplayFast.packedGroup 4 0x31b000ac0234002b0635000ac16ec002b05b7000ac0bc4002b004d000ac0d14002b07a3000ac0054005b01ed0016c079c005b02450016c094c005b06eb0016c1ac4005b017303b74001611860005814c80016052e0005805380016015200058337800160c2a00058309800160c0e0005812680016141200058318800160b7a000580cb80016000a002d8016800be04e2002f8017800f6007a003f801f8010e00f2004380218011e0db60047836b8011e11d6004784788011e040e004783198011e03ce004781228011e0f62004781498011e0cbe0047843e8011e047e0047813f82042008708c30021c0a5c008702990021c2824008706070021c184c008706150021c1f84008706dd0021c19bc008705bd0021c18c40087024d0021c02a4008700a70021c00b4008702710021c00bc008701970021c00f40087003f0021c01e4008700430023c1b3c008f06cb0023c2e4c008f010d0023c0564008f09a50023c014c008f06e30023c011c009701450025c061c009701410025c064c0097084d0025c1d940095004780928011e021a004783088011e0c26004783038011e167a0047833e8011e158a0047813f8011e0b92004785558011e0d1a004783398011e160e004783ea8011e0fae004780dc8011e031e0047859082aca008706d90021c0934008706d30021c1c74008706e70021c18cc008701e70021c0914008702070021c0a4c0087065f0021c1ec40087087d0021c08fc0087027f0408400fe024a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x3010012c07cc004b0a630012c1a24004b007f0012c045c004b031b0012c0604004b001f0012c0a94004b00130012c05fc004b0c210012c1dac004b076f0012c1a44004b02850012c2284004b028306524004e10ba001384358004e002606e8800ac18fc002b0641000ac190c002b090b000ac0014002b07e7000ac230c002b0297000ac0a64002b00a9000ac1a2c002b0acb000ac1efc002b0275000ac1a5c002b0607000ac0c24002b06e1000ac251c002b09a5000ac1b6c002b06d7000ac1b4c002b06cf000ac1b2c002b0717000ac2bc4002b0375000ac0434002b019b000ac1a7c002b0701000ac029c002b08f7000ac1854002b0613000ac18c4002b0025000ac005c002b0117000ac2dac002b) (ReplayFast.packedGroup 1 0x2b090b000ac1a2c002b0603000ac17fc002b05fb000ac0934002b0631000ac2b2c002b07bf000ac0054004b))))
def a22 : List (Nat × Nat) := [(2,0x7f83f01f20e0060824c0fa0710268104060020), (9,0x2bf04b811408604201b807c0300178098022004), (10,0x74031a15f81fe0fc07c83801b40d606a03241820ae04982000f8071032014009a04101c00c0040004)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1638 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1638 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1638 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1638 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1638 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1638 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1638 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1638 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1638 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1638 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1638 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1638 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1638 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1638 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1638 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1638 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1638 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1638 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1638 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1638 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1638 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1638 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1638 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1638 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1638 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1638 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1638 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1638 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1638 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1638 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1638 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1638 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1638 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1638 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1638 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1638 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1638 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1638 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1638 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1638 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1638 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1638 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1638 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1638 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1638 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1638 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1638 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1638 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1638 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1638 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1638 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1638 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1638 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1638 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1638 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1638 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1638 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1638 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1638 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1638 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1638 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1638 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1638 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1638 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1638 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1638 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1638 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1638 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1638 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1638 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1638 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1638 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1638 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1638 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1638 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1638 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1638 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1638 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1638 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1638 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1638 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1638 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1638 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1638 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1638 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1638 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1638 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1638 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1638 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1638 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1638 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1638 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1638 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1638 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1638 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1638 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1638 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1638 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1638 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1638 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1638 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1638 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1638 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1638 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1638 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1638 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1638 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1638 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1638 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1638 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1638 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1638 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1638 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1638 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1638 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1638 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1638 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1638 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1638 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1638 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1638 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1638 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1638 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1638 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1638 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1638 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1638 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1638 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1638 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1638 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1638 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1638 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1638 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1638 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1638 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 3, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1638 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<8643) : outRef i%2≠0 → outRef i/2<1638 ∧ newAt (outRef i/2)=i := by
  by_cases he0_68 : i<4352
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
      · by_cases he51_59 : i<3776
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
              · have h := routePg58 ⟨i-3712,by omega⟩
                rw [show 3712+(i-3712)=i by omega] at h
                exact h
        · by_cases he59_63 : i<4032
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
              · have h := routePg62 ⟨i-3968,by omega⟩
                rw [show 3968+(i-3968)=i by omega] at h
                exact h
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
  · by_cases he68_102 : i<6528
    · by_cases he68_85 : i<5440
      · by_cases he68_76 : i<4864
        · by_cases he68_72 : i<4608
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
              · have h := routePg71 ⟨i-4544,by omega⟩
                rw [show 4544+(i-4544)=i by omega] at h
                exact h
          · by_cases he72_74 : i<4736
            · by_cases he72_73 : i<4672
              · have h := routePg72 ⟨i-4608,by omega⟩
                rw [show 4608+(i-4608)=i by omega] at h
                exact h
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
      · by_cases he85_93 : i<5952
        · by_cases he85_89 : i<5696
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
        · by_cases he93_97 : i<6208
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
              · have h := routePg96 ⟨i-6144,by omega⟩
                rw [show 6144+(i-6144)=i by omega] at h
                exact h
          · by_cases he97_99 : i<6336
            · by_cases he97_98 : i<6272
              · have h := routePg97 ⟨i-6208,by omega⟩
                rw [show 6208+(i-6208)=i by omega] at h
                exact h
              · have h := routePg98 ⟨i-6272,by omega⟩
                rw [show 6272+(i-6272)=i by omega] at h
                exact h
            · by_cases he99_100 : i<6400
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
    · by_cases he102_119 : i<7616
      · by_cases he102_110 : i<7040
        · by_cases he102_106 : i<6784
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
        · by_cases he110_114 : i<7296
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
              · by_cases he117_118 : i<7552
                · have h := routePg117 ⟨i-7488,by omega⟩
                  rw [show 7488+(i-7488)=i by omega] at h
                  exact h
                · have h := routePg118 ⟨i-7552,by omega⟩
                  rw [show 7552+(i-7552)=i by omega] at h
                  exact h
      · by_cases he119_127 : i<8128
        · by_cases he119_123 : i<7872
          · by_cases he119_121 : i<7744
            · by_cases he119_120 : i<7680
              · have h := routePg119 ⟨i-7616,by omega⟩
                rw [show 7616+(i-7616)=i by omega] at h
                exact h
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<8643 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<8643 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<8643 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<8643 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<8643 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<8643 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<8643 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<8643 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<8643 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<8643 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<8643 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<8643 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<8643 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<8643 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<8643 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<8643 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<8643 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<8643 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<8643 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<8643 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<8643 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<8643 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<8643 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<8643 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<8643 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 38, newAt (1600+i.val)<8643 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1638) : newAt i<8643 → wantedMask (newAt i)=get4 s23 i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
