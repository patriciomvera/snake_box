import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
  let v : Nat := (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x3c542953c342923c30dd105c4ddc05c0dd305b4dd2150854115788b314a456823208c714bca6415488a089ca25d890a2412a2895c25842832574281256828023d4165058c75505881fd0f7815509ac3d00f2014b09903200c4c30d0c3025c09602570958206083c208081c145050013f else 0x174161a1729544550c5cd56c95b18af224b0ef43c50fe96190cb832d53294c90cad4c655a829d558822c53b54d104054cc530d4c18aea2788920c052eb1091425d09f8ae6284891cef625109668ae22838918db81cb072b16cceb11664eb03ed85a93a6e2ac8a7628289d62450f8c296) else (if page < 3 then 0x8ade2a78a3627f89418128ca62dc8ad98304cad3365b9133a5b997aa8c9a2bf604523e49156bc491d6be5e4231b8afa24d45557b33f80fdf3fb15c63f78fea5e94edd3b70ee55558ee2555578a8af62a38a262668930bca58b562f2aa95ba2aa16de244091a243d54e245d54c173c5d1 else (if page < 4 then 0x7905fce7911fd2808d2e94bbd2ea47d51f647ddffe6fe5bde7d5dbdc6fb1fa26fadf437bc9f7b67519d37c49bbb7629b8877d9b9c6e6dd6878adba875f9b8577a1b9578a5b0d66cdaf96a79a9267119bf5fa574851b974b5fa94715d317eb60a232b8caa3288c7a3078b762d38b2e2c1 else 0x82261aa80c216f87d9fbb8575fba8571fb9856e1ef87a9f667d95f6c87821a1795216a78321528499c037025c08700a11d7015af357f1600598164f59656505971651597a132677d9de83b20e9839210050f544f510943e52894a9526de81528dffd79ed4a581554a78265ffb7901e4a))) else (if page < 7 then (if page < 6 then 0x141c50313fc4f613ac4d812f848e11a845710f545583854b4617184e611583160b981360397f35ee17ab5e797915df970a5bd56d659e95c755615004f553854a251644354f243b98deb3684cb12f88aac247869f17603fd0cc8233834e0d4835e1cc83560d887360da873e1fe87e220a else 0x57b95e357755a6565d53454c5529548550c507d418504d3fe4fa11dc47511d0472d1bf46a519e4648fa43e80f9c3e58f8c3ddcf6c3d80f463550d52353cd42348cd113414b6f2d94b572cfcb082bdcae52914a4128f0a3628a4a1628209fa277c9c1220487621b084b20e88171fcc7b9) else (if page < 8 then 0x534d7a95e3097325c96e05ae56b61c254cf5a98a9c3f58a944c14a973f453032420ed023fc90748789033b3121c3681383366d286366927145e4d9945d917545ccd933644cdc1be42990a14266098025e05cc1690518144032e371605d8005ff97fb5f6d7d75f4d7ce5cb17265c8571b else (if page < 9 then 0x7c91f237c8a1e17be20fc83edea4878a1d7874dce0736dcda73658ae7815faa77fa09a7811fa981ade017e9a06a7691f5e765e057768df5d8081d9d7d6601f73c9efb827def78175ef68151eee7315c65714dc527215a1d65158d5602d7f83c7cf223c817a63798de9379d78b36714d4 else 0x8d7635c8d6e35a8d663578d5943c4c3109e0e420387a8de930dc893e6d81f955081ccb458203f4b7d2e47191cdc72a5c8a61457f1856985784ac4fb72a147e3a31b6871a1cd87209c8947a1ce16719c8f716deff420611c73cd07f4200c671f55399505dd186dd5542882613d7e2a1f0)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x61a522343e12270b458726184c4c60650fa4d7975c1cf0d0724d53a1696d79550c4913178800a7a55ff47d59b7b77959fd864c5e6335121241d8fb05144cd933617445a156b3584c8935e2176f5db96db56b80095f257a35e8803554ed8275fd57f651513f3610e3638d8a3618d7e35e else 0x460b8560585696bd1ce307d908b45794070b4842a1108fe98db96c8116c91c524dc9f5d5dcd671c913621157e55d4d8225d55c6a72bdc6f719850f35c925679990bd12894d64e1a08f66a9e8f4d258b03af0940325582c50094336160ee47da1c87570575b62cca5922547a0670cba1) else (if page < 13 then 0xe9c19c0aac1af06b02ca82220425115faf6b51a566429e18785dfbd79d617469520c0872e094786599f7dcda82814e04e81316e8824e09865fc1db5b0dde085d5ff17895e7866ad98065c9a4365b9e6f79cdff56179ad16651ed57e4da7669cdee061c1f926d85b6c71d5b70834583c else (if page < 14 then 0x81da0c24cbd269666ddfc6e4d97e6d99b6a8171b636da601a64799f467d5921819a1ab819218530105502a008a323a4a961a95353055ca910a4214935d5cbe1b31ac00b30f71499d3a24da13600e70c665988c693578d740bb81d349a81874e6939b0d943730e5d10259911094415106 else 0x5e01625860d00256c0fb2585569c5b71453485107854f56d74a61edf71d127c72652e042491e7612173f4794b2b47cd9f62d70b842d3125c05d029b5f8dc5f0965c5d50fc335695ce9624486af3f006c12410d5d497cefe3c1cdcb15886c5317cfc17fa908d8145e745d51c596d9d177))) else (if page < 18 then (if page < 16 then 0x43a88774a6dba03f191fe065c53978e5e96753828c48bc3a36f0534b7c2dbd35e1535a6ef522c500ca54692cde4378cf1e14549064d285da4e2938b0ba05bc43ccfe8218dce2543950f22445bb2a6538c47fc8ef8db083b489109a570c2c601fc27336ce36f4e385225d443744cb826e else (if page < 17 then 0x6f30dae5ae8e9e22901de50b1236503c4291ef498c1e850734fad67e7169efc855d83914497e42e1ca554714d5c6db921901685e3179473b62a92580e6c3b30a906c00128f19297138f4c4036c48c0a830d581110de02d50ec83860d2cc41730036406693213b38d7924152463a74a51 else 0x14c1e5f80512e57245bfb16c45450df575e0cf413b07690990d881c90e90c273bc8a750664d611558e952e8c6e63ee02b1249c9290da05634bfc59a7188a6c2ed426f250872d316816b1518dcc09d4d68359c2711cf921a49053374ca036d24a95be5661bce3e953e0200c88b27ecb26)) else (if page < 19 then 0x6ca1c9c48a4ba25ab837a6ea9bb529982f873d61550e4c1e332791e37171c926dcd9eb71ed0b33c95c700ea03b75f281075dad16c178604050dc0835db0443546cc587cf5f390eb5166304d2de31113060bedf550d3846f43b10ed3140e09308521041f4c4e45b4d693698ef737b00f8 else (if page < 20 then 0x5d7d7e27b51c862f2190572edcbc421d7df51e11e6725c09f4a29cc17335c5458d08b071ad73e04952e14b8c55c0d113947268cbf22e548c6dc9b6402b1c7c019c2b901bdb5e730d25a4d5cbd4531176d15fcebe6c95cb201511b551191e95fbc3ac72891f001d03820e0561c0105c6e else 0x8dd054041f058117485734298bfe42950a8429cc015b2834942a4587434a1de577029150c917c2e98bce50a9ab66dad42814fc19649092e6316435742088b11ad810623548a24b9e0374bb12646b3d1446ae1abb4540db9)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x8e7639d8e7639d8e7639d8e742ba8e742bb8e745c26e4639d57c9cc858443c3015639d17645a90afdb8d7a3c1a316f55f080f50b73709cac491909e73d123942e92f7721639d48d1ae801f96cb594109d00050d001a8377176032317052050ee40650d8109f429c20215010b905050b8 else 0x8e7639d8e7639d8e7639d58e239d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d0ace39d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e75ce68e7639d5caa39d8e7639d8e7639d8e7473f8e7639d8e7639d10ee39d8e7639d8e7639d8e7639d593a39d) else (if page < 3 then 0x8e7639d8e7639d8e7639d8e7639d4bfa39d8e7639d8e7639d8e7639d8e751f98e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e74396511e39d3bf239d8e75bef8e7639d8e743784be239d8e74a618e752008e7639d8e7639d8e750998e7639d73b639d8e7520701e639d8e7639d else (if page < 4 then 0x8e7639d8e7639d8e7639d8e75ad58e7639d8e7639d8e7639d8e7639d4bca39d8e7639d8e7639d8e7639d8e7639d8e7639d8e74ec18e7639d8e7639d8e75b868e74de78e7639d3b2a39d8e7639d8e740b38e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d else 0x8e7579d8e7639d8e74ecb8e7639d8e756390e1639d4bda39d8e7639d8e7639d8e7639d8e7639d8e7639d3fee39d4e8239d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d))) else (if page < 7 then (if page < 6 then 0x8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e75b928e75b82 else 0x8e7639d8e7639d8e7639d8e7639d8e7639d8e745eb8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d) else (if page < 8 then 0x8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d else (if page < 9 then 0x8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d else 0x8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d else 0x8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d) else (if page < 13 then 0x8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d else (if page < 14 then 0x8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d else 0x8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d))) else (if page < 18 then (if page < 16 then 0x8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d else (if page < 17 then 0x8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d else 0x8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d)) else (if page < 19 then 0x8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d else (if page < 20 then 0x8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d else 0x8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d8e7639d)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then (0x6b01d80bc057d80bc05600bd602f01680aef01680ac017d80bc05a02bc405e029013e7017809c00f9c06e02f013ee02f013801f380bc052027bc052027003ee02f014809f080840320118202100c80470808403a011c202100e8066100e80640238404201f008e1010807c0330404201f00cc201f00c80470808403e01d8403e01d008c201f00e80663e11d8f84663e1118e84470817404201dba02100e806ed80ec03e01bec03e01b005db01d8074037d807403600bec03e01d00dfc03a01b005e102c8084033b807c02e007dc032017003ee01f00c805fe01900b801e100880340133c05e01f007cf017803c00f3c05e00f005cf017804401f7807c02200fbc02200f003de011007802e680b403a00d9a02d00880366807402200db403a011006da01d006802e6804401a00bb402200d005f402200d005c20190088026480a4022009920190088026900c804401324052009003c9008802400f48044012007,0xaff0ad10aa40a760a490a1c09ef09c1099309660938090b08de08b008820854082607f907cb079d076f0742071406e706ba06a4068e067806620634060605d805ab057d0550052304f704c9049c046f0442041603e903bb038d035f0331030402d702aa027c024e022001f301c60198016b013f011200e400b60089005b002d0000) else (0x61028813c023c40c2051027d10278124023c40a204f024e1028813c0934409e04d008f1028813c09b840a204f026d3c25f4f088d380dc05e028013c09404600753819c06e02f014009e04a00767817c09e00fcf02f814409fb409a045006dd026811401bb40a204d022dd028813408b34096045006dd026812c08bac0b604f025cf026812c017ac09e04d025e902481140139c09e049023e281940aa045c5026811400b8a0550268117140ca049022e28154092045a084be8211da084468008002080f80780380180083f80fc05e01ffe03f01b80bff80fc07602ffe04101f80be7612f9d847e761119d02e80f403e01e00ec06402a9d02e80f403e01e00ec06401af603b015806e6e12f9b847e6e1119b02d80ec03e01c00dc0640269b02d80ec03e01c00dc04c0169b02d80ec03e01b80c804c016e20310178047880c405e029c405e029008c101880bc053c406202f016e202f0168047101780b40532f096cbc2532f08fcbc23b2f088e202f013803f580bc05600b,0xbb30b850b570b290afb0acd0a9f0a710a430a2d0a1709b3094f092008f108c3089508670839080b07dd07af07810753072506f706c80699066a063b060c05f605e005ca05660538050a04dc04ae04980482046c040803a403760360034a033402d0026c020801da01ac017f0151012300f600c900b3009d00870071005b002e0000)) else (if page < 3 then (0xbf84b6fe129bf847efe11dbf8446040fe07b03bdf42f37d0a0df425b0207f03e81eff81ec0b603bfe07b03580eff81ec0d605bfe07d03d80eff81f40f605bfe07d03d81aef2171bc84be040fe07903bff03b815c06ffc0ee06701bff03b819c0affc0f207701bff03c81dc0affc0f2077033dc42c371097dc4223c40da069018c081f40e206dfa06d02680b7881b409a02dfa07103680b7e81c40da04dda06b02680b7881b40d602dfa07103681afc81a4092029e206902480a7c81c40d2029f20710348127c81a40ce029f20690338127c81c40d2067b084bec2129b0847ec2119b08447f817c09e01ffe05f02b813ff817c0b604ffa06102e8077e81740b604dc205d02d8077e81840ba05bf20590248067c81840b2019c20590248067c81840b2049f205902b8067081640ae049e205102680478814409e011,0x9d409be09a80992097c096609370921090b08f508c60898086a083c080e07e007b2079c07860757072906fb06cd069f06710643062d0617060105d305a405760548051a04ec04be049004620434040603d803aa037c034e0320030a02f402de02c802b202840256022801fa01cc019e01700142011400e600b8008a005c002e0000) else (if page < 4 then (0x30417e0b704fe082fc16e0afc105f82ec13f820bf05d82bf0417e0bb05bdf02f01760b20550268075f40be05e02ec16409a01d7d02f01760b205502680757c0b805b82c814c09601b7b02e016e0b2053025806dec0be05b82c814c09601b4041e20c1058f88304162091f105882a4123e20c105882a7041620a9048f882c415a091f106082c415b820b10568247041620ad054f682b41560a5eb05d82b4157d20a90528226c41520a5044f382dc1520a7e10608284123c20c1050826704142099048f0830414209de10508274123820a104e82470414209d04cf0830414209fc1050827c123820a104f82668413e099048e0828413e09da104f8274123820bf050827f7c17e09f047d8824411a089cf04f824411f9a0ad04e82373415a091046e482a4122089c904c82441130207d03c81c6040fe071030c081fc0f20418103f81e40c30207f03c81c6040fe07d020c081fc0fa0618103f81f40e30207f03e81e6fe17dbf85e6fe171bf8586fe14fbf8506fe13bbf84defe12f,0xbca0b9b0b6c0b3d0b0e0adf0a890a3309dd0987093108db08ab087c084d081e07ef07c0079107620733070406d506a606770648061905ea05bb058c055d052e04ff04d004a104720443041403e503b603870358032902fa02cb029c026d023e020f01e001b101820153012400f500c600b0009a0084006e00580042002c00160000) else (0x1fa0fb07582ee020f907b8367e41ee0e705bf883bc1ce0cf8083f41e20edfd07883b415bfa0f10768337f41da0eb056fe83b41d60cdf107683ac15be20ed0758337f41e20ed075c041f20f1074f883a41920a9e90738324153f20e907382a7e41e20e9073c041c20dd06cf0837c19e09fff070837c19ffa0dd0668277f41c20dd066fc83841b20c9e10688324123e20d10678247841a20cf048e8833c192091e1068833c193a20cf0668247b81bc0d0067832818c08ede068033c1940c6047013bb81bc0d0067831811c04eef06f833c09f9e0c7047813f7c19e0c7027e7832c11e04fdf067832c09fa20cf047813f7c1a20cf027f5833c19a0cbe90648314113b20c90628227a41b20c9062ec83441920c5d9064831c18bce0cf064831f0417c0bc05c02c014004080030417c0bc05c02c00810006082f81780b80500102000c105e02e01600a00206082f416204180830417e041c105f82840830106082fc143820bf0588106020c105f82c70417e0b1050e082fc17204180830417e0b9c105f82f40830106082fc17b820bf05e82c6fc1760b704fff830417e09f,0xcdd0cae0c7e0c4f0c200bf00bc10b920b630b340b050ad60aa70a770a480a1909ea09bb098b095c092d08fe08cf08a008710842081307e407b50786073006da06840655062605f705c80599056a053b050c04dd04ae047f0450042103f2039c034502ee029702680238020901d901aa017a014b011c00ec00bd008d005e002f0000)))) else (if page < 7 then (if page < 6 then (0x3f012609003e0043e012609003c00424c12007300878024c12007000870024c12006000866024c12004c00860024c12004000856024c12002c0084982400460109e049824003c0109c0498240038010cf062830409e045020f14189c5022404103fe07ffd03efd81efe40f3ee077f503af881c7b40dbd606be9034f3819f940cbbe05fdd02eec8167440a39a04dc9024e3811efc07f7a03db901cd880c6bc05f5602ba9014d3809e9404b420219f00fce8076640332601391008c7803e3401b120098083c41c20c18083e41c20c18083e41e20c18083e41e20e18083f41c20c18083f41e20c18083f41e20e18083f41f20c18083f41f20e18083f41f20f18083f41ea0ed8083f41f60f5,0x84e081207d607a7076b072f06f306b7067b064c061005d4058b0575055f05490534051f050a04f504e004cb04b604a1048c04770462044d04380423040e03f903e403cf03ba03a50390037b03660351033c0327031202fd02e802d302be02a90294027f026a02550240021001e001b001800150012000f000c00090006000300000) else (0xfe067024c0fc04ece04981cc09de00ce04981c009df80cc04981f0099e00cc04981c0099f80c804981f0091f00c804981e0091e00c804981c0091c00c80498180091980c80498130091f80c004981f0081f00c004981e0081800930398103801800930300103301800930260103f816c09303f00dbe016c09303c00dad812607301b7802d812607001b7002d812606001b6602d812604c01b6402d812604801b6002d812604001b7e02b012607c0167c02b012607801656024c0e602cf0056024c0e002ce0056024c0c002ccc056024c09802cc8056024c09002cc0056024c08002cb6056024c06c02cfe04981f8047f809303e008fe0126078011f0024c0c0023c004981000476c09301b008eb812602e011fc027812607800f78027812607000f70027812606000f66027812604c00f5b027812603600f57027812602e00f56027812602c00f7e027012607c00e7c027012607800e4e024c0e601cf004e024c0e001ce004e024c0c001ccc04e024c09801cc804e024c09001cc004e024c08001cb604e024c06c01cac04e024c05801cf804c024c0f0018f004c024c0e0018e004c024c0c0018c804c024c090018c004c024c080018b604c024c06c018ac04c024c0580189e04c024c03c018,0xe640e280df90dbd0d810d450d090ccd0c910c550c190bdd0ba10b720b360afa0abe0a820a530a1709db099f0963092708eb08af08800844080807cc07900754071806e906ba068b065c062d05fe05cf05930557051b04df04a30467042b03ef03b303840348030c02d002940258021c01e001a40168012c00f000b40078003c0000)) else (if page < 8 then (0x34819408bcc0d7ac0cfec0b601bbe05b00dfb02e816fb817c0afdc0b2057aa04500ad902a811798157e80f403bf407a02df405a01dfa03d01dfa03b00efa03b016c101e80efc80e4033e4072029e40520198203900cf901c80df901b8067901b80a6080e406fd404bd407be8097a80e79012fa039ea033cc04be80cf9019f6037019e50148096d01480967011f40320159602b005d601b005ec01e00b9600d005d600d005c7013801e3805c00f1c0120079c0120078a009002f40396fe03e012607c03c7f024c0fc073fc04981f00e7f009303c01cff81e009303f01c3f01e009303e01c3e01e009303c01c3c01260730387e038012607c0307c038012607803070024c0e6060f0070024c0e0060,0x86e084d08390825080407e307c207a10780075f073e072a070906e806c806a70687066706460625060405e405c305a2058205620541052d0519050604f204df04cc04b804a50492047f045f043e041e040b03ec03cb03ab038c036b034b032a030902e802c802a7028f0253022401f501c6018a014e011200e300a7006b003c0000) else (if page < 9 then (0x3dc1ce0a7ef073829fa41ce0a7f7074839f9418a0a5f50728317b41ca0c5f207503981c80a2eb073f583979c1cbe6093db049eb824f54127c80d4066032018a084fd05e8277f417a0adbd0568277f41820bdc105e82770417a0adfd05e82eef417609dbd05d82b70417a0bbf905c8267e41720a9b90548267e41820b9c105c8267041720a9f905c82dee416e099b905b82a7041720b7f405e02e01640a404a7a8297d417b7a0a5f505cdc8296f41735a0a9052d9824e6c1272e09395049d1824e4c1172608793042fd03c81d7b81cf5812c057ec0d602bda06b015fb03681af3811c04fdc0ce027d2067013f7034819f2811404bb40ca045,0x7be079c077a07580736071406f206d00694067f066a06550640062b0616060105b80596057405520530050e04ec04ca04a8048604640442042003fe03dc03ba0398037603540332031002c702b2029d02880273025e02490227021201fd01e801d301be01a90194017f015e014a0129010800e700c600a500840063004200210000) else (0xcb8635c6c5fbc685f9bf45d3bf05d1b50581b4c57f80030415a0a90500102fc08003f81f40dc05e01f00eefc07f03e81e80e205e01f00be5c06e01f00bc04600e8003e41ec0e506282e3fc1e40ef072033c1450007c83d81e40ea06c02a41450006102f01600a003e010007c03400e9d01e807c03c01d80a8035b00b704c824c123f80ed0738330159f80f104981f0081ca0c505e02e0127820be05e02e01020318003e41e80e70708324171f80ed05e02ec15409301d7f03f017c0bc05d824c075f20e10608264127fe0f10778390127e20ea06082c4156093e405602a014a093e505d82a0126081fe07e0300126081038f141ca0cdfe07c03c01c0093040f141ca0c9fe07e024c1200810388043a815c0ac055824ff81f80f80498204083500930146e02f013a093048fe838413e09d049f883bc1c80cf049ff838418209f049e282b01500a5049df02e016e0ae054024c06d550127900a804c024c113cc0ae054029c127b00b80500264127ea0e805802a414d7004001c40d806102780c005fc50668327d01820bb05b82901297004001c40d004f02480c005f7004001c40d006102780c005f6004001840bc05c0280082e416e0400140062fc07f03d01d80dc05e01f7c030011408604201e0081bc0be050027c134096a9050026412c094048f1409a049fd07c83d7bc1d60cbed07582afec1da0eb,0xfb80fa00f880f700f580f400f280f100ec60e620dfe0db40d6a0d210cbd0c400be90bad0b710b350af90ab00a590a0309ad0971093508ec08b00874082b080807bf079c0746070a06c1069f0663062705eb05af0573051d050504c9048d0451041503b1038e034502e1027d022601ea0193013d00f400ab00880066004400220000))))) else (if page < 15 then (if page < 12 then (if page < 11 then (0x68033014009c04882381140880427f03e81e409e04d01d80dee008003f81c40d804f02680c3f81f40f4079027813407c03c01bde01d80dc03e01d00c8033401900b005402801300910460213201820b904482181096004001840bc05c0248114041dac2020c103e01e2e008003881b80d004d0185f010007d03a01b00b803ceac70303501980c936037819c07c03801b80c802d2e03700f806002f011fa03600f807603001680a804801abf02000fe07303700fb0413a09a04c8233ab1c0c1c807903881a80d30006082f81780b80488102f007d03c81c4092019fe07903901c40dc06803201780a805001f00ec0600220097203881a80d202901100480140060027903b41cc0cd056828be41e20ee0760340161e20ec073834019e0b0054e782f813e09a04c8258123f80e006e83681a809cea06d033019608afe07c03dc1cc0d6e406a03301900b405602a00880256d03901a80cc0640116362fc82d806d8d8bf20ae0175fa2e882b0059978c6a0c00205d22d48288045740b4e0a201170237683800c1b68d5e0d606a01580a9b60d860d602b6b0343833809d6a0afe09800c72c38b83980cdcb0e060e403271637683900c9c08db20da02d6b0343833009960012008a043021002000a0030013b51cfc1e40f003901c3ab1cb41d406ae8071707501aabf022810c0840050018009a20cba0c802476b07c01e3b51d041e4072eae0f203971419c040e28138081dac1f807cd60689d5c687d1065fd0c65dcbc637,0x110b109b10460fe20f730f1e0eae0e650e010dc20d6b0d140cd50c710c270bb80b6e0b320ad90a820a38097b08ff08b6086d081707c10778073c070006910647061505e305b1057f054d051b04e9049d046b0439040703d503a30371033f030d029a024e021c01ea0191015f013a010800e300c0009d007800600048003000180000) else (0x2bf024c03a011006801ad3827812601ee82101060824c0f8078e004c024c04201f008d70278126090047eb1049d7e049806402200a004d6024c12007101880bff01e00ae056024c0f8031fc04981f00e00408e00ec03e01d00c8032e8030414209300c0042e8030414209300e0043ab1c0c0fa06d03300b7a01c0f57838012607902d0166e8030414209300f00436d1abc12607902c806788093020fe83941780b8054824f57824c0d40660327883a81d20c9049ee03341760ad04e824f1a02b812609002080c7e41e00b804982200e004800c741078024c0e1f009303c01a80cc064e820f804981e3f812607e03501980c99a0bb0500274127f20e505e02e015a093fc07002f014009d049f0037419809c049f141ca09304800425804d01e00c005a02a01271416e037fd07083781b80d00608283a01bb40e206f03200bed812003600875638197e8ba210007e83d01b8071036819808b0007f03e81b80d805e02d813407d0007e83e81e80cd06282f3e41d00e1067832418c088eac72d07b03c81dc0ea074039018c0a605171417603bfd07a83301900c504275638185c0100071032013c09a030014ce817407a01f00ec05401a9c04c024c120041010ff030012608103cf1418009303281038a0e5060024c081fc0fc0780380126081eac70307201e40d4069014c001e20ee0760340153fa0f905d82e0148093e2819409bd00dda06a0330193c41c80d4068833c18a084b4c09c00e5a604c0062d4027013001c00c7203501980c50548244113c009c04c024c04201f,0x11ba116e113c10f010a7106b105310070fbe0f680f2c0ee20e960e4a0dfe0de60d9a0d4e0d020cdf0c960c570c1b0bd20b860b230af10aa80a760a2d09f109a8095f092308e6088f086c081607ca079b07010691063a05e40557053404eb046b041403cb038f0352031502cc0273022901e001bd017e0128010300de009f00490000)) else (if page < 13 then (0x4b80dc03e01800bc05400e88014006002000880380111002800c004001100700323005801c008003201400446007002000c80580280088e017007802000e80500190007e83d01e20eb05dc001f20f607a0324171c20c105f02b41520408003f41e80dc06682b78417c09f04d025811db80bc04e826812808cce057024011e08a0437f030017e0b6057027bf817e0ba05b02b813dfc0c005f82e816c0ae8003841bc0dc0680282000e106f03701b00d0bc05002741340940464041fc0fc07c03801810107f03f01f00f00704001fa0f40760370179fc0c005f82e815c09ee805c02c01520a60447d03b81d80eb06502abb01b80d006683281190007c83d81e80e805c4001f20f607a03601710007c83d81d00d805c5f010007d03d01b00b9fa0fa07a03b01b80bc8003f41f40f407602f2e014009904b02501112803400c00520260045e010007903b01a00b1f80dd06d035019809c8003c41dc0ec0740343c41dc0ec0740340161fc0e006f83681ac09e8003841bc0dc06c0283a01b00d00648318111b00a004c8258128088d0058028012208e0446802c01400910470233401600a00488230111c20de06e03601a00a08003841bc0d80680282000f107703b01a00b0c804c02401120860426f028013e09a04b023ae01600a90530290111d00b805802a414c0a4fc07683a81c80cc0567602f01600ad0550233b01780b00568290119d80bc05802b41540a4cc056027011a08a0427803b41d40e406602b3601700990498247f41c209d0498247f41c20c104e824f8419e09f0498247f41f40f906e0307a083f012607c,0x124f11f811a1114a10f3109c10450ffb0fb10f680f1e0ed50e8c0e430dfa0db10d680d1e0cd40c8b0c410bf70bad0b640b1b0ad20a890a3f09f509ab0961091808ce0885083b07f107a8075e071506cc0682063905f005a7055e051504cc0482043803ef03a6035d031402cb0282023901f001a7015e012200e600aa006e00320000) else (if page < 14 then (0x3f41e80f10708334177fa0f907403841920c1be01fc0fa07902e00eef008003c81cc0d0038e705c02c01520a40447603341820ad05482777019a0c104e82681238209f04c8258128088c10568274126091fd06682741260918003f41f40ec05cfc8384132093048f0833413a093048ff03dc1cc0d605b5b02b81500a70435d02b81580ab0457502b81580ab0457302d815c0a70437f03f01f60da05d7f03f01f60ea06d7f03ec1d40da05d7e03e01ea0e406a4001fc0f406e02f010407c03c01c00c00411e03f813c07c02000f80680236004001c40c205e026808003b7407a02780ec06e01f00e8066c0080030817809e0490100066740ba03f816c07c03b01900763004901c008003201600a5f010007d03d015408a03c8c00dc04001900a004400f2c02680ec05e02d01480765c06e01f00c005e026005c001fa0f107703a019e0cd9601c40d803b01780b4049f20f107083241700b0049c700f605b01e008003a014d006483041520a0048823a3807d030808003a0140065b00f806d035019009802cbc02000f207603a01600717e04001fc0f407603700faf808003e81e80e806c01e5f010007d03d01d00b803c9701b807c030017809801d6004001840bc0580280082c008003081780b805802858010006102f01700b00209401a007003001480980492c03600f006002d01500925803c01800b40540240064a00700300148098048008bc02000f207603a01a00711002800c002200e0060022fc08003f81d80dc05e01f5f810007f03d01b80bc03e8f017807c02000f805801d1e02f00f804001f00d003a5c06e01f00bc0540260075c00e206e03601a00a0030b802000e206e03601a00a17004001c40dc06c03400c2e008003881b80d00500185c010007103701b00a0030,0x144a140113b8136e132412db12921249120011c41188114b110f10d31097105b101f0fe30fa70f6b0f2f0ef30eb70e2d0dc90d650d020c9e0c3a0be30b8c0b350ade0a870a3009d90983092c08d6087f082807d1077a072306cc0675061e05c70570051904c2046b041403bd0366030f02b80261020a01b3015c010500ae00570000) else (0xd5c1c5032eaf04981fc0be054027eec06d03581a98d816c0ae01b00bb5703300997e015802cd5c0ce0276c206a01536d83680b5970180040c680b601b63405700bb430320091b641c00da030016b2f030017404001d7e03c01d40e405e02c015a0aa05270833418209d049db026012604101cfc83d01820ad054824fe81820bb055024c0757e04001fc0ec05e02780dc05f8d01ec0b8053024c06dd041fc09303f6af070024c0c1ce0c105b827c126036fe04f024c08201ebf20e706082f8126036ed05702b015608ae2827812606500f7141ca09e049807b8a09e049815403d7804001e40ec05502280e26c0b603b00f8070037019001e740ba03f81ac07c03c01d80c801769c1e0093038708324152099049df82d30384126011006802f241820a004c824e000c105f02c01400408f00f806e01f00d006402200ee105e02741340940464b009a03c01780b4054029bc02000f207403881240331802c00dc04001f00c8052e0080038813c09a02f016c7009a03c0100074034014bc01fc0f207102480dc0332802480e00600290130092f008003c81d80e804901c4bc0f406e03601ac09402abf81e80dc06c03581280557f03b01b80d0067023009ac007f03e818409e01d008c700b803b010007c03a014b001fc0e206102c013c0417003f81f40e205001780b6000f1072833c18a0b0f006002b0126031017fe83e41ec0f107402e3e41c20de06e0340141f809303e01a80cc064f807002a4140099049fe033015a09d0498246f808003e81e80b8033,0x11881163111710e510a61081105c103710120fed0fc80fa30f7e0f590f1a0edb0e6b0e2f0df30daa0d610cfd0cb10c7f0c4d0c040bc80b7c0b400b030ac60a890a3209ce095d092b08ef0896085a081007ac0763070c06b5065e060705b00559050204ab045403fd03a6034f02f802a1024a020001b7016e012500dc0093004a0000)))) else (if page < 18 then (if page < 16 then (0x5c010007103701b00920450187c83c01c20c104981c0031f40c1055024c09804801d4001820be05c02c013a091e285c01f809304001c40dc04f02480c005b8d01ec0be05c02c812c036dc05001f00c005e026010004401c00888013c09203001780800320118003841820bc05c02c015e09ffd07903b41cc0ad0514001f20f607a03801be0d405c02625803b01800b404801d005df810007f038819c0bc03e01bcb80e206e01f00dc05e0290074001f20f2078833c15a0a2048c001fc0fa07303701b007c03cc705702a014fd80bb05682a8152091eac70303e81c40da066be02000fa07a0308154079e40e606682f015a0a90510246fc07f03d01b80ae04f01f00df5803301800ac03e81b408174014409c00e5e02b41540a904882331a02b8150037013e362e882b8150037013e3405702b007602bafc0900085e00fe07d03c818406e0198003f81f40e606e02e00f8079fc0fc07c8300144011e0617e07f039010007f03e81900bc05702780fafc08003f819c0ae04f01f4001840aa05002480f004001d0065c010007f03881b009e030008f5638185c00fe07d03881900a004901874037681f40da066016fc83c01400930380180031c08d5e093d6065d0e28130091ab838a04c0245d005102600317004001f40e206e02680c0023bb42f80f2078038010007d03d01c00d406601e0076fc08003f81f40dc05b02780fbe41ce0be05d82dc12c036b002000fe06102b8140040019e7c6ede283e41980c0050024c080018bf02000fe06e0358178076037bf02000fe07d037017807602feac70303e81b40cc04d8003081780a004d01e008003a01400657e088022810c084027812406002d010004400910028013c06002d01000440172e02780f807603001780b404dda8e07c0c2fc0fe07202000fe07d03301900bc04f01f4780bc04f01f008003e016008f0307201c80d40660324780fe06101f008003e01a0075f010007f03e81b00b803b8e00f004001d00d005002200b,0x169f163b15e5158f153814ad145413d81374131012c7125611ff119b113710d3107010410ff80fac0f550ef20e8e0e350e030dba0d7b0d2f0cf00ccb0c740c110bc80b2e0ad70a670a030983093708e108bc087d084b081907b5070e06aa065405f005d80574051004ac046003e3034902e50281026901cf016b011f00bb00640000) else (if page < 17 then (0x3a01920c105482901232803c81940600290135e00fe07903401840af2803400dc05e02d014c600b003700f80740332801b80bc05a0290046082f815a0990488102f007f03e81e4092037e820f006001c008174813009000c0042e9027813001e00c5d204f027003c01cba409c04c00700315541fc0ae03f00baaa833018004c0206af04981680ac054c905c0280132093e806082b41520a6fd07d03c41c20cd8083c418209303e5d00510240021abc1e00930385d0051027803d74014409c00e5b024c0ca036e06023de05f027c126091bc04d81e20c905b02c015209904001e40ec03e01c00de5c0ae03901b80c803e01b80c005e02d00900380097e07f02000fe07d03701900bc05401f00dc044012bf01fc0fa07903901b80cc06402f015007c0220095b02000fe076037017807c03801b80c802d0007903c41d00d406783141600a204275638185f02f007d03c81d80e203b01c4001c40dc06c02800f806002f013003a000fe07103381780a003e01800bc01d40078030010007403401400880380190007f02e010406e0300100074034014e406a03200dc05e02700900280090007f03881ac0bc05001f00c0057fc0fa04f01d80bc05a02000f8076fc08003f81f40d605e02780fafc08003f81f40ec06e01f00ee3c05702780f804001f00c803afc07f03c81c40dc05e01f00dec008003e81840bc05801000765c06e02080f805e02a008803b901680ac02200c80540140068f017807c03b010007c03a00e8003e81840bc05000e80640192e03881ac07c03b01800bc01d2e03700dc06002f014807c01d100278124060029010004401dfc0ec071030816009e03e0107e83e41e20d006783141600938f017807602000f805801d1002800b40400110070022f808003f81f40e804d01dde010007d03c819c06e0299601c40d603b01800b40497804001f40f205701b8066f008003f81e40e806801bee03600ec06e02f01680a6bf827012601c,0x164615fd15b31569151f14d5148b144213f813b9137a133b12fc12bd127e123f120011c41188114c110f10dd10ab10791047101810000fc40f120e6d0dc80d230c990c1b0b9b0b1e0aa10a2509a8093908c9085a07f60792072e06ca0666060205a0053c04d90475041103ad034b02e80291023a01e3018c013500de008700320000) else (0x2d80ec06e01f00e006e030017809803e019008c001820be05c02b41520a08003f81f20f407083581920b805b7f03f01820be05d824c075c505f02e016e0ae054024e000e106f03601920c1048dc025c07d03881b80ce04f01f00c005e011dc04f01f00dc05e02d01480640230007f037017808203e01d80e006002f010007c01dd58e060e607201980c92006e02800f806e02f01480800320110077f027812407c026010007c02c008003cd82500b603b00f806e0300148098011d58e0617e04001fc0ec06402f00ec05fb80bc03e01800bc04c02000f805801d0007903401840bc05001c0080032008ae05401fc0f207101f00dc05e0290077f03e81b80c205e02e01400760370104001fc0e206702f00dc06002f01563409d02b815807f03e80ec03e01de204f01f00bc05402000880380110007903b01d00d00300148098049fc0f206c02e010405a01f00e8047701b007c03c01b80bc05a02a014ff03e81d80dc04f01800bc04c01fba03e81b807603701780b4052014f006781fc0fa07102780ec05e02ddc03e01d80c005e02d01200380195c07f02780c005e02a010007c0350007f03b013c07c02f010007c0357007c03c01b807c03a01a00c803a2004f02480c005202000f8046f808003f81f40ca04501e00ee5c06e02780f806e02f0148047f41c80e106f033c182099049ce80fe07d01d80bc05a01f00eff03e81d00e206c02780ec03f1c01e007c03a014008802e7407f03580f807602d00d4d816c04101d80dc04c016b001fc0fa06102781340412801b80c005202400c801e5003701780b4052019008dc40ec071033813c0920269600f005e02d01200440172803400dc06002f01480925004901b80c005e02901247007602000e806402200be284d80ec04101d80dc02d7803f81f40f205801c00def008003f81e40e805801bdf010007f03e81d00d803bbe02000fa074030816c0771e02f010406e01f00c803a3c07f02780bc04001f00d5f00fa07a038818409b5541e00cc05101c0099e20cd05d82b4148091aaa0fc05602880f802caaa0c80600288090040aaa0ae051026005c018aaa0fe05102600fc018aaa0c0051027008001caaa0c0051027808001e,0x190a1873181c17ab175516fe16a7161c15ad150914bd143313b7133912b9123d11c0114310c710570fe40f750f050e960e270db80d480cd80c690bf90b890b1a0ab60a5209ee098b092708c5086e081707c00769071206bb0664060d05b6055f050804b1045a040303ac035502fe02a7025d021101c8017c013000e40098004c0000))) else (if page < 19 then (0x1820bc056028013a0930484001e20ee072033c18a0b0054824fab1c0c1c807f03e81e40e205e02780f8078037ba00e106082dc1500a0049824009e02d013007f58197438a055ba00ba049810407603701780a403e01d0076ae0e2833c1820be056828813e0918003841b80d806482801230006082f01700b0010807c03bb807c03c01b80bc05a02a0148033d01780b705902b41520948003f41f40ec070833757071416c0ae05401b809803e01800bc0520240076702c014009e04901800bc052008ba00a204e0260126041010e082dc15c0a804f824c06df00e00628304140099049f141820be05b82b8150093f807203341820ad054824c1239a0c105d02b815a0a9048822b8a0e106082ec1700b0050027c127c5c1fc093037813c05f9701740ae05600af341820a004e824efd174425c0e406a033018a0c105202440dc03e01780a801dc505702b012606e03280f807803b018003b8183c00e4070d5c1c5002f0307903c01c80700324e817406f03580f807803b0195f81fc08003f81f40dc06402f015006e02200f804a000f907b039c1c20c905c4001c20c105f02e013a040afc12e045021810806e01f00c005e026008801357824c0e6064ba00fc070030412601c00866832018209304881f40c205d0247020b0028813c08003081700a804f0268083a01cc0c105c02d815c0ad054f6030415a0aa054f5638184b80e206e03200f807603701800bc01d3605b01bc0ce03e01c00dc065b0c1fc0fc060824c10007f03e01c40c806102f012408a03e01800832e03f81f80c104f824c075abc2c00c8060824c10007d03081780a00480228082000fe07d03a01b80bc04d01f00ee5806c01e00c005a0290064001f20f606483141700b0054f403041700ad05481b80a003e01800bc0400110075f807403801920c103000b0050010b802000e206502801140617004001c40dc06502280c2c008003081780aa0450105fa2e883b01820aa01600a2fe08003881b80c205e0248114060020f907382f816e0b205480db5785c01fc08003881b00a004501800bec008003081540a004501063409d02e815c0ac03f81f407c03c01d80ca000e206e032811406e02f01480925006502280e00600290134e817407f03e80f807803b01900ab1a02d815c0a8013ca008a03801800a404c005,0x1a4d19f7198618ec185218201793172016c9166515f615a0155614af144013e71391133b12e41281121e11ad1161112210e610250f9a0f680f430ef70e930dee0d970d400ca60c740c1b0bab0b1e0abb0a7f09e5098108a6084d07a6073606df067b05d70564050d04b6045f04060388033202b2025b01ce015e0107009600570000) else (if page < 20 then (0x7f02d812607903b81a80c9c50780394126070c906282e01600a90530293e01cc0e405e02e01600ad0550290127c50bf03f81f80f006402d8126080038017809e01fb805b02c015c0ad05482441100868003c419e0c506082f01700b0049c001e20ee068032418a0bc05c02c01270007883241820b805b02b812604101880bf8a0d1067824c122070fe07c03901a00cf058024c102041ea07202dc1600a9052024c06dc507583981760b005682a4127abcba011e04f027012605e02a013c07c02000263407f03e419e0c104981fc08203e01d4001f20f1072033c18a0b0049c001fa0f907383901c20dd06282e01270007c83d01e00e006403141700a804c024f8a0e004981fc0be04fe2858012608003f81840bc050024008003a019fc07002ec14009d049f141ca0e00498182e804b012606c02280f006002d012001a000fd07d03d015809301d5d024c07597438a16004982000c205e028008003a011bf05a6088038412605001800800320110076af0bf039012608003f81e40e406e03201780a803efd07c82b4152093ed67410bf03f81f20cd062830412608003f81b80c805e02a00f806e022d5e0e404982000fe07203701900c205e02a014007c03700e8067841920c506082fc13e09104601079018a0c105d02d815c0ad054824c123c507083241600ac0548280138093048d7e097024c0dc04f01f00c005e0260026782f814009f049d7e049807c02200f00257e088024c0a0045018008003e01100657e04980bc03e00f0026082a4132093048c001fa0f107703901a00c5058024efc17804001fc0f2074033817807c038eac7030be039010007f03e81d00e40660320134079abc12607f02f815003fd58e0617007202000f2071037014009e04d0258117ab1c0cc680e4054824c0fe07903b81932e87142c009303f81f40c205e028013c040011eac703358197438a17004001c40c805002780c00538a0b805402801320930484001e20e406783141820ad049d7e057024c0dc05001f00c005e02d014808002200e00263408003c41c80cf062830417c0b8054024c09e03680030417c0ad05481031a039c1700b005682a4126036e060f504982040fe071eac70307202000fe07203881b80c805e02800f805e02d0074001e20e406783141820a9049ff03e017c0b805b824c06d5f812604f00f803c009abc2fe09304001fc0c205e02a014007c02000f803b57824c10007f03b81b80c205e02c01500a003e010007c01dac0cba1c5030814409f5f812605001b8080032014008803801800a0024041ea0e005e028013a093,0x1d531cfd1cc01c6a1bed1b481ad81a6719e9195e191418a4184117dd174316c3165f15e11556150c1474142b13ee136e131712f5126811db113410f810100f420ed20e550dd70d570d1b0ccf0c4f0c030bc70b560ad80a3109e5093e08be0824077d072706c3060f0568051e04b8046c03ab034702f102a501fe013d00f100570000) else (0x15541fa0f906683001440a004c824c080021008fe83341800930200084032011f806002e012609003f8130080030017fe83e01e20ee07603401800a90498100042011d6065d0e2814409e011e1060024c0fe04001880bc040011f106002e41600a904981fc0fa07902000bf0012609003f814008003001780831a04001fa0f907202e012607f01f80befc0f806002e012607f02000befc0c005c82a412607f02000bf8018009304801fc08002f01065d0e2838012607903081740b3974afc1c5088024c0a0030010007402200ee2024c0fe040017f0027813809301080464c0fe06f017eae0e2839743840018a0c105e02e0160093038013a5c09303f81b806c03001780a8017fc0fd07802e416e0930207f02f816c0ae04f824c0e004001d00da5c07102780dc06002f014807f1a071425c0c105b02b8150093038813c03ffa0f907083141820930488103f41c20de06803301920c5050024c12208efd06e0274126091fd07c03c01800930400103341800bc0498100042019008c400a003000e804401c008bf02f012608003f81e40e206e02f00dfe817c0bc04980eb5785801c009304001fc0f2071030817809e04d01070307202000fe07203881b80c805e028013c07c02f008803bab1c0cd6065d0e285c01c808003c81c40dc05001800bf8419e0c0049810004201d00cc600b00490148080032014d6065d0e280172e87142c009304001fc0c204f00f806758197438a05e01f00ec06e01f00e8067f81f80be05e024c075f20f6072838418a0b8fa05f02ec15409a01d5e010007d03c81a00b0038ee07583781a00cf066832012608ebf05c024c082031e2834019a0b005682a01260910477883901a00cf06403141760b0056824c12208ec680ae05601040633605b01fc0f203e01d80e006e026,0x148513eb1388130b1274122811b8112e10be103e0fda0f760f130ead0e200de30d9a0d6b0d460cc60c550bff0b820b1e0a910a2e09a40968091208af085807da079e06f706360582051f04c8049604160396034d030402bb026401f401b8014700b000710000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1330 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<9076 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank) i else 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002200000000002001000000050208000000000000000000010000000200020000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<9077 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<9077 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<9077 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<9077 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<9077 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<9077 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<9077 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<9077 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<9077 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<9077 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<9077 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<9077 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<9077 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<9077 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<9077 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<9077 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<9077 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<9077 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<9077 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<9077 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 50, refAt (1280+i.val)<9077 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1330) : refAt i<9077 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<9077, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1330) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<9077, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1330
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x469008ac1444022b02e1008ac119c022b0427008ac1094022b080d008ac273c022b01150112c1a5c044b012d0112c1654044b09ab0112c1e5c044b02d10112c0584044b00d30112c1c6c044b02b90112c1b64044b02b100f8404560f6201158234804560a22011580a78045602a2011583c3804560f2e011584308045602c20115808a81912038b013100e2c0264038b05a300e2c12640f5d0107820c8041e083a0107820d8041e091e010781b58041e082e010781708041e0b3a010780228041e0eda010782818041e0a0e010783d88041e0bc6010782348041e06ce010782888041e148e010782cc8041e0b36010782fa8041e0a12010782828041e0a76010782878041e0952010782118041e08420107820f8041e134a010780838071610de01c5817980716031601c580c780716038a02258154808960916022581838089607b602258395808960d2e022583578089611120225816780896025202258162808960496022580d38089611da02258112818ba038b076d00e2c140c038b050700e2c1ec4038b05e300e2c21bc038b02e100e2c1674038b0a4700e2c1434038b05f500e2c25dc038b077d00e2c071406a7036501a9c261406a7071301a9c292c092902f3852782942038b076d00e2c140c038b050700e2c1ec4038b05e300e2c21bc038b036b00e2c0b84038b059d00e2c0114038b05f500e2c1424038b050500e2c14ec038b04fb00e2c13dc038b0a4700e2c1434038b097700e2c1df4038b0a1900e2c1664038b059b00e2c0d9c038b050f00e2c290c038b04a900e2c107c038b060500e2c2204038b00bb00e2c2724038b017b00e2c0634038b09e500e2c1b9c038b070300e2c0d8c038b070d00e2c1f4c0af5010781b58041e05c20107820c8041e083a0107820d8041e091e010782ce8041e008a0107819b8041e083e010782fa8041e0a12010782828041e0a760107827d8041e09ee0107829b8041e09e6010783b68041e0a06010782838041e148e010782868041e12ee010783be8041e1432010782cc8041e0a1e010781738041e1486010782548041e0846010782108041e0962010780f28041e12fa0107852b8041e0cb2010785288041e0c0a010780bd8041e031e010784408041e0176010784c58041e020e01c584f2807160dce01c5838180716038a02f381b180bce0fa602f3824580bce0b5e02f3818380bce105208608083c1664020f05f50083c1424020f05050083c14ec020f076d0083c140c020f05070083c1ec4020f059b0083c11a4020f03670083c1444020f09a50083c0dac020f04170083c0b84020f059d0083c1434020f09770083c1df4020f050f0083c12a4020f04230083c1084020f041f0083c0aa4020f048b0083c0c1c020f0a1d0083c0f6c020f08830083c1c7c020f06af0083c1b9c020f07030083c1ebc020f01070179c1f4c05e705af0430401160eda00458281801160a0e004583d8801160bc6004582348011606ce0045828880116148e004582cc801160b36004582fa801160a1200458282801160a76004582878011605ce0045817080116084e0045820e801160836004582108011608320045823180116083e004581798011606a60045815a80116012e0045804d8011601220045825b801160b9a004581a1801160852004582588011612fa004581718011606d20045824780116134a004582238011606d60045836a801160cb20045820b8011614ae0045852c8011614a20045821b80116030a004580c78011603220045815c80116089e0045822d801160ec60045818a80116016e004580b280116101a0045837d801160f5e00458022812ce0e3e04b381dc802aa088f041f0223c0b84088f02f30223c1db4088f05030223c141c088f07b10223c178c088f03530223c026c088f05cd0223c0ad4088f00970223c12dc088f0a470223c143c088f05990223c0b9c088f04b10223c25f4088f03690223c1064088f04630223c162c088f00910223c0d0c088f02750223c0a2c088f0a5d052640da6050a07c081a9c17d406a70a4701a9c143406a7076d01a9c0bcc06a70a5b01a9c142406a7050501a9c14ec06a704fb01a9c13dc06a7050301a9c141c06a702e101a9c12a406a7041f01a9c295406a702a901a9c28ac06a702c101a9c0d4c06d303690223c1f04088f079d0223c017c088f00670223c015c088f08830223c1d44088f04b3042940d4e08c60353852380d4e05ce0353820c80d4e0b320353816080d4e08c20353815480d4e0bea0353828680d4e0eda0353852d80d4e004a0353828480d4e0a0a0353829d80d4e09f60353827b80d4e0a060353828380d4e12ee035383be80d4e0b36035381b380d4e0a1e0353852180d4e05c20353825480d4e08420353821280d4e083e035382ce80d4e06a6044781838111e00be044780068111e00ce0447802b8111e1106044783a88111e10a6044782598111e1372044781b58111e05760447820b8111e124a044784e48111e139e044780bb8111e08a20447834a8111e0536065a81a9c0b8406a7059d01a9c0cdc06a7041f01a9c17d406a7050901a9c141406a7053b01a9c13ec06a704f701a9c14dc06a704f301a9c1db406a7050301a9c141c06a70a4701a9c143406a7097701a9c1df406a70a1901a9c290c06a702b301a9c107406a7041b01a9c106406a7085f01a9c10f406a7044701a9c0d4c127b0903049ec02e4127b0153049ec1d5c127b0181049e428ae0bea0a2b8523828ae0a1a0a2b83b6828ae05e60a2b852d828ae14aa0a2b819b828ae083e0a2b8284828ae0a0a0a2b829d828ae09f60a2b827b828ae0a6e0a2b8279828ae0a060a2b8283828ae12ee0a2b83be828ae14320a2b8521828ae05660a2b8170828ae09520a2b820e828ae08360a2b820c828ae10c60a2b8530828ae091e0a2b852f828ae0b3a0a2b8215828ae14560a6381838298e087a0a6382238298e06a60a6384818298e01720a6380a98298e0eae0a6380c0824f214c302a90530c12a414c3041f0530c1f0414c30a610531c298c060d) (ReplayFast.packedGroup 3 0x11585028045604ea011582ea818d2020f02e10083c1064020f041d0083c106c020f048f0083c1674020f00450083c1db4020f05030083c141c020f0a470083c1434020f05f50083c25dc020f077d0083c1664020f059b0083c0d9c020f0a430083c0dac020f0107008ac12dc022b0115009ac2944026b0799009ac2724026b042b009ac0aec1425011581ec8045606d601158170804560b3a011583b6804560a0601158283804560bea011584bb804560b32011582cd8045606ce01158284804560a0a0115829d804560a1a011580c780456022a013583d7804d610e20135809a808960ed60225850680896058a022580878089609be0306808ac0644022b018f008ac0f64022b0417008ac1ec4022b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1158284804560a0a0115829d8045609f60115827b804560eda01158281804560a0e011582868045612ee011583be804560b36011581b38045614860115815980456084e0115821280456083e01158528804561392011582158045605760115805d80456016e011585128045610a6011584e78045604fe011580d68045603ea0115825d8045603be) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1158523804560a1e01158231804560b32011581738045605c20115820e80456083601158247804560b3a0115808380456145a011582c580456096201158022804560bea) (ReplayFast.packedGroup 0 0x4560832))))))
def a0 : List (Nat × Nat) := [(34,0x18009304801fc08002f), (131,0x3f01f00c004981fc08002f), (138,0x5f81f00c004981fc08002f), (226,0x7563819ac0cba1c50b802000f2071032013c05e029), (436,0x4041fc0f90788300144011)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2690095c23b40257014f0095c08940257063b0095c0b14025701a50095c182c025703bf0095c0c1c025706c90095c1dbc0bb9003f82fa800fe0a12003f8282800fe0ec6003f80c7800fe030a003f8170800fe0b3a003f82cd800fe0b32003f83b6800fe0a06003f8283800fe0f62003f8294800fe08d2003f81b3800fe0a22003f84bb800fe0a3a003f80b4800fe1166003f80f5800fe015a003f801f804ae0772012b81df804ae10c2012b80a881c7a006f0115001bc062c006f02e1001bc1064006f041d001bc106c006f048f001bc1674006f0107001bc28b4006f0045001bc291c006f059b001bc1664006f076d001bc140c006f0507001bc1ec4006f0529001bc1434006f05f5001bc25dc006f077d001bc11a4006f0367001bc1444006f02e7001bc290c006f0467001bc118c006f00370095c169c0257012b0125c1474049706d70125c05a40497007f0125c07ac049702bf0125c1184049706ed0125c216c049703150125c0d94049709850125c0424049706a50125c011c0d4501eb82cd807ae0b3201eb83b6807ae0a0601eb8283807ae0f6201eb8294807ae08d201eb81b3807ae0a2201eb828e807ae083201eb8287807ae08c601eb8173807ae0b1601eb8258807ae0a1a01eb82fa807ae095201eb820f807ae111201eb83d7807ae0baa024a8095c00dc025700b70095c291c025705a70095c04540257018f0095c060c025701810095c10640257050f0095c118c025705990095c0b9c025702e10095c10740257041b0095c123c0257059d0095c041c02570a2d0095c162c025704b10095c0114025703370095c107c025705f50095c1424025705050095c14ec025704fb0095c13dc025705370095c13cc0257076d0095c140c025705070095c1ec4025704690095c0d9c025705110095c28640257059b0095c143402570a430095c12a4025704650095c109c025704210095c11bc025702690095c151c025708ed0095c053c0257012b00f5c222403d7022500f5c18ec03d701eb0132c0b1404cb01a50132c182c04cb02d70132c0c1c04cb04370132c043404cb02f30132c1d4404cb028b04f840896059e02258203808960c6a0225815a826ea03d702b700f5c1db403d7050300f5c141c03d707b100f5c11a403d7036700f5c144403d7059b00f5c166403d708ed00f5c167403d7050f00f5c0acc03d7063b00f5c1a5c03d703bf00f5c07ac044b05b90112c01c4014101eb83b6807ae0a0601eb8283807ae0bea01eb8284807ae0a0a01eb829d807ae084e01eb8211807ae0ed601eb821d807ae087a01eb8252807ae060e01eb80f580896021a02258329808960c0a07508095c063c0257012b0112c033c044b063b0112c1c64044b010f0112c0ab4044b00710112c01b4044b076b0112c124c0ea90037808a800de031e003780c5800de083200378523800de0a1e00378231800de0b3200378173800de05c20037820e800de083600378247800de0b3a00378083800de145a003782c5800de096200378022800de0eda00378281800de0a0e003783d8800de0a1a003782fa800de12ee003783be800de08d2003781b3800de0a22003782cd800de0a1200378282800de0a7600378521800de056600378254800de139e0037801b8089604ca02258431808960f5e02258112809d604e60275821a809d605ae02758446809d604ea02778237809de11da027780a7809de0256027780d2818ea04eb02d7013ac273c04eb04b1013ac11a404eb0427013ac107404eb0425013ac107c04eb0471013ac1b7c04eb01f1013ac0a0404eb06bd013ac0b3c04eb047b013ac11e404eb080503aa40996148602658523809960eda02658281809960a0e02658286809960bea026584bb809960efa026580228099608320265820e809960836026582478099605c2026582ce80996020e0265851680996022a0265801b809960a1e02658231809960b3202658173809960b1602658258809960b36026583d8809960a52026581608099608c202658132809d604ea027782ea809de05e6027784f8809de04ee06348179c077c05e701e502564099608c6026585238099605ce0265820c809960b32026581608099608c202658521809960eda02658281809960a0e02658286809960bea026584bb809960efa0265802280996083a0265820d80996091e02658170809960b3a0265808380996145a0265808a80996006e026584e780996031e026580bf809960a1e026582c5809960962026583d88099608d2026581b3809960a22026582cd80996084e026582128099608de0265813f8099604d2026584768099603e2026580a7809960562026580ea80996068602658179809960792026581e5809960e5a026582dd80996096e0265815a8099604ca06348179c069405e706af0179c18ec05e703c10179c0f0c05e702cf0179c16ec05e702b5031a406960eda01a58281806960a0e01a58162806960c1601a581838069607b601a58086806960d2e01a583a880696059e01a58145818da006f09cf001bc062c006f0419001bc143c006f0463001bc1664006f02e7001bc162c006f04b1001bc166c006f076d001bc140c006f0507001bc1ec4006f0529001bc1434006f05f5001bc108c006f0421001bc10b4006f042f001bc0894006f02c1001bc1184006f0275001bc19cc006f027f001bc09a4006f028b001bc190c006f0365001bc0b1c006f0985001bc1254006f06a3001bc0aa4006f02c5001bc00dc034b030700d2c06940c59027584e7809d608d2027581b3809d60a2202758159809d6084e02758212809d60a3a027582ea809d605e602758125809d605ba027580f8809d60976027580ef809d604ea06348179c0ac405e7007b0179c04d40685024b80698092e0276024b838d8092e0686024b81698092e03be06348112c1db4044b050d0112c17d4044b04a90112c218c044b07af0112c1bb4044b06ff0112c0c54044b03650112c2614044b01090112c1a94044b00470351404ee01a6013b809d81c6a026b01df009ac09d40c21) (ReplayFast.packedGroup 3 0x3f8409800fe0ce6003f82c9800fe056a003f83b1800fe096e003f805b800fe00da09ba801bc0114006f0337001bc107c006f05f5001bc1424006f0505001bc14ec006f04fb001bc13dc006f0537001bc13cc006f076d001bc140c006f0507001bc1ec4006f0469001bc0d9c006f0511001bc291c006f0a19001bc1664006f059b001bc143c006f050d001bc0b9c006f0a43001bc0b84006f0467001bc1074006f041b001bc1064006f0463001bc123c006f059d001bc041c006f0a2d001bc12c4006f058b001bc0454006f0181001bc0614006f018f001bc00dc007f042b001fc0ae4007f045d001fc114c007f045f001fc0d0c007f0763001fc0c54007f0077001fc02dc007f003f0095c11bc0257))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3f8281800fe0a0e003f83d8800fe08d2003f81b3800fe0a22003f8523800fe0b36003f82cc800fe08de003f8476800fe066e003f820f800fe0bea003f8284800fe0a0a003f829d800fe09f6003f827b800fe0a6e003f8279800fe1432003f8287800fe0a1a003f8173800fe1486003f820c800fe08c6003f8258800fe0b16003f8134800fe050a) (ReplayFast.packedGroup 0 0xfe006e003f8243800fe0eda))))
def a1 : List (Nat × Nat) := [(27,0x1f00c004981fc08002f), (31,0x12e07e83c41d60c004981fc08002f), (154,0x3f41e20bc05682a8148091), (157,0xbf81e80dc06b027813405a02a), (245,0xe285fc1e20ea060024c12207a037012008002a), (377,0x1e20c50588294126091)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x10783be8041e1432010785218041e05c2010782548041e084e010782118041e084a010783498041e0d22010783c58041e05b20107816e8041e02d2010782068041e02ce010782088041e06d6010784e78041e10c2010782438041e08a6010780ac8041e03e6010783b58041e087e010781018041e03da010784408041e055a0107823d8041e1316010783258041e0e16010783458041e050e010784378041e0296010781b28041e022a049e801fc108c007f02bb001fc02e4007f00b7001fc1dac007f07a304e740076008a001d83b6800760a06001d8283800760f62001d82fa800760a12001d8282800760a76001d827d8007609ee001d8523800760a1a001d84bb800760efa001d82348007606ce001d8288800760b32001d82cd800760a1e001d85218007605c2001d82548007608ce001d82118007608c6001d821280076083e001d82378007611da001d801f80076020e001d811280076139e001d81188007606d6001d8125800760576001d805d800761426001d842980076089e001d8228800760c0a001d82a6800761096001d81a180076062a001d82a58007606ca001d818380076046e001d811980076130a001d840e800760536001d800e809960c9a08628125c1ec40497077d0125c0b84049707a50125c1efc10c102318523808c60a1a023182fa808c60eda023184bb808c60a0602318283808c60f6202318234808c606ce02318288808c60b36023182cc808c608de02318476808c6007e02318112808c6139e02318083808c6006e0231819b808c6083e02318284808c60a0a0231829d808c609f60231827b808c60a6e02318279808c60bc6023183be808c6143202318521808c6084e02318212808c6090e02318229808c604fe023180f9808c60c82023180f8808c6057602318143808c6050a023180ea808c60d26023181b2808c610de02318386808c6080a02318204808c6092e023180a5826ea044b077d0112c290c044b00b70112c1a44044b07bd0112c05ac10c10107801f8041e0eda010782818041e0a0e010783d88041e08d2010781b38041e0a22010785238041e0b36010782cc8041e08de010784768041e066e0107820f8041e0bea010782848041e0a0a0107829d8041e09f60107827b8041e0a6e010782798041e0bc6010782868041e12ee010783be8041e1432010785218041e0906010782408041e020e022581b58089604d2022583f68089604de02258437808960e1a022581a18089606c6022583938089602960225809580896016e0225847280896081209ba8095c109c025704250095c273c0257045300f84041e0f62010783be8041e1486010781708041e084a010783cc8041e139e010785078041e0576010783d28041e0f7e0860801fc1db4007f0503001fc141c007f07b1001fc11a4007f0367001fc1444007f0a47001fc166c007f0599001fc11bc007f08ed001fc00dc007f0045001fc143c007f050d001fc0b9c007f02b3001fc1074007f0419001fc118c007f0181001fc062c007f003f0083c0dac020f01070095c12c40257058b0095c04ac044b02250118c273c046302310125c1544049709e10125c1d240497026b0125c0a44049704d30125c0d8c049703650125c1144049708af0125c0c54049702a90125c01840f3902318022808c6066e0231820f808c60bea02318284808c60a0a0231829d808c609f60231827b808c60a6e02318279808c6148e023183b6808c6143202318286808c6148602318159808c605c20231815a808c603ca0231825b808c600da023184dd808c605760231805c808c61426023183b5808c6085608f68112c291c044b050f0112c0114044b00370112c041c044b05990112c12c4044b04190112c118c044b02e70112c162c044b012b0112c00fc044b036b0112c0644044b01850112c17d4044b05090112c1414044b053b0112c0acc044b02e10112c12a4044b04670112c1074044b05a70112c02dc044b03e30112c1b6c044b090b0112c1b84044b03bf0112c2034044b08990112c218c044b02d30112c08c40c9d012b8234804ae083e012b83f1804ae03be012b8136804ae04ce06348083c00fc020f036b0083c0644020f018d0083c05ec020f076d0083c140c020f05070083c1ec4020f04690083c0d9c020f05110083c291c020f059b0083c1664020f046f0083c23b4020f00370083c0114020f03370083c107c020f05f50083c1424020f05050083c14ec020f04fb0083c13dc020f05370083c13cc020f05e30083c1434020f09770083c1df4020f0a190083c143c020f0a430083c21bc020f012b0083c041c044b02b50112c1c34044b00990112c12dc044b09e70112c1d8c044b01650112c0694044b07030112c116c0fad01a582fa806960a1201a58282806960a7601a5827d8069609ee01a583b6806960a0601a5828380696095201a5820f80696062a01a580d2808960c0a02258374808961102022584f28089600a2030680d2c0dac034b046f00d2c12a4034b046900d2c119c034b046300d2c107c034b036500d2c152c034b089100d2c218c034b024700d2c08c4034b055300d2c06a40c99012b81b5804ae008a012b82fa804ae0a12012b8282804ae0a76012b827d804ae09ee012b83b6804ae148e012b8287804ae0a1a012b8170804ae083e012b815d804ae0176012b805b804ae1426012b8429804ae139e012b8227804ae0c0a012b81a1804ae06ca012b84c281c42007f0181001fc1db4007f0503001fc141c007f07b1001fc11a4007f0367001fc1444007f0a47001fc166c007f0599001fc11bc007f08ed001fc00dc007f0337001fc107c007f05f5001fc1424007f0505001fc14ec007f04fb001fc13dc007f0537001fc13cc007f05e3001fc1434007f0a43001fc109c007f0425001fc00fc0257086f0095c0454025701070095c0aec025700b70095c273c025704530095c09fc03e501158386804560132011584e3812da020f018d0083c0604020f05f50083c2864020f09bb0083c101c020f056d0083c12640f5d) (ReplayFast.packedGroup 3 0x5030112c141c044b07b10112c178c044b0a190112c143c044b050d0112c12a4044b04270112c108c044b076b0112c10fc044b02030112c09ec044b01ed0112c2204044b02ad0112c11ec044b047d0112c073c044b098b0112c26ec044b04b70112c1a2c044b02b50112c0264044b008f0112c0ac4044b05cd0112c27b4044b03430112c1544044b070b0112c113c09a5010782fa8041e0a12010782828041e0a760107801b8041e148e010782cc8041e08d20107820f8041e003a010782388041e007e010781668041e0b36010783b68041e0a06010782838041e0f62010782948041e06ce010782888041e0a3a0107819b8041e09f60107827b8041e0a6e010782798041e0bc6010782868041e12ee))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4bb00efc077c03d7086f00f5c04dc03d7089100f5c191403d7086300f5c0b1c03d7011700f5c174c110501df82cc8077e0a1e01df81738077e083201df82318077e0b1601df80ef807ae140a01eb815f807aa044b09cf0112c0cdc044b041f0112c17d4044b05090112c1414044b053b0112c13ec044b04f70112c14dc044b04f30112c1db4044b) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x19100efc166c03bf059900efc1db403bf050300efc141c03bf07b100efc14a403bf046900efc0d9c03bf051100efc147403bf05e300efc12a403bf041f00efc0ac403bf) (ReplayFast.packedGroup 0 0x3bf050f00efc181403bf036500efc06b403bf))))))
def a2 : List (Nat × Nat) := [(14,0x3ac18009304001fc08002f), (31,0x18d01f20e704981fc07e02f), (131,0x5f818009304001fc08002f), (138,0x7e83e41e00c004981c406202f), (149,0xfd07d02a812603a), (210,0x5f023c0fc07c83ac19e0c0056827012609103d01c40bc054027810007c004), (239,0x7142fe0ea06002ec15c0ab04f824c12208003e81e80dc040), (274,0x38a12e07c839c1800bf04982440dc04001f00e806c02f), (293,0x35785f81c809304001fc0fa06e032015009e03e)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1b5827d806d609ee01b5829b806d609e601b58523806d60eda01b5850c806d60b3201b58287806d60a1a01b58173806d6056601b58234806d60fc601b584f0806d6068601b583e4806d6056a01b580f2806d60f1e01b5825b806d60f9a00748083c0014020f00b70083c0074020f02e30083c00dc020f00450083c1db4020f05030083c141c020f07b10083c178c020f05f50083c291c020f0a190083c25dc020f05990083c1424020f05050083c14ec020f050f0083c1434020f02e70083c0acc020f04690083c107c020f00890083c044c020f05cd0083c1f8c020f09e10083c0ad4020f01e50083c041c036b090300dac10fc11ed011382fa8044e0a12011382828044e0a760113827d8044e09ee011383b68044e0a06011382838044e0efa011381708044e0342011382628044e0ea2011383048044e0c0a011383748044e062a011384f28044e143a03068083c12dc020f008d0083c022c020f05f50083c1424020f05050083c14ec020f076d0083c0acc020f03430083c1f24020f03df0083c0ecc020f072d0083c1ebc020f08a30083c1c84020f076b0083c0adc095500058523800160b4e0005800e8001605c60005801b80016008a0005819b80016083e000582fa800160a1200058282800160a760005827d8001609ee0005829b8001609e6000583b6800160a0600058283800160f62000582f1800161432000582cc800160a1e000582868001605ce000581598001605c20005823480016084e0005820e8001608360005821080016083200058329800160cc200058302800160b720005821f8001606ca000580d080016032e000582e68001613da000581b5800160962000583f18001613c200058243800160686000583e480016056a000580f28001605e6000581ef80016096e0005821b8001607660005822f80016062a0005803a80016011600058046800160d3a00058396800160fd200058169800160f5e0005828c800160c6e0005803580016000a01078167818f200eb00b7003ac290c00eb041d003ac106c00eb0419003ac1e3c00eb0a3d003ac01ac0a31003f81d9800fe083a003f820d800fe0832003f80bf800fe0302003f83f4800fe0f1e003f803581462003b0037000ec0114003b0337000ec107c003b05f5000ec1424003b0505000ec14ec003b04fb000ec13dc003b0537000ec13cc003b0a47000ec166c003b0599000ec1db4003b0503000ec141c003b07b1000ec14a4003b0469000ec0d9c003b0511000ec2864003b050d000ec290c003b02b3000ec0b84003b041d000ec106c003b0419000ec0074007f0471001fc1474007f003f003ac041c00eb0181003ac061400eb018b003ac06d400eb05a7003ac05a400eb007f003ac168400eb00750089c044c0373066100dcc16e40373043f00dcc09ec0373075500dcc0ab40373068b00dcc00a4037303a9028c401d6066e0075820f801d60bea00758284801d60a0a0075829d801d609f60075827b801d60a6e00758279801d6056600758254801d6084e0075820e801d608360075820c801d6110200758329801d6131600758020801d60d160075833f801d60a320075803a806e600de01b9825b806e61222076a80dac041c036b018b00dac05ec036b05f500dac1424036b050500dac14ec036b003700dac291c036b059900dac11a4036b041f00dac0074036b047100dac00fc036b004500dac13ec036b04f700dac1db4036b050300dac141c036b050d00dac25dc036b077d00dac2864036b050f00dac0b84036b04a900dac273c036b01b900dac044c036b088100dac06d403d7075100f5c1ba403d7030700f5c077c03d7031500f5c287413c901df84e78077e0c1201df82288284a036b033700dac107c036b05f500dac1424036b050500dac14ec036b04fb00dac13dc036b053700dac13cc036b076d00dac2864036b050d00dac262c036b018b00dac140c036b050700dac25dc036b077d00dac12a4036b098500dac285c036b098900dac0aa4036b005500dac1e74036b05c504414044e0eda011382818044e0a0e011382868044e0bea011384bb8044e0efa011382878044e0846011382128044e0c0a011382a68044e1372011381b28044e060e011381548044e036a011384c28044e0f420113824a8044e062a01138089821820373010700dcc0604037305f500dcc14240373050500dcc14ec0373003700dcc291c0373059900dcc11a40373041f00dcc00740373047100dcc00fc0373004500dcc0cdc037304fb00dcc13dc0373053700dcc13cc0373076d00dcc140c0373050700dcc1ec4037305e300dcc28640373050f00dcc143403730a4300dcc0acc037302e100dcc0894037305b900dcc1994037301df00dcc06e403d709c700f5c12dc03d707cd00f5c26ec03d7009900f5c173403d7028503f1406e6139e01b98170806e6056601b98523806e6148601b98022806e6006e01b982cc806e608d201b9820f806e6003a01b98238806e60bea01b98284806e60a0a01b9829d806e6007e01b98083806e6030201b98112806e60b7201b98332806e603be01b98229806e6090e01b98286806e60eda01b98287806e60c0a01b981b2806e6130a01b982cd806e60a0601b98283806e60f6201b98294806e606ce01b98288806e60a3a01b984bb806e60efa01b98254806e6084e01b98211806e6083a01b98210806e6084a01b981a1806e60dbe01b9803d806e603e201b9816e806e6027601b98431806e60dda01b9818a806e6138601b98183806e6037201eb8225807ae091601eb8264810da03bf0a4700efc143c03bf004500efc181403bf036500efc273c03bf010700efc064403bf059900efc11a403bf041f00efc007403bf047100efc0b3403bf059b00efc1db403bf050300efc141c03bf07b100efc14a403bf036700efc144403bf051d00efc290c03bf02b300efc0b8403bf046700efc109c03bf042500efc0dac03bf06d900efc058403bf01df00f5c07c403d7044f00f5c114403d7034300f5c0c5403d705e500f5c045c0c89) (ReplayFast.packedGroup 3 0x10782388041e0b7202248002c0074000b00370002c0114000b03370002c107c000b05f50002c1424000b05050002c14ec000b04fb0002c13dc000b05370002c13cc000b076d0002c140c000b05070002c1ec4000b05e30002c291c000b050d0002c25dc000b077d0002c2864000b050f0002c290c000b02e10002c12a4000b04270002c108c000b00b70002c0014020f010700dac06d40373086f00dcc0684037304c500dcc1d440373060900dcc04540373060500dcc1ba40373031500dcc26ec0373088100dcc0c1c03730a1500dcc0ab40373076b00dcc10fc03dd01b58083806d6016e01b5800e806d605c601b5801b806d6008a01b5819b806d6083e01b582fa806d60a1201b58282806d60a76))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x10782818041e0a0e010783d88041e0bc6010785238041e1432010782cc8041e0a1e010782868041e1486010781598041e05c2010782548041e08d2010782138041e084a010784378041e0342010782628041e0ea2010782298041e022a010783028041e11020107805d8041e13160107833f8041e0562010780f88041e03ea0107813f8041e0cca) (ReplayFast.packedGroup 1 0x10780028041e139e0107800e8041e006e010780228041e066e0107820f8041e0bea010782848041e0a0a0107829d8041e09f60107827b8041e0a6e010782798041e0eda))))
def a3 : List (Nat × Nat) := [(2,0x18009303f810007602f), (14,0x18009304001fc08002f), (31,0x2bf05fc12604f01f00ec06002f01680a403a004), (58,0x57e097024c0fe04f01d80d806002f01680a8052004), (131,0x4b81e00c004981fc08002f), (137,0x23c0f9067830012609104081fc0e2054027810007c004), (239,0x3f81c20be04e824c12203a)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ad00f8c26e403e3061d00f8c081c03e301ff00f8c08cc03e304d900f8c1dac03e3062900f8c1ad403e309bf00f8c0a6c03e3077500f8c03dc03e3006100f8c0e0403e308cb01c3403de148e00f78286803de13b600f78521803de03e200f781c0803de0bda00f781b8803de01ee0203808b8237203e303e100f8c02dc03e30a4700f8c143403e309db00f8c001403e3050f00f8c0b9c03e302e500f8c0b8403e3046300f8c232c03e3009300f8c0e1c03e3037500f8c03f403e307bb00f8c031c03e3092b03b8407ae016e01eb8523807ae0a1a01eb84ed807ae148601eb8015807ae00a201eb840f807ae024601eb80bd807ae0f3201eb82f6807ae070e01eb807e807ae0d9609d880f2c107c03cb04fb00f2c13dc03cb000500f2c26c403cb07ab00f2c0ebc03cb01e100f2c291c03cb050d00f2c0b9403cb0a4300f2c0acc03cb02e100f2c119c03cb046500f2c106c03cb046300f2c273c03cb08f900f2c07dc03cb02bb00f2c07ec03cb076b00f2c214c03cb03d100f2c00c403cb002b00f2c014403cb068f00f2c013c03cb004d00f2c022403cb017b00f2c21dc03cb067700f2c158403cb069300f2c1a4403cb03ed00f2c0fc403cb029900f2c0b7403cb077100f2c27d403cb075900f2c14c403cb077500f2c0ac403cb03e500f2c19fc03cb06b700f2c024c03cb094b02924041e083e0107827d8041e09ee010780028041e1362010783d58041e03c2010782228041e053e010785238041e0a1e010782868041e1486010781598041e05c20107820d8041e020e01e580898079613b601e5849c807960b2e01e581d78079603d601e5805d80796005601e580288079603ca01f184e7807c611f201f180fb807c6003a01f183b5807c6009a01f180bd807c607a201f18018807c60e5201f18349807c60cee01f18162807c605b201f1814c807c60c8e01f18324807c604c201f1821a807c60dba061a80f5c26c403d701e100f5c111403d7029f00f5c119403d7042300f5c118c03d7042500f5c107c03d7085300f5c177c03d701ad00f5c087403d7073300f5c187403d7043100f5c10cc03d701ff00f5c1fac03d706e500f5c11fc03d70479030c40796016e01e58523807960a1a01e584ed80796000a01e582228079605ce01e5852180796005601e5802880796007601e5840f80796118a01e580918079602f601e5816c807960f3201e584908079606ea01e5836580e1a0227041f0089c13ec022704f70089c0014022709b10089c1eac022701e10089c291c0227050f0089c1434022702b30089c0734022706050089c0874022704f10089c214c0227044d0089c115c022707750089c273c022707d10089c1f240227003b0089c0144022708c70089c20bc0bdd0107820f8041e09f60107827b8041e000a010784d88041e0f56010780f08041e088a0107814f8041e148e010782868041e05ce010785218041e0566010782348041e08b2010785198041e090e010784e38041e09b20107810e8041e0442010784ed8041e14a6010781548041e0bce010782ef8041e075e010780158041e003a010780278041e009a010780588041e02f6010780838044e139e011384e88044e03ee0113816e8044e04fe011383b58044e0922011383948044e05b20113816281392020f04fb0083c1dd4020f03e50083c1f24020f003b0083c1c54020f04e10083c0b1c020f02dd0301400760d1e001d840f800760062001d84e78007603ee076a8002c291c000b050f0002c1434000b02e10002c17d4000b05090002c1414000b076d0002c14ec000b05990002c140c000b09770002c2864000b05070002c1ec4000b05e30002c0114000b00370002c0074000b02e30002c041c000b00890002c00140227086f0089c13140227011300f2c294c03cb044900dc40016020e000580458001603020005800280796003a01e5817180796006e01e5802280796148e01e582cd807960b3201e583b6807960a0601e58283807960f6201e58294807960a1a01e582fa8079612ee01e583be8079608d201e581b3807960a2201e58284807960a0a01e5829d807960a1e01e5817380796148601e5815980796095201e5820e80796083201e5823180796083e01e58258807960b1601e583f18079613c201e581a180796056a01e580f2807ae096e01eb81d9807ae037201eb80f5807c610f201f18451807c6059e01f18444807c60f5e01f1831b807c6093a01f18169807c60e9201f180f88080e04d2020380958080e0a3a0203816e8080e00f60203806981c7203e3076d00f8c140c03e3050700f8c1ec403e3046900f8c0d9c03e3051100f8c0dac03e304dd00f8c05b403e308ed00f8c1014092101eb8022807ae08d201eb801b807ae148e01eb8287807ae003a01eb8171807ae083e01eb83f1807ae068601eb82cc807ae05ce01eb84f0807ae03ca01eb825b807ae076601eb82fa807ae0a1201eb8282807ae0a7601eb82cd807ae06ce01eb8288807ae0eda01eb8281807ae0a0e01eb83d8807ae036a01eb8179807ae056a01eb8083807ae011601eb8002807ae139e01eb8286807ae148601eb8159807ae095201eb83b5807ae087e01eb847b807ae0b2201eb8101807ae06d601eb8440807ae032e01eb8467807ae0ea201eb816c807ae0dd201eb83aa807ae060e01eb8252807ae07ae01eb84a0807ae0e42051680dcc0acc037302bb00dcc02e40373076b00dcc10fc11ed0107800e8041e05c60107801b8041e008a0107819b8041e083e010782fa8041e0a12010782828041e0a760107827d8041e09ee0107829b8041e09e6010783b68041e0a06010782838041e0f62010782348041e06ce010782888041e148e0107850c8041e0b32010782cd8041e0a1e010782868041e05ce010785218041e056601078083806e613c201b9815a806e603ca01b980da806e6137601b9815d806e6017201b983b5806e6087e08f680dac12dc036b02b300dac109c036b042300dac0ab4036b090300dac1f34036b006d00dac10fc036b08ed00dac09ec03d9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x225820f80896044602258101808960f56022582518089610be0225813e8089608c2022580f880896053a022583f2808960d4e0225815681d52040704fb0101c13dc0407041f0101c290c040701810101c1594040705370101c13cc0407017d0101c12dc040700050101c291c0407050d0101c0b94040702b30101c0f5c040701eb0101c214c040701ff0101c240c0407090104dd407c6048e0a068083c13ec020f04f70083c0014020f04450083c0a7c020f0a470083c143c020f050d0083c0b9c020f02b30083c108c020f04250083c107c020f01e10083c26c4020f07ab0083c041c03e302e300f8c0a2403e3029500f8c276c03e3093900f8c079403e305a700f8c07ac03e3085300f8c177c03e3) (ReplayFast.packedGroup 2 0x46300050118c24e4046305df0118c07ac0bd1022580028089608aa02258222808960b86022580ed8089603020225825b8089601320225814480896053e0225827d8089609ee0225814a8089612720225817180896148e022580dc808960a1e022581738089614860225820c8089608c6))))
def a4 : List (Nat × Nat) := [(2,0xc004981fc08002f), (14,0x31a04781820bf049817807c02000f807403200e), (123,0x3f01e00e0064024c10007f02000ec06e02f016808003a00c), (131,0x63407c83c015209304881fc08002f), (137,0x31a04001f80f007082e015209304881fc08002f), (218,0xeac70331a03e41c80a8049819005e027), (220,0x31a07141f20a804981fc07e02f), (242,0xc680fc07802e015209304882000fe05e02000e805e01d), (245,0x3f01c009304001fc08003b017807c03a019), (248,0x1c506783341600ad054024c12208e), (257,0x31a05fc1f80e005f82a012608003f810007c03b01800bc03a019), (274,0xc6817f08083e415a0a8050024c12207f038810007602f), (280,0x17401f80e0050824c10007f02000ec05e010)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16f83af805be0c0e016f822b805be0dde016f8397805be096a016f8447805be0bda016f810e805be0eea016f8256805be0536016f8163805be0286016f81f3805be056a016f821b805be1246016f816b805be02de056a8023c291c008f01b90023c12dc008f04fb0023c13dc008f00050023c1114008f050f0023c1434008f02e70023c290c008f02b30023c1084008f04190023c118c008f04250023c107c008f00990023c011c04cf0a330133c133c04cf01cd0133c181404cf07ab0133c214c04cf002b0133c099404cf08510133c1d7c04cf04570133c1bbc04cf093f0133c1cbc04cf04d90133c087404cf07750133c0a6c04cf04610133c06bc04cf03b30133c094c04cf08c90133c23d404cf09cf0133c08ec04cf01f70133c16ac04cf076b0133c28d404cf02cf0133c022c114902658523809960a1a0265808e8099600560265825b80996000a026581598099605c2026580288099604ca026784e78099e11f2026780fb8099e003a02678044828d204cb011d0132c00ac04cb00990132c290c04cb003b0132c207c04cb08c50132c022404cb02d90132c28dc04cb06a70132c0ab40ea90047825b8011e0132004785238011e03720047827d8011e09ee004780028011e088a0047814f8011e0a1a004781738011e05ca004785218011e05660047820f8011e024a004780238099602f6026580c080996046e0265847b8099603ee026580ff80996139e026584298099600760265801580996112602658130809960f92067e8130c115404c301db04b7408de09f60237827b808de083e023780c0808de0aca0237829b808de09e6023780be808de096e02378159808de0ed602378481808de079e02378480826ea008f0a470023c1434008f09db0023c12dc008f00990023c06e4008f04fb0023c13dc008f00050023c1114008f02e70023c0b94008f0a430023c0acc008f02e10023c118c008f04670023c1194008f077b0023c107c008f06930023c1a44008f02d90023c0b74008f04e90023c011c046f02df011bc1e64046f09cf011bc1d64046f08f9011bc07ec046f01f7011bc0ac4046f0853011bc1dac046f0a35011bc236c046f014b011bc049c046f0919011b40496088a0125814f80496084e0125821080496083e012584288049612720125822b804960dde0125824380496095a04368023c290c008f0a470023c1434008f09db0023c06e4008f06910023c0b74008f00050023c0b9c008f02a50023c011c024b03870092c1164024b04870092c180c024b05ad02df4011e1486004785238011e0372004783488011e0d26004782b08011e096e0047827d8011e09ee004780028011e088a004782878011e0a1a004781728011e0566004781508011e083e0047807e8011e04ca004784298011e0bbe004784dc8011e03fe004780fd8011e0ed6004784818011e139e004783cd8011e024a004781308011e00c2004780238099e0f56026783518099e058a04a28092c0f3c024b00990092c0534024b01250133c049c04cf04970133c240404cf05650133c1f9404cf06bf0133c00a40aa90265807e80996088a02658172809960566026580158099600aa026581308099602460265809380996103e0265851a80996139e026580fb823da04c302dd0130c119c04c304650130c118c04c309170130c1a9404c304950130c1dc404c303f10130c0b1c04c303f50130c14c404c306030130c149404c3050b03c640556148e015580838055603720155825b8055609f60155827b80556000a0155822280556053e015582868055605ce01558172805561486015581598055605c2015582318055608ce01558232805560ef60155820f8055605c60155814480556052a015584ed805561272015580aa80986139e0261847c8098603ee026182268098603f60261810a809860ed60261826c8098610a60261801580986044a0261804c80986146a026180c080986029602618093809860d22026183f38098612320261811b80986070e0261838380986081a049e811bc0b84046f078b011bc14d4046f00fd011bc045c046f0055024a4089609f60225827b80896083e02258429808960a1a0225842a808960712022584a5808960702022582f680896022e0225802a808960446022580918089603160225800e8089613ee0225839a80c32044702e50111c245c044709350111c15c40f59015580028055605120155814f8055609f60155827b80556052a0155849c80556148e015582868055613b60155817180556020e015580dc80556088a01558521805560566015582318055608ce01558232805560ef60155823480556083a0155820d8055608320155820f805560b4e015581f0805560462015581128055610aa015581c4805560e76015584a5805560702015582f68055612920155827980556022e015583cc8055602ca015580c180556030a015580c8805560fb201558354805560e02015583b880556078a0155848580556120a01558055805560d920155822a8055603b60155803e8055600fe0155801d805560a4a01558111805560a32015583d38055610a6015582988055603fe015580aa808de0e7e076a8112c0a7c044b04fb0112c13dc044b02e30112c0014044b02890112c0a54044b02310112c24e4044b0a470112c041c044b01b90112c12dc044b04450112c143c044b050d0112c290c044b04230112c1084044b041f0112c0264044b02030112c1eac044b063f0112c128c044b085f0112c0a64044b02c50112c08dc044b018d0112c089404c307750130c232c04c307f701ba408de013202378523808de0a1a023784ed808de05ce02378172808de1486023783cc808de0d22023781c3808de06ea023780b4808de01fa02378063808de12ca07068101c12dc040700990101c291c0407050d0101c276c040704fb0101c13dc040700050101c143c040702e50101c290c0407041f0101c07ac040708530101c26e4040701ff0101c080c046f076b011bc1e64046f079b011bc1f9c046f0707011bc0ed41211) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x275822a809d60ab60275810e809d6036602758154809d60bbe027582f4809d6044602758015809d60246001c8136c291c04db02e70136c001404db04fb0136c041c04db01550136c011c04db016f0136c06e404db04b70136c13dc04db04450136c143c04db050d0136c290c04db02e10136c107c04db0a330136c073404db06050136c1ff404db05ed0136c214c04db00510136c00ac04db011d0136c09ac04db09cf0136c099c04db044d0136c0ad40439026b840f809ae02f607988133c014404cf09cf0133c23e404cf01f70133c007404cf076b0133c02241031016f825b805be09ee016f8222805be053e016f8254805be084e016f8210805be084a016f820f805be10a2016f82f3805be024a) (ReplayFast.packedGroup 2 0x13bc045c04ef0005013bc291c04ef050d013bc290c04ef02e1013bc107c04ef02a7013bc00ac04ef0055013bc09ac04ef0223013bc273c04ef0127013bc23e404ef01f7013bc20640ed50275827d809d609ee0275814f809d60a1a0275820f809d6056a02758047809d60eea))))
def a5 : List (Nat × Nat) := [(35,0x18d02000f9054024c12208003f81c408002f), (146,0x5d007c838018a0c1054024c12201c), (170,0x63408083e41e009304881fc08002f), (183,0x5f808003e41e00c506082a012609104001c008001c), (257,0x18d01f80e0054028012608003f81c408003e01d80bc03a019), (273,0x3811ab838a160051027810006102f017009e020), (274,0x18d038a0fe07e03c01c00c105f82d814009e04982000e005e02000f803a00e), (283,0x18d02fe0b6054024c0dc04f02280f806002f), (304,0x8003041700ad048808403e01d), (306,0xc680fc05c02a012608003f81c408003e017807c03a019), (307,0x31a03f81f80c104981b80bc03e01d00c005e02900f807403200e), (309,0x4001fc0fa06e02f00f807602f010007c03a00e), (310,0xc680f9078038412609104001fc08002f), (314,0x1c08d5c6340e284001820b8049824410006102f017008003e01880bc05201d), (315,0x70235718d01f809304001fc0fa06102f010007c03001780a403e01d)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7b100b7c178c02df015500b7c17d402df0a4700b7c286402df000500b7c111402df050d00b7c0b9c02df041d00b7c106c02df041900b7c049402df04f700b7c05bc0373080100dcc06e404770029011dc009c0a31016f8222805be084e016f8210805be0386016f8377805be0b82016f8256805be090e04368083c011c020f04ff0083c140c020f05070083c2154020f07b10083c178c020f01550083c291c020f050d0083c17d4020f09770083c1df4020f00050083c1114020f02e70083c290c020f04270083c1084020f00bb0083c00ac020f010700b7c1d4402df00fd00b7c068402df016f011dc12dc04770125011dc13dc047701b9011dc070c047706ef011dc1704047704ad011dc121c086d01b9804c806e60a0601b98283806e60f6201b98523806e60a1a01b982fa806e612ee01b983be806e6143201b98521806e60a1201b98282806e60a0201b98234806e6084e01b98211806e6100201b9818f806e60a2201b980d7806e6031a01b980a5806e60d2601b983f2806e6137601b9816c806e60a8201b98156807b2035f02e500d7c24641341016f82fa805be0a12016f8282805be0a02016f827e805be09f2016f820f805be0f62016f8426805be0a72016f8222805be03c2016f84d8805be043a016f8154805be0386016f84c4805be0b0a016f8349805be05b2016f84c3805be1242016f808580c5a02ab000500aac291c02ab050f00aac143402ab045500aac116402ab044d00aac115c02ab060100aac273c02ab08cb01884041e008e0107827f8041e0a06010782838041e0f62010782f18041e10aa010782fa8041e148e010784bb8041e000a010782228041e0a1e010782868041e05ce010785198041e039a010783008041e020e0155825b8055603c20155827880556043a015582268055608ae015584e780556119603108083c0014020f01cd0083c02ec020f05070083c1ec4020f084d0083c2154020f0a470083c1434020f077d0083c143c020f00990083c02c4020f010700aac115402ab044d00aac0c4402ab08cb04e74041e0132010780ca8041e148e010782868041e0056010780028041e0a1e010781728041e1486010781708041e0542010782ad8041e043a010780ed8041e0622010781d98041e1196010784e78041e03ee010781898041e12120107840c8041e030209428058c0654016305070058c001401630a470058c1434016302e70058c0b9401630a430058c0b84016305f50058c1d7c016304570058c148c016304d90058c163c016300f30058c04f40163024b0058c0634121d004780028011e088a0047814f8011e148e004782878011e0a1a004781738011e1486004781708011e08420047820c8011e08c6004782128011e083e0047827d8011e09ee004780838011e096e004780dc8011e02aa00478023802c602de00b18015802c6016201af8428806be0bce01af8092806be0ebe01af822b806be0dde01af849f806be0e5e01af826c806be043a01af83ba806be053601af80d7808ee08c2023b815a808ee0766023b8129808ee1192023b847a808ee139e023b811d8098603ee026182d5809860ed602618167809861032026180458229201630a470058c1434016302e10058c0b9c0163050f0058c0014016304fb0058c13dc016301070058c0554016300470058c05bc0163011d0058c00ac016301b90058c12dc01630a430058c0acc016304630058c119c016304650058c1dec0163041f0058c02c404c301a10130c065404c300990130c098404cf0a330133c133c04cf050b0133c180404cf033d0133c1eac04cf078d0133c14dc04cf00510133c099c04db07b10136c13cc04db003b0136c207c04db09490136c1dfc04db08c70136c022404db007f0136c26ec04db006d02c6409860a1a02618173809860a1e0261827d8098609ee026180b78098600560261822280986053e026182318098608ce02618232809860ef60261823480986084e02618210809860b2e0261829a809860ea2026184ea8098607060261822c80986090e026183bf809860a22026182ad80986086e026180da80986095a026183538098603b602618130809b60112026d810e809b6003a05e880b7c111402df029f00b7c109c02df042100b7c107c02df085300b7c177c02df060500b7c165c02df045900b7c121c02df021d00b7c10dc02df01db0256402c6008e00b180aa802c6148e00b18083802c6037200b1825b802c6000a00b18222802c60a1a00b18173802c6148600b18170802c6005600b1808e802c602de00b18519802c6039a00b183fe802c60bda00b18028802c604da00b18058809d6103e0275800e809d611f209ce8136c291c04db050d0136c047404db002b0136c001404db02b30136c09b404eb021d013ac115404eb044d013ac2364139d026d8521809b60566026d8170809b6056a026d80ed809b611b2026680b7c143402df011d00b7c0a9402df04fb00b7c13dc02df044500b7c0a7c02df02e700b7c0b8402df042700b7c108402df059700b7c0e0402df045900b7c121c02df005500b7c156c02df043700b7c12b402df01db00b7c087402df01c900b7c17a402df09dd00b7c007402df049d00b7c19c402df017b00b7c16fc02df02d900b7c180c02df02dd02484011e02aa004785238011e020e004780dc8011e09f60047827b8011e000a004782228011e053e004782868011e05ce004785218011e084e004782108011e008e016f842a805be0712016f84a5805be02de026d8136809d613b6027581c0809d604ea0277822c809de090e027782ad809de086e02778256809de03b60277810e809de0552027780e4809de0bbe027782f4809de13ba02778015809de003a02778338809de02f60277816c81a4a04eb0507013ac140c04eb04b7013ac13ec04eb04f7013ac0a7c04eb0005013ac291c04eb050f013ac143404eb02e5013ac290c04eb02e1013ac107c04eb05ed013ac045c04eb0275013bc09dc04fb0853013ec177c04fb09b9013ec07fc04fb0929013ec08dc0f31) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xb18280802c609fa00b1827c802c6020e00b18058806e6096e01b980f0806e6043a01b980e1806e6037a08688058c0014016304450058c011c016304ff0058c140c016305070058c2154016307b10058c178c016301550058c156c016302bb0058c291c0163050d0058c0264016300b100dcc1d44037300fd00dcc068402dd00b18002802c6088a00b18023802c609fe00b18281802c60a0e00b1842a802c60f6200b182f1802c602aa00b182ad802c6057600b18083802c60bea00b18523802c612ee00b18287802c605ce00b18284802c60a0a00b18280802c609fa00b1827c802c6146600b18302802c60c0200b18058821a202df02af00b7c011c02df04ff00b7c140c02df050700b7c215402df) (ReplayFast.packedGroup 2 0x20f00050083c291c020f050f0083c1434020f02e70083c0acc020f01bd0083c26e4020f01ff0083c07ec020f09bf0083c273c020f08cb0188402c6008e00b1827f802c60a0600b18283802c610aa00b183d8802c60bc600b180aa802c6000a00b18222802c60bea00b18284802c60a0a))))
def a6 : List (Nat × Nat) := [(35,0x31a03e41e009304881fc08002f), (88,0x10007c83c012609103f810005e01c), (131,0xf007202a413e09c04982440fe07d038810005e01c), (170,0x74107802f412607f038810005e01c), (183,0xf9078038012609104001fc0a004001f00bc05201c), (215,0x7563819ac0cba1c50b802000e206e028013c060029)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x24f81c98093e067a024f804c8093e01e6024f846f8093e0262024f80738155a03cf03e100f3c13ec03cf04f700f3c291c03cf05a700f3c001403cf023b00f3c011c03cf029f00f3c143c03cf050d00f3c107c03cf016500f3c15e403cf06cd00f3c0e2c03cf085300f3c177c03cf019500f3c18140405010583d88041610aa010582f1804160b9201058300804160262010480b9c011c02e7000500b9c291c02e7050f00b9c143402e702e700b9c0b9402e70a4300b9c0acc02e7046900b9c107402e7041900b9c118c02e7041f00b9c079c02e7024f00b9c20fc02e7070f00b9c0b3c02e7098f00b9c267402e704b100b9c12dc02e709af00b9c188402e704db00b9c08ec02e702d300b9c1d2402e70173013bc10ac04ef0439013bc099c04ef05a7013bc0f8c04ef0105013bc141c04ef0503013bc13fc04ef0953013bc13ec04ef076b013bc23440ee9026782698273a02e70a4700b9c143c02e7000500b9c0b9c02e7070f00b9c263c02e704b700b9c267402e7046900b9c106402e7046300b9c107c02e7083f00b9c0b3c02e7050d00b9c0b9402e70a4300b9c0acc02e709f300b9c113402e7045700b9c273c02e7016500b9c041402e7050700b9c140c02e704ff00b9c254c02e704fb00b9c13dc02e7077500b9c214402e7008f00b9c0ecc02e7080300b9c158c02e7076b00b9c266402e7003b00b9c07fc10a5010580b2804160f62010582f1804160b92010581ec80416082e010580c9804161132010580c88041602e60105834880416141a010581f681df2008f00050023c291c008f050f0023c0b9c008f00470082c0a4c020b01e70058c1c3c13c1004780028011e088a004785238011e0a1e004782868011e1486004781708011e0bea004782848011e0a0a004782808011e09fa0047820f8011e008e00b1827f802c60a0600b184bb802c6143200b18283802c60efa00b183d8802c610aa00b182f1802c60162010581528041604ce010581368041604ee010582ad8041608aa0105822c804160c020105811d8041602de010580ca804161196010583cc80416020a028781a480a1e0a7a028780bd80a1e099e0287830280a1e0f560287842980a1e00a209e4813bc099c04ef00b1013bc011c04ef04ff013bc140c04ef0507013bc1ec404ef078d013bc215404ef0a47013bc143404ef05f5013bc25dc04ef077d013bc001404ef0445013bc0b9c04ef0a43013bc142404ef0427013bc108404ef02bb013bc09dc050f050b0143c1164050f0a330143c121c050f07510143c10dc050f01a10143c0a14050f021d0143c0aa4050f01c90143c0a1c051705170145c1ebc051706710145c1b3c051702d90145c062c0d25028780d080a1e148e0287817380a1e000a0287822280a1e08b20287826c80a1e090e0287828680a1e05ca0287852180a1e08320287823180a1e057e0287823080a1e0b5a0287816e80a1e0d22028780c580a1e12260287836580a1e13ba0287804980a1e138e03028142c076c050b01e10256409de057602778234809de008e0277827f809de0a0602778283809de0bea02778523809de04fa0277849d809de0a2202778286809de10aa02778136809de04ce02778058809de054a027783d8809de12ee027783be809de000a02778222809de0a1e02778521809de0a120277816f809de032a02778130809de0ea202778267809de039a02778302809de04ee028580c680a160e220285814080a160a2e028583db80a16056a0285810e80a1608aa0285822680a16064a0285818180a16139e0285801580a1600a2026a8140c119c050304630140c1274050302530140c18e412e1027d8173809f605ca027d82c7809f6018e07ae813bc0aec04ef07b1013bc291c04ef050d013bc1df404ef0005013bc111404ef02e7013bc290c04ef02e1013bc1a4c04ef0799013bc1e9404ef02d9013bc273c04ef0861013bc13a404ef01f7013bc1efc04ef01590427409d60bea02758136809d60a0602758283809d60f6202758172809d608d2027580d7809d612320275849d8144204db00f30136c03e40f5d026180ca80986057602618281809860a0e02618523809860a1a026182fa8098612ee026183be80986000a026181738098614860261807e80986022e0261808280986139e026182268098603f6026180fb8098609b202618130809b60316026d8349809b60f4a026d8125809b610c2026d80ac8213a04cf00b10133c011c04cf04ff0133c140c04cf05070133c1ec404cf05e30133c215404cf0a470133c143404cf05f50133c25dc04cf077d0133c001404cf04450133c0b6c04cf02e70133c290c04cf02e10133c0b8c04cf02890133c0a5404cf05fb0133c1d4404cf01170133c03f404cf023b0133c041404cf09cf0133c05bc04cf044d0133c07ec04cf01f70133c136404cf02610133c062c04cf06930133c1e9404cf024b0133c218404cf0159042740986092a026183518098600aa0261803080986058a0261830580c02020b01170082c140c020b05070082c17d4020b09770082c290c020b05a70082c1e64020b01650082c0614020b018b0082c0644020b07010082c1a8c020b08910082c1b24020b07af0082c041410c1023b8170808ee0576023b805b805be11f209ce8058c011c016304ff0058c140c016305070058c1ec4016305e30058c2154016300050058c1114016302db0058c291c0163050d0058c0b9c016302e10058c0554016304d90058c02c402df02e300b7c0a2402df029500b7c17ec02df075100b7c03f402df01b900b7c041c02df04b700b7c05bc047702bb011dc02dc142501b980e181702020f00050083c26c4020f0a470083c1434020f05030083c141c020f08550083c1d44020f00fd0083c17d4020f05090083c1414020f05010083c13f4020f04f90083c107c020f07b10083c2134020f05390083c25dc020f077d0083c290c020f05890083c1614020f010700dcc17f4037300bb00dcc00ac0373058100dcc285c0373098900dcc048c037307a500dcc20a410c1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x8528127c13ec049f02af0127c0b9c049f02b30127c109c049f04210127c076c049f02850127c1dd4049f08030127c1dac049f04390127c23dc049f0205021b4091e083e024783e88091e0bce0247822b80872021f041f0087c141c021f05030087c13fc021f04fb0087c13dc021f07ab0087c0abc021f04190087c0ebc021f03e10087c00ec021f00510087c1a34021f004f0087c0134021f05eb0087c1c94021f029b0087c1ddc021f07ad0087c1274021f02470087c286c021f05750087c043c049f010b0127c0734070901e785238079e05ce01e781728079e019201e781578079e000a01e7811d8079e008e01e782878079e0a1a01e785218079e056601e781508079e03ce024f82f68093e072e) (ReplayFast.packedGroup 2 0xa2e09fe028b827d80a2e09ee028b812380a2e043a028b81f080a2e08aa02768143c011c050f029f0143c0014050f02e10143c0734050f04c10118409de09fe0277827d809de09ee02778157809de05660277820f809de12a6027783ba809de011e027781d9809de10060277834e809de0ed602778046809de12c20277833f809de0056))))
def a7 : List (Nat × Nat) := [(35,0x1f209304881fc08002f), (88,0x4001f20f10678314160093), (130,0x6af07e03e01e009303f81b80d804f02280f8076029), (131,0xcba0f0072038015209c049824410007f03e810005e01c), (135,0x35707141f00cf06082c0130093048817807c03b014807c03a00e), (183,0x1fc0fc06082f812603a), (185,0x4001e209304881fc08002f), (220,0x3f01c00c105e0274126091), (243,0x18d01f80f004982440fe064026810007603701780a403a019), (285,0x1f80c104981fc07e02f), (291,0x5d008003041700b00498100038010), (295,0x31a07141e80c1058824c12206e03600ec05e029), (304,0x32e82fc17009304881fc0fa071030810005e01d), (307,0x1f80ed05e02a812603a), (310,0xd6065d0e281c40a204f), (314,0xcba1c50b8024c100071037013c060029), (315,0x65c06082e815809303701b009e03e01e00ec05e029), (318,0x358197438a065), (320,0x38a10007e03e41c20c90500270126091), (322,0x18a0c10588294126091), (323,0xba00fc078028412609103f810007602f), (325,0x65c08003041740b8058028012606e036013c08003e01d80bc052010)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x12d8481804b60132012d846f804b6119e012d80ab8172a020f00050083c00fc020f09cf0083c1134020f02e10083c05bc020f023b0083c05cc020f00470083c291c020f02e70083c140c020f05070083c1ec4020f08550083c178c020f05c90083c1804020f01a30083c044c020f04b70083c1104020f01e10083c1364020f021d0083c0734020f01c30083c1d44020f026100834044e082e011380d18044e0a06011382838044e0f62011384268044e0bea011385238044e04fa0113849d8044e0a1a011384bb8044e0efa011385218044e05420113804c8044e04ea011381ec8044e031a011380af8044e135a08428082c0014020b02e10082c00fc020b016f0082c273c020b01f70082c07ec020b023b0082c05cc020b00470082c291c020b050d0082c290c020b02b30082c118c020b04670082c1194020b077b0082c107c020b04fb0082c1dac020b04f70082c214c020b002b0082c0474020b01050089c1734022708550089c0e2c022705ed0089c1dfc022704170089c054c022703d30089c064c022707570089c03dc022701810089c060c0227018f0089c0644022704b70089c240c022700a10089c202c0227068b0089c0eec0227058d0089c10440d550105802380416020a011380cd8044e032a03968082c291c020b050d0082c0014020b02e10082c00fc020b016f0082c273c020b01fb0082c107c020b04fb0082c13dc020b08530082c00ac020b01f70082c1dac020b023b0082c011c020b02e50082c290c020b02b30082c03dc020b04b70082c28d4020b08df0082c052c020b05c90082c178c020b00990082c15ec020b07ff0082c1ec40f5900f78523803de0a1a00f78002803de05c200f7801f803de02de00f784e7803de03f600f7820f803de09f600f7827b803de10a600f7808e803de02e600f7814f803de088200f780f0803de03ca0246801fc05cc007f0047001fc0a7c007f0005001fc291c007f050f001fc1434007f02e1001fc108c007f0425001fc107c007f003f007bc12dc01ef0441007bc078401ef09b1007bc041401ef012d007bc13fc01ef04fb007bc044c01ef04f7007bc130401ef0231007bc24e401ef07ab007bc1ccc01ef04f1007bc07ac01ef0775007bc214c01ef01ad007bc187401ef01ff007bc08cc01ef076b007bc1ad401ef0629007bc0a6c01ef00f7009fc0184027f0381009fc232c070d012d8002804b60476012d8523804b60a1a012d82fa804b60a06012d84bb804b60a0e012d83be804b60f62012d842a804b60bc6012d82e4804b60c02012d80d1804b6082e012d80b2804b609da012d80c882262020b00050082c00fc020b04b70082c26c4020b023b0082c05cc020b00470082c291c020b050d0082c17d4020b01050096c13ec025b04ff0096c140c025b09770096c141c025b077d0096c1ec4025b08550096c093c025b05e30096c1724025b06010096c0594025b04ed0096c04f4025b018f0096c148c025b07af0096c130c025b095b0096c156406050105800280416007e0105825b804161362010580f0804160882010580b980416008e0105814f80416148e01058287804160a1a010581708041608460105821280416083e0105827b80416050e01058123804160f56010583998041609e2010583ba80416049e01058283804160a060105827f804160226010582608041603d60105842980416035a0105830e8041603fe01058119804160ed60105835a804160c520105814d8041601ee010580308041607020105809f80e1a007f0005001fc08ec007f0173001fc011c007f0a47001fc0b94007f0105001fc1004007f0203001fc13fc007f04fb001fc04b4007f04f7001f404b6008e012d8002804b608c6012d8233804b608ca012d83bd804b6056a012d80ed804b60eea012d81d9804b6049e012d80a0804b60b9a012d81c5804b60bda012d820b804b60326012d83da804b600da012d80968079e029e08d4801fc05cc007f0287001fc011c007f0005001fc08ec007f0a47001fc0b94007f0105001fc1004007f0203001fc13fc007f04fb001fc0a7c007f050d001fc290c007f0463001fc119c007f0465001fc1dec007f0733001fc079c007f0247001fc0874007f0455001fc1dd4007f008f001fc093c007f0949001fc0504007f05cd001fc1cec007f038b001fc17b4007f04f3001fc064c007f0165001fc1ed4007f003f0145c053c0d590141804780506148e01418172805060802014182868050614860141809f805060282028b809c80a2e072e028b838380a2e0f5a028b80a780a2e0336028b803680a2e115207f68127c1ec4049f08550127c178c049f013f03004080e148e020382868080e1486020382fa8080e0542020382818080e12ee020382838080e0efa020383d88080e10aa0203849d8080e0bc6020384268080e04da0203804c8080e0b92020380988155a03cf028700f3c291c03cf02e500f3c100403cf05a700f3c011c03cf029f00f3c001403cf050f00f3c143403cf02b300f3c0b8403cf05f500f3c108c03cf041b00f3c106403cf042500f3c107c03cf043900f3c110c03cf066300f3c1eac03cf01ad00f3c181403cf061d00f3c276c03cf04c100f3c24e403cf023300f3c0f8403cf03af00f3c18a403cf062b00f3c0a6c03cf057300f3c0afc03cf049d00f3c079c040704ff0101c140c040707af0101c141c040700df0101c1d440407006103ca4079e05c201e780238079e098201e781578079e000a01e7811d8079e095201e7820f8079e0ed601e781018079e03ce088e8082c0abc020b0a470082c169c020b00050082c08ec020b01730082c011c020b029f0082c143c020b050d0082c0b94020b0a430082c0acc020b02e10082c118c020b041f0082c0414049f05070127c1dfc049f05030127c13fc049f04fb0127c13dc049f0a410127c1b54049f024f0145c0a1c051707330145c0a2c052304390148c110c0523076b0148c198c052307ab0148c200c052301ad0148c1814052307750148c07c4052309390148c079c0eed) (ReplayFast.packedGroup 3 0xf7807b804fe0302013f80c7804fe096e013f8481804fe1016013f8345804fe081e058c8096c291c025b050d0096c0014025b02e10096c00fc025b016f0096c273c025b01fb0096c107c025b01070096c13fc025b04fb0096c13dc025b08530096c0474025b01f70096c1dac025b023b0096c011c025b0a430096c0acc025b012d009fc0e5c027f019b009fc209c027f00f7009fc06041469012d8523804b60a1a012d8002804b605c2012d801f804b602de012d84e7804b603f6012d820f804b6020e012d827f804b609f6012d827b804b610a6012d8015804b605ca012d8082804b60802012d80fb804b60ed6012d811d804b6008e012d8521804b60566012d80a2804b6026e012d807b804b6096e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3f8172800fe1486003f8159800fe05c2003f8231800fe08ce003f8232800fe0ef6003f820f800fe0476003f801f803de139e00f780b7803de03f600f780fb803de020e00f7827f803de09f600f783b5803de020a00f7827b803de080200f78429803de005600f7808e803de025a00f782e6803de071600f782f6803de02a600f780c9803de0eae) (ReplayFast.packedGroup 0 0xfe02e6003f8023800fe000a003f8523800fe0a1a))))
def a8 : List (Nat × Nat) := [(31,0x4001f809304881fc08002f), (137,0xcba09303f81f40f207102000f805e029), (257,0x19741f00f004981fc0c804001f00ec05e029), (295,0xd5e0fc078024c0da02d)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4590052c05cc014b00470052c0a7c014b0a470052c1434014b0a430052c0acc014b02e10052c107c014b04fb0052c13dc014b00a50083c041c02bf044100afc078402bf09b100afc04fc02bf055b00afc091c02bf07ab00afc0aa402bf01cd00afc177c02bf02bb00afc276c02bf04c100afc00ac02bf001d00afc013c02bf004d00afc022402bf012300afc05ec02bf069300afc0b6402bf014500afc1dac02bf075500afc07dc02bf02ad00afc273c02bf068b00afc17ac02bf02b100afc1f2402bf029b03e74051613b6014581d78051607a201458513805160062014581c2805160d8e0145807e82762020f00050083c291c020f02b30083c041c028b02bb00a2c02e4028b095d03b54041e014a0107825b8041e01320107827d8041e09ee010780028041e007e0107822c8041e02e6010780238041e053e010785238041e0a1e010782868041e05ca010785218041e05c2010782318041e08ce010782328041e0ef60107820f8041e020e01458429805160bbe01458302805161372014584ed805160982014580ff8051603f6014583b580516046e014584e7805160fce01458513805160f36014582e4805160b1a0145820182422020f00a50083c12dc020f00990083c13ec020f00050083c00fc020f04590083c0b7c020f01730083c011c020f0a470083c1434020f02e50083c290c020f02b30083c0b84020f04630083c119c020f04650083c1dec020f04270083c108c020f002b0083c0474020f01450083c16e4020f0a3b0083c23dc020f01f70083c273c020f015d0083c0b34020f015f0083c0ab4020f03b10083c07b4020f02d90083c068c020f05c90083c041c038705e300e1c0234038707b100e1c206c0387077f02c64068e013201a380cd8068e026201a381ec8068e0d2601a380c08068e031a01a380c78068e0cfe01a3840d8068e123201a382b68068e0d0a01a3837c8068e00ee01a382a181ac202bf0a4700afc143402bf011d00afc00ac02bf00a500afc026402bf04fb00afc001402bf003f00afc116402bf004700afc290c02bf06a700afc060402bf014b00afc022c02bf008d00afc041c02bf019b00afc04c402bf087d00afc1a4402bf056d00afc126402bf016900afc175c0f590107827b8041e0b92010782f18041e0f62010783bf8041e020e015f82e58057e03b6015f83ba8057e0766080880aec119402bb042700aec108c02bb054700aec129403d901458523805160a1a0145808e8051600560145805280516096e0145804c80516007e014580b980516008e014580028051605ca0145852180516056601458170805160ed60145848180516146a0145811b80516079e0145846f8051602960145804580516120e014580a2805760982015d81c2805760fce015d834880576093e015d82068172a028b009900a2c108c028b042100a2c0734028b060900a2c0c84028b012d00a2c0c3c028b044300a2c18fc028b085f00a2c0a64028b037300a2c04cc0c79012d8028804b6006208e28052c13ec014b04f70052c0014014b003f0052c1164014b01730052c011c014b0a470052c143c014b050d0052c0acc014b02e10052c107c014b038b0052c04b4014b04c10052c056c014b01cd0052c1814014b06090052c214c014b031d0052c02ec014b002b0052c0474014b013f0052c12dc014b03d90052c0514014b04390052c110c014b076b0052c240c014b030d0052c0144014b00310052c1a3c014b00a5004f40516000a0145801f8051608b20145817080516008e014580b980516025a0145826080516039a0145809f80516096e01458523805160a1a0145827d8051609ee0145820f805160a1e014583028051610a60145808e8051600560145805d805160c120145818e805160716014580ad8051610aa01458283805160a0601458521805160566014582ad80516043a0145815a8051603b6014583ba805160766014581f2805160282014580c080516011a014582488051605ba014580a2805760b4e015d80fb805760256015d84b380576056205ba80a2c0f94028b085500a2c141c028b050300a2c273c028b027700a2c1b04028b02d300a2c25a406ed014181598050610320141833f805060ed6014180fb8254a027f0441009fc07840439012d80b9804b60712012d84a5804b6008e012d81c5804b610aa012d827d804b609ee012d8002804b6007e012d822c804b6053e012d8523804b60a1a012d8172804b608c6012d8233804b608ca012d83bd804b6025a013f8220804fe03c2013f84d8804fe0ab6013f810e804fe048e013f8186804fe0576013f8154804fe039a013f82ef804fe13b6013f829a804fe0056013f8086804fe003a013f8091804fe0d96013f8352804fe0d42013f806e81eb2025b00050096c291c025b02b30096c04b4027f02bb009fc02e4027f095d03b5404b6008e012d80b9804b60716012d825b804b607b2012d842a804b60a0e012d8281804b6148e012d83bf804b60b9a012d827d804b609ee012d8002804b6007e012d822c804b60a1a012d8173804b61486012d8159804b605c2012d8231804b608ce012d8232804b60ef6012d8213804b60842012d820f804b6020a012d82dc804b61476012d847b804b603ee012d84b0804b6139e012d8429804b60056012d808e804b6020e012d815a804b603b6012d8142804b612a6012d821b804b60cfe012d816b804b60302012d80ae804b60d22012d84d6804b602d2058c8083c0a7c020f050f0083c0874020f02470083c0724021d010580238041607160105825b8041607b20105827d8041609ee0105814f80416000a01058523804160a1e010582868041605660105820f804160ed6010584818041602a60105807b8041610a6010582ef804160c0a010584dc8041613b6010580fd804160eae010584e78041603060a00807bc054c01ef0005007bc291c01ef050d007bc047401ef0757007bc060c01ef018f007bc028401ef009f007bc0efc01ef0031007bc226c01ef030d007bc17a401ef02c5007bc110c0945) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x27d0084c24ec021305110084c1434021309770084c1df4021300050084c00fc021304590084c062c0213018d0084c0714021304b70084c04fc021302a90084c0734021307510084c288c021307130084c04240f5d010780b98041e014a0107827f8041e0a06010782838041e10aa010780238041e0f62010782f18041e0b92010780cd8041e0bea010785238041e04fa0107849d8041e0a1a010784bb8041e0efa010780028041e007e0107822c8041e05ce010785218041e05c20107851d8041e09b2010782ad8041e0576010780fb8041e1392010784e78041e0316010781018041e096e0107809f8041e0552010780e68041e0ea2010785118041e0e260107808481eba014b00050052c00fc014b) (ReplayFast.packedGroup 2 0x15f80cd8057e148e015f82868057e0efa015f80028057e1486015f81548057e0bd2015f82ef8057e021a015f805d8057e0056015f84c382052021301730084c0294021304ff0084c140c021305070084c2154021300470084c1ec4021305e30084c17240213019b0084c11a4021305f50084c291c0213))))
def a9 : List (Nat × Nat) := [(82,0x18d020009304881fc08002f), (123,0x2e803c016c09304001fc0f207002000f8070037017809803e010), (130,0x31a03c016c0a8049824410007f038010007c02f), (131,0x40016e09304881fc08002f), (132,0x5fc20009304881fc08002f), (150,0x1b80bc03e01b80c005e02600f807403200e), (159,0x4001820bc0548280122040), (160,0x65c31a04b81820bf05601b807c03001780a403e00e), (162,0x38a17e0b004601f00e005e024c10007f03881b809e037010007c03a019), (174,0xfe07c03981700b705702a0126036), (175,0x6af2e8028412607f03c81c40c2054028010005e010), (209,0x1fc0f807903b01c40dc06602f011407c03b01780a404400e)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7768089c011c022703970089c1724022705e30089c1ec4022705070089c140c022704ff0089c13ec022701070089c109c022704210089c118c02270a470089c2904022706d50089c10dc022702ab0089c1dac022700050089c08ec0227003f0089c0b8c0227050d0089c0acc022704230089c1bbc022704290089c0c84022704b70089c099402270a350089c240c022700990089c0f3c0227030f0089c022c022706990089c0a640c7d0109802380426014a010982e4804260bc6010983d880426148e01098287804260c0a0109819880426007e0109800280426051e010981cb8042604760109816a8042605c601098286804261486010984e78042607c6010980b280426119601098277804260212011381a78044e030a011381df8044e0dde011380558044e007603208052c0014014b003f0052c0a3c014b023b0052c291c014b050f0052c1814014b02e30052c1434014b0a430052c107c014b00a50089c141c022705030089c13fc022704fb0089c13dc022708530089c00ac0227011300a6c1154029b044d00a6c041c02bd011385238044e0a1a011382878044e0c0a0113820f8044e014a011382838044e0a060113827f8044e09f60113827b8044e10a6011380158044e08c6011380238044e007e011380028044e051e011385208044e0daa0113811d8044e039a011381718044e05ce011385218044e0566011382138044e08420113820c8044e0226014d82d380536029a017380af805ce03b601738377805ce0646017380b98070e058201c382308070e0e6a01c380878070e096e01c384b5826fa02e7033d00b9c0e4c02e70a4700b9c290402e7077f00b9c001402e7023b00b9c011c02e7050d00b9c0b9c02e702e500b9c290c02e702a100b9c0de402e707ad00b9c256c02e700c500b9c04bc02e700f900b9c12dc02e7009902ab4057e0a0e015f82818057e05aa015f81598057e06a2015f82f78057e12a6015f833f8057e0296015f83938057e0fee07ac80a6c0294029b041700844044e148e011382868044e0a1e011383028044e083e011380528044e0a0e011382818044e09fe0113827d8044e09ee011384298044e00560113801f8044e000a011381478044e05c6011385218044e05c2011384e78044e02de011380fb8044e0226014d83b5805360fa2014d8513805360ebe014d837780536031a014d83bb805360e4e07748084c291c0213050f0084c18140213041f0084c141c021305030084c13fc021304fb0084c13dc021308530084c2904021300050084c00fc0213028f0084c08ec0213024d0084c0b54021302e30084c011c0213050d0084c290c021303e30084c0594021308cb0084c13bc021309250084c22dc021307750084c0644021307770084c0b4c021301db0084c1aa40213095b0084c281c021301a90084c0b1c02130239032640296000a00a5801f80296051e00a5811d80296148e00a58287802960c0a00a58171802960a1a00a5817280296148600a5823480296083e00a583d8802960bc600a5830080296082e00a580528042609fe0109827d8042609ee0109842980426005601098083804260212014d83ba805360dde014d84288053607d2014d808980536139e014d80b28053609de014d845b805360076014d80c280536031e014d80c8805360802014d809b805360156014d849d805360bae014d81dc805360a22014d80a7820f2022700050089c08ec022702d50089c00fc022702e30089c291c022702b30089c0b84022705a70089c1344022701f70089c082c0227076b0089c0794022708df025b404260f62010982f1804260c020109827d80426020e010980028042604760109816a8042605c601098523804260a1e010982868042605ce010985218042605c20109823480426049e010984658042607ce010983f080426139e010980b7804260a22010980fb804260416010983b58042609b2097a8083c0b54020f00050083c291c020f050f0083c1434020f04550083c1134020f07750083c232c139d00a5801f80296000a00a58147802960f6200a582f1802960c0200a5811d80296039a00a5816a8029605c600a58523802960a1e00a5828680296148600a582fa802960a1200a5808980296096e00a580f080296136200a580528041e08aa010782268041e08ae010784e78041e137a010784658041e09de0107828b8041e0606010780c781562014b00050052c00fc014b028f0052c08ec014b07b10052c178c014b06010052c044c014b04b70052c26c4014b01e10052c1104014b05f50052c291c014b027d0052c24ec014b050d0052c09b4014b09770052c143c014b024d0052c0734014b02e30052c011c014b02e70052c290c014b05090052c109c014b04210052c118c014b04d90052c1b54014b09c90052c10dc014b018d0052c063c014b04290052c1c44014b03030052c1564014b05170052c1ebc014b09bd0052c1ad4014b01a70052c04f4014b04b50052c08f4014b06870052c0974014b02cf0317400fe008e003f8002800fe148e003f8287800fe0a1a003f8173800fe1486003f82fa800fe02e6003f801f8029608b200a580528041e09fe010782818041e12ee0107813e8041e0a0e010783be8041e0f620107842a8041e1276010782f18041e0b92010780cd8041e020e0109808480536144e014d80a68057e0c0a015f81948057e0176015f84e48057e0d22015f823a8057e08e6015f816e81902029b010700a6c17d4029b050900a6c1414029b050100a6c290c029b00a500a6c13fc029b050300a6c141c029b0a4700a6c1434029b097700a6c1df4029b000500a6c00fc029b045900a6c05cc029b085500a6c011c029b07b100a6c178c029b05c900a6c066c029b010900a6c289c029b054100a6c13dc029b046900a6c09f4029b093b00a6c1444029b026d00a6c0a7c029b02e700a6c107c029b075100a6c057c029b013f00a6c257c029b04b700a6c0c14029b01c500a6c0434029b014d00e1c1a8c0387071300e1c0b1c0387006100e1c28bc0fa1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5188049c024c020f08390083c1634020f08310083c04e4020f067f0083c052c0d0100a5816a80296007e00a5817180296008e00a5800280296148e00a58287802960a1a00a5817380296148600a581598029605c200a5821380296084200a581508029608c600a5820f80296039a00a5830280296051e00a5811d80296014a010782e48041e0722010781cb8041e0662010782f18041e0056010783d88041e0a0e010784a48041e0efe010785208041e0a060107836a8041e09fe0107827d8041e09ee01078083804260212011382d38044e09a2011380fb8044e0416011383b58044e086e0113808980536069e014d8256805360126014d80f280536108e014d83e8805360296014d83af805360e4e) (ReplayFast.packedGroup 2 0x44e0a0e011382818044e09fe0113827d8044e09ee0113815d8044e0176011384b98214a021305c90084c290c021302b30084c118c021304670084c11940213077b0084c109c021304250084c0d3c021300930084c0aec02130a250084c07d40213027f025d4041e083a0107820d8041e0832010780148041e004e))))
def a10 : List (Nat × Nat) := [(31,0x20009304881fc08002f), (73,0x74037682000fe07103701900bc05001f00bc05a00e), (82,0x70824c12207f038817808002f), (131,0xafc09302780bc01e004), (132,0x7e83e01780bb056024c10007f03c01c40c805e02800e805e00e), (137,0xd5c1c5067830415a0a204881fc07e02f)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x990098c04c402730683009cc06340273014b009cc1a440273067f009cc0b74027302b103ac4042600a2010985238042605ce0109800280426053e0109802380426014a010980498042607b60109802180426007e0109816a8042605c20109832b8042608b201098171804260a1a01098521804260bea010982338042608ca0109823180426088201098084804e6021a01398089804e6031601398513804e60d2601398348804e602a201398090804e6109e013984ff804e60ed6013980b3804e609fe013983b7804e60a06013984bb804e60a6605068090c07dc13190113820f8044e0e26011383518044e00c2011381638044e145e07d08084c00fc021300470084c0b54021302e10084c0294021306570084c0014021304590084c1104021305d90084c0abc021300510084c0b8c0213029f0084c291c021302e70084c290c021304630084c119c021304650084c1dec021304690084c109c021304210084c1064021307510084c14d4021303830084c141c0213077f0084c1444021305030084c2644021304ff0084c0d24021304fb0084c2694021304290084c256c021306930084c10dc021305a50084c063c021302d70084c2474021302cf034b4010e00a2004380028010e007e004380238010e05aa004381708010e014a0043832b8010e08b2004381718010e053e004385238010e0a1e004382868010e05ce004385218010e0566004382118010e084a0043820f8010e139e00438021804260212011380498044e10a6011382ef8044e07b6011380d68044e0c3a011384dc8044e0466011381088044e0416011380ff8044e0c52011383158044e021e011383a88044e06b2011382838044e144e011380a98044e076e011382818044e0306011380c78044e01420113827f8044e0e46011383e68044e0d6a036e8087c0a64021f02e70087c1164021f04d90087c0f6c021f02a30087c0b8c021f04630087c107c021f010d0087c043c022701130090c160c024306ed0090c2144024303af0090c0184024306790090c04840e25011381738044e084e0113820e8044e08420113820c8044e095a011382538044e086e0113824e8044e1302060e8087c0f6c021f041f0087c1bbc021f09bf0087c2144021f04b70087c0184021f0131047040426139e0109802880426000a0109801f80426008e0109816a8042605c201098052804260cae0109822c8042605c6010985238042605ce01098521804260566010982fa804260a1201098282804260a020109827e8042608d20109821380426083a010982108042608c60109827b8042609f60109827f804260a06010984bb8042604fa01098101804260a0e0109849d80426096e010983d8804260a2201098220804260bb2010984c88042613920109829e804260302010982148042612b20109821b80426129e0109814180426056209148021c0144008700050021c00fc008700470021c0b54008702e10021c0294008706570021c1164008702e30021c291c00870a430021c17d4008705090021c1414008705010021c13f4008704690021c010c021304f70084c13ec021304ff0084c140c021309770084c09f4021302030084c141c0213093b0084c12dc021307b10084c1d44021305110084c1104021309b10084c1764021309910084c27240213053d0084c2624021306ef02c04010e00a2004380528010e007e004381718010e008e0043814f8010e000a004385238010e0a1e004382868010e05ce004385218010e08c6004382338010e08ca004383bd8010e08d20043820f8010e0126004381518010e0086010983a8804260a6a010981c18042613aa01098283804260efe01098288804260a06010984c88042609fe010981a48042603b6010983778042610a2010982c08042600760109808780426118a010984d2812da008703db0021c291c0087050d0021c0b9400870a430021c10740087041b0021c10640087041f0021c04340087005b0021c138c008707130021c2054008700430084c0104021301210084c048c021301270084c1054021301510084c1a3c021304eb0084c00bc021305370084c2084021304f30084c19e40213039b028c4024e083e009382f48024e12be07aa8028c029400a3003f0028c0b8c00a300470028c001400a30a470028c143c00a3050d0028c290c00a302b30028c118c00a304670028c119400a3077b0028c107c00a305c90028c0cec00a303850028c178c00a300fd0028c1ec400a305070028c252400a3077f0028c140c00a304ff0028c13ec00a304f70028c14dc00a304f30028c041c00a300510049c273c012700b70049c024c0213034f0084c1bbc021303210084c044c021308730084c25cc021307ab0084c04240661011384e78044e07c2011380ed8044e0a0e011382818044e09fe0113827d8044e09ee011385208044e05c6011381738044e0846011382128044e083e0113810a8044e12be011383d58044e075e011380308044e0212011384298044e035a0113830e8044e03fe011381198044e137e011383148044e03e20113814d8044e0f2a07768084c01840213003b0084c207c021304e30084c048c0213010b04ec40146148e0051828680146008e005182e4801460bc6005183d88014612920051819d80146083e00518283801460a060051827f8014609f60051827b801460a6e0051827980146020e005183bf80146014a005181c28014601fa0051800280146007e0051816a8014605c20051832b8014608b200518171801460a1e00518173801461486005182d380146021200518377801460642005180898014600a20139810a804e603f6013980fb804e612be01398198804e60ed6013983d5804e600aa0139800e804e6009a01398091804e602f601448028c1bbc00a303210028c172400a305e30028c1ec400a305070028c140c00a304ff0028c13ec00a304f70028c143c00a3050d0028c107c00a30a250028c21cc00a309730028c0b7400a307ab0028c0cc400a306910028c01440273018b009cc1b2c13b1) (ReplayFast.packedGroup 3 0xf98119803e6042200f98105803e603f600f980ff803e6067200f98314803e6021e062a8079c03f401e700f3007cc03e40213075103d64010e00a2004380028010e007e004380238010e05aa004381708010e014a0043832b8010e08b2004381718010e148e004381738010e1486004382fa8010e0a12004382828010e0a020043827e8010e08d2004382138010e0842004382318010e0086010982d38042602620109825b804260882010982ec8042602120139827b804e609f60139827f804e60a06013984bb804e604fa01398283804e61276013983d8804e6139201398288804e61322013980c0804e60a7a01398214804e612b60139821b804e6129e01398141804e6056207dc8098c290c0263))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xf98015803e6053a00f98052803e601e600f98028803e6007e00f98023803e605aa00f98170803e60cae00f9814f803e6000a00f98287803e605ce00f98159803e6084600f98212803e6083e00f98283803e6129200f98281803e6020e00f9827f803e609e600f9827d803e60bfa00f9827b803e6037a00f9830e803e6137200f98049803e60a6e) (ReplayFast.packedGroup 0 0xf98523803e60a1a))))
def a11 : List (Nat × Nat) := [(33,0x12609103f81c40bc05002000f805e00e), (40,0x4982440fe078038817808002f), (73,0x2e803e01c00c5060824c030010), (121,0x38a0e004981c40a204f), (124,0x6ae04982440fe07102f010005e00f), (137,0xba016007e824c12208003f81c40c205e02c014009e019), (144,0x7f03e01820bb05c02dc126036)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x81002dc04ec0f5900558523801560a1a005582878015601060055802180156000a0055801f8015600820055814b8015610aa00558283801560a060055827f80156008e005581c580156051e005582f680156014a0055805d8015605c6005585218015605660055817080156021e005580b78015606b60055807e80156020a005582d38015607c6005581db80156030a005583378242a00830a470020c1434008300a50020c00ac008300bb0020c143c008300830020c010c0083003f0020c0b8c008300470020c0a7c008300050020c290c008302b30020c0b8400830041002ac043c00ab0055002dc0d7c00b705c9002dc0e2c00b705e3002dc0a3400b70859002dc1ec400b7016f002dc141c00b705a7002dc0f8c00b70165002dc13bc00b703b7002dc140c00b70185002dc241400b700ab002dc254c00b7003b002dc1bbc06410055817080156021e005581718015600aa005b81c08016e0ea2005b81ac8016e051a005b842c8016e02de005b807e8016e0afa005b80c78016e10e207ac802ac0b9c00ab05f5002ac142400ab0505002ac140400ab04fd002ac13e400ab00f1002ac0aa400ab005b002ac01540227095f0089c219c0227030d0089c115c0227028d02e0403c605c200f18087803c605c600f18173803c60bea00f18284803c60a0a00f18280803c601e2011380498044e09ee0113827d8044e0a820113827f8044e02a6011382818044e12ee011384c28044e0d26011384c48141a021f05b90087c10e4131900f18171803c6021a00f18087803c6142e00f18365803c60d4a00f1827f803c601e20113827d8044e0f5a0113827b8044e10aa011381468044e10b201138412824e2021f05f50087c048c021f018b0087c1a3c021f07850087c20a4021f06930087c1a44021f00310087c0b64021f03f90087c0424021f04ff0087c140c021f09770087c21840a0d01098213804260846010983fa804260872076a8020c291c0083050d0020c02940083002b0020c02ec0083050f0020c020c008300430020c00fc008302e30020c011c008300050020c0b9c0083041d0020c106c008304190020c107c008302150020c257c008301090020c0a34008308550020c0e240083073b0020c0e2c0083094b0020c0e040083030d0020c2524008304f30020c016c0083010d0020c043c008301230020c1a3c008307850020c00c40083002f0020c0d6c008305190020c07dc0083004104e74043e05ca010f83658043e0446010f83528043e01ba07ac8084c011c021300050084c291c021302e70084c00fc021302150084c257c021302070084c1434021300a50084c00ac021300bb0084c143c021300830084c010c021302e30084c107c021305ed0084c06e4021305810084c0424021f05c90087c0e14021f030f0087c0c84021f05e30087c045c021f07b10087c088c021f05070087c048c021f05030087c13fc00390109802380426000a010985238042605ce0109801f80426042a010984af80426040e010980dc804260b0201098286804260a1e01098041804260086010982f68042600560109805d8042605c60109814f804261486010982fa804260a1201098282804260a020109827e8042609f20109820b804260212010f80fb8043e139e010f82778043e124a010f81358043e0316010f80c88043e0636010f84338043e0632010f837d8043e0d96010f824e824da021300fd0084c05ec021300f90084c1a3c0213030b0084c00c406b100fd8170803f6105a00fd8349803f602a600fd8427827fa01f302e7007cc0b9401f305f5007cc062c01f3018f007cc245c01f300f9007ec13fc01fb0503007ec261401fb09890283403e609f600f983b5803e609ee00f983e28024a014b0a470052c1434014b050f0052c020c014b00430052c00fc014b02e30052c011c014b00050052c0b9c014b0a430052c0b84014b05f50052c1424014b05050052c1404014b04fd0052c13e4014b041f0052c0cbc014b03310052c214c014b07470052c1d14014b07430052c0a34014b08590052c0a5c014b04f70052c08ec014b032d0052c13ec014b04ff0052c140c014b05070052c092c014b018f0052c0644014b00a5007cc273c01f3016f007cc085401f301f7007cc257c01f30541007cc1f1410d500a5820b802960bfa00a5821280296124a00a5837d80296065600a5816380296022e00a58379816220107041f0041c0474010709db0041c1814010708530041c1d0c010704f70041c1df4010704fb0041c141c01070503027f4010e05aa0043801f8010e008e004380028010e148e004382878010e05c2004380528010e0cae004380218020e05760083805c8020e0176008380288020e06520083851d8263200a301bd04dc4010e148e004382868010e014a004380798010e00a20043801f8010e008e0043816a8010e05c20043832b8010e05c6004380028010e0a1e004381738010e1486004382fa8010e0086008380158020e01f2008383a88020e01fa0083827f8020e1432008380838020e09e6008382fe8020e037a008384dc8020e0106010980fd8273a01070a470041c1434010700a50041c03cc010700430041c03e4010707b10041c21340107041f0041c17d401070a430041c0b9c0107050f0041c0014010700470041c00fc010702e30041c0b54010702e10041c195c010700510041c00ac010707510041c03f4010704ff0041c2864010701070041c13cc010705370041c13dc010705090041c1414010705010041c17f4010701bd0041c26e4010701ff0041c15040107027d0041c13f4010704f90041c14e4010704590041c080c010704b70041c26c40107052d0041c0f6c010700830084c11040bb1008382348020e0bea0083813e8020e1276008382888020e12ee008383d88020e1486008384e48020e0306008380c68020e143e008380418280201fb0459007ec0a7c01fb041f007ec13ec01fb04f7007ec024c01fb0853007ec177c01fb010d007ec26e401fb0113007ec07fc01fb018b007ec289c0ed5) (ReplayFast.packedGroup 3 0xab801d802ae11b200ab8270802ae035200ab81588185200b7003f002dc001400b70055002dc081c00b70427002dc108400b70463002dc011c00b70041002dc0a3c00b70a47002dc143400b7050f002dc020c00b70043002dc0a5c00b709fd002dc1b5400b7020b002dc10dc00b70855002dc141c00b70503002dc13fc00b704fb002dc13dc00b7073b002dc13cc00b7077f002dc252400b7038b002dc173400b705ed002dc029400b700bb002dc0b8c00b7029f002dc290c00b70467002dc119400b7077b002dc107400b7041b002dc106400b705b9002dc0f4c00b700f7002dc03f400b70105002dc01c400b7006f002dc063c00b70429002dc163400b70519002dc21c400b7034b002dc058400b7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x418521801060566004180528010601760041802080156051e0055814b801560bda0055842a8015607160055820b801560a0e005582818015609fe0055802a8016e0422005b81038016e00b600ab83b5802ae03ee00ab84e7802ae07c600ab80b2802ae09de00ab8492802ae030a00ab80c8802ae0eee00ab844c802ae0dce00ab8169802ae063a) (ReplayFast.packedGroup 1 0x106148e00418286801060a1e004180418010600860041801f8010605c60041802380106000a))))
def a12 : List (Nat × Nat) := [(32,0x13c09304881fc08002f), (33,0x24c12207f038817808002f), (40,0x19e0c105f027c126091), (65,0x71419e09304881fc0be04f), (124,0x7142fe0f8070030416c09304001fc0fa079030817809e03e010007c02000e), (126,0x5f816c09304001fc0fa079037017809e03e), (132,0xc680f606082f8126036), (135,0x7141fc0f806082f816e093)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1dd003ac12b400eb0437003ac121c00eb05cb003ac0b4400eb079b003ac1b7c00eb075904e74018e148e006381738018e0a1e006380028018e00c20063825b8018e012e006382868018e004a006380198018e1486006381598018e0bea006382848018e0a0a006382808018e083e0063819a8018e06be006383b58018e0a82006381ac8018e109e006382228018e0162006382748018e09fe0063827b8018e01fe006380ee8018e0a06006384bb8018e14320063829b8018e0682006382838018e09e6006381258018e1336006382f68018e055200638031801d608b2007584bf81f4200db0a470036c0b9c00db050f0036c001400db00610036c00cc00db0a430036c0acc00db02e10036c119c00db04650036c109c00db04230036c107400db04190036c118c00db05b90036c10e400db095d0036c258400db01ed0036c07dc00db05f70036c18cc00db04a50036c1f7c00db09cf0036c11ac00db046f0036c09e400db047b0036c1e6400db058b0036c18dc00db05ed0036c091400db027302a44016e05ce005b80308016e096e005b804b8016e004a005b845e8016e00b6006d8353801b609fe006d8156801b60ed6006d821c81d52007f0a47001fc1434007f0025001fc290c007f0041001fc1a44007f02dd001fc0014007f02e1001fc118c007f0467001fc1194007f077b001fc0a4c007f028d001fc2164007f0297001fc1724007f003f0036c059400db01610036c178c00db01270036c273c00db07590036c05bc00db07b10036c0ac400db01f70036c1dfc00db068b0036c0d7c00db007102c64018603c6006183878263a008300330020c001400830a470020c143c0083050d0020c0b9c00830a430020c010400c302970030c015400c300430030c078c00c3070f04c74010e0302004381738010e05ca0043825b8010e012e0043802d8010e09fe0043802180186046e0061822a8018603ba0061821c827ca00b70097002dc0b9c00b705f5002dc140c00b7027d002dc141c00b707b1002dc011c00b705e3002dc077400b700b102e440156052e005580c08015605ce00558159801560bea00558284801560a0a005582808015609fa0055827c8015605fa005582de80156099e0055805880156131e005584ce8015610da0055815a80156096e005580218015605e20055850c8015607660055802a8016e0b66005b84ae8016e12c2005b80fb8016e05da005b84e78016e0056005b803b819fa00ab04b7002ac17d400ab0509002ac141400ab0501002ac13f400ab04f9002ac107c00ab02ef002ac14e400ab04f5002ac215c00ab0181002ac05f400ab02b3002ac107400ab041b002ac106400ab07cb002ac22b400ab06bf0290401060316004180c08010600660041800280106148e00418287801060a1a0041817380106148600418159801060bea00418284801060a0a004182808010609fa0041827c80106083a0041820d8010605420041820c80106083e0041802080156088a005581498015601620055815a8015603ba005580f1801560aca0055825b801560a720055827a801560086005582818015614320055813e801560a0e005583a8801561276005580238015610ae005581788015600aa005b83e58016e108e005b835f8016e00520520802ac0b9c00ab05f5002ac142400ab0505002ac140400ab04fd002ac13e400ab05b3002ac257400ab0961002ac083c00ab02ed002ac267c00ab0a1704364011e084e004782128011e004a0047845e8011e0cfe004783538011e0562004780368011e0bae0047803f8011e00f6004784e78011e0682004782268011e03ee01f48021c12dc008701810021c0b94008702b30021c107c008704ff0021c13ec008702370021c13dc008705b90021c2574008709610021c215c008708530021c00940281004180c58010603020041801980106000a00418523801060a1e004182868010605ce004181728010614860041817080106083e0041817e801060b920041819d801060bc6004183d8801060a0e004184a4801061482004182818010609fe0041827d8010609ee0041829b8010609e60041801f80106131e004184ce80106096e004181a780106012e0041845e8010600820043811b8010e139e0043821c8048200830a470020c1434008302b30020c169c00830953003a400fe0b92003f82f1800fe0f62003f8283800fe0a06003f827f800fe09f6003f827b800fe070a003f807f800fe083e003f8146800fe10b2003f838b800fe0fa2003f822b800fe0b82003f8154800fe0382003f8457800fe0d4a003f8187800fe021607ac8019c001400670a470019c143c0067050d0019c0b9c00670a430019c011c0067003f0019c0b8c006700830019c010c006709ed0019c0104006701bd0019c06b4006706050019c01440067095f0019c0aec006702110019c081c006701fb0019c18a4006709cf0019c0a6c00670033002ac0e2c00ab0385002ac0c3c00ab028d002ac216400ab01b9002ac13bc00ab0321002ac05e400ab0061002ac0ebc0d6500338020800ce000a00338523800ce0a1e00338028800ce03f6003384e7800ce05ce0033801f800ce040e00338105800ce09b200338286800ce010600338021800ce13da003380de800ce035a00338108800ce0c5600338211800ce084a0033830e800ce047e003380ff800ce057600338023800ce0c0a003384af800ce05c600338521800ce084e00338210800ce08c60033801980156051a0055842c801560daa0055820b8015601fa005581f18015602ca0055821b801560322005583558015605a60055831a80156045e005580e98129a006709cf0019c290c006704630019c119c006704650019c1dec0067041d0019c106c006704190019c1734006708550019c1cec006703810019c0c340067035b0019c25240067077f0019c13cc006703db0019c0434006701530019c0edc006706930019c2104006701830019c06140067018f0019c00cc00ab00a1002ac226c00ab0519002ac01c400ab03c9002ac1cf40b19) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xa5825b8029605ca00a5802080296148600a583498029605b200a580368029600c600a5803480296012e00a582868029600b600a5804580296079e00a584838029602b200a580ab80296024e00a583488029605ba00a58234802960ac200a5828880296006600a581708029608c600a582338029608ca00a583bd8029600ea00a582f68029602ca00a580b0802960f4a00a584e78029602de00a582b4802960b9600a582268029603f600a5829a802960a4a00a580588029601fe00a5829880296041e00a583b880296133e00a582e0802960e8600a582c08243200eb0a47003ac0b9c00eb050f003ac001400eb0061003ac290c00eb02b3003ac109c00eb041d003ac108400eb0459003ac27cc00eb) (ReplayFast.packedGroup 2 0x31c291c00c702e70031c143c00c700050031c00fc00c700610031c12dc00c7050d0031c009400c70a430031c010400c706930031c0b6400c700330031c01b400c700630052c0294015704450055c110c015703850055c0c3c015700ff0055c019c11d500a585238029605ce00a5828780296000a00a5801f8029600c2))))
def a13 : List (Nat × Nat) := [(25,0x9304881fc08002f), (31,0x4041e209304001fc0f005e02000f805e011), (32,0x2fe0f104982000fe07802f010007c02f), (33,0x7142fe100078833c1820a804982400f006e02780f805e011), (35,0x6af0970304158093037019009e03e01800bc052011), (42,0x38a17f078838419e0c104982400f006e02780f805e010), (45,0x38a12e08003d81e20cf060824c0f006e02780f805e011), (48,0x4001e20cf0628304152093), (49,0x78838012608003f81e00e005e02000f805e011), (58,0xbf04001fa0fa07882e012608003f81e00cc06402f010006e02f)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb825b8002e1206000b804b8002e117a000b84718002e010a000b80188002e102e000b82e78002e0f5a000b814c8002e01ea067c8000c00cc000300050000c291c0003050f0000c143400030a430000c00fc000302e30000c0004001704390005c1114001702fd0005c01b406bd0001801f8000605c60001800280006148e000182878000605ce000180008002e08aa000b80ee827ca000300010005c0014001702b30005c291c001702e70005c143c0017003f0005c0b8c001700610005c2574001701f70005c273c001705b90005c2584001704b70005c00cc0017050d0005c290c001704ad0005c002c005702fd0015c0bc4005702ed0015c02c4005700410015c023c005700770015c00ac0087020f0021c0814008705ed0021c19fc0087097f0021c02cc008708b901754002e148e000b81738002e0a1e000b80028002e007e000b81718002e00c2000b82568002e0002000b81598002e12ba000b80fb8002e139e000b82dc8002e12c2000b825b8002e0066000b82868002e1486000b82fa8002e084e000b82118002e0832000b82318002e004a000b80218002e012e000b802a8002e0162000b80208002e041e000b81028002e0bda000b84bf8002e09b2000b80b68002e07c6000b82c58002e0962000b82488002e129a000b816c8002e00b6000b80f68002e010a000b80468002e094a000b823d8002e08de000b81668002e0c6e000b81698002e0c2e000b813b8002e0582000b82818002e14b6000b83d78002e0a0e000b80058018e0bae006385148018e00fe006381888018e0766069c802ac025c00ab0025002ac108400ab0425002ac172400ab0331002ac0d3c00ab05e3002ac0ecc00ab0077002ac1ec400ab08c9002ac19fc00ab029b002ac005c00ab001b002ac021400ab0321002ac1eb400ab0457002ac1cbc00ab055f002ac17e41181000185238000605ce0001828780006000a0001801f8000605c60001803080006096e00018019800060a1a00018521800060566000180008015605fa005582e48015606be0055801280156012e005582f180156117a005583d880156010a00558045801561482005584ce80156069e005581d9801561156005584b380156061e0055807a801560036005584cf801560552067a8000c291c000302e70000c143c000300050000c00fc000302e30000c0184000304b70000c00cc0003050d0000c290c000305f50000c1424000305050000c14040003041d0000c106c000304190000c107c000300b10000c0ad4000301dd0000c12b4000300410000c17b4000301970000c05b4000300550000c010c000304910000c0b64000304e90000c016c0003008b0000c0234000300ef0000c000400c703590031c150400c703350031c1dac00c703410031c133c00c704f70031c14dc00c704ff0031c0ecc00c703e70031c0c1400c704f30031c286400c708a70031c001c00c703d70031c146400c7006b034c40006148e00018287800060962000182348000614860001824880006082a000182888000605b20001828680006004a000181598000608360001837180006096e0001817280006079e00018034800060faa000180ab80006120e0001803a8000609fe0001827d8000609ee000183ba800060766000181f38000610ea0001803180006000200a584b380296028609d2803ac17d400eb0469003ac107c00eb0503003ac25dc00eb0a5b003ac141c00eb07b1003ac218400eb05d7003ac14a400eb08ed003ac0b4400eb00d7003ac097c00eb00eb003ac0af40b510055801980156000a00558523801560a1e00558286801561486005582fa8015608d20055820f8015610ae0055817d801560b66005581788015609ee005582888015609f60055827f801560a060055813e801560a0e0055817b8015600c60055802a801d602ae04908031c0f9c00c707b10031c179400c705d70031c01ec11a1004182138010608420041822c80106090e0436801fc00cc007f0005001fc291c007f050f001fc0b9c007f0a43001fc0b84007f05f5001fc0a84007f041f001fc0104007f0693001fc1a44007f02dd001fc00fc00c708570031c0bbc00c702fd0031c16f400c704f70031c111400c702930031c02c400c7098f0031c267400c704fb0031c12b400c704ff0031c03c400c709770031c09f400c705b30031c211400c701570031c01d40bd9003f8002800fe014a003f801f8018e08720063822280d7a007f00a5001fc018c007f0a43001fc291c007f050d001fc143c007f0005001fc0104007f0693001fc0b64007f003f0055c016c015700850055c0b9c015700610055c12dc015700970055c0094015700330055c0acc015705f50055c02ac01ef07b1007bc178c01ef05c9007bc133c01ef0a11007bc02c401ef099d007bc12b401ef00f1007bc1dac01ef084f007bc0c1401ef04ff007bc001c01ef0977007bc296c01ef024b007bc28a401ef05ed007bc181c062500f18002803c6148e00f18521803c6056600f18213803c6084200f184ae803c603ee00f18102803c6139e00f1821b803c60f3200f18243817b2015702e70055c0184015704690055c1064015704630055c107c015705070055c2904015705030055c2674015704ff0055c13ec0157076b0055c1d54015701090055c13dc015707750055c2584015702ad0055c1294015708530055c25e40157047b0055c083c107d00a5852180296148e00a58286802960a1e00a5800280296008200a583498029605b200a5801f8029600b600a580458029605ce00a5803080296096e00a5804b802960d2200a5816e8029608d200a582b0802960a2200a581728029608ce00a582328029608c600a581e78029600d200a580ab8029602b200a584838029600da00a5803a802960bda00a580b0802960f4a00a582b4802960bae00a58292802960a6200a583b880296019200a5806281eb200db02e70036c018400db04b70036c111400db04430036c172400db030f0036c178c00db08f10036c1ec400db034f0036c29041339) (ReplayFast.packedGroup 3 0x463001fc119c007f0465001fc1dec007f099f001fc087c007f030d001fc07ec007f0007001fc273c007f08e7001fc1a64007f03b7001fc05d4007f0157001fc0f1c007f00ad001fc01fc0b19000b8005800fe0552003f802e800fe00ae07b28015c11540057035b0015c2154005705070015c140c005704ff0015c1434005700250015c11140057073b0015c13cc005709490015c10740057041b0015c1064005702210015c0874005702a90015c06cc0057032f0015c002c005709c70015c17b4005705970015c071c005707fd0015c0c74005703e90015c0074005703af0015c013c0057004d0015c1b0c005708b5028c4002e06b6000b842a8002e0a0e000b82818002e09fe000b80128002e0566))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb8005800fe065e003f801f8010e0552004380dd8010e037e004381868010e0a6a0043807f823aa007f035b001fc290c007f0a47001fc1434007f0033001fc0be4007f04b7001fc22f4007f00b3001fc029c007f008b001fc0f3c007f02b3001fc2154007f0507001fc140c007f04ff001fc240c007f077f001fc1734007f0005001fc0b9c007f) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xb80128002e000a000b82228002e0712000b84a58002e1486000b81708002e08c6000b82338002e08ca000b83bd8002e08aa000b80158002e056a000b80ec8002e096e) (ReplayFast.packedGroup 0 0x2e06b6000b85238002e0a1a000b80198002e05f2))))))
def a14 : List (Nat × Nat) := [(0,0xf104981fc0f007002f010007c02f), (5,0x10007c83c016c0ad04982040fe07002f010007c02f), (32,0x1fa0f906082e0148093), (42,0x38a0f806082b013c09303c01b809e03e01d80bc052011)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x215002ec07ec00bb05c1002ec291400bb003f002ec1a4400bb02dd002ec1d6400bb02b1002ec19fc00bb08d7002ec021400bb014b002ec19ec00bb0681002ec1a0c00bb091b002ec038c00bb040d002ec034400bb05d703d6400fe0136003f841c800fe05ca003f8521800fe02ee003f80c0800fe031a003f833e800fe0cf6003f833f800fe0d02003f8341800fe1236003f8068800fe01c6003f8418800fe0bae07ac8017c026c005f0a470017c1434005f01010017c0094005f08390017c0014005f02e50017c290c005f02b30017c169c005f000b0017c0604005f018d0017c19fc005f081b0017c1a04005f06830017c246c005f02b10017c0b4c005f07070017c175c005f07a90017c141c005f07ad0017c140c005f01330017c254c005f0931025b4002e1486000b82318002e08ce000b82328002e0ef6000b83cc8002e0d22000b82858002e0c02000b80b48002e0f1a000b82c68002e0f62077e8000c00cc000300050000c291c0003050d0000c290c000302e10000c118c000304670000c11940003077b0000c1e7c000304690000c0004001708550005c0e240017038b0005c252c0017051f0005c0be4001700250005c002c005f02e30017c0a24005f02950017c15bc005f05350017c00bc007f04ef001fc062c007f0717001fc0c74007f0457001fc1704007f01c1001fc0aa4007f030d001fc22bc007f06cb03d6400be05c6002f842a800be0a0e002f8281800be09fe002f84e7800be1252002f80b7800be089a002f810a800be03ee002f8112800be0b82031c8005c2154001705070005c140c00170a470005c1434001700330005c0be4001700250005c0014001704450005c290c001702b30005c109c001704250005c002c005f00430017c00bc007f034b001fc0244007f003f002ec021400bb067f002ec0ac400bb0077002ec254c00bb044d002ec07dc03e9003f8222800fe0e76003f8279800fe10aa003f84a4800fe009e003f8154800fe00ba003f81bb800fe0f5a003f84a8800fe01f6003f818e800fe1452003f802f800fe0532003e802ec215400bb073b002ec13cc00bb004f002ec122400bb004d002ec0a6400bb000d02e74013e1292004f820e8013e0836004f820c8013e0f26004f83d68013e01ea004f800d819ea008705b90021c0be4008700250021c1cec008704f30021c2154008709490021c0b9c008702b30021c12dc0087095d0021c25840087005b0021c07dc0087032f0021c0224008700850021c273c008700070021c0c340087099f0021c0704008702a90021c207c06390007804b8001e004a000780038010e00ae004383f88010e0cfa0043807a81eb2005f0a470017c002c005f05b90017c2154005f05070017c140c005f04ff0017c27f4005f04630017c119c005f04650017c1dec005f077f0017c149c005f050d0017c00cc005f02f90017c0094005f00050017c1114005f073b0017c13cc005f09490017c1734005f03990017c290c005f02e10017c1074005f041b0017c1064005f01d90017c271c005f04f10017c2654005f09970017c17b4005f02a90017c14ac005f01ff0017c07dc005f032f0017c273c005f01650017c0f8c005f00430017c165c005f01c70017c1ff4005f031d0017c0074005f003b0017c0ebc005f004f0017c05ec005f07810017c1c94005f04910017c1464005f05f30017c1eb4005f04090017c00bc11d1004380058010e000a004384cb8010e03ee004384e78010e138e004382f68010e148e004382868010e00660043817c8010e004a004385218010e00860798802dc0acc00b7041d002dc106c00b70419002dc12dc00b7095d002dc025c00b701f7002dc19fc00b706a7002dc273c00b7007d002dc01ac0a31004380c88010e02f6004384e38010e09e2004384cb8010e0eb6004382f68010e0552004380ff8010e03ee0043816b8010e065e004384e78010e103e0043844c8010e101a0043818e8010e05a60043837a80dda0017073b0005c13cc00170a470005c21540017077f0005c2524001700330005c0be4001705cd0005c00140017050d0005c290c0017041d0005c106c001704190005c0d6c0017000b0021c00ac00870043002dc05ec00b70181002dc22f400b704b7002dc13c400b70997002dc0aa400b701b3002dc0cbc00b706d1002dc1e2400b70031002dc00d400b7030d002dc146400b701c1002dc00e406390043822a8010e088a004382318010e08ce004382328010e0ef6004383498010e0d22004380ab8010e05ba004382c68010e105a004383cd8010e0bda004380958010e090e004380208010e03ae06408015c291c005709fd0015c118c005704670015c11940057077b0015c21540057077f0015c149c0057050d0015c00cc005702f90015c0094005709490015c1734005703990015c0e2400570a430015c0acc005702a10015c0d2c005700910015c211c005701810015c1a4c005706910015c055c005702dd0015c14ac0057058d0015c11bc0057082d0015c1e6c005704bb0015c04ac0bd9000b81ad8002e148e000b82868002e0066000b817c8002e004a000b80028002e088a000b839d8002e09e6000b842a8002e0efe000b84a48002e0712000b85218002e0566000b81708002e0542000b8005800ae0696002b8048800ae108e002b8042800ae0116002b80158010e096e004380218016e00b6005d8006801760012005d82f9801760f5a005d807a81e4200b70091002dc009400b70855002dc013400b70377002dc1eb400b700fb002dc1fc400b70a29002dc0aa400b70951018e4013601ea004d800d81a52008704450021c0e240087094b0021c118c008704670021c11940087077b0021c1ff4008705970021c14d4008704590021c0104008700ff0021c00fc008702990021c07440087080f0021c0aa40439003f8186800fe0e76003f8279800fe0846003f820e800fe0836003f8210800fe0832003f831f800fe0b9e003f815481e4a005700910015c0ecc005708ab0015c21d4005708a30015c0a640b9d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x758383801d6139e007583ac801d60f5200758158801d60296067e8036c11a400db0a430036c158400db05130036c141c00db05030036c13fc00db04fb0036c13dc00db0a470036c1dfc00db06930036c0b6400db00050036c111400db050d0036c040400db009b0036c009400db02e70036c0b9400db02e10036c1ddc00db07ad0036c031400db00630036c13ac00db06a70036c271400db02ad03aa4018e083e006380428018e0296006383418018e01a20063833e8018e1452006381548018e12a20850802ec291c00bb050d002ec040400bb009b002ec009400bb0005002ec0b9400bb0a43002ec0b8400bb02e3002ec0a2400bb0295002ec20e400bb002f002ec273c00bb016f002ec113400bb) (ReplayFast.packedGroup 2 0x1b6148e006d83bf801b600ba006d8173801b6000a006d8222801b61486006d8349801b605b2006d8274801b60d22006d816e801b60136006d8286801b60202006d8012801b61072006d8231801b608ce006d8232801b60ef6006d820c801b60b1a006d8036801d6058200758230801d60ce200758243801d6005e))))
def a15 : List (Nat × Nat) := [(0,0x4981fc0f007002f010007c02f), (3,0x6ae0e2844009e02f014807c032011), (5,0x7142fc0fc04982000fe06602f00f807602f), (21,0x3c015809304001fc0e005e02000f806e02f), (23,0x3f012608003f81c40bc04001f00ec05e011), (31,0x1c50bf824c10007f03881780a003e017808002200e), (33,0x38a0f006082e016e0a804982400e006e02f013c07c02f), (38,0x88013c09a030016804401c008), (39,0x1ab8afc1c5088024c09e030016808002200e), (45,0x57e0e284b81820b7054024c0dc03e017804401c004), (46,0x2020f904981fc0e205e02000f805e011), (49,0xba012f066830412608003881b80a004902280c002200e), (54,0x6ae0bf03e412608003f81c40d405e02000f805e011)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2e50008c290c002302e10008c01740023006d0008c0684002301950008c0044002707b10009c1d44002705e30009c2134002709930009c1804002704590009c004c005b01770016c0214005b01490016c19fc005b06a70016c033c005b002d0027c175c009f04010027c0ffc0d11002d8204800b6080e002d8248800b60d12002d816e800b605a606408009c0b9c002704450009c1164002704d90009c181c002705f50009c1424002705050009c1404002704fd0009c13e40027041f0009c14e4002704cf0009c143c0027050d0009c1194002704230009c1064002704630009c10940027000f0009c13dc002704fb0009c13fc002700130016c28a4005b067d0016c1624005b08670016c0aa4005b00570016c087c005b05fd0016c07fc005b025b0016c23ec005b061d0016c1184005b02350016c09540e11001381738004e088a0013822c8004e09b2001383038004e099e001382878004e0a1a001382fa8004e0a12001382828004e0a020013827e8004e09f2001382328004e08460013820c8004e08c6001382128004e00120013833d8004e0552001380068004e043e001382c38004e10ce001380298004e0bfa001380ff8004e04b60013847d8004e0c3a001382308004e046a0013812a81c22001305f50004c1424001305050004c1404001304fd0004c13e40013002d0004c2004001308670004c17cc001300090009c004c0f5d002d80168013e0bea004f800c8013e1492004f83d78013e0012052c8007c107c001f05370007c1eac001f07d10007c035c001f04f30007c003c009f05f3051440046088a0011801280046083a0011820d8004608420011820c80046084a0011820f800460a0e001184a4800460a060011827f8004609f60011827b800460022004f83538013e010a004f80778013e01ae004f814d8013e013e004f80168013e0006004f80688013e0a6e004f82798013e0a32004f8027803c60bfe00f18009803c60e6e00f183ba803c610a200f183bb803c60b2e00f1822a803c604ae06688068c141c01a305030068c13fc01a304fb0068c13dc01a3041f0068c0ce401a3033d0068c133c01a306070068c1eac01a307d10068c1fc401a3001903d64000e05ca0003800180346073e00d183d68034601b600ea804fc1a9c013f0085004fc1084013f0425004fc107c013f07f3004fc28a4013f02a9004fc2144013f0457032d40276013e009d81dc80272019f02d10067c1114019f0a430067c0b84019f04670067c0ac4019f04110067c01fc019f040f0067c1244019f09cf0067c1a24019f02d90067c1d64019f02cf0067c1b64019f04870325400460a0e001182818004609fe0011827d8004609ee00118520800460efe001184a480046088a001180128004608d20011820e8004608360011820c80046083e001181568004607620011829b8004609e6001180088033e01da00cf80778033e01ae00cf833f8033e074a00cf828c8033e00de00cf80688033e0ed600cf83aa8033e05a200cf813d811c2002305070008c140c002304ff0008c13ec002304f70008c107c002303b10008c14dc002304f30008c0ab400230a410008c1dfc002309490008c1114002300250008c11a40023041d0008c106c002304190008c031c0023067f0008c0214002300d70008c033c002303fd0008c0b44002305110008c11c4002300110078c146401e3006f0078c1dac01e3027b03aa4004609f60011827b80046083e001181d8800460a6e001182318004608ce00118232800460ef60011839b80046002200f182cb803c60a6a00f183ba803c6138e01b48067c141c019f05030067c13fc019f04fb0067c13dc019f041f0067c0ec4019f05370067c13cc019f0a410067c1dfc019f09490067c0094019f041d0067c106c019f04190067c0344019f05190067c004c019f07370067c0e9c019f07ad0067c02ac019f00cf00754035e084600d782108035e083e00d7834a8035e0cf600d7814c8035e055200d780068035e0c7e07aa8068c107c01a300730068c0e7401a307070068c02ac01a30a290068c181c10a100c7827f8031e09f600c7827b8031e083e00c781d88031e0a6e00c782798031e055a00c782228031e056600c782138031e084600c7820e8031e083600c7820c8031e016600c780638034601d600d181d6803460a3200d180358034600de00d1803980346096e00d183b5803460e0e00d184e38034603de00d180fb8254a018f02b10063c13ec018f04f70063c107c018f03b10063c14dc018f04f30063c0acc018f04270063c1074018f041b0063c1064018f04250063c0e8c018f040b0063c1464018f07070063c01e4018f007d0063c1164018f04870063c1dd4018f09cf0063c1d6c018f01f50063c07dc120500b3820e802ce083600b3820c802ce010200b38209802ce0a3200b381d1803aa015704630055c119c015704650055c1dec015705350055c0e0c0f0d006d8002801b6088a006d8523801b60a1a006d8080801b60136006d8012801b605ce006d8172801b61486006d820c801b608c6006d820f801b61072006d8036802ae02ee00ab80c0802ae031a00ab801f802ae0cfe00ab8340802ae0d0600ab848d802ae055200ab8418802ae0bae00ab8283802ae148200ab8281802ae09fe00ab827d802ae09ee00ab8052802ae058200ab8071802ae08c200ab834a802ae10be00ab800681eaa014b05070052c140c014b04ff0052c13ec014b04f70052c0b94014b041f0052c1ddc014b07ad0052c2544014b00d10052c28a40fa1006d804d801b6148e006d8286801b60202006d8012801b61072006d8002801b6088a006d8173801b605ca006d8521801b60bea006d8348801b60d26006d816e801b605b2006d803a801b600da00a582eb802960b1e00a5848c80296018e00a5820080296019a00a5813e80296029600a5841d8029609fe00a5833f80296055a00a58158802960eaa00a583fd8029602b200a580b58218200eb009b003ac009400eb0411003ac103400eb067f003ac052c0f71) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2d8353800b6005a004f82e58013e1062004f80408013e0982004f828c8013e0c0e004f81ce8013e145203208016c0ab4005b05c90016c178c005b07b10016c141c005b05030016c13fc005b04650016c0b34005b00710016c151c005b035f0016c10e40ea90013819d8004e083e001382e48004e0bc6001383d88004e0a0e001382818004e09fe0013827d8004e09ee0013829b8004e09e6001380808004e0136001380128004e05aa001382328004e010a001380768004e02920013833f8004e0d4e001380598004e055a001382e58004e059a001384798004e00e2001382a38004e072e001381af8004e147607548008c291c0023050d0008c04040023009b0008c0094002302d50008c00140023) (ReplayFast.packedGroup 2 0x27c0404009f009b0027c0094009f0a430027c20e4009f06910027c01d40b95002d819d800b6083e002d82e4800b60bc6002d83d8800b60a0e002d8281800b609fe002d827d800b609ee002d829b800b609e6002d804d800b605aa002d8521800b605c2002d820e800b60836002d820c800b60cfe))))
def a16 : List (Nat × Nat) := [(1,0x357071429c06e02f014009e0110070034012007), (4,0x65d2d4071422009c04c024c0a0030008803801a009), (7,0x17402200b804e0260126050018008802200e), (8,0xf904981fc0e205e02000f805e011), (9,0x4441fc0f804981e00e206e032017809e04001f00bc022004), (22,0x12e08803f41f00c104981fc0f007103201780a003e017804401c004), (39,0x17e07c024c10007f03c01c40c805e02780f805e011), (58,0x10007f03d81c40dc06b02780f805e011), (78,0x4d816c07601f00dc04c016), (82,0x35707142200c1050024c0d205002600c002200e), (85,0x3901c009303501980c8060), (99,0x32e05381f20c104981f00dc06402f014009e02f015809c01c004), (103,0x5f82e010007c830412607f03881ac0bc05001f00c005e02b), (107,0x5d008802e0126050018004401c00c)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5010027c13f4009f02a10027c0184009f099d0027c12dc009f053d0027c023c009f08470027c01e41479002d80c8800b60f8e002d8279800b605b6002d8173800b605c2002d8146800b610b2002d814b800b6082e002d844c800b605ee002d84e7800b602de002d80fb800b603f6002d810a800b60bfa002d84af800b613ae002d82c0803e200530a470014c1434005300330014c17d40053041f0014c215c005304f70014c13ec005304ff0014c2864005300110014c140c005305070014c1ec40053027d0014c25dc005304690014c0bec005305110014c16f4005300010014c001400530a430014c109c005304210014c066c0053026d0014c2644005309c90014c0bc4005301810014c06340053018f0014c1154005301c50014c287c005304b70014c0ad4005304410014c10a4005304370014c009c005306870014c0b3c0053055d0014c1284005300810014c0ab40d15002782138009e0842002782148009e086e0027816b8009e056a002780cd8009e05b6002785218009e05c2002782328009e0846002781698009e028e002783088009e100a002781588009e0b66002783458009e13d2002781568009e08de002782a3807b2002305f50008c1424002305050008c1404002304fd0008c13e40023041f0008c0bbc002305390008c13d40023041d0008c106c002304190008c00a400230027029040006006600018523800060a1a000182fa800060a1200018282800060a020001827e8000609f20001820e8000608360001820c80006083e000180088000610ae000181778000609ee0001829c8000609f60001827a8000609fe0001850c800060002002d8014800b6004e05208000c00cc00030a470000c0044000305bd0000c17d40003041f0000c215c000304f70000c13ec000304ff0000c09f4000305030000c141c000307b10000c14a40003050d0000c0004005b026d0016c2864005b09770016c1424005b05050016c1404005b04fd0016c13e4005b02ef0016c14e4005b04f50016c11a4005b02fb0016c1444005b00050016c0bf4005b04450016c290c005b02e10016c1074005b041b0016c1064005b002d0027c0ad4009f00990027c17c4009f04b70027c1154009f09c70027c1d6c009f04290027c12f4009f02ff0027c092c009f01810027c0614009f018d0027c0644009f004f002bc0b4c00af0137002bc04f400af07db002bc184c00af0611002bc147400af02f5002bc0ac400af01d5002bc06ac00af068b002bc273c00af02eb002bc01cc00af0165002bc168400af003d02904013e05ae004f82148013e08aa004f816a8013e1486004f81598013e05c2004f83438013e1132004f81678013e139e004f80b78013e0942004f80fb8013e055a004f84998013e0d16004f82378013e056207608016c00cc005b0a470016c0044005b05bd0016c17d4005b041f0016c215c005b04f70016c13ec005b04ff0016c09f4005b05030016c141c005b07b10016c14a4005b050d0016c0004005b026d0016c11a4005b02fb0016c1444005b00050016c0bf4005b04450016c0b9c005b0a430016c0b84005b04190016c118c005b002d0027c0604009f014b0027c013c00af05d7002bc147400af0839002bc0b8c00af04bd002bc068400af0993002bc116400af02f7002bc015c00bb02d3002ec09bc00bb0689002ec118400bb02cf037e4015e0832005782318015e0caa005783208015e04aa0057816e8015e08c2005782488015e05b206708027c00b4009f008d0027c052c009f01810027c107c009f00330027c0044009f08570027c13dc009f04fb0027c13fc009f05030027c141c009f07b10027c17d4009f0a470027c1434009f00010027c09b4009f027d0027c11a4009f02fb0027c1444009f05bd0027c0bf4009f00050027c0b9c009f02e50027c290c009f03fb0027c23b4009f004f002bc015c00bb0691002ec10340d010057820f8015e10ae0057827b8015e09f60057827f8015e0a06005782838015e0f62005782348015e05f6005782888015e088a005781708015e0bea005782848015e0a0a005782808015e09fa0057820c8015e08c6005781718015e097a005780d08015e1326005780208015e05ee005781558015e0c0e0057826a8015e13be005781758015e08c2005782d88015e0cda0057829e8015e07ca069c8027c004c009f02e30067400b6083e002d8019800b60022002d842b800b609ee002d827d800b609fe002d8281800b60a0e002d83d8800b60bea002d8523800b60a1a002d8000800b604da002d813e800b61432002d8234800b605f6002d8288800b6000a002d817e800b6088a002d82de800b605ce002d8521800b605c2002d820c800b608c6002d833f800b60d4e002d8009800b605c6002d825e800b60342002d84c9800b605ee002d80168013e0bae004f84768013e00f6004f826a8013e13be004f81788013e0cda04608016c0ab4005b05f50016c1424005b05050016c1404005b04fd0016c13e4005b041f0016c0bbc005b05390016c13d4005b04270016c108c005b041d0016c106c005b04190016c01c4005b00730016c16cc005b05210016c07bc005b007d0016c07dc139d0013841c8004e106205d68008c000400230a470008c143400230a430008c00940023009b0008c0404002300110009c1724002705e30009c1ec40027077f0009c004c005b03970016c0654005b08390016c013c005b05cb0016c0604005b0831033f4004e05c2001385218004e148e001382868004e0002001380088004e0b92001382f18004e0f62001384a48004e0efe00138009800b60676002d820f800b60a0e002d8281800b609fe002d827d800b609ee002d829b800b609e6002d8080800b60136002d8012800b605aa002d8002800b6005a005780c08015e01de005780278015e0982005783038015e0642005785148015e00ae005d8001817fa00af05c9002bc178c00af07b1002bc141c00af0503002bc13fc00af04fb002bc13dc00af067b002bc035c00af000d002bc110c061d) (ReplayFast.packedGroup 3 0x5781738015e0b16005782868015e0bea0057820f8015e10ae0057827b8015e09f60057827f8015e1432005780088015e0a06005782838015e04fa005784bb8015e05f6005780008015e05b6005780028015e1486005781708015e1392005780c08015e031e005780c88015e009e0057842c8015e052e005780f48015e005a0057820b8015e05ee005781698015e0c6a005781678015e100a0057843d8015e0b66005784308015e0872005780908015e112e09ce8027c291c009f050d0027c00cc009f05f50027c107c009f08570027c13dc009f04fb0027c13fc009f0a190027c0044009f027d0027c0bec009f05bd0027c0014009f050f0027c0b9c009f0a430027c0acc009f05090027c1414009f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x501000ac13f4002b0029000ac0be4002b0057000ac0b8c002b0193000ac0674002b0061000ac2674002b004f000ac17b4002b02f7000ac12dc002b053d000ac0234002b0607000ac0ecc002b008f000ac01e4002b02eb000ac0f94002b0015034d4015e0066005785238015e0b7a005782878015e00520057817c8015e09620057820c8015e08c6) (ReplayFast.packedGroup 1 0x2b0033000ac291c002b05bd000ac107c002b0857000ac0004002b0005000ac143c002b02e7000ac17d4002b0509000ac1414002b))))
def a17 : List (Nat × Nat) := [(0,0x24c0fe07802f010007c02f), (8,0x24c12004f017804001e004), (9,0x6af04982000fe07103201780a003e01800bc05600e), (10,0x4981fc0bc04001f00bc02000b), (19,0x2f012e07202f01700ad054824c12007f03c81c40da03e01880bc02000e), (22,0xe285fc2020f1060824c12008003f81e40d805e02780f802000e)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8270017c1f34005f01770017c0634005f003f0017c1104005f00d70017c246c005f06830017c1ee4005f02a90017c004c005f00e30052400ae0002002b80cd800ae002a002b804d800ae148e002b8286800ae004a002b8080800ae1072002b827f800ae05b6002b8002800ae05ca002b8521800ae0566002b8170800ae08ca002b8213800ae0846002b83b5800ae0872002b8090800ae03da002b84e7800ae12a6002b816c800ae0a8e002b823c800ae005e002b842e800ae05be002b80d1812da005300270014c13fc00530a470014c1434005300150014c0094005300010014c0b6c005300050014c290c005302b30014c0b84005304650014c109c005304230014c00a40057009b0015c19fc005706a70015c0ab40057006b0015c01bc005704b70015c1dac005704410015c0484005701ed0015c254c005705470015c11e410b900298014800ae004e002b8523800ae0a1a002b800a800ae004a002b8000800ae05b6002b8019800ae000a002b8521800ae05c2002b8231800ae08ce002b8232800ae0ef6002b8213800ae084a002b842a800ae0efe002b8293800ae009e002b8349800ae02f6002b80c1800ae00ba002b82dc800ae07a6002b8015801b600de006d804e801b61402006d822a801b60d16006d801a801b6139e006d8158801b6065e006d80fd807d200bb0463002ec119c00bb0465002ec1dec00bb0855002ec1dfc00bb0527002ec173400bb0399002ec009400bb02b3002ec0d6c00bb002d002ec10e400bb0043002ec048400bb031d002ec273c00bb0457002ec015c00bb052b002ec01cc00bb06a7002ec1a2c00bb02b5002ec0ac400bb0953002ec10a413f1005781ad8015e0872005782e68015e084e005782118015e08de005780e78015e0a36005780f68015e00fe0057823c8015e0cfe0057842e8015e0122034a8027c1734009f03990027c0004009f00330027c0014009f0a470027c1434009f0a430027c109c009f04230027c0b64009f01530027c053c009f035b0027c14ac009f04390027c010c009f01cf00f6400a6004e00298523800a60a1a0029800a800a6004a00298000800a605b600298019800a6000a00298521800a6056600298170800a608c600298233800a608ca002983bd800a60336002980c9800a602b60029842a800a60b9a002982f6800a60efe0029822c800a60a4e002980148013e0922004f80278015e06b60057821c8015e0086005780908015e139e005780b48015e0b1a005781668015e00e6005783538015e0d16005781588015e056a005784a98015e085209f88027c1734009f00250027c22f4009f006f0027c12dc009f06a70027c1a2c009f00910027c0ac4009f04110027c0d2c009f09310027c09c40a3500298000800a6033600298002800a60326002982f6800a605c20029816d800a6098200298303800a6063a00298523800a60a1a0029800a800a6004a002980bd800a6030600298016800a607a600288016c0d6c005b04390016c043c005b01210016c07fc005b09cf0016c0cbc005b0053040f400a6000a002980cd800a60326002982f6800a608b2002980ad800a6148e00298286800a6004a00298521800a60b720029845e800a600de0029804e800a614020029825b800a60d4e0029801a800a6139e00298220800a609ae002980fd80cba004f0a470013c1434004f00150013c0094004f00010013c290c004f05f50013c140c004f027d0013c296c004f05070013c24ec004f07b10013c2154004f019b05104005600020015801980056000a00158523800560a1a00158172800561486001582fa800560a1200158282800560a020015827e8005609f20015823480056083a0015820d8005608320015820f8005610ae00158177800560b7a0015817d8005609ee0015829c800560a220015827d8005609ea0015827f800560a06001584bb8005614320015813e800560a0e001583d8800560bc60015800880056002a002782908009e0052002784e48009e0302002780c18009e0312002780c68009e031e002780168009e0b9a002781368009e038a0027850f8009e096e002782f88009e08820027822a8009e004e004f83438013e059e004f80978013e0252004f842e8013e0f5e004f84768013e055a004f84d38013e039e004f80758013e0a82004f81d08013e02a6009c8016c107c005b00330016c215c005b04f70016c13ec005b04ff0016c140c005b05070016c17d4005b0a470016c25dc005b00010016c290c005b05bd0016c09f4005b02fb0016c00a4005b09c90016c0644005b018f0016c0604005b04190016c2864005b05090016c1414005b05010016c13f4005b04f90016c0bbc005b05390016c13d4005b041b0016c1074005b00150016c1484005b050d0016c0044005b02db0016c0014005b050f0016c0b9c005b02e10016c118c005b058b0016c12c4005b004f0016c2164005b02970016c07a4005b002d002bc105c00af02f7002bc0b4c00af0635002bc0b3c00af0805002bc21ec00af05b3002bc218400af0439002bc048400af089704e74013e0bea004f82848013e0a0a004f82808013e09fa004f80308013e133a004f825b8013e0a7a004f80358013e011e06a68014c1064005305f50014c291c0053041f0014c00cc005308570014c13dc005304fb0014c13fc00530a190014c1424005305050014c1404005304fd0014c13e4005302ef0014c14e4005304f50014c106c0053041d0014c0054005305210014c1434005300110014c140c005305070014c1ec4005304690014c0bec005305110014c16f4005300010014c00140053050f0014c0b9c00530a430014c118c005302e30014c066c005301930014c06740053015b0014c0be4005305ed0014c0bdc0053058b0014c12c4005300610014c2674005309af0014c181c005304b70014c14f4005302b50014c0bac005303d90014c0ecc0053006b0014c0f94005306a70014c06040053008b0014c0234005304910014c1c840053069f0014c1ebc005305950014c10440e59) (ReplayFast.packedGroup 4 0x14c009c005304ff0014c13ec005304f70014c291c0053050d0014c0054005300250014c0004005302db0014c00cc005300050014c290c005302e10014c118c005304670014c11940053077b0014c109c005304230014c10740053041b0014c10640053041f0014c13ac005305370014c13cc005300290015c00ac005f08550017c2524005f077f0017c1464005f05270017c0174005f035b0017c10e4005f00430017c0484005f002f002bc273c00af068b002bc015c00d702ad0035c151c03d9005d8027801760b9a005d81cc80176148e005d828680176002a005d8012801760002005d816d801760066005d8002801761486005d817080176084e005d820d801760842005d820c80176117a005d825b801760882005d8017801760cfe005d834580176056a005d804880176055a005d8038801760696005d842e801760a56005d822a801760852005d81678017604c6005d821b801760dee005d816b801760c3e005d801f8017605c6005d8260801760396021c801fc1a4c007f018f0402400be10aa002f83bf800be0b9a002f8231800be08ce002f8232800be0ef6002f8040800be00fa002f803c800be0b1a002f828d800be139e002f81a5800be059a002f80ec8279a00570a430015c291c0057050d0015c0054005700250015c13ac005704ff0015c13ec005704f70015c0004005700050015c0b94005702b30015c066c0057009b0015c04040057067f0015c1a9c005702ad0015c00ac005f))
def a18 : List (Nat × Nat) := [(10,0x24c0fe05e02000f805e010), (19,0x65d078039012607f02f010007c02f), (20,0x12e078039012607f02f010007c02f), (22,0x38a11e07f03e01e00c104981c00bc03e01b007402200e), (31,0x10007f03c81d80e806e034017807c037), (39,0xe2e0f004981fc0ee07002f010007c02f)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3582d7800d6100e00358086800d60eca05308017c141c005f05030017c13fc005f04fb0017c13dc005f05b90017c0094005f02e70017c0acc005f041f0017c0184005f099d0017c12dc005f07750017c025c005f08bd0017c23c4005f03b30017c0214005f07ab0017c259c005f04430017c03d4005f001b006b400b60002002d8014800b607a6002d80a9800b6148e002d82dc800b60a1e002d8013800b60962002d820c800b608c6002d8173800b60b16002d800a800b6000a002d8286800b61486002d8159800b608d2002d83d8800b6005a002f8030800be133a002f825b800be012e002f845e800be00d2002f80c0800be0116002f8053800be10fa002f8500800be0142002f8248800be1276002f84e7800be077a002f816e800be0a22002f83ac800be0d3e002f825d800be05a205948016c054c005b02e30016c2164005b02970016c07a4005b06930016c105c005b07510016c063c005b01910016c00fc005b089b0016c0b3c005b05e10016c18d4005b01630016c0444005b02d30322400a6004e0029800a800a600020029816d800a6000a00298523800a60a1a00298173800a61486002982fa800a60a1200298282800a60a020029820f800a60052002d8016800be0ed6002f8427800be06ba002f82a0800be09fe002f827b800be12ee002f852d800be005e00358171800d610b20035814b800d61392003583a8800d60316003584d1800d600ce00358154800d612be07aa8017c00a4005f07b10017c2134005f041f0017c17d4005f05090017c1414005f05010017c00b4005f05410017c13dc005f05370017c13cc005f0a470017c1434005f00150017c1dac005f04ff0017c296c005f0a190017c25dc005f035d0017c213c005f00270017c0b54005f00250017c0004005f00050017c143c005f02e70017c290c005f02b30017c1064005f04630017c0184005f099d0017c12dc005f07750017c025c005f099b0017c011c005f02a90017c0604005f09c90017c064c005f019d0017c056c005f05ed0017c1d44005f04910017c181c005f02dd0017c0c4c005f085b0017c017c005f04610017c1cd40f55002d8014800b60f62002d8523800b60a1e002d8013800b60962002d820c800b608c6002d8173800b60b16002d816a800b6002a002d8000800b605b6002d8002800b60a1a002d8521800b60566002d8170800b60bea002d8234800b60872002d8087800b60242002d80ff800b6139e002d8016800be09f6002f827f800be12ee002f813e800be1276002f8294800be0a22002f8017800d60bda0035842c800d600c2003584ce800d6135e0035825b800d602ba0035815a800d608de00358023800d60a3a003580c0800d602d2003584e4800d602b604908017c17d4005f0a470017c1434005f00150017c00b4005f04fb0017c13fc005f0a5b0017c09f4005f00270017c0004005f00050017c143c005f02e70017c290c005f02df0017c064c005f04170017c13bc005f01810017c062c005f01910017c2264005f02d30017c00bc006b0297001ac081c006b0215001ac1d44006b05c1001ac29141345002f8258800be0832002f8231800be0b16002f8030800be133a002f8310800be096e002f815a8011a005b0a470016c143c005b00270016c12c4005b04190016c118c005b02e70016c162c005b050d0016c0054005b00250016c0004005b00330016c0014005b02e50016c290c005b041f0016c13dc005b00170016c214c005b02df0016c064c005b04170016c13bc005b01650016c0f8c005b01810016c0644005b06c50016c22fc005b08990016c0b4c005b002d0017c0184005f099d0017c1884005f04b70017c0ad4008d002d814b800b6040e002d810a800b60ea2002d82e0800b6148a002d807f82622005300270014c291c0053050d0014c0054005300250014c0004005302db0014c00cc005300050014c143c005302e70014c290c005302e10014c141c005305030014c13fc005304fb0014c1dac005304390014c043c005301210014c273c005300170014c064c005300010014c290c00530a470014c0b9c0053050f0014c0014005300330014c00540053050d0014c0094005300270014c141c005305030014c13fc005304fb0014c0b84005302db0014c043c005300170014c105c005302b30014c07fc005305f70014c13dc005309490014c12c4005304190014c118c0053058b0014c11a4005304670014c11940053041f0014c13bc005309250014c0604005301910014c1ddc005304eb0014c22640053049d0014c14dc005302d30014c13cc0053005b0014c078c005300610014c153c005302970014c11c40053063305054005e09ee001782588005e0832001782318005e0b160017816a8005e083e001782f68005e10b20017822c8005e00c2001784ce8005e135e0017825b8005e0eea0017815a8005e041e001781d98005e1192001784bf8005e002e07d08013c291c004f050d0013c0054004f00250013c0004004f00050013c0b94004f0a430013c009c005304ff0014c13ec005304f70014c00a4005b01810016c0214005b014b0016c00b4005f019b0017c026c005f01010017c209c005f06910017c246c005f06830017c1ee4005f08390017c1dac005f00750017c175c005f012f0017c10e4005f07ad0017c038c01ad002d8014800b6014e002d80c0800b60112002d8043800b6148e002d8286800b6002a002d8012800b60002002d816d800b6000a002d8287800b61486002d8170800b608c6002d8233800b608ca002d83bd800b60542002d839d800b610aa002d81c4800b609e6002d84a4800b60efe002d8293800b6009e002d8349800b60922002d80c9800b60982002d82f6800b60c0e002d818e800b6005a002f82dc800be07a6002f8015800be065e002f80df800be04b6002f84dc800be1176002f80fd800be061a002f84e7800be00be002f8500800be02d2002f8450820ca0057041d0015c106c005704190015c014c005707890015c1b44005700350015c00e40a31) (ReplayFast.packedGroup 3 0x4170014c1d44005301810014c062c0053018f0014c1c7c005300ff0014c1f14005308bd0014c249c005303090014c12dc005302a903824009e002a002780008009e000a002785238009e0a1e002782868009e05ce002781728009e1486002782338009e08ca0027820c8009e08c60027820f8009e004e002982c5800a6096200298014800b60b72002d80a9800b607a6002d8016800d60a0e00358281800d609fe0035827d800d609ee00358017800d605c60035842c800d6052e003580f4800d60d260035820b800d60302003580c1800d6031e0035801f800d611360035838f800d6117a003583a0800d6059e003583d6800d60ece0035825b800d60ee20035831a800d6109200358169800d60f56))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x298521800a60b72002980a9800a607a600298014800b600c2002d825b800b6117a002d8034800b60302002d8053800b61402002d8349800b6098e09ce8014c0004005303d30014c054c00530a470014c009c00530a410014c12fc005300150014c0b6c005300050014c1434005302e50014c290c005302e30014c2164005302970014c1a4c0053) (ReplayFast.packedGroup 0 0x298013800a6002a00298000800a6000a00298523800a60a1e00298286800a605ce))))
def a19 : List (Nat × Nat) := [(11,0x5f8078839019e0c506082fc12609003e01b808003e01d80bc02200e), (19,0x39012607f02f010007c02f), (20,0x78824c0fe05e02000f806e02f), (21,0x2bf047812607f02f013c07c03700f8074022004), (23,0xd5c1c508003c41c80cf060824c0dc04f01f00dc05e011)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x41d0006c106c001b04250006c107c001b02e90006c0474001b00270006c1df4001b074d0006c13fc001b05070006c06fc001b04fb0006c1d9c001b048d0006c1874001b04f70006c1cd4001b020d0006c2824001b06670006c1f44001b09630006c1eac001b08f50006c2704001b03af0006c094c001b029b0006c1724001b06750006c067c001b00c1005e400061486000182348000608ce000182328000608460001820c8000608c60001821280006083e000185238000605ce00018286800060a1e0001800280006006600018000800360592000d808e8003601ce000d8072800360232000d84ed800360236000d80138003609fe000d827d8003609ee000d842b8003610a6000d80df80036091a000d830e800360576000d80ff8003603f6000d811a800360ed6000d84e780036001a001784a48005e0efe001785208005e002e002d8014800b60ee2002d8298800b60a4a002d82f1800b6109a002d84a3800b60a6e002d804d800b609e6002d8017800b6005a003d8160800f608c2003d839a800f60f56003d801c800f60c46003d8129800f60b92003d82be800f60c02003d8303800f60fa2003d81f0800f60032003d81d7800f600be003d841b800f6007a0982801cc0a540073028f001cc17240073057d0300400be0cbe002f82db800be0c4a002f8384800be05c6002f8300800be058a002f82e4800be02a6002f81e9800be113a002f80c7820aa005b0a470016c1434005b00010016c0474005b041f0016c009c005b04ff0016c13ec005b04f70016c214c005b00050016c1094005b02c90016c108c005b09db0016c06fc005b048d0016c07ec005b09cf0016c0034005b07770016c2544005b07d10016c0f84005b07ad0016c00cc005b08570016c11a4005b077f0016c2904005b0a430016c143c005b02bb0016c07fc005b076b0016c005c005b04670016c0464005b04650016c046c005b04630016c00a4005b07710016c14c4005b05250016c251c005b009b0016c178c005b00e50016c039c005b02e50016c0b1c005b02550016c1804005b01950016c1f0c005b00630016c1444125d00298173800a605ca00298064800a6018a07ac800bc2904002f0297001740036148e000d8286800360002000d808e80036083e000d80138003609fe000d827d8003609ee000d842980036000a000d8212800360592000d82118003613b6000d80df80036091a000d80fd80036139e000d80ff800360ed6000d815d800360066000d842b800360a1e000d80728003601ce000d81738003605ca000d85218003608d2000d83be8003607d6000d81f7800360192000d806680036018a000d8288800360052000d81b680036097e000d80068005e10aa0017814b8005e002e002d8030800b6133a002d825b800b6119a03468006c107c001b0a470006c1434001b00010006c009c001b04ff0006c13ec001b04f70006c276c001b00050006c0474001b08530006c06fc001b02e50006c0b9c001b077d0006c0314001b00c90006c290c001b00330006c143c001b00e70006c0394001b04250006c0b24001b04230006c1234001b01ff0006c1dac001b03ef0006c0334001b04690006c0fac001b05110006c00a4001b036d0006c1cd4001b07ab0006c1ec4001b084d0006c14dc001b05e30006c07ec001b09cf0006c0aec001b08570006c1084001b02d50006c026c001b092f0006c0214001b09cb0006c017c001b000d0016c0554005b03190016c1a54005b029b032d400a609ee0029820f800a60f6200298426800a60a6e002980fd800a6139e0029815d800a6037e0029842b800a60a1e00298173800a6084600298210800a6093a00298261800a612a2002983e8800a60052002d842a800b60136002d8497800b6010a002d8514800b60532002d8378800b60f56002d802f8272a005309cf0014c0aec0053041f0014c13dc005308570014c0a5c005300170014c01840053099d0014c12dc005308cd01a24009e0bea002782818009e12ee002783be8141a000300050000c291c000302b30000c0b84000304690000c109c000304250000c107c000300010013c0aec004f00b90013c02ec004f00b70013c08ec004f09cf0013c1164004f01f30013c09fc004f00150013c11c4004f074b0013c13dc004f08530013c1d3c004f0a390013c0004004f00b90013c0aec004f00050013c02dc004f09cf0013c08ec004f04270013c1094004f04590013c07cc004f027f0013c11a4004f041f0013c291c004f00150013c11c4004f074b0013c13dc004f00bb0013c214c004f074f0013c0cd4004f05370013c13cc004f050f0013c26e4004f01b70013c0c4c004f01bf0013c0d64004f076b0013c13fc004f02a90013c1434004f00330013c215c004f00250013c026c004f01010013c0684004f09cd0013c047c1491001581738005608420015825f8005609860015823a8005608ee0015824d8005606aa0015824480d5a00030a470000c143400030a430000c11a400030001000ac0054004f00250013c009c005302cb0014c29040053093b0014c1ec4005305110014c00a4005b09fd0016c066c005b009b0016c0404005b00130016c20e4005b067f0016c15a4005b01810016c01d40d2100298523800a6004e00298261800a600020029816d800a6000a00298173800a6148600298170800a60052002d8016800e605c600398146800e610b20039820b800e60072004384928010e06ae0043821c8010e021e0043810381362007309cf001cc05bc0073044d001cc082c09b1002d816a800b608d2002d8523800b6004e002d8520800b60596002d849d800b60a22002d83d8800b605ce002d8239800b608ea002d8236800b6002a002d8000800b6000a002d8287800b60a1a002d8521800b600c2002d8387800b6096e002d815a800b603ba002d8265800b6008e002d80c0800b6005a003980ad800e6029e00398348800e60ad20039816e800e602d2003583ac8273a005b06930016c1244005b01930016c0b74005b05ed0016c11640c81) (ReplayFast.packedGroup 3 0x2c90016c0004005b03dd0016c176c005b02e70016c0b94005b00cb0016c0324005b00b50016c26a4005b09b30016c00ec005b0a410016c1dcc005b08c30016c22ec0f55001780a98005e0002001780cf8005e083e001783e88005e07ba001782ed8005e0b4e001782dc8005e079a001781738005e016a001785218005e0566001781708005e08460017820c8005e08c6001782128005e041a001785048005e0cc60017826c8005e0c3a001782308005e053a0017839a8005e12c6001783d58005e017a001781d78005e0186001780c38005e106a0017833f8005e015206ac8006c0b24001b00010006c176c001b02e70006c0b94001b00c90006c1224001b00b50006c0acc001b02e10006c108c001b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2d81ee800b60c0e002d8006800b60592002d822c800b60bb6002d82dc800b60582002d8173800b605c2002d8232800b60846002d820c800b608c6002d8212800b6083e002d829b800b609e6002d8016800ce0e9a003380df800ce091a0033800b800ce041a003382e4800ce09b200338243800ce11f604608016c107c005b06070016c1f44005b) (ReplayFast.packedGroup 0 0x2d8000800b6079a))))
def a20 : List (Nat × Nat) := [(0,0x4981fc08002f), (6,0xe82100070830413809303f817c0b804f02680f007002f), (10,0x38a0e506082ec126036), (11,0x17401bc0cc06082fc1780a004e024c0fe07902e00ec06e02f), (19,0xcba1c504981fc0be04f), (20,0x1ab838a055), (22,0x1d04ba010007e838418209303f817c0b804d01d80dc05e022), (23,0x74107083781b80d0060828012607f03700f8076037), (26,0xfa06082a812603a), (28,0xe82101070830412607f0278134076037)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4f70035c1eac00d700590035c0f7400d705db0035c169c00d7001b0035c019c00d704b70035c25d400d7006904284019e08820067847e8019e03c2006783fc826f2003704ff000dc13ec003704f7000dc0acc0037041f000dc174400370857000dc23ac003704b7000dc1104003708fd000dc254c00370775000dc19fc0037001b0033c02140cf500258006800960f6200258283800960a060025827f8009609f60025827b800960002002582ed800960912002583b38009605ce00258172800960196002581608009605c20025820f80096053a002580128019e005a006783a68019e0046006784d98019e10ae006782798019e039a006781288019e0a6e0067851880cf2005b04230016c1094005b01bf030e40096001a002583d8800960a0e002582818009609fe0025827d8009609ee002580008009605c20025820f80096005a0025842b800960046002580128019e0e9a0067812d81dca005b02c90016c0a74005b000d0016c1ec4005b00630016c141c005b05030016c13fc005b00010016c176c005b04890016c1d9c005b03dd0016c169c005b05b90016c0b9c005b02e50016c032c005b02c10016c02d4005b0a430016c0acc005b02e10016c119c005b041d0016c1064005b04630016c0734005b02510016c1ad4005b04b70016c1f34005b00430016c019c005b09710016c01a4005b06390016c15fc005b002d0035c08bc00d706fd019d400b60a0e002d8281800b609fe002d827d800b609ee002d820f800b60a6e002d8016801ae09e6006b83a6801ae020e006b812d81dca00d301cd0034c0acc00d304a90034c108400d304250034c107c00d304570034c1bbc00d306090034c196c00d3088b0034c254c00d3029b04b64019e04a2006780e68019e083a0067820c8019e04a6006781168019e072e00678303815fa00c7041f0031c000400c705db0031c122400c705070031c1d9c00c700330031c140c00c704ff0031c13ec00c704f70031c1eac00c702c10031c0b9c00c702e50031c290c00c702e10031c107400c704190031c0b1c00c700dd0031c038400c700d90031c012400c7004f0031c0b2400c700570031c25c400c702510031c094c00c7022b0031c08b400c700630033c0a7400cf062b0033c15fc00cf021b025a4018e0002006382ed8018e0b72006382d38018e00be006382838018e0a060063827f8018e09f60063827b8018e079a0063805a8018e1486006381708018e083e0063802e8018e0c0a006383a68018e00b2006382bb8018e11de006384288018e0c1204b8802ec141c00bb0503002ec01740ee5005f82838017e0a06005f827f8017e0bb6005f85208017e05ce005f81598017e012a005f85018017e137e04b6802ec13fc00bb02b3002ec03a400bb00ef002ec1a9c00bb067f002ec0ab400bb0903002ec217412a5005781648015e0a0e005782818015e09fe0057827d8015e09ee005781598015e083e005782e88015e10ae005780328015e00a6005783a68015e04b6005783b98015e004a0057833d8015e01da00e88029c00c400a700230029c204400a7004b033d4012609f60049827b8012605660049820f801260552004980e680126037e004980e3801260ba20049842b801260e9a004983e88012600460049833d80126009205ea8006c0004001b05db0006c169c001b02e70006c0b94001b00c90006c0b04001b02b30006c0b84001b04670006c1074001b04190006c118c001b05e30006c1804001b04590006c00ec001b04610006c00f4001b02c90006c003400a702c70029c013c00a701cd0029c06fc00a705f70029c1d3400a7011d0029c26a400a707730029c092400a7065d0029c089c00a702430029c090400a7048502a44013e0c62004f81148197a007b0463001ec0004007b05db001ec0b9c007b0419001ec0b04007b02e1001ec169c007b0459001ec00ec007b0461001ec00cc007b0607001ec178c007b03b7001ec0f74007b05b9001ec0f34007b00b5001ec290c007b0465001ec00f4009f00470027c1724009f019f0027c054c009f00430027c1a4c009f02ad0027c01c4009f00690027c061c009f017f0027c0614009f04b70027c013c00a704350029c27ec00a702b50029c078400a7059f005e4013e0bb6004f81738013e0b4e004f822c8013e0076004f81db8013e07ba004f82c78013e08ce004f82138013e0842004f821b8013e0852004f80278014e0c820053816e8014e0dae005380568014e05a20053803b8014e069a07868027c10a4009f02ab0027c0f74009f05db0027c163c009f02c10027c11a4009f02d30027c013c00a702d10029c09a400a707870029c251c00a706bb01a64013e08c6004f82ed8013e05ce004f820c8013e08c2004f82dc8013e079a004f81598013e08d2004f820f8013e08e2004f83068013e04c6004f84f78013e03c6004f83288013e017a004f80d38167a008f0487047d4010e079a004380cf8010e02a6004385008010e03060692801ec0004007b05db001ec16e4007b03cd001ec02d4007b0a43001ec1114007b0441001ec1724007b04b7001ec067c007b0153001ec01a4007b0693001ec060c0141003b8233800ee08da003b8239800ee09b2003b836b81baa006701cb039a400b607ba002d82ed800b60b4e002d820f800b60a6e002d83e8800b609e6002d801d800b61366002d8461800b612ea002d83d5800b60e7204b68006c181c001b04590006c2134001b05e30006c0004001b03dd0006c0f34001b05db0006c0b9c001b02e50006c0324001b058f0006c1224001b00b50006c290c001b02e10006c17d4001b05090006c11a4001b04230006c1094001b02c90006c0034005b002d0019c13dc006704fb0019c13fc006705030019c145c006705070019c14bc006704bf0019c24ec006709a90019c22ec006702490019c14440067074d0019c06fc0067048d0019c1874006706050019c188c006702130019c083400670a090019c0a740067059f0019c094c00670a3f0019c27ac0067092f0019c030c0179) (ReplayFast.packedGroup 3 0x3af033a401b60566006d84df801b610fe006d83ba801b6055608c8800dc107c00370033000dc13fc003704fb000dc13dc003707ab000dc0f74003705db000dc169c003705b9000dc0f34003702e7000dc0acc00370423000dc10740037041b000dc1094003705d1000dc215c00370065000dc23ac0037001b0036c12dc00db02130036c083400db06630036c187400db06670036c092400db06230036c094c00db022b0036c27ac00db091f0036c02f400db09530036c030c0cfd0049820f801260bb600498244801260ece00498019801260a060049827f8012609f60049827b801260f56004980e680126038e00498024801b610ae006d800c81f4200d7041f0035c00cc00d704ff0035c13ec00d7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x73847a801ce04a20073802f801ce045600738116801ce00e20073814d801ce0c4e00738109801ce091a0073803581d3200e3041f0038c00cc00e304ff0038c13ec00e304f70038c1eac00e303dd0038c176c00e305a70038c16e400e302e70038c0acc00e3006d0038c12dc00e307cd0038c01a400e306a70038c1f4400e309630038c021c00e3) (ReplayFast.packedGroup 1 0x1ce0a0e00738024801ce0bb600738244801ce0ece00738281801ce1482007382d3801ce0b7200738173801ce084600738212801ce0036))))
def a21 : List (Nat × Nat) := [(6,0x1c0c2000e1060824c0fe07c02680ec06e02f), (13,0x32e04001fc0e407083781920c1050024c12006e028013408203e01d80dc05e00e), (18,0x4001c20c104981fc0f804d01d80dc05e00f), (22,0x1c20de060827c12608e), (25,0xe10648304132093), (29,0x8003f81fa0e506282f0174093), (30,0x38184001fa0e1060824c0fe05e02680ec06e02f), (33,0x16c07f03c81b80bc04101f00ec06e026), (35,0x10007f03f41f20e106b03241700b6), (36,0x1a181fc0e10608284126050026810407602f), (39,0x4001c20de06e032418a0a0), (41,0x1780a003b01b80c005e02000f806402200c), (43,0x1ab81fc0e106f824c12006e028012808203b01b80bc03200c), (46,0xd5c0e806703041740b603701780a004a01f00c005e00e), (47,0x6ae06082e816c093048810406202f), (49,0x1ab82000e1060824c0fe05d02680ec06e02f), (51,0x38a10007083241820be0548280126091), (52,0xcb80e106082e813a09304881f00dc03e01e00dc05e029), (53,0x19702000e1064830417c0a004981f00dc050026810407c03b01b80bc03e00e), (54,0xbf00e8072032418a0c105d02d815209304881b807c03b01800bc01c00c), (56,0x19701d00e4070832418209304881f00dc05c02080f807603701800bc01c00c), (57,0xd5c10007f03841bc0c104981f00dc05c028013408203e01d80dc05e00e)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3f304304015e0036005782318015e0bb6005781738015e0832005781608015e0412005781068015e09b2005782308015e0066005785048015e0576005781728015e0192005783b88015e0196005782548015e08ce005782328015e083e005784428015e067e005783a98015e0e9a005780328015e0bc6005783d88015e0a0e005782818015e09fe0057827d8015e09ee0057800c8015e0a6e005782798015e136a005784db8015e0096005780518015e00ae006b83b4801ae03fa006b80fc801ae0ed6006b84e7801ae0062006b844a801ae0e62006b844f801ae07ee006b81f9801ae0a4a0530802bc176c00af02e5002bc019400af020d002bc282400af033f002bc107c00af0753002bc178c00af07b1002bc141c00af0503002bc13fc00af04fb002bc13dc00af0537002bc13cc00af09b5002bc021400af02e7002bc032c00af09b7002bc118c00af0419002bc0b0400af0209002bc136400af0461002bc086400af0213002bc0aec00af058f002bc109c00af0421002bc0acc00af0021002bc008c00af06a7002bc208c00af076b002bc0ab400af01f7002bc016c00af09fb002bc254c00af043504b5400860ea6002182318008608ce00218232800860ef60021826c800860a4e002182da8008612aa0048800dc0a7c00370463000dc176c003702e7000dc1064003702c1000dc08240037020d000dc136400370461000dc00cc00370219000dc282400370213000dc0aec003702e5000dc032c0037058f000dc12a40037041f000dc1fbc00370201000dc07fc003701fb000dc219400370885000dc0d840037033f000dc1d4c0037075d000dc273c00370065000dc178c003703dd000dc0edc003707b1000dc141c00370503000dc13fc003704fb000dc13dc00370019000dc14dc003704f3000dc007c0037067b000dc0214003700a3000dc02bc0037001b0010c24b40043094502e34006e0402001b83a98006e0bc6001b83d88006e0a0e001b82818006e03f6001b84e78006e072a001b80ff8006e06c2001b82318006e0bb6001b81738006e0832001b81608006e0412001b81068006e09b2001b82308006e0066001b820f8006e0952001b84428006e0426001b810c8006e0fde001b84328006e042e001b85048006e0576001b81728006e0196001b82c78006e0542001b800d8008604b60021802b800860d4e002181bf8008601a60021806a820ca003f041d000fc106c003f0419000fc0084003f001f028c401a6002e00698104801a600320069820f801a608c6006982ed801a605ce0069820c801a6058200698106801a609b200698230801a60066006983d5801a600ca006981ea801a604320069810b801a614120069815d801a605ca00698065801a6084600698212801a605c200698521801a60046006983a6801a603f6006984e7801a607ba00698012801a60332006980b2801a6017a00698369801a6017e00698164801a601ae0069814e81872004700650011c10740047041b0011c10640047041f0011c008c00d3067b0034c012c00d300850034c1cc400d304eb0034c1a9c00d308230034c14dc00d3006f0034c0eac00d304f3028c4005e0566001782ed8005e0b720017820f8005e08c6001781738005e0832001781608005e0412001781068005e09b2001782308005e0066001783d58005e00ca0017814f8005e07aa0017810c8005e042e001785048005e04260017815d8005e05ca001781618005e01be0017806e8005e02060017807a8005e147e001782818005e09fe0017827d8005e00c6001780248005e14860017800b801a6139e006984ab801a60e9a00698011801a600d2006b84f1801ae13e6006b81c5801ae02a6006b847f801ae055a006b8481801ae13f6006b8214801ae0eea006b84bf801ae11a607d08034c118c00d305db0034c0b9c00d304190034c0b0400d304610034c0b9400d300c90034c163c00d307730034c0df400d3037b0034c1ec400d309a90034c1ae400d3078d0034c225400d305150034c05ec00d3019f04e44018e09b2006382578018e0bee0063802f8018e06f600638266827c200bf0469002fc107c00bf04e7002fc096400bf0623002fc089c0481004981c78012613e6037e800bc0f74002f05db000bc169c002f02b3000bc16e4002f041f000bc118c002f02e7000bc1064002f02c1000bc0824002f020d000bc1364002f0461000bc00cc002f07ab000bc0f54002f0219000bc085c002f0a09000bc084c002f02bb000bc0b84002f0663000bc005c009301990024c1e0c00930171005e4005e08c60017820c8005e05820017826c8005e08c2001780068005e0f62001783b98005e04b6001784f98005e0c46001781c68005e04a6001783038005e002e038a8012c00940093000d0024c1ec4009300630024c107c009300010024c176c009304890024c141c009307670024c00cc009305030024c13fc009304fb0024c13dc009307ab0024c0f74009303cd0024c0b9c009302e50024c032c0093058f0024c02d400930a430024c0acc009302e10024c108c0093041d0024c106c009302a10024c109400930049002fc01cc00bf02c9002fc01ac00bf025b002fc1dcc00bf005f0034c199c00d305d10034c215c00d3066b0034c019400d302090034c006400d3067b0034c015c00d300bf0034c021400d300ed0034c034c00d300d50034c02f400d306a70034c208c00d300c70034c20cc00d3019f01c84006608420019821280066083e0019814d800660032006983978214200bf025b002fc1dcc00bf02c9002fc176c00bf0489002fc141c00bf0767002fc00cc00bf0503002fc169c00bf05b9002fc094400bf005f0034c01a400eb06b5003ac06c400cd0069820f801a609fe0069827d801a609ee006983d5801a607ba006982ed801a60b4e00698172801a605660069825b801a60f9a00698034801d60d4e007583e8801d612c600758043801d601de007581d7801d601d20075806d819d200d705db0035c169c00d705b90035c0acc00d7074d0035c198c00d5) (ReplayFast.packedGroup 2 0x2e50025c032c009700c90025c17d4009705090025c1414009705010025c12a40097041f0025c0c9c009708870025c14fc009707690025c0ccc009707790025c0164009704f70025c13fc009700310025c0064009705370025c140c009704f30025c141c009709b50025c26dc0097004b0032c028c00cb08950032c1cc400cb089f0032c0fdc00cb))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x2380188008e0046005981db8016600a6005983988016611620059844f80166128a005982b38016607ee005981d880166082a005981f981512009705db0025c0b9c0097) (ReplayFast.packedGroup 0 0x2381ee8008e0bb6002381738008e05ca002380658008e0192002382c78008e0542))))
def a22 : List (Nat × Nat) := [(11,0x17401c20c105f824c0a204d02080dc05e011), (12,0x17401c20bc049813402200d), (13,0x1c20c105f827c12607e0280134082011), (15,0xafc093017804401e004), (16,0x8003f818a0c105e02e016009303f01bc0c802f), (17,0xba013a09b04781740b6049814009a04101f00ec07003701800bc04001f00c804401c00c), (18,0x4001c20c104981fc0f805002680ec06e02f), (36,0x4001fc0c506082f01700b004981f80e004e), (37,0x3841780b60570278130093028013408203e01d80c005c011), (43,0x1fc0e106082fc12607e0280134082011), (47,0x8003fc1c80e1068033c1920c5050024c11c04e), (49,0x8003fc1c20d006483141820bc05c02c015c0a004982400e004e), (52,0x17401c20c105f824c0fe04d02080dc05e011)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1330 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1330 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1330 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1330 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1330 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1330 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1330 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1330 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1330 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1330 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1330 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1330 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1330 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1330 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1330 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1330 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1330 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1330 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1330 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1330 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1330 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1330 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1330 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1330 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1330 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1330 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1330 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1330 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1330 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1330 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1330 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1330 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1330 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1330 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1330 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1330 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1330 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1330 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1330 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1330 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1330 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1330 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1330 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1330 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1330 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1330 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1330 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1330 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1330 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1330 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1330 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1330 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1330 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1330 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1330 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1330 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1330 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1330 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1330 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1330 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1330 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1330 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1330 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1330 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1330 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1330 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1330 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1330 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1330 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1330 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1330 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1330 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1330 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1330 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1330 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1330 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1330 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1330 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1330 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1330 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1330 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1330 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1330 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1330 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1330 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1330 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1330 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1330 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1330 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1330 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1330 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1330 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1330 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1330 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1330 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1330 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1330 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1330 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1330 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1330 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1330 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1330 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1330 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1330 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1330 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1330 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1330 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1330 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1330 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1330 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1330 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1330 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1330 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1330 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1330 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1330 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1330 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1330 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1330 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1330 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1330 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1330 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1330 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1330 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1330 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1330 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1330 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1330 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1330 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1330 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1330 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1330 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1330 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1330 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1330 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1330 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1330 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<1330 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<1330 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<1330 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<1330 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<1330 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 29, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<1330 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<9117) : outRef i%2≠0 → outRef i/2<1330 ∧ newAt (outRef i/2)=i := by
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
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<9117 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<9117 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<9117 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<9117 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<9117 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<9117 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<9117 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<9117 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<9117 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<9117 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<9117 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<9117 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<9117 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<9117 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<9117 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<9117 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<9117 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<9117 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<9117 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<9117 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 50, newAt (1280+i.val)<9117 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1330) : newAt i<9117 → wantedMask (newAt i)=get4 s23 i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
