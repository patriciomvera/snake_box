import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
  let v : Nat := (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then 0x921a477917244f907e45b90790000aecffb0ae4ff83fde45a90742443ae018f0634eae17dc98a16b05ab2cb45cd1730944250c594176095c166c5c124be44c90de41c1f9641b0ab49fb27e82a790687e01fb41821f881801f745f510b43540d0c33d0cf027d09e823208cc22d08b015a else 0x5aae4973204b4826e96a326dd6a21931699192646259264610d896b509381185894115587161a929a49e925248991e91cd3578d483530d50354cc60319d1833174c6a317932e31951804d0932d927649391789d9924a47891747ae3a4c7c41860fa81894f8a1824f94183c61f427cf77) else (if page < 3 then 0x6ce5ed97b5db3b7a8dea27b7dee07b55ed46c91b287235c8e71edc7a7059c047009b336d01b356cc1b2f62c98b462dd957941250293e24b792b64a5926e481919e42a515145f94024b592ae4a3926647f90a183a4d3934d4d5d82793d64b4926247e919242746891a3432990a3f0cfcc else (if page < 4 then 0x80b1580564d58756055fd812d5ff8746048580a05057f21d481295fe81321d0802e0038012009804e00587f200a891600d86921fa507540c7e553154bf12fd765e12875e5d888675d8c75da11c761a16c866e19c7d01fba7c75edb7041eac703dc137aadeaa7e29f827e05b3f6ce9ea7 else 0x8e3e3c7880a2018dde1da877e1b386ca34c8f421858cda307808e01d7f49fd98cadfd78caa3887da1f677db9f667db62fd76a9da37699da8768a2f6769631e8ce9c745d417b55ed17c55ec57bf5f097c15f117c35ef5c267095c24708e2c58c29b506d3e2c46d3a2c28af22d758e5637))) else (if page < 8 then (if page < 6 then 0x13944c1129c48e11dd5998ae160d67119b766bd99d666997e65e593564a190f62f1875618185161017195ab150952c13a649991c738b8d883270b5428509bf20047931190366095a2ac8abe3a78ac63a98f622b38eb23da8f9e28c8a3628f8a423938e5e3d28e5a3d189de3d38f92256 else (if page < 7 then 0x43ad08c42090784191059413503e40cd0223d8cf5e3d6cf4d3ce4f303c4cf053bd8bd32eccaef2b94adb2b38abb2ab0a902a08a732988a4c246891124188fd23948dc23248b4229489021fc86c210c7221c787131c106f71bb46e61b1069615d456f15ac563155c54314e851614144f6 else 0x42f14293ed499a4e309a74ca49a23ec53271e48e7a1e254ae1e3927b1e3127639ac77e1a2468803f80e29501989652594364f989f624988e62217245b8568059e155a554154a550d53354553ef4fa93e74f8d3da4f1d3c04ec52de4b612d04b112954a2515f455d14c450511944290fc)) else (if page < 9 then 0x8a823e3827a09d827209b7e69f978c51f988e263877bbdeeb8b95eee8dcdeed8dc236e7ade2d18b422cf77a23716865fcb85f22718909f5f7d4a22e7d7a12e87ddf5884aa1f67a6debb89d9eb488cdeb388ae08e820e07681d5ea578a1ba06b19a593b1c78f613d8262cecb404300b3e else (if page < 10 then 0x637984561117fe5c0002c65559145a4196165895988a495275d8253a94e653894da53594d253394ca53194c252f94ba52d94a25279492521947250d94194c27c31a8f77addea0f09de7560c79e8bd516c47e47a07718d2853255b382920907b09ed271e5d477ecdf4973fdffe8251592 else 0x51c9dc76f7da1b6721fff277d71394f9eb66878f727be0a10719d9d66f620d12595bb76f99984366d1c294f1586321c6621eb1ebc6f91d616dc1b658db475e5f316b2590547849acff460bd90461a531b459109a3da4d3864a992b565542130e0c3765d18b06070afa248442a63c98f9)))) else (if page < 16 then (if page < 13 then (if page < 12 then 0x7325bf88de622a889639989aa26f89b22eb6bb982c7e89c65719a0478101b1c6bc1aef6be5ae16b5dbb887261ca88899c66bcdcb389fe2808a09c547139c5c671db05829a2ee8422102840d9c56fa20b167561636bf62a88e415900bf896605d936780c99cb7a49e8b1429de68999b26 else 0x6a0a1f187ce1f06d91b6088e9a866a11a117591bb30b9dd1224cdc521cac7fc4dd0b37899d4d30fc4e4d07e03214de01a306954ca53303a30ea03c30fb11fb47f83ff06e81a287182d10739c350bd9c3f88661817a51a767f7e18f7b39bd05051bcb7bfa294865e26b69d1cc56c1e0f6) else (if page < 14 then 0x49718f043bc9225c0909c3dad7696001597508d31d45996923b8987d4715d62090c240822457d67305317571c788289f4a7ff60996c0e0a12ccd32a1ca237e7c851842794e92064e3208669582519074647249a438cd37227b9f374c4dafa7ae0a857c9224a89a15736bb5d078a91af8 else (if page < 15 then 0x409a0af599566677001a40f91c5a0bcc6b976f1e9505e072665bc1771635ff910e17a562b55d801797840f50f6830d005a7c4455b5e999b35e9dfae3c8c0713589ffa7bce0a05728d73359199081f4577573121d06785f681055cb0cf987b359de9864b9d08086c21972e12653e5607e else 0x8095657c55f1214a04912f8ca2c20a91614490f6504d9d186639588458e09a75940600b69dae279d1cc0ff47c20c0c3ef0b283b301280ee7781c3b733de8c4cfc2cb0f303dc0e20fbb0e9c1f980d8f7983e91426f5899723ee09367d9bd406d40f374083fb06b533a3b010090af82fa))) else (if page < 19 then (if page < 17 then 0x7cd83ed0ac811f87ba36a75a58a401c1d4370f8ce1337d4fd3b29c6075209550de05b183f5a170dcc37e07182d60dc83a50a601b30ff036e1679dbd06c01b70dc0fb803bce850eb85d30b986111841d207abdc5f56dc7b22b658860c402951f153513ef5d214248f564c25cb73de9ebe else (if page < 18 then 0x6c0a07c5060d65193dc3475793f763c4d6d358cd4d35d1d5f5e4405b016407d02711a88db12df5dcd9838ba87d73a241f23a502d743c18131ecc1bd55ad8ee5de064e31601b404789327514c2e50f52510148ca10db436f0dc5cc65dc98120c99a1807042080fa1011567d59e766dd0c else 0x7ef438d5de5ef924d41bc160defa7eda08a16e5ef155d0f760175d1a0171d195eb55385eaa0a35eb864117995720f05f0b86f06405581f4418f5e91178d5612205c36493dc557de0b1e258c7df73044096bfdd4053c4d6872c1d416ed5c5d016039c35e5cc27300d6c0470f91017d1a7)) else (if page < 20 then 0x7f247ee7dddfc87ef1fc38208c3b0e01f7d32158192c1ca510edd1f38255f2042edc0762a60253545e8e0960c8425514177d1d81752fd7ab822cd254e9c6b704b82d504b51763170067103c369176808972e834706fa07855885d6821862a0eda09f7e717924c19efc7bec41b1061307 else (if page < 21 then 0xf583ba104e08d0fe9585318d1db55b556e4d6041a0eec7c143f49683e215660fdc3ab0ee4d030ed4c610ed03ad06fc92c0e78c7a7bf53db4935d6781fc38b823c3688210c3e4c483c50a5c3c781e541931904477b1837d80e20260f254b10f4d24a7e1a0975eddea82c15f487a99ec7 else 0x952c3490e3cc443134c9d326d20152f841c740c39a)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then 0x944651194465119445d099445d07394e5119445bfc6ff605a5519cc694465119444d3b944651194465119446511944651194465119445e5f94465110e56511944440f56a436834ac1ad45f9d08271438c35525113564d576588000733439470fe0617a1cd413561c7a3570f7a356cc6d else 0x944651194465119446511944651194465119446511944651145f251118d6511944477a944651194465119446511944651194465119446511944651181765117d8a51181325119446511944651194465119446511944651194465119446511799651194465110f3a51194465119446511) else (if page < 3 then 0x94465119446511944651194465119446511944651194465119446511944651194465119446511944651194465119446511944651194465119446511944651194465119446511944651194465119446511944651194465119446511944651194465119446511944651194465119446511 else (if page < 4 then 0x94465119446511944651194465119446511944651194465119446511944651194465119446511944651194465119446511944651194465119446511944651194465119446511944651194465119446511944651194465119446511944651194465119446511944651194465119446511 else 0x94465119446511944651194465119446511944651194465119446511944651194465119446511944651194465119445e78944651194465119446511944651194465119446511944651194465119446511944651194465119446511944651194465119446511944651194465119446511))) else (if page < 8 then (if page < 6 then 0x94465119446511944651194465119446511944651194465119446511944651194465119446511944651194465119446511944651194465119446511944651194465119446511944651194465119446511944651194465119446511944651194465119446511944651194465119446511 else (if page < 7 then 0x94465119446511944651194465119446511944651194465119446511944651194465119446511944651194465119446511944651194465119446511944651194465119446511944651194465119446511944651194465119446511944651194465119446511944651194465119446511 else 0x94465119446511944651194465119446511944651194465119446511944651194465119446511944651194465119446511944651194465119446511944651194465119446511944651194465119446511944651194465119446511944651194465119446511944651194465119446511)) else (if page < 9 then 0x94465119446511944651194465119446511944651194465119446511944651194465119446511944651194465119446511944651194465119446511944651194465119446511944651194465119446511944651194465119446511944651194465119446511944651194465119446511 else (if page < 10 then 0x94465119446511944651194465119446511944651194465119446511944651194465119446511944651194465119446511944651194465119446511944651194465119446511944651194465119446511944651194465119446511944651194465119446511944651194465119446511 else 0x94465119446511944651194465119446511944651194465119446511944651194465119446511944651194465119446511944651194465119446511944651194465119446511944651194465119446511944651194465119446511944651194465119446511944651194465119446511)))) else (if page < 16 then (if page < 13 then (if page < 12 then 0x94465119446511944651194465119446511944651194465119446511944651194465119446511944651194465119446511944651194465119446511944651194465119446511944651194465119446511944651194465119446511944651194465119446511944651194465119446511 else 0x94465119446511944651194465119446511944651194465119446511944651194465119446511944651194465119446511944651194465119446511944651194465119446511944651194465119446511944651194465119446511944651194465119446511944651194465119446511) else (if page < 14 then 0x94465119446511944651194465119446511944651194465119446511944651194465119446511944651194465119446511944651194465119446511944651194465119446511944651194465119446511944651194465119446511944651194465119446511944651194465119446511 else (if page < 15 then 0x94465119446511944651194465119446511944651194465119446511944651194465119446511944651194465119446511944651194465119446511944651194465119446511944651194465119446511944651194465119446511944651194465119446511944651194465119446511 else 0x94465119446511944651194465119446511944651194465119446511944651194465119446511944651194465119446511944651194465119446511944651194465119446511944651194465119446511944651194465119446511944651194465119446511944651194465119446511))) else (if page < 19 then (if page < 17 then 0x94465119446511944651194465119446511944651194465119446511944651194465119446511944651194465119446511944651194465119446511944651194465119446511944651194465119446511944651194465119446511944651194465119446511944651194465119446511 else (if page < 18 then 0x94465119446511944651194465119446511944651194465119446511944651194465119446511944651194465119446511944651194465119446511944651194465119446511944651194465119446511944651194465119446511944651194465119446511944651194465119446511 else 0x94465119446511944651194465119446511944651194465119446511944651194465119446511944651194465119446511944651194465119446511944651194465119446511944651194465119446511944651194465119446511944651194465119446511944651194465119446511)) else (if page < 20 then 0x94465119446511944651194465119446511944651194465119446511944651194465119446511944651194465119446511944651194465119446511944651194465119446511944651194465119446511944651194465119446511944651194465119446511944651194465119446511 else (if page < 21 then 0x94465119446511944651194465119446511944651194465119446511944651194465119446511944651194465119446511944651194465119446511944651194465119446511944651194465119446511944651194465119446511944651194465119446511944651194465119446511 else 0x944651194465119446511944651194465119446511)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then (0x9784b65e12997847e5e11d9784465a11f968447580ec05e02bec05e02b005eb01d80b4057d80b405600bd602f01680afb01780b40572908fca42234809c04a009ce037017809f7017809c00fb80a404e007dc05e029013e102080840238408202100ce1010806402304042019008e1020808403b8404201d008c101080740238404201d00cc1010807403308074032011c202100f80470808403e0198403e019008c201f00e8046100f80740331f08ec7c2331f088fe01f00d805e3a111b603b00d802ed807c03a01bec03e01d00dfc03a01b005c642236404201900bd701b807c02fb807c02e007ae03700c805f700c805c00fb807c0320178203101080467807c02200f9a02d00e8036680b402200d9a01d0088036d00e804401b3402200d005f402200d005e20290088026480a4022009920190088026900c804401348044012007,0xa180a0209ec09d609c009aa0994097e0950092308f508c8089a086d08570841081407e607b9078c075f0731070306d506a70679064b061d05ef05c1059405660538050b04de04b1049b0485046f0442042c03fe03d003a3037703610333030502d802aa027d0250022201f401c60198016a013d010f00e300b60088005a002d0000) else (0x1e40e2069024d8425f840be04f00fe102e813403be40c205900cf90308164093e40b205700cf902c815c093840a204f008f1028813c0934409e04d008d3c23f9e04f025811e9a11fda04d0228036d813c09a04bb204902280271409a045002e2815409a045c5024811400b8a0650248117140aa049022d042774109bd0425f41096d0425340060020008203e01e00e006182081020808704082031010e08104072021c102080f40438204101f8087f80fc05e01ffe03f01b807ff80fc06e02ffc06e02f00fff01f80ec03ff80ec05e01ffe03f01d80dff01d80dc03ff80ec06e02ffe04101f80de080fc0760379d84de7612f9d847e740ba01f00f0076032015006a6e12f9b84a66e11f9b02d807c03801b80c804c0169b02d80ec03e01c00dc0640269b02d80ec03e01c00dc064016e2031014804788104062029e20310168047880c405a029c405a029008f101880bc053880bc052011c405e02d008c101880bc05b880bc05a029,0xb410b130afd0acf0aa10a730a450a1709e909bb098d095f0949091a090408d608a8087a084b081c07ed07be078f07790763074d0737072106bd068e065f0630060105d205a405760548051b04ed04c0049204650438040a03dc03c603b0039a03360320030a02f40290022c01c8019a016c013e011000e300b50088005b002d0000)) else (if page < 3 then (0x14209904a82276417209904bec8284132097a104c825c113b209904b82568413209704adf82dc13e097d705b827c12fae09f04c825edc13e09904bd8824411a089b1048823c1137e0af04f823f3c15e09f047e7827c12208faf04f824411f9a0ad04e82373413a091046d6827412208db10548244113920a904c822724152091044e48264122089a904c8244113020790388186040fe071030c081fc0f20618103f81e40e37f0bcdfc2e37f0b0dfc2837f09ddfc26f7f097dfc2537f08fdfc223fc0f605b01dff03d81ac077790b8de42837909dde426f79097de425379088f903a81a40b3fc0ee05701bf903b815c06ffc0f207701bff03c81dc0af710b0dc428371097dc42537108fdc4223bc0ce04f017ef035813c05fc40da04d016c081e40e2069f206902480a7c81c40d2029,0x9750946091708e808b9088a085b082c07fd07ce079f07700741071206e306b406850656062705f805c9059a056b053c050d04de04af04800451043b0425040f03f903e303cd03b703a1038b037503470319030302ed02d702c102ab0295027f0251022301f501c701990183016d01570141012b011500e700b9008b005c002e0000) else (if page < 4 then (0x10006082f81780b805802830417c0bc05c02c014004080030417c0bc05c02c00810006082f81780b80500102000c105e02e01600a00204041820b1020c041820b1050c041820b9020c041820b9058e082e41620a180830417e04180830417e0a1c105f82c40830106082fc163820bf05882870417e0b9020e082fc1720a1c105f82e4163fe0bf05b827efc16e0af04fdf82ec15e09fbf05d82dc13ffe0c105f827f0417e0af04fff830417e0b7c105f82dc13ffe0c105f82ef0417e0bb04fe082fc1760afc105f82ec16ff40be05e02ec1640aa01d7d02f01760b20550268075f60bf05d826fd817c0b805b82c814c036f605c02dc1640a604b00dbd817c0b7059029812c036f106082c4123e20c105882a7041620a9048e082c415a091f106082c415f820b10578246c415e0a9048e082c415e0a9b105782b4123820b105782b70417e0b1057f782fc1620afe10608284133c20c105082770414209d04cdf827c136097dd04e825411bba0a104e82568413a095046ee827413608ddd04e826c12b4209d04d82576c17609f04ded827c13a09bbb04f8274137b20a104c822764132095044ec8284132095,0xd510cfa0ca40c4d0bf60b9f0b6f0b3f0b0f0adf0ab00a800a500a2109f109c2099309640935090608d708a80879084a081b07ec07bd078e075f0730070106ab0655062605d0057a052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x1fe0fd07d836e020f907b83a7fc1ee0d705bfc83dc1ae0b7ff07c83dc1afe20ed07482c6020f107782c7fc1de0cf057f883bc19e0afff07883bc19f0107e83c41dbfa0ed06682b7f41e20ed066fc83c41d20c9ff070837c13fc20df067827ff41ba0cd04efe83841ba09dfd070837419bfa0dd06d8277f41ba0db066fe83841ba0dbf906c8324133c20d90648267e41b20d704cec835c192099e106c835c133c20d906b8327c41c20d1048f08344192091e10688334123c20d106782474419e0c9048f0834419e0c9d10678334123c20d10678337841be0d1067f703781a00cf065031811dbc0d0067832818c08e02777833c11e04fdf067823c09fde0df067813f3c18e08f027f7833c18e04fef067832c09fbe0cf065813fbc1a20cf027ef834419e04fd1067831c09fda0cd06282377419a0c5046e8833418a08dcd065831411ba20cd06583176c19e0cd065f4832418a089d90648314113d20d90648317441920c5044f483441920c5e9064831c18bae0cf064831f5419a0c5022ea832418a045,0xc110be20bb20b830b540b250af60ac60a970a680a390a0909da09ab097c094d091e08ef08c0089108620833080407d507a607770748071906ea06bb068c065d062e05ff05d005a10572054304ed049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000)))) else (if page < 8 then (if page < 6 then (0x54028c12002800851827812001e00851827012001c008518260120018008518240026010cf062830409e045020f14189c5022404103fe07ffd03efd81efe40f3ee077f503af781bfb40dbd2069e1030ef817f740bbb605bd902ce68137240937e03fbd01edc80e6c40635e02fa3011d080867c03f3a01d9b00dcc80665c02f2a0158f007c68036240130107e83841830107e83c41830107e83c41c30107e83e41830107e83e41c30107e83e41e30107f83f41830107f83f41c30107f83f41e30107f83f41f3fe0f707782fffc1f60ef05fff83ec1ee0bf8083fc1ee0bffd07a83b41bb0107e83d41bb0107e83d41dbfa0fb07a8377f41f60f5076c041fa0fb05ec041fa0fb076c041fa0fb07afe83ec1b60bb,0x8930857081b07df07a30774072b071506ff06e906d406bf06aa06950680066b06560641062c0617060205ed05d805c305ae05990584056f055a05450530051b050604f104dc04c704b2049d04880473045e0449041903e903b903890359032902f902c902990269023a020b01dc01ac017d014d011d00ee00bf008f005f002f0000) else (if page < 7 then (0x16c0ae05180d805df00ac05181e0059e00ac05181c0059c00ac0518180059980ac0518130059900ac0518120059800ac0518100059740ac05180e80596c0ac05180d80595c0ac05180b8059fc0a805181f8051f00a805181e0051500a303980a3801500a303000a3301500a302600a3201500a302400a2e81500a301d00a2d81500a301b00a2b81500a301700a30014609e020007ad814609e01b007bf814609c03f0073e014609c03c0073c014609c03800738014609c03000733014609c02600732014609c0240072e814609c01d0072d814609c01b0072b814609c0170072b014609c0160072a014609c0140073f814609803f0063e014609803c0063c01460980380063801460980300063301460980260063201460980240063001460980200062e814609801d0062d814609801b0062b81460980170062b01460980160062a014609801400628c13c09800f0063f814607e009fc028c0f0013e00518180027980a3026004f00146040009dd028c074013b605180d8027500a3014004e8c130018009ff028c12007e0087c028c1200780085182400e6010f005182400e0010e005182400c0010cc0518240098010c80518240090010ba0518240074010ae051824005c010ac0518240058010,0xe710e350df90dbd0d810d450d090ccd0c910c550c190bdd0ba10b720b360afa0abe0a820a460a0a09ce09920956091a08de08a20866082a07ee07b20776073a06fe06c20686064a060e05d20596055a051e04e204a6046a042e03f203c3039403650336030702d802a9027a024b020f01d301a40168012c00f000b40078003c0000) else (0xf407602d8203d01df901c80a790148067c810407304072019f203901bf203700cf2037014c101c80dfa8057a8096500af501efa015ea033cc02bd80dc067680a404bd00c8056e013a804e2805400b14012005dd86d9fe07c028c0fc078fe078028c0fc070f8078028c0f0070f005181cc0e1fc0e005181f80c1f00e005181e00c1c00a30398183c01c00a303801838019c0a3030013b801980a30300133c01900a30380123801900a30300123f81800a303f0103e01800a303c0103001460730207803001460700207003001460600206403001460480207f02e814607e01d7c02e814607801d5d028c0e603af005d028c0e003ae005d028c0c003acc05d028c09803ac805d028c09003ac005d028c08003afe05b028c0fc036f805b028c0f0036f005b028c0e0036e005b028c0c0036c005b028c080036ba05b028c074036fe057028c0fc02ef8057028c0f002ef0057028c0e002ee0057028c0c002ec8057028c09002ec0057028c08002eba057028c07402e,0xb9c0b7c0b5b0b3a0b1a0af90ad80ab70a970a770a560a420a2e0a1b0a0709f409e009cd09ad098d096e095c094a0929090808f008b40878083c080d07d107950766072a06ee06b20676063a05fe05c205930557051b04df04a30467043803fc03c003840348030c02d002940258021c01e001a40168012c00f000b40078003c0000))) else (if page < 9 then (0xe106f03701b00d0060fe83e41ebe60a3eb051f3828f94147f60db04ded832c137f60db065ee836c137f60dd06def83741b7ee0d704beb831c12fee0d7063ef835c12fee0df06bec835c12fee0d906bef83641afaa0c504afa835418bba0d5062ec835418be40da06b0350125b60d7e406a03301900c50427e82f413bfa0bd056fe830417bfa0bd05dfc82e4133720a904cfc8304173820b904ce082e4153f20b905bdc82dc133720b7054e082e416fe80bc05c02c8148094f504afa82f6f412bea0b9b904ade82e6cc147560a3a7051d2828e74132095a3049d1822e8c10f46085ee067013d502280579816f9815fd0168076080f403b0407a02df407601d,0x7f407ab07890774075f074a0735071306f106cf06ad068b066906470625060305e105bf059d057b05590537051504f304d1049504800437041503f303d103af038d036b03490327030502e302c1029f027d0234021f020a01f501e001cb01b601a1018c017701620140012b0116010100ec00cb00aa009600820062004100200000) else (if page < 10 then (0x38b1bb41c8064e046d906d016b761b0c1b405adb06af06a0153581a1c19804cb0009204502181080120050018009d58e820f003875639683a80d5a20cba0c802476a3a083c80e5d5c1e4072e28338081c506703038a04e02071418004ed60689d5c687d1065fd0c65dcbc637cb8635c6c5fbc685f9bf45d3bf05d1ba05a9b50581b4c57f93445f93045d8b84358683f9fd879fa60c96fa169df810007f03d01d809e03edc0608274134099e606b032018e086f907903841b40d90497e83c81c20dd06b024a000c205e02c014007c02000f806801dfe0f206f835019e09280030417c0bc05b82800811e02780f804001f00d005b8a0cd064dc0100071034013c092030017dc00f207103701a00c20500184780bc03e010007c034016f206f835019e09f0495800c205e02e01600a0020bf01fc0f4076037017807df00c105181e0083d00e2e0a3f807b836416c0a3de05f028013e09a04b6b02d814609804bf803bc14609f048823e000e106f03701a80c50518280123fa0e106b833c19209f04ef083681b20a304cd4828013209604a0247841be0d4051827f5418a0bc05c028f841820be05e02e0160040,0xd560d240cf20cc00c8e0c5c0be90bb70b850b530b210afc0ad90ab60a930a700a580a400a280a1009f809e009c809b0099809800968095009380920090808f008d808c108aa0893083c080007c4077b073206b5066c061505be059b053704d3047c043303dc03850349032402e8029f0263021a01a90153011700ce009200560000) else (0xe282ec077e40e106f835013e092f506e028013a08cfd07a83301900c50426402a01300890430213c419e0be05782a814c09f9d02e80f403e01d80a8035c50328137811ac7901980c80628257c41c80d4068833c18a0849701b807c03701800bc0540298003e01c20dc06a03401900a004c6602e814609e04e0130037dc0be05782a814c08ecc04e024011a08a0426e02f014009d04d02333c17c0b005782a814d0007903b01840bc05001b807c033920b0050024411c08cbc05802b41540a404676b08083040f8078fc07c03d81a80cc06402d008bab1c5c1d40e603881bc05fbb0d5fe20c105f02f01700a00206ec361817c09e01ffe07903901c40dc06803201780a805001f00ec0600220094001fc0f407603700f8070037019009802db00b804f8274132096fd06682b414608ccd06082b4146091ea06d033019608ada05d027813608afe07c03dc1cc0d68f81d007803801900900290d07ee0d00284341fb8328095fc0f3c18c046f387460be05e00f8079d10ddc1700b201c00cb761a682a805517886a0d802c49a22e83a00d12688ba0de02f6362fc82d806d8d8bf20ae0175fa2e882b00597e8ba20a80146482fb05000826112641dc06e9360ee03765e31a8300081978c6a0ba01d5d22d4827803d740b4e09e00f4c307a01d3811bb41c0060db06c306b015ad415fc13801cb5057f04c0062d2047003ba01c541d40e6035019b961c5c1cc066,0x105810350fec0fb00f670f1e0ec80e710e4e0e360dfa0da40d400ccf0c790c300be70b9e0b550ae50a9c0a530a1409b20959094108eb08ac07ef0765071c06e006a40668062c05f0059905670535050404b9046e043d040b03d903a703750343031102df02ae027c0257022501f301c1018f016a0138010600d400a2007e00320000))))) else (if page < 16 then (if page < 13 then (if page < 12 then (0x3c01800b105702b0121d80dc068033419408c8003e41ec0f40740362000f907b03d01d00b88003e41ec0f406c02e2000ff07d03d81dc0defd07d03d01d80dc05e4001fa0fa07a03b01790007e83e81e80dc05e7c03801b20d606a0322e014009904b02501117804001e40ec06802c7003741b40d40660272f81600af055029811ddc0b005782a814c08e8003841bc0dc06c0282000e106e03601a00a0e806c03401920c60446c02e013209604a02236014009904b0250111b00b8050026412c088d0058028012208e04468028012208e0460223401600a004882381190007883b01d00d00584001e20ee07403401610007c83d01d00d805c6402601200890430213601700a004c8250111c00a104f02701300908003fc1ec0ee06f02fa000ff07d03b81bc0be8003fc1f40f606f02fb7817c0a004f825811dbc0a004f826812c08ede05f028013e09a0476402a01200890430212e01600a90530290111d00b805802a414c0a4f807803a41cc0e40647c03c01d20e607202a3c01d20e60720320151f00e907303901900a8a804c02401120860427602f015a0aa0520233b01780b005682a81495809c0480234114084f007683a81c80cc0566c030413a0990447e83e81f20dc060c001fa0fa0760373fc1fa0c105b82c00811c01d807c03a0190067f03c81840a003700f80663c03e01b808003e01a008801f8a0b701bfe83841bc0dc06803041415f812408a04302135c18e0b80500264129b00b8050026412c094b604800d8021e40e106f835019e0928003f41f40f40668314179d20c5054024011e089,0x122211d91190114610fc10b21068101f0fd50f8b0f420ef90eaf0e660e1d0dd40d8a0d400cf70cae0c650c1c0bd30b8a0b410af70aad0a630a1a09d10988093e08f408aa0861081807cf0786073d06f406ab0662061905d00587053e04f504ac0463042703eb03ae0365031b02c60262023f01e901aa0161011800e900a000490000) else (0x16c09e04c025c10dfc0f7073035816dfc0f807b839816df00f7073035816db40ba04e026c1157409e04e026c115fc0fb0750368175ac0b604f025c10dac0b604c025c10da809c04c0254109e20cf057828c123a00c8062830414009804b824411c08cc205e02e0160092030014808002200c8003c41820be05e027c132091ba03d013c07603700f8074033bc0da051828013e09c04b023a3004901c008003201600a5e010007903a015c070017bc02000f207402f815c0712c02680ec05e02d0148076000fd07a03c41b80cd05e5f810007f03d01d80dc03e9701b807c030017809801d2c03600f006002d01500925006801c00c00520240044b00d803c01800b404800cbc02000f2074034016007110028008002200e006002220050018004401c00c0045f810007f03b01b80bc03ebf02000fe07a037017807d1e02f00f803e01a00b003a3c05e01f008003e0160074780bc03e010007c03400e9701b807c02f015009801d7003881b80d806802800c2e008003881b80d00500184b80dc03e01800bc05400e880140060020008803801110018008002200e0060022000fd07883b819e0cd0584400a0030010004401c00c8c00e004001900b00500119e0c905802801320910474700b803c010007402800ced06683141600a0048823a000f907b03d01920b88003f41e80dc06682b7701780a004e82681299c0ae048023c114086fe05f82e816c0ae04f7f030017e0ba05b02bbd81bc0d806b831812db80bc050027412808cfd06d82ec14609d01d5e028013a09a04a0233e01800b905b02a01310107f03e01e00e00607f03c01de0ea07302ba000fd07a03b01b80bcae04f024011e08a0437802c415c0ac0540243a01700a90530290111e00c005882b81580a8,0x140d13d113951359131d12e112a51269122d11f111b5117910fc1080101c0fb90f560eff0ea80e510dfa0da30d4c0cf50c9e0c470bf00b990b420aeb0a940a3d09e6098f093808e1088a083307dc0785072e06d70680062905d3057c052604dc04920449040003b7036e032502dc0293024a020101b7016e012400db009200490000)) else (if page < 14 then (0x5702a014609003880c75707140cb8d816c0ae01b00bac08260031ab819804cbf00ac0165f805400a357033809db081a8054cb80c002065c05d00eb1a02d806d8d015c02ed0c0c80245fa05602a0058028e2c0e407001900c1d58e2e0a303f81bc05ffa0cd056828c1237e01500a30480064013900a304800a4032009fe07802f81600af051d8005182400215501140860427c83641460900300120021d00b8054828c123fe0fa07b037817c0a304f824411fc0c147f20da06c828c133fa0db05f02ec14609fe106d03641920a3f806402e01520a3044740376828f8014609e048008403bf00a805180e406fbb0027fc0f807b83981b3e80c105182741337e04001fc0ec05e02780dc05fc509d01e807c03c01d80dc0356c08003f81e80ec06e01f00e006e0320134d816c07601f00e006e032003c001fa0e106f036019e0cd8003c41d80d006782c015f0006082f81600a002076b06f036c19a0ca04d01fc0f603b8e013407802000e806802940060020008203b01b80c2f007f03c81c409203700cca009203801800a404c024bc02000f207603a01240713b03d01780b805b025006a000e1068031414609f04cff03e017c0b805b828c06db00c1050026412c088fd07c83c41b00c904add22bf82d813803600e6c03241820a904e8267fc1fa0ee06f0304177fe0fd07a03841b60bc80030417609f04c81030413e09904b0250111c20c905c026412c091fd07c83a01b00c1c104e826412c088,0x10cf1086106110220ffd0fd80fb30f8e0f690f440f1f0efa0ed50eb00e8b0e4c0e0d0dc10d850d390cf00ca70c750c430bed0bb10b410b290aed0aa40a680a1f09fa09b10975095d092108e50881081d0793072f06d80681063705c4056d051604bf0468041103ba0363030d02c4027b022f01e6019d0154010a00c10078003c0000) else (if page < 15 then (0x63406082c405c02ccd05e02c015a0aa0526b032e8714098048d5c1c50260123c81c20dc06c03501a009f04e824b6014007802d014804401c00c004702357844410006e03081780a8050027813408a02000770837817c09f04e826811d1c030813407802000e80500193605b00f8070037013004fe41e40da06c82641259a0bb050027c13a09488013c092030010004400fc08d5e013e046af039c400a004f01800a4040011003c780bc04f01f008003e016008f8833c1820af051827eb814604f008803ff8146071037813f801980c80518183b81820af0518238083d58e2e580097028c0fe04f01f00c005e0290090038009c08d5e07f02f815009f1e02d813c07c03b010007c01d980c8054028c051980c8051827803dbb023c0a302f015007c02000f807402400e0027c83681a80a304f8274133460900328043ab1c5c146071037813fa083f814607ee800a303881bc09ffe0bb051827c13b500a3026012005160014604f009004401e004a304e0260120041010ff833c15e0a304ffa02f01700a304e0263880a3f80780380146081020f002ec14609b04c0104043c00a304c0240082021e820f805181e3e01e00b705802a4147f00e0051824010207f0087f03e01c00a30408107c01800ae0518240080031f006002000e80680280110070030011800a304f0270080021008fe83841bc0d80680283f81e00e00518204083ab81fa0a300e804401bc00a303f81c40de0640305182781380900208087841b60bb05002741299c0ae05181fc0e206fe106782f813e096048fc828c0320110050026c0028c0320120088028013f00c805c02a414609804878030015c0a805180c6b014609001880bc053f00f005c02c01520a3,0x139f1360131712d812a6123611c7111310bd105910020fb90f700f190ef40ecf0e6b0e070dbe0d820d460d0a0cc10c0d0bc10b5d0b210ae50a4b09f509c6097a0948090908cd0891083807ef07b3076a0754070b06b5066c063a05f1059b055204fc0481042b03e20399034d02f702ae0265021c01d3018a013100db009200490000) else (0x25003701780b4052008c105f02b41320910206682ec13e09d04ce482dc13e09d04ce5e0600240080010ba4098048006002169c19009e024007ae9027813801e00e5d204e0260038018aaa0fe05701f805d5541980ae02600baaa83f815007e014580051806c01a006b0054828c132091d506082f0146078cc0640300146040d5057028c05dc20d4068833c147c20d4068828c1232e05701c80dc06401f00dc06002f016804801c004ba05701e80dc03e01d80c005e02d0150038019e40e406b03501900c505e028013e09d04a024b6810007f03b01780b805b027813407c03b00d6002000fe076037017808203e01e00e006180080037010407c03c01c00c005e02a0075b02000fe076037017807c03801b80c802d7403e01d80c005a02a012008003a01a0064001c40dc06802680f806002f013003a800f006002000e80680280110070032d80bc05801f00dc04c02000f806401dc80d406401b80bc04e0120050012800f006002000e806802200e002c001fe0fa077035019e0be05b824b601a00c906302e41520a0048823b5019e0c105f027c12c092048f9037c1a80b8050026c132094bf01fc0f2071037017807c0378801c40c203000f804401c00c8f017807c03b010007c03a00e9701b806e03001780a403e00e88013c092030014808002200eb802000e206e02801240820298f017807602000f805801d2803c81240600290120022000e106f036019a0c50506e03600ec06e02f01680a6000fe07c83d01e00e607203581900b805b02a3f81e00e005f02c01460600176e030413a0990464a00e204901c00c005a02900cf002e01600a905182440c0018ff07c830416e0a3dc06602f01580a004e8250120084dc05e028013a0990466e02800f806002f013008002200e00446007002000c8058022005dc05e0274134094048cb80e206e01f00dc05e0290075001c00c004001900b005002200e0045f80fe07a037015c09e03e01be362e882b8150037013e3405702b007602bc680c105880ec05600be803c01c00c806002d015009002800c,0x1782173816ef16b31677163815f915ba157b153c14fd14be147f1440140413c8138c135d132112e5124011a91112107b0ff10f670edd0e530dd60d5a0cdd0c6e0bff0b8e0b1e0abb0a5809f40990092c08c80864080007a9075206fb06a6060e05ab056f050b04a8046c03fc03b3033702e00297023301b70153010700c8007c0000)))) else (if page < 19 then (if page < 17 then (0xc105b828c13e0999700f807603001780b404c00e96010407602d014809003a00bd5c1c5002c001fc0f907a03a01cc0e006b032018a0b6d6065d0e28357e41920c10548290123fc0f9070833c18a0c104f0264124060b00092045021810802f009004401e00480030417c0b8056827c123b20c906282c01400910475fc10007103701840bc04d02280c00417f04001c40dc06102f012408a03001063405b02b808203fc680b605702a004fb20d705f028013e08e80030417c0b805682801233608c02d80ec05801f00e006e02000f80662007102480c0040019008803b7013c07c03701780b4052019008c001f20f407803601900c505c02a2000f907803901980c806282e015008490037014007c03701780a4040019008803a400dc05001f00ec05e02d010007402200ef0076038016807c03a01900b0044011780b803e01e008003e01d00d00380195006802800c0052024010006402200edc05e01f00c005e026010007c02c00eae037014007c03001780b4040011005c800e005a029013008003a0110070022b815007f03c81c407c03701780a401de40a004901b80c004001f00c804401d6c07602f013c07c037014807c032011f206a033c17c0af050027c134092c204f01f00c003e0160088038011c409e03e01780a80400110070022f016007c037014807c0320110076001e40e206e028010407c03c014f0030014809804001d008803800b7f04001e40ec07101c00c0052026b803e01e00dc03e01d00d006401d100278124060029010007c023c409203701680a40400110064b80fe04f01f00dc05e029008cb80dc04f01f00dc05e029008ff03ec15a0a305002741340918003f41e80ec06b02ec146095f206d833c1820be04f827411dfa0cd06082f015a09d03e01066c0b602080ec06e02600b5d22aa83c01380920380072aa83c81e00e004901c00c11c02e00ec04001f00e80323803b0100074028011005f1426c07602080ec06e016bc02000fe07903a016006f7003c81c40d804f02080a7f419a0a004e82681235541fc0ac04901f80597e8b4e0f005401c00517c0b7051827c132036f905802a41460980484a00d003701780b4053920c50608274132096,0x190c18d0186c180817e31758172616dd166015e01589153314b5143713f813b913701319128e122a11bb114a10cc10420fb80f3d0ec10e440dc80d4b0cce0c510bd50b580ae80a790a0a099b092b08bd084c07dd0779071706b3064f05ec0588052504c2046b041203b90362030b02b4025d020601bd0171012500dc009300490000) else (if page < 18 then (0xf006402c01520a30447c03c01820af054828fe81820be05d828c0756a01460980480104043ab838a0510278047401920a305002701320910477c03c01820a905182475019e0c105f02ec14609c04c824407597414606a0336d83341820a304f8260122041010d182781300900208087801740a304c0104074021e00518270130041010fc83a01520a3048f0028c0fe05f027d8008f028c0bc03e015809c04001f0090038009bb0d8611e051815009e03e010007c03a0120070012c0028c09e02f009003c00960025c0a3037013c07c03001780a8024004e800a3037813c05fab838a0d5fe07c02f81700a303f00db5707140c2051027f6b076037018207c03c6b032e87141980c8c680b605702a010007f03c817809e016bc04a010007903b019c0600290134f01d80dc06002f01680a403e0089b02d80ec03e01d80e006e026bc05c01f00f007602000f807401c00cc680c105f80d805dab838a0559b02d80ec03e01b809802d10027813406002d00880380110006082f01520a0048810358197438a065d6065d0e281c40a204fd6065d0e2814409e0119701c409e03701800bc05201f88014006001d0088038011ac0cba1c5002eb032e87140bc03e01d80dc03e01d00cf083781b80d8067827c1237401fe0f206f835012401ec105d02d815c04101f80ef1a02b8158041018d701c80dc06402480f806e03001780b404001200880380180049783401920c603081780b805001c00dc06002f01680a404c020e205e028013c07c037014808003e019008803aa00e2068028013c070037014807c0320110074400e2050014807c03201100778030417e0b105602a0121ac0cba1c5030814409fac0cba1c502aee01f00f006e02f01680a805200c8003f41d80e4066032018a0bc0427c03b01b80c005e02d014803801180080034010407c03b01b80bc052008d5c1c505b02b815006e02600f806002f014809001d9701740ae05600af2014609f048823c098041c680c8054028c13e0910478130083fa0f10740334182091f806683041780a30500274132091,0x179c1753170a16c11675163615d3158a150d14db146b142213cc13831347130b127111ca117110e410a51080102a0feb0f9f0f600ee00e6f0e000d9c0d200ce10cbc0c650c010baa0b780b2c0ae00a7c0a2509f30973091d08c4086e082f076406980602056b050704b10465043303c4035302e5026801c10182012c00b900700000) else (0x8003841bc0d4068033c1820a304ef802e81580a304e02400e006e02800f805e020008803bc0146090028813fd01c20c105f828c142098c6a0ff06082fc14605e01b807c03a01988030415c0a805181400400110070022000c205e02480e0032014008c001fe0f907a03c01c00d406402e01500a304c7a837019a0ad0500277fc19e0c105802bc1472807002d815c0ac054028c0c0019008fa030417e0a30508270131e20e106403041460990204a009203701800bc05a029ae03f81c80dc06402480dc05e02d014804801c004f1054828c132091ae03901b80d006401f00dc06002f01680a402400e0026082a4146099048f802b814606f027ff028c12206f02057028c0fe06f027f14051f1507f03c014606f027ff833c1820ac054028c0620118803e01900c105c02a414605002000b404001180030416009d04c81023c06102780f804001f00d003b3418a0c104e8268133fe0f1076034019e0c10585702b01500a30188046000d806082c01400990440103c41c20cf0648304146099bf40ac05401c40620118003e41e80c906282e014009904a5d106402e816c0ae054028c0dc04f01800a4040011ff07c83a01900c105e02a01460a004f027013209004701030414609804800c405a018d006682c013e09d048823b1a02b8150041018ef03741b60d4067828c14009f04c023be81780bb051826b6c1740b605702b01500a304f026012006e02780f806002000ee3405b02b81580a8051824009e03b018007c0338d01820af051807c032017c105d82c015e0a304f02431a02d815c0ac054012408a03e01d80e006002f0076b83241700a004f8264111e20c1057828c13e091fe05d02d814604101ff0028c1380900208087e01c00d406403041500a3050027c1320940487f83c41a80cf060828c13e091f106a03041600a304f824411c08cde06b030417c0b6051827c13408edd86c32c0047814605402780f804001f00c804801c0048f00f804001f009803b541820a304f01040437c0b0057828c13c090c105b82c015e0a304f0242d403d01820a304801040434606a03300165c0f805181e009e03e01800bc053800ae04001c80dc06402080f806e03001780b402400e00265d05181bc09e02f,0x195818e7183617fa17a4172416a6164315ab15621519149b144513ef139812f412b8120711cb118f1153111710ff10b310500fb80f6e0f0a0ec10e6b0e220dbe0d680d1c0cab0c040b460af00a9a0a5b09de09a208d7083d07e4078e06e70691064805ff05b6051f04bc044c03dc032802de0295024c01f6019d016e00fd003f0000))) else (if page < 20 then (0x8003fc1fa0f406d82f013b740b6051826007401f00bdf02f01760a304d4001fa0f4078833417809d8003fc1f20e106a033c1780a304ec001fa0f406682b413b0007c83241520a38802b814609804801c40a004f01700a404001fcba110051813c06002d010007402200efd07d03781b60cf066826b2e828c0be04f00fe5d06b028c0ad9742c00e0051820009e02000f8076fc03e41780a304c010406202c00e58008f038014604f01f00ec04001f00c803ae00f007003301580a3040018009e030fe07c83c419a0bc05d028fd01700a304e8267ab1c5c1800a304001c409a04101f00e005b0007f83e81d00de06e034019e0cc06503181580a30488237801ba0d90518274132060ff07083001460a0e826af07f03e01c20c0051827813a09104001fc0bc04101f00875c1700b70518280132094b0011e05181780b404f01f008003e019007002bf814605f027807efc04401e00a8051824009e030010007c033fe0be05e02ec14603a8003d81d00e106f035019e0a304ceec0e281680ad9742fc0a304001fc0f205e02780fb2e828c0fe06f027e5d07883841b80cf05802bc1479742c00f805182000c205e0278083a099702fc0a304d02000f205e02780f80751e02f00f804001f009d80070028c0c000a0037c03c010007c03a01a0098038019980a805180a0014006bc054028c12204101880bf0417e0a304800d805e01fd5e11e05182700bc05401f00ec04001f00700132e974425c0c105c028c0dc03e01d80c005e00e8f044018209d04c817807c030010007c0300110076ed06a030414609d010807c023abcb500d4060828c0dc06402f00f8076030017807c0300110026082b014609d04d02641216a01820ba051827813202d0088036d404401820ba0518278132050018004401c008c105c02b41520a3c105802b41460990480103501820b605180d804201f008f8830415a0a3eac7412fc028c06202f008e3508f030417e0a302f00d804001f00c803bf0147820be05d828c13c09cfe070028c0be04ff905f02e016e0a304f026006dfc0f806b030416e0a304c7c03c01b20c1054828c131fc0f006602b81580a304001f809e03e01b803bf81f00f0057028c100078028013c07c0300077f830417c0b70518278130036,0x19b01959190318c7187017ff17b5177816e01660160a15cb1599152614b3142613a813521316128911ca11741138106a10140f7a0f3e0eb10e680df70dc50d520d130cad0c3a0bad0b630b170aa90a600a0a09b4091a088007db077506a7065105de0544050804b2044f042003c7033a032502dc02a0023d01e7019100fa00630000) else (if page < 21 then (0x702357858023c08003081780a805002780f804001f0076e030817807c03701800bc05201f00c803b2e828c10007f03881b80bc05001f00c005e00e8083f81820b7058828e000fe07803801780ba05c02b81580a805181e00e205e02780f806002f014803bfc1fa0c105b8280081fc0f0070030416e0ae05602a014607901f00c003ffc0e005d028c0f207103701a00c005e02780f8061f20c1058028c122040e1060828c122040bc03e01820a304e826412208003f81e406fd04c6813607903c016c0ae05401fc0f203e01c00dc01df00f005b028c0dc06102f00dc05e02900f806401d6c07f03c81c40dc05e01f00e006e03200b7f830415c0a301d00bb2e82d814608003f81c40c203700f80672e85c014608003881b80a004f01800b40530006082f01600990488103801580a303c81c40dc04f01f00dc06002f014803be01c00a805182600e206e02780f806e02f00c003a000fe07c02d814606e01b80bc05a02900f806401d9741f00a303f81e40dc06102f013c07c020dc05e01f00dc06002f014808003e0190075d02d814603f017807f801980ba054028c13803e014008003e0190077c02e816c0ae05602a0146098034006001d7807c038010007c03201600a0038011f00e005b02b81500a304e017807c02000f8070033780b803e01d808003e01d00a003a8c08201ffb06e83341780b80518263fc1c00c105181800757e01580a802080c7901a80cc06283041520a60520247241820b0054828e2006102680c005a020008803a000fe07c83c41780ba05c02d81476a0afe11e08803040bc03e01d80c004001f00c004401d0007d03d01e00bc056028f2e83f81e00e006b828c10007a03700f806002000feb830417c0b805b82bc1460368f03801700b705180f804001f00d003ae807c03c01d80c806002f013006802200bcb80ba05b02b815803e01e00ec06002900d003b0415a0a9051ff83041760a301d6082fc15c0a304800e806c01fae051824003e00fbe05c02dc146096bc05c02680f807803b010007c03a0110074001c20de06a83141419741c20de06803041460a0fe07802d815c0a805182700f203e00e003b2e85f814607f03c817809e04101f6af06b828c13807a02e013c09a03e01d808003e00ec680f1057028c082031e106e828c13c09b8003e01e20ee06a033c1900a380038419e0a3050013ff41f20f1064826412b974b0011e051813c07c02000f8076000ff07c83681a80a304cc001f20e106a033c15c0a304f026412b0007f83e81f20da06782f0146096,0x1cd31c1f1b961afc1ab219b2196918c5182117d8179c1711165d15b9152f14e6146613d9138212de123a11951108107f10360f9f0f150e990df50d860d640d0e0cc50c860c160bda0b760b050a5109fa095308f0087207e8074e071f06e3068006440608057f053504dc045203df033802ec02b0024c020201b9014600ef00710000) else (0x3ab1c5cd6065d2fc160038a17e0b805302200f206a033c18a0c005802a814c0a4051824811408604201e40bc050027810007c031010004802200e0025f805180c402200da704401800a302f0100060020008803b0014603f010007e3c0c0051808003ff20c0051807e8c12201fcba17005182000f207103701400619742fc0a303f81e40e205e02780fbf81c20c0058828c14009103c817808003e0077e833414009d04a02472e960025c0a3037013c07c03001780a402400e,0x5c603e703a8032a02ee02b10282026001ed017a00e3009a0000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1356 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<9547 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank) i else 0x40000000000000008000000000000000000000000100000000000000000000200000000000000000000000010000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000400100000000100000000000000100000004000000108021000104580004045002000000400180014002000100064010
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<9548 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<9548 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<9548 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<9548 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<9548 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<9548 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<9548 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<9548 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<9548 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<9548 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<9548 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<9548 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<9548 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<9548 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<9548 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<9548 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<9548 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<9548 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<9548 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<9548 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<9548 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 12, refAt (1344+i.val)<9548 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1356) : refAt i<9548 ∧ rawSeed i=rootMask (refAt i) := by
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
  · by_cases he11_16 : i<1024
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
        · by_cases he14_15 : i<960
          · have h := seedPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
          · have h := seedPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
    · by_cases he16_19 : i<1216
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<9548, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1356) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<9548, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1356
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x413018ec0394063b02c7018ec28ec063b0411018ec106c063b041d018ec10e4063b05b5018ec1724063b0475018ec2644063b0445018ec0bcc063b0483018ec112c063b008f018ec13a4063b06cb018ec1ca4063b0701018ec0aac063b056b018ec259c063b0267018ec18bc063b01fb018ec1434063b0947018ec0b84063b02cd018ec29540e81008d81638023601ca008d8545802360e62008d85228023609d2008d84c8802360d96008d82b78023608f6008d820b802360daa008d826580236099a008d82678023609a6008d826b8023610ea008d804680c760616031d815680c760b0a031d83ee80c7601d2031d84bf80c76033e031d817d80c7605f2031d818e80dce075a0373821c80dce14760373840281c1a063b0731018ec2914063b04e5018ec2a2c063b06d5018ec132c063b04cd018ec133c063b04d3018ec135c063b09eb018ec0394063b02bf018ec1b2c063b056f018ec242c063b090d018ec249c063b0587018ec0b34063b08ad0182402360e62008d85228023609ca008d8545802360daa008d826580236099a008d82678023609a6008d826b8023613d6008d8365802360ade008d843a80236011e008d8163802361322008d807280236088a008d82748023605e6008d823a802360822008d81b980236011a031d818880c76063a039b818180e6e075a039b848080e6e1476039b838080e6e0896039b815580e6e0ad6039b813380e6e03f6039b84a380e6e059a039b852a80c4a063b0a8b018ec0234063b0311018ec1cc4063b0a45018ec1394063b06d5018ec132c063b04cd018ec133c063b04d3018ec135c063b09eb018ec023c063b02c7018ec0394063b04e9018ec0afc063b090d018ec25b4063b02cd018ec0c4c063b09c1052a402361516008d807280236058e008d8522802360736008d84cd802360602008d81b980236063a008d84c880236088a008d83988023609d2008d815f802360842008d820e802360836008d81538023608fa008d82178023602fe008d82da8023605fe008d81d680236011a03af848580ebe124e03af84b680ebe146e030c81cdc0dcc07370a8b01cdc1b54073704cb01cdc1334073704cf01cdc134c073704d701cdc0b1c0737099101cdc03940737044501cdc1cc407370a4501cdc13a4073702bf01cdc0be40737039b01d7c0a9c075f080501d7c0eb4075f090b01d7c249c075f096d01d7c161c075f0a3701d7c0c4c075f030d01d7c053414c1039b854580e6e05f2039b81b980e6e0d96039b82b780e6e0e62039b836a80e6e0996039b826680e6e099e039b826980e6e09ae039b852280e6e09ca039b844b80e6e058e039b807280e6e09d2039b815f80e6e0622039b81cd80ebe075a03af848580ebe12da03af82c380ebe0b2a031281d6c2a2c075b02ff01d6c0394075b030301d6c1bfc075b070301d6c265c0619039b807280e6e1516039b851d81c1a06e706cb01b9c15bc06e7073101b9c2a2c06e706d501b9c132c06e704cd01b9c133c06e704d301b9c135c06e70a4501b9c139406e7089701b9c27ac06e7008f01b9c0b1c06e700e501b9c13a406e704e101b9c137406e704d901b9c10c406e7043d01b9c10ec06e7043901b9c161c06e7031101b9c0be406e7059501b9c03dc06e7031301b9c25b406e70a2101b9c0c0c06e7078701b9c02dc0f89031d854580c76061e031d823d80c760daa031d826580c76099a031d826780c7609a6031d826b80c7609b6031d826f80c760a9e031d836080c7609da031d839880c76148a031d827280c7613d6031d804780c76058e031d84c880c7601ca031d822280c7605d6031d80fb80c7603fa031d817780c760542031d815380c760aaa031d816680c76137a031d818980c76028609c28047c0b1c011f00e50047c2a2c011f0a450047c0afc011f09910047c1b2c011f056f0047c1384011f04dd0047c1364011f04d50047c1344011f02c10047c023c063b06d5018ec132c063b04cd018ec133c063b04d3018ec135c063b04db018ec137c063b054f018ec03a4063b050d018ec1afc063b0041018ec0bec063b07f5018ec2534063b043b018ec266c063b02ab018ec0a9c063b0301018ec0c34063b0701018ec023405fd00e98398803a60d9600e982b7803a610ea00e98072803a6148a00e98274803a608f600e9820b803a60b0a00e983ee82862011f02c10047c0b1c011f00e50047c2a2c011f0a450047c00fc011f00430047c00f4011f008f0074c03a4063b0997018ec289c063b099b018ec0ca4063b0093019d403a601ca00e98522803a6132200e981a1803a6065600e981bc803a6055a094c8047c0b1c011f09910047c0394011f04450047c2a2c011f0a450047c24dc011f008f0074c10ec01d301f70074c0ab401d302ab01df40396151600e5839880396148a00e582728039609d200e5815f80396132200e58365803960ade00e582708039609ba00e581618039608f600e5820b803960dda00e581d880396063a00e583fb8039610ea00e5845c80396112a00e584f580396116a00e5854680396076600e58072803a6058200e9801f803a6008600e9838e803a6066600e981d6803a6089200e9820c803a60b0a00e983ee803a613aa00e9838d803a6141600e9812e803a6076a00e98244803a604a200e98154803a60f2a00e984e0803a60e2200e981d5803a60fc200e981d7803a602be00e981cd803a601fe00e981b9803a6016a00e980478152201cb0a450072c2a3401cb03b30072c1b2c01cb056f0072c1cc401cb06ed0072c22e401cb04750072c136c01cb04df0072c153c01cb04ff0072c138401cb04dd0072c145c01cb04d30072c133c01cb04cd0072c132c01cb04e50072c2a2c01cb07f70072c22d401cb00170072c11ec01cb03b10072c13ac01cb09eb0072c22bc01cb08750072c0c7401cb04e90072c0bcc01cb041f0072c107401cb041b0072c105c01cb04150072c104c01cb04110072c2a3c01cb00350072c039401d300e90548c043c152301370548c2a4415270a93054bc0b1c152d) (ReplayFast.packedGroup 3 0x31d84b680c7612f6031d819d80c760746031d84e680c760c92031d849480c76006a07aa8042c0234010b02c70042c2644010b00e50042c1114010b07310042c2914010b04e90042c0bcc010b04750042c1044010b04390042c2674010b0a3b0042c120c010b044b0042c0dcc010b07010042c0c74010b02ab0042c15ac010b02670042c135c010b04d30042c1bd4010b008501cdc1aac0dcd0373854580dce08260373807280dce14760373820880dce08360373820e80dce0872037382da80dce0b92037384c880dce088a0373852280dce08420373815380dce08fa037380fb80dce02fe042e818ec136c063b04df018ec153c063b06c1018ec1cc4063b0a45018ec1394063b09eb018ec2a2c063b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x980728002615160009827480026057e0009826980026152a00098379800260116000980498002600120087804380c760dea031d837380c76132e031d84cd80c76124e) (ReplayFast.packedGroup 0 0x98042800260e62000985228002609ca0009804680026002e0009804780026058e))))
def a0 : List (Nat × Nat) := [(4,0x31a028c06201f), (66,0x54828c06201f), (70,0x5180c403e010), (71,0x5180c404201f), (114,0x30014601f), (116,0x65d070828c14001f), (441,0xf905802a414601f)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x255801880956001e025582038189a049309910124c11f4049304770124c188c049306930124c116c0cf9020780728081e0126020780218081e0e62020785228081e09ca0207800b8081e132e020784f58081e09b6020780048081e1322020782228081e1516020783658081e0ade020782c88081e038a020784d78081e13be020781b68081e0dce020784678081e09ee0207851c8081e14120207801a8081e1326032c80efc264403bf00e500efc111403bf0a4500efc0b3403bf00bb00efc02f403bf01fb00efc10c406fd0119839880466148a011982748046608ea01198365804660ade0119843a80466082201198179804660ad601198072804661322011981558046608f60119823c8046608ee0119820b80466082a011982cc80466095a011984a38046604da01198133804660b9a0119846780466040e0119813280466046a0119829f8046608de01198226804660cf205f48008c105400230a8b0008c104c002302bf0008c022c002306070008c1cc400230a450008c13a4002304750008c1b2c0023056f0008c21d4002304110008c0bcc0023056b0008c0394002309910008c0aac0023047b0008c11e4002304170008c1614002300e90008c25fc0023019f0008c19b4002300930008c004402330947008cc09b402330267008cc173402330a0d008cc083402330207008cc11fc02330235008cc09540a7d009384c88024e088a009382108024e08360093823e8024e087a042e8008c022c0023047b0008c1cc4002306cb0008c15bc002308750008c2914002304e90008c105c002305850008c0394002304750008c1044002302f30008c15ac002309910008c0aac0023097f0008c136c002304df0008c153c002306c10008c1d040023008f0008c11dc002300110049c112c012705ab0049c099c0b9d008f80728023e057e008f81668023e016a008f805e8023e131e03808008c1cc400230a450008c1394002304db0008c137c0023054f0008c1b04002307410008c2704002300e50008c03a40023019f0008c0b040023047b0008c1b2c0023056f0008c21d4002304e90008c105c002305850008c11d4002304110008c0bcc0023056b0008c2644002302ab0008c25fc0023008b0008c005c002309970008c27ac002300090008c111400230a8b0008c0afc002304770008c104c002300110047c1204011f098f0047c10c4011f067f0047c19ec011f008d0047c24b4011f044f0047c1b14011f0205030b402360012008d8365802360ade008d82708023609ba008d826c8023609aa008d826880236082a008d8209802360822008d820b802360b1a008d8348802360682008d83f78023614a603448008c1cc4002306cb0008c15bc002302cf0008c1dec002304db0008c137c0023054f0008c1b04002307290008c1d04002300e50008c03a40023019f0008c0b040023047b0008c21d400230a450008c13a4002304170008c1614002304750008c1044002302f30008c15ac002309910008c0aac0023097f0008c022c002304e50008c22d4002300170008c27ac002300090008c111400230a8b0008c0afc002304e10008c1374002304d90008c1354002304d10008c25a40023008d0008c11fc002302d30008c09240023020d0008c2624002309e90008c173c0023061b0008c0464002302890008c15fc0023092f0008c288c002302bb0008c1af4002300230008c1284002300370008c00d40023009b0008c18b40023085d0008c00440fdd008d80748023601ca008d80cf8023612d2008d826d8023609be008d82a7802360d82008d83a0802360582008d8398802360d96008d82b78023610ea008d844a8023609f2008d84c880236088a008d854580236148a008d827280236057e008d823d80236082e008d816b8023604aa008d825880236141e008d81458023609fa008d8497802360c36008d82c8802361446008d80998284a011707310045c2914011704e90045c11d4011706cb0045c15bc011708750045c1044011702f30045c15ac011700e50045c2644011702ab0045c136c011704df0045c153c011706c10045c2a2c011702bf0045c24340117096d0045c1aac0117026f0045c0b34011707410045c099c011705cd0045c233c011702650045c021c0117050d0045c03a4011709bf0045c25040117029104bc4021e09b60087826f8021e0a9e008783608021e0e52008783988021e148a008782728021e1382008784f58021e00860a548042c2644010b047b0042c105c010b04b104df4002613220009807280026088a00098545800260e62000985228002609ca0009827480026057e00098179800260d96000982b78002608f60009823a80026083e0009820e8002608220009816380026011e0009804680026010a000980048021e09ae0087826d8021e10ea008784f58021e09be008782a78021e0ec6008783608021e09d6008780438022e09e6008b81558022e132e008b82b58022e12a2008b84a28022e0e82008b84868022e0d56008b81378022e1382008b81668022e04ce008b82f18022e0b9a008b84678022e045e008b81328022e0e52008b852a8022e0a1a008b80748022e12fe008b84df8022e1282008b80ef8022e052207328043c1b2c010f00090043c135c010f04db0043c137c010f07630043c11ec010f054f0043c1b04010f04ed0043c13ac010f056f0043c1cc4010f08b90043c11d4010f04ff0043c2914010f04e50043c27ac010f00850043c0234010f00170043c023c010f02c70043c2644010f00e50043c1114010f0a8b0043c13a4010f02bf0043c0bac010f04e10043c1374010f04d90043c1354010f04130043c1054010f04110043c1b4c010f041f0043c106c010f07430043c24fc010f06ff0043c024c010f077d0043c266c010f090b0043c2434010f09270043c25b4010f07e90043c233c010f03290043c0d74010f02cd0043c0d7c010f001b0043c0fc4010f03dd0043c1eac010f0a650043c026c010f07290043c1554010f00950043c11f4010f043d0043c0b940c45) (ReplayFast.packedGroup 3 0x54f0008c1b04002307310008c2914002304e50008c27ac002306cb0008c15bc002308750008c111400230a8b0008c0afc002304e10008c0bcc002302f10008c11d4002304150008c104c002304110008c005c002308b50008c022c002306070008c004401bf050d006fc010c01bf0119006fc1d0401bf09c1006fc077c01bf0087006fc11f401bf043d006fc024c01bf01fb006fc081c01bf0a37006fc092401bf044b006fc13bc01bf0267006fc27e401bf0657006fc160c01bf0823006fc19b401bf02d7006fc0ba401bf024f006fc17dc01bf02e5006fc126c01bf0135006fc050c01bf0975006fc037c093902558004809560e62025585228095609ca025581b68095606b60255841680956068a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x445006fc2a2c01bf06cb006fc15bc01bf04e1006fc137401bf04d9006fc135401bf04d1006fc225c01bf0a7d006fc1fd401bf043b006fc253401bf01f7006fc0bec01bf02c1006fc03e41141008b84c88022e01ca008b82228022e1516008b85228022e0b0e008b84d78022e086201fa8008c0394002309910008c0aac002304db0008c137c0023) (ReplayFast.packedGroup 1 0x6fc1cc401bf0a45006fc139401bf0901006fc002401bf008b006fc1ec401bf03ef006fc27ac01bf0991006fc039401bf))))
def a1 : List (Nat × Nat) := [(4,0x28c06201f), (8,0x19741e20b0054028c03e011), (66,0x32e83c41c20d606782c015e0a3), (67,0x32e83e014607f03080f803e011), (69,0x4001600a301b00bc03e010), (70,0xb605702a014609c04c01b80bc03e010007c03800e), (71,0x15c0a304e01fc07e01f), (73,0x7c8304146094), (111,0x65d08003401920c6058028c0c204d01f00bc05a029013007c02000e), (140,0x19741fe0f1058028c11c01f), (239,0x4001600ae05181fc07e01f), (259,0x19741fc0f907882fc16e0ae051818403e011), (292,0x10007f03e41e20c905c02d8146095), (298,0x5702b01500a304e017009202e010007c028011)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8d85458023601be008d8510802360e62008d85228023609ca008d8365802360ade008d845c8023608ea008d826d8023609be008d82a78023609fe008d823d802360ec6008d8275802360d82008d80088023609e6008d83a18023612f6008d843a80236112a008d827c8023613d6008d80048023601ca008d827480236057e008d84c88023609c2008d826e8023609b2008d820b8023605de008d808c802360b32008d8256802360326008d839480236029e008d8082802360a1a008d83ee8023601d2008d84bf80236033e008d816080236011a022b8117808ae0456026f84c7809be149a026f8496809be09fa026f8016809be0c7a026f801a809be1396026f8269809be0a4a026f845681452045f09910117c0394045f04450117c2a2c045f041f0117c106c045f04150117c1044045f05570117c1df40ac1022b8072808ae0396022b8545808ae1442022b8004808ae0e62022b8522808ae09ca022b815f808ae0d96022b82b7808ae09c2022b826e808ae09b2022b8526808ae125a022b827e808ae005a022b831e808ae006a022b84e5808ae09a6022b84bb81492032700df00c9c0044032706cb00c9c136c032704df00c9c1d8c0327047b00c9c153c032706c100c9c13b40327073100c9c15bc0327087500c9c2644032700e500c9c111403270a8b00c9c29140327047d00c9c10f4032701fb00c9c07dc0327014300c9c064c0457099b0115c28140457027f05194064e01260193821e8064e13220193823e8064e05ce019382228064e05d6019383988064e08f20193823a8064e083e0193820d8064e0e66019384b88064e0326022b80ca808ae094e022b82ab808ae0b4208d080a1c03940287009300a1c26440287047d00a1c1cc402870a4500a1c13a4028702bf00a1c280c12f1011981778046609b60119826f804660a9e01198360804660e6201198365804660ade0119843a8046613220119807280466088a011985228046609d20119815f8046605e60119823d80466082e011983a080466010a011980a6804660e52011982868046610e20119823e80466087a011982c2804660fba011984bf81cca01bf04db006fc137c01bf054f006fc1b0401bf047b006fc1b2c01bf0763006fc13ac01bf0011006fc13cc01bf0a8b006fc1cc401bf0a45006fc139401bf097b006fc13b401bf0991006fc039401bf0445006fc13a401bf02bf006fc0bac01bf090d006fc25b401bf02cd006fc1d0401bf0085006fc1ca401bf0555006fc10f401bf01f7006fc022c01bf014d006fc136c01bf04df006fc153c01bf02bf006fc2a2c01bf090d006fc039401bf0731006fc291401bf04e9006fc25b401bf06c1006fc139401bf0011006fc25ec01bf047b006fc1b2c01bf0763006fc13ac01bf04f3006fc0b3401bf0741006fc021401bf0729006fc10f401bf0991006fc111401bf02eb006fc13b401bf0555006fc07dc01bf008b006fc0b6c01bf02c1006fc024c01bf047d006fc242c01bf056f006fc22e401bf0475006fc13fc01bf0743006fc002401bf0477006fc037c023305c5008cc266c02330181008cc28cc023305f7008cc0ba402330a31033e4037e09b600df826f8037e0a9e00df815f8037e151600df84868037e01ca00df83988037e148a00df82748037e12da00df83608037e09ca00df80088037e12f600df823d8037e0d9600df83b18037e09d600df82798037e059a00df83a08037e010a00df83948037e087a00df84c88037e088a00df81758037e09da00df82aa8037e03ee00df80458037e05b600df81608037e012600df823e8037e121600df82b78037e117200df823a8037e09fe00df83a18037e001200df823c8037e08ee00df820f8037e083600df80c98037e032a00df82ab8037e0b3a00df84688037e05d200df82d08037e146200df825381e8a011709910045c11f4011700e50045c1cc401170a450045c13a4011702bf0045c0bcc011706cb0045c105c0117050d0045c21c412f10085839880216148a00858272802160d96008582b78021611720085823a8021609b60085826f802160a9e0085827f8021608f6008583b18021609d6008583a18021613d6008580048021602920085854380216028a0a888008c1cc400230a450008c1394002309eb0008c1b2c0023056f0008c21d4002300e50008c2a2c002304e90008c0afc002309910008c1384002304dd0008c1364002304d50008c1344002302f30008c11d40023041f0008c1074002304110008c0aac0023056b0008c0044010b008b0042c242c010b090d0042c25b4010b06ab0042c09bc010b05870042c0b34010b03130042c099c010b05e30042c1734010b09c10042c233c010b05810042c0834010b02650042c0c44010b011b0042c021401bf030b006fc1c9401bf0897006fc295401bf055b006fc0b0401bf094303fa4021608ee00858072802160e62008585228021609d2008584b68021615160085815f802161216008584c88021605560085823a802160d96008582b78021610ea008582088021605e6008582b58021604de008582e6802160d560085813380216119e00858132802160cf6008581068021609ca0085820f80216083a008582f180216045600858117802160826008580428037e128200df833f8185a01170a8b0045c0044011706d50045c132c011704cd0045c0394011709970045c0c04011702ff0045c1cc401170a450045c13a4011704750045c1b2c0117056f0045c21d4011704110045c0bcc0117056b0045c2644011702ab0045c136c011704df0045c1d94011707630045c22e4011708af0045c0024011704e50045c0afc011704e10045c1374011704d90045c1354011704d10045c1054011704130045c181c01170a210045c0c0c011701190045c2404011703130045c077c0117008b006fc164401bf095f006fc258c01bf0787006fc1ec401bf02dd006fc0c1c01bf077b006fc01f401bf05cd006fc1ffc01bf0229006fc0abc01bf05dd006fc037c028706d100a1c0c2c02870a5700a1c25040fe9) (ReplayFast.packedGroup 3 0x7630115c13ac045707430115c1b04045709eb0115c2254045700090115c2644045700e50115c1114045707290115c2a24045700850115c043c045701170115c1d04045702a10115c16640457022b0137c10ec04df01f70137c0b0404df019f0137c29fc0a19022b826d808ae09be022b82a7808ae0e62022b8522808ae09ca022b84f5808ae1516022b8365808ae0456026f8286809be137a026f8021809be008202f88115c11ec045704170115c1cc404570a450115c13a4045706cb0115c15bc045708750115c12b4045709910115c0394045702a10115c136c045704df0115c1394045709eb0115c2254045708af0115c1f74045700e90115c25fc045702c10115c26b40457063f0115c289413f9))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x26f845c809be08ea026f826d809be09be026f82a7809be09fe026f823d809be0ec6026f8275809be0e86026f8004809be01ca026f8545809be1336026f84a6809be06da026f81a2809be14be026f808b8279a045707310115c2914045704e50115c1b2c0457056f0115c22e4045704750115c136c045704df0115c153c045704ff0115c11ec0457) (ReplayFast.packedGroup 0 0x9be0e62026f8522809be09ca026f8365809be0ade))))
def a2 : List (Nat × Nat) := [(8,0xcba0f105802a014601f), (66,0x32e828c0fe079038814007c01f), (69,0x37683f81f20bf05182840c001f), (70,0x19741600a8051820407c01f), (111,0xcba0b005782a014601f), (140,0x32e83f8146081038814007c01f), (161,0x10007c83841a80bf057028c14201f), (201,0x32e84001fe0f905802a014601f), (277,0xcba0f8058028c10007102800f803e00e), (279,0xb0056828c13801f), (311,0xcba10007002c015c0a304c82000e205001700a404001f)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6382088018e082e006382c68018e006600638031807160a1201c5835b80716083201c582cf807160d0201c581478071608ba01c583cb80716094e05ec8031c1cc400c70a450031c139400c709910031c039400c702a10031c273400c70a8b0031c0aac00c7097b0031c1b5400c700170031c002400c7000f0031c00a400c700350316400ce09ae00338269800ce01ca00338545800ce148a003384cd800ce0dea003384c8800ce0542003384aa800ce0e6200338272800ce0556003384a9800ce12f600338267800ce099a00338265800ce0daa0033800b800ce057e0033820a800ce082600338208800ce082e003382c6800ce03d2003380cd800ce121a003384c7800ce0a1200338373800ce10a206ea8013c1cc4004f0a450013c1394004f0a8b0013c0044004f04d70013c134c004f04cf0013c1334004f04cb0013c1b54004f00170013c1bcc004f00090013c2644004f00e50013c1114004f02f10013c1054004f04130013c1044004f04170013c1634004f06cb0013c022c004f09cd0013c009c006705070019c10ec0067099b0019c2534006701fb0019c07dc006706f50019c1424006702cd0019c0b040067019f0019c003c0067002d0019c0f44006700010019c00a4006700350019c18b4006700ef0019c23dc0067050d02a7400a60e6200298522800a609ca00298545800a60daa0029800b800a6082e0029820a800a6082600298208800a613720029831e800a6005204f48016c003c005b02cd0016c135c005b06310016c00d4005b00630016c1ecc005b06eb0016c0714005b01c70016c1ba4005b07ff03734009e0e62002785228009e09ca002780458009e139a002785458009e00220027826b8009e09a6002782678009e099a002782658009e0daa0027800b8009e0de6002780048009e01ca002782748009e082a002782098009e08220027820b8009e0b1a0027801f8009e07f20027836d8009e0456002785058009e033a002781178009e0a120027837a8009e07b2002780078009e080e002783188009e0e3e00278013800b6006a002d8014800b6005a00338315800ce006609ce8115c0044045704d70115c134c04570a8b0115c1b6c045707310115c2914045704e50115c022c045709cd0115c133c045704cd0115c132c045706d50115c005c045706f30115c0024045700e50115c0afc045700df0115c0b140457090b0115c2434045709290115c230c045702cd0115c20ec0457083f0115c0f140457011b01e14037e002200df826b8037e09a600df85458037e0db600df80458037e099e00df82668037e099600df836a8037e0de600df83738037e032600df805b8037a0327099100c9c03940327044500c9c2a2c03270a4500c9c26bc032706e900c9c10c403f500df801f8037e0e6200df85228037e09ca00df84e68037e002e00df80048037e003600df85298037e107600df84ab80f1201170a8b0045c0044011704d70045c134c011704cf0045c1334011704cb0045c1b54011700e50045c1cc401170a450045c13a4011709910045c1054011704130045c1044011704170045c16340117096d0045c1664011706e70045c1ba4011708630045c02dc0117008b006fc037c0327050700c9c00fc032500df84c88037e01ca00df82228037e148a00df821d8037e129a00df806f807da032706f300c9c0fbc0327073100c9c2914032704e500c9c2a2c032704cf00c9c1334032704cb00c9c1b540327001700c9c0024032700e500c9c1b6c0327001b00c9c20ec03270a4100c9c0f74032709e300c9c026c013100df80458037e002200df826b8037e01ca00df83988037e148a00df82748037e12da00df83738037e132200df82cc8037e0dd200df805b8037e09ca00df85458037e09a600df82678037e099a00df82658037e0daa00df800b8037e0de600df80048037e088a00df815f8037e082a00df82098037e082200df820b8037e0b1a00df81178037e0b8a00df82848037e0dea00df821d8037e080e00df80fd8037e039600df83758037e00560a288045c0044011704d70045c134c011706f30045c2914011709910045c0394011705990045c1ba4011703ef0045c1cc4011704e90045c25b4011708630045c139401170a8b0045c133c011704cd0045c132c011706d50045c005c011704150045c104c011704110045c105c0117058d0045c282c0117019d0045c0b040117019f0045c08bc011705090045c141c011706f50045c1b6c1089001180728004615160011839880046148a001182728004609d20011815f80046132200118365800460ade0011823d80046082e0011826d8004610ea0011826f800460a9e001183b1800460d8200118275800460022008b84bd8022e09e6008b806f8022e0116019381668064e011a019383a08064e0542019382cc8064e095a019380c9808ae0d52022b8160808ae03be022b8286808ae0fba022b84bf808ae131e022b8528808ae0702022b805780dfa03bf04db00efc137c03bf054f00efc1b0403bf072900efc1cc403bf0a4500efc139403bf06cb00efc15bc03bf08b900efc11d403bf04ff00efc11ec03bf076300efc13ac03bf074300efc27ac03bf000900efc053c03bf0a8900efc045c1379008d81668023601ca008d84c8802360d96008d82b78023609c2008d826e8023609b2008d81768023603be008d805e802360176008d8153802360df6008d821881a5a01170a8b0045c037c01170a210045c1cc401170a450045c1394011706cb0045c15bc011708b90045c11d4011704db0045c137c0117054f0045c13fc0117047b0045c1d8c011704eb0045c1b04011700110045c13cc011707430045c25ec011709eb0045c2254011708750045c0024011709910045c0394011704450045c0bc40117008d0045c08ac011702a70045c10f4011700930045c064c011701fb0045c07dc011702b50045c1d04011702c10045c022c04df01430137c29ec04df03030137c0d6c04df026f0144c0cb4051309f10144c0fe4051309730144c1dcc0ef5) (ReplayFast.packedGroup 3 0x1c584cd807160c6e01c5837a80716022201c581ed8193a00c700e50031c264400c700270031c0ab400c70a8b0031c004400c704d70031c134c00c704cf0031c133400c704cb0031c1b5400c706f30031c111400c70a450031c1cc400c702f10031c105400c704130031c104400c704170031c163400c702af0031c0f4400c706db0031c001c00c700010031c141c00c7099b0031c018c038b02c100e2c010c038b003d00e2c0edc038b050900e2c129c038b06b700e2c1064038b028f03cb4018e09ae006382698018e01ca006385458018e148a006384cd8018e0dea006384c88018e088a006383988018e05e60063821d8018e0906006381568018e099e006382668018e09960063820a8018e0826))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1c581508071612aa01c5839880716148a01c5827280716055601c584a980716151601c584bd80716055a01c5817780716002201c5826b8071609a601c5826780716099a01c58265807160daa01c5837980716001201c5820a80716082601c5820880716082e01c582c680716008601c5801f80716078601c581df807160a0e01c581fd807160202) (ReplayFast.packedGroup 0 0x716132201c5807280716004e))))
def a3 : List (Nat × Nat) := [(8,0x65d05802a014601f), (19,0x2000f805802a014601f), (20,0xb0011e051817807c02000f807400c004), (22,0x65c06082fc0bc03001680a404001f00e804401c008), (25,0x65c08082c01460a104c80f804001f), (49,0x3e01600a805180f803e009), (69,0x2000ff05802a014601f), (70,0x1600ae05181fc07e01f), (111,0x8003801600ae054028c03e019), (201,0x18d02000b005180d805e01f), (226,0x3e01600a8051808403e008), (239,0x32e83e0146071030814004001f)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6380fc8018e099e006380318022e099a05088032c2a2c00cb00110032c039400cb01a90032c288400cb07310032c291400cb04e50032c06d400cb095b0032c10e400cb099d0032c002400cb09910032c111400cb04150032c104c00cb04110032c105c00cb058d0032c009c00cb04d70032c134c00cb06e70032c133c00cb06f50032c133400cb00330032c07e400cb09af0032c018c00cb05090032c268c00cb02bb0032c01940117057f0045c0f74011707850045c0ffc011706350045c0294014100658072801960872006584ce8019615160065820a8019608260065820880196082e006582c6801960022006580da80196004e0065826b8019609a60065826780196099a00658031801960a12006584d180196057600658265801960daa0065837a80196035200658510801960e62006585228019609ca006584bd801961322006582228019605e6006582418019608f6006583758019603960065830980196139a00658227801960c7a0065801a80196129e0065812681a3a00c700e50031c004400c701a90031c135c00c706e70031c2a2c00c709af0031c134c00c704cf0031c133400c704cb0031c1b5400c704390031c267400c706f50031c288400c707310031c291400c704e50031c06d400c7095b0031c25ec00c700090031c003c00c708510031c18b400c706eb0031c00d400c700770031c072c00c709110031c18d400c706530031c273400c700690031c238400c7005f0483400ce15160033826b800ce09a600338267800ce099a00338265800ce0daa00338072800ce0872003384ce800ce0dea00338008800ce035200338373800ce144200338398800ce148a00338272800ce036a003384ad800ce12f60033815f800ce082a00338209800ce08220033820b800ce0b1a003380f1800ce0336003384c7800ce0a120033842881baa004f0a8b0013c1cc4004f0a450013c1394004f097b0013c0394004f06cb0013c11ec004f04db0013c137c004f054f0013c1d8c004f06c10013c13ac004f04f30013c077c004f050d0013c067c01d1001184c88004601ca001182228004615160011839880046148a001182728004609d2001181798004608260011820a800460822001183698004608f60011823b8004608ea0011820e8004608360011820b8004600220027821c8009e133a0027851d8009e0b66002782da8009e06e6002782418009e0896002783838009e0b62002781338009e12ce002781558009e0ad6002785068009e0d56002784a38009e03f6002780fb8009e129a002781708009e045a002781138009e0452002784e68009e059a002781608009e02f2002780c28009e0b46002782fe8009e04ae002782278009e0c2e0027833d8009e0b22002784d78009e0dce002783f68009e0716002781c38009e14aa04d68008c2644002300e50008c111400230a8b0008c1cc400230a450008c1394002304150008c104c002304110008c105c0023058d0008c0044004f04d70013c134c004f04cf0013c1bcc004f04cd0013c132c004f06d50013c005c004f00270019c0a9c0067043d0019c024c0067008b0019c07ec006701f70019c0ad4006709cd0019c0b34006702c10019c00cc00c702c50031c230c00c703ef0031c018c00cb05070032c1b6c00cb001b05254018e1516006383988018e148a006382728018e01ca006380138018e087a006384c88018e088a006381538018e01160063815f8018e0066006384858018e124e0063851b8018e12f6006380088018e0dd6006380fb8018e0582006380498018e056a0063826b8018e09a6006382678018e099a006382658018e0daa0063800b8018e00120063820a8018e0826006382088018e082e006382c68018e1336006384a68018e0dea006382848018e1342006381ff8018e005607c68019c0394006709910019c009c006702a70019c111400670a450019c10f4006701f70019c0b04006701fb0019c0b34006707310019c13940067008b0019c2734006702e70019c1f8c006700930019c2a2c006700110019c135c006704d30019c133c006704cd0019c132c006706d50019c005c006706f30019c0024006704150019c104c006704110019c105c0067058d0019c1b9c006701430019c064c006700df0019c0fbc006700590019c141c0067099b0019c2534006701810019c1bd4006705090019c1a0c0067002d0019c20cc006702dd0019c0004006700290019c01941005002780088009e09ae002780728009e15160027815f8009e132200278013800ce0542003380198018e059a006384868018e0dce006380468018e016e006381cc8018e086208d48019c1cc400670a450019c1394006709910019c0394006700270019c0a84006709cd0019c2a2c006702ab0019c25ec006702ad0019c0044006704d70019c134c006704cf0019c1334006704cb0019c1b54006700170019c0024006704450019c1054006704130019c1044006704170019c16340067041f0019c106c006700630019c0714006706330019c00d40067063d0019c0aec0067003300e3c1694038f099b00e3c0a14038f050700e3c24bc038f09e30375400ce00c6003380e2800ce0e6200338522800ce09ca003384c8800ce01ca00338013800ce0542003384e6800ce151600338008800ce09ae00338269800ce099e00338266800ce09960033836a800ce002e00338004800ce0556003384bd800ce0c660033801a800ce0c7e00338156800ce05de0033820a800ce082600338208800ce082e003382c6800ce006601c782838071e003601c784948071e0dd201c785398260a006700110019c135c006704d30019c1bd4006707310019c2914006704e50019c2644006700e50019c0a84006709cd0019c2a2c006704cf0019c1334006704cb0019c1b54006700170019c0024006702ab0019c25ec006706330019c00d40067063d0019c0aec006706f30019c1114006704150019c104c006704110019c105c0067058d0019c10ec0067003300e3c268c038f01fd00e3c00b40a11) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x4e50005c06d40017095b0005c2644001704450005c0bcc001704390005c120c0017099d0005c0024001704e90005c0afc001706cb0005c15bc001704e10005c1374001704d90005c1354001700650005c11f4001700930005c27cc00170a030005c2774001700330005c136c001708af0005c2254001709eb0005c13bc001704df0005c153c0017050d0005c002c00c704cd0031c133c00c705210031c134c00c705230031c018c0117098f0045c1454011709ad0045c01ec13550063823d8018e0d960063826d8018e09be006383b18018e09d6006380088018e01ca006380da8018e0a9e006383608018e09e6006383b28018e0e62006385228018e09ca006384f58018e0ade0063844a8018e1172006384578018e1516006380d48018e1442006384ad8018e12f6006380048018e09c20063826e8018e135e006383ec8018e00f60063807e8018e135a0063853f8018e0a2a006380e580462001706cb0005c136c001704df0005c1d940017056f0005c1cc4001708af0005c2a2c001700110005c0394001701a90005c288400170a450005c1394001701b50005c25ec001700090005c1054001704130005c1044001704170005c1634001704cb0005c1424001706d50005c281c001700350005c18b4001707670005c002c09e900338072800ce0872003384c8800ce00ca0033823e800ce13ba00338222800ce148a0033820a800ce082600338208800ce082e003382c6800ce09ae003380198018e09a6) (ReplayFast.packedGroup 0 0x5c2a2c001700110005c0394001701a90005c2884001707310005c29140017))))
def a4 : List (Nat × Nat) := [(5,0x4001520a304c80f804001f), (8,0x2c014601f), (19,0x19741f00f0051826404001f)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x338226814f200270a8b0009c004c0067030b0019c00fc0671001385458004e00860013802080be2001700110005c0394001701a90005c0afc0017000b0009c004c006704db0019c137c0067054f0019c1b0400670033002ec078c00bb005d0031c018c00cb00b50032c02bc00cb00b30032c1d0400cb098101bf4018e00ba006380198018e08f6006383658018e00260063826d8018e09be006383b18018e09d6006380088018e01ca006380da8018e0a9e006383608018e09e6006384c88018e088a006383988018e05e60063821c8018e0906006382b78018e112a0063827c8018e148a006382728018e13d6006380058018e1516006380d48018e1442006384ad8018e12f6006384ce8018e00120063815f8018e083a0063820d8018e0826006382088018e00c6006582e2801960a1a006580ef8019608fa006580498019613e60065851980196032a006582e4801960c12006583018019605be0065816e801960c720065808780196022e006583a78019614fe0065827e8019604fe01188031c017400c700330031c11ec00c706cb0031c004c00c704db0031c137c00c707630031c13ac00c700110031c039400c701b50031c153c00c706c10031c13cc00c707310031c291400c704e50031c27ac00c7056f0031c225400c708af0031c002c00c70a8b0031c06a400c70a210031c256c00c7097b0031c264400c704450031c0bcc00c704390031c120c00c7099d0031c002400c704e90031c0bc400c704170031c067400c705850031c1ccc00c709ad0031c11f400c700390031c043c00c709870031c1ca400c70a890031c1ab400c701050031c13dc00c706390031c041c00c700e30031c0d0c00c705970195401760022005d8072801760066005d80f1801760026005d8005801761516005d80d4801761442005d84c880176088a005d83988017605e6005d821c801760906005d80da80176133a005d800480176148a005d82728017609d2005d815f8017608f6005d820b8017600ba006380ce8018e0b0a006383ee8018e0e66006384c78018e08fa006381988018e0692006381b88018e060a006384c38018e07b2006384f78018e001e006382038018e08fe006380188018e05ae0626802ec004400bb00e5002ec00cc00bb01e3002ec11ec00bb06cb002ec004c00bb04db002ec137c00bb0763002ec13ac00bb01b5002ec153c00bb06c1002ec13cc00bb000b002ec2a2c00bb01a9002ec288400bb0731002ec291400bb04e5002ec256c00bb097b002ec10e400bb0009002ec264400bb0445002ec0afc00bb056f002ec138400bb041d002ec106c00bb0413002ec104400bb05c5002ec143400bb01df002ec11f400bb0093002ec27cc00bb018d002ec065400bb04ef002ec172400bb09fb002ec182400bb0603002ec0cc400bb0305002ec0b7c00bb02dd002ec216c00bb010d031c400ce08f600338365800ce00260033826d800ce09be003383b1800ce09d600338008800ce01ca003380da800ce0a9e00338360800ce09e600338005800ce151600338398800ce148a00338272800ce12f6003384c8800ce088a00338179800ce087200338241800ce133a0033815f800ce08ea0033820a800ce082200338074800ce03f200338286800ce03be0033823e800ce13e600338519800ce0e6600338225800ce148600338304800ce043a003382af800ce037e00338239814f20027000b0009c2a2c002700110009c0394002701a90009c2884002707310009c2914002704e50009c06d40027095b0009c25ec002704390009c2674002700090009c13a4002704150009c104c002704110009c105c0027058d0009c135c002704d30009c1b9c002704cf0009c1bd4002704cd0009c132c002705070009c1b54002700330009c211c00270013002ec078c00bb09af002ec282c00bb03f1002ec006c00bb0063002ec1bac00bb01cb002ec273400bb075f002ec212400bb0037002ec00d400bb005d0032c1e4400cb06330032c13d400cb09b70032c1c2c00cb03230032c16540649006382698018e099e006382668018e0996006380088018e01ca006380d48018e0dce006385458018e1442006383988018e148a006382728018e036a006384ad8018e0872006384ce8018e0012006383c28018e13c60063803d818d2002700e50009c10e40027000b0009c0044002701a90009c135c002706e70009c00cc00270a8b0009c134c002704cf0009c1334002704cb0009c1b54002704150009c104c002704110009c105c0027058d0009c141c0027099d0009c1bd400270a210009c1cc400270a450009c1394002701b50009c256c0027097b0009c0024002709910009c1114002701f90009c004c00c707850031c214400c706350031c142400c7007b0031c067413c5001380728004e0872001384ce8004e09ae001382698004e0dea001380088004e0352001383988004e148a001382728004e036a001384ad8004e1516001382678004e099a001382658004e0daa001380048004e12f6001383738004e0066001384238004e082a001382098004e08220013820b8004e0b1a001382838004e1442001384c88004e088a0013815f8004e0dd6001384e48004e131e001384fd8004e139a0013815d8004e031a0013831e8004e01260013801a8004e0e0e001383198004e0c5a001382538004e0e120013800980c7a006704d70019c2644006700e50019c1114006702bf0019c0b34006700b30019c02dc006706eb0019c1ba4006709c90019c262c0d2d000b80088002e01ca000b80d48002e0872000b84c88002e088a000b85228002e057e000b8005800ce059a003380fc800ce0336003384c7800ce00660063826b8018e0dd60063805981b9a006700110019c0394006701a90019c002c006704390019c2914006709910019c1114006702cd0019c07e40067019b0019c023c006707310019c0bcc006704830019c06d40067099d0019c136c006700270019c137c0067047d0019c153c00670a330019c1b04006707410019c09fc1409) (ReplayFast.packedGroup 3 0x4d70019c2a24006708af0019c044c0fb1002380058008e0e62002385228008e09d2002382728008e0582002385058008e0026002380728008e0872002384c88008e088a002380fc8008e059a0023815f8008e15160023835f8008e0022002380d48008e1442002380da8008e12b6002381798008e0906002384ce8008e0012002383658008e08ea0023820a8008e0a1a002381908008e0782002381df8008e06f2002381c38008e069e002381e78008e0a9e002384d78008e0d6e002384d18008e0dfa0023843c8008e1182002383ec8008e08fa0023815d8008e0dc2002383778008e00f60023809d8008e07860023824b8008e0a96002383208008e0f6e00238011800ce0e8200338285800ce0396))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9910005c1114001704e90005c0afc001706cb0005c15bc0017000b0011c0b0400470a0b0011c07e4004706bf0011c0b34004700130011c008c006700430019c1b54006702f70019c0c3c006707450019c0c34006703030019c0c04006702fb0019c132c006709af0019c1adc006704cd0019c11f4006704cf0019c0c44006704d30019c053c0067) (ReplayFast.packedGroup 1 0x170a8b0005c0044001700e50005c06a400170a210005c1cc400170a450005c1394001701b50005c256c0017097b0005c10e40017099d0005c00240017))))
def a5 : List (Nat × Nat) := [(5,0x8002a414601f), (9,0xe0051826004201f)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe50005c2644001701a90005c002c004702a10011c29e4004700230019c00cc007f00bd001fc02ec06fd00338011800ce01ca00338008800ce0016003380f2800ce132200338153800ce0542003380d4800ce08720033846a800ce016e038c8011c1cc4004700e50011c26440047000b0011c0a9c00470a8b0011c10e4004700230019c1c1c006704a70019c0044006701e50019c0a84006702ef0019c06a400670a210019c06d40067099d0019c2914006704e50019c00cc007f0985046a400ce132200338072800ce001600338150800ce054e00338008800ce036a003380d4800ce151600338510800ce05de00338398800ce148a00338272800ce12f600338004800ce130600338019800fe055a003f8011800fe0026003f84e6800fe14f2003f84ad800fe082a003f8209800fe0822003f820b800fe0b1a003f852a800fe09ae003f8269800fe0dd2003f8267800fe0b2a003f82668141a006707310019c0394006709910019c002c006702a70019c2a2c006704390019c008c006707070019c129c00670a450019c1394006702a10019c2734006700110019c29e4006702ad0019c0bbc006701a90019c06d40067095b0019c2674006700090019c0efc006703870019c0f14006703c30019c0e4c006709e10019c02f40067014503db4008e01ca002380088008e0016002380f28008e1322002381568008e1516002380d48008e1442002383988008e148a002382728008e036a002384ad8008e12f60023821c8008e133a0023815f8008e0046003384c7800ce007e00338019801060616004181bc80106070e004181a78010607420041835f82142007f00e5001fc0044007f000b001fc0794007f02bf001fc263c007f0991001fc0a84007f0a79001fc06a4007f008f001fc2944071900338072800ce132200338005800ce054e00338150800ce0022003380d4800ce151600338209800ce082a00338208800ce0da600338019800fe0606003f8373800fe0fda003f80438135a006700e50019c00440067000b0019c0794006702bf0019c008c0067098f0019c2644006702a10019c29e4006702ad0019c2a2c006701a90019c2884006707310019c2914006704e50019c06d40067095b0019c25ec006704390019c267400670033001fc0e3c007f0347001fc161c007f036f001fc1afc10a100338011800ce007e003384c8800ce01ca00338005800ce054200338153800ce0022003380da800ce035200338545800ce144200338177800ce0e6200338522800ce09ca003384bd800ce0012003384c1800ce139a003384ad800ce0872003384ce800ce083a0033820d800ce0066004182538010602ae004184c2801060c06004183db8010605ba004180a28128a0067041b0019c2644006700e50019c1114006704390019c10840067005d0019c10bc006700230019c00fc0067000b0019c0a84006702a70019c0044006701b50019c06a400670a8b0019c2884006702ef0019c1cc400670a450019c13940067097b0019c0024006709830019c11e4006704770019c182c0067095b0019c0bcc006704830019c13a4006704750019c10440067044b0019c1b0c006705b10019c00cc008301830020c12fc008300630020c010400cb021f029b4018e0a32006382638018e0986006382958018e098a006382948018e0242006382878146a00bb0011002ec039400bb000b002ec07cc00bb0991002ec0a8400bb0a79002ec0a9c00bb02ad002ec111400bb0731002ec0bcc00bb0439002ec120c00bb02bf002ec104c00bb042d002ec017400c706710031c17ac00c705890031c055c0bd9005d8216801760022005d8072801760016005d80f9801760872005d82c58017600ba006380ab8018e049a05c6802ec002c00bb0991002ec0a3c00bb028d002ec008c00bb003f002ec104400bb00e5002ec10e400bb099d002ec105400bb0a8b002ec168c00bb0011002ec06a400bb0731002ec291400bb04e5002ec06d400bb095b002ec11e400bb0477002ec0a8400bb060b002ec146400bb09cd002ec25ec00bb0445002ec0bcc00bb0483002ec13a400bb0475002ec112c00bb0033002ec010400bb04c3002ec149c00bb0221002ec08940bf90041825f80106098200418299801060a6e0041807380106042a0534801fc0394007f0011001fc002c007f01e5001fc0afc007f098f001fc2a2c007f01a9001fc2884007f0731001fc2914007f04e5001fc06d4007f095b001fc25ec007f0439001fc2674007f030d001fc010c12f900338072800ce0872003384c8800ce001600338153800ce0d8600338157800ce054200338008800ce036a003380d4800ce151600338510800ce05de00338398800ce148a00338272800ce12f600338004800ce1306003384e6800ce12b6003384ce800ce05e200338209800ce082a00338208800ce0da60033820b800ce0066003f8180800fe06ea003f8405800fe0086003f843381eda006709910019c03940067000b0019c0a84006702a70019c0044006701b50019c06a400670a8b0019c2884006702ef0019c1cc400670a450019c13940067097b0019c0024006709830019c0fcc006701e50019c0afc006700230019c263c006701f30019c0ab4006704150019c104c006706070019c1414006704bb0019c10e40067099d0019c1114006704210019c107c00670033001fc1afc007f0407001fc009c007f051d001fc14c4007f06eb001fc2224007f04bd001fc0f74007f052f0296400ce151600338398800ce148a00338272800ce06920033817d800ce00ce00338021820e2004704790011c0044004700e50011c06d4004701a90011c11dc004709910011c002c004702a10011c182c004701f30011c105400470a8b0011c104c004702bf0011c181c004704450011c1cc4004702f30011c10e4004704830011c267400470a450011c13a40047047b0011c1044004706b70011c1064004709a30011c0a3c004707b90011c1854004707970011c0864004702170011c129c004702350011c162c0969) (ReplayFast.packedGroup 3 0x4d90020c0bb4008300bd0020c02ec008300b50020c008c0083035d0020c0dfc0083038f0020c1494008301a50020c06bc008306f50020c0f6c0083003f0020c0a9c0065003f8072800fe1516003f82c3800fe0e62003f8365800fe0ade003f8374800fe09ae003f843a800fe1332003f81ca800fe148a003f8272800fe12f6003f800b800fe0016003f81ae800fe0012003f81cb800fe004e003f8080800fe1096032e8019c2644006700e50019c1114006709fb0019c0afc0067098f0019c29140067043d0019c024c0067018d00fc4008e0022002384c88008e01ca002382228008e148a0023815f8008e08620023853c8008e0d2e0023850f8008e0956002380498008e02ea098a8005c00440017))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5d82b7801760dd2005d826b8017610ea005d8256801761322005d8072801760542005d8166801760022005d82228017608fa005d80198017614a2005d81bf80176034a005d80d78017604e2005d8519801760b86005d813f8017604ee044e8020c0b340083000b0020c0044008300e50020c2644008306cb0020c15bc008304e10020c13740083) (ReplayFast.packedGroup 0 0x5d823d80176082e005d839880176148a005d8274801760082005d81cc801760d96))))
def a6 : List (Nat × Nat) := [(5,0x2a414601f), (17,0x1fc0be05b828c06c01f), (25,0x2000f905f02ec14601f), (31,0x3e01e00b605180d804801f), (32,0x5181fc07e01f), (46,0x1f20b605180fc06c01f)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x44f0059c1dac016705f70059c119c0d2900af84c8802be01ca00af8222802be08fa00af821e802be0e6600af8047802be0e6200af8522802be09d200af8153802be09ca00af8505802be001600af8545802be057e00af8179802be08ee00af823a802be10ae00af82d6802be049e00af849c821da011f00e50047c10f4011f09910047c11f4011f02a70047c0afc011f07310047c0bcc011f04130047c188c011f02530047c1a0c011f02110047c1a54011f0467033840236082a008d8545802360826008d815f8023601ca008d8008802360346008d8303802361322008d82228023605ce008d83f18023608fa008d8153802360016008d839880236148a008d82748023605e6008d823d8023608f2008d823b8023608ea008d820b802360d6e008d833f80236011a008f830d8023e0afe008f83098023e089e008f8047802be08be00af822d802be08c600af8341802be015e00b3844c802ce0c1600b382d6802ce13ea00b38104802ce0a7e02348057c0394015f00930057c10f4015f09910057c11f4015f02a70057c0044015f04450057c1cc4015f02f30057c11d4015f04110057c09d4015f02490057c27e41121008f80728023e1322008f82228023e05ce008f83f18023e087a008f823e8023e054e008f80058023e0e62008f81798023e08ee008f823a8023e0822008f83118023e0bf2008f82258023e13f205ac8046c0394011b09910046c11f4011b06b70046c1cc4011b0a450046c13a4011b02a70046c1394011b00110046c078c011b0a0b0046c1114011b02e70046c1f8c011b043d0046c002c011b02f30046c11d4011b04110046c27fc011b0a010046c0a54011b06230046c112c011b09f904b84018e01ca006380498018e087a006384c88018e08fa006381538018e0e62006382c88018e0016006382228018e148a0063823c8018e08ee0063823a8018e0066006380fc8018e00c6008d851b80236011a008f80ca8023e0b3a008f83398023e089a008f833e8023e0c4607a28046c0394011b043d0046c2644011b04450046c0a9c011b0a370046c0b9c011b07e30046c024c011b047d0046c002c011b07310046c0bcc011b04790046c11dc011b07330046c0604011b019f0046c17dc011b08570046c19f4011b04a70046c1134011b05e70046c19cc0b39006380728018e087a006385228018e1322006382228018e054e006380fc8018e0582006380198018e01260063815a8018e05ce006383f18018e08fa006380058018e0012006385458018e0e62006382728018e09d20063815f8018e05e60063823d8018e08ea0063820b8018e0822006382568018e00ba006385108018e00c6008d813f802360d16008d84ff802360b3a008d82df802360b82008d82c1802360be2008d82e28023605ae008d81728023605c2008d8136802360452008d81118023610aa008d816f8023602fe008d80c08023612f6008d82ee8023605ba008d803280236011a008f81af8023e0746008f83d88023e022606388046c1cc4011b05910046c0104011b000b0046c0024011b0a450046c1394011b008b0046c0d04011b03650046c03ec148d008b81f78022e00b2008b83d88022e013e08c68032c2a2c00cb0a210032c010400cb07310032c291400cb04e50032c0e0400cb03870032c0d1400cb00fb05234018e08f60063820b8018e0e62006385228018e09d2006380728018e1322006382228018e05ce006383f18018e095a0063821e8018e08fa006381538018e0016006385028018e089e006383998018e04ee006384fb8018e0c46006382e18018e04da0970802ec11ec00bb0417002ec1cc400bb0a45002ec13a400bb00e5002ec264400bb0445002ec0b9c00bb07e3002ec12b400bb047d002ec0a9c00bb0011002ec069400bb01af002ec09c400bb0a33002ec170c00bb027f002ec09dc089d004184c88010601ca00418222801060e62004185228010609d20041823d80106082e00418166801060082005d802e8018e016e006380578018e00c60065817380196054e00658019801960fc6006581d4801960702006582568019604e2006582e0801960b860065813f8019604ee044e8031c017400c700af0031c02dc00c700410031c0b3400c7000b0031c004400c709910031c039400c704450031c2a2c00c707310031c291400c704e50031c0afc00c706bd0031c018c00cb09c90032c263c00cb08fb0032c0dac00cb03cd0032c0c4c00cb038d0032c005c00cb01af0032c25ec00cb03cb0032c040400cb089d0032c0cfc00cb043b0032c277400cb019b0032c0a0c03f10063802e8018e00160063835e8018e015e0063805b8018e0082006381668018e0022006384c88018e01ca006382228018e1516006383988018e148a006382728018e0d96006382b78018e09c20063826e8018e082a006382098018e08220063820b8018e0b1a006381d48018e0a2a006381c08018e06be006383758018e060a006381d38018e0542006382698018e035e0063845a8018e002e006382678018e0746006382668018e02020063844e8018e0a0e0063821d8018e004e00638160807e200bb02cd002ec002c00bb0991002ec039400bb0445002ec1cc400bb0a45002ec139400bb04e9002ec0afc00bb02f3002ec11ec00bb0477002ec11d400bb0421002ec107400bb0417002ec105400bb0411002ec017400c704310031c287c00c701bd0031c008c00c704830031c119c00c702a10031c1e6400c70a750031c260400c704ad0031c113c00c701790031c05ec00c7019b0031c09fc00c7098f0031c19d400c705c10031c27b400c7026d0031c08a400c702230031c112c00c705af02ee401760082005d8166801761322005d807280176088a005d8365801760ade005d82708017609ba005d826c801760732005d802e8018e007e0063837d8018e14a20063805982722007f06cb001fc15bc007f04e1001fc1374007f04d9001fc1494007f000b001fc0d74007f0011001fc0394007f01a5001fc06bc007f06f5001fc0f6c007d) (ReplayFast.packedGroup 3 0xb0034c002400d306cb0034c15bc00d304e10034c137400d304d90034c135400d3063f0034c212400d3007b0034c218c00d300590034c017c00d306350034c135c00d306e30034c01a411dd008d8545802361442008d8031802360082008d8005802360012008d81e18023606d2008d81c5802360622008d80218023600b208488031c1cc400c705910031c002c00c700110031c264400c700e50031c111400c70a8b0031c0afc00c702f30031c11ec00c704750031c105c00c704150031c104c00c704110031c0b9c00c702a70031c11f400c7043d0031c1f8c00c700630046c078c011b01a30046c181c011b008d0047c1ccc011f008f0057c112c015f05b70057c02bc016706570059c095c0167))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa210057c018c015f00410057c002c015f00090057c0394015f07310057c2914015f04e50057c13a4015f09970057c2834015f02e10057c09b4015f09cd0057c18fc015f00690057c00d4015f035b0057c0c0c015f07af01c24023e1516008f815f8023e0d7e008f817d8023e0086034e8034c2a2c00d30a210034c1cc400d305910034c010400d3) (ReplayFast.packedGroup 0 0x57c2a2c015f))))
def a7 : List (Nat × Nat) := [(31,0x1f00b6057828c06c01f), (32,0x28c07e01f), (46,0x1fe0f905f02bc14601f), (49,0x7c828c06e01f), (50,0x1c00ba057028c13805c017008003e014), (52,0x15c0ac05181b80bc037017808003e016), (69,0x2d80ec06e01f00ec06e03001780a403e00e), (70,0xe0057028c0f006e02f00dc03e016), (71,0xe0051827004201f), (87,0x2000f106a032015c0a301b808003e016)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd780ee8035e0e6600d780138035e09ae00d782698035e0dce00d784318035e099e00d783798035e0ca600d783c98035e099a00d7803d8035e07a200d780008035e099600d7801481422016f0991005bc11e4016f0475005bc28cc016f05a1005bc1824016f046b02f3401ce0e6200738522801ce09ca00738031801ce011e00738018801ce002e00738545801ce12f600738208801ce082a007382b0801ce0b2200738020801ce001600738008801ce0012007384c8801ce01ca00738222801ce05e200738209801ce082e007382c6801ce08420073820f801ce0836007380d2801ce0b4e007384ad801ce05be00738039802de016e00d7821d8035e004e00d782178035e09ae00d783758035e056a00d782698035e10c600d782678035e0de600d783298035e0f2600d782668035e00f200d7803d8035e07a200d780008035e099600d782848035e102a00d78488813d200e700630039c00c400e70a8b0039c1cc400e70a450039c139400e7097b0039c0e1c00e7007301c4402de0e6200b78522802de09ca00b78031802de011e00b78018802de002e00b78545802de12f600b78020802de001600b78003802de10a60a4e8003c018c000f00410003c002c000f07310003c2914000f04e50003c296406750005805e80016011e00058031800160e62000582c880016001600058008800160012000584c88001601ca00058222800161516000585228001609ca0005815f8001605e60005820a8001608260005820880016082e000582c68001608ea0005805b80016131e000580028001e000e00d784cb8035e034a00d783108035e006200d785108035e12b600d782258035e0eae00d783a68035e127600d782418035e0fbe00d7807d8035e099a00d7821d8035e14ce05068003c2644000f00e50003c1114000f00050003c1824000f02df0003c0afc000f00b70003c263c000f00bd0003c002c000f00630003c1af4000f07310003c1644000f00410003c0044000f00090003c2a2c000f0a450003c1394000f02f30003c0bc4000f06cb0003c15bc000f04750003c1044000f0007006bc06bc01af0657006bc288401af044b006bc233c01af0483006bc1f7c01af04d7006bc1bac01af043b006bc24ac01af0925019a402f6002200bd84c8802f601ca00bd8222802f60e6200bd8522802f609ca00bd8274802f6141600bd80cf802f603da07328003c2a2c000f000b0003c0044000f06050003c0b14000f07310003c2914000f04e50003c25ec000f00630003c023c000f00310003c005c000f0007005ec01cc017b0365005ec0de4017b034f005ec0edc017b000f04154001e0d96000782b78001e09c20007826e8001e09b20007826a8001e082a000782098001e08220007820b8001e0b1a000782648001e06f6000781dc8001e1012000781a88001e0746000781ff8001e000e00bd800781dd200e707310039c291400e704e50039c03ec00e700170039c018c00e700410039c002c00e700110039c002400e700e50039c0afc00e704150039c104c00e704110039c105c00e7058d0039c077c00e704d70039c1bac00e704d30039c1dfc00e704cf0039c1bcc00e703db0039c0ffc00e704cd0039c227c00e705070039c268400e707b50039c01cc0c9900318545800c60e6200318522800c609ca003184bd800c60daa00318186800c6061600318265800c603be00318266800c609ae003182698133a000b00e50002c0afc000b00b70002c263c000b00630002c0104000b000b0002c0044000b09910002c1114000b0a8b0002c1cc4000b0a450002c1394000b04e90002c0bcc000b04790002c11d4000b041f0002c1074000b04110002c0b5c000b04530002c112c000b05830002c096c000b00b30002c095c000b008f0002c19cc000b00bb0002c25ec000b06050002c09c4000b05630002c0acc000b00050018c0c340063030b0018c0bec006303110018c0c1c006303050018c03ec0063014f0018c00ac006300f5025740016011e00058020800160e62000585228001609ca00058002800c606ea003181db800c60696003181ce800c607fe0031807d800c6001e0031801582132000b0a8b0002c002c000b00110002c1814000b02c50002c1cc4000b0a450002c1394000b097b0002c023c000b00630002c0024000b00e50002c0afc000b04150002c104c000b04110002c105c000b058d0002c0014006300bd0018c009c006304d70018c1bac006304d30018c1dfc006304cf0018c1bcc006304cd0018c1ebc006309a10018c142400630031040b4001600c6000580208001600120005839880016148a0005827280016000a00d784208035e003600d7841d80f0a017b06cb005ec15bc017b04e1005ec1374017b04d9005ec1354017b04d1005ec0ca4017b033b005ec0cac017b07ef005ec003c105500bb813682832016f0a8b005bc002c016f0413005bc1044016f05b7005bc018c016f0011005bc2644016f00e5005bc1114016f0731005bc2914016f04e5005bc13a4016f02f3005bc11d4016f0421005bc106c016f01dd005bc078c016f01a3005bc120c016f042f005bc1ccc016f0a0b005bc112c016f02b5005bc023c016f00b3005bc2264016f0a0d005bc195c016f00af005bc0b84016f026d005bc0b5c016f03d7005bc0adc016f05d7005bc0b4c016f00b5005bc0c0c016f025501c2402d60e6200b58522802d609ca00b584e6802d6151600b58510802d6001600b58179802d605e200b5805a802de061e00b783a2802de05fe00b78180802de062600b78183802de01b20962805ac023c016b0a8b005ac2884016b0041005ac002c016b0009005ac1b2c016b056f005ac1384016b04dd005ac1364016b04d5005ac1cc4016b02f3005ac0bc4016b00b5005bc1b8c016f0367005bc0d84016f0341005bc035c016f00d9005bc003c114500b58004802d60e6200b58522802d609ca00b583d8802d600ee00b5807e802d60f5e00b581db802d601de049c8059c2644016707310059c0bcc016705430059c086c0c41) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x731006cc291401b304e5006cc039401b3057f006cc289401b309cd006cc0bc401b302f3006cc080401b30041006cc002401b30991006cc111401b3047b006cc105c01b30059006cc209c01b30793006cc01ec01b302af006cc18f401b30695006cc0aec01b3024d006cc24bc01b3028102274035e0e6200d781788035e05e600d780028035e040200d782538035e017a00d780478035e00c600d782c88035e008200d780058035e002200d780048035e132200d780728035e088a00d785458035e148a00d782728035e057e00d7820a8035e082600d782088035e082e00d782c68035e12f600d780188035e002e00d7805b8035e034a00d780398035e12b600d782bf8035e144a00d784c78035e139a) (ReplayFast.packedGroup 2 0xd9839880366148a00d982728036601ca00d982bf80366144a00d984e68036600d200d9801080366056e00d9854580366144200d9825380366008200d9800580366001200d98365803660ade00d982708036609ba00d9826c8036609aa00d9806c8037e0dc600df8423826ca01b3))))
def a8 : List (Nat × Nat) := [(2,0x4001e80c8051827006e01f), (3,0x1e00e005182600dc037017807c03000e), (24,0x3e01e00e0051808003e010), (57,0x1e80f007003301740ad051827006e01f), (89,0x10007a033415a0a3), (90,0x1fc0e006402b81580a304e01b80b805801b80bc03e012), (91,0x2000f407803801a80cc05e02b014609c), (93,0x8003fc1f00f106a033c1900a3), (94,0x2000f4070828c13801f), (107,0x4001e80f0051827006e01f), (108,0x1920bb05702b01460a004c81b80a0037017808003e011)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2fb003cc0d0c00f307ef003cc000c1191006780058019e00c60067835e8019e0e62006782c88019e0012006785458019e0d96006782b78019e09c20067826e8019e09b20067826a8019e09a20067805e8019e07ba006782008019e00f2006783fa8019e0652006781958019e001e006781ed8019e00ce0780803cc1cc400f30591003cc010400f3000b003cc002400f30a8b003cc291400f304e5003cc1b2c00f3056f003cc24ac00f304d7003cc27ac115900758005801d600c60075835e801d61516007581ad801d60606007581c0801d6068a007581b6801d6065a00758200801d60036007580018213a00cb0065003ac0d1400eb03d90196401960e62006582c880196001600658004801961516006585228019609ca00658365801960ade006582708019609ba0065826c8019609aa006582688019600ca007581a0801d606920075817d801d60686007583f7801d6000608c88032c0f9c00cb00410032c002400cb0a8b0032c1b2c00cb056f0032c138400cb04dd0032c136400cb04d50032c134400cb03d90032c02f400cb07f50032c0cac00cb002b0032c003c00cb006703e540056151600158510800560e620015817980056000a0015822a80056008200158005800560012001585228005609ca00158178800560d96001580478005600ca001581ea80056081a001581e980056002a00758377801d60a1a007581b2801d606f2007581c3801d60742007581a7801d611be0075802c801d600f6087c8032c023c00cb07310032c291400cb04e90032c11d400cb02f30032c001400cb04550032c104400cb0a8b0032c002c00cb00110032c181400cb056b0032c105400cb05a30032c10b400cb04270032c018c00cb05910032c264400cb00e50032c111400cb04e50032c0afc00cb04130032c01d400cb04a70032c099c00cb05b70032c283400cb00af0032c02ec00cb02e10032c089c00cb03d70032c0adc00cb061b0032c17f400cb054d0032c0b5c00cb05c50032c019400f305db003cc0b4c01690015839880056148a001582728005601f6001580478005609d20015823a8005605e6001580028005608aa001582088005615160015800580056002200158302800560ad60015820a800560b460015821680056084e00158031800560b22001580048005613220015807280056088a0015815f800560826001581ea80056002a00798253801e604ce007982db801e6141a00798057801e6017600798170801e6044e0079815b801e60c36007982fe801e60a9a0079816b801e60b8a007982ed801e605a60079805a801e606b600798181801e6070a007981a2801e606da007980078199a002b03df000ac0f8c002b0731000ac2914002b04e5000ac03ec002b0a8b000ac2884002b0591000ac0104002b02f3000ac1b2c002b056f000ac11d4002b0411000ac112c002b02cf000ac01e4002b00bd000ac00ac002b07b3000ac028c002b00a1000ac2224002b077b000ac03e4002900bd8545802f6144200bd8020802f6001600bd8004802f60e6200bd8522802f609ca00bd8365802f60ade00bd8270802f609ba00bd828a802f6070200bd8375802f6060a00bd81b8802f610c600bd84f7802f6120200bd803b8194a002b0041000ac2a2c002b0a1d000ac2314002b00150180401e6151600798510801e6008200798005801e60012007981a0801e606920079817d801e6069a007981a2801e606860079802c801e614720079803b821f2000b00630002c1cc4000b05910002c0104000b000b0002c0044000b09910002c0394000b04450002c2a2c000b0a450002c1394000b06cb0002c15bc000b04e10002c1374000b04d90002c1354000b04d10002c0bcc000b02f10002c1084000b041b0002c02f4000b008f0002c001400f304a7003cc080400f300d7003cc265c00f301af003cc288400f30079006dc01d401b702b5006dc10bc01b7043b006dc036401b700fb006dc036c01bb0a4903f74036e0e6200db85228036e09ca00db807d8036e07c600db80208036e151600db83658036e0ade00db82708036e09ba00db826c8036e09aa00db82688036e07b200db83fa8036e066200db819b8036e01f20a1c806cc0d3c01b303d9019c401d6151600758510801d6011e00758020801d6001600758398801d6148a00758272801d605e600758178801d60d960075806c801d601d20075806e801d601b600758073801d60dde00758286801d60642007581b2801d606f2007581d0801d6069e0075846f801d600ea06588074c023c01d300090074c2a2c01d307310074c291401d304e50074c0afc01d303090074c0ddc01d3039f0074c159401d3034d0074c037c01d3000f0074c0ffc0f8d00e785458039e144200e780208039e001600e780048039e01ce00e981a0803a6069200e9817d803a6068600e9802c803a6147200e9803b821f201cf07310073c0bc401cf02f30073c037401cf05710073c291401cf04e50073c03ec01cf0a8b0073c288401cf00410073c002401cf00f90073c291c01cf06eb0073c0e9401cf031b0073c0c1401cf03710073c27bc01cf09010073c01dc0fb100d9804780366082600d9820a80366082200d9836980366070e00d981a2803660fd600d9807c8019200f30063003cc010400f30011003cc264400f300e5003cc111400f30a8b003cc0afc00f30731003cc108400f3041b003cc15fc00f30a25003cc263c00f301dd003cc10bc00f30733003cc0ad400f30079006cc0c0c01b306e7006cc0e1c01b3038d006cc021c09ad00798008801e601ca0079815f801e6131e007980f1801e60e62007982bf801e6144a00798545801e6144200798253801e6011e00798005801e6001200798522801e609ca00798071801e601b20079817f801e6061600798180801e605f600798184801e60f6200798203801e6002a0079803c81dba01b30731006cc291401b304e5006cc039401b3057f006cc289401b300e3006cc129c01b300df006c4038e12ae00e383a08236201bf00ef006fc03ac0775) (ReplayFast.packedGroup 4 0x33c00ac00cf04010033c0f7400cf07310033c291400cf04e50033c256c00cf0a8b0033c25ec00cf0a210033c010400cf000b0033c002400cf00e50033c13a400cf06cb0033c15bc00cf04e10033c137400cf04d90033c135400cf04d10033c105c00cf04150033c104c00cf04110033c282c00cf02c10033c067c00cf033b0033c0c5400cf07f50033c0cb400cf06f90033c0ca400cf078d0033c1f0400cf00590033c01ec00cf0a2b0033c164c09e90065839880196148a006582728019601ca0065800a80196132e006584ad801960016006580318019608ea0065823b801960b5e006585458019612f6006585108019605e6006580028019608aa0065835e801960b220065802080196001200658274801960d96006582b78019609c20065826e8019609b20065826a8019609a20065820980196082a00658208801960da60065823d80196082e006581a08019606920065817d801961036006581a28019606a60065850b80196104e00658045801960202006582568019602260065817280196113a00658251801960fde006584e380d3a002b0005000ac0b8c002b000b000ac0024002b00e5000ac2a2c002b0731000ac2914002b04e5000ac13a4002b06cb000ac15bc002b04e1000ac1374002b04d9000ac1354002b04d1000ac005400cb0a0b0032c067c00cb02c10032c019400cf00750033c019c00f30341003cc0d2400f3))
def a9 : List (Nat × Nat) := [(2,0x2000f4051827006e01f), (10,0x8002e815c0ac051827006e01f), (50,0x8002e815c0a304e00dc03e01c), (51,0x4001e00e105d02b814603b01b807c03a018), (108,0x1c00a304e02600c0015), (111,0x1c00cc051814409e011), (113,0x1fc0ae05181bc09e02f)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9cd0003c2a2c000f097b0003c0004000f05910003c0104000f00090003c104c000f04150003c1044000f06d30003c11ec000f04170003c046c000f06450003c04dc000f01350003c0514000f00050003c0c34000f08190003c005c000f083f0003c010c000f09a9019d40016020206368000c018c000300410000c002c000300090000c039400030a8b0000c1cc400030a450000c1394000309910000c2554000306cb0000c15bc000304e10000c1374000304d90000c1354000304d10000c104c000304150000c1044000306d30000c105c000300010002c0bbc000b02ab0002c0a84000b097b0002c254c000b09cd0002c0014000f03410003c0d4c000f03550003c206c000f01010003c1edc000f0145031b400160e62000585228001609ca000580318001601ca000584c88001600020005815680016011e000581558001600620005800b80016057e000580088001603ca000584c7800161516000584bd8001603de0005800480016088a000580028001e058a000780d28001e000e000f81f28003e07d6000f81718003e0e66000f815c8003e004e000f800a8003e09ae000f80158003e0efe000f800781f1a000b07310002c2914000b04e50002c018c000b00e50002c2644000b00010002c0ab4000b008f0002c0aac000b00310002c005c000b04450002c0bcc000b00110002c07bc000b04830002c0afc000b01e50002c263c000b0a8b0002c25ec000b01f30002c0a84000b000b0002c0024000b04110002c1814000b00290002c0ad4000b042d0002c19b4000b00730002c0ae4000b05430002c0054000b02b10002c1004000b002b03e34000600c60001802080006001600018008800060012000180728000615160001839880006148a000182728000609d20001815f80006000a0001821380006085a000180008006e0afe001b85128006e131e001b84e68006e03c6001b80d18006e1416001b85108006e011e001b800d800e600520039817f800e6060600398188800e606260039802c800e601c60039808d800e60e4a00398329800e6027606448014c018c005300410014c002c005304130014c1054005304110014c1b4c005300370014c00a4007306f3001cc1fa400730365001cc134c00730087026b400de008200378373800de071a003781c3800de010e04d68014c2a2c00530a210014c1cc400530a450014c1394005309cd0014c002c005300630014c1af4005300410014c0024005302f30014c104c005304110014c038c005300590014c294c005308270014c20cc005308490014c01ec005302b70014c008400530029001bc1be4006f05eb001bc1624006f020f02db4006e0e62001b85228006e09d2001b82728006e0022001b80728006e057e001b80008006e131e001b80f18006e1416001b80d18006e0afe001b85128006e139a001b80318006e0082001b80058006e1516001b81a08006e05f6001b81a28006e06a6001b81aa8006e069e001b80718006e0236001b84148006e0296001b809d81912000300050000c0b8c000304270000c002c000300630000c1af4000300110000c2644000300e50000c111400030a8b0000c1cc400030a450000c1394000306cb0000c15bc000304e10000c1374000304d90000c1354000304d10000c1054000304130000c1044000304170000c1634000306d30000c0004003702c5000dc0694003701af000dc068c0037097b000dc07e4003702c1000dc001c00370341000dc0bec00370509000dc206c00370353000dc005c003704cd000dc0404003704cf000dc2274003704d3000dc1fbc00370027026b4001e1516000783988001e148a000782728001e12f6000780318001e0082000780058001e0022000780048001e01ca0007820b8001e082a000782098001e0822000780038006e002a001b82008006e0056001b800d800de09ae00378269800de0efe00378267800de0de6003781ed800de099a00378265800de0daa0037800b800de0f8200378007800de0f96003784da800de0c5a003783c1800de006a003782c9813d200370041000dc002400370a8b000dc1cc400370a45000dc1394003706cb000dc15bc003704e1000dc1374003704d9000dc1354003704d1000dc009c003707f5000dc1be40037032b000dc005c00370a07000dc00d413dd0015837580056004e03308003c002c000f00630003c1af4000f00090003c2a2c000f07310003c2914000f04e50003c006c000f03d90003c001c002b035f000ac0c14002b0017000ac000c0f15000781ec8001e0036000780058001e00c60007835e8001e0e62000782c88001e0082000785228001e09ca000781ee8001e0802000780158001e09520007801c8001e006e0007804d8001e0a72000783528001e0cbe000783158001e01320007803081cea0003000b0000c018c000306bd0000c0104000300e50000c2a2c000307310000c2914000304e50000c264400030a210000c0054000309970000c25ec0003095b0000c0194000300010003c00ec000f001b0003c0f64000f0007001ec1004007b002b001ec198c007b082f001ec12a4007b02e9001ec0b5c007b0039001ec00dc007b059b001ec1a94007b062b001ec09a4007b0309001ec000c06c5000785458001e1442000780208001e0016000781c08001e06be0007842980c12000300650000c0394000300150000c265c000300630000c2a2c000300010003c1bac000f03050003c0cc4000f003d00134000600ca00018545800060e62000185228000609ca0001807280006002a000184cb8000612f600018031800060802000180158000600ce00018047800060002000783738001e070e000781c48001e03be04d68000c018c000300310000c0f74000307310000c2914000304e50000c256c00030a8b0000c25ec00030a210000c1644000300410000c002c000300090000c001c000300270000c135c000304d30000c218c000304cf0000c1bcc000306530000c28ac000307930000c13340003007b0000c000400eb04cb003ac252c136d) (ReplayFast.packedGroup 3 0xa8b0003c25ec000f00010003c0104000f00090003c0394000f09910003c0bbc000f02ad0003c003c000f0007000ac0c4c002b03c5000ac0f2c002b0017000ac010c002b0005000ac227c002b010f000ac0434002b09a9019f4003e01ca000f80088003e03de000f84c88003e055a000f81778003e0e62000f85228003e09ca000f84e68003e1516000f84bd8003e0002000f80318003e0082000f80048003e0792000f81e18003e0622000f80218003e002e000f844f8003e1306000f819e8003e034a000f84ee8003e1346000f81478003e0576000f83cf8003e0c7a000f81588003e006a062c8003c0394000f09910003c0ab4000f02ef0003c2554000f07310003c2914000f04e50003c254c000f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xf85228003e09ca000f84e68003e0002000f80208003e0022000f80048003e1322000f80728003e088a000f85458003e000a000f80a28003e021a000f80898003e0f6e000f84598003e0626000f81c68003e002e000f844d8003e0346000f819f8003e0876000f80cd807e2000f09550003c1cc4000f0a450003c1394000f09530003c2734000f) (ReplayFast.packedGroup 0 0x3e0e62))))
def a10 : List (Nat × Nat) := [(0,0x51827006e01f), (2,0xb802000f20710370140060029), (3,0x4041fc0f005180dc05201f), (7,0x4001fc0a304001e40e206e02800dc05201f), (27,0x7f03e01c00ae05180b803e011)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x88b001cc0ce400730077001cc0b44007308bd001cc10640073019b001cc1e5c007302af001cc275c0b3d002b823c800ae08ee002b8084800ae0216002b827881402005300290015c2a2c005700e50015c0044005700070015c06bc00570a210015c265c005709910015c0aac005700010015c1cc4005705910015c0104005700090015c111400570a450015c1394005704150015c104c005704110015c105c0057058d0015c03ec005700310015c00e40057002b001dc2404007700e3001dc135c007704d3001dc133c007706f5001dc133400770507001dc10ec0077019b001dc268c007701f9001dc0aec007701cb001dc1bac007703ff0514400e6000200398072800e6132200398003800e605560039800a800e60022003980d7800e6132e00398031800e60e62003982c8800e6151600398522800e609d20039815f800e605e60039820a800e608260039801b800e60fbe00398531800e6065a0039805d800e60afe003984d1800e610020039829e800e6089a06708015c0104005700290015c2a2c005700e50015c0044005700070015c06bc00570a210015c1cc400570a450015c1394005700fb0015c00c4005700430015c03bc005709970015c0004005700090015c01a4005708270015c00840057007b0015c01dc0057094b0015c26a40057062d0015c1be40fcd00298545800a601ca00298008800a6000e002980d7800a6144200298000800a6132200298155800a6002a002984cb800a600c600298398800a60b2200298020800a6001600298004800a6148a00298272800a60e52002981e1800a606fa002981c5800a60d8200298021800a607b600298482800a611b2002982a7800a611160029803b828e2000f00010003c018c000f07310003c1644000f00410003c002c000f00110003c0024000f09910003c0394000f04450003c2a2c000f0a450003c1394000f097b0003c001c005302a10014c00540053000f0014c00a4005707290015c0f24005703c30015c0c440057073f0015c03ec005700430015c005c005701df0015c227c005704d70015c0cf40057043b0015c066c005701f90015c068c005706e70015c0234005708630015c0adc005707930015c0abc0d0100298031800a60002002984c8800a601ca00298003800a605420029800a800a6001e00298020800a6151600298398800a6148a00298272800a608260029820a800a6082200298369800a608f60029820b800a60052002b8186800ae1032002b800b800ae01f6002b8018800ae0676002b80cd800aa006300f7041b400ae08f6002b81e3800ae09d6002b8279800ae0d82002b82a7800ae09be002b826d800ae09ae002b8269800ae099e002b8266800ae1516002b8186800ae0826002b820a800ae0822002b8369800ae082e002b8000800ae1322002b8072800ae000e002b8150800ae002a002b840c800ae0086002b8398800ae148a002b8272800ae01f6002b800b800ae00c6002b8007800ae0082002b8008800ae0012002b8222800ae0b1a002b815c800ae0876002b80fc800ae0346002b80e5800ae12b6002b8373800ae0746002b8413800ae00f6002b803b828d2005300630014c0004005309910014c0394005300070014c0a84005300150014c003c00530a8b0014c1cc400530a450014c13940053097b0014c002c005306bd0014c1644005300410014c0044005300090014c1114005302bf0014c1054005304130014c1044005304170014c1634005301010014c00a4005704d70015c134c005704cf0015c1334005704cb0015c1b54005700170015c2274005705070015c10ec0057019b0015c07e4005701a30015c072c0057095b0015c1b9c005708630015c1bac005708270015c0f74005700770015c027c0057099f0015c0264005702af0015c0adc0d0100298031800a60002002984c8800a601ca00298003800a605420029800a800a6001e00298080800a6151600298398800a6148a00298272800a612f600298008800a6001200298222800a60d96002982b7800a608f60029823a800a609b60029843a800a611720029826f800a60a9e002983b1800a60a1a0029827f800a609d6002980a7800a603be002983a1800a60c6e00298160800a60026002984d3800a602260029821d800a61166002980fc800a6034603028007c2a2c001f07310007c2914001f04e50007c25ec001f000b0007c1b2c001f056f0007c1384001f04dd0007c1364001f04d50007c1054001f04130007c1044001f04170007c1634001f04c90007c0bfc001f06f30007c2024001f03650007c134c001f00430007c077c09ad000785458001e0e62000785228001e09ca000784bd8001e00c6000780208001e0016000783658001e0ade000782708001e09ba0007826c8001e09aa0007820a8001e0826000782088001e082e000782c68001e0992000783698001e000e000f83798003e0fd2000f81b48003e1012000f82698003e010a04d68003c1cc4000f0a450003c1394000f09cd0003c2a2c000f097b0003c0004000f00630003c0104000f00110003c0024000f09910003c0394000f04450003c001c001f00150007c003c005303cd0014c0f24005303c30014c0c440053014d0014c010c005300170014c227c005309830014c0cf4005301a30014c10ec0053019b00fc4003e0002000f80038003e002a000f80078006e0036002980a4800a6029e03c4800dc104c00370415000dc1044003706d3000dc11ec00370417000dc0f2c0037014b040c4005601ca0015839880056148a001582728005609d2001580ce8282a001f00070007c2554001f07310007c2914001f04e50007c254c001f09cd0007c2a2c001f097b0007c0004001f05910007c0104001f00090007c0394001f04e90007c11ec001f04750007c003c002b030d000ac0f1c002b03cb000ac005c002b04eb000ac046c002b04f3000ac1914002b083f000ac1b04002b0497000ac04dc002b0135000ac0cec002b054f000ac066c002b09a9000ac1bf4002b0a0b000ac010c0dc1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x90000c039400030a8b0000c1cc400030a450000c1394000309910000c1b2c0003056f0000c1384000304dd0000c1364000304d50000c105c000304150000c104c000304110000c0004000f00070010c0aac004309970010c06bc004300150010c00a4004302ff0010c1bcc0043051f0010c0c5c004303650010c1b8c0043035b0010c134c004304cd0010c03ec004300ef0010c010c004304d70010c132c004308af0010c2404004300690010c211c00430021027a400a6151600298072800a6002200298003800a6035e00298510800a60002002984c8800a605560029800a800a6132e00298031800a6008200298004800a60e6200298522800a609ca00298179800a60d96002982b7800a600520039836a800e605ee00398187800e60e8a00398185800e6062200398180800e6060600398265800e601f600398266800e6099e00398269800e609ae00398457800e612020039853e800e60f62003984af800e605f20039803d800e60206003984d1800e6060e0039815d800e610020039815b8190200530a8b0014c0394005300110014c001c005301af0014c2884005300010014c2644005302ab0014c0054005309970014c1cc4005305910014c01040053000b0014c0024005304450014c2914005304e50014c1b2c0053047b0014c11d4005304110014c00a4007303c1001cc0de400730387001cc1434007304eb001cc0f6c0073054f001cc1bf4007306e1001cc00ac00730859001cc209c0073) (ReplayFast.packedGroup 0 0xc01040003000b0000c00440003))))
def a11 : List (Nat × Nat) := [(0,0x28c06e01f), (7,0x1f00f0070028c05001f), (10,0x100070828c13a01f), (13,0x1fc0f0070028c102079), (21,0xeac71705181bc09e02f), (24,0xf206102f00f806e02900f806402200e)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x381858000e148a000382728000e11ee0003843c8000e002e000380058000e06ca000381908000e00120003820b8000e082a000382098000e08220003800180036006a000d83d7800360ec2000d8316800360ef2000d8006813d2000700030009c1b2c002700070009c00440027050d0009c153c002704df0009c136c002704d70009c134c002704cf0009c1334002707310009c2914002704e50009c2644002700e50009c1114002702f30009c0054002704310009c120c002708c10009c1bbc0027054b0009c21e400270a8b0009c0c2c002700170009c0c84002700410009c1054002704130009c1044002704170009c1634002704750009c28b40027063f0009c1d24002702bb0009c0adc002705090009c25240027080102254000e0d96000380038000e0022000382868000e0a9e0003826f8000e09b60003826b8000e09a6000382678000e099a000382658000e1322000380728000e088a000383988000e05e60003800a8000e0862000382418000e1182000383778000e1516000381858000e148a000382728000e11ee0003843c8000e002e000380058000e06ca000381908000e0082000380048000e00260003819c8000e00060021848980086006a06328008c00540023000f0008c0004002300110010c0394004307310010c2914004304e50010c13a4004302bf0010c282c0043019f0010c078c00430981001140056001e0015800380056000200158020800560016001580048005601ca00158545800560e62001585228005609ca00158274800560d96001582b78005609c20015826e8005609b2001581ae800560b0e00158374800560a4a001581c980056002e0015826b80056099e0015850580056033e0015800a80086116a002182668008605820021819780086068e002182658008600060021850380086006a08b08007c001c001f00010007c0394001f09910007c0ab4001f002901c94001e0002000780728001e1322000780078001e000e00218153800860052003e8003c0394000f00110003c003c000f01a30003c0004000f09910003c1114000f07310003c2914000f04e90003c0bcc000f047b0003c105c000f00070010c10c4004300230010c120c00430a2f0010c09c4004307bf0010c09fc089d0007816d8001e01ca000780088001e001e000780d18001e000e00218545800860e62002185228008609ca002180d78008612f6002180d28008601f60021800080086008200218004800861322002182228008612aa002183748008606de002181ca80086007e0021826b8008608fa0021802e800861466002184a98008607320021808c8008605d20021852f80086028a06428007c0004001f00e50007c2a2c001f07310007c2914001f04e50007c2644001f00210007c255c001f095b0007c0aac001f00270007c26bc001f09010007c003c006704d703744009e01ca002784c88009e0556002780008009e06fe002781c68009e039e000e8010c0004004300e50010c2a2c004302bf0010c0084004f037f0013c0c0c004f06e70013c010c004f04d70013c00a4004f00330013c1e64004f01cf0013c2604004f000f0013400ce000200338010800ce06fe00338014800ce0dce0033826b800ce151600338181800ce008600338398800ce148a00338272800ce01de00338072800ce08620033807d800ce05b600338020800ce001600338008800ce0012003384c8800ce05e600338178800ce08260033820a800ce082200338369800ce08ea00338011800ce006e003383f6800ce040e0033823e800ce0c0a003381c4800ce01660033808c800ce10aa003383f5800ce0c4600338434800ce05ca06448014c0044005300e50014c2644005302a1053c40086000200218020800860022002180728008615160021839880086148a00218272800861322002184d780086004200298155800a6054200298153800a603de002984bd800a60046002981cb800a611aa00298374800a6072a002980428135a004300e50010c000400430a8b0010c26bc00430a210010c002c004309910010c1114004307310010c2914004304e50010c13a4004302bf0010c0bcc0043047b0010c11dc004304750010c10840043041d0010c105c004304150010c1044004300210014c00a4006704310019c287c006701bd0019c008c006704ab0019c120c0067027b0019c1e64006709810019c12b40067044f0019c16bc0067019b0019c05e40067017b0019c09fc0067098f0019c19d4006707bf0019c27b4006702290019c088c006705dd0225400a6151600298398800a6148a00298272800a612f60029816d800a601ca00298000800a6135e00298003800a601f600298020800a6001200298365800a60ade00298270800a609ba0029826c800a60b0e0029818c800a60dd200298292800a6072a00298021800a609ae00298267800a609b60029843a800a6115e0029845c800a603be00298266800a609be00298019800a60996002981c7800a61502002984d2800a600ee089a8010c0b6c004300e50010c000400430a8b0010c26bc004300070010c2884004300410010c0024004307310010c2914004304e50010c1b2c0043056f0010c1384004304dd0010c1364004304170010c1054004304130010c1044004309970010c003c004305870010c0c64004306e90010c14940043036f0010c03bc004300430010c135c004304cf0010c211c004308af0010c1334004304cb0010c2a04004304f50010c01dc0ec1000f80008003e1322000f80728003e088a000f83988003e148a000f82748003e05e6000f823d8003e0842000f820e8003e082e000f82188003e037a000f80118003e0906000f813d8003e04da000f82278003e04fe07be8003c0004000f000b0003c2644000f00e50003c1114000f07310003c2914000f04e90003c0bcc000f047b0003c1084000f041d0003c105c000f035d0003c10c4000f01bd0003c008c000f04830003c09ec000f02a10003c1e64000f044f0003c003c000f027f0003c09b40f7d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x380008000e082a000382098000e08220003820b8000e0b1a000382648000e0a22000380e68000e10fe000382188000e1322000382228000e099a000381608000e08f20003823a8000e03fe000382558000e11f2000384738000e11da000384368000e036e000380c48000e04b2000382d08000e0f1e0003821681822000309910000c1b2c00030a450000c2a2c000300e50000c1114000300010001c001c0007000f0001c0054000700110001c14340007054f0001c137c000704db0001c135c000700030004c0b04001304ab0004c26bc1185000383658000e000e000380088000e0a1a000382a78000e09be0003826d8000e09ae000382698000e099e000382668000e0996000383988000e1516) (ReplayFast.packedGroup 2 0xf07310003c1644000f00010003c1054000f04130003c1044000f04170003c1634000f04c90003c137c000f04db0003c135c000f04d30003c133c000f05110003c235c000f09910003c11ec000f04310003c0734000f0a1f0003c05c4000f044f0003c000c000f02a10003c0a9c0d2d))))
def a12 : List (Nat × Nat) := [(0,0x14601f), (1,0x2e804001c00db06082dc146021), (3,0xd5c0e006082dc146021)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8d70008c113c0023000f0008c14240023004f0008c0f0c002303c50008c2474002307230008c2644002309550008c0bcc002304770008c11d40023044b0008c1b94002302d10008c1b74002308870008c1bd4002306610008c0b640023049f0008c1164002304e70008c0ef4002305d70008c1624002304450008c03140023095d0008c0abc0023042d0008c1bcc002305ab0008c160c002303db0008c220c002302e90008c1ea4002309530008c04e40c85000f84c88003e0e62000f81798003e08f2000f82088003e13ba000f82a28003e049a000f82bc8003e04be000f83fd8003e0af6000f83398003e043a059a8005c0004001704150005c104c001704110005c105c0017058d0005c1324001704df0005c136c001704d70005c134c001704cf0005c1444001707310005c235c0017000b0007c1cac001f0747048e4002e08f6000b820b8002e0e62000b846b8002e089e000b80058003e08be000f822d8003e0002000f820a8003e0826000f82088003e0b1a000f82648003e09be000f826d8003e09ae000f82698003e099e000f82888003e0582000f81798003e08ea000f8007800460e8e001182eb800460cc2001180a98004602a2001182258004605a208848007c2644001f047d0007c11ec001f04170007c1cc4001f08d70007c113c001f000b0007c116c001f05cb0007c0b74001f045f0007c137c001f04db0007c135c001f06e90007c0004001f04150007c104c001f04110007c1634001f04c90007c134c001f04cf0007c1444001f04cd0007c0b04001f02f30007c11d4001f04210007c106c001f05070007c239c001f00550007c1124001f03c50007c10bc001f00ab0007c0034001f04930007c16ec001f080d0007c0acc001f01630007c059c001f044b0007c0eec001f04e70007c0ef4001f06e70007c255c001f08730007c0924001f00c50007c031c001f08630007c1f24077d000d84c88003611ce000d82248003608f2000d839680036031e000d8339817ba001709910005c11f4001704df0005c136c001704d70005c134c001704cf0005c1334001707310005c235c001702c10005c0bcc001704790005c11d4001704110005c188c001705f70005c112c001706c90005c23e4001708e70005c11240017080d0005c160c0017072d0339400260d760009800080026082a000982098002608220009820b800260b1a000982648002609be0009826d8002609ae0009826980026099e00098288800260e620009846b8002608f60009821080026083a000982c880026000e00098376800260012000b80ed8002e02e6000b80078002e001a000b82278002e00160011839180046086e0011813c806ea001b04df0006c136c001b00070006c1bb4001b00010006c1054001b04130006c1044001b04170006c1634001b04c90006c135c001b04d30006c133c001b05110006c0024001b01d50006c1bac001b03fd0006c1cc4001b04e30006c0764001b06e70006c076c001b00e30006c05cc001b02cd0006c235c001b047b0006c139c001b049f0006c1644001b04cd0006c132c001b08790006c0b04001b09910006c11dc001b04210006c1074001b044d0006c0034002301630008c16ec002301890008c11b4002304730008c239c002305090008c166c002304350008c013c002302df0008c06ec0023053b0008c11f4002305ef0008c10a4002304470008c121c002303790008c28fc002308890008c1bcc002303db0008c19440023007f046d4003e09be000f826d8003e09ae000f82698003e099e000f82668003e0996000f83988003e10f2000f80038003e09c6000f835d8003e0002000f820a8003e0826000f82088003e082e000f82c68003e0992000f82888003e0012000f80ec8003e0dce000f846e8003e03b6000f84c68003e01c6000f80b98003e059a000f846b8003e08f6000f82738003e093e000f83768003e0b22000f837e8003e0582000f84c88003e08ee000f823a8003e0842000f820e8003e05de000f80058003e05aa000f82268003e138a000f82048003e09d6000f80068003e02c6000f82dd8003e0312000f84738003e0a12000f821a8003e009e000f80dd8003e0dc2000f81e28003e05ca000f829d8003e0c8a000f813e8003e0546000f809d8003e11ca000f83828003e0ea606f28006c137c001b04db0006c001c001b06ed0006c0004001b04150006c104c001b04110006c105c001b058d0006c1324001b04d70006c134c001b04cf0006c1444001b07310006c235c001b02c10006c2644001b02f30006c11ec001b04750006c1cac001b091d0006c1fe4001b04190006c11240fa9000b826f8002e09b6000b80008002e082a000b82098002e0822000b820b8002e0b1a000b82648002e09ae000b82698002e099e000b82888002e0012000b80ea8002e0dd6000b80b98002e03b6000b80ec8002e059a000b83988002e11ae000b823d8002e000e000b82738002e093e000b83768002e1182000b83778002e0582000b82278002e09f6000b8005800360e56000d848e80036086a000d820c82742001707310005c139c001700010005c1054001704130005c1044001704170005c1634001704c90005c134c001704cf0005c1444001702c10005c2644001701630005c1984001702bd0005c11240017000b0006c10d4001b041904e84002e07fa000b83988002e09c6000b84c68002e0dce000b80718002e09a6000b82678002e099a000b820a8002e0826000b82088002e082e000b82c68002e0a0e000b802a8002e07ea000b81e28002e0266000b83218002e0282000b80648002e058e000b85088002e0106000b84d88002e13ca07268004c1cc4001308d70004c105c0013047b0004c0004001304150004c104c001304110004c1634001304c90004c137c001304db0004c135c001304d30004c133c001305110004c001c001304e70004c127c001306ed0004c1644001304cd0004c0b04001308070004c23e4001308e70004c058c001305b90004c16f4001301890004c05c4089d) (ReplayFast.packedGroup 3 0x4170009c1634002704c90009c1444002707310009c21e4002706fd0009c11e4002708250009c19cc002706f50009c27ec002701c90009c075c002704e30009c1b9c002709570009c2294002708dd04814004608f60011820b800460e620011846b80046089e0011800080046082a00118209800460822001182c68004609920011826f8004609b60011826b8004609a600118267800460a22001182668004605820011800780046123a0011828480046009e001181e2800460156001180088004e02a609228008c1054002304130008c1044002304170008c1634002304df0008c136c002304d70008c134c002304cf0008c1334002302c10008c0004002304c90008c14440023047b0008c1cc40023))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x15820a8005608260015820880056082e001582c68005609920015826f8005609b60015826b8005609a600158267800560a22001583988005611ae0015823d80056093e001581028185a002700ab0009c2644002704490009c137c002704db0009c135c002704d30009c133c002704cd0009c132c002700010009c1054002704130009c10440027) (ReplayFast.packedGroup 0 0x560002))))
def a13 : List (Nat × Nat) := [(4,0xdd86ae07002dc146021), (5,0x35704001fc0f907003681700b60518258082021), (6,0x4001fc0f4070036814609b04c0254082021), (7,0x4001fc0da06b82e01460a004f8274132096), (8,0x6ae08003f81f00e006d02e014609904b010406e021), (9,0x1ab81fc0fb06d028c14009d04d024410007f039010406e012), (10,0x35703d81b00d70678324146096)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1780088005e0a7e0017823a8005e05e6001782258005e08ca001782308005e05e2001780b18005e047e0017800b8008605ea0232800bc137c002f04db000bc135c002f04d3000bc133c002f04cd000bc1054002f0413000bc1044002f0417000bc1634002f047b000bc1cc4002f08d7000bc113c002f0001000bc1324002f0511000bc002c002f016f000bc141c002f0055000bc0f14002f0991000bc239c002f0449000bc23e4002f08c1000bc1bbc002f04fb000bc102c002f0009000bc1ba4002f06bb000bc0b04002f0421000bc107c002f04e3000bc005c004302e30010c11f4004307230010c0f0c00430021001ac23a4006b072d001ac004c0381001783988005e11ae001784608005e0dde0017827d8005e09c60017823d8005e082e001782278005e00020017820a8005e0826001782088005e0b1a001782648005e09be0017826d8005e09ae001782698005e099e001782888005e0016001780b78005e099a0017847c8005e00220017837b8005e01c2001784c68005e08ea001781798005e0896001780048005e0dd2001782838005e00aa001781e28005e01560017837e8005e0dc2001784738005e08ca0017822e8005e08ce001781f68005e0816001782758005e0582001780128005e006a001782128005e0c46001783918005e07860017808d8005a006b023f001ac0004006b0415001ac104c006b0411001ac105c006b058d001ac1324006b04cf001ac1444006b0163001ac2644006b0449001ac1084006b041b001ac10bc006b0611001ac1ef4006b015b001ac183c006b06f5001ac17ec006b0265001ac0efc006b071904ed400961322002584738009608920025821080096083600258012800d6001a042e8008c239c002302c10008c264400230a830008c20340023042d00064002e08f6000b820b8002e0e62000b846b8002e089e000b80048002e0002000b820a8002e0826000b82088002e0b1a000b82648002e09be000b826d8002e09ae000b82698002e099e000b82888002e0582000b84c88002e05e6000b823c8002e08ee000b823a8002e00160011821180046084e00118008800d6087600358220800d609ce0035833d800d6093e00358017800d60896003582c1800d60ce6003583fd800d6123a003580b181982005f024d000a40046001600118212800460846001183988004611ae00118460800460dde0011827d8004609be0011826d8004609ae00118004800460dd20011835d8004609a60011826780046099a001181608004613220011820a8004608260011820880046082e001182c6800460a0e0011847c8004611ce0011802a800461506001181e280046077600118055800460022002f84c6800be01c2002f8012800be0c22002f8158800be02b6002f8019800be09ce002f80f0800be13f6002f8375800be0266002e8019c0004006704150019c104c006704110019c105c0067058d0019c1324006704df0019c136c006704d70019c134c006704cf0019c1444006707310019c235c0067047b0019c127c0067016302dd400be09be002f826d800be09ae002f8269800be0dea002f8213800be0846002f8267800be099a002f8265800be0002002f820a800be0826002f8208800be082e002f82c6800be0992002f8288800be0e62002f843c800be08f2002f8375800be0ce6002f8519800be0052002f8373800be1112002f84ab800be114a002f846e81f5a005307310014c24840053066b02734009e0d3606b28012c135c004b04d30012c133c004b04cd0012c1054004b04130012c1044004b04170012c1634004b05070012c0154004b03c50012c02ac004b04270012c108c004b09910012c1cc4004b04790012c0aec004b072d0012c1bac004b06730012c0ff4004b01330012c1acc004b05ef0012c0b5c0d350011800080046082a001182098004608220011820b800460b1a001182648004609be0011826d8004609ae0011826980046099e00118288800460e620011846b8004609c6001181de8004603c207ba8005c137c001704db0005c135c001700090005c1ba4001704d30005c133c001704cd0005c1cc4001708d70005c0b04001709910005c0bcc001704750005c10440017000b0008c0044004b08f90012c239c004b00250013c112c004f0a830013c2034004f042d0006400960012002580058009609be0025826d8009609ae0025826980096099e0025826680096082a002582098009608220025820b800960b1a00258374800960022002582838009600aa002581e18009611f2002583918009608ee0025833d8009608f6002583988009611ae0025822780096000200258264800960a22002581608009605e6002581788009608f20025816780096094e002583bc800960a7e0025801180096093e002580b180096047e0025810280096002a002582de800960b760025811980096046a002583968009605ea0025830c800960342086a8011c137c004704db0011c135c004700090011c1ba4004704d30011c133c004704cd0011c1054004704130011c1044004704170011c1634004705070011c0154004703c50011c046c004709910011c239c004704490011c1cc4004708d70011c2304004706ef0011c13ec004700010011c1324004705110011c139c004703bd0011c005c004702e30011c0084004708e90011c1cb4004701c904fd400860236002180558008602660021825c80086027a002180a38008610260021801282042002f098d000bc137c002f04db000bc135c002f0009000bc1ba4002f04d3000bc133c002f04cd000bc1054002f0413000bc1044002f0417000bc1634002f0507000bc0154002f03c5000bc02ac002f0991000bc239c002f0449000bc23e4002f03ed000bc1cc4002f08d7000bc2304002f06ef000bc13ec002f040b000bc1aec002f04cb000bc0b04002f0421000bc106c002f042f000bc0034002f0013000bc24bc002f05ef000bc1bac002f02d7000bc0f74002f0133000bc12e4002f07d3000bc04f4002f002f000bc1abc136d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x4170005c113c001704df0005c136c001704d70005c0024001706e90005c1aec001704d30005c133c001704cd0005c132c001700010005c1054001704130005c10440017058d0005c1324001705110005c21e4001706fd0005c0b04001709910005c0bcc001704750005c10740017041b0005c002c002302b70008c05bc002304610008c141c002308f90008c239c002300550008c1124002306e10008c0f14002300ab0008c00440027044b0009c1bdc002700170009c139c002703bd0009c0314002700c70009c28f40027098d0009c0384002706f30009c0084002700250009c004c004705ef0011c008c006b092f001ac0acc006b0161001ac1bac006b06e7001ac218c006b0753001ac027c1039002384c88008e0892002382108008e0836002382dc8008e03c2002380f38008e085e002380cb81562004307310010c005c004304e70010c031c0043047b0010c105c004308d70010c113c004300010010c1054004304130010c10440043058d0010c1324004304df0010c136c004304d70010c134c004304cf0010c14440043000b0010c05bc004304cd0010c23e4004300110010c1bdc004305070010c0154004309910010c109c0043047d0010c008c07850017820a8005e08f20017823d8005e082e001783988005e11ae001782278005e0002001782098005e0822001782c68005e09920017826f8005e09b60017826b8005e09a6001782678005e0a22001780058005e02de001782668005e11f2) (ReplayFast.packedGroup 1 0x17047b0005c1cc4001708d70005c2304001706ef0005c13ec0017040b0005c13ac0017))))
def a14 : List (Nat × Nat) := [(5,0x6ec35704001fc0e006d028c082021), (19,0x7140f405e02e016c09403e01e00ec06e01a), (20,0xf1057828c13e091), (23,0x35703d81ae0cf064828c132096), (25,0x1ab819e0a3050026812c091)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2382698008e099e002382888008e0e7a002383758008e0dfa0023823a8008e0dc2002380b18008e0e6a002384328008e0dce002384548008e0dd2002381f68008e099a002382658008e10f2002381798008e05e20023823c8008e059e002382538008e047e002383bc8008e0a7e002381198008e046a0023817a8008e11ba002380158008e04da002381df8008e0046002580aa800960de600258431800960f1a0025804f82072004705d30011c17540047015b0011c1bd4004706010011c276c004709f303974005609be0015826d8005600020015820a8005608260015820880056082e001582c68005609920015826b8005609a600158267800560a220015839e800560dd6001580b1800560e6a00158373800560e620015846b8005608f60015845480056089e001582668005609960015843c8005605e60015823c800560066001582de8005603a6001582718005611ba0015801080056094e0015811f80056040a0015800a8008e0a7e002381068008e041e0023811a8008e0ba60023814b8008e02b6002380c882762004300010010c1054004304130010c1044004304170010c1634004304c90010c137c004304db0010c135c004304d30010c133c004305110010c058c004308650010c1b9c004306e90010c0fb4004307310010c235c004309910010c0bcc004302f10010c11d40043044b0010c1b94004306dd0010c08ec0043015d0010c2294004309250010c24d40043015902e94005600020015820a8005608260015820880056082e001582c68005609920015826f8005609b60015826b8005609a600158267800560a22001580b1800560e620015846b8005608f60015845480056089e0015823c80056094e0015811f80056040a0015800a800860a7e0021814c808d2002f0011000bc0004002f0731000bc235c002f0417000bc11ec002f04df000bc136c002f04d7000bc134c002f04cf000bc002c002f08a9000bc113c002f0415000bc104c002f0411000bc1634002f04c9000bc1444002f02c1000bc2644002f02f3000bc11d4002f016f000bc005c004301630010c1984004304190010c2a0c0043044b0010c054c0043024d02ec4005e0e620017846b8005e0016001785028005e08f60017820b8005e089e001780008005e082a001782098005e0822001782c68005e09920017826f8005e09b60017826b8005e09a6001782678005e0a22001780b78005e00220017839a8005e0dce001784608005e0dde0017827d8005e0816001782758005e0012001783748005e0d76001782668005e09960017843c8005e0dfa001781608005e05e60017823a8005e0daa0017848e8005e00ae001784378005e0e7a001783708005e0786001783758005e092e001781ee8005e07fa0017800b8008609c6002180158008600420023821f8008e13ba002382a28008e049a002384eb8008e08960023805d8008e12de002382ff81c02004307310010c138c004308f70010c0004004304150010c104c004304110010c105c0043058d0010c1324004304df0010c136c004304d70010c134c004304cf0010c14440043016f0010c1cd4004308650010c1b9c004306e90010c0fb4004308d70010c1bcc004308630010c20d4004308270010c13cc0043009f0010c09b400430a0d0010c025c0043024d0010c0b9400290017826f8005e09b6001780008005e082a001782098005e08220017820b8005e0b1a001782648005e09ae001782698005e099e001782888005e123a0017839e8005e0dd6001783988005e0dfa0017823a8005e099a001782658005e0daa0017802b8005e0dc2001784c88005e08920017800c8005e0e6a001784328005e0dce0017846b8005e08f6001784548005e0582001781758005e05e60017823c8005e08ee001780e98005e0876001784848005e1002001782a28005e0af20017805d8005e092a001784eb8005e103e001781df8005e0b7e001782bd8005e0dea001784448005e0aa2001781748005e056207d68008c0004002307310008c235c002304170008c11ec002304df0008c136c002304d70008c134c002304cf0008c002c002308a90008c113c002304150008c104c002304110008c1634002304c90008c1444002302c10008c2644002302f30008c139c002304450008c074c00230011000bc10ec002f016f000bc07fc002f0493000bc16f4002f0013000bc2474002f061d000bc2004002f0681000bc06a40b6d001380e98004e1322001382228004e082a001383328004e02d2001382478004e0d0200138346819da0023000b0008c0004002304150008c104c002304110008c105c0023058d0008c1324002304df0008c136c002304d70008c134c002304cf0008c1444002307310008c139c002301d30008c0304002300bf0008c0314002309910008c1114002306f10008c11ec002308d70008c2304002306ef0008c13ec0023040b0008c13ac0023044f0008c0024002306bb0008c1334002306fd0008c0b04002304750008c141c002308f90008c239c002300550008c1cf4002306e10008c2904002300110009c10e4002701b300ff4004600020011820a8004608260011820880046082e001182c68004609920011826f8004609b60011826b8004609a600118267800460a22001180e9800460e620011846b8004608f600118454800460dd20011820f80046083a001180088004e0b7a001382dc8004e056e001382338004e0576001382df8004e05d2001383598004e014e0013840e8004e10c6001380d681792002304df0008c136c002304d70008c1ba4002303dd0008c0004002307310008c235c002304170008c11ec002304d30008c133c002308a90008c0fb4002304cd0008c132c002304150008c104c002304110008c1634002304c90008c1444002308790008c0acc002301610008c1b9c002308630008c00ac002306530008c027c002300a50008c2074002300970008c0adc0023001d0008c0b94002304930008c13d4002306cd0008c0aec0023006f0008c0ba40ae5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x8d70005c2304001706ef0005c13ec0017040b0005c13ac001700090005c1aec001704df0005c136c001704d70005c134c001704cf0005c1334001704cb0005c0004001704150005c104c001704110005c105c0017058d0005c1324001705110005c21e4001702c10005c0bcc001704750005c002c00230011000ac1cd4002b06e7000ac005c002b0507000ac23e4002b08e7000ac0154002b0163000ac1cf4002b06eb000ac0054004300230010c112c004300210012c08ec004b015d0012c2374004b066902714008e08f60023820b8008e0e620023846b8008e089e0023800a8008e08ca0023815b8008e09be0023826d8008e00020023820a8008e0826002382088008e0b1a002382648008e09ae) (ReplayFast.packedGroup 2 0x4600020011820a8004608260011820880046082e001182c68004609920011826f8004609b60011826b8004609a600118267800460a22001180b1800460e620011846b8004605e60011823a8004608960011811d8004602ba0011849a800460ba6001180ac815da0017047b0005c1cc40017))))
def a15 : List (Nat × Nat) := [(5,0x3761ab82000e006d028c082021), (8,0x357033c1900a30500274130091), (9,0x10007f83781b40c1058828c13e09b04c825812208f)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2a7001ac0bbc006b06e9001ac134c006b04cf001ac1334006b04cb001ac0004006b0415001ac104c006b0411001ac105c006b058d001ac1324006b0511001ac1cc4006b08d7001ac234c006b0983001ac0094006b06d5001ac1eec006b08f3001ac06c4006b02b7001ac1bcc006b0a5b001ac233407950025800080096082a002582098009608220025820b800960b1a00258264800960a2200258266800960582002584c88009600a600258026800960a0e002582848009602de00258340800960d6e0025815780096051e002582bd8009605620646800ac137c002b04db000ac135c002b06e7000ac1ba4002b04d3000ac1cc4002b0879000ac1bf4002b0653000ac1f64002b0863000ac26740de9000b826f8002e09b6000b826b8002e0012000b83748002e0d76000b82698002e099e000b82668002e0996000b83988002e10f2000b84c88002e12aa000b820a8002e0826000b82088002e082e000b82c68002e00160015817780056002a00258273800960de20025806280096017e002581558009603d6002580f8800960542002581538009603ea002584a9800960dae0025824c800960e02002583738009610c6002583798009611ba00258329800960226002580938009600460025802b8009600aa0025846980096009e0025836a800960a0e00258002800960a120025853580f2a004703c50011c210c077d001784c88005e088a001783988005e05e60017823a8005e0822001784008005e1102044a800ac002c002b02ef000ac137c002b04db000ac135c002b0009000ac1ba4002b03ed000ac11ec002b0731000ac235c002b08c1000ac1bbc002b04fb000ac102c002b04eb000ac105c002b044f000ac134c002b04cf000ac1334002b04cb000ac0004002b0415000ac104c002b0411000ac1634002b04c9000ac1444002b02c1000ac2644002b02f3000ac11e4002b0477000ac11d4002b0015000bc05bc002f00170011c008c004b06d50012c2474004b00570012c1124004b07470012c1064004b03c30012c0f14004b067b0012c046c004b00ab0012c00bc004b044b0012c1b94004b025f0012c1fec004b061f0012c1854004b06eb0012c19cc004b02bb0012c0874004b03fd0012c04cc004b05f30012c1acc004b02e30012c04ac0d390023823d8008e082e002383988008e11ae002382278008e00020023820a8008e0826002382088008e0b1a002382648008e09be0023826d8008e09ae002382698008e099e002382888008e02de0023824f8008e02c6002380198008e0cc2002382de8008e030e002383a38008e03d60023830c8008e0cd6060c8010c137c004304db0010c135c004304d30010c133c004304cd0010c132c004300010010c1054004304130010c1044004304170010c1634004304c90010c1444004307310010c235c004302c10010c2644004302f30010c11d4004302c70010c0064004306d50010c058c004307e50010c18a400430a3f0010c1b740895001780048005e08f6001783988005e11ae001784608005e0dde0017827d8005e0816001782758005e00160017800a8005e09be0017826d8005e09ae001782698005e099e001782668005e0996001780008005e082a001782098005e08220017820b8005e0b1a001782648005e0a220017839a8005e002e0021816380086003200218499800860fca06d4800bc137c002f04db000bc135c002f04d3000bc133c002f04cd000bc132c002f0731000bc21e4002f0991000bc002c002f02a1000bc138c002f06bb000bc0004002f0415000bc104c002f0411000bc105c002f058d000bc1324002f0511000bc1cd4002f06e7000bc2374002f0009000bc2194002f029d000bc256c002f047b000bc235c002f08c1000bc1bbc002f04fb000bc102c002f04eb000bc0054002f02ef000bc1ba4002f03ed000bc1bf4002f02c1000bc240c002f06f5000bc005c004301630010c24740043073d0010c1bac004303fd0010c1a8c004307cf0010c033c0043006f0010c01c4004307c303294005e08f60017820b8005e0e620017846b8005e089e001780008005e082a001782098005e0822001782c68005e09920017826f8005e09b60017826b8005e09a6001782678005e0a22001780b78005e093e001784c88005e05e60017823a8005e0cc2001782de8005e0526001780178005e0896001780af8150a002b0731000ac235c002b0417000ac11ec002b0001000ac1054002b0413000ac1044002b058d000ac1324002b04df000ac136c002b04d7000ac134c002b04cf000ac1444002b049f000ac0bbc002b06e9000ac0fb4002b044f000ac1334002b06fd000ac0b04002b02f3000ac0bc4002b0479000ac11d4002b0507000ac23e4002b08e7000ac0154002b0163000ac1b84002b0011000ac0b3c002b04a7000ac08fc002b0205000ac1de4002b053f000ac08d4002b0233000ac0b84002b02f5000ac005c002b015b000ac1bd4002b00150010c1754004302c70010c09cc004300210011c0efc004707350011c219413b50015826b8005609a60015837a800560e62001581788005605e60015817a800560dd2001584c880056055e001580aa800560de60015851f8005600420015814e80056002a03be8010c100c004304970010c0bbc004303ed0010c2644004303c50010c2634004300ab0010c1f44004309db0010c046c004304f30010c0a8c0e510017811f8005e00020017820a8005e0826001782088005e082e001782c68005e09920017826b8005e09a6001782678005e0a22001780b18005e05de001783748005e07da0017823c8005e08ee001782ac8005e0ba6001781398005e055e001780aa8005e077e001783798005e002a001781e28005e0c16001780558005e034e001784ed81bd2002b02ef000ac135c002b06e9000ac0004002b0415000ac104c002b0411000ac105c002b058d000ac1324002b04d3000ac133c002b0511000ac2644002b029b000ac1cd4002b073d000ac0f0c002b06e7000ac2194002b06eb000ac04041119) (ReplayFast.packedGroup 3 0x1c3001cc061c00730283001cc142400730733001cc0134007308f1036a400de001600378160800de13220037826f800de09b600378376800de088a003780fe800de058e0037826b800de09a600378267800de099a00378265800de0e620037843c800de09ca0037835d800de0dce0037846e800de0542003784c6800de12aa00378155800de12a600378153800de05de00378274800de11ae00378460800de0dde0037827d800de08160037823d800de082e00378227800de001200378374800de002a0037809d800de00ee0037801a800de0786003781e2800de023606b4801ac0b1c006b04df001ac136c006b04d7001ac1b9c006b0991001ac0a84006b098d001ac2554006b02ab001ac254c006b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4d7001bc1b9c006f0991001bc002c006f06ed001bc0a84006f0445001bc1cc4006f04e9001bc0024006f06e9001bc134c006f04cf001bc1334006f04cb001bc0004006f0415001bc104c006f0411001bc105c006f058d001bc1324006f0511001bc235c006f0421001bc107c006f0037001cc02b4007300b9001cc1bac007303c5001cc27ec0073) (ReplayFast.packedGroup 0 0x6f04df001bc136c006f))))
def a16 : List (Nat × Nat) := [(5,0x1bb0d5c0e006d028c082021), (10,0x6ae09703041700b6057028c0e406e01f00c002400e), (11,0xf806a03041460a004e826412c091), (16,0x1ab819e0a304c8104062021), (17,0xfe078038015c0a805181e40c003e01b80bc05200e), (18,0x2e804402020d7060828c0c2050018008402200e), (26,0x6ae08804041c00d7067830417c0b605882b814606102780f804200e), (27,0xdd86ae08083801b40be05c02b8146021)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x231001bc08a4006f0223001bc09b4006f0509001bc1b54006f0861001bc16bc006f073d001bc0044006f01b1001bc1bac006f05dd001bc1bd4006f00ad001bc0abc111d002f8011800be1322002f826f800be09b6002f8005800be0dda002f8222800be0e62002f846b800be082e002f823d800be0002002f820a800be0826002f8208800be0b1a002f8264800be09ae002f8269800be099e002f8288800be09d2002f824f800be09ca002f8460800be0dde002f827d800be0816002f8275800be0012002f8374800be0d76002f8266800be0996002f843c800be0dfa002f8160800be08ea002f8370800be006e002f8373800be11ba002f8015800be005e003d80e9800f61482003d80fc800f60d52003d81ee800f6015a003d8164800f60872003d8163800f610c6003d8329800f6013e003d8463800f60132003d8172800f6056e003d82e1800f6046205bc8017c1cc4005f06fd0017c11d4005f06e10017c1394005f047b0017c102c005f04eb0017c137c005f04db0017c135c005f06e70017c00ac005f04d30017c133c005f04cd0017c132c005f08790017c2374005f09910017c1bb4005f04450017c13a4005f04170017c235c005f044f0017c1ba4005f00010017c1054005f04130017c1044005f058d0017c1324005f05110017c11dc005f098d0017c0f14005f00b90017c00f4005f067b0017c0f0c005f003b0017c0fcc005f011b0017c265c005f06f50017c00bc007f01f7001fc1aa4007f0439001fc0724007f06f3001fc218c007f06eb001fc0204007f0653001fc027c118d002f826f800be09b6002f826b800be09a6002f84cb800be0dea002f8373800be0dd2002f805c800be099e002f8266800be0996002f8398800be10f2002f837e800be058e002f80db800be036a002f83ec800be0daa002f8379800be10c6002f803e800be013e002f84b5800be12c6002f845f800be0672002f81db800be056e002e801ec137c007b04db001ec135c007b06e7001ec1ba4007b00b9001ec134c007b04cf001ec1334007b04cb001ec1cc4007b0879001ec1394007b08dd001ec2644007b06ed001ec1114007b040b001ec0004007b0415001ec104c007b0411001ec105c007b058d001ec1324007b0511001ec235c007b02f3001ec11e4007b0475001ec11f4007b043d001ec07e4007b01f7001ec0724007b02c7001ec1bac007b0673001ec0054007b0133001ec160c007b013b001ec112c007b049b001ec0b940c45003b81df800ee09be003b826d800ee09ae003b8373800ee0dd2003b805c800ee0e62003b837e800ee08ea003b8370800ee092e003b823d800ee0786003b81f9800ee0f6e003b809d800ee027a003b8534800ee0872003b8380800ee058e0014801bc2644006f04df001bc136c006f06ed001bc1114006f0731001bc235c006f0417001bc11ec006f0001001bc1054006f0413001bc1044006f058d001bc1324006f04d7001bc134c006f04cf001bc1444006f04e9001bc127c006f04e5001bc113c006f04cd001bc132c006f02c1001bc0bcc006f0479001bc11dc006f0475001bc107c006f041d001bc0b14006f0735001bc0744006f0575001bc0594006f07a1001bc07e4006f05bd001bc2184006f0563001bc06b4006f01a9001bc0694006f0425001bc109c006f043d001bc10ec006f0465001bc088c006f06d5001bc16a4006f05af001bc28cc006f0507001bc0114006f05dd001bc19cc006f0509001bc1da40895002383988008e11ae0023820b8008e08f6002380008008e082a002382098008e0822002382c68008e09920023826f8008e09b60023826b8008e09a6002382678008e0a22002380058008e09d20023824f8008e0dda002382728008e089e002380048008e0dd2002382668008e0996002381608008e13220023823b8008e08ea0023820f8008e083a002381558008e0542002381538008e004600378162800de03a2003780b2800de11fa003782ae800de0b7a00378430800de0ac600378379800de0b5e0037835e800de058e003780d6800de0efe003780b7800de08ca00378111800de0daa003782d4800de0a0e003782ee800de00a600378372800de0786003781e2800de077e003783ce800de024a06a08011c11dc004709910011c137c004704db0011c002c004706ed0011c0a84004700090011c0a9c0047067b0011c0aac004704450011c1cc4004704e50011c13a40047047b0011c105c004708d70011c113c004704d70011c1ba4004706bb0011c134c004704cf0011c1334004704cb0011c0004004704150011c104c004704110011c1634004704c90011c1444004708790011c0bcc004702f10011c11e4004704750011c107c0047041b0011c1b9c0047060b0011c23740047003b0011c00dc004702cd0011c0724004701e50011c1bac004707010011c1bcc004706bd0011c008c007b0039001ec05bc007b002f001ec112c007b06e5001ec1df4007b06f5001ec0204124900398398800e611ae0039820b800e608f600398000800e6082a00398209800e60822003982c6800e609920039826f800e609b60039826b800e609a600398267800e60a220039824f800e6089e00398266800e6099600398160800e608f200398283800e60072003d8029800f60cda003d836a800f60022003d80b1800f6094e003d811f800f6040a003d829f808d20047002301e1400ee08f2003b84c8800ee0542003b8155800ee08ee003b8305800ee09be003b826d800ee09ae003b8373800ee054e003b8269800ee084a003b821d800ee0872003b8379800ee0072003b81e1800ee078a003b805c8008a007304df001cc136c007304d7001cc134c007304cf001cc133400730415001cc104c00730411001cc105c0073058d001cc141c00730731001cc235c0073047b001cc0004007304c9001cc14440073049f001cc113c007304cb001cc0b0400730991001cc11e400730049001cc014c00730509001cc1b5400730011001cc058c00730a83001cc08fc00730205001cc14fc0469) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xf001fc1424007f0677001fc0134007f0033036a400f609be003d826d800f609ae003d8269800f6099e003d8266800f60996003d820a800f60826003d8208800f6082e003d82c6800f608f2003d823b800f60a0e003d801c800f600a6003d8305800f6036e06d4801bc2644006f04df001bc136c006f06ed001bc1114006f0731001bc1394006f04e9001bc11ec006f0417001bc235c006f044f001bc135c006f04d3001bc133c006f04cd001bc132c006f0001001bc1054006f0413001bc1044006f058d001bc1324006f0511001bc0b04006f0477001bc11d4006f01d3001bc07e4006f06a9001bc10f4006f043b001bc10e4006f02c7001bc141c006f0039001bc1bcc006f0049001bc014c006f) (ReplayFast.packedGroup 2 0x1fc137c007f04db001fc1bb4007f0731001fc13a4007f047b001fc105c007f08d7001fc113c007f04d7001fc134c007f04cf001fc1334007f04cb001fc0004007f0415001fc104c007f0411001fc1634007f04c9001fc1444007f02c1001fc05bc007f043b001fc1a24007f))))
def a17 : List (Nat × Nat) := [(17,0x1bb0d5c1010700368146021), (23,0x1bb0d5c0e006d028c0c0021), (27,0x1ab82000ff06d028c0c204001b80bc04200e), (28,0x35703b81b40cf05182600c2021), (29,0x1ab81f00f0070030416c0ae05181fc0e406e030017802400e), (30,0x1ab81fc0da06783041620ae05182600c2021), (31,0x6ae08003f81b40a304c8184080021)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5f84cb8017e014a005f844480282008706bb0021c137c008704db0021c135c008704d30021c133c008704cd0021c132c008707310021c21e4008704e50021c1ce4008708f70021c235c008704170021c11ec008700010021c1054008704130021c10440087058d0021c1324008705110021c13a40087049f0021c1bf4008704750021c00240087000b0021c0b54008709c50021c1024008700410021c1b84008704970021c13ac0087044d0021c1ba4008702c10021c2644008702f30021c11e4008704770021c010c00bf0509002fc1c5c00bf0045002fc0ce400bf043b002fc018c00bf03c5002fc19f400bf098d002fc047c00bf0065002fc0b3400bf01c9002fc074400bf06eb002fc1b9c00bf0957002fc0f7400bf0995002fc005400bf013b002fc01dc00bf009f002fc1e2400bf06b5002fc191c00bf02e9002fc04c400bf02ef002fc0abc00bf09ed002fc13c400bf0501002fc019c00bf044b002fc017c00d306230034c025c00d303f301e14019e1322006782168019e08fa006781e18019e0d0e006781f98019e056e00948032c1cc400cb04e50032c264400cb00010032c105400cb04130032c104400cb04170032c163400cb04c90032c137c00cb04db0032c135c00cb04d30032c133c00cb05110032c018c00cb098d0032c0f1400cb04e90032c111400cb08d70032c11ec00cb083d0032c07e400cb054d0032c255c00cb02a7001d4018e088a006381508018e03a601f88030c264400c303c50030c263400c3011f0030c1e2400c306b50030c0ba400c302ef02f74010e09be0043826d8010e09ae004382698010e099e004382668010e0996004383988010e10f2004382728010e0e720043846b8010e082e0043823d8010e00020043820a8010e0826004382088010e0b1a004382648010e0a22004382748010e093e004384c88010e088a0043837e8010e08ea004383708010e092e004382048010e09d6004382268010e0dd20043812c8010e0c3e0043825b8010e084a004383378010e0a0e004382dd8010e0926004381f88010e003e004380b28010e059a004380e98010e0392004383738010e078a004380718010e0dd6004384ca8010e023e004381ee8010e002a0043804f80252008304df0020c136c008304d70020c134c008304cf0020c1334008304cb0020c0004008304150020c104c008304110020c105c0083058d0020c1324008305110020c0b04008309910020c00bc008306ed0020c1114008300410021c1b54008700530021c0134008705070021c1424008704190021c062400870259030f4010609be0041826d8010609ae0041826980106099e00418266801060996004183988010610f2004180178010609ca00418376801060046004183738010611ba004184c880106088a0041846b80106082e0041823d8010600020041820a80106082600418208801060b1a00418264801060a220041827480106093e00418226801060582004181798010608f20041823b8010608ea004180b180106006e0041828480106009200418283801060876004184ae801060de6004180208010e0576004380c58010e08e2004383758010e0802004380218018603a60061802e8018603ee006183148018605560061822580186096a006183058018604760234802ec135c00bb06e7002ec1ba400bb06eb002ec02b400bb02c7002ec06c414510043826b8010e0dce004383748010e0dd6004380568010e0dda0043821d8010e0ffa004380fe8010e058e0a288020c137c008304db0020c135c008306e90020c134c0083095d0020c1bcc008303ef0020c218c0083043b0020c0004008304150020c104c008304110020c105c0083058d0020c1324008304cf0020c1444008301630020c1334008304cb0020c1cc4008308790020c1b9c008308dd0020c235c0083047b0020c127c008302f30020c11d4008309150020c00cc008302cd0020c074c008301c90020c0adc008300e30020c1bac008303dd0020c02640083009f0020c00540083063b0020c0b1c008308890020c18a4008305410225400de09be0037826d800de0dda00378398800de09d200378226800de00020037820a800de082600378208800de082e003782c6800de09920037826b800de09a600378267800de0a22003784c8800de03120037812c800de00660037825b81242005f04cd0017c132c005f00010017c1054005f04130017c1044005f04170017c1634005f04c90017c1444005f09910017c015c005f00550017c013c005f06d50017c141c005f05090017c1124005f01890017c0964005f041903c74008e099a002382658008e00020023820a8008e0826002382088008e082e002382c68008e0992002382888008e083e0023820e8008e03a200238011800be0daa002f80b0800be035a05e48011c0004004704150011c104c004704110011c105c0047058d0011c1324004705110011c0744004704cd0011c1cc40047047b0011c015c0047004d0011c13a4004705090011c05941041000b826f8002e09b6000b826b8002e0012000b83748002e0d76000b82698002e099e000b82668002e0996000b80008002e082a000b82098002e0822000b820b8002e0b1a000b82648002e0a22000b83988002e083e000b820e8002e0016002382748008e0dda00238011800be005e0037801b801060e6a004180e880106007e004182ae801060a0e004180d68010600a606d4801bc2644006f04df001bc136c006f06ed001bc1114006f0731001bc1394006f04e9001bc135c006f04d3001bc133c006f04cd001bc132c006f0001001bc1054006f0413001bc1044006f0417001bc1634006f04c9001bc1444006f08d7001bc21e4006f02c1001bc11e4006f0477001bc1b9c006f08dd001bc00dc008300e30020c00fc008305070020c00e40083003d0020c014c008302310020c182c008301f70020c1aa4008306d50020c245c008309970020c10e4008302cd0020c0724008302b10020c1bd4008308890020c1bcc008306eb0020c0ffc1125) (ReplayFast.packedGroup 3 0x4d30021c133c008705110021c1334008702c10021c2644008709550021c107c0087041d0021c13a4008704e50021c010c00bf02bb002fc062400bf018b002fc11b400bf0473002fc142400bf06eb002fc167400bf0045002fc100400bf03c3002fc0ce400bf043b002fc018c00bf03c5002fc263400bf00b1002fc017c00cb075d0032c074400cb055d0032c23f400cb03bf0032c254c00cb02c70032c1bcc00cb010105384017e09be005f826d8017e09ae005f83748017e0dd6005f80588017e07ba005f82698017e099e005f82668017e0996005f83988017e10f2005f839c8017e0dfa005f823a8017e0dc2005f824b8017e08f6005f82758017e0dce005f84ab8017e132a005f801d8017e002a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x43820b8010e0b1a004382648010e0a22004381608010e0daa004380218017e0e56005f848e8017e0832005f80c48017e04b2061e8021c1aec008700090021c002c008707310021c0b54008709c50021c1024008700410021c137c008704db0021c135c008706e90021c0004008704150021c104c008704110021c105c0087058d0021c13240087) (ReplayFast.packedGroup 1 0x4384c88010e088a004380058010e09be0043826d8010e09ae004382698010e099e004382668010e0996004380008010e082a004382098010e0822))))
def a18 : List (Nat × Nat) := [(5,0xdd86ae0700368146021), (17,0x17401b60c1057828c0c2021), (23,0xba00db0518184082021), (27,0x357036c16c0a30500274122040), (32,0x357036c16c0a30390184042012), (33,0x1bb0d5c0e0060828c120021), (46,0x19701820ba05b02c415c09101e00a403400e), (48,0x2fc0fe07a03801b80bc05181b80c005702780f806e02f), (49,0x3fc1fa0c105c028013e040)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6eb002fc204c09d100598021801660e62005980058016605aa005984e28016608120059823d801660dfa0059823a801660d76005980048016600820059837080166092e005982768016609be0059826d8016609ae005983748016600020059820a8016608260059820880166082e005982c68016609920059826980166099e005982888016611ae0059816080166132200598175801660876005984ae801660de60059802c8017e09d2005f82728017e00c6005f84c68017e078a005f84ac8017e00be00738177801ce0556007382aa801ce077e00738033801ce00e2007383dd801ce056e08cc8033c040400cf098d0033c000400cf04150033c104c00cf04110033c105c00cf058d0033c132400cf04d30033c133c00cf05110033c0b3400cf01c90033c074400cf0a710033c02240dcd005f84c88017e0002005f820a8017e0826005f82088017e082e005f82c68017e0992005f826f8017e09b6005f826b8017e09a6005f82678017e0a22005f821d8017e00c6005f84ac8017e0e62005f82728017e131a005f84ae8017e0de6005f82228017e099a005f82658017e10f2005f83448017e03f2005f852e8017e059a005f80e88017e058e005f80d88017e036e005f83738017e077e005f846e8017e14b60a76802cc137c00b304db002cc135c00b30009002cc1ba400b304d3002cc010c00b3095d002cc1bcc00b303ef002cc1cc400b306fd002cc11d400b306bb002cc002c00b302d5002cc271400b30409002cc010400b306e1002cc11ec00b304eb002cc113400b30001002cc105400b30413002cc104400b30417002cc163400b304c9002cc133c00b30511002cc235c00b302c1002cc264400b302f3002cc11dc00b300c5002cc02fc00b300c7002cc019c00b3018b002cc11b400b30473002cc1bac00b30069002cc167400b302e3002cc126400b30679002cc017c00b3011d002cc0ef400b30163002cc016400e7059b0039c0b7c00e70073003ac079c00eb0629003ac189408950073826f801ce09b60073826b801ce09a6007384ae801ce0de60073821d801ce0e620073837e801ce08ea00738370801ce00020073820a801ce082600738208801ce082e007382c6801ce099200738267801ce0a2200738032801ce00e20073842f801ce078a00738373801ce0dea0073836f81e9200b30991002cc11e400b30477002cc0aac00b301eb002cc0a8400b301f5002cc0efc00b307a1002cc0f1400b30551002cc016400dd0067826f8019e09b60067826b8019e09a6006784ae8019e0de6006784c88019e088a006782048019e08f6006783988019e0dfa0067823a8019e0dc20067824b8019e09da006782758019e089a006783748019e00020067820a8019e0826006782088019e082e006782c68019e0992006782678019e0a220067846b8019e05d6006781798019e08ee00678033801ce085a00738034801ce08d60073812b801ce08d200738497801ce089600738375801ce00e6007581e2801d60cfa0075808f801d600ea00778155801de03d6007780fa801de0aaa007781df801de0f4200778038801de122a007781598210a00eb04d3003ac257400eb06f3003ac10ec00eb06e9003ac000400eb0415003ac104c00eb0411003ac105c00eb058d003ac132400eb04cf003ac144400eb0623003ac126400eb0075003bc074400ef06e7003bc218c00ef06df0037401d60876007584c8801d6088a00758332801d610be0a328039c10ec00e709910039c111400e702a10039c074c00e706650039c217c1465006984c8801a6088a00698034801ce078a00738150801ce04fe05ee8034c135c00d306e90034c134c00d306f30034c0fbc00d3047b0034c102400d304eb0034c000400d304150034c104c00d304110034c105c00d3058d0034c132400d304cf0034c144400d309910034c047c00d300690039c1b1c00e706eb0039c0f7400e700710039c1b9c00e708630039c1b7c00e706b10039c01bc00e702e90039c167409310071820f801c6083a007180b0801c6035a05e48037c0f7400df03ef0037c11e400df04770037c1ac400df00970037c04c400df009d0037c04a400df04f10037c232c0a010069826b801a60dd200698269801a60de6006981f7801a6132200698222801a600020069820a801a6082600698208801a6082e006982c6801a6099200698267801a60a22006980f5801a60392006980e8801a60bde00698375801a60dce00698431801a605d2006981ee801a60dbe06b08033c137c00cf04db0033c135c00cf06e90033c134c00cf095d0033c1bcc00cf03ef0033c10ec00cf09910033c111400cf04090033c11ec00cf07310033c1bf400cf04750033c1b8400cf04970033c13b400cf04eb0033c113400cf00010033c105400cf04130033c104400cf04170033c163400cf04c90033c133c00cf05110033c235c00cf02f30033c11dc00cf04210033c106c00cf00930033c10bc00cf04990033c19e400cf02e30033c047400cf005f0033c0ef400cf049f0033c058c00cf00330033c245400cf02b70033c074c00cf01c90033c079c00cf01d10033c0f1400cf06eb0033c18a400cf06e70033c218c00cf03dd0033c112c00cf06df0033c151c00cf021303534017e09be005f826d8017e09ae005f83748017e0002005f820a8017e0826005f82088017e082e005f82c68017e0992005f82698017e099e005f82888017e00ce005f80e98017e0392005f80e88017e078a005f83758017e12ae005f81ee8017a00cf04df0033c136c00cf04d70033c1ba400cf00010033c105400cf04130033c104400cf04170033c163400cf04c90033c134c00cf04cf0033c144400cf09910033c1b1c00cf06eb0033c0f7400cf00650033c0f1400cf005f0033c0b8400cf09570033c05840ea90065826f8019609b60065826b8019609a600658267801960e620065846b801960002006584c88019608f60065820b801961152006581508019604fe05be802fc047400bf08e3002fc191400bf07cd002fc051c0cb9) (ReplayFast.packedGroup 3 0x49f002ec058c00bb0033002ec237400bb0509002ec1bcc00bb0931002ec0aec00bb0401002ec018400bb005d0033c109c03ed005f800f8017e0812005f823d8017e0e62005f837e8017e08ea005f83708017e092e005f82768017e09be005f826d8017e09ae005f82698017e1322005f81758017e05de005f81558017e0542005f81538017e0aaa005f81df8017e11e6005f81e28017e01e6005f808e8017e0e2a005f83798017e0202005f82f48017e0252005f802f8019e03d6006780338139200bf0001002fc105400bf0413002fc104400bf0417002fc163400bf04c9002fc137c00bf04db002fc135c00bf04d3002fc133c00bf0511002fc1cc400bf08d7002fc264400bf06c7002fc1eec00bf))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x511002ec074c00bb03c5002ec047c00bb02cd002ec072400bb06eb002ec0f7400bb0095002ec04f400bb047b002ec102400bb04eb002ec1cc400bb06fd002ec11d400bb06e1002ec074400bb06e7002ec1b7c00bb044d002ec19bc00bb005f002ec264400bb0445002ec132c00bb08d7002ec21e400bb04e9002ec139400bb0037002ec22ec00bb) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x4db000fc135c003f06e9000fc134c003f04cf000fc1334003f0415000fc104c003f0411000fc105c003f058d000fc141c003f03f1000fc007c00bb0001002ec132400bb) (ReplayFast.packedGroup 0 0xfc137c003f))))))
def a19 : List (Nat × Nat) := [(15,0xd5c0e006d830417e0b60518280130091030015c080012), (44,0x1bb0d5c0e0060828c132021), (50,0x1ab81fe0f606d830417c0a3), (52,0x71732e03d01c00dc06d830416c0a8051824410006002b810407c030), (55,0x1d58e2e0b605182000fe07903b01b807c03b01b80c0052026), (56,0x1820be057828c13e091)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5d822680176099a005d8160801761322005d81798017608ee005d823a801760042005d802e8017e0846005f82148017e0856005f81658017e088e005f82218017e0892005f837a8017e0a12005f80348017e0896005f83728017e096a005f81098017e0476005f811a8017e05c2005f803a8017e077e005f802f801ce01da00738064801ce00e60077808a801de07860077807f818da00bf005f0397401d60e6200758273801d604da007580148186200bf02ef002fc11dc00bf0413002fc113400bf04b5002fc084c00bf0163002fc08ec00bf0235002fc264400bf0475002fc1c6400bf027f002fc0a6400bf09ed002fc17e400bf0199002fc121c0b59005d83988017611ae005d8273801760002005d820a801760826005d820880176082e005d82c6801760992005d826f8017609b6005d826b8017609a6005d8267801760a22005d80b18017600ce005d8166801760dda005d837480176099a005d84c88017605e6005d823a8017600be005d821280176085a005d820c801760a12005d82028017600d2005d8225801760dca005d836e801760dea005d802e801d600e600758177801d60bde0075832b801d604fe07188039c137c00e704db0039c1bb400e704050039c0ae400e702cd0039c0fb400e707310039c138c00e704d70039c134c00e700c90039c045400e7005b0039c1bcc00e709610039c1e6c00e701ab0039c239400e703bf0039c1b9c00e702dd02524016e019a005b80658016e07da005b826f8016e09b6005b826b8016e09a6005b82678016e099a005b82658016e0002005b820a8016e0826005b82088016e082e005b82c68016e0992005b82888016e0e62005b843c8016e07b6005b84b28016e0d3e005b83738016e00b6007380eb801ce09ea0073843d81baa00bb03ed002ec0f0c00bb005d0039c047400e700f10039c032400e7012d0039c17a400e702dd0039c040c00e706cf0379401a6047e08f48033c264400cf07310033c0bcc00cf04750033c104400cf02590033c095c00cf044b0033c08fc11e9005f81668017e09be005f826d8017e09ae005f83748017e0dda005f81f68017e0e62005f82718017e089a005f80008017e082a005f82098017e0822005f820b8017e0b1a005f82648017e09a6005f82678017e0a22005f82668017e11ae005f84c88017e0842005f820d8017e00be006780c48019e08e6006780cc8019e0a12006782438019e080a006783798019e00c2006782178019e0bde006782f98019e0882006781778019e05be006781358019e0786006780648019e077e0067808a8203a00c304270030c11f400c305eb0030c162400c3015302f64017e0e62005f846b8017e082e005f823d8017e0002005f820a8017e0826005f82088017e0b1a005f82648017e09be005f826d8017e09ae005f82698017e099e005f82888017e09ce005f824f8017e0dda005f837e8017e08ea005f83708017e092e005f82268017e0dd2005f82668017e1322005f823b8017e0066005f83c78017e056e005f82848017e080a005f802f8018605c60061823e8018607860061833c8018600c2006781778019e0e46006783978019e04fe00678136817d200c3011d0030c1bb400c303ed0030c1cc400c304e30030c032400c300d10030c04b400c301410030c204c00c3065b04dd4017e09ae005f83748017e0dda005f81f68017e0e62005f82718017e0842005f820d8017e085e005f82208017e0786005f808e8017e00ba005f80648017e01a2005f80968017e0282005f804a8017e1026005f81f08017e0cb609ba802ec264400bb02ef002ec1c8c00bb027f02f7401660582005984c8801660e560059848e801660892005980c48016604b20059820c8187a008704df0021c136c008709910021c0004008704150021c104c008704110021c105c0087058d0021c1324008704d70021c134c008704cf0021c14440087000b0021c1b1c008706eb0021c1cc4008708d70021c11ec0087001f0021c139c0087049f0021c1bb4008706bb0021c0024008702d50021c2714008704090021c01040087044d0021c1ba4008702c10021c0bcc008704770021c11d4008701630021c16f4008705b90021c0adc008704910021c11c40087046d0021c11cc008700210021c010c00b3047d002cc110400b30059002ec17bc00bb059b002ec10a400bb0447002ec24f400bb044b002ec12d400bb023b002ec189400bb021d002ec099c00bb0235002ec174c00bb0151002ec264400bb047d002ec1cc400bb04e7002ec11dc00bb0475002ec1e8c00bb027103004016607fa005980548016607da005983988016609c6005984c88016612aa005981778016605360059815180166078a005984c68016612a60059808f81f42008703fd0021c02a4008703ed0021c1cc4008704770021c0f0c008706790021c0474008708130021c0344008700c90021c0bbc008705bf03914007e0e62001f837e8007e08ea001f835d8007e0012001f80058007e05aa001f84e28007e0812001f80208007e0dc2001f82268007e0002001f820a8007e0826001f82088007e082e001f82c68007e0992001f826f8007e09b6001f826b8007e09a6001f82678007e0a22001f846b8007e1322001f81798007e083a001f820d8007e088a001f80218007e00b2001f83378007e003e005d83638017600e2005d83dd801760dd6005d827480176114e005d806280176018e005d84738017611da005d80c48017604b2005d83c780176147a005d8216801a2003f0059000fc010c003f0991000fc1114003f0731000fc1bf4003f0475000fc1aec003f0009000fc002c003f02d5000fc2714003f0409000fc0104003f06e1000fc0004003f0415000fc104c003f0411000fc105c003f058d000fc1324003f04df000fc136c003f04d7000fc134c003f04cf000fc1444003f08d7000fc0b04003f02f3000fc1074003f041b000fc0b34003f001f002ec031400bb00c7002ec239c00bb08ed002ec062400bb0259002ec1e3c00bb0a3d002ec10b400d1) (ReplayFast.packedGroup 3 0xb82258002e02a6000b812681762001300010004c1054001304130004c1044001304170004c1634001304c90004c137c001304db0004c135c001304d30004c133c001305110004c0b04001307310004c00240017000b000fc1134003f001f0020c1bb4008304e70020c0164008300410021c19bc008708e70021c062400650041800080106082a004182098010608220041820b801060b1a004182648010609be0041826d8010609ae0041826980106099e004182888010600160041800f801060dda0041802c80106008600418166801060e62004182738010602c60041846b8010608f60041824f801060012004183748010607da00418271801060d760041816a80106138a00418204801060082))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb826d8002e09ae000b82698002e099e000b82668002e0996000b80008002e082a000b82098002e0822000b820b8002e0b1a000b82648002e0a22000b83988002e11ae000b81608002e1322000b81798002e08f6000b823a8002e00ae000b802a8002e009e000b80178002e0daa000b82838002e0a12000b82278002e02de000b820c8002e1506) (ReplayFast.packedGroup 0 0x2e09be))))
def a20 : List (Nat × Nat) := [(4,0x6ec3570380146021), (5,0x6ae0518184082021), (44,0x3801b60a304f8240082021), (45,0x357050417e0a3024810406e03001680a403a012), (48,0x1fa0f507003581a80a004c8258128091), (51,0xdd06d835019e0a3050026412208e), (52,0x6783241460a004e026412208e), (58,0xf1077830017e0ba05b028c13e091)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d826f8007609b6001d8375800760dda001d8202800760e62001d8273800760002001d820a800760826001d820880076082e001d82c6800760992001d826b8007609a6001d8267800760a22001d837e800760dd2001d848f8007607ba001d83518007601a2001d8069800760142001d83598007600da001d800e8007e07ae001f815b8007e0e1a001f80d08007e00b6001f83f281bca003b0991000ec0bac003b0955000ec1cc4003b02c3000ec11e4003b0477000ec2074003b0813000ec103c003b0503000ec154c003b011b039440046132200118210800460836001180198004613da001180bb8004602fa00118143800460506042e8005c001c001704df0005c136c001704d70005c134c001704cf0005c1334001704cb0005c1cc4001708d70005c1f74001707db0005c13a40017004b036a40026000e0009826f8002609b60009826b8002609a60009826780026099a0009826580026082a000982098002608220009820b800260b1a00098283800260012000b82848002e008e000b80228002e0dda000b853681b52001307310004c235c001304170004c0004001304150004c104c001304110004c1634001304c90004c137c001304db0004c135c001304d30004c133c001305110004c11ec001300070004c15f4001304cd0004c0b04001309910004c0974001300090005c1bb4001704e70005c23e4001701630005c0044001708ab0005c122c001706c50005c0624001707710005c00cc001701730248400260e620009846b80026082e0009800080026082a00098209800260822000982c68002609920009826f8002609b60009826b8002609a600098267800260a220009823d80026000e000982be80026099a000981608002613220009817980026055a000982c780026091a000983ee8002611f204e88003c137c000f04db0003c135c000f04d30003c133c000f04cd0003c132c000f00010003c1054000f04130003c1044000f04170003c1634000f04c90003c1444000f02c10003c2644000f07310003c1b2c000f00090003c1b04000f050d0003c002c000f04e90003c1bb4000f0007000ec007c003b0507000ec0124003b0053000ec1424003b06d5000ec00dc003b0011000ec00e4003b02e1000ec0074006b043d001ac29bc006b0063001ac06b40079001d820e8007608ea001d826f8007609b6001d8376800760e62001d81798007611ae001d820d80076094e001d851e8007609d2001d800080076082a001d8209800760822001d820b800760b1a001d82648007609ae001d826980076099e001d82888007602c6001d823d80076093e001d8272800760e52001d800e800d60066003582dc800d6056e003580e9800d603a2003583a0800d6131a003580a582332003b04df000ec136c003b04d7000ec134c003b041d000ec11d4003b06ed000ec1cc4003b02f3000ec235c003b041b000ec129c003b0a3d000ec1bcc003b04e9000ec08fc003b0001000ec1054003b0413000ec1044003b0417000ec1634003b04c9000ec133c003b0511000ec058c003b06e9000ec061c003b06eb000ec0074006b0559001ac174c006b02c7001ac06b4006b01b1001ac0abc006b06e7001ac2224006b06f5001ac02b4006b07ff001ac01f40ad1001d800080076082a001d8209800760822001d820b800760b1a001d82648007609be001d826d8007609ae001d826980076099e001d828880076030e001d815d800760e52001d820e8007608ea001d8376800760e62001d81798007611ae001d820d80076094e001d851e8007609d2001d811f8007608f6001d801b80076089e001d81028007602c6001d8272800761322001d823b8007602b6001d837a80076003a00358150800d603a60035848c800d60d5200358430800d60b5e003580b581772003b04df000ec136c003b06eb000ec0ffc003b04d7000ec1ba4003b03dd000ec0fc4003b04d3000ec133c003b04cd000ec132c003b0731000ec21e4003b0417000ec1054003b0413000ec1044003b0741000ec2634003b014b000ec046c003b00b1000ec1f34003b0645000ec0f5c003b001d001ac04fc006b04f5001ac01ac0141001f826f8007e09b6001f826b8007e0d96001f80048007e0a1a001f80058007e0dda001f80038007e0dd2001f84c88007e088a001f83988007e09ca001f82748007e0d82001f82698007e099e001f82668007e0996001f80008007e082a001f82098007e0822001f820b8007e0b1a001f82648007e0a22001f846b8007e0582001f81798007e08f6001f821d8007e00c6001f83a08007e003e0035836a800d6009a00358284800d608320035835b800d6012600358171800d60e52003581f9800d602960035808d800d6008200358227800d6007e003580b7800d6055600358147800d610020035825b800d60dca0035848d800d6030e0035834e800d611fa00358380800d60dd600358091800d60eb6003580f2800d6016200348020c062400830259030f4007e0012001f83608007e1322001f81608007e0002001f820a8007e0826001f82088007e082e001f82c68007e0992001f826f8007e09b6001f826b8007e09a6001f82678007e0a22001f83658007e0a1a001f80058007e0dda001f821d8007e00c6001f83a08007e000e001f83748007e0e62001f82728007e09d2001f82668007e0996001f846b8007e10f2001f81798007e08ea001f80b18007e12ba001f84ac8007e0de6001f81f78007e003e0041801180106006e004183738010610c60041803480106017200418225801060dca00418168801060dba0041837a801060102004181ed8010612ca0041844580106013a004183b682372003f0731000fc002c003f04e9000fc0004003f0415000fc104c003f0411000fc105c003f058d000fc1324003f04df000fc136c003f04d7000fc134c003f04cf000fc1444003f0163000fc2644003f02c1000fc1bb4003f043b000fc018c003f08d7000fc11ec003f049f000fc113c003f003f000fc05bc003f02a7000fc005c0cc1) (ReplayFast.packedGroup 3 0x90005c1cc4001708d70005c105c001700010005c1054001704130005c10440017058d0005c1324001704df0005c136c001704d70005c134c001704cf0005c14440017047b0005c001c0017057d0005c1334001704cb0005c0b04001709910005c0bcc001704790005c11dc001704750005c10840017041d0005c002c002306990008c1c6c002302ef0008c0ab4002302a50008c0a7c002302a90008c0944002304890008c092c002306b90008c1bb4002304e70008c112c002306e50008c0b54002304b50008c012c002300210008c0b44002302130008c1b54002308870008c08d4002306dd0008c182c002306f50008c0044003b02bb000ec062c003b001d000fc1644003f016d000fc10d40375))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7820b8001e0b1a000782648001e0e62000781798001e08f60007826f8001e11ae0007826d8001e09ae000782698001e099e000782668001e0a2200078003800260012000b8005800460a12001182248004604ba0011820c80046008200118227800460912001180b7800460eee001182ec800460b12001183ed8004604160011821f816da0017) (ReplayFast.packedGroup 0 0x781608001e0002000784c88001e082a000782098001e0822))))
def a21 : List (Nat × Nat) := [(3,0x1ab8146021), (32,0x3f41b60bc050027c13a094)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x4dd0010c1364004304d50010c1344004304150010c104c004304170010c1634004304c90010c0bc4004304210010c1074004303270010c23ac004307f30010c011c004300d50010c1fc4004307510010c2a0c004309d30010c1094004300ab0010c06ec06ad001f81608007e0002001f84c88007e0d96001f82b78007e09c2001f826e8007e09b2001f826a8007e09a2001f83988007e05e6001f823d8007e082e001f800f800860e36002180088008609ce0021827480086055a002182ef8008604ba00218229800860afa0021819380086008e07f0800fc0b04003f0991000fc1cc4003f02f3000fc1b2c003f056f000fc007c004307dd0010c08e40043023d0010c08dc004302410010c21d400430a1b0010c135c004302ad0010c134c004307e10010c133c004304cd047c4007e0582001f84c88007e0d96001f82b78007e0e62001f82738007e09d2001f81568007e003a001f847c8007e0e6e001f84758007e099a001f812e8007e099e001f82f08007e09a6001f82428007e10ea04d6800ec1cc4003b04e7000ec13a4003b00c3000ec02fc003b00c5000ec031c003b0991000ec0ab4003b0445000ec11ec003b06cb000ec001c003b0763000ec13ac003b054f000ec1b04003b02c1000ec0bcc003b056f000ec1f6c003b0243000ec0914003b0247000ec114c003b0455000ec21d4003b090f000ec120c003b07e3000ec286c003b04f3000ec17bc003b04d7000ec098c003b0439000ec0784003b0431000ec0ba4003b06e9000ec1d04003b074d000ec01c4003b011b000ec218c003b070f000ec20c40ca9000b81608002e0e62000b81798002e0912000b800580076003a001f81208007e0fb6001f82738007e08ae001f821d81622003b0991000ec1cc4003b02f3000ec11d4003b071b000ec0044003b04e7000ec0ab4003b043b000ec177c003b0589000ec1a14003b025b02b6400460002001183988004605e6001181788004608f60011820b8004604c2001182c28004604020011810181d2a001702c10005c2644001707310005c0bcc001702f10005c11ec001704170005c00440017071b0005c0074001705890005c10ec0017000b000fc139c003f020102c2400760e62001d81798007608f6001d820b8007608ae001d820c800760afa001d82c2800760e2604e88008c0b04002300010008c1b2c0023056f0008c1384002304dd0008c1364002304d50008c1344002304150008c104c002304110008c105c0023058d0008c1cc40023001d0008c002c00230011000fc1624003f0513000fc0bf4003f074b000fc1064003f0509000fc012c003f023902744007605e6001d811e800760416001d834a8139a002309910008c1cc4002302f30008c11ec002304750008c105c0023000b0008c1624002304570008c15b4002307dd0008c15f4002307a70008c0ab409cd000b82098002e0822000b82128002e087e000b82db81762001304130004c1044001304190004c1514001305d90004c10fc0b6d) (ReplayFast.packedGroup 4 0x19817980066003e00198228800660d8a001982258006604b60019820b8006608f600198259800660ace0019814f80066000e001982a7800660d8200198365800660ec6001982758006605520019827980066089e0019822c800660b1e00198271800660eb2001983a08006605de001981688006608b6001981698006600420019800c800d6110e003580198198200330007000cc153c003306c1000cc11ec003306cb000cc1d8c003304eb000cc13cc00330729000cc15bc003304e1000cc1cc400330421000cc1074003308f9000cc25ec003304cd000cc133c003304d3000cc135c00330035000cc2254003304ef000cc0be400330751000cc03fc00330019001bc18dc006f0145001bc2854006f02cd001bc02ac006f01b90197400d6082600358208800d60b9200358003800d60a9e00358360800d608f600358365800d60ec600358275800d609e600358394800d600a200358183800d601fe0035801a800de05fe00378383800de11fe00378219800de058e003782c3800de0c6e0037809781a82006b00ff001ac0fdc006b06d9001ac0244006b07ad001ac0444006b012f001ac1ea4006b03e90325400ce05a200338209800ce082200338443800ce02ba003382e8800ce0ba6003380ac815da004300070010c153c004306c10010c1d04004307310010c138c004304110010c11d4004302f30010c007c004304510010c112c004302c10010c0004004309910010c1b2c0043056f0010c13840043))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2183a880086099e0021826680086099600218010800de006e003981c1800e611ba0039801a800e60e1a003980b1800e6059a00398542824d2006f0165001bc2184006f02cd001bc0764006f0a87001bc1ba4006f01470350400d60e6200358271800d60d96003582b7800d60dda0035845b800d608420035820e800d6070600358390800d614f600358166800d60172003580dc80e42004306cb0010c15bc004304e10010c1374004305170010c134c004304cf0010c1334004300010010c0d64004307310010c139c004302c10010c1054004304130010c1044004304170010c1634004306610010c1424004301630010c01140fed001984c8800660582001980058006608220019823a800660e62) (ReplayFast.packedGroup 1 0x1982718006609ce001983a08006609e6001983ac800660032002183768008607560021828b8008606b20021819980086115e0021844a8008609a6))))
def a22 : List (Nat × Nat) := [(4,0xd8064028c14009f04e826412c090), (5,0x1c20da051826412c021), (8,0x70837c19e0a3), (12,0x3ab1d04e046b0357997838a0fe07b03c01c20de06d03641ae0d006683201800a3050026012c08003c808403c012), (14,0x1c20d1067028c122021), (15,0xe106c028c130021), (25,0x1a00cd064028c14009f04e8260122041), (26,0x1ec0f006002b814609604802000fe071037017808000e)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1356 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1356 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1356 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1356 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1356 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1356 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1356 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1356 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1356 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1356 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1356 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1356 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1356 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1356 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1356 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1356 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1356 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1356 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1356 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1356 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1356 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1356 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1356 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1356 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1356 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1356 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1356 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1356 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1356 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1356 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1356 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1356 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1356 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1356 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1356 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1356 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1356 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1356 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1356 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1356 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1356 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1356 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1356 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1356 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1356 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1356 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1356 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1356 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1356 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1356 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1356 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1356 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1356 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1356 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1356 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1356 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1356 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1356 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1356 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1356 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1356 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1356 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1356 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1356 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1356 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1356 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1356 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1356 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1356 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1356 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1356 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1356 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1356 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1356 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1356 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1356 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1356 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1356 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1356 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1356 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1356 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1356 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1356 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1356 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1356 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1356 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1356 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1356 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1356 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1356 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1356 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1356 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1356 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1356 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1356 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1356 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1356 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1356 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1356 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1356 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1356 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1356 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1356 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1356 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1356 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1356 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1356 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1356 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1356 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1356 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1356 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1356 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1356 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1356 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1356 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1356 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1356 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1356 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1356 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1356 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1356 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1356 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1356 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1356 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1356 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1356 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1356 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1356 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1356 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1356 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1356 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1356 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1356 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1356 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1356 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1356 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1356 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<1356 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<1356 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<1356 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<1356 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<1356 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 64, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<1356 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg143 : ∀ i : Fin 64, outRef (9152+i.val)%2≠0 → outRef (9152+i.val)/2<1356 ∧ newAt (outRef (9152+i.val)/2)=(9152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg144 : ∀ i : Fin 64, outRef (9216+i.val)%2≠0 → outRef (9216+i.val)/2<1356 ∧ newAt (outRef (9216+i.val)/2)=(9216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg145 : ∀ i : Fin 64, outRef (9280+i.val)%2≠0 → outRef (9280+i.val)/2<1356 ∧ newAt (outRef (9280+i.val)/2)=(9280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg146 : ∀ i : Fin 64, outRef (9344+i.val)%2≠0 → outRef (9344+i.val)/2<1356 ∧ newAt (outRef (9344+i.val)/2)=(9344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg147 : ∀ i : Fin 64, outRef (9408+i.val)%2≠0 → outRef (9408+i.val)/2<1356 ∧ newAt (outRef (9408+i.val)/2)=(9408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg148 : ∀ i : Fin 17, outRef (9472+i.val)%2≠0 → outRef (9472+i.val)/2<1356 ∧ newAt (outRef (9472+i.val)/2)=(9472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<9489) : outRef i%2≠0 → outRef i/2<1356 ∧ newAt (outRef i/2)=i := by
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
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<9489 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<9489 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<9489 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<9489 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<9489 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<9489 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<9489 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<9489 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<9489 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<9489 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<9489 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<9489 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<9489 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<9489 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<9489 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<9489 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<9489 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<9489 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<9489 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<9489 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<9489 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 12, newAt (1344+i.val)<9489 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1356) : newAt i<9489 → wantedMask (newAt i)=get4 s23 i := by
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
  · by_cases he11_16 : i<1024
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
        · by_cases he14_15 : i<960
          · have h := newPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
          · have h := newPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
    · by_cases he16_19 : i<1216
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

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
