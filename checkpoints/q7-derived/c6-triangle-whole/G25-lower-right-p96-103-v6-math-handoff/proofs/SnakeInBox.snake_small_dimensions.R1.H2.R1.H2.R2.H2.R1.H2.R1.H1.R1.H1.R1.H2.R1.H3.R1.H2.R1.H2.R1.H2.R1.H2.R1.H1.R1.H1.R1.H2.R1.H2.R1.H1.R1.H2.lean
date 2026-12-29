import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x3ecc5cb3a605b03a5c5d041745cf3a845b63a805c63e6623388921fc879e1cc101222387ee1e6872cf080a582943bfe1ca374cdc9157057c230c545878e1c825d4284871c21f1c5c7791dec205080c20605543f0053014b09982650cb83200c640d1095c20c0880214083820d0318142 else (if page < 2 then 0x24a893217ac5ee17c94ed17b155252683e5107441c104833b520c3390a7d509542147551d146d0411479894e24b8906236889e1ff87aa1cf30051054db4c7e41a906f478d06741e11f641a52ce41b91e2892a24088d49533ba495d3c4223f88947461d74dda1e2c5db16fceb516f85cc else 0x8962250891a23c88b21ef87556794805208480120748296675cda28b8986257893e24588ee22b880e1ee875161b587161e42250864275087427d5e842210a157ad09c4278fca3f10fd1559cfc95c70fcf55957483b38ecd3b594ff3b48ed15c64ed43b4d4fd5cc15d1574caab2ad155b)) else (if page < 4 then 0x7a21d187605db97441d747321a9f755dcc37309a9d66f5d4e66e98e072ed8dd6569aa56a4da25654d8c4630141e507d42350814245e0d4278aca2b18abe28e899225a894a24888fa22e881a1f1875e2b08aba2638966251891e23d88b620587596994ba52f44ba12f34be168f8ab6262 else (if page < 5 then 0x846e09f6e660a283295f95821601581206e820d48e52614965251dec516944d51714577df145e5161f7e517d450516545d8071dd87d45dc97739dd14a952b34aad2fd46ed1cd46f920e7325ed26da9f1e6de5ebe7d1db7d7b19f166901a3c67319cb7bd99c97bc996763d58f37a258f2 else 0x10c940e819146a5fb57e05f617c65f0d7aa5e2d7635d6574e5d057375bd56b35a7969059fd653588938f452113242a0fd43c60ed73790d962f8c98c24e479917f041f0d002a408d017d815a0578162059817e140850600c84f21237e05f2f7ba1ee7840212977a1de27671da0834e0a7))) else (if page < 9 then (if page < 7 then 0x220c7d81adc6b51ad06af1ab86971a5866e19b46b91ac46ab1490520147c51c146c51a1450513144450f13f44fc13e44f413984bb12e84b912d84b312c84ac12ac4aa12a04a6129449b12605281228489148851e145848714284ff13344bd12b849d11e445e111843c10c443010bc42e else (if page < 8 then 0x339ce723978b7b2dc0b672d6cb4d2b74a53293ca4e292ca44290ca422904a2f28b8a262864a172854a1227989e527849d627549d127309c327089c126cc9b028eca3126848972248891223c88d2224888221c88621d487421a085820e481e2074810203c80e1ffc7fe1ff07fa1fa07e7 else 0x404d00b40290094010f8a3e1cf863e10f833dfcf7e3df4f6c3dacf6a3d64f533c98f2339bce6d39b0e6a3990e633988e523944e49391ce423904e3a38e4e0d3828df637d4df23510d413500d3b5b6d6cf5b2d6c5563d58055c8d2554ccd1e3474d1c5340d19462904d40f10324088ce8)) else (if page < 11 then (if page < 10 then 0x1c84d904508d8c36200f836180e91c5862b0a2015205340da03322f48b9d7ac5e497915dc576e5db57685629587561958355f557b55e9547551154354dd521548151d53794dc536d4d5534d4c553114c152f14bb52e94b8499d25e497119a45a51634121044410103f40e5038407d01c else 0x79a5e3b78dde3578d186c67099bf66b59a2667d8e263198c3617985270619c563bd8c962057205c7d7a25e517903c595185d24de25cd0d91365148a522571826295155a1879659746a65a396602a94fbb2a793332a8d2c12a84fb64afc9233b0891548f09223b051e02474ebe4778d95) else (if page < 12 then 0x40a0e58396902b6ed8da84d750d838f14227939cad7905dc25fcde3d501e04c53ae1128641f0685e617785d5e9e85ae16878c5e467915e4485a5e437591cd68471ca381f5ca5844607c81edbd88475c70844e10f842d8418075d907c95fed7f69d2e7b61fa1722de707e31885620d882 else 0x2e296e958b55b4298c8a35cb97155c5154e00ac42118a57665e0574601314e45ed97b35eed78d5e3178e50353ab7fad2ba7e7d1d85f797d68bba2ed8b9a2e58b922e28b862e08b7e2de8b762dc8b6e2da8b651e94d40ee34b2059374944616f6dbda6ee1bd7255da8372317f721e487d)))) else (if page < 19 then (if page < 16 then (if page < 14 then 0x415d8156069f322108e1155897018ba99447288e806288a6522948955ec5a885ff80332a9011878151e66824fbc80cd0cd3b6ccfa4c8c95225387584290f9e5ce62e824b460800290b61d14956254121c846614c1834cc71bfc7001bec6f91bdc6f31c051d34140f9439dd2b73334ccc else (if page < 15 then 0x665deee7f416918061ce4078566c69fc3087819dff650990a67718ff7f357ef647202b80b1a6f69a5a7764ade508269eae7ac97ee6b5e0c7683da0c682de5b60018047c3df0d7c11990683a13d77744be6d249c48bc520635bc15f4865c7b13057fc6f65bd66029e264d49f944c1d231 else 0x6625fe884c9fe662b58395828c006760719252caa015f922e48941572a8829235a86ea500d6a44d853264c782cc0ee4d5035a02f9076c2ff48c01894d6535a58310de43690db0f1019f0ab41b31b141b00b4c18e6a250ff7f113ff801600769b589e7cf9f3d67d20176b4593664cde83)) else (if page < 17 then 0x78e97987931629595de5a4c81e4b480c6bf7991cfe0b65024502506b257c3c336b4177518092c3580bf23e859d93e90e8a077891f4bc93e547400e6488c76e25b92df1ba12d93e958f1387dd4381112ed66c4fa664441bc7fda0146a15401491c9f420d1f9c62d198c7bbd99160f9f9b else (if page < 18 then 0x14cd5e400c00690ae0d4b36a46bd5e6815b8bc98195bdc82244e962516d56f858a83f45b997100ce15ce2e1c8321434b5f57b57dc06d002d76f418d7365e4807152eb24cd2ec549d4350c6c1ed4289b155c9962b39ecfe7553d5503e58e7956d92b94755052539965837f56ba5491525 else 0x208c82408022eb35306be1d64d6c5cad75406441ab17107224c68c6167916373a04ddc376cf115f5c5306ea0ca754d56bb3cb41ec6b382dd07f808415e5e59176570e07f5b9e6e9d4be228532517606055ca81d718192d7047134a589e2ef4c891e741cd2c57f19a5f01b02c55bfd4b7))) else (if page < 22 then (if page < 20 then 0x3584a9c4b2d0684b3027947d06e70f481120444f9d24712e03afcea435c0fb92481209607459545510be60d180c15088ef60355cf1554faa1505421602db381501d8a3ebdd5978f019a3aa9dbb4d550991dd47563a7578011411010124daa5c00a400f00e8c4c247022a5ca901d44752 else (if page < 21 then 0x14e475e47712044bd46e51b58f8e54f454a2270edd368ce893f2c0f647e8a575f2977614604636cc444b1efc6ad405d04b413d77439a0e742269dde13017b979dc52e2985f8b7da1141790800b1bb83d00f6c601486c1ae0edc6ec0f44d9a1d542a64c581ee3aa51eb3660f9f14dcbf3 else 0x629cd9f06d87490f2053c3b68ee5666ca9b35741aa4bc020a4155ba46e9818f41d0da5354c75f23acf9c0acc5cd03ccd6d151c1173ea4f974aec5b816dc6d71d4ccb448ad0e023d0ee469e51e43688ea20b98cb62b7074b3a9dbaf15fd5285349d773b713243b98cb535692d809c8e8d)) else (if page < 24 then (if page < 23 then 0x35912c642fdba342cd0b441d51f050e83dc42410563de82b71ee170a2fd0eb2604170960d98354b88d9b3ba8de50f3ce7f03f1a8d4d518295c35d0f424ddeb420d3466a2d5df57a909242801e923c12cd60fdea650e5705242834e0d60bf53e6180e077c1e8437034d3a0c2fd25706c4 else 0x36bd2d677d10cc06645320425294497582b4df12a86d121172694fe42e0537948a91217e5d93923b860b506434f59558406b902bc6f5093477c80df150dae5425909a77b4f192319d1242608c91c1004a5d9c10a5c4611660ccfc70190ddd51f8c13603c07939c1b4245b9eb40c192c2) else (if page < 25 then 0x447459478d9df7512544a7fa5de950d943757ec4e20d6965978e1e47576d1da760d5c3640c3f2244d5e907815f179355f20d64aac0b1c06f447d9281b91d452a20a9d44d5acf169ddbe35a4e82489d4183a494532a9c5fa377860e232a1184da50662a557033b641e34795df3607cda4 else 0x22f717bddbc5bd04e014393f376d85e70b2577f17d45f0452579b78f9e4a7925cf018014154fc5dea0f6533d44c4e65790029c0b21dc00ae90bc6d5cfa81991a724dc52467704ca576fdd764cede3f0dc0be43ac472a78e5c8a0f50e965c3d27c)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x8a048f6062ce3778fce668a04e740cf1c3662103cb708cd237580f5f6ad924441de281755d0442f3628146aa2818a0628116fc5a846d47fd0004bb95b1902f758493a55095e34094af37db57815f50bc96a3de605f18bcb495925c78c5af34321d8e745525475c088616c87164edd72a else (if page < 2 then 0x8a062818a062818a062818a062818a062815c6980d8a062818a062818a0628114a62818a062818a062810d1e2818a062818a050698a05d5f8a0628176462815c20e6922162818a048aa77522818a05ec86aea2818a062818a0628169e1d6465b9a355c257075c0e281427a2814784939 else 0x8a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a042b58a062818a062818a062818a062818a062818a062818a06281161e2818a062818a062818a062818a062818a062818a062813da22815f6a2818a062818a046b48a05d1f8a06281)) else (if page < 4 then 0x8a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a06281 else (if page < 5 then 0x8a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a06281 else 0x8a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a06281))) else (if page < 9 then (if page < 7 then 0x8a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a06281 else (if page < 8 then 0x8a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a06281 else 0x8a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a06281)) else (if page < 11 then (if page < 10 then 0x8a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a06281 else 0x8a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a06281) else (if page < 12 then 0x8a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a06281 else 0x8a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a06281)))) else (if page < 19 then (if page < 16 then (if page < 14 then 0x8a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a06281 else (if page < 15 then 0x8a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a06281 else 0x8a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a06281)) else (if page < 17 then 0x8a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a06281 else (if page < 18 then 0x8a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a06281 else 0x8a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a06281))) else (if page < 22 then (if page < 20 then 0x8a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a06281 else (if page < 21 then 0x8a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a06281 else 0x8a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a06281)) else (if page < 24 then (if page < 23 then 0x8a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a06281 else 0x8a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a06281) else (if page < 25 then 0x8a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a06281 else 0x22818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a062818a06281)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then (0xe204101880b6080c405a011e203101680a7101680a40230406202d014f101880bc023c4082031017c101880bc023c406202f014e202f0148046080c405e029c405e02d008c101880bc05b2f096cbc2532f08ecbc2332f088de02b013803e5a1299684765a119968447580ec05e02bec05e02b005f602d015802fb01780b405729088e701b80bc04fb80bc0520278202100c80460808403a0118202100e8066100e80640231d08cc742237404201d00df601d00d802e32111b202100c8026c8084032015b202100c805eb80dc032017a20110068026100880340130804401e0099e02f007801e780bc02200f9e011007801ef008803c00f3c02200f005de011007802e680b403a00d9a02d0088036d00e804401bd008803400bd0088034017080640220099202900c8026480a4022009920190088026900c80440139008802400b48064012007,0xa300a0209d409a60979094b091d08ef08c1089308660838080b07dd07c707b1079b0785076f0742072c0716070006ea06bc068f06620635061f05f105c405960568053a050d04f704e104b3048604700442041403e603b8038a035d0330030202d402a60279024b021e01f001c201950169013d011000e200b400860059002d0000) else (if page < 2 then (0x1e40b204900cf902c815c033c40a2049008f10288134023c40a204f008f1028813c0934409e04d008f1028813c09b4e06701b80bc050027812808d4e06701b80bc050027812801d9e06f027803f3c0be04f007d1027811c01f7409a045006ed02e813408b34096045006cf026812c017ac09e04d025db0278134097a40a2049022d9028812408ba4092047022e2813408a005c5032812408b4109dd0426f41097d0425b41094d0423b4108cd0422340040010407c03c01c00c00418208102080c70410204101fe0810407e021fe03f01b80bff80fc07602ffe03f01d80dff01d80dc05ffc08203f017ff02080fc06f0407e037017ff02080fc0770407e03b017c101f80ec06f3b09bcec25f3b096ce817403e01e00ec06402a00d4e817407a01f00f00760320154e817407a01f00f007603200d5d81ec07602b9b84be6e1299b01d807c03801b80c804c0169b02d80ec03e01c00dc064016b703b80dc04f6e037013805f88104062011e2031014804788104062029820310148047880c405a011,0xc010bd30ba50b770b490b1b0aed0abf0a910a2d09c9099a096b093d090f08e108b308850857082907fb07cd079f07700741072b071506ff06e906d306bd06a70691062d05fe05cf05a005720544051604e904bb048d045f0431040303d503bf03a90393032f02cb026702380222020c01a80144011500e600b8008a005c002e0000) else (0xbc84eef2137bc84bef212dbc84a6f2119bc8447c81d40d2059fe07702b80dff81dc0ce037f207702b80dfc81dc0ce037fe07903b80dff81e40ee057fe07903b819ee214fb88506e213bb884dee212fb884b6e2129b88476e2119b88447881b40d2051e206f0348147881bc0da051fe06f02780bf7819c09e02ffe06f03380bf781ac09e02ffe06f03580bff81bc0d604fe206f02780bff81c40de02ffe071037813f881bc0ce02fe206f03580bfe81b40ca02de206d02680b7e81c40da02dfa0710368137881b40ca02dfa0710368197881b40d602de206d0358137e81c40da06bf206902480a7881a4092029f207103480a7c81c40d2049f206903280a7881a40ca029f20710348197c81a40ce029e206903380a7881a40ce049f2071034819ff817c0ae04ffe05f02d813fe817409a01dfa05d02d8077e81740b604d,0x9e809d209bc09a60990097a0964094e092008f208c408960868083a080c07de07c807b2079c07860770075a0744072e0718070206d406a60678064a061c05ee05c0059205640536050804da04ac047e0450042203f403c60398036a033c030e02e002b202840256022801fa01cc019e01700142011400e600b8008a005c002e0000))) else (if page < 4 then (0xb705782a414fc20c10508267841820a104ef0830414209fc1050827c133820a104f82777c17e09f04bef827c12e08fdf05f827c137be09f04d825efc13e09b04bd0827c12e08fbb04f826c1177609f04e826e7c13a09b045db827c12e087b704f826412f3e09904b821f44162091044e782bc13e08fcf04f824411f5a09d0488236a4132091044d4826411208799048822410f020790388106040fa071020c081f40f20418103f81c40830207f03c8106040fe079038c081fc0fa041bf85f6fe179bf85c6fe14fbf8506fe13bbf84defe12fbf84b6fe129bf8476fe119bf8446fa179be85c6fa141be84eefa137be84befa12dbe84a6fa11dbe8447e81ec0da05dfe07b02d80eff81ec0d603bfa07b02d80efe81ec0d603bfe07d03d80eff81f40f605bbc85c6f2141,0x948091908ea08bb088c085d082e07ff07d007a107720743071406e506b606870658062905fa05cb059c056d053e050f04e004b104820453042403f503c6039703680352033c0326031002fa02e402ce02b802a2028c02760260024a0234021e020801f201dc01c601b0019a0184016e0140011200e400b60088005a002c00160000) else (if page < 5 then (0x1f20e106c835f841a20cd064f0834419e091e1068833c193c20d10678337bc19e08f027f7834419e04fd1067831c09fa20cf065813fa41a20c9062eb833c1920c7d5062821408bca0d506281175419a0c5022ea832418a04580030417c0bc05c02c01410106082c4083820b10508106020c105c8107041720b1020c041820b9058c041820bd020e082f416204180830417a0b180830417e041c105f8284083820bf05881070417e0bd020c041820bf05eff830417e09fff06082fc15f820bf057827f0417e0b704fe082fc17609fbe05e02ec1640aa04d00ebe817c0bc05d82c815403afa05f02f01760b204d00eaec15609b01ddf02e016e0b2053025806dec0be05c02dc1640a601b7b02f81700b7053025806d6e0a704b80dedc1660a704bf883041620a9c105882a4123e20c105882b7041620ad048e082c415a0a9f106082c415f820b10578247041620af054e082c415e0aded05682ac11b5a0ab0528236ec15e0ab045f582b415608beb05d82b41575e0ad055822eec15e0ad055d4829c14a089b7057829c10f6e0a9053821f9c15e0a9053d782a414e087,0xcd90caa0c7b0c4c0c1d0bee0bbf0b900b610b320b030ad40aa50a760a470a1809c1099109620932090308d308a308740844081407e507b607870757072806f906ca069b066c061605c0056a053b04e5048f0439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0xa3048004c0219e0c5060813c08a041e283138a044808207fc0fffa07dfb03dfc81e7dc0efe2071ef037f681b7ac0d7d2069e7033f081877c0bfba05ddb02dec8167540aba2051bf01fd980cec40635e02fad016d580aea40534e027a5012cf807e6c037320199700bc880463c01f1a00d8b005c480261c00f0107883841830107c83841830107e83841830107f83841830107f83f4183fa0f50768377f41f60ed06efe83ec1d60bbff07e83ec1b7fe0f907b835fc41d20d1058fe83b419a0adf907883a4153f20e907382a6020e106f8346020e106f8367fc1c20df04ff0837c19e09ffd06e835413bfa0e106e8277841ba0d5066f083641aa0c9,0x7d407a5075c07460730071a070506f006db06c606b1069c06870672065d06480633061e060905f405df05ca05b505a0058b05760561054c05370522050d04f804e304ce04b904a4048f047a04650450043b0426041103e103b103810351032102f202c3029402650236020701d801a9017a014a011a00eb00bc008d005e002f0000)))) else (if page < 9 then (if page < 7 then (0xe005182600c0018a304f026003c018fe07e01f80f8013fe07c01f80f0013fc07c01f00f0013fc07801f00e0013f807801e00e0013f806401e0090013f006401c0090013fc05601f0058013f805601e0058013fe05181f8027e00a3038004f80146060009ff03f012007e03e0043f81f009003f01e0021f80f804801f00f0010fe04801f80e6010fc04801f00e6010f804801e00e6010fe07802400fc0700087e03c012007c0380043e01e009003c01c0021e009003981c0021fc0ce04801f809c010fc06702400f804e0087803381200700270043f019809003e0130021980c80480130090010fe05702400fc02e0087e02b812007c0170043e015c09003c00b8021e00ae04801c005c010cc057024009802e0086402b81200480170043f815809003f00b0021f80ac04801f0058010f805602400f002c0087802b012007001600433815809002700b0021980ac0480130058010fc05402400f80280087802a01200700140043f814609003f0043f812007e0118043f012007c0118043e014609003c00428c12007300878028c1200700087802400e002300870028c12006000867028c12004e0085d028c12003a00857028c12002e00856028c12002c00854028c12002800851827812001e0087e027012007c00e0043f013009003e00600215c09804800b8030010fe04801f8026010fc04801f0026010f804801e0026010f004801c0026010,0x10380ffc0fc00f840f480f0c0ed00e940e580e1c0de00da40d750d460d170cce0c850c3c0c000bc40b880b3f0af60aad0a710a2809df0996094d090408bb0872082907e00797074e070506bc0673062a05e10598054f050604ca048e0452041603e703ab036f033302f702bb027f0243020701cb0182013900f000b40078003c0000) else (if page < 8 then (0x7c02b00f002c011ff02a014607e0147002a01460600147f028c13c07e00f7c028c13c07800f78028c13c07000f70028c13c06000f67028c13c04e00f54028c13c02800f7f03f013807e03e0073f81f009c03f01e0039f80f804e01f00f001cfe04e01f80e601cfe07802700fc07000e7e03c013807c0380073e01e009c03c01c0039e009c03981c0039fc0ce04e01f809c01cfc06702700f804e00e7e033013807c0260073f819009c03f0120039f00c804e01e009001cf006402700e004800e66032013804c0240073f815c09c03f00b8039f80ae04e01f005c01cf005702700e002e00e7f02b013807e0160073f015809c03e00b0039e00ac04e01c005801ccc056027009802c00e7f02a013807e0140073f015009c03e00a0039f00a804e01e005001cfe04e01f804601cf004e01c004601ce005182700c001cce051827009c01ca304f027003c01cfe07e02600fc07c00c7f03e013007e03c0063f01f009803e01e0031fc09803f01cc031f009803c01cc031fc0f004c01f80e0018fc07802600f807000c7c03c01300780380063c01300730380063f819c09803f0138031f80ce04c01f009c018f006602600e004c00c66032013004c02400632017409802400e8031fc0ae04c01f805c018fc05702600f802e00c7f02b013007e0160063f015809803e00b0031f00ac04c01e0058018fe05402600fc02800c7e02a013007c0140063e015009803c00a0031e00a804c01c0050018f804c01e0046018f004c01c0046018,0x112f10f310b7107b103f10030fc70f8b0f4f0f130eca0e810e380dfc0db30d6a0d210ce50c9c0c530c0a0bc10b780b2f0ae60a9d0a540a0b09c20979093008e7089e0855080c07d007940758071c06e00697064e060505c9058d054404fb04b20476042d03e4039b0352030902c00277022e01e5019c0153010a00c10078003c0000) else (0xfe06602b80fc04c0177f032015c07e02400bbf01900ae03e012005df00c805701e009002ecc06402b80980480177f03f015807e03e00b3f81f00ac03f01e0059f80f805601f00f002cfe05601f80e602cfc05601f00e602cfe07802b00fc0700167e03c015807c03800b3e01e00ac03c01c0059fc0ce05601f809c02cfc06702b00f804e0167c033815807802700b3f01900ac03e0120059980c8056013009002cfc05702b00f802e0167802b815807001700b3f81f80a803f01f0051fc0f805401f80f0028fc07c02a00f80780147e02a00f80730147f03c015007e03800a3f01e00a803e01c0051f00f005401e00e0028fe06702a00fc04e0147e033815007c02700a3e01980a803c0130051e00cc05401c0098028fc06402a00f80480147c032015007802400a3381900a80270120051980c80540130090028fc05702a00f802e0147802b815007001700a3f81580a803f00b0051f80ac05401f0058028f005602a00e002c0147f03f00fc07c011ff03e00fc078011fe03e00f8078011fe03c00f8070011ff038014607e0307c038014607803070028c0e6060f0070028c0e0060fe067028c0fc04ef0067028c0e004ee0067028c0c004efc06601f0098023e0066028c0c004cfc06401f0090023f806401e0090023f006401c0090023e0064028c0c0048cc0640130090023e005b028c0c0036fe057028c0fc02ef0057028c0e002ee0057028c0c002ece057028c09c02efc05601f0058023,0x10d4108b10420ff90fb00f670f1e0ed50e8c0e500e140dcb0d820d390cf00ca70c5e0c150bcc0b830b3a0af10aa80a5f0a2309da0991094808ff08b6086d082407db07920749070006b7066e062505dc05930557051b04df04a30467042b03fc03c003840348030c02d002940258021c01e001a40168012c00f000b40078003c0000))) else (if page < 11 then (if page < 10 then (0x4a015f404bd80dc0679405a025ca029012d2025002da029012e402a005e806402b7009d601b005ce00f003dc01e0078a00d002ca009002f40396ec2357ff03f01f007e03e01e3f81f007e03c01cff01f007c03c01cff81f80f003f01f00e1fc0f807801f80f0070fc07c03c00f80780387c03c00f00730387f03f019c07e03e013bf81f00ce03f01e009df80f806701f00f004efc06701f00e604efe07803380fc0700277e03c019c07c038013be01e00ce03c01c009dfc0fc06601f80f804cfe07c03300fc0780267e03e019807c03c0133c01980730380133f819c0cc03f0138099f80ce06601f009c04cf006703300e004e0267f03f019007e03e0123f81f00c803f01e0091f80f806401f00f0048fc07803200f80700247803200e60700247f033819007e0270123f019c0c803e0138091e00ce06401c009c048fe06603200fc04c0247e033019007c0260123e01980c803c0130091e00cc06401c0098048f006602e80e004c01d67032017404e02400eb301900ba0260120075fc0f805b01f80f0036fe06402d80fc04801b66032016c04c02400dbf81f80ae03f01f005dfc0f805701f80f002efc05701f00e602ef805701e00e602efe07802b80fc0700177e03c015c07c03800bbf019c0ae03e013805de00ce05701c009c02e,0xee70ed40ec10ea10e800e5f0e3f0e1f0e000de10dcf0daf0d8f0d700d4f0d2f0d170cff0cb60c7a0c3e0bf50bac0b630b270ade0a950a4c0a1009c7097e093508ec08a3085a081e07d5078c074306fa06b10668061f05e3059a0551050804bf0476042d03e4039b0352030902c00277022e01e5019c0160012400db009200490000) else (0xad0548296cc147560a3a7051d2828f5412a085cb04d822eac13608bab047822eac11a08b9b046822e9c12e087a7044821e5c112087a5046821694112085a3049d1822e8c10f16087a3042fd03a8197c81d40cbf40f2075f6073ee073f606b015ed035812fd81b40d7dc0ce027ee06f033e502280976819404bb40ca045d2065022ed0348196f816c037740b604bbe05d02dd902b805ef81640af6c027cc0b76c0aff407a01dfa03d016fa02d00efd02080f6080f403bf407a03bf407601df407602d8203d01df901c8067c80e4053c80a4033e40820398203900cc101c80a7c80e406fc80dc033c80dc05304072037ea025,0x78c076a07550740072b071606f406d206b0068e066c064a0628060605e405c205a0058b05760561054c0537051604f504d404c004ac048b046a04490428040703e603c503a4038303620341032002ff02de02bd02a9029502810260023f021f01fe01dd01bc019c017c015b013a011900f900d800b7009600750055003500140000)) else (if page < 12 then (0x4041820ae03c01c00c002e80830415007c03c01800510106082a00fc07c03000a2020c105701f00f006001779037c1a80cf04f824a5c06e01f00c005e02a0135f810007f03d01d80bc03eb802000e206c03401400616803801a40cc06402400a3e01820a303c0107a01c5c147bc0be050027c134096f107083501a20c5051f0837c1a80a304fd102481140860426a83141780b8051f0830417c0bc05c02c0081c20de06e03601a00c1e28134093ea0e506afe83e41ebde0eb055fd83bc1d7f60ed075f783b41d7de0e7053fb83bc1cfee0e9073f903a81cc0e405179828fac147ce0a3eb073f2828f741b609bf706b825fdc1b20d7d50628257d41aa0c5dd06a8257d41ba0d5dd06a8317641aa0c5f206d03581a8092db06bea824fcc1abb60d5d706af203501980c80628213f41820bdc105e82770417a0adc105e82efe41820b9c105c8267041720a9c105c82dfd01780b80590290129660a5bb05b82cf9414a085ad0528216a414a085,0xb570b000aa90a5209fb09b2095b090408ad0856081a07f507ac0763072706eb06af0659061005ed05cb05a9058705650543052104ff04dd04bb047f046a04550440042b041603f403d203b0038e036c034a0328030602e402a80293027e02690254023f01f601d401b20190016e014c012a010800e6009d00880066004400220000) else (0x2e8169c13c01ee046ed07001836d1abc1ac0d402b0153581a1c19c04eb5057f04e0072d415fc130018e58717073019b961c0c1c8064e2c6ed0720193581a1c19804cb0009204502181080120050018009600aaa09204800480215f8aaa09200976a39f83c81e00720387563a083c00e1d58e5a0ea0355540450210014004d1065d0640123b483f81f007e03c76907e03e00f8078ed60f803c76a3a083c80e5da0e7e0f203975707901cb8a0ce02071409c040e202eb8803ae202db88036ed60fe03f76b07e01f38a1bb7811b6f581a27571a1f44197f4319772f18df2e18d71b17ef1a17e6fd174efc1746e816a6d41606d315fefc08003f81f40dc05e01d80defc08003f81e80ec04f01f5c416e07903a01c40dc05801f00dc06002f0155f810007f03e81b80bc03e01dd0010007102080f80780380100046000e106082f81780b004cf141980c804e0240038010f907903841b40d90497e83c81c20dd06b024bfc1e40df06a027c125fe0f206f835019e0929d01e807c03c01d80a8035dc0be05802bc14c08ef406082ec16e0a404a5d828813e09b0430212020c104c01e00e006000c40418209803f01e00c0018,0xd760d440d120cc60c940c620c300bfe0bcc0b9a0b680af50aa90a770a2b09f909c709880956091708d808b30881084f082a080707e407ce07b807a2078c07670742072a071206fa06e206ca06b2069a0682066a0652063a0622060a05f205da0576051f0487042303b2035b030402bb0272022901e00189014000f700ae00570000))))) else (if page < 19 then (if page < 16 then (if page < 14 then (0x75638185c0100071036014008a030017d1027c12409104782133c14409f049023c1090007e83d01e20dc056e6032017409801d00638a0cc06402b815002e0147140ca04de806ed03501980c9c08d638a0a9051024812208a044f203301900c504acb80dc03e01b80c005e02a014d68288124091046821ad30270039698130018e283e01980c804c01e0031c507e03e01980c803e01e3b817c0b005782a811d9809c0480234114084aa800a0030012700f403b55010a00a0037883841bc0dc06c0283f81f40f204f02680ec06f780b005682a814808cce01e80b7880c105fdc010007103701a009a0309601c40ca03c01800b40552e03700f806002f011df010007d03d01c40ca03cb704001fc0f406e01f00f007603701800bc05401af406c01f00ec06002d0150090035c409b01fc0ce03e01c00bc02dd58e2e0ea07301c40de02f9601c40ca03b01780b7ab1c0c1c807903881a80d3bb0d5f7803e81e40e204900cff03c81c80e206e03401900bc05402800f8076030011004bc81c80d4069014808802400a0030012000fa07a03a01c40dc06c03400f00610007f03d01d80dc03e01c00dc06402600b4001fc0f407603700f807803b015006bd01b807c03c01d80c005e02a013006be81e80f207603881b00b003c01c7f03e01ee0e606b7e03ec1de0dfe406a03301900b405602a00880256903901a80cc0640115e40e803c01c00c8048014be81d007803801900900293b03a00f007003201200525e07401e00e006402400a4a40e803c01c00c80480148881d007803801900900297f03a00f007003201200531b17e416c036c6c5f905700bafd174415802cbf45d105400a32f18d417403aba45a9051008ae8169c144022,0x139f131f12d6128d124311fa11a311801141112910d3109710330fea0fc50fa00f490ef20ea90e600e2e0e0d0ddb0d920d3d0cf40cd20caf0c580c010bb70b600abc0a4d09e90990094608ed08d5088b07ce075206d5064b05ce055204e304a70478040903bf0368031102ba0263020c01b5015e012c00fa00c80096006400320000) else (if page < 15 then (0x6502a813408e046022fe81dc0ec07583281550007c83d81e80d805c5f010007d03d01b00b90007e83e81e80dc05e7c03641ac0d406402625006801800a404c008bc02000f20760340162f81600af055029811d2c03600c005a02a0064001c20de06e03601410007083701b00d00507403601a00c90630223401600a00488238111a00b0050024411c08cb0050024411c08c0444001f20f4074036017190098048022410c084d805c02801320940444001fe0f6077037817d0007f83e81dc0de05f6f02f814009f04b023af814009f04d025811dbc0be050027c13408eb805802a414c0a40447402e01600a90530293e01e00e90730390191f00f007483901900a8f807803a41cc0e40545402601200890430213c01a20ce0660320121f80f007683a81c80ccec05e02c015a0aa0467602f01600ad0520233b01780ad0550290119d80bc05802b41540a4cc056027011a08a0426602b01380900468213f01e00ed0720330159e00ed07503901980acf207783a41c80abea05d02b015608aec06082b415208c8003f41f40ec06e7f83841b80d8060827f8a0d5057024005c0108003c41c20dc06c0280123c506a82a013802800e740381de010007903a01c40ce0378003e81d00d603b01800b40492e01f00dc06002f015004400fc505b80df601700a004c82581296c09001b00437817c0a2050027c12c0920448213fc1e40e106f8350125e40e106f835019e092f2077039017c0b005782a41440920470213c81e20ef07202bc1450007f03d01c40dc06c03401780a003ee202cf8a0bb01dde010007d03c81d80d0038,0x124b120211b9116f112510db109210480ffe0fb50f6b0f210ed70e8e0e450dfc0db30d690d200cd70c8d0c430bfa0bb10b680b1f0ad60a8d0a4409fb09b20969092008d7088e084507fc07b3076a072106d8069c0660062405e7059e055404fd04b3049b044403e1037d035a031102e20272022901e00156010d0090007a00570000) else (0xda05d027013608afe07e03ec1b40bafe07e03ec1d40dafe07d83a81b40bad605b026012e086d404e026012a084e2033c09f0007f03d01b80bc04101f00f007003001068032018a0c1050026012e0910470232e810007a02080f8076030010006802b1d05d02000f404101f00ec06002000d4e817407f02d80f807603200ecb008202d015009003a011bc02000f207603881940717804001e40e805f02b80e2300370100064028011003df010007d03a016c07601d9701b807c03001780980172c03881b007602f01680923807b02d80f004001d00a70830417c0b805782b40817e04001fc0f4076037017afc08003f81e80ec06e01f5f010007d03d01d00d803cbe02000fa07a03a01700791c02e00f003a01a00a00325c06e01f00c005e0260074a00d003801800a404c0249601b007803001680a80492c01e00c005a02a01200325006801c00c00520240044b00d803c01800b404800cbc02000f207603a01a00711002800c002200e0060022fc08003f81d80dc05e01f5f810007f03d01b80bc03eb802000e206e03601a00a17004001c40dc06c03400c2e008003881b80d00500185c010007103701b00a00309701b807c03001780a801d1002800c0040011007002220050018008002200e0064600b003801000640280088c016007002000c80580291801c008003201600a00223805c01e008003a0140064400a00300100044018008ee06082ec15e0ad0475702a012007102080c6000f907b03d01920b8e106082f815a0a90204001fa0f407603701770007e83e81e80dc05df082f813e09a04b023b3815c090047822810dfc0f007783a819c0aefe07803bc1cc0ce0576e02f014009d04a0232000fd07a03b01b80bcf005882b81580a80487402e01600a90530223a01700b00548290111ec0ee074039c18c0a6,0x14c014841448140c13d013941358133512ab122e11b1113310cf107810210fca0f730f1c0ec50e6e0e170dc10d6a0d130cbc0c650c0e0bb70b600b090ab20a5b0a0409ad095608ff08a8085107fa07a3074c06f5069e064705f00599054204eb0494044b040203b8036f032502db02920249020001b7016e012400db009200490000))) else (if page < 17 then (0xfe07802f81600af051eaf05181cf81828f811abc0b405602a70236183540b4056fc07803a81c80bc05802b41540a4be02000fa07a03c8170079d00dda0a3bc01e40ec074038816006fbb0027c406c83541820a4f4060828c13a0998e00f004001d00d0064019ac019c0ae02700bb8419c0c10580102fc08003f81d80bc04f01b80bf8a13a03d00f807803b01b806a5c07f03580f806002f015003ad810007f03d01d80dc03e01c00dc0640269b02d80ec03e01c00dc064007e203040837804001e40e807102480665007103380dc0600290125000fa07102080f8052020e204b80e206701f00bc05bc20cf058026412208e0465c0100071027813405e02d9601f40e203b01780b40532801b80c005a0290130022f007f03c81c409203700cdf010007d03a01c40d603bc105f02ec1520a00488103d81ce0be05b82c81520369600f006002d015004400b7804001e40ec07402480e2f207602f01600ae04600b5fc0f405e02e016c09401abe01fc0fa07903881340771c03e816c07602000e8052fc07f03e81d80bc04101ddc00fe07d038814005e02de805c02c01520a4043e6032016c0a801b00a35418a0bc0500274135fa0f907403841920c1be01fc0fa07902e00ef401600a004d8244117c403f81f40e202f016dc02b41520a60488222300580208074032008ff07e83b81bc0c105dff83f41e80e106d82f30416e0af05502a411dc20c105d82bc152040d505b02a0082039d505b027006c01cd505b026006c018fe07b83981ac0b6e605b02a014e086ba05702b015608aea05d02b81580abea05d02b815608ae405602a014a084f807b83981ac0b6,0x12c012771252123a11fb11bc114c10f510d01079106110240fe80f910f520f160eb20e4e0dea0d600cfc0cd90c820c2b0bd40b7d0b270ad00a790a2209cb0974091e08c80871081a07c3076c071506be0667061005c7057e053504ec04a20459040f03c6037c033302ea02a10258021c01e001a40168012c00f000b40078003c0000) else (if page < 18 then (0x23005802480e004001900a0047a01bb40fe06f032013f5783c80e406a033019004400a0030012aa00bc02200f0025802780c005202000c805002200ced46af011cb809e03e01d80c005e02d013702357804f811abc0e710028013c060029010004400fda8e075e0a204f824811e084e060e403901a80cc064ba00ae04c00b80313a05d01fc0ba05b01f00f0076032ed407203501980c805a02b0152aa04b82500ae03280f807603801b80c005e029008f6a35781c80d40660326b102d01580a95c0a3027804401fc00cc064028c0c1abc1fc0a303881bc0c97c04001f40e804d02280f001bc08d5e07f02f815009f980c8051827803dfc0be05c028c13e07e01b00628c1200650085182780ca01eeac71705181c40de04fe820fe05181fb57846014605a01c00800320140045601b008803c0170050018009fe0cf057828c13f1002780c00400110060023d01780b80518270131c4051f1023a0a803400c005202000c8022f808003e81c40d605c01df0235781e40b405900cdf010007f03e81b00b803bd5c0e10688138099fc0f0070028c102041d5c0fd051807402200d9401c40ca03801800a4011d00e2a0a303881bc05fc20cf05f027c12c091d5c1c5032eec02d01580a97e01d00e705c02dc1600ad01463605b02b806c02ed120cc0266ae0660132fc02b00597e0150028d5c0ce02765c05d00eb1a02d806d8d015c02ed0c0c80246ec06d03580b4056bf40ac05400b0051c581c80e0032018343833819804e0266b0067033009c04c,0x116210fe10b210320ff30f840f5f0efb0ed60eb10e4d0e350dec0da00d610cf00c8a0be30b970b650b290aed0aa10a3d09f109b50952092308f408a80876080307a10765070e06c506af063e05e7059b0544050504bc0470041903cd0384035f032d02c702880263023e021901f401cf01aa01850160013b00fc00bd007e003f0000) else (0x1c407f03c81e00ae056026010007d03800c0031bb43880fe07903c015c0ac04c02000fa0700180062aa00a403200a004f57358eb1011eb1009f1026c06702b80e005e0169601f40e203b01780b4049d58e0607d03881b40cdfc0cc05601f80fa071036d001c00c004001900b005002200e004554088014006002f0100074022008ae04001f40e205002780f807603001780b4023fc0ac04e02600fc02c00af6a3a01abc2f808003e81c40d406602e00f38807f03e8082f015a0aa0548244119c08d0e0ce03f817c0a92e03881b807c03701780a80538d015c0a801b809f1b174415c0a801b809f1a02b815803b015f5638187101f00f003f81f6bf0240021c407903841bc09f04c824b901c00da06a033019009802c0117903c019807d03801b40d40660320133811abc38817e0be02000fe07d03701b00c18d01820b101700b2000fe07a038819c07c03701800a4011c4079038413e09d048710232030016809004001d00c8032aa00a402200a004d54088021010007f038817809e04d02280c00400110024001f40e206e02680c004001d008e682f01600ad0550292e008003f81c40d804f0180047ab1c0c0fe0710378192aa006402200a004f903841ac0c505d828013a09a04a024b841b00cf06282f81760b8051027c132092d6065d0e2813009174014409800c5f010007d03981b00797004001f40e206e02680c00237e07f02000fe07d03701800b405402700f807603700f004bb51abc0fa071036819a5003801800a4046008e406002f81680ac0540270078025d00d5e17e03f81f40c8054027810407755009a011006801afc08003f81f40dc05b02780fbb5169c14405a02b01539f1bb6f808003e81e80d206501e5f810007f03701ac0bc03b01bdf810007f03e81b80bc03b017f5638185f81fc08003f81f40c805e02780f80770007c83d81c20d505c7903841a80be05d827c13a092047554027804401e004aa8110028013c08a0300100044019da8d5e06a03301933019006a0330190098048,0x16fd166515be157f1567154f153714e01489143d13e7136b12f81261120b117e114e110510b9105510160fca0f8b0f320f0d0eb60e470dca0d3d0cfe0c810c370bc60b870ad30a630a1a09b6096a092b08ae082407e507b307690705064605fa05b0054104c10482041e03d203ba036302ff029b020101b701470108009500560000)))) else (if page < 22 then (if page < 20 then (0x8003e81e40ce03701800a40490007d03a016c07c03b0150076fc08003f81d80dc06b01f00eefc08003f81f40ce03b01b80befc08003f81f40ec06e01f00ee5c03e01d80c005e026008802efc07f03c81c40dc05e01f00de000fa07402d80ec04001d00a4b80e206b01f00ec06002f00772035019805a025009002800dc80d4066014809402400a0034001e40e206e03280ec05e02dfa07903881b80a00490180066f808003f81f40e804d01dde010007d03c819c06e029e204b80e206b01f00bc0532c03e81ac0760300168092f808003e81e40d603b016de010007d03c815c06e019bc02000fe07903a01a006fb00c805c02a014009904a02401094003e81c408203e01c008002397017c0af054824411c08b01d00dae008003881b80d804902280c3c81c80cf06082f815e0a90510248109e40e4067830417c0af054828812408e042460220049022810406002d0100074032011f005402000e206e024811408203e01e00c005202000cf903b81c80c105f02bc1520a20490238109bb00fe05f02a013eaa0440120084028013c08a0300168080032011eac7030b803c010007f03e81c40a004502080c005b00071036012408a03801800b404001d00c80479f83f81f80f204081c40830007c83c81c80d806082f816e0af054828812408e0424001820be05c02c013a0919e04902280e006002d014808003a019008c001c20c105f02e016009db802000fa071034013c06002dba05702b015609bff07c830416e0a3dc05001f00c005e026010004401c0089403c819e0be05782a814409204201c40ca03801800a7c81c80cf05f02bc1540a6051027f811abc38817e04001fc0dc05e02a00fba01bb40fe06f03200beaa07100dc03e01800bc05a02a0100074032017e201fc0ce03801800bc054016e806ed0e202000fe071032017805a029d620f00385d00e203c812401e00e0042fd02b015007102080c6bf024806e01900b80280092e03881ac07c03b01800bc04dac40d40660327903c014409c04901c00d406603200725c07103700f806e02f014803b8806e03600bc05a0298003f81f40e606e03600f8079f40e206501e00e006403001480980290007d03d01b009a03c01800b404801dfa07a03a01b007803801900c005a02401080778808003f81e80ce04f01f00a402dc404001fc0f407103380f8052016,0x1ab81a5519f2198e192a18c6186217fe179b173716d51673161015ae1557150014a9145213fb13a4134d12dd1279120611a21125109b10100f5f0ed50e960dfc0d550cbe0c650bb30b5c0ad30a7c0a1809dc09a009240872080207820736069c063805b80593053a04ee0495043103ff0382031e02d4027101f5017800e200710000) else (if page < 21 then (0x23807d026808003a014008f1426c07602080ec06e016bc01fc0fa07902c00e006f7804001fc0f207402c00def808003f81f40e806c01dc700fa04d016808003a0148c01600ae03701000640295541fc0ac04901f80595541e00cc05101c00991c03e813403a019008d5507f028813007e00c4b00fa06501800b40552803c81940600290134a00d003701780b40537c04001f40f4065016cb006002d015007400b7803f81f40f204901bdd007e02700f801ce7e0fe07e01f80f9cfc1fc0f003f01c3a083c01200700085d204e0240038010e203c813e09d048dd204c0240030010ba409c04c0070031da80d4066032004ed3833015c04c01755507e02b80f802eaaa0fe05701f805dcfc1f80f003e01c3a083c015007001455507f02a00fc028ba00fc04c01f0031c4078838418209fba00ae04800b8021aa0c105e028c0f1d00c105682a414d7401440900085d00510270039e40ba05b02cf880e106082c2e816c0b30197083501a20cf051cb00e4071035019807803001680a80440120050018009e008003e81e40e206c02780f006403001480900297608003e81d00e206e03601a007c03b01800bc01d4e06702000fe07d037016c09e04d02280f801d7804001e40e806803001680a804801c0060025d58e0617c0bc01f40f207603880ec071550220084028013c08a03001000440110007103701a009a03e01800bc04c00ee806801e00e006403001480980480148003e81d00e206b01f00ec06002f0074001f40f407103280f0070030014809bc81b80ce03e01b80c806002f015005a800f006002000e80680280110070032000fa07a03a01c40dc06c03401400797809402000f207603400c0052008bc04a016e08003c819406e030014ff03e81e80f205c02780f8078037fa07103400ec07002f01680a404d7c09602000fa07a03880ec05e02d8002080f807002d00e8068028011ba04001e808203b01b80c0054020,0x15fe15a7155014f914a2144b13f4139d1351130512bb126f122511db1191114710fd10b3107410350ff60fb70f780f3b0efc0ebd0e7e0e3f0e000dc10d820d430d040cc50c880c490c0d0bd10b9f0b6d0b3e0b0e0adf0aa309f1094d08a90811077906f9067905fc058005030486040a038e031102a0022f01c0015100e000700000) else (0x1d00bc05c02b41540a90520248122086bc04a010007903b01c4070030014809a600fa079038812407002000c80580110007903b01d00d003e01b80c804c0168003e81c40dc05001f00ec05e02d0074a023009801800a404c02000c80580230007903881b00ca05001e00c005a02a8003f81c40ce05e01b80c005e02adc06602f01580a004a024011a08bfe07d03d01c409a03c01680a403b0007f03d01c40ce03701780a4049f40a004d018008003a0190088023ab1c0c2f807f03e81d00e206601dd54028013c07603000e8064022009e205f825c08003f819c07c030017f903841b00bb05b828813e0990497903841b00be05b828813e0990497d03881a007003001680a4018008bf03f810007f03e81d80d603b017de025008003c81d80d0030014809a000f207603a01a00600290130092e20b604001e40ec05801f00dc02d5008003c81240600290120080033e00cf03f81f40e204f01d80bc05bb807c03b01800bc05a0240070032000fa07a03a01c40dc05001680478812c08e00c005a02000e80178808003f81c40d602f0168092aa01f40e204d0180074032011aa812801800a404c019005001af812c04001f40d603b01800b78808003f81e80ce03001780b6f808003f81f40ca04501e00ee5c07f02780f806e02f01480465c06e02780f806e02f01480463009802f815c06e02000c80538808003c81d00ce03e014805b3019006a03301900980480117101f807f03e81e40d805801c6340e202b815807f03e81c406100079038812406002901000665c07103380f806e03001780abc81b60cf06082f813e09d0477f03e81e40bc04902080ec06ff008003c81d80ca030014809aec0fe07903880ec06e02f014cbc06002d015008003a01a0067c03c01d40d406603201500457e03880c1049024405001e9b02d808203b01b809802d7004001c40ce05001780a7880f2070833413e09d0494b00d8030016809003a011f006601c00b405602a0133c019007003501980c8048e203c819e0c1056827c13b0007d03d019406002d0155f00fe07d03a01c40d603c9701fc0ce03701800bc0555541fc0c804901f80900229401a006e03001780a40497e03f81f40dc05e02080ee3803b0100074032011005f100fa07903880bc05a029,0x19c9194c18ce185117d4175716d9165c15ec157c150d149d142e13bb134812d7126711f71188111710a610360fc50f550ee50e760e060da20d3e0cd80c720c0e0baa0b460ae20a7e0a1a09b6095308ef0889082607c2075f06fd069a063705d30571051804c1046a041303bc0366031002b90263020c01b5015c010500ae00570000))) else (if page < 24 then (if page < 23 then (0x4a00de06701c00c0052024e8070235785f810007f03701900bc05401f00eee008003881940a00450186f033c18a0c105c02dc14409f04c824a000fa07a03881940a004501e00c2000fa07a03881b80ca04501e00c35885f810007f03e81c40c805e02a00f805fd00e046af0bf02000fe07b03b81c40c805e02a00f806ff20e406082dc15e0a9051024811c084020f4035783c019c0c804001fc0fa07003501900bc05702a014009003e0077803380fe070037819005fabc2e00fe04001c40d805002280c005ffc0ae05601f80e206f03200b2aa04400a004501800bc0400110078032e803701820a204600700319c0ae03f81c40de064ba04001fc0fa04101d80dc06002a01076a35785c010007d03881b80a0030014f903b81c80be05d82c015e0a20490238109fc0ce05701f80e206f03279039019e0be05d82c015e0a20490213c81c80cf06082f81600af0568288124084e8070235781fc0f60770320150077280328114070030014809a740ba03f81f407c03c01d80c80558d016c0ae054009fb51abc10007f03881b80c805e02800f8076030017803a5807d03880f006002d01500a65004501c00c0052026002fb839c17c0b0057823ba01abc2fc08003f81f40dc06402f015007d0007903841b80d806b03301820be05c02a413a0940490213b51abc0fe0710378192000fe07c83841b00cc06403141700a004f82675783f80e206f03200be000c105f02e015a0a90507141fc0cc06401c40de04c017f6a0bf03c810007f03b01b80d4066032015009e03eee075830417c0af056823b5783f80e206f032013f8a83f81f807c03881bc09ffc0ce05701c40de064017f1507f03f00f807103780bfb51abc25007103500e006002f0148022a0130080034016009204101f00f00600290100067f81900ae024010407e03b8003e41e00e4066032018a0b80540212000f907803901aa0c806282e0151cfc1fc0fc07903c0102041eac70307303900cc064be82000f207403400f006403001480900332006e02800f806e02f01480800320110074801b80a003e01d80bc05a02000e804401d7408003d010407603701800bc05a020e806ed0e203f810007f03e80c005e02df2078839017c0af054828812408e0424d82500b603b00f806e0300148098011e008003e81c40dc06801c00b4052008eac7030b803900fa07903881b80a0030a8034014006002901200800320110077f034013c07603801b80c005e02d014c001c40dc06c02800f006002d0120032dc10007f03580f007603701800bc0350007903b01d00b0038010006402c014,0x1d631d0c1c721c1b1b9e1b2e1abe1a31197d18f3180b17b5173516d2165215f915b0153314b3142913d3135612cc1259120211911152109e103a0fe30f9a0f0d0e4e0e020d6a0d1e0cc70c630bbc0b660b1a0ac10a6b0a12099208ee0898081a07a907500704067905ef056504e8046803eb036d02f0027001f3017700fa007d0000) else (0x9b02d80ec03e01d80e006e0268003f81f40ec07402f013408203b8003841bc0dc0648314141d58e0617007202000f2071037013c09a03088014006001d0088038011fc0f207102480dc04001900a004758197438a005ee06282f81760b005782b414409201d7141aa0ba0260120075bc0cf05f02ec1440a004f8264124084d505b02b808203ffa05f02ec15409a01d7083781b80d8067827c12397c38a0d5ba00d506283041760a204f8078039c506a82d815c0360175d007f83c81be0d4049007bf81740b6057010407f7804001f40f206802c00e31a02b8158041018fb83981be0d605f82dba01700b005682a4111740144090037014009e03e01b80bc05202000cf030bf05f02f00e403f81f40f207203201780a804101f00880257c04001f40f206c02e01062007102800a4040019008803b58197438a0558003f41d80e4066032018a0bc0427c03b01c20cc06283041780b005682a4144092048c400a004101800a40320110064001fa0f907603a01a80c9060824b5881e40b405900cf101fe0e10608283c01c00c005a02a010006402c011002d540e204640f6030017808003a019008f402ec1700ad0548290124091d0e0ce03f81bc0c802fe2a0fe078033815c06f03200bffc1fa0c105f02e01600a0cb80ba05702b0057e409204101800a404801d00ce082dc14609f04ceb103f81bc0c802fce05b82b81580a804001e40e206501d80dc06002e00e8066dc10007903280f006e03201800a402974014409804900dc04401700500138183c00e4070d5c1c5002f0307903c01c80700326b032e87141abe40e405b82bc1560a70510248109abc1f807103681980c802db00092045021810802f009004401e004c680f9064830415c0ad01b809fc81e00cc064031415c070037813c098045fc07c83c01820920388104060020f207703901820be05782b41440920470212aa013c05e00f00255507e02a014409203e00a2000c105f02e015a09f048f403301820b805b02b815207d03881b4098036ec06082b41540a99601f409a03c01800b405200c8003f81f40e806e02f013407c03b,0x180417a0173016d9164c15f51586155414d7148d141013d4138b13351310129d125311fa11b1115a111b10d210890fef0f210eca0e660e340dc30d1f0cbb0c4a0c0b0bce0b530ad30a700a2409be0968092908c7088b084c078e0711069e066c064705fb05c9055905000480041a039003200296025701fe01a7011000d400700000)) else (if page < 25 then (0x17e01580a802080c6800f0054028c10004101f00f0070020008e082b41520a38003841bc0d50628283841820bb051828413c041fe07083541820a304f0107f81f60ea06f82ea000e106f03401920a30507f03e01e00a30408107a083e01e00a30408106000e1067828c14004ffe078028c12008102080422005002080b404001d008803b7607140b4056f106082b4147f80a3fe070028c0be04f8003f81f40f407902c013c07c03801bc001c20de06a034019e0c10518277c0146090028813f401820910470230111fe0c1051810002200ff004001f40e206e02480b4052019b802b81500a304802000e206e036013fe81c40dc06802800c00520260047802b814606f027f14051f1507f03c014606f027fd027813406002d010007402200ebe02000fa074036013403b0007d03881b80b8050026812806001100657028c12004f017804801e004c680ae0540104063ae0c905c028013e0990444001f40f204d02080b404001d00a4001fe0fa06b82f81460a004f826af811c04001f40a204d02280f004001dbf82e810007a02080f807803b01c00c005e02d00ede026c0b604001f40f206701f00e006e032be05802bc14609e0484b00fa04d01e00c005a024008ff835c17c0b7051827e5807d03580f006002f0168092fa08003e81e40e204101f80c005c02d014de010007d03c81a00ae038be02000fa079036016c083e00b0050024411c08003e81c40dc06801e00e006002d014c001fe0e106a033c1820be057828c0837c04001f40e8071026810403bc00a303881440237804001f40f207103380e004fd0025c0a302780f806002f014804a000fa079024811408203e0180074033ab838a0d5f006082b814607002080ff8a08003c81d00e206701f00ec070037017f8028813009003801a80cc06401080779f01a80cc064ed46af0e203e01e40f004001f40f6079035019807003001680ab880fe05882b012208003f01f408002f0160098011c509b017c0ae04101d80df8810006082838a0d505e02b014009d04a02401097809402000f207603380c0052026,0x17b1177216e716b8166e161815c21586152f14e6149a145013fa139613641335132012e4126711f611ba1171112810b8103a0fcb0f8f0f770f2b0ebc0e650ddb0d780d390ce30c730c020b840adf0a540a0b09a7095e08fa086f081807c107030685062105e50581050e0491046c0416038b030e02dc020e0169011200e200710000) else (0x2e00fe05182000fc07103701b40d205002080a6820d405182000fc06e028013c023fc0f005782b414609fa3030df81f20a304001fc0bc0410085181fc0de010ff07c828c13e040f9051828413f70080038014608003881b80a0041008c401980ae05182600a0011006741078028c0e14609e04001b809e011880334146050027804788033d62073bd051d7e051d54051ea032414609f04e8266b0146011b803e01500a304001c40dc050020ff02dc1460a004f8103841bc0d005182832e04b81740ae05601b807c03000756028c08203da3018d6828c0e0028c0051c401e00a3038013c06000b88040015c0a8051827c09e0300088032000ff07703781a80b7051827ec013c092041018008003a01900880332e85c01f00a303881b80a00410185182467412c05d01fc0e206b01f00f0076030016ce817403e01e00ec054013de06d03501460a004f827013208eae051827808203fc1054028c13e04101cff82f01760a304fd18087f81f00c105b828c13f820bb051827c13b740a304e010407bab81fe0f606d830417c0a3d5c0f807803801820b6057028c0fe07203701800bc01200751807ee008003c81c40dc05001800a78014609c04c018002b0007a033415a0a3f9060828c12997414608003f81c40dc05e02800f806002f00765d0b8028c100071037014009e03001680a7f815c0a303881bc0c9fe0e0060828c0c003a,0x10020f6a0ef90eb00e9b0e370e080dcc0d9d0d1f0cbb0c890c400bf60be00bc80bb30b9b0b830b3a0b180aa70a5e0a2209af0980096b093c092708d0085207ee077206ff06ea065f06080598055c051304d704c20479043d040103a802e702d2026e022501e801b9011f009200490000))))))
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
noncomputable def rootMask (i : Nat) : Nat := if i<8951 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank) i else 0x100000000000000000000000000004000000000000000000000080000000140026200000100020000020000000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<8952 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<8952 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<8952 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<8952 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<8952 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<8952 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<8952 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<8952 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<8952 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<8952 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<8952 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<8952 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<8952 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<8952 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<8952 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<8952 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<8952 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<8952 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<8952 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<8952 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<8952 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<8952 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<8952 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<8952 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<8952 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 55, refAt (1600+i.val)<8952 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1655) : refAt i<8952 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<8952, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1655) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<8952, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1655
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcc70070c07e401c308710070c33a401c30cb90070c1ad401c304070070c18e401c30c150070c2e8401c306350070c058401c305e50070c18c401c30c130070c0a8401c30cc10070c18b401c3041d0070c0b4c01c306290070c306401c306270070c017401c306250070c23b401c30cb50335402ae19ce00ab843d802ae0dde00ab831d802ae0c6e00ab8319802ae199600ab865d802ae196e00ab8655802ae193a00ab8648802ae117200ab82af802ae015600e1817f80386061e00e1833480386063600e18194803860c4a00e180fc8038619c600e18313803860c5200e18316803860c6200e1831a80386173a00e185e5803860bca00e1815080386198200e1818c803860c9e00e184ae8038605a600e186348038601c201c381208070e10fe01c3810d8070e19d201c381888070e194201c381898070e197a01c386428070e02be01c380dd8070e017e01c386728070e015a01c3864d81a3201c30c910070c32ac01c3030f0070c32dc01c30ce70070c0c6c01c301f90070c22e401c3087b0070c1bbc01c302ff0070c157c01c30ccb0070c19a401c306250070c189c01c306290070c18b401c306310070c2e7401c305e50070c330401c302d30070c2f2c01c306350070c0a8401c3095d0070c193c01c303190070c2fcc01c30ce30070c32ec01c303150070c02bc01c30c410643402ae19ce00ab845c802ae05f600ab817c802ae196e00ab8630802ae189600ab8663802ae015600e18326803860c9e00e186248038601c201c386748070e11b201c380e18071e02c201c781328071e04c601c7846b8071e054e0c6a80e1c312c03870c4900e1c339c03870cb700e1c21ec038701f900e1c337c0387036500e1c19f40387042300e1c109c03870c5f00e1c326c038706b5064940586117201618327805860abe016182e2805860bee0161832680586198e016186748058611b201618625805861892016186558058618b20161865b8058618f6016186738058619760161864e8058618c20161843d80586198601618150805860816016181b2805860cfa016182118058607f60161821380586080a0161862f80586016e0161855d8058616320161835a8058619260161802e8058606fe016182eb805860f560161843480586115603b68070c339c01c30ccf0070c32dc01c30c910070c318401c305570070c0fe401c303f30070c335c01c302a70070c070c01c30c6b0070c28e401c303f70070c07ec01c301fd0070c1fd4191100ab8663802ae19ce00ab8666802ae0c4600ab843d802ae0dde00ab8667802ae196e00ab8655802ae192200ab8630802ae0b8a00ab82bd802ae0aee00ab82af802ae0aba00ab82ab802ae015600e1833f80386119200e181fc8038607e600e1831480386038e00e181538038618ea00e18316803860c6200e1831a803860c7200e1846a8038619ae00e1833c80386145600e1838680386054200e1862d8038604ba00e1849c803860db606ce8055c331c015708b90055c0bec01570ccf0055c32dc01570c610055c16f4015700ab0070c0bdc01c30c6f0070c22b401c301cd0070c175c01c30c890070c337c01c30a390070c322c01c306eb0070c179401c308270070c09b418e100ab8663802ae19d200ab845c802ae05f600ab8667802ae196e00ab8655802ae18c200ab82e1802ae0af600ab82bb802ae0aba00ab82ab802ae015600e1849c803860e7200e183678038605ce00e18159803860db600e1864c8038601c2016182d080586050e016182d9805860bc2016183fc8058604b607768070c32dc01c301f50070c22e401c302fb0070c0be401c30cbb0070c16f401c305570070c167401c30cc90070c038402c30cdb00b0c053c02c30b7b00b0c320c0f6100e1816980386183a00e182f283302015708b90055c0bec01570ccf0055c32dc015702590055c0974015705e10055c02ac01c302d30070c307401c305e50660402ae198e00ab8674802ae015600e1866780386117200e1817d80386196e00e1812c803860bc200e1812f8038618f600e1817c80386197600e18630803860b7a00e182af8038601c2016185bd80586190601618662805860f62016183d9805860bae016186448058605ce01618171805861916016185e181baa01c30ccf0070c22e401c302fb0070c32dc01c302590070c178401c3024b0070c097401c30cc70070c33a401c30c7b0070c328401c30ce70070c327401c3087b0070c171401c3055f0070c057c01c300e100b0c058405fb05f7017ec0a8405fb067d017ec101405fb06b5017ec02bc05fb0639017ec31f405fb0635017ec145c05fb051f017ec224405fb0c9901db40a8614560cc080b0c32dc02c30cc700b0c31ec02c30ca100b0c339c02c3087b00b0c1bbc02c30cab00b0c327402c305c500b0c157c02c3055d00b0c156c02c3040300b0c106c02c3067900b0c1e4402c300af00b0c18d402c30c7d00b0c145c02c3051f00b0c224402c3090901da4038602c200e180a780386199e00e1845c8038605f600e1865b8038604b200e182f080386049600e1812e8038604be00e186638038619d200e1863d8038619ce00e1817c80386197600e1865580386189600e182de803860af600e182bb803860aba00e182ad803860aae00e1817e80386189200e1846c8038619aa00e18659803860f2200e182ce80386056600e1839d80386054200e1862f80386082e00e18070803b205430ccf0150c22e4054302fb0150c178405430c610150c179405430bfb0150c1d44054302850150c0a8406d305bb01b4c3294117500ab8667802ae117200ab817d802ae196e00ab812c802ae0bc200ab8125802ae04ba00ab8663802ae18f600ab8673802ae197600ab864e802ae084e00ab81fe802ae06d200ab8462802ae081200ab82f2802ae198200ab8169802ae145600ab820f802ae11b200ab8453802ae029e00ab80ac802ae179a00ab860c802ae015608cc8453c312c114f08c50453c1024114f08a70628c0ff418a30cbb0628c32ac18a30c510676c33b40f65) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x1618377805860c760161831b805860c660161845c8058605f6016186678058619960161865d8058619560161864e805861922016182e2805860b7a016182af8058605fe0161819080586061e016183348058611960161818d80586063e0161832880586193e01618122805860c4a016181458058603f20161818b805860c4e0161863c80586054201618660805860c520161818c805860c9e01618169805860c5a0161828b805860c620161831a805860c720161835a8058610e20161833780586118e016180b08070e064601c386368070e195a01c382878070e02be01c3805f8070e014a01c383468070e175a01c386168070e0c2201c385fd8070e0eea076a80b0c22e402c302fb00b0c324402c30cab00b0c0c3c02c30cb700b0c339c02c3031b00b0c07e402c30c6100b0c038402c300ab00b0c0a8c02c3028b00b0c31e402c30ccf00b0c171402c3055f00b0c175c02c3059300b0c206402c305a900b0c184c02c3029903bd4038619ce00e1845c8038605f600e1843d803860dde00e1866580386196e00e1865580386192200e182af8038618c600e186638038605fe00e18187803860cd200e1818d803860c4a00e180fc803860c4e00e18314803860c5a00e1831880386173a00e182f2803860bce0cc08055c339c01570cbb0055c32dc01570cab0055c327401570c910055c22e40157055f0055c15740157055b0055c155c015700ab0070c0c7c01c303f50070c108401c303670070c336401c3) (ReplayFast.packedGroup 0 0x58618c20161865b8058601c201618055805860546016186738058610f6))))
def a0 : List (Nat × Nat) := [(85,0x3f81e00a3), (112,0x1e20a3), (176,0x146010), (336,0x1c20de06a033c1460a0)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5c5005dc157c017700bb0067c0ba4019f00cf00e1c0fd40387042100e1c183c038701c700e14033e03ea00cf805d8033e05d200cf86308033e196e00cf80708033e015600cf81518033e199a00cf83118033e192200cf82e28033e0abe00cf80f48033e0c7200cf831a8033e0c6200cf83168033e019e01cd831480736039a01fb833f807ee17be01fb82f6807ee048a01fb83ab807ee0eb201fb814d807ee053205a880fac32dc03eb016100fac331c03eb0c7b00fac324403eb0ca100fac142c07dd01e9805d807a605d201e98630807a6196e01e98070807a6015601e98151807a619ce01e9843d807a60dde01e9831d807a60c6e01e98319807a6199a01e98311807a6192201e982e2807a60b8601e982e0807a60b7a01e982af807a60d6a01e9843e807a60cfa01e98328807a60e1e01e980e1807a6038e01e9833f807a6119201e98314807a60cde01e98463807a60d7601e981f8807a60d1601e9812183082038f05a700e3c0384038f00ab00e3c3184038f0cb700e3c206c038f02a300e3c1574038f024500e3c07e4038f075900e3c16e4038f05b700e3c17a4038f072700e3c0a140ffd00cf805d8033e05d200cf86308033e196e00cf80708033e015600cf81518033e199a00cf83118033e199e00cf865d8033e193a00cf86488033e117200cf82e28033e0abe00cf82ae8033e0ab600cf82ab8033e0c7200cf85d08033e0c6a00cf83188033e0c5a00cf83148033e0c4e00cf833f8033e17be00cf83128033e193e00cf81228033e0eb200cf86588033e112200cf83ab8033e05da00cf84478033e0a2e00cf81788033e014a00cf827d8033e140200cf805f8033e019a00cf80678071e14fa01c7842c8071e10be01c782768071e09d6066a805dc32dc01770161005dc331c01770c7b005dc0b2401770c61005dc0384017700ab005dc0a8c01770ce7005dc333401770623005dc333c01770c9d005dc3244017708b9005dc21ec017705bd005dc15f40177057b005dc15e4017701c7005dc18c40177062d005dc18a401770895005dc19fc0177050b005dc327c01770245005dc224401770517005dc07d401770365005dc19f401770421005dc3074017706b5005dc228c01770ba1005dc2214017705eb005dc02ec03d30cdd00f4c057c03d3061900f4c029c03d300a500f4c101403d3094700f4c223c03d3076f00f4c163403d3023300f4c07a4176500bb865b802ee01c200bb8055802ee192200bb8666802ee0c4600bb8316802ee0c5200bb833f802ee048a00bb8313802ee0c4a00bb80b0802ee198e00bb863d802ee112a00bb8285802ee059200bb8630802ee054600bb845c802ee05f600bb82de802ee0abe00bb82ae802ee0ab600bb82ab802ee017601fb8636807ee0bae01fb82c9807ee135e01fb866f807ee191601fb85d9807ee111e01fb8591807ee043201fb84a3807ee0f3601fb85ca807ee172e01fb84c7807ee05da01fb804a82ffa03eb01c700fac038403eb00ab00fac333c03eb0c9100fac333403eb062300fac18c403eb062d00fac18a403eb067f00fac327c03eb089100fac145c03eb0cb700fac091403eb016100fac331c03eb0c7b00fac225403eb050b00fac157c03eb05c500fac2f7c03eb02c900fac318403eb02a300fac22e403eb02fb00fac32ec03eb0cab00fac16f403eb057b00fac15dc03eb055d00fac155c03eb01c300fac07e403eb01f500fdc30b403f702a100fdc330403f705ed00fdc223c03f702d300fdc029403f701fb010dc21c4043706b5010dc21b404370ba1010dc224c0437021b0125c07340497024b0126c0174049b0c190126c251c049b09390126c1b3c049b059d0126c1b6c049b028505fd4092e0c52024b83138092e0c4a024b865b8092e02c2024b86638092e18f6024b844a8092e01c2024b865d8092e193a024b82af8092e0aba024b82ad8092e0aae024b865a8092e11da066a810dc3244043700e1010dc02ac0437055f010dc1714043701c7010dc18c40437062d010dc18a404370bdf010dc333404370623010dc19fc04370cb7010dc07e4043702a1010dc058404370cc7010dc31ec04370895010dc142c04370ccf010dc327c04370891010dc145c043701c3010dc07d404370cc1010dc0b4c04370245010dc30b40437088f010dc0294043701fb010dc21c4043706b5010dc224c043702f5010dc32ec04370c9d010dc33ac017d01fb865b807ee02c201fb8663807ee18f601fb8070807ee197601fb864e807ee19b201fb8636807ee198a01fb80af802fa038f016100e3c0384038f0ce700e3c21ec038f06ef00e3c22e4038f063500e3c18e4038f06b500e3c21c4038f067d00e3c3364038f01c300e3c07d4038f01c700fdc03e403f700fb0496407d618c201f5865b807d601c201f58055807d6054601f5813f807d6053201f582eb807d60b26077a80e3c21ec038f0ce700e3c18d4038f063900e3c1ad4038f067d00e3c070c038f05a700e3c1714038f055f00e3c0384038f00ab00e3c1c3c038f087100e3c3364038f016100e3c331c038f0c6100e3c32dc038f02a300e3c22e4038f02fb00e3c1bbc038f0ccf00e3c32ec038f0cab00e3c16f4038f057b00e3c15dc038f055d00e3c155c038f05ed00e3c31b4038f0cad00e3c143c038f015f00e3c053c038f01c700fac0a8403eb067900fac335c03eb0cd500fac327c03eb024500fac167403eb0bfb00fac0a1403eb07ff00fac1b6c03eb0c3900fac0a7c0e7501c780708071e10e201c7866c8071e10f601c786738071e0cfa01c780b08071e196e01c786558071e193a01c780fc8071e03f601c7863b8071e049a01c7812e8071e192e01c786188071e1946061880e1c17140387055f00e1c0384038700ab00e1c1c3c0387016100e1c331c03870c6100e1c32dc038702a300e1c22e4038702fb00e1c333c03870cab00e1c16f40387057b00e1c15dc0387055d00e1c155c038705a900e1c18440387029b00e1c1ca40387029500e1c167403870bfb00e1c07ec0387025d00e1c1b6c0d9d) (ReplayFast.packedGroup 4 0x67c22e4019f00bb0067c193c019f064d0067c32dc019f01610067c331c019f0c7b0067c0384019f00ab0067c339c019f0cbb0067c3274019f0c610067c21ec019f05c50067c1704019f055f0067c0914019f0ce10067c033c0387027500e1c071c0387067d00e1c0fec0387042500e1c070c039b06b500e6c16a4039b02d900e6c3254039b0aab00e6c3194039b080100e6c0edc039b0bad00e6c22ac039b037f00e6c3234039b00fd047b4071e0b8a01c782af8071e01c201c780558071e117201c7805d8071e0c9e01c783068071e196e01c780fc80a8203870cb700e1c0384038700ab00e1c091403870c2d00e1c22e40387064d00e1c193c038708bf00e1c313403870cab00e1c31640387016100e1c315403870cc700e1c31ec03870ce700e1c32ec03870c9d00e1c0fec03870c8100e1c10140387040b00e1c0114038700b100e1c26b403870b1900e1c0abc0387000900e1c0dfc0387040f00e1c1644038701f7061e4033e117200cf805d8033e0c9a00cf80708033e015600cf83278033e117e00cf86268033e19c200cf865b8033e048a00cf82e28033e0abe00cf83068033e02c200cf862a8033e198e00cf863d8033e18c200cf81518033e19ce00cf865d8033e0b8200cf86588033e0eb200cf81768033e100200cf80e38033e07f600cf86408033e084a00cf82028033e081600cf82898033e008a00cf80588033e0f9600cf804a82ffa017700e1005dc02ac01770ce7005dc32440177))
def a1 : List (Nat × Nat) := [(93,0x350146041), (103,0x35014609f)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe1803c80386191e00e183db8038600de00e1829e80386025600e1809080386149600e18338803860cc200e181208038600f600e1859980cba00f30979003cc1bbc00f30183003cc068c00f30701003cc309c00f306b3003cc058c00f308db003cc0d1c00f3096f003cc061400f3010103bc4006e17ca001b83198006e0c5e001b83158006e00360a50800fc164413ad001b80558006e17ca001b83198006e0c5e001b83158006e05f2001b817d8006e04d2001b81318006e04ca001b82d28006e1256001b83708006e0c52001b83168006e0c62001b85ce8006e0dde001b84ba8006e12ee001b84ce8006e11d6001b83418006e010e001b83218006e0cea001b809b8006e0cce001b86478006e029e001b84768006e120a001b850e8006e1236001b800480e62002b00ab000ac3054002b06b5000ac2454002b02f9000ac0bec002b0269000ac098c002b0265000ac1694002b05a3000ac0014002b0015000dc195c003706df000dc23ac003708f5000dc1bbc003708ef000dc23c400370b9d000dc194c00370665000dc18c40037065b000dc021c0037062d000dc04dc00370629000dc2d7400370681000dc053c00370623000dc199c14390015800280056058a0015860a800560d6a0015848a8005605f60015817c8005604c600158132800560b46001580ca8005605c200158070800560036001585ce800560c620015831680056112e0015803c8005609e6001585698005611160015833680056002a001f80a88007e0f42001f85228007e00a6001f829282e0a00370511000dc0014003706ef000dc25dc00370cd1000dc2674003708eb000dc021c0037011b000dc033c003700eb000dc054400370643000dc19040037001f000dc006c01d301550074c068c01d304e50074c154401d308a90074c1f0c01d308fb0074c13f4151900e1805580386000a00e182d28038605f200e1817d8038604d200e1837d8038604ce00e181318038604ca00e180e18038601d200e182778038601c201c780e3807360c6201cd85ce807360dde01cd84ce8073611d601cd804380736155e01cd83208073615d201cd844d81972038f00ab00e3c1444038f000500e3c1694038f05a300e3c071c039b0b8f00e6c1d54039b088d00e6c0ae4039b006d00e6c008412d501c780558071e0c5a01c783148071e05a201c781208071e047e01c784468071e111e01c780a082f4a038700ab00e1c165c03870c1500e1c1ad40387091500e1c1694038702f900e1c0bec0387026900e1c1bec038705b500e1c16b40387026700e1c20a40387078b00e1c078c038701e500e1c0acc038705e300e1c05440387099d00e1c296403870b9d00e1c18c40387089100e1c18b40387062900e1c070c038f02d100e3c0904038f023f00e3c2234038f088f00e3c051c17a501c380558070e0c5a01c383148070e0b4a01c382d18070e171e01c383aa8070e111a01c380f08070e016a01c380a38070e17a6088e80cac02ac032b000500cac3054032b06b500cac2454032b05a500cac0be4032b02fb00cac09a4032b06fb00cac16d4032b05ad00cac099c032b05a300cac167c032b05c700cac1a8c032b02e500cac0384032b00e900cac1664032b0c0300cac20a4032b078b00cac078c032b01e500cac0acc032b05e300cac0544032b099d00cac2964032b0b9d00cac18c4032b089100cac18b4032b062900cac0584032b088d00cac01b4032b00b500cac051c032b002100cac2f4c032b09ad00cac223c032b02c300cac1634032b023f00cac0784045d0161812082cca02a3000500a8c021c02a300eb00a8c053c0f4100e98055803a617ca00e98319803a60c5e00e98315803a605f200e9817d803a604d200e98131803a604ca00e9860a803a60b4a00e98519803a60c5200e98316803a60c6200e985ce803a60dde00e984ba803a612ee00e984ce803a611d600e98341803a6010e00e98557803a6019e00e98075803a60c8600e9833b803a607a200e9807480546029e015183338054601a6093c8070c144401c300050070c305401c306b50070c245401c302fb0070c0be401c302630070c099401c304ef0070c038402a307a900a8c00ec02a3015100b0c05d402c300eb00b0c291402c30bdb00b0c29fc02c3011f024e403ae010e00eb8067803ae01d60c8e8070c001401c30c150070c137c01c302fb0070c0be401c302670070c098c01c302650070c168c01c300fd0070c03fc01c3088b0070c038402c3087700b0c2f0402c308eb00b0c19b402c3064100b0c1bcc02c30ae900b0c021c173d00e18277803860a2200e18002803860d6a00e1848a803860a5a00e182958038601c2016180438058602360161806780586003e0161800d8058601d6016186478058602aa016180c180586141a016183b9805860f86016182a2827aa01c304ad0070c296401c3049d0070c041401c305270070c061401c30a7f0070c065410e500cf81628033e010e00cf808d8033e179a00cf85848033e029e00cf82a08033e16620c8e805dc2efc017702a5005dc31e405f500ab845c802ae192200ab865b802ae05f200ab817d802ae19ce00ab8070802ae015600bb805d8033e0b5a00cf82d58033e04ca00cf81318033e119e00cf83938235a01770cb7005dc058401770cc7005dc31ec01770c61005dc0384017700ab005dc0a8c01770ce7005dc21ec017706ef005dc18ec01770ccd005dc188c0177063d005dc32ac01770c9d005dc3244017708b9005dc1714017705c1005dc16f40177055f005dc156c01770557005dc02ec019f064d0067c193c019f0c550067c3164019f060d0067c033c0387067f00e1c0fbc038703f500e1c0fcc0387062900e1c0a8403870a2b00e1c316c0387062d00e1c07f4038703b300e1c18c40387037d00e1c1d14038707f500e1c18d403870bcb00e1c00140387051100e1c2f34038704ef00e1c32240387063900e1c00cc038703f700e1c1d1c038708c300e1c1ea40387052900e1c0b5c038700ff00e1c19ec0387065d00e1c09ac0ecd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x265000dc0b5400370951000dc28d400370623000dc18a40037062d000dc18c400370b9d000dc1bbc00370979000dc2674003708eb000dc190c00370657000dc190400370137000dc046c00370079000dc323c003707b7000dc01ec0037006f000dc14f40037012b000dc048400370689000dc292c00370671000dc19840037024105994005601560015817d8005605f2001581318005604d2001582d5800560b6a0015816280056003e001582d2800560df6001581338005604ca0015816a8005600360015828880056002a00e184a880386146a00e18311803860c5200e18316803860c6200e185ce803860dde00e184bc80386133a00e18475803860c8600e1832b803860c8200e1809b803860236) (ReplayFast.packedGroup 2 0x1be0236006f8377801be12f2006f8475801be0c86006f8320801be026e006f8627801be191e006f8161801be02aa006f80c1801be1152006f8506801be1836006f858e801be05da0780800dc02ac00370511000dc2f9400370633000dc18bc003702fb000dc0be400370267000dc098c0037))))
def a2 : List (Nat × Nat) := [(10,0x38a0fe07e03e01e00ee06f035419e0c1050027c120080028013c052020), (13,0x1c507f03f01f00f0077035418209f048023810005002780a4032010), (15,0xd806403041500a004c8250120084), (55,0x35883f81f80ee074039018c08003c81c40a004f01c00c0052008), (85,0xa3), (93,0x1fe0e106f03541820a0), (103,0x6af07f02000f2071028013c08a029010006402200e), (168,0xd5e0fe06782000f2071028013c08a029010006402200c), (176,0x3b81d60c105782b413e08e)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x62b000ac0bdc002b0be7000ac16d4002b02f9000ac09a4002b05a5000ac005400370a35000dc294400370629000dc006c00df05910037c1c5400df00270037c1a3400df02b90037c1a1400df05090037c059c00df00b30037c13ec00df09f70037c06cc011d00158055800560c9a0015817d800560b5a001581448005603f2001582d5800560da60015831880056173a001584ce800560176001583778005611d60015832180056026e0015863c80056054e001583208005605520015832b8005612f2001582ee8005604e6001581698005617ca00158319800560c5e001585f3800560b4a0015817c8005604d20015837d8005604ce0015813180056002a006f8585801be059a006f8040801be00ea006f8037801e6125600798314801e60d120079807081a2a00df00ab0037c169400df06fb0037c16d400df05b30037c16ac00df05a30037c164400df0b790037c007c00df00270037c28c400df006d0037c225c00df068b0037c09040e15006d82bf801b60b2e058a800ac02ac002b0289000ac07e4002b02fb000ac31e4002b02a9000ac18c4002b0b9d000ac1bbc002b08eb000ac195c002b02a7000ac1904002b0551000ac1934002b05ad000ac16ac002b06d3000ac2674002b00bb000ac190c002b0137000ac25e4002b02df000ac2f9c002b02f7000ac1774002b02d3000ac09cc002b0271000ac0024002b05a5000ac0be4002b0269000ac1bec002b0267000ac098c002b0265000ac2f94002b0183000ac068c002b00150036c18a400db08950036c24ac00db058f0036c2de400db00270036c1a1400db051d0036c061c00db0abf0036c20d400db0ae70036c210c00db0a770036c2b3400db06710036c0b8400db071d0036c198400db08970036c058400db074b05c34009e01560027811e82fb2002b00ab000ac068c002b0183000ac0a24002b01f9000ac0bec002b0c79000ac0a9c002b0631000ac2e74002b06ef000ac23ac002b0641000ac0aa4002b0657000ac02ec002b0643000ac16b4002b05ab000ac1b4c002b099d000ac25e4002b0be5000ac18cc002b02f9000ac09a4002b05a5000ac0054004f092b0013c1644004f0b790013c1a34004f05090013c059c004f0a1f0013c1a14004f023d05f6400560156001580d1800560306001581448005603f20015817d8005618f200158153800560c62001585ce800560dde00158475800560c8200158154800560cae0015805d800560c86001582d6800560b560015836980056133a001584bc8005605be001583268005617ce0015817b800560bba001581698005604e600158138800560012001585f2800560c66001583178005605f2001581318005604ca001582d2800560d0e001582c780056003600158346800560a12001580b38005614be0015850f800560cba001583428005611360015811e80056125e0014800dc02ac00370be5000dc18cc0037062f000dc0b7c003701f9000dc0a24003700bb000dc1934003702fb000dc16ac003705ad000dc2f9c003706d3000dc31e4003702f7000dc0aa4003702a7000dc1774003702d3000dc09cc00370271000dc002400370687000dc163c003706ef000dc23ac00370641000dc190c0037099d000dc1694003702f9000dc09a4003706fb000dc099c00370263000dc0994003705a3000dc08fc00370b79000dc273400370755000dc1d4400370799000dc1a2c003701e1000dc1a2400370605000dc2b440ded001582a88005617ca00158319800560c5e001583158005605f6001582da8005605f200158131800560b4a001582d1800560b3e001582ed8005602560015841a80056188a001581cb80056149e001580f2824c2001300ab0004c2f94001306330004c18bc0013062b0004c1694001302f90004c0bec001302690004c1bec001305b50004c16ac001302670004c098c001302650004c0b54001302c50004c1d240013001f0004c00540013001b0004c24ac00130a510004c1b84001306290004c144c0013062d0004c18c400130b9d0004c1bbc001309750004c25dc001309790004c2674001308eb0004c1a0c001300870004c046c001306430004c1904001306750004c01bc001301370004c154400130b0b0004c199c001300090013c24fc004f00270036c060c00db03990036c037c00db0a210036c04041885001b80558006e05f6001b817c8006e04c6001b81338006e058a001b83a48006e182a001b835a8006e122a001b82da8006e04d2001b81328006e05aa001b82d18006e057e001b800d801b6007a006d8036801e60cae0079836f801e611d600798377801e611de007985ce801e60ca600798332801e60c620079832d801e6010e00798316801e6026e00798468801e60c52007985ae801e61466007985f1801e60376007982cc801e6112200798487801e61806007980708223200db00ab0036c001400db0c150036c1ad400db09150036c0bec00db05b50036c16b400db02f90036c09a400db02670036c099400db02d50036c0afc00db00790036c267400db0a450036c296400db0b9d0036c154400db06310036c18b400db06290036c28cc00db0be30036c166400db078b0036c224400db0c030036c0acc00db00e10036c223400db006d0074c008401d300b50074c051c01d307bd0074c069c01d301930074c186c01d309190074c279401d30109054a40386015600e182d2803860b4600e1812082e3a00f300ab003cc001400f30511003cc0bec00f305b5003cc16b400f302f9003cc099c00f30263003cc099400f30c15003cc169400f302bf003cc021c00f3011b003cc01bc00f30b9d003cc18c400f3062d003cc18a400f30a33003cc2f8c00f30599003cc1e2c00f30891003cc0acc00f300790070c23ac01c308f50070c23c401c306810070c188c01c306670070c01ec01c30c8f0070c2dec1661007b80a7801ee02aa007b83de801ee0f86007b827a8241a00f30643003cc190400f30137003cc061c00f30551003cc147400f309e7003cc283c00f3088b003cc04ac0cd9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x6f8153801be0c82006f82a8801be0c9a006f82d6801be0b56006f8369801be133a006f805d801be0c86006f809b801be05be006f85f3801be05ee006f82ee801be05a6006f8139801be04e2006f8004801be17ca006f8319801be0c5e006f82da801be05f2006f8134801be04c6006f8132801be146a006f8343801be0b1e006f8037801e60d0a0079811e801e60b2a0079840a801e60f3200798601801e60bbe00798392801e60d120079830a801e6059a00798096801e6105e007984f3801e603460079862280d1a00df00ab0037c2f9400df06330037c18bc00df02df0037c07e400df02890037c02ec00df064d0037c0bec00df05ab0037c16b400df0be70037c1b4c00df0c790037c0bdc00df02a90037c0a9c00df05dd0037c0b4c00df02730037c09c400df00090037c28d400df06870037c005400df06310037c2e7400df06ef0037c23ac00df06410037c195c00df06430037c267400df05a50037c0be400df02690037c1bec00df02670037c098c00df02650037c168c00df001b0037c1c4c00df023f0037c273400df07990037c1c9400df0ad103444006e030e001b828a8006e0166001b83688006e18ba001b807f80d1a002b00ab000ac1934002b02fb000ac16b4002b0289000ac07e4002b05ab000ac1b4c002b0631000ac2e74002b099d000ac02ec002b06ef000ac23ac002b0643000ac04dc002b0c79000ac0a9c002b0641000ac0aa4002b0657000ac2f94002b0633000ac18bc002b) (ReplayFast.packedGroup 1 0x6f8055801be002a006f8144801be03f2006f817d801be18f2006f8154801be0c62006f85ce801be0dde006f8475801be0cae))))
def a3 : List (Nat × Nat) := [(4,0x7141fc0fc07c03c01dc0de06a833c18c0c1050027c120080030014009e029), (10,0x6350e283841aa0cf060827c080018), (13,0x66032012008003f81f40f204f01d80dc032010), (19,0xde06783041760a004f8264124084), (54,0x3d01820b805902b4152094), (55,0x6350e283841aa0cf060827c080010), (61,0x15502e2068028013c0700300148044018008), (112,0xee07203541820af056827c11c084)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2d10034c08fc00d306570034c28c400d308eb0034c01b400d306ef0034c23bc00d308970034c2e7400d306650034c01a401b709670448400e60156003982d0800e60ffa0039817d800e605f200398133800e604d20039805b800e6111a003982c7800e60c5a00398314800e6146a003982d2800e60df6003982da800e60b66003982d5800e604ca003982d1800e616f2003983ad800e60e2a00398447800e6146200398157800e603a200398036800e60bc600398399800e6112e00398034800e601560039851a800e605f20039817d800e604d200398132800e6182a0039806d800e60b3200398519800e60e6a0038806dc02ac01b70a35006dc0bec01b705b5006dc16b401b702f9006dc09a401b70265006dc305401b70c03006dc2bbc01b700390519402de015600b782d2802de0b4600b781208273a007300ab001cc004c00730525001cc0bdc007305b5001cc16cc00730267001cc0994007305a3001cc0b2c00730021001cc2fdc00730039005bc069c016f0053005bc053c016f00b7006dc1d4401b702bd006dc26c401b7077d006dc171c01b702e1006dc036c01bf04ff006fc150401bf07cd006fc041401bf00df0074c04b416d100df835a8037e122a00df81338037e04c600df81328037e05aa00df82d18037e14b200df85c98037e093600df85cf8037e11a20620806dc149401b70a97006dc30ac01b70c2f006dc14f401b7012d04a5402de048e00b780f5802de0b1600b783bf802de058200b7816381f12010f00ab0043c00ec010f02df0043c07e4010f02890043c02ec010f064d0043c0bec010f05ab0043c16b4010f0be70043c1b4c010f0c790043c0bdc010f02a90043c0a9c010f05dd0043c0b4c010f02730043c09c4010f00090043c0054010f062d0043c2254010f058f0043c18a4010f0a350043c16d4010f05b30043c0be4010f02690043c0994010f02d50043c168c010f00790043c0904010f023f0043c091c010f088d0043c223c010f0a310043c0084010f006d0043c162c010f08970043c300c010f02c10043c01a4010f05250043c28cc010f003d0043c13bc010f00130043c311c010f07ab0043c00e4010f00530043c05cc010f07a30043c2a5c010f09db0043c040c010f012d054a401e6015600798144801e605f6007982d5801e60b5a007985f3801e6002a00798316801e60c520079851a801e605be007980fc801e6017600798326801e60da60079863c801e605ee00798154801e6054e007982ee801e605a600798139801e604e200798004801e6112a007982d2801e605f200798134801e60df6007982da801e604ce007982d1801e60ea2007984e6801e60f320079815e801e6111a0079844b801e6004200798034801e60a4a00798037801e61466007982cc8300a00df003d0037c13bc00df00130508400ee0156003b816f800ee03f2003b8144800ee0176003b8326800ee05f6003b82d5800ee0b5a003b85f3800ee0da6003b863c800ee05ee003b8154800ee054e003b82ee800ee05a6003b8139800ee04e2003b8004800ee002a003b8316800ee112a003b82c7800ee0c52003b851a800ee0b4a003b817c800ee04d2003b837d800ee057e003b811e800ee0b2a003b8013800ee17c6003b840a800ee0ea2003b83cc800ee0bbe003b8495800ee007a003b8277800ee0a4e003b8446800ee057a003b844b800ee059a003b8010800ee00260a10800ac02ac002b02df000ac07e4002b0289000ac02ec002b064d000ac0bec002b05ab000ac16b4002b0be7000ac1b4c002b0c79000ac0bdc002b02a9000ac0a9c002b05dd000ac0b4c002b0273000ac09c4002b0009000ac1694002b02f9000ac09a4002b06fb000ac16d4002b05b3000ac099c002b0be5000ac0afc002b0631000ac2e74002b06ef000ac25d4002b0977000ac25e4002b099d000ac23ac002b0643000ac195c002b0641000ac04dc002b0551000ac00540077006f001dc00ec00f30629003cc225400f30681003cc163c00f30623003cc199c00f300790043c08f4010f05950043c2f8c010f07990043c177c010f003d0043c225c010f02cd0043c270c010f014f0585401e60b1e00798342801e6030e00798566801e6112e007983cc801e600da0079811f801e6059e0a2c801dc07e4007702fb001dc31e4007702a9001dc18c400770b9d001dc1bbc007708eb001dc195c00770515001dc0a9c00770641001dc15440077064d001dc16b4007705ab001dc1b4c0077099d001dc02ec00770643001dc04dc00770977001dc25d4007705dd001dc0b4c00770be5001dc18cc0077062f001dc0bdc007702f9001dc09a400770263001dc0994007705a5001dc01e400770685001dc061c00770acd001dc021c0077003b005bc1a1c016f07990344400ee0156003b8340800ee007600b783118199a010f051d0043c1544010f02f90043c0b44010f02410043c08fc010f068b0043c1a34010f00210043c01d4010f0c110043c2ddc010f0a1704c9400ee0156003b828a800ee0576003b83aa800ee0ea2003b815c800ee057a003b8040800ee0d1a003b80f0800ee0bc6003b8158800ee03c6003b8499800ee1466003b801e800ee09de003b83d2800ee15f6003b801d8021e0cba008785368226a010301870040c1474010301670040c02cc010309f70040c06d410bd00798055801e603f20079863c801e6055200798377801e611d60079832b801e60a2a00798153801e60c82007982a8801e60b5a007982d5801e60da6007984ce801e6017600798321801e6026e007982ee801e605a60079817b801e6057e0079811e801e60eaa007983a8801e605720079815e801e60c0a007980f0801e60d1a007980b3801e600f2008185f180206007a008182778020617ea00818580802060cba008185e0802061136008180c280206020e0081806d8020602020081841b81f5200f3068d003cc059c00f30551003cc18bc00f30687003cc205400f30799003cc1a2c00f30689003cc02dc00f3082f003cc2b3400f30ad5003cc06141781) (ReplayFast.packedGroup 3 0x798377801e6173a0079801d801e600d200798448801e6047a00798013801e617c6007983a8801e60f3200798495801e6057a0079844b801e60a46006e8034c02d41695003b817d800ee05f2003b8379800ee01a204a0801cc02ac00730015001cc0bec007302f9001cc099c00730269001cc0b7c007301f9001cc0a24007300bb001cc1934007305ab001cc16b400730be7001cc1b4c00730c79001cc0bdc007302a9001cc0a9c007305dd001cc0b4c00730273001cc09c400730009001cc18b400730895001cc02dc0073088d001cc163c00730629001cc28d40073026f001cc3054007306b5001cc2454007305b5001cc16cc007305a3001cc00ec007300390034c24ac00d300790034c021c00d3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x982d58002618f20009835a800260df6000985f3800260da6000982ee8002605ee0009815480026054e0009831f80026122a000981698002604e6000981388002600120015800a800e60c5a00398314800e6112a0039851a800e6016e00398446800e600420039801c801d60c820075852d801d6148a00758597801d611d600758468801d600ea) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x980fc8002605120009805d8002605be0009816a800260b4a0009815f8002605f20009817d80026182a000983268002604ca000981318002604ce00098134800260b5a) (ReplayFast.packedGroup 0 0x260156))))))
def a4 : List (Nat × Nat) := [(4,0x7141c20d5067830413e040), (29,0x38a0fc06603200f8065), (52,0x76a35782000fe07103701900bc05001d80c005e00e), (55,0x5001e00c005a01d00d006402200e), (64,0x1c504001fc0fa07903700ec06e01a), (91,0x72035419e0c105782a413e084)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xab005ac07e4016b0c05005ac0a9c016b02a9005ac1374016b0113005ac154c016b0645005ac141c016b0629005ac28bc016b02cd005ac1fcc016b06cb005ac334c016b0129005ac14fc016b0475005ac1e64016b0a91005ac2254016b0a33005ac2a1c016b06d7005ac13bc0d2500758055801d603f200758144801d6017600758004801d6180a00758153801d6003a0075852d801d605520075826e801d60c8a007582d1801d60b4a007584a7801d600720075831c801d60c6a00758318801d60c5a00758314801d6125600758283801d605ee00758517801d6059a00758365801d60c9200758323801d600ea00b5805a8036e191e00db83d98036e0f6200db822b8036e021600db81108036e181a00db80928225a016b00ab005ac07e4016b0c05005ac0a9c016b0a5b005ac0aa4016b04dd005ac1914016b062d005ac18a4016b092b005ac141c016b0649005ac02c4016b02f7005ac28bc016b02cd005ac0554016b0157005ac0564016b0183005ac02d401b70045006dc278401b70afd006dc05a4181900b58055802d603f200b58602802d6054e00b581bd802d60b4a00b58316802d60c5200b58217802d60d0200b58311802d60cce00b58165802d6145e00b58166802d60c9200b5815f802d608ae00b5854f802d6002a00b58110802d6146a00b5844b802d612aa00b5847c802d60a32083c803ac27a400eb005b003ac021c00eb0475003ac023400eb0155003ac1e6400eb0a67044a400760156001d8004800760c8a001d82d1800760b4a001d814480076129e001d801c800760c72001d831a800760c62001d8316800760c52001d8495800760a0e001d80fc80076180a001d8153800760c82001d8324800760162001d8165800760552001d817b80076145e001d8166800760fe6001d8365800760272001d800c800760856001d832c8007606ee001d826c800760d02001d8329800760c46001d83338007600ea001d800e802d6181a00b58043802d602aa00b580ab802d602b200b5835c802d608e200b583cc802d6044600b5844a802d611be0a348043c1ecc010f053903d8400760156001d82d18007603f2001d860280076054e001d8154800760cb2001d826c800760ca6001d848a800760272001d8324800760c8a001d80588007605ee001d851780076059a001d83238007605aa001d82d280076031a001d802880076003a008780468021e02de008784ca8021e1142008780d88021e02b2008783dc8021e0f620087829b8021e0246008783608021e097a0087836b8021e15320a32803ac04e400eb0649003ac191400eb00b1003ac07e400eb0c05003ac0bdc00eb0a2f003ac0b3400eb00750043c2a6c010f01bb0043c056415c500758055801d603f200758602801d6055200758153801d606ee007582d2801d60c5a00758314801d6085600758340801d60c4600758333801d60c8a00758283801d60c9200758058801d6059600758517801d6059a007582d1801d6057e00758229801d6153e00758110801d612860075851a801d608e2007584aa801d607d20075801e801d6134609a0800ec04e4003b00b1000ec0b34003b09fb000ec0144003b01b1000ec06ec003b06e9000ec1ec4003b0453000ec0494003b022102384006601560019809c800660c8a001982d1800660b4a001984a7800660c5a0019831480066125600198283800660c9200198058800660596001980fc80066180a0019817b80066145e00198166800660d9600198325800660c8e0019815f8006602ce001985528006600b60019844a80066153e0019800a800660442001984a180066146a0019815a80066112e001984aa8006614660019800e8006600320075801e801d60eaa007583a8801d60a3200758009801d605720075815e801d6160600758433801d61342007585de801d60d5200758551801d600ae00758526801d60a9e00758362828a2007301f9001cc3014007302a7001cc1904007308eb001cc0aa4007302f7001cc28bc007302cd001cc1fcc00730a3d001cc192c00730649001cc191400730289001cc02ec007305a3001cc1ad4007308ef001cc18fc00730915001cc194c00730665001cc195400730a5b001cc196400730b2b001cc059c00730aa5001cc14240073005b001cc00e400eb0277003ac0a0c00eb05dd003ac0a0400eb086b003ac01d4010f07b30043c1ec4010f01190043c042c010f0b990043c117c010f057f0220401d60c9200758322801d60162007580dd801d602b2007584fd801d615c606f0802dc044c00b707e5002dc060c0f6500398322800e603f200398602800e6054e00398154800e60b460039835a800e6122a00398320800e611d600398477800e60ca60039832c800e60a120039805d800e614b6003980b3800e60c7e0039851e800e60cca00398595800e60caa00398324800e601620039817b800e6145e00398166800e60d96003982d2800e6129e00398669800e60c960039801c8016e056a005b83aa8016e0ea2005b815c8016e057a005b80f28016e00f2005b80d98016e036a005b80dd8016e00ea005b80488016e0d7a005b83d88016e07b2005b802d8021e1206008782a38021e0dae060a803cc192400f30645003cc02c400f3064b003cc1f4c00f309fb003cc025c00f309a10378401d60c9200758322801d60162007580d9801d603760075835e801d60f62007580918240a007306b5001cc2454007305a3001cc28f4007308eb001cc23bc00730665001cc192c00730645001cc192400730aa5001cc059c007306ef001cc02c4007301f9001cc3014007302f7001cc28bc007302cd001cc00540073062d001cc18c400730635001cc19b400730039003ac042c00eb0903003ac27ec00eb01b104f7400e601620039850d800e60f6600398023800e60376003984fd8240a002b00ab000ac1924002b0645000ac02c4002b0a2f000ac1694002b05a3000ac0afc002b0629000ac2254002b0a9f000ac28d4002b092b000ac0884002b0943000ac225c002b0a33000ac00f4162d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x1d82d2800760512001d84a7800760176001d815f800760072001d831c800760c6a001d8318800760c5a001d8314800761256001d800e803a6148a00e98269803a6085200e9826b803a606ea00e98340803a60c4600e98333803a6016a00e9844a803a6153e00e98110803a6128600e9851a803a6112e00e984aa803a607c600e9801e803a60a3200e98009803a601b600e98545803a601be00e9802b803a600a600e98541803a612660968806fc1f1401bf083d006fc13e401bf08f9006fc2174181900db82778036e007a00db83248036e0c8a00db80308036e00be00db80328036e150600db85658036e0fc206d8805ac1914016b0167005ac1924016b00b1005ac0114016b0aa7005ac02d401b701b1006dc018c01b7017b006dc300401b70c0d006dc04fc13f500b58322802d6008a00b580b3802d60c9200b58058802d600ea00b58606802d615c600b58088802d6035a00b580de82b6200eb00b1003ac014400eb013f0374400760156001d82d1800760b4a001d8144800760012001d84a7800760072001d831c800760c6a001d8318800760c5a001d8314800761256001d80fc80076180a001d8153800760552001d817b80076145e001d8166800760d96001d8324800760c8e001d8322800760176001d800e801d609ba0075852d801d600ea00b58099802d6026a00b58606802d6022600b5805a8036e0be200db80aa8036e02ae00db80c18036e0d7200db85058036e08ea00db83cc8115a016b) (ReplayFast.packedGroup 1 0x760156001d8004800760c92001d8322800760162001d81658007603f2001d860280076054e001d81548007605ee001d851780076059a001d851e800760b46))))
def a5 : List (Nat × Nat) := [(10,0x2fc07101c20d5060827c13006e02800bc05000e), (12,0x76a31a07101c20de06a830413e07f03c81c40a002f), (14,0xe106a833c18209f03e014008002f), (45,0x8003c81d80e206e0328140070030), (58,0x9701fc0d603b01b80c005e029), (60,0x74037687102fc08003f81d80dc06401c00c005e016), (67,0x5c010007103701940a0030), (90,0x73e0e203e010007f03c80c005e029), (109,0x2aa071025e0300168074032011), (111,0xe7c55409704b00fe06601f00f006002f01680a802200c)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5784fc8015e12460948801cc02c400730643001cc195c00730139001cc059c13ed00298377800a612f200298475800a612a60642800ec02ac003b092b000ec18a4003b062d000ec18c4003b063b000ec037c003b0637000ec18cc003b062f000ec18ac003b0a51000ec2104003b0223000ec1a1c003b084903444000e03f2000380048000e180a000381538000e0552000383658000e0b46000382d28000e0512000384a78000e0c96000383248000e0c8a0003805d8000e0c82000384758000e0dde0003831d8000e0c6e000383198000e0c5e0003800e8000e00720003802b8000e00c20003802f8000e0362000380318000e00ca0003804a8000e02f600038001800a6147e002981d6800a6076200298314800a6154a00298316800a60d0e00298318800a610820029806f80c2a000701f90001c3014000702a70001c1904000708eb0001c1924000706450001c02c4000702a90001c0bdc00070a2f0001c0b34000702890001c02ec000705a30001c141c000700030014c18a40053062d0014c18c4005306350014c18e4005304df0014c1ad4005308ef0014c18fc005309150014c195400530b2b0014c296c005306530014c1964005301670014c1f4c005307e50014c063c005300790014c00ac10ed000380558000e0c8a000382838000e05a6000380fc8000e180a000381538000e0fe6000382d18000e0b4a000381448000e129e000383248000e01d20003815b8000e01f20003807d8000e1286000385198000e0dae000382778000e007a000385418000e0052000382ee8000e05ae000381408000e0f52000383d38000e082a0003800182e92005300ab0014c00f4005304ef0014c141c005305a50014c0b6c005302830014c1e8c005304190014c00a401d700110075c2e940f4900e98055803a6059600e980fc803a6180a00e98153803a6055200e9817b803a6145e00e98166803a60fe600e98365803a60c9200e98322803a6051200e9805d803a60b4a00e982d1803a6057e00e9851a803a6133600e98452803a6044600e980eb803a60dae00e9815c803a60ea200e9815e803a601d200eb831c803ae0c6a00eb8318803ae0c5a00eb84aa803ae153e00eb844b803ae09e600eb8532803ae029a07c68074c190401d308eb0074c192401d306450074c02c401d306470074c1ad401d308ef0074c245401d306550074c296c01d306530074c1af401d30b030074c196401d306f10074c059c0fc9005780558015e0b46005782d28015e0512005780048015e129e005780748015e00ae092a8074c00e401d3001d0074c07e401d300090074c301401d302a70074c190401d308eb0074c1bbc01d3063b0074c18dc01d306330074c18bc01d306490074c191401d300b10074c0aa401d302f70074c28bc01d302cd0074c1fcc01d306cb0074c192c01d306470074c0a2401d300bb0074c168c01d306290074c18b401d306310074c18d401d300df0074c18e401d306b50074c23bc01d3063f0074c245401d30b2b0074c296c01d306530074c196401d30aa50074c1a1c01d308410074c088401d309430074c0c3401d303370074c1b5c01d3004b0074c213c01d309e90074c1ebc01d309030074c0ad401d30b030074c0af40ea1005780558015e00720057800e8015e03f2005780048015e180a005781538015e0c82005784758015e0dde0057831d8015e0c6e005783198015e0c5e005783248015e0c8a005780588015e05520057817b8015e145e005781668015e0fe6005783658015e0c96005783238015e05120057805d8015e0b4a005782d18015e057e0057802b803a60c5a00e98318803a60c6a00e9831c803a60d6a00e98477803a60c7e00e9848a803a6165600e9852d803a60ca600e9832c803a6154a00e9806f803a6146a00e984cd803a6108200e98111803a603ae00e9836b803a6110e00e983a8803a6109e00e984f4803a6057a00e985818240a01bf0635006fc0b4c01bf063b006fc03e401bf00fb006fc19b401bf065d006fc0a0c01bf028102ee4015e01560057801c8015e003a005781698015e03f2005780048015e180a005781538015e0552005783658015e145e005783258015e0c92005783228015e05120057805d8015e00aa0057844b8015e0f32005781118015e112a0057851a8015e01f20057807d8015e00ae00df85528037e098200df82598037e050600df81408177200af04bd002bc12bc00af0283002bc0a040bb900558324801560c8a0055805880156145e00558166801560b4a0055815f801560a320055802580156109e0055802a8015e00ae00df854f8037e12b600df82798037e029207c6802bc02ac00af0649002bc146400af0a2f002bc0b3400af06c7002bc0b4c00af01f9002bc301400af02a7002bc168c00af0943002bc28d400af0a33002bc03e400af0013002bc1f1400af076d002bc0b0400af0b99002bc21ac00af0899002bc0a0c0bb900558055801560c9200558025801560a3200558322801560a0e0055816980156016200558365801560b4a005582d180156057e0055802c8015600ae0055854f8015612860055851a8015600aa0a32802bc256c00af014b05324015609de0055802a8015e00ae00df80fc8037e007a00df80098037e0f4600df84338037e05b600df815e8037e0bba00df82f48037e05ae00df815c81e9a007300ab001cc002400730649001cc1914007300b1001cc07e400730c05001cc0a9c007302a9001cc0bdc00730a2f001cc0b34007306cb001cc28f4007305a3001cc169400730289001cc253c0073064b001cc02ec007303a5001cc2914007304d3001cc10a4007304d7001cc0dd400730915001cc02d4007306b5001cc113400730639001cc210400730221001cc18d400730943001cc0d5400730469001cc18c4007303e3001cc00f400730519001cc012c00730013001cc18b400730629001cc1a0400730623001cc199c007300db001cc2a2c00730719001cc037c00730057001cc2a0c00730867001cc1b54007302bd001cc1bec0ea1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x798495801e60c5200798316801e60c620079831a801e60c720079835a801e6122a0079800e801e614b200798301801e60702007981d0801e612fa007980c3801e613f2007982a8801e602ce00798164801e60fa2007984f2801e613b20079856d801e60a72094c800ec02ac003b092b000ec18a4003b062d000ec18c4003b0635000ec18e4003b019b000ec05ec003b0065000ec0564003b01b1000ec3014003b02a9000ec0bdc003b0a2f000ec0b34003b06cb000ec192c003b0649000ec1914003b00bb000ec0b7c003b001d003cc00e400f30057003cc180400f30551003cc1c7400f30843003cc248c00f30903003cc044c0be1005784758015e0336005780d88015e0c92005783228015e0272) (ReplayFast.packedGroup 2 0x1d309f90074c154401d301670074c209401d30a5f0074c29ec01d309d90074c2b6c01d302db0074c0b5c01d305390074c2a4c01d3027902ee401e60156007980cd801e602f6007980d8801e6017600798602801e6055200798014801e60c920079828e801e605960079817b801e6145e00798166801e60c8a0079816f801e60b46))))
def a6 : List (Nat × Nat) := [(1,0x70835419e0c104f81f008002f), (14,0xd601c409783841bc0d5060828013007d038810005e018), (20,0xd621c407f03e01e007d), (28,0xed617e07f03e010007d03880ec06e02f), (42,0xbf05d00e204b81c20de06a830413e07102880bc05a019), (43,0xed46af0e204bc10007f03e81c40c002f), (60,0x1c409783c01c20de06a830414009803e810005e018), (111,0x6b032e83841bc0d506081c40a2011), (116,0x5f82f817807f03c01c20de067830410007f03e81e40e006d01d80e006e02f)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6cb0023c334c008f064b0023c011c020f054f0083c025c020f01890083c062c020f06550083c2ab4020f01010083c196c020f03610083c194c020f08410083c3034020f04550083c0114131101018055804060c8a01018283804060596010186028040605ee0101836580406145e01018325804060c92010182d280406012a0101831c804060c6a01018318804060c5a0101831480406146a010184208040604460101854f8040612b20101844b8040602360a06804ac1544012b08eb004ac1914012b0507004ac1924012b051d004ac28bc012b02cd004ac334c012b02d5004ac248c012b0903004ac21e4012b0113004ac276c012b0183004ac0694012b069b004ac17c4012b0963004ac0b04012b02d3004ac0b6c012b086b02ee4011e03f2004781448011e0176004783218011e11d6004783248011e0c8a004780588011e0596004786028011e05520047817b8011e145e004781668011e0c96004782ca8011e0d96004786698011e0e0a004783238011e0b4a004782d18011e012a004783188011e0c6a0047831c8011e0d6a004784778011e122a004783298011e0cb6004782a88011e011a004780b48011e02160047809a8011e008e010183e58040615f20101815a80406057207548046c1544011b08eb0046c23bc011b04ef0046c141c011b051d0046c1634011b09230046c0234020308dd0080c1f44020301130080c068c020301a50080c1a6402030bdb0080c17c4020302c10080c0b5c020302d30080c1774020305af0080c16c40b15008d82a8802360a0e008d828e802360162008d802880236132a008d8046804060d4a010184fe822ca012b00ab004ac0b34012b06cb004ac1924012b02bf004ac18b4012b0629004ac28d4012b0223004ac075c012b0a9f004ac2554012b0897004ac1d44012b012d004ac13cc012b02bd035f401e60c8a00798283801e6147a007980fc801e6180a00798154801e600520079831d801e60c6e00798319801e60c920079828e801e601620079817b801e6145e00798166801e60512007984b0801e60272007980c3801e6007a00798362801e600c20079832b801e60072007982a8801e602ce007980de801e6037e007984f2801e6151a0079838e801e610aa0079853c801e60fca007983e7801e605ae0079816d801e60bba0079813b801e604f20ab48030c02ac00c306490030c061c00c308210030c191400c305070030c18bc00c3051d0030c02c400c302cb0030c07e400c30c050030c0aa400c302f70030c28bc00c302cd0030c1b2c00c3064b0030c017c00c30ab10030c1a2400c306310030c28d400c306350030c210400c308a50030c18e400c308870030c0ae400c300450030c278400c309810030c28541205005f80558017e0c5e005f83158017e0c92005f83228017e0162005f85178017e059a005f809c8017e0d8a005f83418017e0c4a005f80c38017e0a0e005f828e8017e0596005f83658017e0c96005f83cc8017e0446005f851a8017e0c52005f83438017e12ae005f83168017e13c2005f85528017e142a005f83ee8017e0c62005f81818017e06b2005f831a8017e0cd2005f831c8017e12f6005f84a282372006f00ab001bc0b2c006f0c05001bc0aa4006f02f7001bc28bc006f02cd001bc1fcc006f06cb001bc1924006f0647001bc1914006f00bb001bc0b7c006f01b1001bc01e4006f0101001bc00e4006f0037002fc258400bf0057002fc18e400bf0635002fc18c400bf062d002fc2ac400bf0629002fc088c00bf0a33002fc00f4146900378055800de0c8a00378324800de03620037801c800de0336003780bd800de0a3a0037816a800de006e005f83728017e07d6005f83598017e13b6005f81eb8017e122e005f813c8017e0502005f80c58017e0bba005f816d821ca006f00ab001bc1914006f0649001bc06c4006f0039001bc23ac006f019b001bc0194006f0061001bc28bc006f05a3001bc1684006f059f001bc13bc006f0107001bc196c006f04db001bc194c006f0915001bc1ad4006f0639001bc18d4006f0631001bc18b4006f0629001bc00dc00bf0889002fc062c00bf0833002fc281400bf003d002fc225c00bf0223051a400de01560037848a800de0d6a0037831c800de0c6a00378318800de0c5a00378314800de09de00378322800de0a0e003780cd800de01420037804a800de00ca00378031800de00be00378324800de0a3a00378058800de059600378517800de059a00378365800de19a600378015800de12e600378084800de0a02003782aa800de12e200378606800de112e00378028800de116a003780c4800de0f3200378111800de0c16003784ac800de112a0037851a800de006e0af48084c2454021306b50084c18e4021306350084c18c40213062d0084c066c021300650084c1474021308430084c1a5402130c0d0084c1ae4021304f70084c225c02130799044a4041e09de010783228041e0a0e010780cd8041e02f6010783248041e0a3a010783258041e0b2a010783238041e0b1a010786698041e0e0a0107816a8041e0aa2010783598041e13b6010783ef8041e0d2a0107843c8041e05820107831c8041e10d6010784458041e04f2010782ee8041e0b5e010782d88162a020305070080c066c0203017b0080c16840203059f0080c0404020f0a590083c1354020f03e50083c2454020f05510083c276c020f07df04444041614a609428080c066c0203017b0080c018c020301b10080c1474020302df0080c0b54020305a30080c061c020309f90080c03a4020303730080c03ac020309150080c1ad4020306390080c18d4020306310080c18b4020301010082c0414020f0c0d0083c298c020f09130083c14fc020f04670083c2a1c020f0799044a404160a3a0105805880416027e010584888041616060105829b82492020301b10080c27e40203019b0080c02c402030a770080c22c4020305550080c30340203013f0080c2444020305330492403a60aa200e98074829da01d706570075c13440cc9) (ReplayFast.packedGroup 3 0x9db0084c03f40213002b0084c05d40f4d010780558041e0c92010780c58041e0a9e0107801e8041e09de010785178041e059a010783228041e0b4a010782d18041e0b42010782cf8041e0cb6010781bc8041e085a010783298041e122a0107835a8041e11120107831c8041e0c6a010783188041e0c5a010783148041e0d02010783118041e0cce010785dd8041e158e010785398041e097e010784578041e05ae0107814181772008f01f90023c0a24008f00bb0023c1694008f00090023c000c008f02bf0023c168c008f094f0023c28f4008f01050023c00dc008f00790023c190c008f04ef0023c1914008f05070023c1924008f051d0023c02c4008f0c050023c0aa4008f0a2f0023c0b34008f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5581548015605ee0055851780156059a00558669801560c96005583238015605aa005582d1801560a9e0055804b801560312005580c5801560caa0055855680156020e0055804a801560c720055831a801560c6200558316801560c52005580848015611c20055809380156174e0055844a8015604420055844b8015600aa0af28084c141c0213) (ReplayFast.packedGroup 1 0x55801e8015603f20055805d801560c8600558277801560c920055828e801560c8a0055805880156180a))))
def a7 : List (Nat × Nat) := [(27,0x71025e0f007083781aa0cf060828013809803e810005e01e), (35,0x3841aa0cf060827c0e20400178074032010), (42,0xe204b81c20de06a830413e07e03e81ec0e204e0178074032011), (47,0x76a31b071025c0f8070830415a09204001fc0fa07102000bc032010), (48,0x3b518d838812e070833c18209f04901fc0fa07102000bc032010), (60,0x71025c0fe070833c18209f04901fc0fa07102000bc03a019), (70,0x1da8d5e12e07083781aa0c105e02dc16408003e81e80f207103300ec06e03201800bc03a019), (116,0x2fc17c0bc03f81e00e106f033c18208003f81f40f207001d80e006e02f), (117,0xe7e0f807903c00f0070), (128,0x3b51d003880e106f03541820a003e81e40e206a033016808002f00f0064028010), (130,0x1c4079038413e09d), (132,0x4001f40f205701b8080032014)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x11381448044e12c2011380b38044e00ea011380748044e01220113815c8044e114a011383aa8044e14aa0113815a8044e181e011380a181f2a01d305090074c06cc01d3017d0074c067401d1010780558041e0c8a010783238041e0c92010783258041e19a6010785178041e0d96010786028041e05ee010782d18041e0552010780068041e0222010781668041e0b4a010780838044e0096011380898049e12c2012780b38049e15160127808b8049e1322012786078049e10820127854f8049e1486012783168049e1626012783188049e0d6a0127831c818d2022f0adb008bc06fc13b9011381ab8044e1082044e8088c1474022302cd0088c0444022703a70089c0f94022703570089c13bc022708410089c2e9c089d011182a880446059a011180c38044602ce0111803080446020e0111802280446022e0111827b82b5a020f01070088c1e640223022301954041e08620107842080cca00c3004b054740036180a000d817b80036059a000d8365800360c96000d8324800360c8a000d81d18003609aa000d80758003607c2000d84b080036030e000d801e8003606a6000d8420800360446000d82258003608ce000d803a800360096000d856080036151e0c0c8003c02ac000f02bf0003c07e4000f02890003c0024000f05a30003c1694000f094f0003c28f4000f01050003c000c000f00370003c02ec000f0c050003c0aa4000f00290003c18ec000f06370003c18cc000f062f0003c1924000f051d0003c1914000f00b10003c0b2c000f02f70003c28bc000f02cd0003c1b2c000f00470003c141c000f00070006c28cc001b06290006c18b4001b06310006c18d4001b06390006c037c001b06570006c0fac001b00610006c2584001b08210006c061c001b000d0083c1a24020f07990083c1a1c020f09570083c2784020f09450083c2854120500df80558037e146600df83148037e0c5a00df83188037e0c6a00df831c8037e0c8a00df82838037e0c7600df831b8037e0c6600df83178037e0c5600df83248037e0a3a00df86028037e05ee00df85178037e059a00df83658037e0c9600df805d8037e05aa00df82d18037e00aa00df83218037e077600df81f38037e11d600df83418037e0caa00df833b8037e00f200df84a88037e01be01078083804460222011380938044e0be2011380c18044e0346011384ed8044e0d86011380c5821e2022305510088c1ad402230b3b0088c1ecc022301830088c068c0223071d0088c210c0de1010782a88041e0226010780858041e12060107859d8041e1246010784218041e034607b0803cc02ac00f30a33003cc0b2c00f30841003cc088c00f303c1003cc255c00f303c9003cc046c140d004780558011e0c760047831b8011e0c66004783178011e0c56004781658011e180a004781548011e05ee004783658011e145e004783258011e0c92004783228011e0176004784958011e008e00798284801e600aa0079803c8041e14a2010784208041e0446010781c58041e12ae010781c88041e02360a06803cc02ac00f3063b003cc18dc00f30633003cc18bc00f3092b003cc015400f30643003cc168c00f303ab003cc195400f30645003cc142400f30629003cc18b400f30631003cc18d400f30639003cc1b8c00f30649003cc02c400f30a2f003cc0b3400f3064b003cc0b5400f300df003cc01e4020f00970083c0624020f018b0083c2ab4020f09030083c245c020f09230083c044c020f0c270083c060c0be100798055801e60c5e00798495801e600aa00798535801e60c8a00798284801e60c5200798316801e60c620079831a801e60c720079835a801e60c920079828e801e6016200798165801e6145e00798166801e60d960079803c8041e0722010783cc8041e0716010784ab8041e02360107850a8041e13ea0107859d8041e127e0c4e803cc154400f30649003cc147400f30645003cc02c400f3012d003cc012c00f3084f003cc2b3400f30af3003cc04cc0de100558365801560c9600558324801560c8a0055841080156154a00558344801560f3206868023c02ac008f092b0023c18a4008f062d0023c18c4008f06350023c18e4008f06b50023c18ec008f06370023c18cc008f062f0023c18ac008f06490023c1474008f06450023c02c4008f02cb0023c28bc008f02cd0023c1b2c008f05a30023c0e0c008f06570023c0ebc008f03a90023c1a0c008f09610023c2084008f01390023c061c008f06550023c19d4008f06890023c1e64008f02230023c0e1c008f09570023c2544008f05050023c2784008f098f0023c2854008f00df0023c1bc4008f00250023c043c189d000780558001e057e000780fc8001e0512000780048001e0b46000782d28001e129e0007851e8001e020a000780018001e006e000786028001e05520007817b8001e145e000781668001e0fe6000783228001e0176000782838001e09de0007803c8001e0c86000780238001e007a0007802a8001e012a0007832d8001e06f20007826d8001e085a000783298001e122a0007835a8001e0c720007831a8001e0c62000783168001e0c52000783408001e0c46000783338001e158e0007825f8001e115e000781418001e0bba0007816b8001e0502000784458001e01f60007847f8001e000e01078019825a2012b00ab004ac00f4012b08eb004ac13bc012b0645004ac141c012b0649004ac1474012b0a2f004ac0b34012b0cd3004ac191c012b02d5004ac1694012b0551004ac0424012b09f1004ac21e4012b0917004ac18e4012b0623004ac18d4012b0631004ac18b4012b00950083c041c022301330088c04d402230a4d0088c2384022306670088c153402230ac70088c22bc022308990088c0a0c022305dd0088c0b5c0223086b0088c21bc022302c1034d4041e0c720107801e8041e1276010784578041e1132010781418041e0bba010781408041e11160107807d8279a012b051d004ac0b34012b0ba7004ac1b0c012b0895004ac0664012b0221004ac1ae4112d) (ReplayFast.packedGroup 3 0x127801e8049e0212012784f882282022700030089c168c022701f90089c0a24022700bb0089c0024022705a50089c253c02270a2f0089c28f402270c050089c0aa4022701050089c0afc022700370089c001c0227000d0089c1544022706490089c1914022700b10089c0bdc022702cd0089c1b2c02270cd30089c192c022706470089c0444022701070089c044c024f0a590093c0d5c024f08a50093c088c024f02b90093c11ac024f0ab70093c13cc024f071b06064044e0156011383228044e008a011382848044e147a011380fc8044e180a011381548044e00520113831d8044e0c6e011383198044e0c5e011383158044e0c92011380588044e05ee011385178044e059a011383658044e19a6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x13580b3804d612c20135815b804d600520135831d804d60c6e01358319804d6059601358517804d6059a01358365804d60c920135801e804d612fa013583cc804d6070a013584ab804d600ea01358553804d6181e013584fc804d6037a09e28099c02ac0267092b0099c00f41465012782a88049e14b2012781d38049e07ca0127848a8049e09de) (ReplayFast.packedGroup 0 0x1358055804d60c5201358316804d60c620135831a804d60c720135835a804d60c8a))))
def a8 : List (Nat × Nat) := [(3,0x70835419e0c104f81c408002f), (6,0xe204b81fc0f807903c01820b1050027013007d03c01c008002f), (35,0xd601c409703841bc0d5060828013007d038810005e018), (42,0x17e8ba21c407083040fe07d03c81c408002f), (48,0x4001f40f406501d80c005e02d), (60,0x18d81fc0c105f02ec1620a004e02440fc07d03c81c408003b01c00dc05e01c), (74,0x3b507101c20de06a830410007d03d01e40e204e0178074032011), (111,0x1ac03880e106f03541820a004e01f40f207102000bc038019), (116,0x4dc1fc0f0070837819e0c104001fc0fa07903800ec06e02f), (131,0x1c409703f81e00e106a830414009c04c01f40e004001780a003c010), (136,0x1fc0f0070830417c0bb05b82c414009c04c02000fa079038019408003b01b80c805e010), (137,0x70835419e0c104f810005e010), (139,0x1fc08003f81f40f207603580ec05e02d), (147,0xfe078027013008003f01f40f207002a00ec06e011), (153,0x5d004e0260042011), (154,0x174438812e07f03e01e40f0070830413008003f81f40f207002000bc03a011)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9782628025e09a60097848a8025e016a009780108025e028e009780b38025e138a009782268025e10c2009781108025e0362009782348025e009607ae800cc0afc003301f9000cc000c0033064f000cc28f4003305a3000cc0414003305a5000cc253c0033008d000cc192400330645000cc02c400330c05000cc0a9c003302a9000cc218c003302df000cc04e400330019004bc0fa4012f04cb004bc00f4012f0021004bc03dc012f0b19004bc2c5c012f05fd004bc088408e10019809c8006603f200198001800660c9e0019860280066054e001983208006611d600198324800660c8a001980588006605ee0019843180066059a001983258006605aa001980b3800660292001980de8006602f6001983e98006613e60019804b8006612ba001983d7800660c6a00198010800660c62001980a18006601f6001880a4c000c0293064f00a4c19140293016700a4c141c029301f900a4c3014029302a700a4c19040293064900a4c02c4029302f700a4c218c029302cd00a4c0b540293084500a4c1f940293014300a4c03dc0293013f00a4c00640293063900a4c18d40c61014380fc8050e0006014383278050e180a014381538050e0c82014384758050e0dde014382538050e0cf2014381408050e0c6a014383188050e0032014381698050e01f2014382ee8050e05060880809fc04e4027f08eb009fc0084027f00f7009fc23441695008d8055802360c9e008d8324802360c8a008d805880236180a008d8153802360552008d817b80236177e008d83258023610c6008d816a80236146a008d8314802360c5a008d8318802360c6a008d831c802360d6a008d848a80236011a013f8320804fe148a013f8185804fe06c6013f81af804fe069a013f8475804fe0276013f8552804fe0dde013f84ae804fe065a013f831d804fe134e013f8110804fe0376013f80de804fe066e013f8422804fe1096013f832e804fe0692013f8140804fe04fa013f814181772011b00ab0046c28d4011b06290046c18b4011b06310046c18d4011b06390046c1ad4011b09150046c2544011b06230046c193c011b0c050046c0aa4011b02f70046c218c011b02510046c0b34011b0bbf0046c334c011b07050046c1924011b06470046c1914011b05a30046c00a4011b063b0046c19e4011b06370046c18cc011b062f0046c18ac011b0a550046c2944011b04ef0046c0244011b06430046c2964011b035d0046c0d84011b06550046c1544011b013f0046c062c011b07df0046c066c011b01a50046c1c740119013f8055804fe0aa2013f8322804fe0a0e013f8602804fe05ee013f8324804fe05aa013f848b804fe13b6013f8015804fe02fa013f80d2804fe12e6013f842180402012300ab0048c1914012305070048c18bc012306490048c147401230a350048c18a40123062d0048c18c4012306350048c18e4012300b10048c061c0123005f0048c195c012300550048c282401230c5d0048c295c012301030048c1c7c1165005f83178017e0c52005f83168017e0c62005f831a8017e0c72005f835a8017e122a005f816f8017e0b4a005f82d18017e11d6005f84778017e0cca005f84108017e00ae005f802f81a22006f0009001bc28ec006f0343001bc18a4006f0029001bc1a2c006f063b001bc18dc0c6500098446800260c620009831a800260c7200098324800260c8a000980038002601660009809f800260c82000981c980026079a00098241800261492000982428002611d60009827780026007a0009809b8002611a20009807b80026134e00098572800260356000980d480026034e00098541800260fc20009845e80026002206d88003c2234000f06310003c18d4000f06390003c1ad4000f09150003c296c000f06430003c0f3c000f03950003c1234000f08eb0003c00f4000f04ef0003c1544000f01090003c27c410f1000380fc8000e05be000382d28000e0b46000381448000e0176000380048000e0c8a000383238000e0c92000383258000e129e000385178000e147a000383658000e180a000381668000e0552000381538000e020a000380018001e000e00378446800de0c620037831a800de0c720037835a800de122a00378048800de0226003782ba800de01d20037801b8050e04ee0143813c8050e0286014982478052608fe0149852c80526148e014981e780526072a0149856380d120287064500a1c050c0293030900a4c0cfc0293034300a4c0cec0293034100a4c0cf40293050700a4c03fc0293012b05594050e0c8a0143809f8050e0726014381e68050e08f6014382428050e0bf2014382778050e007a0bf4809fc00a4027f0961009fc18ec027f0133009fc18dc027f0629009fc18cc0d15011380558044e0df6011383aa8044e0ea2011380f08181201d305830074c16040f0d00918055802460d9600918325802460c8e009181448024603f2009184528024604f6009180eb8024603c2009183a8802460c0a009182ba80246006e009182b0802460ac60c56801bc192c006f0647001bc21ac006f0607001bc16bc0bb9000780558001e0b46000780ec8001e0eaa000783a88001e045a000780f08001e046a000783028001e1352000782ba8001e0bb2000782c28181a000700ab0001c168c000700090001c0414000701f90001c3014000702a90001c0bdc00070a2f0001c0b34000706cb0001c28f4000705a50001c0a240007094f0001c334c000706490001c1914000700bb0001c0b54000702bf0001c0b2c000700b10001c000c000f00290003c18ec000f06370003c18cc000f062f0003c18ac000f00370003c001c0123000d0048c1424012301130048c049c012309610048c059c012300e90048c04cc012306290048c18b4012306310048c18d4012306390048c1ad4012301350048c293c012303df0048c0ee4012306510048c1a0c012306630048c19dc01230b130048c0f14012307990048c1a1c012309570048c01d4012309f50048c2a9c01230091009fc1bc4027f0997009fc13d413fd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x198046800660c92001983228006601620019860280066054e0019836580066177e0019816f8006600320143826b8050e07da014382678050e07620143801e8050e00420143807b8050e02760143858b8050e16320143823a8050e0f3205fa800cc07e400330003000cc193c00330c05000cc0a9c00330641000cc0afc00330a3d000cc168c00330105000cc16940033094f000cc023400330649000cc1914003300b1000cc0aa4003302f7000cc218c003302cd000cc0b5400330097000cc04e40033001900a1c28fc028703ad00a1c0e740287062900a1c14240287016700a1c03dc0287062d00a1c016c0287063100a1c04fc02870639031a4025e0c92009783228025e0162009781668025e148a) (ReplayFast.packedGroup 2 0x50e02760143807b8050e0042014380228050e000a014386278050e16320143808d8050e007a03ea8045c141c011700210045c02c4011703c10045c29040117003d0045c13bc01170ae50045c25ac0117008b04d640066057e001980fc8006600060019832780066147a001982d180066020a001982d280066129e))))
def a9 : List (Nat × Nat) := [(1,0x1c20d5067830413e040), (3,0xfe07e03e015c09c04c02000fc05401d80dc05c011), (4,0x3880fe07e03e01e00ce057027013008002a00c005c011), (12,0xe106f035418209f04801f008002f), (27,0x3880fe07e03e01e00ce0570270130090040015006002e), (47,0x3b518d8ba21c407c03c01c20d506082000fe07d02000bc032010), (69,0x3f816e0a804e01f80dc05002780ec06e03001780a0032011), (70,0x1e00e106f035419c0c1050027013009002000bc03c010), (72,0x6360e203e01e00e106a830412008003f81f409e0400178074032010), (75,0x3880fc07c03c019c0c105882000fe07c038015005e011), (116,0x1e00b10570294120085), (137,0xde06782f81760b7050027c124084), (159,0x76a35782000fe071032015009e03e01d80c005e011), (161,0x3f81f009c04801f80fa07102780f806e03001780a4032011)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4ef004ac22f4012b08f7004ac0124012b0691004ac05c40f85008d817b80236059a008d832280236011a0095804a8049607da012582678049606c60125826e8049607620125822b8049608ea0125801e8049601ee01258284804960236012580028049609e601258009804960f420125802481f0a012b0641004ac23ac012b02f7004ac0b34012b0cd3004ac1924012b0647004ac1914012b02d5004ac168c012b00950092c0494025304cb0094c0f6c0253039d0094c224c025304c90094c111c025304630094c046c025306d70094c00f4025304ef0094c1ad4025306550094c0014025304f30094c004c02530ba70094c267c025308b70094c250402530ab90094c219c02530537043c4049605ee0125816680496026e0125807b8049602520125828380496024a013581e3804d607d2013581df804d6023601358647804d6000a01358279804d602aa07c28094c04dc025300b30094c1904025302d50094c168c025303ad0094c0e3c025303890094c1424025301670094c323c025304f30094c016c025301bb0094c0554025309fb0094c214c16690125828d8049601ee0125809b804960166012583208049611d60125817b80496059a0125816a8049609de01258092804a6128e01298219804a608e201298236804a606da01298200804a60c620129808d804a6174e0129831a804a612ba06b08092c02ac024b04ef0092c00f4024b051b0092c03dc024b01370092c02cc024b06410092c23ac024b02f70092c0b54024b05a50092c004c024b01250094c2254025305fd0094c2e2c0253062d0094c2b94025306310094c1e84025306350094c069c0253095d04f9404960a0e012580028049609e6012583d080496160a0125802480496029e0125834880496025201258092804d610a601358490804d6191e0aa0804ac02ac012b0641004ac23ac012b06ef004ac18ec012b0637004ac18cc012b062f004ac18ac012b0cd3004ac191c012b0645004ac0b54012b05a3004ac28d4012b032d004ac0cdc012b0a55004ac2944012b035b004ac0d7c012b0629004ac1b34012b04ef004ac1954012b0ba7004ac18b4012b0631004ac18d4012b0639004ac2574012b099f035a402360156008d81668023619a6008d8324802360c8a008d816a802360b46008d828e802360052008d831d802360c6e008d8319802360c5e008d831580236011a0095851a8025614aa00958528802560c5200958343802560d1200958277802560a0e009583168025609e600958096802560c620095831a802560c720095833c802560d6a00958513802560cae009581ac8025606c200958475802560caa009584b080256030e009584ae80256130a009582aa8267a011b00290046c18ec011b06370046c18cc011b062f0046c0b34011b06490046c191c011b06450046c168c011b00470046c0234012b03dd004ac1334012b039f004ac1124012b0465004ac004c012b0509004ac046c012b0005056e402360156008d81668023601ee008d8046802560c720095831a802560c620095831680256128e0095831480256112a0095827980256025a009584958025614660095809980256000a0095854b8025600260095802981e82011b00ab0046c190c011b08eb0046c0b54011b05a30046c1ad4011b08ef0046c2454011b06530046c196c011b05510046c0234012b092b004ac28cc012b0133004ac13bc012b0109004ac27c410f1008d82a8802360d0e008d8344802360236008d8279802361366008d84ff802360e36008d80aa802360306008d85058240a008f063b0023c18dc008f06330023c18bc008f06490023c1474008f06450023c02cc008f09610023c04cc008f06290023c1a24008f062d0023c04b4008f06310023c18d4008f06390023c19e4008f01370023c24dc008f098b0023c06ec008f01a30023c1944008f095304a4400660b46001982d28006600060019832780066129e001980fc80066180a001981538006605520019817b8006610c60019816680066020a0019836580066147a001985df800660c92001983228006605aa0019815f80066006e0019805880066011a0019800c8011e0a3a004780148011e0c760047831b8011e0c66004783178011e008e009584b080256030e00958099802560c5200958316802560c620095831a802560c720095833c80256012a01358410804d6003a0135802a804d60d1201358283804d6007a0135832b804d60f320135809f804d6077a013584ab82852012b0961004ac04cc012b0629004ac18b4012b0631004ac18d4012b0639004ac1ad4012b0915004ac051c012b0649004ac061c012b0029004ac1474012b0645004ac02c4012b00eb004ac1424012b0167004ac1b44012b0a09004ac3174012b09f7004ac19b4012b02db004ac0b5c012b01b1004ac06f4012b05dd004ac04d4012b0a5f004ac09f407a50047800c8011e057e004780fc8011e0006004783278011e147a004782d18011e020a004782d28011e129e004780468011e180a004781548011e05ee004785df8011e0c92004783228011e05aa0047802380256024e04d48023c07e4008f00030023c193c008f0bbf0023c190c008f08eb0023c28f4008f0c050023c0aa4008f00190023c00a4008f02bf0023c168c008f01050023c1694008f094f0023c0234008f02f70023c1924008f06450023c0074008f008b0023c224c008f03dd0023c1334008f00950023c137c008f003d0023c13bc008f018b0023c042410ed001d800e8011a011701f90045c000c0117064f0045c3014011702f70045c1924011706450045c02c40117013b0045c03dc011700210045c2bdc01170bbf0045c190c011708eb0045c28f4011702a90045c00a40117063b0045c18dc011706330045c18bc011708630045c0b34011705a30045c0414011706470045c0b54011701430045c00540117008b00a4c18b40293022100a4c18c40293068900a4c11cc029303c900a4c25940293063500a4c04cc0293055100a4c18e40293010900a4c27c410f1) (ReplayFast.packedGroup 3 0xb30093c061c024f068f030f400be0c92002f828e800be133a002f831d800be0c6e002f8319800be0c5e002f8315800be05ee002f8669800be0c8a002f8092800be0166002f84b0800be030e002f8099800be0c52002f8343800be0d12002f8316800be0a0a002f8279800be0c62002f831a800be024e002f833c800be149e002f81f0800be0aa2002f80b3800be18ba002f830f800be005e068e8093c02ac024f04f30093c1414024f051d0093c0bdc024f003d0093c180c024f05510093c27fc024f071b0093c2614024f0131060740496024e04d4804ac0d54012b044d004ac11a4012b03a5004ac1314012b04d3004ac0f8c012b0505004ac0014012b04f3004ac1b34012b0013004ac00f4012b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xcd3000cc192c00330649000cc1914003302df000cc0b54003300190093c0b2c024f08150093c0864024f008d0093c2674024f063b0093c18dc024f06330093c18bc024f062b0093c0254024f051d0093c00bc024f032b0093c0ccc024f0a550093c2944024f03530093c0d5c024f034b0093c1414024f04f30093c13bc024f05510093c059c024f) (ReplayFast.packedGroup 1 0xcc168c003305a5000cc000c0033064f000cc253c003301f9000cc3014003302a7000cc0aa4003302f7000cc218c003302cd000cc041400330a3d000cc2efc0033))))
def a10 : List (Nat × Nat) := [(12,0x3841bc0d5060827c120040), (14,0x6b00e203841bc0d5060828013007d038810005e018), (23,0x38810107f03e01e00ce06082b015009c04c02400fa0700300150060011), (35,0x35807101f00f2078033815809c04c02000fe07d0388180060011), (69,0x1c20d5060827c13009003f01f40e204f02000bc032011), (70,0x38810107f03f01f00f006a83381820b105602a013809804801c40c002e), (74,0x1f80f807803381580a804e026012007c03800dc064030), (146,0xfe07c03c013809804001f80fa07002a00ec06e011)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x63b000ec18dc003b0633000ec0bdc003b0863000ec0b7c003b02cb000ec1e1c003b02b7000ec007400470023001ac1804006b082101c6400760c9e001d8324800760c8a001d8058800760c5e001d828e80076180a001d817b80076059a001d83658007619a6001d8325800760b4a001d82d1800760aa2001d828480076003a00358321800d600f20035802b800d6008a00358540800d6023600358604800d608ca003581c8800d614e200358237800d612ca0035844b800d6143200358271800d612f60035809d800d60caa00358316800d6171a00358027800d60fba0035801a8017e0c62005f85128017e142e005f80bd8017e0336005f83538017e0c6a005f838e8017e0322005f84b1818e200af0643002bc23ac00af0551002bc192400af0645002bc02c400af0647002bc0b5400af05a5002bc112400af0a9f002bc0e2c00af0435002bc04ec00af062d002bc012c00af012d002bc18c400af09fd002bc18d400af0639002bc22cc00af0879002bc187400af09db002bc05ac00af002b002bc1ec400af017b002bc20e400af00e703d7400760c96001d8324800760c8a001d841080076154a0886800cc07e400330003000cc193c00330c05000cc0a9c003302a9000cc0bdc00330863000cc0b34003305a3000cc0414003306cb000cc28f400330bbf000cc192c00330649000cc1914003302df000cc1694003302bf000cc253c00330019000ec0adc003b0841000ec088c003b021d000ec0034003b010f000ec00a4003b063b000ec18dc003b0633000ec18bc003b0115000ec007400af0023002bc037c00af0057002fc208400bf0aa504434015e0c9e005785df8015e180a0057817b8015e05520057815b8015e0d96005783258015e1082005784318015e04460057810e8015e0046005782a88015e0c8a005782838015e0c92005780588015e0a3a005781668015e19a60057816a8015e0b4a005782d18015e0c86005784758015e00ae005f82248017e153e005f821a8017e0276005f83168017e0096005f80968017e0c62005f84fe8017e0c6a005f831c8017e1166005f843c8017e13b6005f80b58017e0056005f80bc8017e034a005f83528017e1426005f85618302a00af064f002bc2efc00af0643002bc13bc00af0551002bc191400af0507002bc192400af00b1002bc147400af0863002bc087400af0223002bc0adc00af0c05002bc0bdc00af02cd002bc334c00af0647002bc169400af05a3002bc011400af0a81002bc046c00af0ba7002bc302400af0465002bc2d9c00af0a71002bc11bc00af0a19002bc138c00af097b002bc195400af0b8d002bc013c00af07dd002bc285c00af09fd002bc05ec00af071d00804008e0c9e002380148008e0c760023831b8008e0c66002380118015e099a005782398015e08aa0057809d8015e025a098c8011c02ac004706570011c23ac0047064f0011c1924004706450011c02c40047062f0011c218c004702cd0011c0b7c004702d50011c1694004708210011c04e400470ab10011c017c004708870011c0dac004703ff0011c1184004706310011c0114004706810011c18d4004706230011c18e40047095d0011c199c004700570011c269c0047098f0011c1f74004701ad0011c008c1589011580558045600520115831d804560c6e01158319804560c920115828e8045619a6011583228045605aa011582d180456111a01158432804560d1601158318804560c520115844b80456112a0115831a8045612560115851980456025a01158279804560a0a0115831c8045609de01158513804560d6a0115832b804560912011582468045611d60115832a8045612c2011580c38045612ba011584c2804560aaa099e8087c0bdc021f06490087c191c021f06450087c0b54021f05a30087c1904021f08eb0087c018c021f088d0087c123c021f03930087c0f34021f05f90087c122c021f04390087c116c021f06310087c2ea4021f06550087c18d4021f06390087c2574021f099f035a4018e0c92006383228018e0b46006380318043e09ba010f81d68043e0cb2010f826c8043e0996010f82388043e08a6010f82838043e0ca6010f85838043e09e6010f808780456022a012785648303200c706490031c191400c700b10031c049c00c704cf0031c115c00c704750031c011400c7011b0031c23cc00c7006305324049e0156012783248049e0c8a012780588049e0c82012784758049e0dde0127831d8049e0c6e012783198049e0c5e012783258049e05aa012782d28049e0b460127809c8049e154a0127854f8049e088e012782288049e077e012784438049e1716012783168049e0caa012780258049e13d2012783188049e0c6a0127831c8049e12ba0127835a8049e134e012785788049e0de2012780d78049e0362012784f78049e14c20b8c8006c193c001b0c050006c0a9c001b02a90006c0bdc001b08630006c0b34001b0bbf0006c0034024f04850093c1134024f0a450093c134c024f00b5026b400360c9e000d8602800360552000d817b8003610c6000d816680036177e000d8669800360c92000d83228003605be000d816a800360b46000d84bf80036024e000d80948003609aa000d807580036001a01318261804c6122a013180d8804c6028e013184e2818820253064f0094c1924025306450094c02c4025305070094c1474025308630094c0b3402530bbf0094c334c025305510094c04440253044f0094c11ac025304c70094c0f94025300450094c13cc025304ef0094c1a5411e50111832780446177e01118322804460c8e01118324804460c96011186698044610c60111836580446180a0111817b80446022201298058804a60a0e012984b0804a6030e012980b3804a616d6012983e9804a60362012980de804a6020e0129853d804a6008a0129801681aaa024f05070093c1474024f02f70093c17fc024f04370093c1164024f03cb0093c121c024f04810093c1544024f01670093c13cc024f04ef0093c02cc024f01870093c1a3c0c3d) (ReplayFast.packedGroup 3 0x649001ac1914006b008b001ac224c006b03dd001ac00f4006b04ef001ac0424006b09f1043c4008e01560023816a8008e0006002383278008e03f2002385df8008e147a002382d18008e020a002384318008e059a002386028008e05ee002381548008e054e002383238008e0b4a002383258008e0032002381468008e15c2002383658008e057e0023816e8008e003a002384208008e102a0023801b8008e00520023816f8008e0046003581b0800d6075e0035804581332004708210011c011c0669001d832780076180a001d8153800760552001d817b8007610c6001d816680076177e001d816f80076003a002380468008e043a0114800ec193c003b0bbf000ec3014003b02a9000ec00a4003b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xab001ac07e4006b0003001ac193c006b0bbf001ac190c006b08eb001ac008c006b0551001ac0b54006b0a3d001ac168c006b0105001ac218c006b02cd001ac3014006b02f7001ac0aa4006b02a7001ac191c006b05a5001ac192c006b0019001ac0a34006b0ae1001ac1b2c006b02bf001ac0b74006b001d001ac2104006b0815001ac00dc006b) (ReplayFast.packedGroup 0 0x6b))))
def a11 : List (Nat × Nat) := [(6,0x3c01c20d5067030415c0ac0540280138098038010003c010), (12,0x1c20de06a830413e040), (14,0x3c01c20d506703041580a8050027013007d038817808001e), (17,0xe106a830415809f03e81e00e2040), (26,0x3841aa0c1056027c0fc07d0388100032011), (49,0x3880fe07e03e01aa0ce06082b015009c04c024410007c03880c005e01e), (135,0x7102020fe07e03e01aa0ce06082b81580a804e026012207c038818006001e), (136,0xf0070835419c0c1050027013007f03e81e40e00400178078032010)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb10015c1904005708eb0015c1bbc0057063b0015c18dc005706330015c18bc0057062b0015c0b34005708410015c0884005703370015c0c14005703250015c0d7c0057030d0015c012c005706830015c27cc005706250015c06bc005701b10015c19a400570a610015c2e340f5d0025816680096065a002581118018a0047064f0011c1b2c0047064b0011c1924004706450011c132c004704cf0011c0d3400470aa50011c2104088d0015805580056000600158327800560c9200158322800560162001581658005603f20015860280056054e0015800e800560c8200158475800560dde001582d1800560c8e001582d2800560c960015800c80056051a001585708005605ba001581548005605ee0015843180056059a0015808280056177e0015816f8005600460015828480056002a002582678009607b600258449800960cf20025809c8009613e6002585528009602ce0025831a80096035e002580de80096088e002583f2800960c62002581108009612aa002582318009615e200258009800961732076c800ac02ac002b02b7000ac000c002b064f000ac1924002b0645000ac02c4002b001d000ac168c002b0647000ac1694002b064b000ac07e4002b0c05000ac0064002b028d000ac2b84002b02a7000ac0414002b06cb000ac2efc002b02df000ac0084002b013b000ac03dc002b00150012c0fb4004b03b10012c00f4004b0b170012c2c64004b04750012c1e640bf5001580558005601ee0015809d80056004200158001800560c9e001583228005605be00158431800560c92001580fc80056177e00158602800560b460015808280056055200158153800560c8e001582d2800560c960015800c80056051a0015857080056003a00158011800560a1200158058800560c820015817b80056059a0015816a80056154a001580b380056002a0025802d800960c5a0025809f800960c620025831c818d2004702b70011c02c4004704dd0011c0eb4004703e90011c132c004701390011c00f4004700210011c03dc00470b190011c2c5c004705fd0011c088408e1001d8055800760b46001d8001800760c9e001d8323800760b4a001d83258007603f2001d8602800760032001d81468007615c2001d816e80076054e001d81548007605ee001d84318007604ae001d816680076020a001d836580076147a001d85df800760c92001d83228007605aa001d8014800760c76001d831b800760c66001d831780076003a002383cc8008e0fae002381118008e006e002380588008e00460025801a8009612c20025809c800960c360025809980096035a002580d8800960d0e0025801580096157a002584c78009600ea00258282800960cae0025844980096004a0b28801ac02ac006b0003001ac07e4006b064f001ac2efc006b0a3d001ac168c006b0105001ac3014006b02f7001ac0aa4006b0647001ac1694006b064b001ac0064006b028d001ac2b84006b06cb001ac0074006b0799001ac218c006b0257001ac1f5c006b0223001ac0b54006b02cd001ac0a9c006b0037001ac008c006b00350027c0ebc009f008b0266400d60156003580fc800d6000600358327800d6177e00358321800d611d60035851e800d60b4600358082800d6180a0035817b800d6055200358323800d60b4a00358325800d6003200358146800d615c200358365800d6003a003583cc800d610c60035812b800d60fae00358111800d605aa00358166800d6054e0035801b800d6004600358324800d60c8a00358058800d60052003582a8800d6005600358495800d6146600358099800d6011600358277800d60212003584f8800d610f208928015c18ec005706370015c18cc0057062f0015c18a4005706870015c18b4005706310015c18d4005706790015c04ec00570abb0015c03dc0057015906474008e0156002383278008e0c92002383228008e0162002380148008e0c760023831b8008e0c66002383178008e0c560023828e8008e10c6002381668008e19a6002383258008e0b4a0023851a8008e14aa002385288008e0c52002383438008e12ae002382778008e0a0e002383168008e1312002383188008e165a0023831a8008e0c720023833c8008e0122002383218008e06c2002381938008e060e002382a88008e0236002383418008e1432002383128008e09ea002383348008e171a002384c78008e144a002380bd8008e0e3a0922800ec02ac003b01f9000ec000c003b064f000ec2efc003b0a3d000ec3014003b02a9000ec00a4003b063b000ec18dc003b0633000ec18bc003b05a3000ec191c003b05a5000ec192c003b0019000ec0a34003b0ae1000ec0b74003b02a7000ec0bdc003b0863000ec0b34003b0105000ec1b2c003b02df000ec0b54003b02bf000ec0074004708410011c2054004700370011c008c0057002b001ac011c006b0055051a400ae0156002b8011800ae0aa2002b8001800ae0c9e002b8324800ae0c8a002b816a800ae03f2002b85df800ae147a002b82d1800ae020a002b8431800ae059a002b8602800ae05ee002b8154800ae054e002b8323800ae0b4a002b8325800ae0032002b8146800ae15c2002b8365800ae057e002b816e800ae003a002b8420800ae102a002b801b800ae0162002b8014800ae0c76002b831b800ae0c66002b8317800ae0c56002b8321800ae006a002b84a8800ae14aa002b8528800ae069e002b819c800ae0c46002b809d800ae0096002b8096800ae13fa002b848b800ae13b6002b80b5800ae01fa002b80158013e0306004f80bd8013e1072004f83d88013e01ce07ae801ac02ac006b0003001ac193c006b0649001ac1914006b02d5001ac07e4006b0bbf001ac28f4006b05a3001ac0414006b0863001ac0b34006b0c05001ac0bdc006b02a9001ac0a9c006b0647001ac1694006b064b001ac0064006b028d001ac2b84006b06cb001ac0afc006b02dd001ac0074006b0841001ac2054006b0037001ac02c4006b00350027c0e44009f039f0022c03dc12cd) (ReplayFast.packedGroup 3 0x2380118009610820025840a80d0a004702a70011c0aa4004708630011c095c0047064f0011c1b2c004702df0011c008c004b008d0012c1f5c0685002381668008e04460023810e8043a002b00ab000ac0074002b05a3000ac000c002b064f000ac191c002b05a5000ac192c002b01f9000ac3014002b0019000ac0a34002b0ae1000ac0b74002b02a7000ac0aa4002b02f7000ac218c002b02cd000ac0414002b06cb000ac2efc002b02bf000ac0054004700230012c0d8c004b08410012c088c00c500238011800960c9e002586028009605ee00258166800960d9600258325800960c9200258322800960b4a0025801580096004a00358552800d606be003581118018a005700ab0015c04ec0057))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6470004c16940013064b0004c07e400130c050004c00640013028d0004c2b84001302a70004c0aa4001302f70004c218c001302cd0004c041400130a3d0004c2efc001302df0004c0b54001302bf0004c0074001300150004c008c001302b70004c0024004b08150012c08640119002383278008e180a002381538008e0d96002385df8008e0c96) (ReplayFast.packedGroup 0 0x1300ab0004c168c001300030004c193c0013))))
def a12 : List (Nat × Nat) := [(4,0x1c20d5060827c0e2040), (34,0x2b810007d038813c07c03b01800bc05a011)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5ad0007c18b4001f00150007c1a34001f06310007c02b4001f0b9d0007c003c017d001d82ca800760b1a001d83038007604c2001d81128200a002b00ab000ac1c0c002b0be5000ac18cc002b062f000ac0bec002b02f9000ac099c002b05a5000ac168c002b02cd000ac0044002b0a35000ac1a1c002b006b000ac01dc002b0725000ac1a24002b070905f840046015600118166800460c5e001182d2800460b46001180388004600fa00118041800460d1600118443800460e120bf08007c059c001f06ef0007c23ac001f04ef0007c0314001f01810007c06dc001f05f30007c0bc4001f07d90007c1e54001f0bc10007c29ec0c81000980558002609de0009801f800260a3e0009831480026112a0009851a8002601060009800280026017e000980608002601860009806380026178a000983d6800260f4a0009840e8002612420009800880026001e00098273800260a62000985d282302000300ab0000c08f4000300030000c215c000307030000c3054000306b50000c2454000302fb0000c16b4000305ab0000c1c9c000302f90000c0994000302630000c09a4000302670000c1694000305a30000c267400030a590000c2e74000306310000c18b4000306290000c24ac00030a330000c00fc0003051f0000c00240003088f0000c02b4000300170000c03ac000300150000c0004003b0219000ec23a4003100018447800060d6a0001848a8000614b2000180758000602ce000180e280006015a0001831680006112a00018285800060c7e000184468000612b20001861f80006154e0001805f80006173e000185da80006018e0001806580006019a000180c080006036e000184778000611e20001858780006168e00018374800060d8a000183ee8000615b2000183e9800060002001d82a581aba003300ab000cc16540033079f000cc082c0033076f000cc1734003305c7000cc174c003305cf000cc08e400330589039c40056112a0015844b8005618fe0014800bc0aa4002f059305904005609e600158277800560a3e0015801f800560a16001580e280056175e0015805f80056093a001580628005601920015800b800560f460015807181f02001b01ed0006c1594001b023b0006c08dc001b07610006c085c001b020f0006c2f240ff5000980558002600060009842b80026133a000985ce800260c620009831680026112a0009831480026047a0009860a800260d6a0009848a8002605f20009817d8002604ca00098131800260b6a000982d9800260b56000982d68002604d2000981338002603f2000982d2800260b460009838b800260b1a000982c3800260c0e000981608002610060009800480036146a000d8111800361712000d837e80036001a00158147800560eaa001583a88005603c206048006c02ac001b07630006c1d94001b06e70006c159c001b0565011940026007e0009815b80026010600098002800260e86000983b4800260552000981538002601d60009852280026175e0009825280026093a0009807982ba2000700ab0001c07e4000702df0001c0b54000705a50001c168c000702bf0001c000c0013064f0004c218c001306450004c191c001306490004c192c00130bbf0004c28f4001306cb0004c3014001301050004c0b34001302570004c0bdc001302a90004c0a9c001300190004c0b740013028d0004c2b84001300090006c2674001b063b0006c18dc001b06330006c18bc001b00150006c0074001b00230006c02cc001b09610006c0034004b02b70012c00bc004b01330012c1f5c004b06290012c1a1c004b00370012c18b4004b06310012c18d4004b06790012c051c004b0abb0012c06c40c35000d80558003605aa000d800a800360c9e000d832480036003a000d801180036030e000d84b0800360c8a000d8059800360a3a000d84ce800360c76000d831b800360c66000d8317800360c56000d8602800360552000d817b8003610c6000d81668003619a6000d832380036001a0025819580096146a0025852a8009614a2002581a98009606020025818e8009606a2002581a5800960a0a002583148009609de002580488009602ce002585048009618ba0025834580096174e002582f9800960206002580168009601fa0025810c80096037e002584c1800960d3e002584ee80cca001b08630006c088c001b021d00064008e05aa0023800a8008e0c9e002386028008e05520023817b8008e177e002383248008e0c8a002384318008e024a002381ab8008e04460023810e80032003b02d5000ec0054003b064f000ec3014003b02a9000ec0bdc003b06cb000ec2efc003b064b000ec1924003b0645000ec2104003b001d0011c049406ad001d8327800760c8a001d843180076059a001d82d180076180a001d817b80076177e001d81108007605aa001d800a800760c96001d840a8007612fe001d8283800760c92001d815480076054e001d8365800761082001d801b800760162001d81628007612c2001d80c380076003a0023835a8008e122a002380758008e0aa2002380b38008e0222002382f98008e007a002380de8008e037e002381ef8008e0772002381e28008e14be002383df8008e14c6002384ee8008e15820023834e817ba003b02d5000ec0054003b064f000ec2584003b0649000ec1914003b0bbf000ec218c003b02cd000ec3014003b02f7000ec0aa4003b02a7000ec1b2c003b064b000ec2104003b0815000ec00dc003b00b1000ec0b14003b0639000ec224c003b0635000ec051c003b0631000ec186c003b062d000ec06c4003b0629000ec04cc020d00158055800560c9e0015860280056054e001581548005605ee0015843180056059a0015836580056177e0015832580056148a0015826b80056122a0015835a800560c720015831a800560c6200158316800560c520015800a800761082001d840a80076146a001d804b800da002b04d3000ac2914002b02cd000ac334c002b0645000ac1134002b00b5000ac1214002b0219000ac08740129) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xaa70011c02fc00470bab0011c06dc0f75000f80558003e0a1e000f85f58003e182a000f835a8003e122a000f817d8003e0b66000f82d68003e0b4a000f801f8003e001e002383218008e11d60023847a8008e0dde002384788008e173a002383188008e0c5a002384468008e187e002383148008e112a002380048008e146a002383408008e000a002380e48008e0c460023852d8008e0cce002383cb8008e0df2002384b48008e05ce0023844b8008e00a60023827982a5a001f050f0007c1694001f01c50007c003c00110015805580056047a001582d2800560b460015810f800560e120015847482d6a001f01c50007c00fc001f051f0007c143c001f0be50007c18cc001f02fb0007c16cc001f) (ReplayFast.packedGroup 2 0x7c02ac001f050f0007c0bbc001f0beb0007c1c0c001f0be50007c18cc001f062f0007c18ac001f02fb0007c0be4001f02670007c147c001f000f0008c203c0023092b0008c2944002306290008c1a1c002309570008c0104002300110011c18b40047068b0011c18c400470b9d0011c1bbc004708eb0011c190c004701c50011c059c0047))))
def a13 : List (Nat × Nat) := [(0,0x3c01c20d506703041760a804f8270130070), (1,0xe106a830413e040), (4,0x5f80540260124090040014008203e01c007803a019), (6,0x2000fe072037c1b40cc064031417c0bc05d82c81600ad050027c12e091047021c10803a), (7,0x38a10007f03c41aa0be05d82d815c0a804c02400f205e028010403c01d), (10,0x7883901aa0c105d82bc13e084), (11,0xf907803901c20d506403141820a8), (12,0x1e40e406082f81760b005782b411c03a), (14,0x8003d01e20e406082f81760b70540280128084)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x378054800de038200378290800de146a00378519800de00860037801a800de017e0037803e800de01060886801ac23ac006b0643001ac0314006b01a1001ac06dc006b0a6d001ac2afc006b090d0441400ce015600338001800ce0a420033842b800ce05f6003382d5800ce03f2003382d6800ce0e46003383b4800ce05a60033863c800ce05120033860a800ce0d6a0033848a800ce0e4e0033817c800ce04ca00338131800ce0b6a003382d9800ce0b4a003382d1800ce0b3e0033815f800ce0c6200338448800ce0c5a00338314800ce112a00338495800ce146a00338285800ce008600338041800ce000a00338017800ce005a003380e4800ce038200338321800ce11d600338377800ce11de00338329800ce0cb6003382c9800ce1216003383af800ce052e003382e4800ce101a0033811f800ce0022003384da800ce0b2e00338519800ce112e00338574800ce0946003384db82202005f00ab0017c215c005f02f90017c0bec005f02690017c099c005f05a50017c168c005f02d10017c029c005f00a50017c2234005f088f0017c087c005f07090017c23a4005f06dd0017c2e6c0c11002d8055800b60c52002d8495800b6112a002d851a800b6000a002d8041800b60086002d8285800b60012002d805f800b61466002d8060800b60b32002d83c5800b6056607a08012c215c004b0c150012c1ad4004b09150012c0be4004b02fb0012c0994004b02630012c099c004b05a30012c2674004b0a590012c005c004b0b1f0012c2914004b0b9d0012c03ac004b05510012c2244004b00230012c110c004b002501cd400ae0b36002b83bb800ae0f12002b82e8831ca004b00a90012c0714004b050f0012c3054004b06b50012c0be4004b02fb0012c0994004b02630012c0b54004b05a30012c1544004b00230012c12ec004b049d0012c12d4004b00250015c1944005700d10015c198c11f9002380548008e0bb6002383798008e1702002385fe8008e094a002382a18008e027a0a92800ec02ac003b0001000ec000c003b0857000ec3054003b06b5000ec2454003b02fb000ec16b4003b05ab000ec1c9c003b02f9000ec0994003b0263000ec09a4003b0267000ec07e4003b02d5000ec1694003b05a3000ec0bdc003b02a9000ec0aac003b02a7000ec093c003b025f000ec096c003b0255000ec03ac003b099d000ec2964003b0a45000ec143c003b0b9d000ec1544003b0631000ec2244003b062d000ec02a4003b0629000ec2254003b092b000ec007400470a350011c1bf4004700230015c30fc00570c7f0015c2d54005700e10015c0ba4005700250015c176c005706f30015c2e040057088b0015c2e7c12b90025825d80096093a0025825a8009617460025808f8009601fe002584688009617b6002580de8186a004700ab0011c18a4004708950011c24ac0047001d0011c28d4004701870011c02a4004705510011c14840047050f0011c16d4004705b30011c16b4004705a50011c008c004b003f0012c28cc004b08290012c1e2c004b02bd0012c15ac004b02b30012c0754004b05e30012c200c004b08970012c0ab4004b058b0012c13cc004b02cf0012c0264004b009f0012c1a5c004b07c50012c2e0c004b04f10012c0134004b0a6f036c4008e0152002382a88008e0a42002382878008e017e002380d08008e13ca0023824e8008e023e0023807f82c9a003b00a9000ec1544003b0521000ec143c003b0043000ec020c003b00bf000ec0684003b09e5000ec1274003b011f000ec03fc164d000180558000600060001842b8000605f6000182d5800060b5a0001817c8000604d2000181338000603f2000182d2800060b460001815f80006047a000182ca80006001e0001800e800060002002381448008e17ce002380898008e18f2002382ee8008e0da6002384098008e05ee0023812f8008e05a6002384ce8008e16ae002385ce8008e17d6002383188008e0c5a002383148008e125600238004828ca003b00ab000ec1654003b023d000ec000c003b0857000ec1c0c003b0c15000ec1ad4003b0915000ec0bec003b05ad000ec16ac003b0727000ec0be4003b0263000ec16d4003b0269000ec099c003b01f9000ec1694003b05a3000ec1644003b075b000ec1c54003b001f000ec2b7c003b01cf000ec0ae4003b06fd000ec204c003b0605000ec178c003b0751000ec0b74003b0015000ec2674003b0a59000ec005c003b0b9d000ec03ac003b0631000ec0714003b088f000ec02b4003b0167000ec00740047025f0011c0a3c004707630011c15b400470be90011c08ec004702f10011c0b3c004705f30011c06cc011d001d83b48007603b60616800ac0aac0e45000f80f2820a2000300ab0000c16540003023d0000c000c000308570000c3054000306b50000c2454000302fb0000c16b4000305ab0000c1c9c000302f90000c0994000302630000c16d4000305b30000c09a4000302670000c07e4000305a50000c168c000302bf0000c0004001f02ab0007c1b4c001f07230007c1da4001f02dd0007c0b4c001f001d0007c0054001f0beb0007c003c004708130011c0044004706e10011c195c004708eb0011c23d4004706ef0011c23bc004708f10011c2e74004706530011c1954004706310011c18b40047088f0011c2234004709590011c30fc004706290011c225400470a330011c28d4004706810011c00140047003f0011c13bc004706230011c199c004709690011c00cc004700490011c0174004707e10011c196c00470b510011c2b14004709a503ee400460b26001183af80046052e02608007c02ac001f0beb0007c2f94001f06330007c18bc001f062b0007c0be4001f02fb0007c0994001f02630007c0bbc001f000f0008c185400230a4f0008c1c84002308110008c28cc002300830008c0014002306290008c255c0023062d0008c1a2c002306310008c2e74002306ef0008c23ac002306430008c0714002301670008c2a9c00230bab0008c1eec002301ad0008c06cc161d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x50f002ec1a1c00bb0689002ec01040079005780e08015e0b26005782c68015e0cae005783468015e0aa2005780b38015e1552005785fe8015e1136065c8027c02ac009f06ef0027c23ac009f06430027c18ac009f08570027c0be4009f09b50027c0984009f05970027c00dc009f092b0027c293c009f0a510027c1a1c009f06890027c0104009f050b001e400de0dde00378475800de0c86003784bc800de0c5600378286800de006e004f83438013e0d12004f801e8013e0086004f801f82952007b04f3001ec01dc007b0187001ec02a4007b01c1001ec1484007b07f1001ec02fc007b00c7001ec0324007b01a1001ec2dfc007b09df001ec2afc132500378055800de0a1a00378475800de0c86) (ReplayFast.packedGroup 2 0x1bc02ac006f06ef001bc23ac006f0643001bc215c006f02fb001bc16ac006f05ad001bc1c8c006f0c79001bc0b74006f0769001bc2f94006f0633001bc18bc006f062b001bc0be4006f0265001bc16d4006f05b3001bc09a4006f004f001bc094c006f0225001bc0044006f0c03001bc00dc00bb0657002ec24ac00bb0a4f002ec294400bb))))
def a14 : List (Nat × Nat) := [(0,0x3841aa0c105d82a013e070), (7,0x35418a0bc05d828013e09d), (8,0x2000f907a03c41b00d106082f81780a0), (10,0x3c41c20dc06c0304140091), (14,0x8083841aa0c1054027c130070), (17,0x1c5078033819008003f81f40e807002f013408203b), (18,0xfe07e03c01c20d506703041740a804c01c00bc041), (21,0x8003f81fa0f406f83701820ba), (22,0x17e01b80c10540280130094049024010005002080f807801e), (23,0x31a03c41aa0c104f810407e03b), (25,0x19702000f107083541820ba054027c13007d), (26,0x7563819a1c2820fe067033010007d02f011407c03c01d8074032011), (27,0x6b134384001fc0f1070835419c0c105f02e01500a004c01f408203b), (30,0x1ac40fe07d02f011408203b01c00b4052020), (43,0x76b32e98d8bf20cc064030417207f03e817808203b)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x378519800de112e003785ec800de111a0037802082c52006701870019c000c006701c10019c18b4006708570019c1c0c0067058f0019c0bec006705b50019c16cc006701f90019c168c006700430019c008c006702410019c08fc0067088d0019c28c40067088f0019c01c40067006d0019c2c54112d002380558008e0086002382868008e030e002380e08008e0152002383148008e0a2e002382c78008e10ae0023817c8008e05f6002381328008e04c6002382da8008e0b56002382d68008e04d2002382d28008e0b46002382cf8008e16820023859c8008e14660023844b8008e00fa002383f88008e017e002380628008e0182002380618008e0192002380d08008e036e002385368008e1396002385618008e157e002384188008e081a002382a182ad2003b00ab000ec061c003b0003000ec0704003b00a9000ec0094003b0289000ec0b74003b062d000ec18a4003b0517000ec215c003b0703000ec0004003b058f000ec3054003b06b5000ec2454003b02fb000ec16b4003b05ab000ec1c9c003b02f9000ec0994003b0263000ec16cc003b0269000ec099c003b01f9000ec1694003b05a3000ec167c003b0023000ec03ac003b02a9000ec242c003b075f000ec1da4003b0b3d000ec0bb4003b0291000ec1d0c003b092b000ec00740067080d0019c089c006706fd0019c14340067023f0019c26e4006709bb0019c2ce400670a330019c2234006708970019c2f641869002380558008e0006002380e08008e004a002381448008e05ba002383168008e0c520023842b8008e182a0023835a8008e05f20023817d8008e04ca002381318008e0b560023816a8008e0b4a002382d18008e0a1e002382a88008e00460033825d800ce093a0033825a800ce0ca2003385d1800ce01a200338554800ce0cc600338447800ce123a0033847e800ce047e0033856f800ce0372003380de800ce037e00338495800ce107600338412800ce01fe003380b2800ce17b60033843c800ce01b20033806a800ce0a6a00ee8012c02ac004b062d0012c18a4004b00030012c215c004b07030012c0004004b0c150012c1ad4004b09150012c0bec004b05ad0012c16ac004b07270012c0be4004b02650012c098c004b02690012c099c004b01f90012c1694004b05a30012c31e4004b05dd0012c1b4c004b02f70012c0aa4004b02a70012c093c004b0a590012c03ac004b0a450012c02a4004b01870012c0094006707430019c28d4006706fb0019c02dc006707550019c1d440067088d0019c0ae4006702bd0019c01c4006700050019c223c00670adf0019c07840067092b0019c178c006700430019c078c006707ed0019c1fac00670a330019c29fc00670c17024e400960156002580018009610ae0025860a800960d6a0025848a8009605f6002582d6800960b56002583938009603f2002583698009614b20025863c80096054e0025852280096030e00258054800960b46002581548009601d60025812a80096049e0025817b800960c5a002583148009600020025817c8009604ca002581318009604d2002582d2800960dfa002583aa800960ea20025815c80096057a0025800280096111e0025856f8009603c200258495800960bc6002582b58009603c6002582b88009614660025840b8009612be0025801f8009609de002585ec80096112e0025861d80096182e049c8002c02a4000b05170002c059c000b085f0002c028c14f9000180558000600060001842b80006182a0001835a80006122a0001817d800060b5a000182d5800060e4e0001817c8000604c6000182da800060b66000181348000604ce000180fc800060b4a000182d180006000200058002800960b220025838a80096003e0025815c8009603be0025837e80096002a0025840980096133a0025852c80096002e002585ce8009601d600258318800961122002580e280096111e0025828b8009601520025827d8009602ce002580478009603660025805180096003a0025816e8009618f20025815380096049e00258522800960ea2002580c380096057a085e800ec02a4003b0831000ec17cc003b0a45000ec0bc4003b059b000ec0a9c0eed00058055800160002000580018001610ae0005860a800160d6a0005848a8001605f6000582d6800160b5600058393800160b6a000582d98001603f2000582d2800160b46000582cf80016057e0005800e8001618f2000583b48001605ba000581448001605a60005801580016004a000583918001600660005852d800160c8200058475800160dde0005847780016173a00058329800160c6200058448800160c5a00058017800160a2e0005831480016112a000580168001612560005851a800160a16000580e280016017a00058002800de0cb2003782c9800de1216003783af800de05c60037814b800de0b9200378406800de047e00378008800de136a003782cb800de14660037844b800de002600378279800de178a0037802481f0a006700ab0019c000c006708570019c0bec006705ab0019c07e4006705ad0019c1c8c006707690019c0b4c006707270019c16d4006702f90019c09a4006702670019c2f94006705a50019c168c006702bf0019c148400670033001bc2e74006f06ef001bc23ac006f0643001bc0704006f0037002bc1a1400af062d002bc00b400af02d1002bc02bc00af00ad002bc223400af088f002bc087c00af0709002bc23a400af06dd002bc2e6c0c1100378001800de10ae0037817d800de0b5a003782d5800de0e4e003785ce800de0dde00378475800de0c86003780e0800de0c6a00378290800de03f200378391800de0ed200378169800de18f200378144800de05ba003785f2800de0c660037817c800de04ca00378131800de0b6a003782d9800de0b4a003782cf800de057e00378054800de005a0037802b800de006e005d811f801760d1a005d8027801760cae005d8485801760ebe005d82e482f5a009f01c10027c1544009f01670027c2aa4009f0bfd0027c226c0cb9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x1d835a80076122a001d817d800760b5a001d82d5800760e4e001d817c8007604ca001d8131800760b6a001d82d98007604d2001d81338007603f2001d82d180076003a002183218008614b200218155800860e4600218017800860ed20021851a8008605a60021801980086006e00218446800860042004980248015e047e005780f78015e0492005780f98015e1462005784148015e0b160057838a8015e00da005785198015e0582005780998015e112e005784aa8015e18ce0057802981f9a009300ab0024c18b4009306290024c28d40093088d0024c0084009300710024c215c009302fb0024c16ac009305ad0024c1da4009302d30024c3054009308eb0024c23bc0093058f0024c0be4009302650024c16d4009302690024c1694009305a30024c167c00930b410024c2ce400930a330024c225c009309550024c010400930c670024c2c5c009300530024c0514009301410024c29a411b900378055800de0b4a003782d1800de04820037847482c42006704b90019c176c0951001d805580076004a001d816e800760c5a001d8314800760006001d842b800760e06001d8000800760b1e001d817c8007605f6001d8132800760b6a001d82d5800760b5a001d81348007604ce001d80fc800760b4a001d82d1800760b3e001d80e080076030e001d800e800ce055600338391800ce146a00338019800de12560037838a800de03be003780f9800de03e200378447800de16820037859c800de1622) (ReplayFast.packedGroup 1 0x760156001d8012800760512001d8316800760c52001d80018007610ae001d8381800760002001d82c780076182a))))
def a15 : List (Nat × Nat) := [(0,0x1c20d506082a013e070), (2,0x1c503f81e80f204101d80dc034016), (14,0x31a03841aa0c104f81f40e003b), (17,0x17e02000e106a830417c0a905001fc0fa05e02080ec032011), (18,0x31a03841bc0d5060827c0e003b), (25,0x7141fc0ce06603200fc04e), (27,0x7883901aa0c105782a413e084), (39,0xcba0cc06401fc0fa07902f0104076037)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x92b002fc159400bf0569002fc2f8c00bf0a35002fc13bc00bf074f002fc280c00bf057f044b400de01560037800e800de0002003782c7800de00060037842b800de05f20037817d800de04ca00378131800de0b56003782d6800de04d2003780fc800de0b4a0037801b8017e05ba005f863c8017e0bba005f83698017e049e005f812f8017e0e86005f84ce8017e0dfa005f85ce8017e0eaa005f83a88017e1122005f80f28017e03ce005f83028017e0dda005f82b48017e0ec2005f840f81cda006f0003001bc02bc006f02cb001bc0704006f0521001bc008c006f001d001bc0004006f0857001bc3054006f06b5001bc2454006f02f9001bc0bec006f0265001bc098c006f05ab001bc16b4006f0267001bc0b54006f05a3001bc017c006f099d001bc00dc00cf0b9d0033c222c00cf06310033c224400cf05db0033c034400cf023d0033c12ec00cf04b50033c2e4c00cf066f0033c194400cf06630033c138400cf0b430033c06f400cf00630033c0aa400cf00eb0033c143c00cf05510033c297c00cf083b0033c223c00cf02ed0033c058c00cf05870033c20fc0ce5006382c78018e03f2006383b48018e00ae0063811381d0a00bf00ab002fc000c00bf00af002fc070400bf0521002fc008c00bf001d002fc000400bf058f002fc215c00bf02f9002fc0bec00bf0265002fc098c00bf05b3002fc16ac00bf05ad002fc099c00bf0be5002fc07e400bf02d5002fc0aac00bf0723002fc08a400bf0021002fc015c00bf0891002fc2e7400bf06ef002fc25d400bf0977002fc334400bf08eb002fc195c00bf050f002fc017400bf0685002fc18b400bf0629002fc28d400bf0071002fc02fc00bf0181002fc068400bf01b705e84017605f6005d817c801760de6005d80688125a00af023d002bc165404c100378055800de05f20037817d800de04ca00378131800de04ce0037860a800de05aa003782d2800de0b460037815f800de133a003785ce800de0cf200378336800de0c6200378448800de028e003782ed800de0de600378069800de0c5a00378255800de0822003781b7800de173e00378314800de0ca2003785f1800de0d0200378331800de0c46003785a1800de0cce003780d5800de0372003780df800de171a0037861b800de01da00378511800de01ba003785b6821e2004700ab0011c0074004700010011c163c004700030011c215c004702fb0011c16d4004705ab0011c07e4004702bf0011c008c006f099d001bc2e74006f0631001bc2244006f062d001bc18a4006f0be3001bc0104006f003f001bc28d4006f092b001bc074c0eb5002380558008e003a002380008008e0b1e002380018008e10ae0023817c8008e05f6002381328008e04c6002382da8008e0b56002382d68008e04d2002385f28008e03f2002382d28008e0b46002382cf8008e0556002383698008e0e46002381148008e0046003785a0800de04c2003782ca800de0d0a00378316800de0c520037851a800de00820a328011c02ac0047023d0011c07cc004706850011c1c540047062d0011c1bdc004706290011c010c1469001d8055800760002001d82c7800760006001d842b8007617ca001d8319800760c5e001d83158007605f6001d82d6800760b56001d83938007605f2001d81328007604c6001d82da800760b66001d81348007604ce001d80fc800760b46001d838180076003a002383188008e0c6a002385ce8008e0dde002384bb8008e133a002384758008e0d06002381558008e0da6002383918008e006e002383218008e00560023816e8008e0512002383208008e00420023832b8008e0a1e002380278008e00460057811f8015e03de005781248015e1462005785f08015e0e26005784148015e00da005780298015e008208108011c02ac0047058f0011c000c004708570011c2f94004706330011c18bc004702f90011c0bec004702650011c16d4004705ab0011c16b4004702690011c07e4004705a50011c168c0047059f0011c2d0400470b390011c0124004700530011c1c940047068b0011c2274004706290011c008c00af0adf04724014e005e00248024c000c009308570024c2f94009306330024c18bc0093062b0024c0bec009305b50024c16ac009301f90024c012400a700430029c010400a70a4f0029c204400a701df038a401260156004980018012610ae004985f2801260c6600498317801260c560049817d801260b56004982d2801260b46004983898012612a20049852a8012615be0049801f819d2005f00ab0017c01c4005f00670017c1a241469002580c380096038200258054800960a2e0025805f800960fe2002580d080096157e0bb68010c0a4c0ebd001d80018007610ae001d8381800760002001d860a800760d6a001d848a8007605f6001d82d6800760b56001d8393800760b66001d801280076003a00218010800be005e0049852280126054e002a8017c02ac005f00030017c02a4005f062d0017c18a4005f08570017c1c0c005f058f0017c0bec005f05ad0017c16ac005f07270017c3054005f06b50017c0be4005f02650017c098c005f05b50017c16cc005f02690017c099c005f01f90017c1694005f05a30017c167c005f02ab0017c1c8c005f00370017c1da4005f002b0017c28d4005f088d0017c0b4c005f003b0017c1904005f00710017c23ac005f08f50017c23bc005f08f10017c1a04005f06550017c188c005f09a50017c199c005f002f0024c2d0400930b390024c28cc009308970024c2554009300410024c004c00930b170024c2d94009308f90024c014c14c1002f8055800be111a002f8038800be0c5a002f8314800be10ae002f8381800be0b1e002f817d800be0b6a002f82d9800be0b56002f817c800be0b46002f811f800be03de002f8124800be03e6002f8518800be1052002f82c5800be0e2a002f8036800be1466002f8160800be0266002f844b800be12aa002f8009800be0fce002f8567800be00a60b648010c296400430a5b0010c0aac0055) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x13842b8004e05f6001382ca8004e001e0013811e8004e006e001380e08004e00460013800e8004e0002001382c78004e182a0013835a8004e122a0013817c8004e04ca001381318004e0b6a001382d58004e0b5a001381348004e04ce001382d28004e0b460013815f8004e0552001381558004e04be001380758004e133a001385ce8004e0c62001383168004e111a001383148004e139e001384748004e16b60013800c8004e17c60013844b8004e00260067802f8019e1256006782778019e18760067824e8019e00ce006b83b0801ae0eca006b839b801ae051e006b80f381d4200cf00ab0033c03fc00cf02af0033c1bb400cf081d0033c274c00cf0175052f4017e03a6075a8009c02ac0027023d0009c0bcc002701f90009c1d0c00270a350009c1774002706a10009c004c00bf092b002fc1c5400bf01dd002fc07b400bf05e3002fc084c17d1001380098017e00fa005f82778017e1876005f824e8017e096a005f807f832ba006f00ab001bc000c006f01c1001bc0074006f0001001bc163c006f0857001bc3054006f06b5001bc2454006f02fb001bc16ac006f05ad001bc0be4006f0269001bc07e4006f05a5001bc168c006f02bf001bc02bc006f0037002fc0a2400bf06fb002fc2f9c00bf0c79002fc1b4c00bf02a9002fc093c00bf025f002fc267400bf00eb002fc1d5400bf0751002fc2e7400bf050f002fc0af400bf0631002fc224400bf062d002fc24bc00bf0605002fc18a400bf) (ReplayFast.packedGroup 0 0x4e0156001380fc8004e0006))))
def a16 : List (Nat × Nat) := [(9,0x10107083541820bb04f81fc0fa070), (14,0x1c20d5060827c0e003b), (16,0x4001f20f407883601700a9), (18,0x34383380fe07d02f011408203b01c00c005e020), (23,0xbf40ac048010406202f), (27,0x70835418209f03f81f40e002f), (36,0x16a01c20d506082f817009f04e024006c021), (41,0xd0e5fa06702b012007f03e817808a04101d80e005e020), (43,0x4001820bb05c02c014009f), (46,0x38a0cc06402e80ca03a), (47,0x3601700a90500264128091), (49,0x8003c01c20dc06c03381980c806082ec15209f)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x177003bc162c00ef02c103e14008e0156002382a88008e010a0023808d8008e10ae002385f28008e0d0a002383168008e0c52002382908008e03960023803b8008e112e002382cb8008e004600798519801e6007e00798557801e617de00798364801e603460c1e803bc0bac00ef02f9003bc04b400ef0c53003bc1ed400ef0bef003bc055c00ef01a3003bc234c1705006782c881c52004700ab0011c021400470be50011c1a140047062d0011c18a4004701cb0011c0bec004705b50011c16b40047078b0011c0acc004701d50011c28d4004700430011c2abc00470bef0011c03e4004709270011c053c1789001380558004e00060013842b8004e1122001385ce8004e0dde0013817c8004e05f6001381318004e04ca0013802e8004e0002001384bc8004e0b5a001382d58004e0e4e001384758004e0c860013849a8004e17ca001383428004e0c5a001383148004e0a42001380e58004e05e6001381758004e0b6a001382d98004e04d2001381338004e03f2001382d28004e0b46001382c78004e0026002381548008e049e0023812f8008e04aa002380338008e004600778519801de1052007783c5801de03c600778159801de0bc600778038801de00ee00798601801e600da007982bf801e6146200798416801e60e2e00798102801e60e96007982e4808ba00ef00ab003bc1bf400ef06ed003bc1d9400ef028f03aa401c60b1e007180f0801c60aca007180f6801c60ad200718518801c60e9e007182ee801c600da00718160801c605a60071844b801c6025a0b048035c07740e29002380558008e05e6002380018008e10ae002385f28008e0d0a002380098008e0552002381278008e04be0023812a8008e00ce002384488008e173a002383778008e11d60023832b8008e0a1e002382c78008e05f6002382d68008e0b56002383938008e0c86002383168008e0c52002380008008e05f2002381328008e04c6002382da8008e0b66002380fc8008e0b4600238011801ae0dee006b838a801ae03be006b802f801ae1462006b8447801ae146a006b8036801ae0b16006b8056801ae0082006b84ea801ae112e006b8160801ae0192006b809682a5a00cf00ab0033c18b400cf06290033c000400cf02eb0033c000c00cf08570033c0be400cf02fb0033c099400cf02690033c099c00cf05a50033c168c00cf00890033c01cc00cf007f0033c28d400cf088d0033c225c00cf06fd0033c1c2c00cf0bc70033c173c0e81002380018008e10ae002384488008e173a002383778008e11d6002380098008e05520023832b8008e0aa20023817c8008e05f6002381318008e04ca0023802e8008e0002002384bc8008e0b5a002382d58008e0e4e002383218008e126a002380e58008e04ce002380118019e0bba006781698019e13ce006785858019e17de006780d18019e02560c448011c02ac004700030011c00fc004708570011c224400470b9d0011c1bbc004708eb0011c004c004702a90011c195c0047050f0011c097c0047024f0011c163c004702f90011c0bec004702630011c09940047005d0011c0004004709790011c16b4004705ab0011c1c9c004706430011c24d400470be50011c1a14004702690011c099c004702d50011c1694004705a30011c0b74004702890011c00740047088d0011c23a40047070b0011c008c00cf00ad0033c223c00cf08170033c07fc00cf072f0033c175400cf074d0033c171c00cf05890033c172c107d0023801f8008e0a1e002384488008e173a002384bc8008e0dde002382908008e03960023817c8008e05f6002381318008e04ce0023860b8008e017e0023824c8008e17de002380af82fe2003b0521000ec072c003b00af000ec2dcc003b01b7005f4004e0156001382c78004e00060013842b8004e05f6001382d68004e0b56001383938004e1122001385ce8004e0dde001384758004e0c86001385f28004e0d0a001383168004e0c520013817c8004e04c6001381328004e00ba001382908004e0002001380e58004e05d6001382da8004e03f20013816a8004e18f2001383b48004e05ba001381448004e0e860013802f8004e0dee001382868004e0026001d8168800760482001d80f7800760492001d8446800761052001d80398007616e6001d851980076036e001d801f802fa002700ab0009c215c002702fb0009c16ac002705ad0009c1da4002702d30009c163c002708910009c2e74002706ef0009c23ac00270be50009c1a140027062d0009c18a4002709790009c072c002702f30009c0bac002702f90009c0994002702630009c16d4002702690009c1694002705a30009c167c00270b410009c2ce400270a330009c225c0027003f0009c13bc0027007f0009c270400270b910009c054c002701830009c195c00270a750009c1acc092d000180018000610ae0001860a800060d6a0001848a8000605f6000182d6800060b56000183938000600020013800e8004e0046001380098019e0c860067852c8019e11d60067801b8019e0dde006785ce822420047001d0011c00040047058f0011c000c004708570011c3054004706b50011c2454004702fb0011c16b4004705ab0011c1c9c004702f90011c0994004705b30011c099c004701f90011c008c00cf023d0033c165400cf00370033c291400cf02a70033c1ddc00cf07970033c2ce400cf029d0398400de0b1e003780fc800de0556003781148015a004702fb0011c16cc004705ab0011c16b4004708910011c2e74004706ef0011c2674004708eb0011c0aac004706d30011c00ac0c81001380558004e003a001380008004e00060013842b8004e05f20013817d8004e04d2001381338004e17ca001382d28004e0b460013801b8004e0026002384488008e0d0a002385ce8008e111a002384ce8008e04820023847482c42002700010009c163c002700030009c215c002702f90009c0bec002702650009c098c002705ab0009c16b4002701f90009c004c00470c790011c015c004702890011c08a400c5) (ReplayFast.packedGroup 3 0x2380338008e00d6002381578008e0dfa002381118008e0dce002380ef8008e0ec6002385188008e05a6002382c58008e191e002381608008e02aa07c28009c000c002700010009c072c002702eb0009c215c002702fb0009c16b4002705ab0009c1c9c002702f90009c0994002702630009c16d4002705b30009c099c00270be50009c07e4002705a30009c2244002706850009c017400270b9d0009c18b4002706ef0009c25e4002708eb0009c190c002709350009c004c004700170011c2254004706570011c142c0047011b0011c0214004705510011c008c00ef06f7003bc164400ef075b003bc019c00ef02af003bc077c00ef0b0d003bc28c400ef088f003bc225c00ef09d9003bc165c00ef))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5b30011c16ac004702690011c046c00470023003bc24ac00ef0629003bc18b400ef0631003bc2e7400ef06ef003bc25e400ef08eb003bc190c00ef00a9003bc061c00ef06ad003bc04ac00ef096f003bc0e6400ef0163003bc20ec00ef01bd04fb4008e01560023808d8008e058a002382cb8008e0b4a002382d18008e0b22002383ad8008e003e) (ReplayFast.packedGroup 1 0x11c02ac004705510011c143c004705210011c072c004708570011c0be4004702fb0011c0994004702630011c16d40047))))
def a17 : List (Nat × Nat) := [(0,0xe106a830413e070), (9,0x3841aa0c105d027c0fa03a), (14,0x35881fc0fa07103201780a804101c00c005e020), (17,0x7f03541820ba056828013e07d03c81c40dc04101d80c0052018), (27,0x1e20e106082ec15209f), (51,0x1b00c1050026412c094), (53,0x3601700a004f8264128087), (56,0xbf00f407903841b80d806082e81600a904f826c12e09404382000fa07103700f006000c)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x670020c0abc008301df0020c28c4008300410049c017c012708130049401060156004180018010610ae0041817c8010605f600418134801060b4a004180fc801060b56004182da801061256004182c88010600d6004182f180106000200418096801060a42004180e58010604ca004182d9801060b5a0041804b8010605520041812a801060cae0041828780102012f0001004bc0bac012f0003004bc215c012f02f9004bc0bec012f0265004bc098c012f05ab004bc16b4012f01f9004bc31e4012f0769004bc0a240e85009580558025600260095801180256012200958001802560a4200958000802560396009581758025610ae0095817d802560b5a009582d5802560e4e0095817c8025604ca00958131802560b6a009582d98025604d2009581338025603f2009582d2802560b4600958316802560c520095844b80256125600958096802560b22009583ad8025600ce0095803580256055e009580ef802560bc60095851880256111e0095828180256014a009580498025600be009580208025604aa0095863c802560ed20095814481d0a008300ab0020c28d40083092b0020c164400830aef0020c162c00830b630020c0b0400830041004ac2a5c012b00c9005f4024e112e009381758024e0b6a009382d98024e002e0093844a8024e1006009385868024e0b160093808d8024e023a009382cc8024e0962009381ea8024e093e009380c382bb2012300ab0048c0004012300030048c215c012302fb0048c16b4012305ab0048c1c9c012302f90048c098c012305b50048c09a4012302670048c3054012301f90048c1694012305a30048c0ba40123008b0048c16440123075b0048c019c012302af0048c0ae4012301df0048c023c012306310048c18b40123088f0048c225c012300910049c2cec0127088d0049c0904012708e90049c271c012708950049c007c0127021d0049c1824012702c30049c211c01270093054e4024601560091800080246025a00918001802460a0600918174802460396009181758024610ae0091817d802460b5a009182d5802460e4e0091817c8024604ca009181318024604d200918133802460b4a009182d1802460de6009182aa8024601a20091829d80246166e009184458024609460091823b80246030e0091809b8024614ee009181208024611d200918547802461106009180cb80246034a009184e380246058e009184d58024613b200788047c0be4011f02fb0047c0994011f02630047c2e74011f06ef0047c25e4011f08eb0047c190c011f09350047c1bcc011f00d10047c226c0cb9008b80558022e05f2008b817d8022e04ca008b81318022e1256008b83148022e0c5a008b83188022e173a008b83778022e12f2008b84758022e0c86008b849a8022e0de6008b806880e62004700ab0011c0004004700030011c215c004702fb0011c16b4004705ab0011c1c9c00470be50011c18cc004702f90011c0994004702630011c09a4004702670011c3054004700230045c0ba40117008d0045c022c011f092b0047c18a4011f068b0047c2cdc011f06f3059d4022e0026008b80018022e10ae008b817d8022e0b6a008b82d98022e0b56008b80fc8022e0b46008b82c88022e00ce008b80458023e03be008f8518801b2011b00ab0046c1694011b08e900704022e0156008b81748022e0006008b82908022e0002008b80e58022e10ae008b817d8022e0b5a008b82d58022e0e4e008b817c8022e04ca008b81318022e0b6a008b81348022e04ce008b80fc8022e0b4a008b82c88022e00d6008b800f8022e0dfa008b81118022e0dce008b80708022e0ec6008b84268022e05a6008b80458023616b2008d83798023601a204a28045c061c01170b7705b04008e0156002380098008e0006002382908008e0002002380e58008e05d60023842b8008e182a0023835a8008e122a0023817d8008e0b5a002382d58008e0e4e0023817c8008e04ca002381318008e0b6a002381348008e04ce002380fc8008e05be0023816a8008e0b4a002382d18008e057e002380118022e0106008b800b8022e00f2008b832b8022e0dc2008b84758022e0b22008b80338022e00d6008b800f8022e0dde008b84778022e11e2008b80ef8022e0dfa008b81118022e0dce008b85ce8022e0ca6008b832a8022e0ec6008b83188022e0cb6008b81698022e0c5a008b84478022e0152008b80c38022e16ba008b83148022e09f6008b85ba8022e0376008b80ae8022e16c6008b848e8022e0fd209248041c02ac010700030041c215c010702f90041c0bec010702650041c098c010705b50041c16cc010705ab0041c07e4010705a50041c168c0107058f0041c01b401070a310041c08fc01070adf0041c2ce4010702a90370401e605f20079817d801e604ca00798131801e604ce0079800b801e6087e007982ed81112004700ab0011c072c004708570011c0be4004702fb0011c0994004702630011c16d4004705b30011c16ac004702690011c099c004705a50011c168c0047050f0011c154400470023003cc01dc00f30591003cc019c00f3006b003cc077c00f30a31003cc01b400f30895003cc007c00f3082b003cc18b400f306fd003cc088c00f306e7003cc029400f304fb003cc18c400f30763003cc2e7400f302d3003cc1bbc00f30979003cc2c2c00f308eb003cc056c00f30183003cc068c00f30643003cc30cc15cd00778055801de0aa200778287801de0a42007780e5801de10ae007785f2801de0c6600778317801de05f20077817d801de04ca00778131801de0b6a007782d9801de05aa00778495801de0c5200778343801de0c5a007782c7801de00da00778318801de059e007785ce801de0dde007784bc801de11d600778321801de0152007780c3801de00ee0079853b801e6037e007980cf801e6034a0079830d801e60132007983f1801e60a6e08da803bc061c00ef0551003bc0b9c00ef012b003bc25bc00ef0b85003bc0e6400ef0163003bc0b1c00ef083b003bc05fc0135) (ReplayFast.packedGroup 3 0x11b03564024e00060093842b8024e05f6009382d68024e0b56009383938024e173a009383778024e11d6009383218024e0026009385f28024e0c660093817c8024e04ca009381318024e0b6a009382d98024e03f2009382d18024e0b22009380338024e03be009385188024e0d1a009382c58024e009e0093812a8024e05ba0c788020c02ac008300130020c000c008308570020c0bec008305ad0020c16ac008307270020c0254008306310020c2e74008306ef0020c23ac008306430020c02a4008300230020c0244008305210020c0004008301cb0020c0be4008302650020c098c008305b50020c09a4008302670020c07e4008305a30020c18a4008308970020c24ac008305910020c1d6c0083))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5ad0049c16ac012707270049c0254012706310049c2e74012706ef0049c23ac012706430049c061c012700230049c0244012705210049c0004012701cb0049c0bac01270be50049c18cc0127062f0049c0be4012702630049c09a4012702670049c005c012708030049c195c012705510049c024c0137092b004dc1a2401370687004dc04b40137) (ReplayFast.packedGroup 0 0x12700ab0049c0104012700130049c000c012708570049c0bec0127))))
def a18 : List (Nat × Nat) := [(17,0xe106a83041740ad04f81f4060018), (32,0x5f807083541820ba04f81f4060018), (59,0x1fc0d506082e815a09803e81e40e206e02080ec050018), (60,0xe283c01c20d506082a00f0028), (65,0xe106a83041740ad054827c0f0018), (69,0x7141fc0d504c01c40de018), (70,0x7703901aa0c105782b413e084), (71,0xcba1c507f03540e206f), (72,0x1c20d506082b013e07d03780ec060018), (73,0xe106a83041740a804f81f4060018), (74,0x63407083541820ba04f81f4060018), (75,0x2000e106a830413e090)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb3848c802ce161600b3821e802ce04f600b385aa81e72016305510058c0464016306b30058c020c016301a50058c058c15cd000b811f8002e10ae000b80468002e0a1a000b82908002e0396000b817c8002e05f6000b81328002e04c6000b815f8002e010a000b80588002e0586000b80598002e015a000b83218002e0cae000b80c38002e0aa2000b808d8002e16ea000b83568002e0106000b80958002e0242000b80b18002e1202000b8005802f60d6600bd80bb81dca016700ab0059c0b0c016700850059c072c016708570059c3054016706b50059c2454016702f90059c0bec016702650059c098c016702690059c099c016705a50059c168c016700a90059c029c016700b90059c190c016708eb0059c23d4016706ef0059c23bc01670b9d0059c194c016706310059c196c0167088d0059c046c01670aaf0059c2d54016702070059c2a24016704a90059c128c016705e30059c03c4016702b10059c25ec189d00b18055802c6047e00b1842b802c60e2e00b18046802c605f200b1817d802c604d200b182d2802c60b3e00b1815f802c6016200b38054802ce014e00b38321802ce11d600b38377802ce173a00b38318802ce111a00b38474802ce0ede00b38048802ce041a00b38117802ce03c205e28058c0214016308570058c1c5c0163050d0058c1484016301cb0058c0be4016302fb0058c0994016302630058c099c01630c150058c0b54016300ad0058c190c016306570058c061c016305510058c046c01630b750058c1ab4016300830058c04ac016301210058c1534016302ed0058c0594016301630058c2404016308e70058c08c4016308790058c1acc016302cf0058c05fc016301a50058c238c104900ad8055802b6010a00ad82cb802b6057600ad8290802b6039600ad8175802b610ae00ad817c802b605f600ad8132802b604c600ad82da802b60b5a00ad860a802b60b4a00ad8475802b60dde00ad85ce802b60c6200ad8316802b60c5200ad8050802b6014600ad8519802b6007e00ad8428802b6139200ad8062802b602be00ad80d0802b6111600ad85ae802b6186e066c8051c07540f1500a18055802860c5200a1801680286146a00a1807c8028601f600a183368222a012b0003004ac097c012b0223004b4024e0422009382b68024e0e82073c8048c2d140d45005180558014600060051842b8014605f60051817c8014604ce005181318014600020051817580146002e005182d6801460b560051839380146011a005182cb80146059200518011801460a1a00518009801460a42005180e580146182a0051835a80146122a005182da801460b66005181348014603f2005182d2801460b4600518518801460b16005181608014600ee005180428014601220051832b8014611d6005183778014611de005185ce801460ca60051832a801460c620051832d8014609c20051831680146111e0051805480146030e005183148014609f6005185ba801460cde005180288024e128e009384468024e0482009384748024e171e00938049802560ede00958161802560b9a0095842d8025602da06728049c02ac012702c70049c085401270b5f0049c1e2c0127003f05194014609f6005180c38014611d6005184778014615d60051846e8014600ea005180288024e01420b4e8046c0be4011b02fb0046c0994011b02630046c09a4011b02670046c3054011b02e90046c023c011b008d0049c18c40127088d0049c2cdc012706f3059d402460236009182a880246010a00918286802460a42009180e580246182a0091816a802460116009183218024611d60091837780246173a0091831880246111e0091827d8024613fe0091858d80246124600918612802460f6a0091843c80246030609da8045c1544011705210045c072c011702f90045c02a4011701870045c2dd4011706ad0045c0484011700830045c059c011701630045c223c011709930045c2e740c61008384fb8020e037a0700803bc072c00ef02eb003bc215c00ef02f9003bc0bec00ef0265003bc098c00ef02d5003bc225400ef0079003bc20ac00ef062d003bc029400ef0631003bc2e7400ef008f003bc1bbc00ef08eb003bc190c00ef0167003bc013c00ef0081003bc27dc00ef0537003bc06cc00ef0c07046d4008e0156002380008008e00060023842b8008e17ca002383198008e0c5e0023817c8008e05f6002381328008e04c6002382da8008e0b56002381348008e04ce002380fc8008e0b4a002382d18008e004600778166801de00e600778042801de00820077803b8020e0d0e0083837a8020e1256008381208020e11d2008385c78020e0b22008380358020e15be008382f18020e041a008383b78020e0b9a080a803bc02ac00ef01f9003bc000c00ef0857003bc0bec00ef05ab003bc16d400ef0be5003bc18cc00ef062f003bc000400ef0023003bc010400ef0085003bc004c00ef05ad003bc1c9c00ef05b3003bc169400ef05a3003bc163c00ef006d003bc020c00ef0a31003bc08fc00ef0adf003bc022c00ed004180558010600fe0041804480106133200418344801060b1e004184958010600be0a348011c004c004700030011c1484004700010011c072c004708570011c0bec004705ad0011c16ac004707270011c2f94004706330011c16d4004701f90011c008c008300910020c0254008306310020c2e74008306ef0020c25e4008308eb0020c190c008300a90020c0104012700930051c163c014700a30056c019c015b005f0056c0ae4015b01df0056c025c015b068d0056c0aa4015b06570056c059c015b09f70056c06cc14f900a380558028e030e00a385f28028e0c6600a383178028e05f200a3817d8028e04ca00a381318028e0b6600a382d58028e0b5a00a381338028e125600a383448028e025a00a3804d8028e0dc200a381548028e0ebe00a3863c8028e0ed200a381718028e05ba00a3816981c1a0137012d004dc061c01370551004dc29dc013706ad004dc06640137019f004dc32a40d6d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5180428014600a200b38056802ce015200b38052802ce017200b3824a802ce155e04928028c021400a306430028c195c00a3011b00454002e0156000b80018002e10ae000b817d8002e05f2000b81338002e04c6000b80008002e05d6000b800b8002e012a000b82d68002e0b56000b83938002e011a000b80118002e0a1a000b80098002e0396000b81328002e04d2000b80fc8002e05aa000b82d28002e0b46000b80288002e047e000b8005802ce112a00b3803c802ce0c5a00b382a8802ce0c6200b385ce802ce0dde00b384bc802ce11d600b38321802ce015200b38058802ce087600b3841a802ce170200b380df802ce034600b380d2802ce05ba00b383f1802ce0bba00b3846d802ce05a6) (ReplayFast.packedGroup 2 0x28c02ac00a3023f0028c169400a305a30028c23a400a30b8f0028c205c00a301ff0028c1cbc146d000b80018002e10ae000b817d8002e0b5a000b82d58002e0e4e000b80008002e011a000b80118002e0a1a000b80098002e0396000b81758002e05f2000b81318002e04ce000b80fc8002e057e000b800b8002e0016005182c68014600ee))))
def a19 : List (Nat × Nat) := [(5,0x7083541820ba05682a013e07d), (17,0x3841aa0c105d027c0fa018), (32,0xbf40d806082b01400940388104062018), (40,0xe406a830416e0af05682a413e084), (65,0x10007f03e81e40ec06e03400f8076038), (69,0x1c506a82d80fe07d03c81c40dc06802080ec070030), (70,0xe283f81aa0c1056827c0e206f), (72,0x7f03e01ee0d605f02c015e08e), (73,0x1f80f007203301780b005682ac14808b), (74,0x1c20d506082c415a09f), (77,0x1d58e060e405d02000fe07d03c81c40dc03e01e00ec06002d), (80,0xd605f806e03301900c10540280130094049024010007102080f807801e), (81,0x3701780ad0500274128091), (86,0xed40d506082b41500a003e81c40dc04101f00a403c019), (88,0x75638182000fe07d03c81c40dc04901f00ec070019)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc383778030e12f200c384758030e0c8600c3804d8195a016700ab0059c143401670a330059c28d4016704ef0501401f60a1a007d80e5801f60d1a007d8408801f60e26007d844b801f6007e007d803e802ce127600b38096802ce137e0490804cc17540133072d004cc156401330571004cc1fdc0f2500498055801260182004982c78012600060049842b8012605f6004982d6801260b56004983938012605f2004981348012604ce004982d2801260b46004982cf801260e2e0049811f80126009200998474802660e160099840b8026603fe009985b780266012200998397802660462009982c481d320093023f0024c03040093058f0024c002c009300230024c0aec009300130024c0004009302eb0024c000c009308570024c0bec009305ad0024c16ac009307270024c0be4009302650024c098c009305b50024c16cc009302690024c099c00930c150024c07e4009305a50024c02f4009302610024c0264009302a90024c2024009309b10024c15bc009308070024c15640093056d0024c20a4009307510024c1e4c009305bf0024c0a3c0093074b0024c1fbc009300b30024c1d74009300490061c0b04018707850061c18c4018702c3006140306000600c1812f80306044e0096804cc02ac01330013004cc008c0133000b004cc02f40133023f004cc000c01330857004cc1c5c0133058f004cc0bec013305ad004cc16ac01330727004cc0be401330269004cc07e4013305a5004cc167c01330261004cc0264018302a90060c178c018301e10060c08140183022f0060c08cc018306a30060c1724018305890416402f6000600bd8000802f6039600bd8175802f610ae00bd817d802f60b5a00bd82d5802f60e4e00bd85f2802f60c6600bd817c802f604ca00bd8131802f6182a00bd80fc802f604aa00bd82cc802f618f200bd83b4802f605ba00bd8144802f605a600bd805e803060c6200c1831a80306173a00c18047803060dde00c184bc8030611d600c1832180306015200c1830d80306037600c180608031e0d1600c7844b8031e00fe09c08060c1434018301cb0060c01cc018300250060c1bfc0183082f0060c00fc0183012b01e1402f6015600bd8286802f60a4200bd80e5802f60c5a00bd85ec802f6111a00bd8314802f6112e00bd8053802f6018a00bd8519802f6025a00bd801f802f60f6200bd80af802fa013302b1004cc08fc01330003004cc215c01330717004cc163c0133000b004cc008c013302bb004cc004c013302fb004cc16b4013305ab004cc1c9c013305a1004cc0bcc013307fd004cc148401330001004cc072c013302f9004cc099401330263004cc16d4013305b3004cc09a401330c15004cc07e4013305a5004cc0984013302a9004cc02f4013302e1004cc0264018306310060c18b401830bd90060c2234018308970060c029c0183012d0060c0314018300c10063c0b8c018f053b0063c02cc018f05890063c0b04018f083f0063c25c4018f02ed0063c06bc018f01570063c0664018f09f70063c2744018f09290063c190c018f04b10063c277411b900c5859b803160de60b3a8060c18c40183062d0060c225c0183012d0060c223401830bb10060c1ed4018301570060c05640183015d0060c068c018307c70060c32fc018305f50060c329c018309290060c2b0c018304e904f64026605c20099838b802660a42009980e58026605aa009985ce80266011e009983778026612f2009984758026612de00998321802660cae0099805480266030e009982a8802660fa2009980df80266033e009984fb802660c36009981768026602ca0099841f8026611b600998167802660a6e0098805ec02ac017b058f005ec07e4017b023f005ec0984017b02a9005ec000c017b0857005ec1c5c017b02bb005ec0004017b02eb005ec0bec017b05ad005ec16ac017b0727005ec0be4017b0265005ec098c017b05b5005ec16cc017b0269005ec099c017b0c15005ec1694017b05a3005ec167c017b06a3005ec171c017b074b005ec02cc017b0589005ec0b04017b0231005ec0b0c017b0209005ec02f401830c030060c030c018306310060c0124018305dd0060c0304018b06fb03a14030e111a00c380328030e166e00c3837982cea009300ab0024c0a24009302dd0024c08fc009300030024c215c009307170024c1434009300010024c072c00930be50024c18cc0093062f0024c18ac009302fb0024c16b4009305ab0024c1c9c009302f90024c0994009302630024c18d400930b9d0024c023c009306ef0024c25dc009309790024c23ac009306830024c190c009306570024c0124018700a90061c02c4018705510061c014c01870b81023b4030605ca00c180018030610ae00c1817c8030605f600c1813280306000200c181758030605e600c18133803060e6600c18286803060a4200c180e5803060b5a00c182d5803060e4e00c181318030603f200c182ee803060ea200c18169803060ae600c183be8030605d200c18032803060c6200c185ce803060dde00c184bc8030611d600c18321803060cae00c1805480306030e00c18058803060aa200c1835b803060cba00c18507803060256089a8032c18b400cb0bd90032c223400cb09550032c225c00cb00a70032c17d400cb006504b8402f6015600bd837e802f60eca00bd83b0802f6051e00bd82b581d42016700ab0059c15640167058b0059c1d34016707830059c08ac0167075d0059c1c44016706fd0059c0a3c0167082303c94002e0156000b80118002e0576000b81798002e0002000b81758002e0006000b842b8002e05f2000b817d8002e04ca000b81318002e0b6a000b82d98002e04d2000b81338002e03f2000b82d28002e0b46000b82cb8002e012a000b8005802ce0b1e00b38036802ce0afe00b38518802ce047e00b3859c802ce055200b38028802ce00ee00b382df802ce0e9600b385ea802ce105a00b382f1802ce0eba00b3810882bfa00ef057f003bc165c00ef0741003bc21d400ef0805003bc15b40e55) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xc383778030e173a00c383188030e0c5a00c383148030e112e00c385198030e00fe00c380968030e007e00c3805f8030e02be07b0801ac190c006b0081032b4006e0396001b85f28006e0c66001b817c8006e05f6001b81328006e04c6001b803e8006e014a001b801a8006e0112001b803f8006e066a001b81988006e00360338801ac02ac006b050d001ac1484006b01cb001ac2f94006b0633001ac18bc006b02f9001ac0bec006b0265001ac030c006b0897001ac1a24006b062d001ac28cc006b0a35001ac18c4006b003f001ac18d4006b0b9d001ac02fc006b06ef001ac25e4006900c382908030e039600c3817d8030e05f200c381338030e016600c383148030e0c5a00c383188030e173a) (ReplayFast.packedGroup 2 0x3701cb000dc2f9400370633000dc006c014b07630052c0b4c014b00a50061c223c0187068d0061c18c4018708970061c2e740187007f0061c04b4018706ef0061c1ec4018708eb0061c06ec01870a85032140296015600a58286802960a4200a580e580296014a00c3801a8030e11d6))))
def a20 : List (Nat × Nat) := [(5,0x3841aa0c105d02b413e07d), (13,0x1c507f03e01aa0ce05d02d81600ac050027011c08c03e81c40dc05e02080ec034019), (26,0xed61c507f03e010007d03700ec06e01a), (36,0x7083541820ba05b82a413e07d), (50,0xc680ae05601f40e206e02080ec04c024), (59,0x3f01e00ea07203301820ba05802b815a0a9), (62,0x18d81aa0cc06402d815809c04801f40e206e022810406c019), (76,0x3bc1c20d605f02e816c0ac055827c13008e), (89,0x5d004e024010004101f00b4034019), (94,0x1c20d506082f415c0ac04f81f4076019), (96,0x1c20d506082c415209f), (98,0x35787141fc0cc06401c40de02f)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4d8174801360dba004d830480136058e004d8161801361692004d802c81f22006304f30018c04b40063050d0018c1484006301cb0018c215c006302f90018c0bec006302650018c098c00630c150018c061c0063004d0018c022c006305510018c046c00630a770018c0684006301970018c0694006308510018c1f0c0063003105ed4022e05f6008b817c8022e0cae008b859f8022e0de6008b80688127a009b00ab0026c13cc009b012d0026c0bac009b02650026c098c009b02690026c1694009b0c530026c01c4009b04130026c0dc4009b049f0026c1a04009b00d30026c261c009b06230026c28cc009b06670026c1664009b08290026c078c009b02bd0026c197c009b004d035f401c60aa20071808d81ab200970be50025c18cc0097062f0025c0be4009702fb0025c0994009702630025c099c00970b9d0025c023c009706ef0025c25e4009708eb0025c190c009706570025c061c009705510025c026c009700b10025c221c0097045d0025c046c0097012b03564012600060049842b8012617ca00498319801260c5e004980008012600160049800d8012613320049817d8012605f2004981338012604c60049817580126002e00498011801260a1a00498009801260a42004980e580126182a0049835a80126122a004982d6801260b56004983938012604ca004980fc80126017a0049805b801260092004b80538012e009600718316801c60c62007185ce801c60dde007184bc801c611d600718321801c60cae007180c3801c60aa20071804d801c6016200718443801c608ba0071808d801c6025606ac8025c029c009705210025c072c009705a30025c225c009708950025c04b40097004b0038c13cc00e308490038c022c00e301570038c066400e308290038c1ed400e309290038c0af400e3011b0038c194c00e306bf0038c061c0cb50049805b8012617ca00498319801260c5e004984cc801260a42004980e58012605d60049817c8012605f6004981328012604c600498133801260dea00498446801260d160049831880126112e004985ce8012618a6004983778012612f2004985928012608fa0049804d811e2003700ab000dc002c00370023000dc004c00370003000dc148400370001000dc072c003702f3000dc0bac00370857000dc0bec003705ad000dc16ac00370727000dc2f9400370633000dc16d4003705b3000dc0be400370267000dc07e4003705a5000dc168c0037058f000dc012400370a31000dc006c00e30bdd0038c02f400e3058b0038c0b0400e300b70038c01c401330829004cc0264013b088d004ec1a2c013b0631004ec18a4013b0897004ec2e74013b0a33004ec01fc013b06ef004ec25e4013b003f004ec23ac013b0b91004ec190c013b009b032b40266015600998286802660a420099842b8026617ca00998319802660c5e009982d280266011600998316802660d1a009983188026609f6009985ce802660dde00998475802660c860099804e80266007e00998519802660d120099809680262013b0073004ec1484013b01cb004ec0bcc013b02eb004ec2e44013b00bf004ec06dc007100998025802660fb60099804f82d3a011700ab0045c01cc0117050d0045c1484011701cb0045c18a4011708970045c28cc0117012d0045c1f6c0117003f0045c0324017d00718001801c610ae0071817d801c60b5a007182d5801c60e4e00718000801c600360071805b801c60b6a007182d9801c60b1e007182d1801c6009200718518801c6002600718011801c600160071805e801c60b1600718160801c617ba00718060801c60a1a00718290801c603960071815e801c6013200718154801c600e2008b816e8022e0186008b80398022e0116009d85ce802760c62009d85d8802760c5a009d844780276112e009d827d80276025a009d83ed80276013e009c8045c1484011701cb0045c0bec011702f90045c099c011706ef0045c25e4011708eb0045c190c011706570045c186c011705510045c022c018f01bf0063c2a340d6d00c385f28030e0c6600c3844e8030e111a00c3801a8030e0c6200c384758030e0dde0b9c805bc0be4016f02fb005bc0994016f0263005bc3054016f008f005bc0314016f06310446401c6015600718000801c605d600718001801c610ae0071817c801c605f600718131801c604ce007182c7801c6018200718009801c6004600718005801c600360071805e801c6013200718154801c6049e007180fc801c604d2007182d2801c604ca0071805b801c60b56007182d6801c60bba007183a1801c60dfa007183aa801c600920071815d801c60b3e007183fb801c60ad2007182b2801c60f0a007183a5801c605c2007183b0801c6056600718171801c605a60071815e801c60e4e007185ee801c60a42007180e5801c617ca00718319801c60b6a007182d9801c60b4600718061801c60d1a007185f0801c600e600708061c3054018704fb0061c00d4018708eb0061c248c018706ef0061c1edc01870b9d0061c057401870bb1004e402de015600b78001802de0b1e00b78060802de002600b78011802de001600b7800d802de017a00b7804c802de049e00b78024802de057600b7842b802de05f600b782da802de0b5600b782d6802de05f200b78134802de03f200b782d2802de0b4200b782cf802de051200b7837d802de0eaa00b785f3802de0fee00b78601802de0ab207fe8052c1e34014b05bf03c74026600060099842b8026605f6009980fc8026618f2009980f780982003700ab000dc0124003700c1000dc163c0037000b000dc008c003702bb000dc004c00370001000dc000c00370857000dc0bec003705ad000dc16ac00370727000dc0be400370269000dc099c003701f9000dc1694003705a3000dc167c00370241000dc23a4003700b7000dc1c2c003702e9000dc02640037076f000dc080c00370201000dc2034003705e3000dc1fdc00370753000dc1d54003702bd000dc15ac003701e3000dc0b740037001b0052c0aa41215) (ReplayFast.packedGroup 3 0x8eb0025c1bbc009708ef0025c2e74009706530025c18c40097065b0025c18b4009708970025c225400970c290025c2abc0097011b0025c2f3c00970c250025c128c009700e50025c21e400970b830025c05e4184d00318055800c610ae0031817c800c605f600318134800c60b4a00318474800c60482003185f2800c60c6600318317800c6133200318286800c6057600318290800c6039600318175800c6182a0031835a800c6122a00318132800c604c6003182da800c60b5a003182d1800c6057e00318025800c60c6200318316800c60c520031844b800c6112a00318279800c60062004d83218013611d6004d83778013611de004d8050801360ca6004d810e801360cb6004d808d801361846))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6330005c18bc00170c150005c1ad4001709150005c0bec001705ad0005c16ac001707270005c0be4001702650005c098c001702670005c07e4001702d50005c168c001701cb0005c1484001700130005c008c0017050d0005c002c0037001b0018c005c006309990018c0124006302cb0018c00c4009700a90025c02e4009706430025c25b40097) (ReplayFast.packedGroup 0 0x5c0004001702eb0005c000c001708570005c2f940017))))
def a21 : List (Nat × Nat) := [(5,0x1c20d506082e813e07d), (56,0x10007d03d01e40e206e03600f0060029), (69,0x6af0e283e01980c803f81e00e206f), (82,0xfe07803bc19c0ae), (91,0x38a0fe06a82b80e206f)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x8eb0011c1bbc00470b9d0011c18c40047062d0011c000400470c150011c1ad4004709150011c168c004709bd0011c296c0047001b0011c225c004700950011c165c004700a90011c145c004706290011c23bc004706550011c23c4004702f90011c0994004702630011c00ec00470b3f0011c23d4004702eb0011c099c004702df0011c0b54004705a50011c0afc004700230018c00c400870c790021c1774008702a90021c093c008702d30021c1b7c008707b30021c143c008706b10021c057c008701bb0021c0574008701830021c02fc008708d10021c012400870b530021c059c008701650021c058c0087088f0021c247c008708dd0021c2b7c008705370021c0b940087092b0021c182c008707410021c00fc008700430025c0b1c00970a5d0025c28d4009701d5039f401260fa6004983b880126031e00498297821e2006306410018c2cfc006308eb0018c0b74006302890018c2df4006301bb0018c1ecc006306c90018c12dc006300f502504008e00060023842b8008e0016002380fc8008e05f6002382d68008e0b56002383938008e0026002383208008e11d6002383778008e173a002383188008e0c5a002380008008e182a0023835a8008e122a002382d18008e137a0023852d8008e00360023844b8008e012a002380548008e11de0023832a8008e09c2002383298008e05f2002381328008e04c60023801d8008e167e002381338008e0cde002382da8008e0b660023816a8008e05c600238011800c618f2003183b4800c605ba00318144800c605a6003185be800c60372003180dd800c60f620031801880126120600498085801260cb2004982c981d7a006301230018c1524006304b70018c1284006300d500774008e05c60023842b8008e05520023812d8008e0dbe0023808d8008e02160023844a8008e0ce6002380368008e113e0a30800dc02a400370517000dc1904003705a3000dc215c00370c15000dc23ac003708ef000dc1954003702f9000dc0bec00370265000dc098c0037003b000dc2cfc003705ab000dc16b4003702d5000dc01fc0037001b0011c0aa4004706df0011c008c006302dd0018c1774006302d30018c00c40093010b0024c237400930b990024c1ec4009301570024c057419510031859f800c611d6003183d9800c60376003180ab800c602ba003180c1800c6195200318481800c602c6003183e9800c60ee2003180c7800c60a5e08788011c1904004708eb0011c23c4004708ef0011c2cfc004708f50011c2df4004701af0011c06d4004701bb0011c06f400470ca90011c240c004701630011c042c004707710011c1ac4004706c90011c035c0941001b83208006e0b46001b84758006e11de001b832a8006e167e001b82d58006e0b5a001b816a8006e18f2001b83b48006e05ba001b81698006e16fa001b80d78006e036a001b80dd8006e1952001b83d88006e0f66001b84818006e025e001b808681282002705b30009c16b4002702a70009c00ac18f1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x3f82da800fe0b56003f8133800fe05aa003f8447800fe0a06003f8021800fe036e003f80d6800fe017e003f801f801261256004982c8801260eb60049802f80126055e0049800b80126112a004985a6801260dbe0049808d81dca008707bb0021c2dc40f7100318320800c611d60031816e800c611a2003185f3800c6094e003182ed812da004700ab0011c16540047057f0011c2f1c00470bb90011c1d04004705bf03a54006e0156001b811e8006e0b4a001b82d18006e11d200188009c02ac0027062d0009c18a40027023d0009c215c002707030009c0be4002702fb0009c09a4002702670009c1694002705a30009c0b34002700890009c01cc0027007f0009c28d40027088d0009c225c002706fd000c4002e0006000b842b8002e05f6000b82d68002e0b56000b83938002e03f2000b80058004e0026001b83208006e11d6001b83778006e173a001b84488006e0006001b842b8006e0016001b80fc8006e05f6001b82d68006e0b56001b83938006e0026001b83208006e11d6001b83778006e173a001b83188006e0c5a001b860a8006e0d6a001b848a8006e14b6001b80008006e0b46001b84de8006e0b6a001b82d98006e05f2001b81348006e04ce001b800d8008e112e00238011800c600e600318042800c6111a0031844a800c60b1e00318036800c600a20a308011c02ac004700030011c215c0047000b0011c07e4004702fb0011c16b4004705ab0011c1c9c004700130011c19040047) (ReplayFast.packedGroup 1 0xfe015e003f828f800fe0c5a003f8314800fe0b46003f860a800fe11de003f832a800fe05f2003f817d800fe04ca003f8131800fe0076003f859f800fe05d6))))
def a22 : List (Nat × Nat) := [(5,0xe106a830417409f), (9,0x31a03541820bb04f81c4082031), (13,0x1c80d506082ec1600af056827c10803a), (17,0x7e03e01e00e407083301900c506082ec1700b005682a4124091), (24,0xd5e1c507e03841b80d8066032013e09103f81f00be054), (31,0xed470231a07141f80e106a830416c0ae051028012208003f81f00e205e02080c005e01d), (33,0x7403811abc2fc08003f81c40dc06402f015007c037)]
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
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1655 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1655 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1655 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1655 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1655 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1655 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1655 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1655 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1655 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1655 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1655 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1655 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1655 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1655 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1655 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1655 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1655 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1655 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1655 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1655 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1655 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1655 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1655 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1655 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1655 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1655 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1655 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1655 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1655 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1655 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1655 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1655 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1655 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1655 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1655 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1655 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1655 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1655 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1655 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1655 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1655 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1655 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1655 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1655 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1655 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1655 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1655 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1655 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1655 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1655 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1655 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1655 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1655 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1655 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1655 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1655 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1655 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1655 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1655 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1655 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1655 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1655 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1655 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1655 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1655 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1655 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1655 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1655 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1655 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1655 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1655 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1655 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1655 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1655 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1655 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1655 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1655 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1655 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1655 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1655 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1655 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1655 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1655 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1655 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1655 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1655 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1655 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1655 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1655 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1655 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1655 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1655 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1655 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1655 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1655 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1655 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1655 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1655 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1655 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1655 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1655 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1655 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1655 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1655 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1655 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1655 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1655 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1655 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1655 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1655 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1655 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1655 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1655 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1655 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1655 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1655 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1655 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1655 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1655 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1655 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1655 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1655 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1655 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1655 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1655 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1655 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1655 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1655 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1655 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1655 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1655 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1655 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1655 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1655 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1655 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1655 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<1655 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 1, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<1655 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<8833) : outRef i%2≠0 → outRef i/2<1655 ∧ newAt (outRef i/2)=i := by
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
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<8833 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<8833 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<8833 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<8833 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<8833 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<8833 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<8833 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<8833 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<8833 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<8833 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<8833 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<8833 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<8833 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<8833 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<8833 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<8833 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<8833 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<8833 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<8833 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<8833 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<8833 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<8833 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<8833 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<8833 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<8833 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 55, newAt (1600+i.val)<8833 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1655) : newAt i<8833 → wantedMask (newAt i)=get4 s23 i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
