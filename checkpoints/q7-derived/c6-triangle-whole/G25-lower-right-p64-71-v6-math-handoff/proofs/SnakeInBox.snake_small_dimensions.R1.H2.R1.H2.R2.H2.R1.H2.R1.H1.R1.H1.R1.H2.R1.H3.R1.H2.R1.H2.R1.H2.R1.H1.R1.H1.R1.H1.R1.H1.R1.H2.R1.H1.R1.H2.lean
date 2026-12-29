import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
  let v : Nat := (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x809a00b3ad4ec00a7029a3ada04880ee0258028221364cd8b0594d8880ea0248026023802031a25c028d25a6007084c2161d9415d1d6815b1d585960ecc14709cc2720e9039e0e74142050426e09b431303203140c3830d03140c4099c25f097820a086020b080c20202f80ba02e4139 else 0x830891e248d459249545b169059d1671457168059f53105a216855200e5e07d08bd3f903d6090821a07b81a604d810202a2fe8bc2411897b3b1c97525e8ec681e603e80a07311da8d981dbc57f1614e6415c458839a45773db458181e2066812a03d809e00c41043bd0ee2065812603c) else (if page < 3 then 0x827a08c820a06f815204680c2016579169549a127346460ea829a08a820206d811202e80510c155a156d55a50c755ad05b419d06982c56913e54f9e534d6578314e833a1ce89833e0a5822607f81b2051810e02d804d56255955612f5cbe254acbe554b55df2abcab12add4cb56615d0 else 0x24b07781c305a70f4833508c1eab7dd1fb27dd5e107569d5d70d5bda69d9f024de936c7251dba6fa5b5c468519e7535a5d69a5a5974fda6c7511d8b637dd6d75a588b7481823744dba068e9bb0704d93c6fe1bf36345bef6d999a3650d79c64dd93264c17914e1938b58de0f683b20a8)) else (if page < 6 then (if page < 5 then 0x2c1caf42b8cacc295ca4f2910a3a28c0a2227949d326ec9aa2658898223c88521dc86c20508011fc47c01e7467818a0608133c4c612ec4b112a049f11c0461114443e10a44110fec3e45d3d72c5c4d70f5a5967c59bd5fb57995d857215b443410703e80ece3a38da03554be92ae4981 else 0x1bf11d11c10d4c03a4d4803a0d463278c90323c6f803686f003646eb17b05da09d80ca02f40c302a61335aa560a539d4dc52b54a7527948d50cd42b405900e4014ff33f94fdc3d24f423cdcf2e3c90f173b70e3a38cce2a387ce16373cdb33400cf833c4caa2e04b782db4b602d54b4a) else (if page < 7 then 0x84b212b84aa12984a21268495b951a6818b433472440e9b3572c577540e40b822049e230c8d664249b5749717557e8dfb872e9f0b7de1ab770b5d957909e026cd1b475ef9cf65ea17a76cf98b460117fc567965c5b696d65b5566956b466f56ad597564d3c9492491339dd1741c2cd54 else 0x1a856784d00704dacbc10645caa1a2c6bb03346bf3c743630338d5a0381caf0ab08ba5f7006e01ec5be0054c8731e001317286d31b2c6ca1b246c61b1d02f3d8ce502af0c8d3231633546564f573559052f43d417656a659fc10951296d3790123e77f916b5cf613284c613084ba12d))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x2a4437077e0b9713e499e0cec3390df08d84b9164884d93f009b05265f6ca7422d1d0565fce5d35b8a931a6ca793ddd244050003813b8a830ab924341d419823ec33e64680490d99e834390bbb2ee9d170de92950374e9022f8cbb4a7493414b0f703dbc36e355d8680cf03853cf0001 else 0x64159de640de92675d85c6168248649d5d9091d83165f42fc5d459c565a99765d498547c4d91f6471ced613d91e39219e00d500661694a880bb41c41ae8a7a231d34d34b8aa13a48e980640d140a00e6650b929609fc15225d8f7834b4d6d03501452a14d284d79b2b418975e01b0064) else (if page < 11 then 0x71fd83b648134c4d4dbc965d135a4dc58407dd82bf0d7c35741f81a837941b730682d222f0c1b42346a730b414f0a6028334acf960b4c004381849521652970decc3130ccc2f3460d2a075c1d30bdc307110c361556509942510950d34375063c2ea0ad01a11ab42d10611e196141b2f else 0x49a8712309c72323947251c813680b7c93b6eb01e30a2426b09e827c09e44ff065450b55e54bf3d94e52546d0315130dbc4dd01c607142880a8c93c55dd5a324b42d93fe00720ce0d224a48f7114b4932357925e4d20e60076192249c93513d748b90ac80ae3aa895d1ac86bc3e45821)) else (if page < 14 then (if page < 13 then 0xb08e4340954b9591c68d012c50101e855b23e01be6a5c1141594569019c11308d8c1815346b76a5017362c9b30588427e29948a670cd443344827d18ac0cf1a1d6e284f4c7331c8d2115cd5735904559143cf762e6c2b35494301060dce14d602eb4d2d34e236436b3968bdc148c1bf else 0x23e46a614005181419083141c26914d01c307cc1991411bcb64245406f2052971a4dbf22c12a06e9c93a369c75f14dd5fd2ee0ad92669c2314c43362e985436a1034019b966215901d2145410c23515753dd490033d08d22a2c20084e851774e5a96160cc1715382ad353c1880150069) else (if page < 15 then 0x1541d066a799ce606dc1565dc19d02d54866ecc7c40745aa313f82083c604fa6ea02100819aa24674e910601a9d636585107fda83140823509ec1b014c04fc01404fd07d051d16a0597151453a306453814bc57046705420bb82c06a45aac6a41ceb3924e4c767419a729ce533691cae else (if page < 16 then 0x40d0a8c67f023908ec71024348ca3a7434c4a4cc3529d4690234ca7067a925f63e023467419cf7671e9513a0aa021b534a10ac3fd104c1dd1ac4d9b366811b1390ec813aca89246c9981e0050d1e7c98c13b053e14402d50538ff46a1456f3b90ee21e8419b168dab02d05b386a359bb else 0x21441be86f51be46fd1bf86ff1c08c20678c08b4a688e1679469d1c8834b1a6069e1bb40bc6790697068c6ec06cc8cb08781d023788c2037c23c30dc0b406585491f204f61c048dd398842f74f41622c30ba567fc8f60d688db4a3cf691f1c8c823306a16919ce9233c233)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x8486121848612184861218486121848612184844f6848612136f6121848612184861218484a698486121848612114561218484e32848403e84848c7848501f4ccc8ca2e2d27d109a121159c3f510444290004e512a7ce533988b8a2f4c3f3103533710a040c1050bdb19f467a3024bee else 0x84861218486121848612184861218486121848612184861218486121848612184861211a46121848612184861218486121848612184861218486121848612184861211a2e12184861218486121848612184861218486121848457d848612184861218486121848612184861218486121) else (if page < 3 then 0x6083548486121848612184861218484b73848419584861218486121848612184861218486121848612184861213916121848612184861218486121848612184861218486121848612184861218486121848612184861218486121848612184861210ce2121848612184861218486121 else 0x8486121848612184861218486121848612184846858486121848612184861218486121848612184861218486121848469d064e121848612184861218486121848612184841928486121848612184861218486121848612184848df8486121418e1218486121848612184861218486121)) else (if page < 6 then (if page < 5 then 0x8486121848612184861218486121848612184861218486121848612184861218486121848612184861218486121848567d848612184861218486121848612184861218486121848612184861218486121848612184861218486121848612184861218486121848612184861218486121 else 0x8484693848612184861218486121848433a848612184861218486121848612184861218486121848612184861218486121848612184861218486121848612184861218486121848612184861218486121848612184861218486121848612184861218486121848612184861218486121) else (if page < 7 then 0x84861218486121848612184861210d7612184861218486121848612115921218484a6a848612184861218486121848612184861218486121848612184861218486121848612184861218486121848612184861218486121848467c848612184861218486121848612184861218486121 else (if page < 8 then 0x8486121848612184861218486121848612184861218486121848612184861218486121848467e8486121848612184861218486121848418f84861218486121848612184861218486121848612184861218486121848612105fe121848612184861218486121848612184861218486121 else 0x84861218486121848612184861218486121848612184861218486121848612184861218486121848612184861218486121848612184861218486121848612184861218486121848612184861218486121848612184861218486121848612184861218486121848612184861218486121)))) else (if page < 13 then (if page < 11 then (if page < 10 then 0x84861218486121848612184861218486121848612184861218486121848612184861218486121848612184861218486121848612184861218486121848612184861218486121848612184861218486121848612184861218486121848612184861218486121848612184861218486121 else 0x84861218486121848612184861218486121848612184861218486121848612184861218486121848612184861218486121848612184861218486121848612184861218486121848612184861218486121848612184861218486121848612184861218486121848612184861218486121) else (if page < 12 then 0x84861218486121848612184861218486121848612184861218486121848612184861218486121848612184861218486121848612184861218486121848612184861218486121848612184861218486121848612184861218486121848612184861218486121848612184861218486121 else 0x84861218486121848612184861218486121848612184861218486121848612108961218486121848612184861218486121848612184861218486121848612184861218486121848612184861218486121848612184861218486121848612184861218486121848612184861218486121)) else (if page < 15 then (if page < 14 then 0x84861218486121848612184861218486121848612184861218486121848612184861218486121848612184861218486121848612184861218486121848612184861218486121848612184861218486121848612184861218486121848612184861218486121848612184861218486121 else 0x84861218486121848612184861218486121848612184861218486121848612184861218486121848612184861218486121848612184861218486121848612184861218486121848612184861218486121147212184861218486121848612184861218486121848612184861218486121) else (if page < 16 then 0x84861218486121848612184861218486121848612184861218486121848612184861218486121848612184861218486121848612184861218486121848612184861218486121848612184861218486121848612184861218486121848612184861218486121848612184861218486121 else (if page < 17 then 0x848612184861213912121848612184861211bca12184861218486121848612184861218486121848612184861218486121848612184861218486121848612184861218486121848612184861218486121848612184861218486121848612184861218486121848612184861218486121 else 0x2121)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then (0x25a119968447101780b4057ac07602f015f602f015802fb01680ac017d80bc05a02b94847e5211d94846652111d20290128027380dc05e027ce037014809f7014809c00fb80bc0520278f84763e1198f84463a1198e8447a01b00a8036d80ec03e01bec03e01b005f601f00e806e32111b201900a8026c806402e009ae03700f805f700f805c00f5c06e01900bee01900b801f700f806402fc40a2031008cf017807c01f7807c01e0079e01f007802ef00f803c0173c05e011007cf00f804401f7807c02200fbc02200f003fc02200f003de011007802fe011007802f1016804401b6807401a0059a02d00880366807402200db403a011006da0110068017a0110068016680b401a00bb402200d005f402200d005e20290088026480a403200992029008802648064022009a4032011004d201900480169008802400b9008802400b48064012007,0xa3a0a240a0e09e109b309860959092c0916090008ea08d408a60878084a081d07f007da07c407ae079807820756072806fb06ce06b8068a065c062e060105d305a60579054b051d04f004c2049504670439040c03df03b30386035a032d030002d202a40277024a021e01f001c30197016a013c010e00e000b300860059002d0000) else (0xac852f08164092019c205902a8067081640aa049c205902b8067081640ae049e2061028804788144092011c20510248047881840a2049e205102680470814409a011e206102881378814409e011c20510278047881840a204fa703380dc05e028013c08c00ea684b748164092009ce04f024811f2815408a005a084de8212fa084b682129a0847e8211da08466800c002080f80780380180083f01d80dc03ff80ec06e02fbb03d80ec0377607b01d80aeec07602b00ddd80fc07601bbb01f80ec05737096cdc23b3708ccd80ec03e01c00dc06402600b5b80dc04e017b701f80dc04f6e03901b805f880c4052011e20310168047880c405a029c405a029008f101880bc023c406202f014e202f0148047880c405e02dc405e02d008cbc25b2f094cbc23f2f08ecbc2332f088f103780c405fbc05e02b007e202f013803e5a12996847e5a11d,0xa2c0a1609e809ba098c095e0930090208d408a60878084a081c07ee07c007920764070006ea06bc068e0660064a0634061e060805f205dc05c605620535050804d904aa047b044c041d040703f103db03770348031902ea02bc028e02600233020501d701aa017c014f01390123010d00f700e100cb009d006f0042002c00160000)) else (if page < 3 then (0x5f42777d097df425b7d094df423f7d08edf42337d088c081f40ea05d8103e81ec0dbf40f605b01dfd03d81ac077dc0ce05701bdc42c3710a0dc425f71096dc42537108edc423371088f10368144063c40da069028c081c40de051e206f0348147881bc0da031e206f0368147881bc09e02fe206f03380bf881bc0d602fb68516040fa071036fd036813405bf40e206d016fd03881b409bf40e206d032da4297c40d2049014f10348194053c40d2067014d8429f610a0d8425f61096d842536108fd8423b6108cd842230206102c8146040c205f028e102f81640a3840be04f00fe102f815c03f840be057027e102f816c03f840be05b027c081f40c205dfa05d0268077e81740aa01dfa06102e8077e81840ba04dfa06102e8157e81840ba05b,0x8ff08e908d308bd08a70891087b0865084f082007f107c3079507670751073b0725070f06f906e306cd06b70689065b062c05fe05d005a2057405460518050204d304a504770449041b040503d703a9037b0365034f03390323030d02f702e102cb02b502860257022901fb01cd019f01710143011400e600b8008a005c002e0000) else (0x2640332e0179500ac880463c01f1a00d89004c041f20f1060c041f20f506cc041f20f5074c041f20f706cfc83dc1ce0b7f90748324153f20e907282a7741aa0cd04efc8364192099d10678324123b60cf066832e000c105f02f01700b00204001820be05e02e01400408083041620a1bf05d82dc15ff40be05e02ec1640aa04d7b02f81700b7059029812dee0b704b80dedc14e09701bf883041620a9c105882a4123820b10568246c415a0a9048e082c415a0a9c105882bc123820b105782a7041620af056dd82bc15608beb05d82b4157760af05682aec41520a5044f382dc15e0a7b7054829c10f6e0af054829f0414209d04ce0828413e091c1050827c133820a104f82768413a095046ed82ec13e09bdb05d82741377609d04d822eec13e09d04ddb827c132097cf057827c11f9a0ad04e8236b413a08d042e682b412208dcd04e824411b5a09d048823724132089042c081f40c20418103e81c40830207d0388186fa171be8586fa141,0xb620b4d0b380b230b0e0af90ae40acf0a9f0a6f0a3f0a0f09e009b109820953092408f508c6086f081807e807b90763070d06de06af06800651062205f305c4059505660537050804d904aa047b044c041d03ee03bf039003610332030302d402a502760247021801e901ba018b015c012d00fe00cf00a000710042002c00160000))) else (if page < 6 then (if page < 5 then (0x7f02b813c07e017007bf815809e03f00b003dfc0a804f01f805001efe04f01f804601efe04e01f80e601cfe07802700fc07000e7f038013807e0300073f819c09c03f0138039fc0cc04e01f809801cfe06402700fc04800e7f02b813807e0170073f815809c03f00b0039fc0a804e01f805001cfe04e01f804601cfe04f02700fc01e00e7f02600fc07300c7f03c013007e0380063f81c009803f0180031fc0ce04c01f809c018fe06602600fc04c00c7f02b813007e0170063f815809803f00b0031fc0a804c01f8050018fe04f02600fc01e00c7f027013007e00e0063f81e007e038004ff815807e016004ff813c07e00f004ff812007e0398043f81e009003f01c0021fc0e004801f80c0010fe06702400fc04e0087f033012007e0260043f819009003f0120021fc0ae04801f805c010fe05602400fc02c0087f02a012007e0140043f812007e0118043f813c09003f0078021fc09c04801f8038010fe04c02400fc0180087f02400fc013008404103fa07dfb03dfc81e7b40dbd2069e7033ef817f740bbb605bd902ceb815ec40635e02fad016d580aea40534e027a5012cf807e7403b3601b,0xd470cfe0cb50c6c0c300bf40bab0b620b190ad00a870a3e09f509ac0970092708eb08a20859081007c7077e073506ec06a3065a061e05e205a6056a052104d8048f044603fd03b4036b032202e6029d0254020b01cf01b901a4018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000) else (0x4a015ea039e402b9405a025b404a005ca029012d2025002da029012d60239c0472808ea807402bd00a8016a806402b900a8017a01900aec0275009cb007802e50068016a009002d80178017611abff81e007e03981c3f81e00e003f01c00c1fc0f006701f80e004efe07003380fc0600277f03300fc0730267f03c019807e0380133f81c00cc03f0180099fc0ce06601f809c04cfe07803200fc0700247f038019007e0300123f815c07e03980bbf81e00ae03f01c005dfc0e005701f80c002efe06702b80fc04e0177f033015c07e02600bbf81900ae03f012005dfc0ac03f01cc059fc0f005601f80e002cfe07002b00fc0600167f033815807e02700b3f81980ac03f0130059fc0c805601f809002cfe05702b00fc02e0167f02a00fc0730147f03c015007e03800a3f81c00a803f0180051fc0ce05401f809c028fe06602a00fc04c0147f02b815007e01700a3f81580a803f00b0051fc0f003f01c0047fc0e003f0180047fc0ce03f0138047fc0ac03f00b0047fc09e03f01cc03dfc0f004f01f80e001efe07002780fc06000f7f033813c07e027007bf819809e03f013003dfc0c804f01f809001e,0xd570d440d300d1d0cfc0cdc0cbb0c9b0c7b0c680c550c420c210c020be10bc20ba30b910b7f0b5e0b3e0b1f0b0e0afe0ae60aaa0a610a1809cf0993094a090108b8086f082607ea07a10758070f06c6067d064105f805af0566051d04d4048b044f040603bd0374032b02e20299025d022101e501a9016d012400db009200490000)) else (if page < 7 then (0x1970c6b8d8bf78d0bf37e8ba77e0ba36a0b03698affb80c104e82681331804c018409203801b808003e01900a4400e2061014808002200e0046082f81780b804080c63c05e02d80f807602000f805ae008003881b00c204f01800bfd01820bb05b8290129e40ef072033c15e0a2cf057828812408f0425c0100071034018409e030017e0804401e009002c0418209803f01e00c001880830415c09c03f01e005c01cb002000c205e02e01400412e03700f806002f015009ae008003881b00d00500186f02f814009f04d025b0417604101dd102481140860427c83d41cbf60ef075f903a81cc0e40516f836c197be0dd06df903681ac0d40495e82ec13b7a0bb056e082f4177f20b905bfa02f01700b205202529412b5a0a5042d682a414b3a095042cc825410b3a09904ac782341172e08f043d3822410ff40ea055fa075032fb039f7039f5039f7034819fb817c0af6c0276c0af6c0ab5c0ab4406201900a804c0240117e80f4077c80dc033c80dc05304072037ea015ea025,0xbcd0bb50b9d0b850b6d0b550b3d0b250ae90a6b0a0709be095a08f608ad0864081b07b7077b072406c00669061205bb05720543050704e504c3048704650443040703e503c303a1037f0336032102ff02dd02bb0299027702550233021101f001cf01bb01a7019301720151013d01290115010100aa008900690049002800140000) else (0x54405e02200f804801e004a804001c40dc04901800a404c011dd86afaa808402780bc01e004f106082f81780b805001038019a0be05c02b813c09c030010005e01f9e04c01780b003e010007c0320160070023c81cc0e406683041760ad054828a3e09803a00f007003201880a404001900b00527010007d03a016c07602000e8052400a003c018008003a01a008803800b5007403400f007003201800a404c02400a5b00e006d035019009802cae03d00f807803b01800bc05402600d003aa012003801800a404c02000e804401c005a804001f40f407103280f0070030014809ab007803001680a804001d00d0017c81da0e606682b41452005001e00c004001d00d005002200e00647413c07601f00dc064031017808003e01a00ce682b4144092046821aaa021009e01f0078012500e406a03301900a802200e006002a0120027203501980c805a02b0150044012e406a033019004401200500180096903901a80cc0640114240e406a0330190045c80b405602a008802400a00300126207202d01580a8012be81d007803801900900292f03a00f007003201200525a07401e00e006402400a4a40e803c01c00c80480148c81d007803801900900291d03a00f007003201200531b17e415c02ebf45d105600b2fd1744150028ba45a7051027804401eba45a9051008ae8169c144022e046ed0700183581a1c19c04ee2c6ed0720193811b641b405adb06af06a0153581a1c19804cb005550490240024010afc555049004bb51cfc1e40f003901c3a01c5c1d406aaa808a043002800da20cba0c802476a3a083c80e5c405d710075c405b71006ddac1fc07ed60689d5c687d1065fd0c65dcbc637,0x134b12f41284126c122011ca114010b610460fae0f3e0ec10e370de00d560ccc0c420bd20b890aff0a670a1e09d2093b08cc085d081307c9075a071006b90662060b05b4055d050604d404a20470042403f203c0038e035c032a02f802c602940248021601ca01980159012700f500df00c900b3009d007800600048003000180000)))) else (if page < 12 then (if page < 10 then (if page < 9 then (0xb003800fa07103081600a002000ee002b810006e02080f806002f013008001dc4059f9035019e0be050027c134092047007a3c09e030813c07c02000f8058023c00dc06002ec13a09804a024011802000e5402400d005001c00c0052024010006402200e9e02f016007c037014808003e019008803a5c03e01b80c005e02a014803b000e804101f00f0070032018009003a019e2010407fd00dda06a0330193811ac7880c5022f1023c03e010007c03200e005cf01840b805802780f804001f00d0046b4144092048823410d69813801cb4c09800c7683941700b0054829bb817c0af055029811df40e206801d80e006e02f01680a78813602f815c082026b0038010007d03081780b002000ec6013005801c00dc04001f00c8053f010007d036015407803b010007c03bc40a082000fa06c03280f006002dbe03f010007d03a01840b603c01dcb807c03701800bc05400e003d54005001800918030812407001900a00463806102a80ec03e01d8802400e2061018007c02200e0065f01f808003e81b00c205b01e00efc018008003881b80d805002080f80780380184f01780b004f01f007c03201600880238010007d03d01840aa05001e0080033c009004001840bc050027812406002000c804401d780b005682a814808c9702b80e406402780f806e03001780a804401200700280091e04f017807c03b010007c03a00ee2030417fc4019f101c00ae04001c40c0030017807f880e005702000fc07103000c005e01ff2075039016e0a9053d702000e206e036014007c030017809801d7c04001f40e806c02e00f2a013003801800a404c02000c805800b2c038819407803001680ab8811e02f010403e01a00ccb80dc03e01800bc0477c04001f40f407103280f38813608f015c070026010007c035c4057027006002f016807c03a011b882000fa07a03880ec05e02d9601c40ca03b01780b65c0ae03700dc06002f014807c01df40e206e01f00ec06002f01680a404d920a90510248114089ae04801b80a003e01b80c005e029010006402200eae04001f40e206e02800f807603001780b401d7e01c00ac03000b2b810007d03a01c40d603e01d80c005e00e,0x18e4187317e917d3175616e5165b15c4153a14d6144c142913ea13d213af134b12ce12851260123b11f211a9113a10f0107f100e0f910f200eaf0e4b0e190dc20d780d070c960bff0b820b050a610a18095908e808c508af083e07c0077706ed0696061905c2056b052104ca045903e80384033a02c9024d0204016000c9008a0000) else (0x1b80bc04e826812808cf0070034419c0c80485e028013a09a04a0232020fe07e03c01c00c0f005882b81580a80487402e01600a90530223a01700b005482901114a035013809804b0057603701a00cd0650232f808003e81e80d805ca5016809c04c025802b4016009104702301117c0b005782a814c08e9601b006002d0150033201300900448218109c00a104f0270130090be050027c1340960476f02f814009f04d023b201500900448218109700b00548298148088fc07803b41d40e40667602f01600ad0550233b01780ad0550290119d80bc05802b41540a4d80608274132088ec06082b415208ce806483041700a90520244051e40d4067830417c09f04b02481231e04f017807602000f805801d55003e0110078013c01980c803081440231f04e02000fa05b01d808003b6105d827010007d03080ec04001d0064600c205701b80800320088e02700c205b01d808003a0148003e81e80aa03b010007c03bc4030815403e01d00ce082f81780b805782741220408003e81d00d603b01800b40490007d03a016c07c03c01d80a803b2c05601f40ca03c01800b40552e05701c40ce03e01b80c005e02a8802400e2061018008002200e0046002a010006802080f807803801800a404c0249702b807c03b01800bc04c011005f1025c07103580f806002f014da00f007003481980c8048be02000fa07302e00f25803c01d80c005a024008802e3c03e01b808003e01a008801ef812c05d82000fa07101e00ec06002d00df1028208003e8194078030016cb00fa06b01e00ec06002d01271026c05902b810404d2805400e0060029013004400b8009802080f8070030010007403200f003df02380fc05d827010007d02e00f007602501000765804d01e00c005a02a0126082f81700b004f8274081b00b8050026412c094e806ed03881bc0c802fde05f028814009f04b0248112084aa802f00f803c00955025c0ae037019c07c03b01800bc01c004,0x165d161415cb1582153814ef14a6145d141313ca1380133612ed12a4125a121111c8117f113610ed10a4105b10120fc90f800f440f080ea50e350dd10d920d490ce50c670c100bac0b490aff0a9c0a3909c9096508f4088307ec077b071706c00676061205ae052304bf045b041103ad0323027e022701d10188013c00cc008d0000)) else (if page < 11 then (0x7102000c105e02e0141700ad0548298122088e506682f015a0aa0466082f815209d04881038810006082e0122040e203e41920b00548267781820b704f826411d0006082ec13e0990204001820bb05782a40818209f04c8258128088fe07e03ec1d40dae204901c00c005202401000440192e08f02dc15c06e01b80c005e02000f806801d3c05c01f00f006e02000f80740340190077e02000fa07403881b80c204d01e00c30013004101f00c004001d00c8058011d00d805c02dc1520a004c822006e0289782a00b003801800a404c02000c8022000fa07403881840bc04d01e0082000fa06102f014004001d00a00323c05e01f00dc04001f00d0067e81e80e206102f0134078020b802000e206c034013c06118030815c06e02000c8052c008003081700ae05001046006e02000c80500220079701b807c03001780980171c02e00f004001d00a002e5807103600ec05e02d0125f00fa07a03a01c40c202d8e01f40c202000e80500190802400a00200090030012d007803481980c80480145400e00510270130090010ac01e00b205602a01200317c04001f40f407402e00f25c06e01f00c005e02600758010006102f01600a0020b002000c205e02e01600416004001840b805802800825006801c00c00520260124b00d803c01800b40540249401a007003001480900112801c00c005202601200225806c01e00c005a0240065300d805c028013409400c9801c008003101600a00211e02f00f804001f00d003ae008003881b80d80680285c010007103701b00d0030b802000e206e03401400617004001c40dc06c02800c23c03e010007c0340160074b807c03001780a804c00e88014006002000880380111c02e00f004001d00d003220050018008002200e00646007002000c80580280088e017007802000e80680291c02e00f004001d00a003220050018008002200c0047c83d81ca0d806482e3601820b704f8264111b80bc0500274134094,0x1663161915d01587153e14f414aa1461141713cd1384134812d9124111b7113a10bd10400fc20f520ee20e7e0e1c0dc50d6e0d170cc00c690c120bbb0b640b0d0ab60a5f0a0809b1095a090308ac085507fe07a7075006f906a2064b05f4059d054604ef0498044103ea0393033c02e5028e023701e00189013200db009200490000) else (0xbe02000fa0710358170077c08d5e118030816806e02000e806402d6004001f40c205502801240410007d030816c0a003e01d808003e0168c01840aa037010007c0331e030816c07c03b010007c02d1e02f00f807602000f807402dc406082e01600a00204001840b605001e008003e01d00d0032000c205c02b814007c037010007c035c4080030413a0999401c40ca03801800a4011c408f00f805e02000f8064017c403700f806002f010007c03200e005d700f8076030017809804001d00c80440171c01e00ec04001d00c80440171c01e00ec04001d00a0044017c40be81b006002d0100074032011e202b813c06e01f00c005e02000f806402801100471023c05b017807c032011dd805a02b01535703300997e015802cbf00a80146ae067013b1a02b805da18190048bf40ac05400b0051f20f106082f81780b805781037604600c205a01b8080032008e046af08c01840b40370100064011c401800bc05202000f80640173a035816c07c03c01d802e3c06102b80f806e02000f806b811abc0b405602a70236183540b4056dd81c40a081840b403e010007c03a01a8e00f004001d00d0064019ac019c0ae02700baaa047807c03700f806803201100247807c03700f80680320110074a00e206701b80c0052024be02000fa06c0308154079c409701c40ce03e01780b7880ae01780b403e01d008c700fa05501e008003a01a9401c40ca03801800a404d7c04001f40d805b02680ef0417c0bb05482641220409601f40e203b01780b40532801b80c005a0290130023ac19a0bc05d82c015a08cbe02000fa07403881ac077820be05d82a41400910206682f015a0aa05482440591c04e017008201d00d006620049018008002200e00647408802400a0030010005a081e80dc06c03581280554103d01780b805b025006a3805c01d808003e01d00a4700fa05b01d808003a014be02000fa074030813405bd00b805802a4148087,0x162415cd154d14e9146c141513b1134d13031286120911cc11751111109310090fa50f410ed00e2b0dd40da20d7d0d580d330d0e0ce90cc40c850c220bbc0b490ae50a8e0a2a09eb09ac092c08d50896082307bf0768071106ba0663060c05b5055e050804b1045a040403ad0357030102aa025301fc01a5014e00f700a000490000))) else (if page < 14 then (if page < 13 then (0x2aa04400a004901800bc04001100655507f02a014407e01455507f02b814407e01755507f033014409203f0133b51abc0d40660324001840bc05802800e004001900b0052aa04400a003001780a404001100500123807d02680f004001d00c8046aa04b807c03701800bc0540290088012c008003e81840b004d0100046300f907402dc13007703a80e006e02000cf102c205801800a40400190047101e40cd057828814009f04e824ba01bb4aa812c03e81980760300168090022006aa811f05400ec07003001680a404c011aa81c405700f806002f01680a402355005e0110078012aa04b825811007402e015c0a901f00f007603001780b404001100355409402a007003001480980480110057e02000fa07403081780b605001d8082aa03380dc05e028013c07c03701800bc052020008f1025e0fc04e02000fa07402e00e004001d00a7c83c81b40d904c824aaa04600b003801b808003200a0045d828013a094046022f341760a004f82741295541fc0e005102480fc0609600f006002f016809002200bb5055507f027012407e00e55507f028813009203f0063e41aa0cd0648276aa83f81900a204901f8091da8d5e02388014009e030016808002200ba083f81f807e035019807803801900b40271002800c00400110070017811abc027c08d5e073ed4703d6055507f033814409203f01380455541fc0c805102480fc0480114a00d003801b80c005e0290124b80dc04f01f00dc06002f0148047b501c80d406603201680ac054ed46af03901a80cc064b002000c205e02b8124040011e046af08c01840b40370148080032011be04b010007d03580f0076030016dd0051027812401e8003081780b8050018008002200e00670235781840be054027dfa2e884b01580a803e813407803000644009e0300100044018008e2028f8810006082440811c02e00f007602000f8074019c406082c01320910207101820b004e8244081c40be047013808003e81b00c204100e80663c06102d80f807602000f803b701b007603701800bc05a029e046af07001840be05400fc001f40e807102e00f005a02000e8068023c408e82a00d00300148080032008,0x18ce185b180f17c3176a172b16ae162e15ca154a14e6145b13f7138612ec126c11f911ba10df105f0fe20f3b0ea30e5a0de70d9e0d550cfc0c980c3f0be60baa0b510b2c0ac80a3d09e609c1099c0984091108ab084707d60770072406c0064005cf0590051304c7044703f003da039d033902ef02a5021a01b6015400fb00710000) else (0x8003e81b00c205c02b81400780370100066000c205c02b814006e02000c8053800fa071030812407002000e8064023c008003e81e80e206102a80f0040019008d5403e81b00a004d01e00c003a019008f6a35785c010007d038814009e049018702357955038807102780c003a019008d001e00c004001f00e805002200e005d54088013c09203001000740231802b812406e02000c8022aa006402200a004d54088013c0920300100074022008aa81c407e02000fa07a02a808003a019008f102000f906482a4133b60cd05d827412808caa812808f044016e09e03881940a003e01c00dc060029010007c023c407c832415e0a904cd5408f04702200d805c026407c03c01d80dc06002000f8074023f40de06e036c1940bb04fdfa2e883b01760af01600a2e80288130018be02000fa07303600f3880f906482a413a0998f03f81c00c803f01680a804801f00dc04001f00d63407602ec05c02c01470235785801c008003e81680a802000e805ef816007f03c81c008003f01f40e206a03301900b405401e008003a011fe07903800fc06a03301900c136033815c07c03801b80c804c01fe203f81f20e804f026412807e02400a003d74814409e04e0078039e40e606682ec15e0ad052028813b55025011c038819c07803b01b80c005202000e8047e814009a03c018008003a014008803b000fa06102d814008203e018008003f6008f044017009e04c825010006102780f806002000f8047e41e40bb05b827c13a099049554088014009a030010006402200eed406a03301900b4013ed46af03e81c40da0669601b009a03c01800b40480119400e00600290118022aa044009e04d0180080032011aa804d008803400d6004001840aa0500100074033da8b4e0a202d01580a9da8388141078030010007d03901c40b405602a014008203801800b6c008003e81840aa0500100067b501680ac054011c700fa05b01d808003a019e203f018008003e815408202000ed540e2047807c02000f8064022009e7c6ed8c01540920380100064023d80bb05802b41540a9e203c819e0ad051028013e09d0495f025808003e81b00c204d01800b4023f808003e81b00c205e02d8140076020aa8110028013405e0290100046ec0b805001f00ec06e02f014808003a0110070032f80bc05682a811807d03d0170078025bc05001f00c405a02000f805802200e00455408882ec16e03e01d80dc06002f010007c02200e002554027804401e004,0x1c241b9a1b2a1aad1a2319a3192318a3182717c1176a172b16b8162b15e1159814bd147313a5134f12f612c4127a1230118b113f10b20fcc0f690ef80e6d0e210db10d0a0c8e0c110b520aef0a7c0a3009e40980093608d00891082d07e1070606a20663060c059b0528051004b9047003ff03810304029e01fa017c00f3003f0000)) else (if page < 15 then (0x1ac0cba0f9079033c17c0bc05d82dc1600af056828813209204001f40e20370148080023f20e505c02c01520a6f206782f81780bb05b82c015e0ad0510274125c407e03e41e40f0070030415c0a80510274132090e203e418209d04c821f880f2067830415a0a204f8277880fe07903801820ad051027c13a08eb803c01c008003a0190098022a00a003801800a404c02000e8044010005e203e41e40e006482f81600af05682881320920300138099c407f03e41e40c1057828813e099ba40a204f026003c018e04555057028813c09203700f80700300148078011fc0f2078033417c0bc05d82dc1600af056828813e092d5c1c407f03c81e00c1057828813e08003e81e805802000e806402355015c07a01f00f007603001780a404c01d00880274417443880fc07c83c01820a9051027c1380980490120059bb0aa81c4040818406002f016808003a01b00c8047880db06082a813a099d1065d2aa07101f20f206082bc1520a200880274303e41700b00548298032011004f101f20c905c02c015e0a9051027c1250107c83c819e0be05e02ec1700b705902c41520a2050027c13a09201bc001f40f406501e00c005a02aaa811d01e00c005e02d015008002200c0047f03f01d80da05f02f01760b705902c015e0ad051028413a092bc05d82c015a0a404e822f880f9079030415a0a9051027411155038807a01f00f005e02000f8064022009e203f01f20f0064830415a0a9051027c1380980496ae05e02c015a0aa05202000fa07a01e008003a019008d540e202a00bc03e01800b405202000f807402200ae046af0e202b80c205a01f00f006002f0100074032011005f02357871025209c030808003a0190044001f40f406101e00b404a02000e8047e818407803001680a804802000e806402355038803e01800a404802000f806402200c00271015009c03e80c005a0290100074032011aa802900880280132801b80c005e02d0148064023fc0fc07c8300144011c681c407e03c017007101880478807d038818409e04d010007c023c08d5e1c407e03800fa071030813404001d008c001f40d806102a814009203c01070235787101f807d038818409a04901000740235500fa06c0308140078030016809004001d008e342aa071015c03e01800b4052011f9079033c1920be05b82c015e0aa0510264124037aa8110028012406002d010007c0230006102a814009203c0100074019c409203701800b40520200088033880f907903341920b00568288132092f206782f81760b005782b414a0a20497101e40cd05c02c015a0a905102641259a0bc05802b41540a4bf01c407c83c819a0b005682881320920147101f20c905682a4132028f907283341920aded46af03e81c40c204f02480c004001f0088023c81cc0e406682ec1600ad052028afc03e41ce0b805b82c015a0a90146340e203f01e00cc05c00b8058028f507903981c80cd05d82c015a0a2,0x2159203d1ff41f5d1eb81e6e1e0a1d8c1d2a1ca01be11b701b241a7d19cc18f1184a178916e2169815fe158b150d142713c41337126c121611a5111810730fbf0f180e570dd70d5a0cd10c370bac0b6d0b090ac00a5a09e9094f08df084507ab07380694062105b1054204c4044703c9038002f3029c026001c6015600e300700000) else (if page < 16 then (0x74037698d8ba21c409704a015c0a8038819807c03801800bf811abc3880c004e01f40e2056020808003bc407c83c815e0a90490246aa02000fa07a03600f006e030014809003201500555403881b007803701680a404001d00d006402c00abf05540e203f81f20f207802bc12409103e81c405402000e806402dc409b019c0ae03e0130066fc155038811c07c83c81600ad04902440b804d01e00a004001d00cf4037698d023a0ae05401c407c03701780abe01800bc054026010007c03401600776a3a01abc2f808003e81c40d406602e00f38807f03e80838807d02a80e004802000f8076aa071023207602e00f807803801780b404001d00b0052aa07102380f9079039815a0a904902440b804d01e008003a019ba00a204e0073880f204f8274124091be02000fa07102d8134077780ad05502a412208ce046af2aa04600c205a02a00dc040019007802b880f9079033418209d04c8243880fc07c83c81c00c10568274132090e203e41e20c1056f101f20f106c033c19a0c9060dd00510240021c404001f40f405501680a403bab83880f9079027412204c00c7101820ad04c824408174814409e0480078021748144098048006002174814409c04800700217e8ba212805602a006e0300130022000fa07a03a017007602000f80740298d015c0a801b809f1b174415c0a801b809eaa047007602d015808003a01a0035d00510248120010c680ae05600ec0575f8120010be047010007d02d80ec04001de205f40e806503081700aa03c00cdd0060828814209200f0072e903041440a100f0070031c409404600b00300148080032011ba00c1051028412401c00c5d006082f81700b0051024808001e00e5540e201e80b803e01e00b404a02000e80640280119601b0078030016809003a011bf01c4054027012407d01800b4040019008f401e00e006403001680a80480140067100ec03e01c00bc04001900a004400fab83880f206082c015a09d049013805dc406e03601820a004e82641252c036013407803001680a40238d01820b101700b31a07101f80f005480b805974814409c04c0070031780a004e826810007d03981b00a003c01c00c80600240100044011c00ce06401c40c0051008f101f20f2067830415e0a90496ae0e203e41e40c1057827412404c024007b8810107c83a41820b10548253880f9079033c1820a204f8264125c407c83c81e00cf06082b81580a204f8274124090,0x1bc71b061a791a22197b18d417f917a216c7163a15bf15321502149e13ea131c12ea12a01249120011661102108410470fe30fb10f4d0ee70e9d0e510e050db90d460cc90c8a0c3e0bcb0b8c0b4d0b280ac40a5309fa09a1093008d7085707b0074c06bf064305c5054504e1047d043e03e5039902c1026b0207017a011600a50000) else (0x1da8e8070234395501c00ae04f02000fa07403881840b805401f00f0076030017808003e01d0070013880fe07903c01c009c04c024812208003e818407c030014808003e015ed45f92aa07101c00ae03e8184060029010007c03a015e203f81e40f006082e013009204881f80fa06102000f806001e00af101fc0f2060827c13009204881f808002800af101fc0f2078030417009f04c024812207e03e81840800300148057f815809c04c01f8058015e203f81e40f0070030417009804902440fc06002000c002bc407f03e41e40c004901f4080020e203e41e409d04c8248123c08d5e5540e201f40b8054016808003e01d00b8012f807d03d01d00d806101e7100fa074030817806202d015808003e019e203e41e409f04c8248123c08d5e118030816806e02000f8064029f40c205b01f00ec05402000f805b8807d03080c005e02a010007c03a01400776a3a01abcaa81c405601f40c203001780b405402000f8064029c08d5e1c4096818407c02000f8064029d00e046af2aa07101c00ac03e818406002f01680a804001f00c8057500e805c02c015407803801900b4028009002f101f20f2054827c132092048f403811abcaa81c407001f40c203001680a404e02000f8064029c08d5e1c407001f40d806101c00c005a024010007c0320140047403811abcaa81c407001f40c203001680a404001f00c8057811abc38806101800a404c024010007c032008e8070235795503880ac03e818406002d014808003a019ed4740357974038817c09704a015c09203e81c40c205c01800bc05201f004f6a35795503880e005702780fa06101800bc05202000f8074011c08d5e5540e2038013c09803080c005e029010007c033c08d5e1c407001f40c203e010007c03a019e046af0e202700c2030014809804001d00c8017a01c08d5e5540e202b815a0a804e026010007103080f006002f014809804001d00c8058015c407c83c81c207d0106c01e00e006002d0120080032016008802000b55038807103600c005e02d010007c0320150088023880fe05702b015009c03f00bc05001f008f402aa071023e0fe05702a013007e03880e006001f00c55405400f807603801800bc052026012008003e01a00b00478814103e81c408202d00ad540e204b025011e08c027807c03c01c00c005a029010007c033da8d5e1c40a081f40e204101800b4053c40a083f81f20f2056827413009003e810406002000f8043880fc07802e015e0ad054ca007003701800a4048019003f102820fe05602a013c09204001f80fa071018007b8814107f03c81e00ac054027012407d03800f8070030010007f880fe07902bc15a092048f102820fe07903c01580a804e01f40e00410180080033c4097047808203001780a404001f00c803ba0071025c12808c03f81800ae054027810007e038810406002f01000780337c04001f40d805502680f3b51abc38814104001f40e203e01800bc05bd00aa81c409704a01fc0ae05402600fc07101f00e006001f00c6862fc07101f20c004881f40e204101800bc0500270100074033da8bf01c4079030015c07d038810406002f014808003a019e205040ae0410130080032014f207303341780ad0548288123f20e705b82c01520a4fa05b01f00ec05402000e8066aa04a023007103380dc060029010006401e00a,0x25e1249e23b82304222b219320ba20641fa51f341edd1e361ddf1d541cfd1c7d1c0e1b831ab51a35195a18c3185f179116c31602156814b413bf12f1123d11b011160fed0fa30f0d0e660ddb0d270c660c0f0b410ac10a0209ab094708a207d6077f06cd0642054d04f60469039b02cd020c01a8014500fc009a0000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1085 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<8516 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank) i else 0x40000000001000000000000000400000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000400040000001201200021010000058018001a0004010
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<8517 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<8517 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<8517 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<8517 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<8517 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<8517 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<8517 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<8517 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<8517 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<8517 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<8517 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<8517 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<8517 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<8517 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<8517 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<8517 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 61, refAt (1024+i.val)<8517 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1085) : refAt i<8517 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_8 : i<512
  · by_cases he0_4 : i<256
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
        · have h := seedPg3 ⟨i-192,by omega⟩
          rw [show 192+(i-192)=i by omega] at h
          exact h
    · by_cases he4_6 : i<384
      · by_cases he4_5 : i<320
        · have h := seedPg4 ⟨i-256,by omega⟩
          rw [show 256+(i-256)=i by omega] at h
          exact h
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
  · by_cases he8_12 : i<768
    · by_cases he8_10 : i<640
      · by_cases he8_9 : i<576
        · have h := seedPg8 ⟨i-512,by omega⟩
          rw [show 512+(i-512)=i by omega] at h
          exact h
        · have h := seedPg9 ⟨i-576,by omega⟩
          rw [show 576+(i-576)=i by omega] at h
          exact h
      · by_cases he10_11 : i<704
        · have h := seedPg10 ⟨i-640,by omega⟩
          rw [show 640+(i-640)=i by omega] at h
          exact h
        · have h := seedPg11 ⟨i-704,by omega⟩
          rw [show 704+(i-704)=i by omega] at h
          exact h
    · by_cases he12_14 : i<896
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<8517, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1085) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<8517, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1085
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x76580de81d9608e607658270817c20e4700f30391c04f40e45047381c9811ce067604738216811ce0c2a047381c7811ce037a076480a5c0bfc029702fb00a5c1fa40297039100a5c0c2c0297061500a5c0e4c0297038d00a5c0b340297064b00a5c09740297086b00a5c090c029702e300a5c00240297047300a5c0844029700c300a5c01840297065f00a5c14a40297006b00a5c02540297051300a5c19bc0297053700a5c129c0297015100a5c02fc0297014b03fc411ce05c604738170811ce0fd204738121811ce0c2a04738325811ce041604738181811ce05fe0473817d811ce072204738185811ce0726047381c6811ce10e204738062811ce0e6e04738262811ce08e60873809e821ce002a08738222821ce00c608738410821ce0cc608738042821ce0b5e0873805e814b208e707e90239c0e2c08e706330239c0eb408e703fb0239c0e1c08e703830239c0dfc08e702430239c002408e7020b0239c0e4c08e7033b0239c10b408e703910239c0aac08e707930239c1e6408e701db0239c039408e7022b0239c11cc10e705130439c04c410e701330439c05c410e705970364421c6056e087181c5821c60c66087181d6821c607f6087181c3821c60706087181bf821c606f6087181bb821c603f608718181821c607260871819d821c6085a087181c8821c606160871830a821c6050e087183d6821c60f4a087180ce821c60afe08718333821c60f2608718280821c6045608718161821c6027a0871810d821c60f2a087180bd810820393030300e4c0e4c0393086900e4c0cec039307e900e4c0e2c0393063300e4c119c0393038900e4c0e140393038100e4c0df40393037900e4c20dc0393038f00e4c0ce40393022500e4c0e440393030b00e4c18540393057700e4c08ac039301f100e4c072410e302130438c183410e305f10438c06ac10e3086b0438c21c410e70873043cc0b8410f302e5043cc09d410f306c3043cc1f8410f30267043cc0ddc10f307fb043cc0dec10f3026b043cc0dfc10f3009b043cc0e0c10f303b7043cc0e1c10f30331043cc181410f30805043cc156c10f308070137421ce0fd20873841b821ce10d608738109821ce0606087381c5821ce0c6608738233821ce0712087381c2821ce0702087381be821ce072208738185821ce0c2a087381c7821ce04a20873836b821ce04a60873812f821ce049e087381bb821ce0ff608738174821ce06f6087381dc821ce06fe0873804d821ce0706087381db821ce070e08738198821ce0c0a08738402821ce0ab6087384038096210e3038b0438c18cc10e304670438c0e2410e303850438c0e0410e3037d0438c185410e3086f0438c0b8410e302750438c1f8410e300a50438c027c10e303b70438c206c06b1086f81c5821be0c66086f8233821be0712086f81c2821be0702086f81be821be0c2a086f836b821be04be086f81bb821be014a086f804f821be0772086f840d80eda10d7025d0435c0b8404e501c9843480726071e01c9819c807260aee01c980f880726072601c9819d80726085a01c9841b807260fd201c9830a80726072201c981c68072610d601c980e4821be0186086f8062821be10e6086f8437821c210e7038b0439c18cc10e704670439c0e2410e703850439c0e0410e7037d0439c0de410e702790439c1da410e7027f0439c0ecc10e702e10439c12d408b901c983f480726071e01c9819c80726106e01c98434807260aee01c980f88072610d601c9811580726072601c9819d80726085a01c981c5807260c6601c9830a80726072201c9843980726039208798306821e60af20879825a821e6038e0879843c821ee0ba2087b814a821ee0542087b833e821ee04a6087b814b821ee06f6087b81ca821ee00e6087b81bf821ee10a6087b81c380e0a10f30205043cc0c0c10f302ff043cc0b7410f307e9043cc0e2c10f30615043cc0e4410f3038d043cc21e410f70387043dc0e0c10f7037f043dc0dec10f705cd043dc1ed410f70377043dc174c10f706d7043dc12cc10f702e5043dc0b8c10f7003f043dc170410f7085b043dc21ec10fb0293043ec0b3c10fb039d043ec0ebc10fb0697043ec0dcc10fb05d7043ec0e7c10fb00f7043ec045410fb0483043ec111410fb000101f9421ee0606087b817d821ee0722087b8185821ee0726087b81c6821ee0b3a087b822a821ee027a087b8041821ee02f6087b8098821ee0266087b836a821ee0a8a087b8314821ee018205bc843cc0b7410f302fb043cc1fa410f3038b043cc18cc10f30615043cc0fec10f30635043cc1a5c10f30395043cc0e7410f304cb043cc21dc10f3067b043cc212404ad0877809e821de0722087781c6821de08aa08778303821de026604868265c0e2c0997063f0265c0814099706330265c119c099703890265c0e14099703810265c0df4099706150265c0edc099702550265c0a8c099703af0265c20fc0997037301cf40726040a01c98181807260fd201c981c5807260c6601c9823380726071201c981c280726070201c981be8072606f201c9841b80726071e01c9819c80726072201c9818580726045201c9830a80726071a01c9843b8072610f201c98132807260f1e01c9813a807260fc201c9822e8072604ce01c981d88072605ca01c9817180726007e01c981bb80726039204cb83fd8132e0c8e04cb81bd8132e077204cb81bf8132e090604cb81c18132e070e04cb83028132e098e04cb802e8132e012604cb80928132e02ee04cb82248132e0d4a04cb82e18132e01ee04cb80f98132e0a6a04cb80768132e04da04cb80f38132e0996087b827a821ee0662087b8104821ee10da087b80398145210f30205043cc0c0c10f307e9043cc0e2c10f30633043cc119c10f30389043cc0e1410f30381043cc20dc10f30391043cc0c2c10f30615043cc041c10f302e9043cc0b8410f302e7043cc1b5c10f30261043cc191410f30253043cc097c10f30377043cc0e5410f307fb043cc0dec10f303b9043cc0dfc10f30483043cc21e40705) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x42d03fcc1fa40ff3038b03fcc18cc0ff3046703fcc0e240ff3038503fcc0e040ff3037d03fcc0de40ff3038f03fcc0ce40ff3022903fcc18540ff3047b03fcc06dc0ff301bd03fcc1dec0ff305f103fcc096c0ff307ab03fcc1cac0ff3025903fcc065c0ff3071103fcc16640ff3057b03fcc1b8c0ff3033303fcc15ac0ff3034703fcc074c0ff301e903fcc06cc0ff3019f03fcc139c0ff301d103fcc0c9c06990765830a81d960dae076581bb81d9606f6076581bf81d960706076581c381d960fd20765812f81d960c8a0765811781d9607160765831981d9608ce076581c481d96070a076581c081d9606fa076581c881d9606160765811481d96049e0765839481d9604b20765839181d96076e) (ReplayFast.packedGroup 2 0x871830a821c60dae087181c5821c60c6608718233821c60712087181c2821c60702087181be821c6076e08718101821c603f608718181821c607260871819d821c606f2087181c8821c60616087183b4821c60f56087180ce821c60cce0871827d821c604b2087180fa821c60c32087180bd8160a0ff3020303fcc0e4c0ff3086903fcc0cec0ff3))))
def a0 : List (Nat × Nat) := [(165,0x1c407f03c81e00e006082e013009204801f40c004001800a4040015), (228,0x7101fc0f9079026012409103e8100040015), (569,0x3880fe07903c019a0c105782b413e092), (613,0x35787101fc0e005702b013009203f018406002c014808003e012), (913,0x15500fa07103080f006002d012008003a011), (946,0x7101fc0f207803801820b8057827013009204801f40c20400180090040018), (1020,0x1c407f03e41e40af056827413009404901f40e20610200080030011), (1077,0x3f81c009c04c01f80c0015), (1079,0x7101fc0f2078026012409103f00c4052018), (1080,0x3880fe079030415e0ac054027413009204001f80fa0610180078030015), (1083,0xe806ed0e201f40e203801800bc05a029)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x33b00bfc10b402ff07e900bfc0e2c02ff063300bfc119c02ff038900bfc0e1402ff038100bfc0df402ff037900bfc20dc02ff038f00bfc0ce402ff039100bfc0c2c02ff022900bfc185402ff047b00bfc1f3c02ff023500bfc091c02ff037700bfc0ec402ff039500bfc0dec02ff037500bfc0dfc02ff03a100bfc0e0c02ff038700bfc05fc0367023300d9c18140367084900d9c156c0367023900d9c08fc036701b700d9c06f40367019700d9c1b8c0367071100d9c15ec0367059900d9c15ac0367033300d9c0d1c036701d300d9c07a4036701b30193c067c064f01d10193c139c064f032701a6405fe0c2a017f83e7805fe0726017f819d805fe085a017f81c5805fe0c66017f8233805fe0712017f81c2805fe0702017f81be805fe0722017f8185805fe034e017f80ce805fe0916017f8333805fe09f6017f80de805fe047e017f80fa805fe0472017f830c805fe02f605828056c061c015b07e90056c0e2c015b06330056c119c015b03890056c0e14015b03810056c0df4015b03790056c0e44015b030b0056c1854015b038f0056c0e34015b02310056c09dc015b02650056c1f84015b00090056c0ec4015b03770056c191c015b037b0056c0dfc015b03830056c0e1c015b087f0056c16b4015b08210056c17a4015b05290056c1114015b06270056c02b402ff059700bfc05cc02ff017f02dfc16fc0c45087f81c8821fe0616087f8114821fe071a087f8036821fe02f2087f82248188a10fb02ff043ec0bec10fb0391043ec0e3410fb0063043ec019410fb0665043ec11a410fb008502f441a4605c60691817281a4605c2069180a581a4603f60691818181a4605fe0691817d81a4607260691819d81a46085a069183f481a460716069181c881a4606160691811481a46071a0691823881a4600c206918348821f6048a087d813a821f6059e087d81ce821f60012087d834b821f60a52087d8036821f600e2087d80bc821f60b8a087d82ec821f60892087d8144821f60456087d80d3807620d23038d0348c0c0c0d2301fb0348c052c0d2302e10348c0b940d2302e30348c11c40d2300610348c082c0d2302ff0348c0b740d2302fb0348c1fa40d23038b0348c18cc0d2304670348c0e240d2303850348c0e040d23037d0348c0de40d2306150348c1a4410fb087d043fc1f3c10ff0235043fc0ddc10ff03b1043fc21fc1103037b0440c0dd4110302050440c0dfc110303a10440c0e0c1103083f01c3421fe085a087f81c5821fe0c66087f8233821fe0712087f81c2821fe0702087f81be821fe06f2087f830a821fe0f8e087f843d821fe09ee048a843ec061c10fb038d043ec018410fb0391043ec030c10fb02e3043ec0b9410fb0303043ec0bfc10fb02dd043ec0bec10fb030b043ec08a410fb0615043ec002410fb00f3043ec14a410fb006d043ec025410fb0179043ec01ac10fb04bd043ec129c10fb0449043ec19cc10fb06a5043ec0dcc073d087b80c3821ee0716087b8319821ee08ce087b81c4821ee070a087b81c0821ee06fa087b81bc821ee0722087b8185821ee0452087b830a821ee0726087b83e3821ee034e087b83ba821ee0c9a087b8120821ee047e087b80a48158a0d23038b0348c18cc0d2304670348c0e240d2303850348c0e040d23037d0348c0de40d2302310348c09940d2300090348c0ec40d2305290348c191c0d23006b0348c197c095504718105811c60fd2047181c5811c60c660471830a811c60722047181c6811c60476047182e6811c60cf60471815c811c606fe04718079811c6030e047181c1811c6070e04718348811c6040a04718062811c6007e04718302811c6098a047182fc811c608e2087b807b816ea0d2305cd0348c0dfc0d2303830348c0e1c0d2307e90348c0ae40d2301870348c0e2c0d2306330348c119c0d2303890348c0e140d2303810348c0ee40d2303770348c09ac0d23042d0348c0e440d23030b0348c18540d2303930348c1eb40d23061f0348c1e940d23064d0348c13dc0d2303a30348c1a4410f7055b043dc186c0569087181c7821c606720871841b821c610d2087180e4821c6029608718105821c606060871817f821c605f6087183f4821c6071608718319821c608ce087181c4821c6070a087181c0821c606fa0871830a821c60726087181c8821c6071a08718117821c60dae08718130821c60c8a0871812f821c606ee087181ca821c601e6087180c3821c606f6087181bf821c60706087181c3821c607f608718438821ee0772087b83dd821ee0186087b843b821ee076e087b8344821ee10f2087b8102821ee005e087b8417821ee0802087b832d821ee05aa087b8253821ee0d06087b804a821ee0dc2087b82d68189a0cb7020b032dc1ccc0cb7065b043dc01ac09550879830a821e6071608798319821e608ce087981c4821e6070a087981c0821e606fa087981bc821e60f1e087980c3821e603f608798181821e6072208798185821e60452087981c9821e60ed2087983d5821e60eea08798326821e604b60879812c821e6029205628344c0e340d1303910344c030c0d13020b0344c0bfc0d1302fb0344c0e4c0d1301070344c0b9c0d13065f0344c1a2410f30013043cc19cc10f3006b032d421c60c2a0871836b821c606ee087181bd821c606fe087181c1821c6070e087181fd821c6071e0871819c821c6106e08718434821c60392087180a5821c60fd20871812f821c6030e08718117821c601e6087181c5821c604c2087181ca821c60c8a08718105821c603f608718181821c605fe0871817d821c60c6608718233821c60712087181c2821c60702087181be821c6072208718185821c6071a087183b2821c60ff2087181db821c6027a08718259821c610e208798102821e6018a08798439821e60a5a08798041821e600fa08798042821e60dc2087982d68189a10e703910439c0e3410e700c50439c0c0c10e702ff0439c0e4c10e700bd0439c02fc10e705450439c05dc10e701790439c05ec10e7049d0439c16b40cc9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x17100f4c12f403d305ad00f4c17a403d306ad00f4c165c03d3044900f4c128407a101b38004806ce05c601b38172806ce05c201b38181806ce05ba01b381c9806ce067601b38216806ce0fd201b381c5806ce0c6601b38233806ce071201b381c2806ce070201b381be806ce06f201b38114806ce0c2a01b381c8806ce071e01b381c6806ce037a01b38245806ce0f4a01b383bd806ce04f201b381bb806ce050a01b381d9806ce06f601b381b9806ce06fe01b381cf806ce070601b38340806ce070e01b38289806ce0c3601b38026806ce0cb2062280bfc0bec02ff02ff00bfc0c0c02ff02e100bfc0b8c02ff00ad00bfc061c02ff02e500bfc082c02ff01fb00bfc0b7402ff039300bfc21a402ff) (ReplayFast.packedGroup 2 0x3d300f300f4c002403d3018700f4c0b9403d301fb00f4c0c0c03d302ff00f4c0b7403d302fb00f4c0e4c03d3033b00f4c0e4403d3030b00f4c08a403d3038d00f4c069c03d3019d00f4c13ec03d3050100f4c07d403d3021b00f4c141c03d3004d00f4c01ac03d3))))
def a1 : List (Nat × Nat) := [(86,0x1c407f027012409003e81d00e206101c00c00520240100070032004), (191,0x1c407f03e41e40af04902400fa0710308100060029010006402a010), (217,0x1c407f03c81820b805782b413a09204001f40c205002000c005202000f006402a011), (244,0x1c4060827c13a07d0388184060029010006402a011), (568,0x3880fe07903c01c00c105c02b812809204801f40e806102a010005c0290100070032004), (813,0x55404801c40c203801800a404c024010004401c00a), (836,0x5540e201f40c205001800bc052026010007402a011), (840,0x3880fe07903c01c00c105c02b813009204801f40800300148080032015), (1080,0x3880fe07c83c81e009804901f40800300148080030015), (1081,0x1d00dda5540e201f40e206101800b4056029010007c02a011), (1084,0xe203f81e40c105682600fc07d038818406002f00f0070030015), (1085,0x1c407f03c81820ad04e825012007e03e81d00e206101800bc03c010), (1086,0xe806ed2aa07100fa07103500c005a0290138054022008), (1087,0x3811abc38812904001f40e80610148080032011)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x14b83238052e015a014b80e48052e0462014b80798052e00d6014b81338052e0fc2014b80c38052e05c6014b80fd8052e05fe014b84348052e106e014b81c78052e0672014b81c88052e0cbe014b81698052e076e014b80e18052e029603278270817c205a700f30169c04f405a705470169c01f405a704ab0169c143c05a7001503754052e0c2a014b83f08052e0726014b819d8052e0fd2014b81c58052e0c66014b82338052e0712014b81c78052e0672014b81148052e08f6014b81078052e0386014b81988052e0ebe014b84028052e066e014b80058052e01fa014b81a58052e0e02014b82898052e04de014b808f819b2012f00ad004bc01ac012f01c9004bc21a4012f07e9004bc0e2c012f0633004bc119c012f0389004bc0e14012f0381004bc0df4012f0379004bc0e3c012f0339004bc0e44012f030b004bc08a4012f0615004bc0e4c012f038d004bc08bc012f06d7004bc1914012f0253004bc097c012f00f3004bc0ddc012f0187004bc0dec012f037f004bc052c012f00970169c095c05a701bf0169c1e2405a708230169c1d6405a705f10169c096c05a702550169c1eac05a700310169c045c05a700c50169c144c05a7005b0169c01f405a701710169c126c0a410097830a8025e0fd2009781c58025e0c66009782338025e0712009781c28025e0702009781be8025e06f2009781178025e0296009783c78025e01e6009780fd8025e05fe009781c88025e071a009780618025e064e009780178025e05a60097812a8025e027a009780398025e0a8e0097803e8025e012e0399831c80e66087e0399822380e66002a04448169c00bc05a7038d0169c0e4405a700c30169c0e4c05a7033b0169c10b405a7038f0169c0ce405a706150169c11ec05a707490169c070c05a703310169c07cc05a701db0169c1d2c05a703370169c144c05a701ed0169c1a0c05a705810169c0b4c073302d501cc40c9e0c2a032781c580c9e0c660327823380c9e0712032781c280c9e0702032781be80c9e06f2032783c780c9e030e032780fd80c9e06060327817f80c9e0726032781c880c9e0ed2032783d580c9e10f20327832680c9e04aa0327812c80c9e027a032782a380c9e02f6058280a5c1854029706d700a5c0ddc0297037b00a5c0dfc0297038300a5c0e1c029701fb00a5c0bfc0297039300a5c0cec029707e900a5c0e2c0297063300a5c119c0297038900a5c0e140297038100a5c0df40297083700a5c0e3c0297033900a5c0e440297030b00a5c08a40297047b00a5c1ca40297072300a5c0964029703b700a5c070c0297033100a5c20140297033700a5c0d2c0e0d00ad8035802b6039200ad8434802b6085a00ad83f4802b6071600ad8319802b6106e00ad81c7802b6067200ad81c8802b6061600ad8114802b60c2a00ad81c9802b6071a00ad8166802b60c9600ad81d6802b604ba00ad8435802b6048600ad814e802b607f600ad8170802b605c600ad81c3802b6070600ad81bf802b606f600ad81bb802b6015a014b81088052e0ade014b80df8052e0f12014b80d78052e0f22014b81158052e0f4a014b81648052e0eae014b80628052e098a014b80728052e0a26014b802d8052e00fa014b80b88052e093605ae8056c1fa4015b038b0056c18cc015b08370056c0eb4015b03fb0056c0e1c015b03830056c0dfc015b037b0056c0b8c015b02e10056c1854015b064b0056c07ec015b02ff0056c0e4c015b08690056c0cec015b042d0056c0e3c015b03390056c0e44015b038d0056c0adc015b00c30056c197c015b00ad00a5c10a40297022b00a5c0504029701db00a5c070c0297040300a5c20cc0297054700a5c020c0d3100ad81c6802b6072200ad815b802b6018600ad81c5802b60c6600ad81d6802b607f600ad81c3802b6070600ad81bf802b606f600ad81bb802b6072600ad819d802b6085a00ad81c7802b6067200ad830a802b608f600ad8143802b60f5a00ad83d2802b60afe00ad8326802b60ea600ad80e1802b6045600ad8161802b6059200ad8201802b601d600ad80a48101200d701c90035c0c0c00d702ff0035c0b7400d702fb0035c21a400d707e90035c0e2c00d708370035c0e3c00d703390035c185400d703910035c0e3400d7020b0035c052c00d708710035c0b8400d702e30035c1a4400d7006b0056c0914015b02750056c0a4c015b02cf0056c0e74015b00090056c1a5c015b03fb0056c0e1c015b03830056c0dfc015b037b0056c0ddc015b03af0056c0dcc015b039f0056c02b4064f00c50193c00fc064f07370193c1314064f017f0193c06cc064f02ad0193c0054064f04450193c018c064f08210193c198c064f006d0193c18240b8901b38108806ce037a079880bfc081402ff00e300bfc11dc02ff005b0289402b6071600ad8167802b6073a00ad834b802b607f600ad81c3802b6070600ad81bf802b606f600ad81bb802b604ea00ad8108802b6072600ad819d802b6085a00ad81c8802b6061600ad830a802b6051200ad83d6802b60f4a00ad82bf802b60cce00ad83c9802b6045600ad8162802b6027e00ad82c1802b602f607948035c0b8c00d702e50035c0b8400d703030035c0bfc00d702dd0035c0bec00d708690035c1fa400d7038b0035c0e3c00d703390035c185400d703910035c0e3400d701870035c02b400d7017f0035c002400d700f30035c06cc00d700c50035c00fc00d705f90035c07a400d706a50035c0dcc00d7039f0035c131400d705130035c016c00d7006b0193c118c064f08210222407a601ee01e9808a807a60cd2053480d9c07a4036700f300d9c00240367018700d9c0c0c036702ff00d9c0b74036702fb00d9c1fa40367038b00d9c18cc0367046700d9c0e240367038500d9c0e040367037d00d9c0de40367061500d9c0e44036701b30193c187c064f02790193c0a2c064f027d0193c0ddc064f03b30193c0e54064f04b30193c0dec064f03730193c0dfc064f039f0193c0e0c064f03870193c0fec064f087f0193c21f40a51) (ReplayFast.packedGroup 3 0x327830280c9e06960327838080c9e0ab6023e80a5c02b40297018700a5c025c029702e300a5c0b94029702e100a5c01ac029701c900a5c21a4029707e900a5c0e2c0297063300a5c119c0297038900a5c0e140297038100a5c0df40297037900a5c20dc0297038f00a5c0ce40297061500a5c08c40297026500a5c1f840297026700a5c03cc029703b100a5c0ddc0297064700a5c0dec0297037f00a5c0e0c0297038700a5c052c064f03b90193c06fc064f07890193c17c4064f02710193c1384064f06810193c186c064f07550193c10d404d9014b804b8052e05c2014b83f48052e0716014b83198052e08ce014b81c48052e070a014b81c08052e06fa014b81bc8052e0c2a014b81328052e0762))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x32781c980c9e0676032783f480c9e07160327831980c9e106e032781c780c9e0672032781c880c9e06160327823d80c9e03860327819880c9e10f60327840280c9e066e) (ReplayFast.packedGroup 0 0x327830a80c9e0f9e032781bb80c9e06f6032781bf80c9e0706032781c380c9e030e))))
def a2 : List (Nat × Nat) := [(53,0x1c407f03e41e40f004c02480fa04001800a4040015), (75,0x1c407f03e41e40f004c02480fa0400180080030015), (86,0x1c407f03e41e40f004c02480fa06002000c0040015), (165,0x3880fe07c83c81e009c04c02480fa07102000c0040015), (191,0xc204f01f00c004001f00b004401c008), (217,0x6ae0e203c81820af056827412404e), (244,0x71010006102b8140060029010007c032008), (361,0xaa809003e81c40c203b01800bc05a024010006402200e), (403,0x7101fc0f9079030415a0a904e825012007d03a01c40c205401800bc040010)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15f83758057e0106064880a5c09d4029701fb00a5c0c0c029702ff00a5c0e4c0297033b00a5c0e440297030b00a5c18540297028900a5c1eb40297057f00a5c19340297022b00a5c0b140297058300a5c05ec0919004b804b8012e05c6004b81728012e015a004b80358012e0392004b816e8012e10d2004b83f48012e0716004b83198012e08ce004b841b8012e071e004b819c8012e0c2a004b81c88012e071a004b80c38012e0296004b81938012e01e6004b80af8012e009601dd80ee80a3e05a6028f806280a3e007e028f82fc80a3e0732028f801880a3e098a028f833e80a3e0f12028f8147818c20733038d01ccc00fc0733039101ccc03140733038f01ccc0ce4073302ed01ccc0e1c0733038301ccc0dfc0733037b01ccc1744073301bf01ccc1e24073301af01ccc173c0733075700bf40bb60c0a02ed82dd80bb6098e02ed807b80bb6024a05348169c03cc05a701870169c1fa405a7038b0169c18cc05a704670169c0e2405a703850169c0e0405a7037d0169c0de405a702290169c185405a703910169c0e3405a702790169c09ec05a7027d0169c187c05a703b30169c1e2405a7013d0169c0ddc05a703730169c0a1405a7037b0169c0e7c05a706810169c0dfc05a703830169c1d6405a703870169c144c05a7061b0169c013405a7068d02e140776030e01dd81818077605fe01dd821680776072201dd8185807760c2a01dd80d380776091601dd833380776037e01dd814c80776052a01dd82c180776027601dd80bd81aba009702e30025c0e4c0097033b0025c10b4009707e90025c08a4009706150025c0e440097038f0025c0e34009701bd0025c208c0097048b0025c1dec0097067d0025c09ec0097029b0025c1314009700c50025c00fc0097017f0025c045c009704770025c012c03bb0125029a4057e015a015f80e48057e00d6015f804b8057e0296015f81938057e01e6015f80c38057e05c6015f81728057e05c2015f80fd8057e0606015f817f8057e05ba015f817d8057e10d2015f83f48057e0716015f841b8057e0c2a015f81c88057e071a015f81cc8057e02be01dd810280776018a01dd801f807760bf201dd80ee80b4e005e02d3816980bb6073e02ed81b980bb60d4a02ed807b80bb6022a02ed826380bb6024a05348169c00bc05a703910169c03cc05a701870169c0e3405a700c50169c00fc05a705f90169c1fa405a7038b0169c18cc05a703930169c0e3c05a702d30176c1a0c05db05d30176c12ac05db043f0176c1ad405db037b0176c002c05db01f50176c0a9c05db037f0176c0a9405db06e30176c0e0c05db06430176c0e9c05db03a501c340776071a01dd801f80776040a01dd81c5807760c6601dd830a80776072201dd82e6807760cf601dd81bf80776098a01dd81c180776070e01dd8302807760b7601dd82638077601ee01dd8092814d202bf00f300afc061c02bf07e900afc0e2c02bf063300afc119c02bf038900afc0e1402bf038100afc0df402bf037900afc0e4402bf030b00afc08a402bf061500afc10ac02bf039300afc0e3402bf040300afc030c02bf040900afc04f402bf054700afc01fc02bf015f00eec04a403bb00b700eec05ec03bb036700eec112403bb054500eec160c03bb042100eec089c03bb021b00eec10a403bb039f00eec19e403bb037300eec1a9403bb021500eec03dc03bb004300eec12f403bb053500eec002c03bb021d00eec0c5c03bb064100eec02c403bb064300eec0bb403bb034100eec18c403bb03b300eec07740db50429832f80b4a081301870204c0e2c081306330204c119c081303890204c0e14081303810204c0df4081303910204c0c2c081302290204c1854081303930204c174c081303b70204c09f40813037b0204c1eb4081307810204c0dfc0813064d0204c0aa4081303830204c0e8c0813014902b14100e030e040383f48100e0716040383198100e0722040381858100e0c2a040381c98100e0b9a0403813f8100e06fe040380d38100e0f02040381c18100e0c9a0403815a8100e070e040381598100e0c36055a81ccc02b4073301c901ccc01ac0733009701ccc052c0733032701ccc03cc0733018701ccc0b8c073302e501ccc07ec0733086901ccc1fa40733038b01ccc18cc0733083701ccc18540733039301ccc0e440733038f01ccc0e340733019501ccc17440733067d01ccc0a5c073303990201c0dec0807065f0201c030c080706830201c0dfc080704ab0201c0e0c080706990201c012c080703870201c049408070605029a4065607260195819d80656085a019581c78065606720195830a8065608f6019583a4806560386019581988065603b6019583a580656100a0195819b806560812019581a58065603da019581a3806560b02019580dc8065609c6019580ca810ca0733018701ccc07ec0733030301ccc0e440733030b01ccc08a40733061501ccc0e4c0733027b01ccc0a5c073301a701ccc1dd40733064d01ccc0a6c0733029901ccc05240ac5032780c380c9e05ca0327843480c9e085a032783f480c9e07160327831980c9e071e0327819c80c9e07220327818580c9e04520327830a80c9e0726032781c680c9e0f66032783e780c9e046e032781b980c9e06ee032781bd80c9e06fe032781c180c9e070e0327819380e66037e039983c480e6610460399824580e6604820399811c80e6604660399807080e660c360399806280e66007e039982fc80e660d4a0399807b80e660a6a0399809280e660252039980c180e66093605568193c1854064f07cf0193c0ddc064f037b0193c0dfc064f03830193c0e1c064f02dd0193c1fa4064f038b0193c18cc064f04670193c0e24064f03850193c0e04064f037d0193c0de4064f02350193c0ec4064f03750193c0e84064f02470193c0e54064f01870193c0b94064f01fb0193c0c0c064f02ff0193c20dc064f03910193c0ee4064f032701ccc08e40733013d01ccc01cc0733054701ccc214c0733015f01ccc1f1c0733036701ccc1e040481) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2e10025c0b8c0097004b00a5c09140297027500a5c0a7c0297029300a5c0b3c0297039d00a5c06540297069700a5c0fec0297038700a5c0e0c0297037f00a5c0dec0297037700a5c0ebc0297037300a5c0e7c0297014b00afc06fc02bf078900afc06bc02bf07a500afc0b2c02bf075700afc031402bf003f00afc131402fd014b816e8052e0fd2014b81498052e0c2a014b81fd8052e070e014b81c18052e06fe014b81bd8052e06ee014b81d78052e06e6014b81cf8052e055a014b81718052e05ca014b81708052e05fe014b81c88052e0616014b81c68052e0572014b83da8052e0186014b832f8052e0296015f81028057e007e015f842d8057e0bae015f807b8057e022a015f81f98057e098e) (ReplayFast.packedGroup 2 0x1ae0c2a006b81c8801ae071a006b8325801ae0486006b814e801ae056e006b8155801ae018606608025c0724009701fb0025c0b74009708690025c10b4009707e90025c0e2c0097038f0025c0ce4009706150025c0e440097038d0025c01ac009700ad0025c025c0097))))
def a3 : List (Nat × Nat) := [(37,0xe203f81f20f2078026012407d02000c0040015), (53,0x7101fc0e005702b015009204801f80c0030), (202,0xe203e41e40c105682a413a09804a0248120040), (361,0x1c407f03e41e40c105782b013c09203e81c40c205401800a004001e00c8048022004), (374,0x1c08d5e0e004f02000c205a02a014007602000f806402c00e), (460,0x7020e203e41e40e006082bc13c09204001840b405402800c005002000f806402200e)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x38b0025c0c2c009703930025c071c0097060d0025c17c40097024f0025c06ac009701070025c0944009705870025c01bc009700910025c05d4009705ff0025c1fac009704ad0025c0834009700bf0025c1efc009704ed0025c0bf4009702230025c1a4c101d003781c9800de10d20037819d800de085a003783f4800de07160037841b800de071e0037819c800de0452003781c8800de071a003780e4800de009600378109800de0be2003780ed800de03e2003780a5800de006e02e581d280b9605c202e5817280f5605c603d581ea80fce014603f381f98100e059e040381ce8100e059a0403813a8100e053e040381568100e0d2e040380d38100e0f12040380d78100e07f6040381448100e0596040381c38100e018a0403801f8100e01c60403808b8100e0062040383ab81a1207e707e901f9c028c07e7038f01f9c0ce407e7042d01f9c0e4c07e7033b01f9c0dac07e7038b01f9c18cc07e7046701f9c0e2407e7038501f9c0e0407e7037d01f9c20dc07e7022901f9c185407e7039101f9c0e3407e7003d01f9c1cb407e700a701f9c0dfc07e702ab01f9c0edc07e7026901f9c0a5407e7038301f9c1eb407e701a701f9c1e2407e7038701f9c031407e7003f01f9c0aa407e705f901f9c00c405d900a380548028e014602ac81eac10b407ab039301eac0cec07ab036b01eac1fa407ab038b01eac18cc07ab046701eac0e2407ab038501eac0e0407ab037d01eac08a407ab061501eac0e4407ab038d01eac208c07ab001101eac0a7c07ab029d01eac0ed407ab067d01eac099c07ab00f301eac1cb407ab07ad01eac131407ab01a701eac0dfc07ab00c501eac00fc07ab038301eac17e407ab02ed01c3400460426001181c980046067600118216800460fd2001181c5800460c2a001181c880046071e001181c68004601520011800880f56059e03d581ce80f56059a03d5813a80f560d2e03d580d380f560ef603d5814480f56059603d5806280f56007e03d5807180f56022e03d5821c80f560bf203d5807b8175a074b038b01d2c18cc074b046701d2c0e24074b038501d2c0e04074b037d01d2c1854074b06d701d2c097c074b00a901d2c029c074b03b501d2c208c076d003781c7800de067200378216800de07260037819d800de06d600378109800de06060037816e800de0fd2003781c5800de0c6600378233800de0712003781c2800de0702003781be800de06f20037841b800de072200378185800de0c2a003781c6800de0f66003783e7800de0f8a0037811a800de048600378122800de06e6003781bb800de05c200378172800de05c6003781d8800de06f6003783e1800de06ea003781bf800de034e003781d0800de070600378119800de070e00378062800de007e00378302800de0ab60037811f800de074a0037811c800de014a00378430800de046e0037842d800de0f1200378352800de04820037807b800de01c20037829a800de05da00378090800de006e07d881d2c1fa4074b023301d2c090c074b038b01d2c18cc074b061501d2c1f3c074b037701d2c0dec074b037f01d2c0e0c074b038701d2c1814074b038d01d2c00fc074b039301d2c0cec074b042d01d2c08a4074b039101d2c0e3c074b01b701d2c1dec074b019701d2c1354074b043301d2c0904074b022301d2c0ccc074b00e101d2c1a34074b03d501764052e10d2014b81c98052e0676014b81c78052e0672014b82168052e0096014b81098052e03b6014b80f88052e0392014b80fd8052e0606014b841b8052e0fd2014b80a580e96051e03a5817080e9605ca03a5817180e96064e03a581d280fce074e03f380ca8026607e60099805080266013202ac81f9c0ae407e700a7015140e9e053e03a7805080a5a074b07e901d2c02b4074b009d023840c9e04ea03278050809aa051f025f0147c028404ad014b81c98052e0676014b81c78052e0672014b82168052e0426014b80ed8052e03e2014b80fd8052e0716014b83198052e08ce014b81c48052e070a014b81c08052e06fa014b81bc8052e0c2a014b83e28052e048a014b811d8052e05c2014b804d8052e013e014b83e18052e0472014b80ca808da015b02cd0056c090c015b00a1015b4012e0392004b81c98012e10d2004b819d8012e085a004b83f48012e0716004b83198012e106e004b81c78012e0672004b830a8012e0722004b8025802b60b8e00ad83e9802b603e200ad81fb802b603b600ad80e5802b600d600ad804b802b605c200ad80568052e0296028f80d380a3e051e032782e880c9e052a0327815080c9e0cfa0327814b80c9e04f6032781bd80c9e00e6032781ca80c9e06fe0327842980c9e070e03828147c0b94051f02ff0147c0b74051f02fb0147c1fa4051f038b0147c18cc051f04670147c0e24051f03850147c0e04051f037d0147c0de4051f06150147c0e34051f00090147c0a3c064f039f0193c19ec064f03730193c0184064f05290193c01b4064f00710193c12f4064f06a50193c1764064f027901d940a3e05ba028f83f480a3e0716028f831980a3e0722028f81c680a3e02be028f806280a3e03ba028f833080a3e0e42028f815d80a3e06fe028f81ca80a3e0706028f842480e1a03bb05d300eec132c03bb037b00eec0e1c03bb038301bf4057e0722015f81c68057e04fe015f813e8057e0186066080a5c0e2c0297063300a5c119c0297038900a5c0e140297038100a5c0df40297037900a5c18540297039100a5c0e340297026500a5c099c0297026b00a5c21b4029703b100a5c030c029706470330402b605c200ad816e802b60fd200ad81c5802b60c6600ad8233802b6071200ad81c2802b6070200ad81be802b606f200ad830a802b60f9e00ad811a802b6048e00ad83e1802b6046e00ad811c802b606ee00ad81d8802b6072a00ad80d3802b606f600ad81ba802b6046600ad81bf802b6074200ad8424802b6070e0382804bc1854012f0391004bc0e34012f022f004bc1914012f0253004bc095c012f0255004bc030c0cc1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4b84348012e071e004b819c8012e0aee004b801b8012e085a004b83f48012e0716004b83198012e08ce004b81c48012e070a004b81c08012e06fa004b81bc8012e044a004b830a8012e0726004b81ad8012e0dae004b81308012e0c8a004b812f8012e04ae004b81bb8012e072a004b81bd8012e06fe004b81c18012e070e004b81fd8012e009602e5812a80b96029602e5812980b960b2a02e580d580b9604a202e580e480b960af2078e80e4c0e440393007300e4c0c2c0393004f00e4c2164039303df02414052e071a014b8183821da009706150025c1b5c009703770025c0dec0097037f0025c0e0c009703870025c0e34009703910025c1fa4009702570025c030c009705770025c08ac0097) (ReplayFast.packedGroup 2 0x6b7038d01adc018406b7020b01adc154406b7004301adc016406b70549041c40bf6071a02fd803080bf6072202fd806180bf6041602fd818480bf6061602fd80b580bf60d3a02fd840180bf607c202fd802c80bf600de02fd803b80bf600f202fd84008189a05cb02b70172c109c050d))))
def a4 : List (Nat × Nat) := [(8,0x7101fc0f207803801820af056828412408003e81500620290100070032011), (27,0x3880fe07c83c813009203e8100040015), (37,0x3880fe07c83c81e00ae04c024812207d02000c0040018), (75,0x7101fc0ae05602a013009204801f8060018), (76,0x3f81e00ae05601f8062011), (81,0x3f81e00ac03f00c4052011), (86,0x7f03c01c00ae04801f80c0031), (165,0x74037687100fa07101800bc05a029), (175,0x15503880fe05702b013c07e01800a403c011), (228,0x2aa071015807d03080c005e02d010007c03a014), (238,0x7101fc0e005702b013009203f018406002c014808003e012), (327,0x7f03c015c09803f00c4030011), (370,0x3880fe07002b813c08003f01c40c0030), (382,0x3b51abcaa81c404001f40e407102d80c005e029010007403200f), (403,0x7f03c015c09c03f00c4038011), (429,0xe8070235795503880ae056827013008003881840b805701e00c005e0290100074032014), (466,0x7101fc0fc07802e015e09803f00c4030011), (467,0x7f03c015c0a803f00c4050011)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x35b82e180d6e073e035b82dd80d6e0b72035b802080d6e0092035b819180d6e0b56035b842880d6e02ea035b82a48111206330107018cc185406330391018cc0c6406b7038701adc0e0c06b7037f01adc0dec06b7037701adc174c06b7061f01adc167406b7008102c340c66071a031981c880c6601860319818480c660fd2031981c580c660c66031981fd80c660c6a0319841e80c66072a0319843b809f2038f07e900e3c0e34038f030900e3c064c038f010700e3c10b4038f038b00e3c18cc038f039300e3c0e44038f01ab00e3c1654038f01c7018cc030c0633031901adc0a5406b705d101adc01cc06b7037b01adc200c06b7037f01adc0e0c06b7038701adc0b4406b7035901adc154406b705fd01adc16ec06b705b901adc07f406b703d501adc132406b700e1014d40d66027a0359810180d6607220359818580d660452035981c980d6600b20359803f80d6602e6035982478151a0633038d018cc0e44063300c3018cc041c06330309018cc1fa40633038b018cc0c2c06330061018cc0c6406b3038701acc0e0c06b3037f01acc0dec06b307b501acc174c06b3080301acc167406b3045501acc102c06b3007f01acc04a406b3017b01acc04c406b3013301acc053c06b3014501acc154406b306a101acc12840c510319808380c66071a0319818480c66085a031983f480c6607160319831980c6608ce031981c480c66070a031981c080c6606fa0319830a80c6605a2031981fd80c660c7e0319831b80c660c6a031981ca80c6610ee031981db80c66075e031981b980c66073e0319817e80c6603be031982a880c660bfa031982dd80c660b72031980fe80c6607aa0319826480c6601c202a880efc0e3403bf039100efc030c03bf020300efc0c2c03bf022900efc0e4c03bf005900efc01b403bf008f00efc05cc03bf048f00efc16b403bf04a503f54071e0fd201c781c58071e0c6601c7830a8071e0b9a01c7815d8071e0cf601c7814b8071e054601c781bf8071e072a01c784228071e070e038280c9c10b40327039300c9c0e440327038d00c9c0adc032702ab00c9c0b940327013d00c9c06ac0327059500c9c0a740327045500c9c181c0327013100c9c04cc0327014503644022600960089843480226071e0089819c802260aee0089801b802260fd2008981c580226106e008981c880226071a008980e3802260c1a008982f8802260356008980448064e059e019381ce8064e059a0193815c8064e04ea019381448064e0d2e019380618064e020e0193801f8064e0b0e0193825b8064e00b20193802f8064e0aa2019382fa8175a011301c70044c08ac011303930044c0cec011307e90044c0e2c011306330044c20dc011302250044c0e440113030b0044c18540113038f0044c0e34011302e50044c02240327019300efc0d6403bf07e100efc117403bf026300efc099c03bf00c300efc0ddc03bf003f00efc0cc403bf037b00efc201403bf037f00efc201c03bf038300efc09bc03bf038700efc041403bf013b00efc039c03bf06fd00efc17e403bf085d00efc1a9403bf017304094064e0fd20193841b8064e05ca019381c68064e0612019381c58064e0c66019381c78064e0672019381c88064e06160193830a8064e020e0193808c8064e0186019380c98077e007e01df80278077e0b0e01df825b8077e107a01df82b28077e00b201df802f8077e070e01df80fb8077e007601df81b78077e0a1a01df82fa8077e070601df82e78077e0da201df80f98077e06fe01df80ef80c6606f60319827480c660ba20319822f80c660362057c80c9c041c032707e900c9c0e2c0327063300c9c119c0327038900c9c0e140327038100c9c0df40327037900c9c0e440327030b00c9c18540327038f00c9c09240327061f00c9c09ec0327027900c9c0a2c032703b300c9c0ddc0327033100c9c0e540327037300c9c0dec0327080500c9c0e7c0327037f00c9c201c0327038300c9c0a0c0327038700c9c1f8c0327013b00c9c039c0327015b00c9c05d40327051900c9c17fc0327014703f5404660fd2011981c5804660c66011981c880466071a011982e68046604fe011981bf80466018a0119841e80466070e03828044c1fa4011308370044c08ac011302e50044c071c011303930044c0cec0113038b0044c18cc011304670044c0e24011303850044c0e040113037d0044c0de4011302250044c185401130089008cc0d6402330265008cc1f8402330263008cc0ec402330377008cc191c0233037b008cc20fc0233037f008cc0e1c070500898105802260fd20089841b8022605ca008981c6802260612008981c5802260c66008981c88022606160089821580226020e008980c980226018a0089801f80226009e008982c380226096e0089841e802260aca0089802c8022600be0089803780226016a008980ad8022602ea008981c380226089e008982a8802260aae008982fa802260bfe008982508022607060089808c802260bae008981ca8022606fe008982e6802260f7a008983f7802260b46008980588022601120319831480c660632051a80c9c1fa40327083700c9c0b940327010700c9c0e340327030900c9c0e2c0327063300c9c119c0327038900c9c0e140327038100c9c0df40327037900c9c0e440327030b00c9c08a40327061500c9c0e4c0327024900c9c09fc0327061f00c9c09e40327028b00c9c0ecc032700c300c9c0ddc0327039500c9c0dcc0327037b00c9c0e7c0327037f00c9c0e0c0327038700c9c0fec0327035b00c9c0bf4032705bb00c9c0c8c0327065500c9c1294032703d500c9c03b4032700e700c9c0e5c0327028300c9c1c2c0327019301cdc16640737034701cdc0e6c0753021f01d4c0ea407e707af03f540f56020e03d581c880f56061603d581c980f560d4e03d5821b80f56024603d580608142a05fb03fb017ec0e3405fb0061017ec0e4405fb00c3017ec082c05fb0309017ec0c2c05fb016b017ec1a7405fb02fd01eac0f8407ab009101eac121c0a6d) (ReplayFast.packedGroup 3 0x1c7018cc0464063300c3018cc0c6406b7035b01b7c0e1c06df038301b7c0dfc06df037b01b7c1ed406df037701b7c174c06df080301b7c187c06df035901b7c00fc06df004f01b7c161c06df04b701b7c216406df055101b7c0dbc0737050d01cdc0f7c0737008101cdc02440737017501cdc00e40737069f01cdc15040737040f01cdc16a40737062101cdc12840795035b81c680d6e0722035b806180d6e020e035b818480d6e0fd2035b81c580d6e0c66035b823380d6e0712035b81c280d6e0702035b81be80d6e06f2035b818580d6e0c2a035b821580d6e05a2035b831f80d6e0c6e035b841e80d6e04fa035b81d980d6e027a035b803980d6e06b2035b81b980d6e1006035b82a880d6e0bfa))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x319815180c6606ee031981bf80c660fbe031982bc80c66072a0319809e80c660c3e031981c180c660ba20319806280c66007e031981c380c6605e20319842a80c66109a0319842580c660a5a0319820f80c6600020319803a81112038f07e900e3c0e34038f030900e3c064c038f01f900e3c0e2c038f039100e3c0c2c038f061500e3c041c038f) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x319821680c660fd2031981c580c660c660319823380c660712031981c280c660702031981c880c6606160319830a80c660772031982e680c6604d60319815d80c660cf6) (ReplayFast.packedGroup 0 0x31981c680c660612))))))
def a5 : List (Nat × Nat) := [(68,0x3880fe07c83c81e00ae056826012409103e8100060020), (140,0x7101fc0e005702780fa061017008003a019), (201,0xe203f81e40e006082b815809104001f80fa0710300100070030), (227,0x7101fc0f2070030415c0ac04c024812208003e81c40800300100074032014), (239,0xed4740357871023208003e81c40b803001780a404001d), (382,0x3b51d00d5e5540e202000fa072038816c06002f014808003a019), (396,0xe203f81e40e006082b815809804902440fa071030810006002e0100070032014), (428,0x38811904001f40e205c01780b404001d), (490,0x7101c008003e81840aa0500100074032014)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x39b804780e6e0242039b80b980e6e0d7e039b82d180e6e094a06ca8034c012c00d308690034c1fa400d3038b0034c18cc00d304670034c0e2400d303850034c0e0400d3037d0034c0de400d308370034c0e4400d3030b0034c185400d3038d0034c08bc00d306d70034c098400d306450034c097400d3025f0034c095c00d303770034c0e5400d300f30034c061c00d300c30034c0dec00d3037f0034c0e0c00d303870034c0fec00d3006901cdc09540737013d01cdc01cc0737035b01cdc1e3c0737035f01cdc096c0737078101cdc09440737002f01cdc10140737048701cdc10740737075101cdc020c0737017b01cdc05ac073705ab01b740d7e0066035f80a48101206b7018701adc0e4406b7030b01adc0e4c06b7010701adc1c8c06b7030101adc1cec06b700c10301401a60fd20069812f801a60c2a00698322801a6009600698117801a6006e006981c9801a610d20069819d801a6071600698319801a608ce006981c4801a6070a006981c0801a606fa006981bc801a6106e006981c7801a6067200698114801a606b6006983c7801a600d2035f812980d7e0662035f80ca80d7e0386035f840280d7e065e035f82f880d7e0e96035f80d280d7e069a035f826680d7e0866035f80d880d7e08b2035f81ee80d7e037204d68034c185400d306d70034c0ddc00d3037b0034c0dfc00d303830034c0e1c00d303fb0034c0e3400d303910034c1fa400d302570034c030c00d3025d0034c061c00d300f30034c0e2c00d302610034c0e5400d306330034c0c2c00d3042b0034c0e3c00d3020b0034c0c1c00d3035f0034c094400d3002f0034c20bc00d306090034c0dbc00d301030034c0c8c00d3039b0034c11bc00d3008d0034c058400d300950034c0f0c00d3036d0034c1b8400d3006901d4c121c0a35039b80c380e6e0722039b818580e6e0726039b805f80e6e00ee039b829c80e6e0e66039b80b880db202fb038d00bec0e4402fb00c300bec0c2c02fb039300bec02f402fb00c100bec11bc02fb017d029c40dbe0722036f81c680dbe0c0a036f82dd80dbe008e04c681afc0e3406bf025701afc018406bf061501afc1b5c06bf037701afc0dec06bf037f01afc0e0c06bf038701afc0e4406bf00c301afc097406bf018701afc03cc06bf038b01afc1dd406bf077301afc096c06bf01f701afc052406bf062b01afc108c06bf016101afc1ac406bf013101af40d6e0c2a035b836b80d6e06ee035b81bd80d6e06fe035b81c180d6e070e035b83f480d6e0716035b813080d6e072a035b812b80d6e106e035b812e80d6e0c8a035b811780d6e0c66035b81c780d6e0672035b811480d6e0726035b839480d6e04b2035b804480d6e04a6035b819880d6e0386035b840280d6e07e2035b81ee80d6e0efa035b826680d6e036203d68044c041c011302030044c0ddc0113037b0044c0dfc011303830044c0e1c0113038d0044c0e44011300c30044c061c011300f30044c119c011303890044c0e14011303810044c0c2c011302290044c0e4c0113020b0044c0c1c011300610044c022406b7054f01adc071c06b705bb01adc0c8c06b7065501adc129c06b7073301adc1dbc06b7065f01adc19cc06b7065b01adc015c06b7017102474071e040601c781858071e02d601c782c28071e07da01c783b08071e00de01c78180814a20113038d0044c0c1c0113020b0044c0ddc0113037b0044c0dfc011303830044c0e1c011303fb0044c0e44011300c30044c048c011301270044c04ac011306bf03ff4012e006e004b84348012e085a004b83f48012e0716004b841b8012e071e004b819c8012e0c2a004b81c88012e071a004b82bb8012e0456004b8025802260612008980448071e038e035b812680d6e0526035b816780d6e073a035b816680d6e0572035b815680d6e0d2e035b806180d6e00e6035b81fd80d6e070e035b81c180d6e06fe035b81bd80d6e06ee035b81d780d6e06e6035b81cf80d6e06b6036f813a80dbe0fbe036f82bc80dbe0512036f814f80dbe0f7a036f801f80dbe0b82036f817880dbe083e036f822280dbe0906036f841080dbe012a046e81adc0e4406b707e901adc0ab406b7007301adc0e3406b700c301adc0c2406b7042d01adc0c2c06b7042b01adc0e4c06b7010701adc200c06b701c901adc0a2406b701ab01adc165406b7029f01adc0bc406b7031901adc175c06b7032301adc1f3406b703bb01adc03040a15031981c680c6607220319806180c660612031982a880c6601ee0319802180c660242031983f280c66062e053280e3c0e34038f030900e3c21a4038f038f00e3c0ce4038f057700e3c08ac038f003700e3c10b4038f083700e3c1fa4038f061500e3c064c038f01c7018cc0c6406b7035b01b7c02dc06df039b01b7c0dbc0753038701d4c0e0c0753037f01d4c0dec0753037701d4c17440753057903f040dbe0722036f83f480dbe085a036f81b780ea600e603a981c580ea60c6603a9823380ea6071203a981c280ea6070203a981be80ea606f203a9830a80ea60c7e03a9831a80ea6076203a981ca80ea610ae03a9833e80ea60af2064681cdc0e2c0737063301cdc119c0737038901cdc0e140737038101cdc0df40737037901cdc1b0c07370579013d40dbe0716036f831980dbe08ce036f81c480dbe070a036f81c080dbe06fa036f813480dbe0af205c8805bc0e34016f0391005bc030c016f0309005bc20dc016f030b005bc1854016f042b005bc0e3c016f0061005bc0dbc016f0387005bc0e0c016f037f005bc0dec016f0377005bc174c016f061f005bc0bc4016f059d005bc1154016f003f005bc01fc016f00b701cdc0f040737022101cdc19ac0161036f83f480dbe0716036f831980dbe07f6036f831b80dbe0c6a036f81ca80dbe10ee036f8265809f206b7042d01adc0e2c06b7061501adc0e4c06b707df01adc06ac06b7026901adc09dc06b707e101adc165406b7039501adc0ddc06b7026701adc0dec06b7014b01adc0dfc06b703fb01adc0e1c0705) (ReplayFast.packedGroup 3 0x39b837580e6e0212039b828680e6e008605d68005c0e34001703090005c0e440017000b01cdc03c4073701c701cdc015c0737004d01cdc1a74073706ed01cdc1a540bad01c782898071e0a0e01c7800c8197a01af0203006bc0e3401af0391006bc1fa401af02b7006bc030c01af038b006bc18cc01af03ad006bc0c2401af030b006bc08a401af0393006bc002401af0061006bc071c01af039b006bc0c8c01af06e7006bc042401af0655006bc05a401af00bf006bc030401af04ad006bc19bc01af050b006bc1b2401af0019006bc0bcc01af00d702c640e6e071a039b803080e6e0012039b81c880e6e0186039b818480e6e0fd2039b818580e6e0bae039b802180e6e0a1a039b802c80e6e00da))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x39b81c680e6e0722039b815b80e6e0186039b818480e6e0616039b815580e6e0f6a039b809e80e6e003a039b840180e6e09ca039b804080e6e00fe039b82f080e6e0a12) (ReplayFast.packedGroup 0 0x39b83f480e6e0716039b831980e6e075a039b81fd80e6e070e039b81c180e6e06fe))))
def a6 : List (Nat × Nat) := [(5,0x376155038807d038812406002f0100074032011), (37,0x1c407f03e41e40f0057026012409103e8100060020), (52,0x1c407f03e41e40f0057026012407d02000c0040018), (68,0x7403811744aa81c405702400fa07103080c005e0290100074028011), (91,0x3880fe07c83c815c0ac04f026012407d038818406002f0148080032014), (107,0x5540e203f81e40e005702000fa07103000c005202000e8064028011), (190,0x38808003e81d00b803001780a403600e), (227,0x554088014006002f0100074022008), (396,0x5540e202000c205c02b80f005e02d0100074032014), (429,0xaa81c403e81c40c2030016808003a011), (431,0x5702000fa071028013c07c03b01800bc05a011), (439,0x3811abc38811e07002780c205a02a008003e00e), (461,0x15503880fe07002b815807d038818006002000e8064028011)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x27f015ac00fc0bf101e982e6807a606fe01e981c1807a6070e01e98079807a6071601e98319807a60c2a01e983ba807a60ee601e9815a807a603ee01e9830d807a606da01e9808f80d5a01af0009006bc0e3401af0309006bc185401af0043006bc07a401af039b006bc09fc01af01f703b9401260016004980c38012600d20049802580126006e00498434801260fd2004981c5801260c6600498233801260712004981c2801260702004981be80126106e0049830a801260722004981c680126020e0049806b8012601860049802480bbe01e602ef81ea80bbe0dfa02ef80a880bbe03be02ef817e80bbe077e02ef81e080bbe062a02ef840180bbe073e02ef817780f0e00e603c381b980f0e076e03ae81e0c041c0783018701e0c1fa40783038b01e0c18cc0783039101e0c0c2c0783061501e0c16ec078306a501e0c0e1c0783037301e0c0e0c0783039f01e0c0dfc078302df01e0c092c078307b501e0c180c07830301039c40efe01e603bf81c680efe072203bf806180efe06b603bf82e980efe06f603bf81bf80efe070603bf81c380efe0b7603bf834e80efe100603bf802b80efe00ee03bf83758071a05fb038d017ec0c2405fb06fb017ec080c05fb0393017ec0cec05fb0467017ec0e3c05fb0339017ec08a405fb0615017ec0e4405fb01c3017ec0cc405fb05f1017ec138405fb0745017ec172c05fb0387017ec1ca405fb05bb017ec0e8c05fb0803017ec08340e2101df81c68077e072201df80618077e0fd201df81c58077e0c6601df830a8077e0ba201df833e8077e06f601df81bf8077e070601df81c38077e0b7601df834e8077e100601df802b8077e00ee01df83758071a02a3038d00a8c0e4402a300c300a8c080c02a3030900a8c0c2c02a3061500a8c082c02a3000900a8c018402a3077100a8c178c02a3076f00a8c010402a3039f00a8c0dcc02a306a500a8c1a7402a303ed00a8c01bc02a3030102944010606120041832f80106088a0041802080e6a0093038d0024c0e44009308370024c035c009300c30024c041c009302030024c061c009303090024c1fa40093038b0024c18cc009304670024c0e24009303850024c0e040093037d0024c0de40093030b0024c08a4009306150024c10ac0093022d0024c1ecc009307cf0024c08d4009302470024c0dcc009303770024c0ec4009303950024c0dec009303750024c0dfc009303a10024c0e0c009303870024c0b440093083d0024c1f1c009301510024c08dc0093016f0024c1d7c0093013d0024c01cc009303590024c0c64009308030024c170c009305b90024c17f4009305bb0024c012403bf004100efc0c8c03bf05ab00efc214403bf017500efc15240889016f8083805be030e016f830a805be0722016f81c6805be01fa016f8076805be08fe016f81ea805be0dfa016f8091805be0d3a06a480a8c0ddc02a3037b00a8c0dfc02a3038300a8c0e1c02a303fb00a8c0e3402a3039100a8c030c02a3010700a8c080c02a3018700a8c0c2402a3063300a8c119c02a3038900a8c0e1402a3038100a8c0c2c02a3022900a8c185402a3020b00a8c018402a302fd00a8c077c02a3083b00a8c17f402a3055100a8c010402a306a500a8c111402a3032300a8c01dc02a3054900a8c195402a304ad00a8c01bc0ffd00d780838035e040600d780c38035e071a00d781848035e0fd200d781c58035e0c6600d782338035e071200d781c28035e070200d781148035e0c2a00d781c88035e047600d781dc8035e0b9a00d7815d8035e0cf600d7808c8035e01e600d7837d8035e06fe00d781ad8035e07aa00d7837e8035e072e00d781c18035e0ba600d781c38035e0e8a00d782dd8035e0ba200d7834e8035e07da00d780048035e02ea00d783008035e064200d782ff8035e026206268005c01a40017004b0005c00dc001703930005c21a40017033b0005c10b4001707e90005c0e2c001706330005c20dc0017038f0005c0ce4001706150005c0e440017038d0005c192c001703ad0005c090c001702b70005c0fec001700c30005c0e1c001703830005c0dfc0017037b0005c0ddc0017000b006bc09cc01af016f006bc08ac01af01db006bc076401af07ad006bc069c01af003f006bc00bc01af00d700a8c0a7402a301c300a8c0aac02a303a900a8c0544077f05db01dfc17940dd503a9801780ea6071a03a9801f80ea6072203a9806180ea6061203a981c980ea6071e03a981cd80ea6000603a9837580ea60d0603a9800a8143a0737050d01cdc01340a2500d781848035e041600d780308035a02df083700b7c1fa402df027300b7c0e2c02df063300b7c0eb402df03fb00b7c0e1c02df038300b7c0dfc02df037b00b7c0ddc02df038d00b7c0e4402df02b700b7c030c02df024300b7c0e4c02df086900b7c0cec02df042d00b7c0e3c02df033900b7c185402df047b00b7c109c02df02e500b7c1eb402df07a500b7c15fc02df016f01cdc0a74073701c301cdc1d4c073702ab01cdc0b24073700e501af405be071a016f81c8805be056e016f8061805be0486016f830a805be0416016f827b805be0eea016f83b9805be0592016f80fb805be01ca016f80a48101a001707e90005c0e2c001706330005c20dc001703ad0005c0fec001703870005c0e0c0017037f0005c0e34001703910005c0adc001700c30005c012c001702430005c18540017064b0005c01a4001703090005c00dc001703930005c21a40017033b0005c10b40017038f0005c0ce40017030b0005c10ac0017039b0005c002c02df022b00b7c076c02df01c300b7c0a7402df07bd00b7c178c02df00d700b7c010402df044500b7c006402df02f300b7c124c02df006f00b7c142402df016f01df4035e001200d7820f8035e0a1a00d7832f8035e009a00d780478035e0a2600d780a8814da001708370005c1854001707e90005c192c0017039b0005c0e2c001706330005c0eb4001702b70005c002c01af02bd006bc080c01af0229006bc0b9401af00d701d4c1d140539) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xf3006bc09ac01af0187006bc18cc01af0391006bc0e3401af0009006bc0bbc01af02fd006bc035c03d302b500f4c16ec03d300c500f4c040403d301e9013f40bf60fd202fd811d80bf6001202fd810580bf60b9a02fd81bf80bf6070602fd81c380bf6071602fd831980bf608ce02fd81c480bf6070a02fd81c080bf6077202fd81bb80bf60c2a02fd833d80bf6085a02fd827b80bf6054602fd83d280bf6109a02fd81788211a056b0187015ac03cc056b0009015ac0bbc056b07e9015ac035c056902ef807d80bbe0cd206a0815ac0024056b05cd015ac0dfc056b0383015ac0e1c056b00f3015ac061c056b07e9015ac0e2c056b0633015ac0e44056b038d015ac16ec056b0101015ac07a4056b) (ReplayFast.packedGroup 2 0x1e981c9807a6067601e981c7807a6067201e9830a807a6038601e98198807a6032a01e982f8807a60e9601e98382807a6065e01e980d2807a6069a01e98266807a6086601e980d8807a608b201e981ee807a6037204d6806bc173401af037f006bc0e0c01af0387006bc1fa401af038b006bc0aec01af0395006bc08ec01af))))
def a7 : List (Nat × Nat) := [(5,0x3880fe07c83c81e00ae04c02480fa0710300100060020), (32,0x2aa014006e03001780800320140088028010004), (36,0x3880fe07c83c81e00ae04c02480fa07102000c004001d), (107,0x1c407f03c81e00e006082e015c09204801f40e206102000c005c0290100070032014), (168,0xed41c4057024810007d02e01580a805001800bc05202000e8064028011), (183,0x3b5169c3880e003e81c40c20490100074032014), (239,0x3880fe05401f40ac05402800c005e0280100074032011), (244,0x17e03880fc07c83c81e00c105682a413a0980490240080028), (375,0x71010007d03081540a00300148080032008), (461,0xa0038018008003201600a004401c008), (468,0x155038805001800bc05a02000f8064028011)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e98059807a600fe01e980b9807a600ce01e98207807a60c420676805bc002c016f01b1005bc03cc016f00b700f4c0e3403d3039100f4c035c03d300c300f4c061c03d3006900f4c012c03d3003700f4c21a403d307e900f4c0e2c03d3063300f4c119c03d3038900f4c0e1403d3038100f4c0df403d3083700f4c08a403d3061500f4c07a4065f01950197c1744065f03b50197c19f4065f037b0197c0dfc065f03830197c0e1c065f032f01b3c187c06cf003f01b3c00bc06cf03c101b3c17e406cf02ed01b3c1a6406cf0125035040cbe0ba2032f81bd80cbe06fe032f81c180cbe070e032f83f480cbe0716032f815080cbe072a032f830a80cbe0cfa032f807980cbe071a032f81c880cbe0186032f80c380cbe0616032f81c980cbe0eea032f83b980cbe0536032f80fb80cbe062a032f808180cbe0646032f837c80cbe0d42032f820080cbe017e032f809580cbe0306032f825681faa062b0149018ac03cc062b038d018ac0e44062b00c3018ac061c062b0633018ac08a4062b061b018ac0bf4062b05bb018ac0404062b068d018ac0d5c062b06b1018ac047c062b012b018ac18e4090102fd82a880bf601ee02fd8090814d203d3020f00f4c002c03d301b100f4c03cc03d300b700f4c035c03d3004900f4c061c03d3038d00f4c01a403d3030900f4c012c03d3003700f4c21a403d307e900f4c0e2c03d3063300f4c119c03d3038900f4c0e1403d3038100f4c0df403d3037900f4c20dc03d3038f00f4c0ce403d3022900f4c185403d3026500f4c1f8403d3026700f4c0ec403d301c300f4c0cc403d3064700f4c17c403d3080500f4c138403d3075f00f4c110c03d300fd00f4c013403d3012100f4c19b403d3067f00f4c09bc03d301f500f4c0f74099901b1805b806c601ae01b18024806c6001601b180c3806c600d201b18025806c6006e01b18434806c60fd201b181c5806c60c6601b18233806c6071201b181c2806c6070201b181be806c606f201b181c8806c6061601b18114806c60c2a01b181c6806c6045a01b183d9806c60f9e01b1811a806c6048e01b183e1806c6046e01b181b9806c606ee01b181d8806c6072a01b181bd806c606ea01b181bf806c6074201b181c1806c6070e01b180ca806c6047201b1809e806c600e601b1842b806c60f8e01b183c0806c6048201b181b3806c602b201b180b2806c6030a01b182a8806c6087a01b18352806c601c206a080cac0e4c032b033b00cac0e3c032b033900cac1854032b01c300cac0cc4032b019500d8c17c40363074b00d8c20140363032f00d8c06940363034d00d8c13340363043300d8c06c403d3045900f4c0f7403d301b9026b402de071a00b781c8802de01ae00b78061802de009200b78005802de030e00b78034802de009600b7801b802de10d200b78216802de106e00b781c7802de067200b78105802de00c200b7817e802de01e600b78004802de05de00b780f4802de016600b781e0802de062a00b7827b802de091600b6818ac1854062b031501dfc0e1c077f03bf01e1c0e0c0787061f01e1c0dfc0787037b01bb40f06061203c1801f80f06005e039a81dfc0e34077f039101dfc030c077f061501dfc1dd4077f077301dfc173c077f01f701dfc0524080d0315800480c56071a0315803080c560416031581c880c5601860315818480c560fd2031581c580c560c660315818580c560c2a031581fd80c560c6a031582dd80c56072a031580b580c5607c20315824380c56080e031580fb80c56005e031583b980c560ece0315832f80c560926031580ae80c560a360315828c80c56026206b08059c0e34016703090059c10ac016705510059c03dc016700430059c02cc062b0675018ac0c5c016101e980c3807a601e601e98004807a605de01e981c6807a600c201e98105807a6072201e98061807a6061201e983f4807a6071601e98319807a608ce01e981c4807a6070a01e981c0807a606fa01e981bc807a6061601e9830a807a604ee01e98132807a60fc201e9822e807a6072a01e981d8807a606ee01e980f480c560c8e031581bd80c560d4a031581bf80c5602d6031581c180c5607c2031581c380c5607f60315824380c56080e0315832f80c560926031580ae80c560a320315828d80c56026206b0817ec0e3405fb0061017ec0e4405fb00c3017ec061c05fb0309017ec1fa405fb038b017ec18cc05fb0467017ec0e2405fb0385017ec0e0405fb037d017ec0de405fb0615017ec08b405fb07cf017ec08d405fb0247017ec1f0c05fb0377017ec0ec405fb0395017ec0dec05fb0375017ec0dfc05fb03a1017ec0e0c05fb0387017ec0fec05fb0877017ec08e405fb02b5017ec1dd405fb0773017ec090405fb01f7017ec052405fb00e100b0c14dc02c30161017ec108c05fb06b1017ec04c40a3502b5830a80ad60f9e02b581bb80ad606f602b581bf80ad6070602b581c380ad6071602b5831980ad6107e023280f4c0ddc03d3037b00f4c0dfc03d3038300f4c0e1c03d303fb00f4c0e3403d3006100f4c082c03d3039100f4c030c03d3030900f4c154403d3006d00f4c023c03d300b300f4c1fcc0ffd00d780248035e001600d780c38035e00d200d780258035e006e00d784348035e0fd200d781c58035e0c6600d782338035e071200d781c28035e070200d7841b8035e071e00d7819c8035e072200d781858035e045200d7811d8035e077200d781358035e01e600d7806b807a6052e01e980f480ad6054602b5809e80ad605fa02b5815a80c560d42031580c1816aa056b05cd015ac0dfc056b0383015ac0e1c056b038b015ac18cc056b02b502dd40bf60b9a02fd81bf80bf6070602fd83f480bf6071602fd831980bf608ce02fd811480bf60c2a02fd81c880bf60d1a02fd808880bf6021e02fd813f80bf60f0203aa815ac1734056b037f015ac0e0c056b0387015ac0e34056b0309015ac0e2c056b0633015ac119c056b0615015ac03dc056b0043015ac19d4056b0605015ac044c056b027f015ac1e040755) (ReplayFast.packedGroup 3 0x5bb018ac05ac062b032f018ac0edc062b03af018ac0dcc062b039f018ac0c54077f02a901dfc1e04077f061f01dfc00fc0bf10315801980c5203d3018700f4c1fa403d3038b00f4c18cc03d3083700f4c185403d3038d00f4c0bf403d301e901dfc1814077f011301dfc09f4077f0781015440d9e030e036783f480d9e07160367831980d9e07220367818580d9e0c2a0367813480d9e04ee036783f080d9e027a036781ca80d9e06ee036781bd80d9e06fe036781c180d9e070e036781fd80d9e03d20367819780d9e02d6036782dd80d9e0d42036780c1816aa065f00730197c04f4065f030b0197c1044065f07510197c121c0a3101e981c6807a6072201e98061807a6030e01e98185807a60aa2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x169831a805a6072a016980f4805a602060169837c805a60d42016980b480c56017e0315809580c5603060315825681faa03d307e900f4c0e2c03d3063300f4c18d403d3039500f4c18dc03d3063f00f4c0fec03d300f300f4c0e3403d3039100f4c030c03d3018700f4c119c03d3038900f4c0e1403d3038100f4c0df403d3061500f4c07a4062b) (ReplayFast.packedGroup 1 0x5a601e6016981c6805a6072201698061805a6030e016983f4805a6071601698319805a6106e01698185805a60726))))
def a8 : List (Nat × Nat) := [(89,0x388080030815c0a003e0130080032014), (91,0x3880fe07c83c81e00ae056826012407d0388100060020), (107,0x3880fe07c83c81e00ae04c02480fa07102000c005c020), (176,0xed46af05702000fa071037014007c03001780a404c00e), (180,0x6af0e203f81f20f2078030415c0ac04e824812007d038818406002f0100064028011), (202,0x1c407e03e41e40f006082b415209d04c0248120040), (216,0x3880fe07c83c81e00ae04c02480fa07102000c0040010), (346,0x15503880fe070027813009003f018406002f0148080032010), (382,0x8003081780ae05001b8080032014), (407,0x1d00dda08003e81e80e205001d80c005e02d), (435,0x7101fc0f205602700fa071030814006002f0100070032014), (480,0xa003701800bc04001f00c8050022008)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8370005c0e3c001703390005c0e440017030b0005c18540017038d0005c012c001700690005c002c002b0245000ac0934002b0293000ac0b3c002b039d000ac0b34002b02b9000ac1a5c002b00c3000ac0fec002b0387000ac0e0c002b037f000ac0dec002b0377000ac0ebc002b0373000ac0e7c002b00150047c08ac011f01db0047c0764011f008f005bc09d4016f07ad005bc069c016f002f005bc043c016f00b70086c1a64021b07470086c0174021b016b0086c17dc0bad00b78017802de071a00b7801f802de061200b781c8802de078200b78286802de023600b7802e8131a011f010d0047c0fec011f03870047c0e0c011f037f0047c0e34011f03910047c1fa4011f02b90047c030c011f030b0047c023c016f01c3005bc0ab4016f07b5005bc1d74016f0739005bc0074016f050b005bc1e8c016f0081005bc05b409c9008f80868023e071a008f81c88023e0fd2008f815c8023e0186008f81848023e0616008f81c98023e053e008f83de8023e0012008f82f18023e0092008f808e8023e0ca2008f82ae8023e00b2008f80368023e0a16008f82498023e017a066e8024c0024009303090024c1dbc0081001583f4800560016001581268005605260015830a8005607160015816780056073a0015834b8005607f6001581c3800560706001581bf8005606f6001581bb80056075e001581b980056073e001581c68005607220015815c8005601860015841b80056059a0015802580056048a0015803480056006e0015843480056071e0015819c8005606160015800a8012601c6004980778012605960049815f801260092008f81568023e0f6a008f83308023e053e008f80f38023e016e008f83c08023e0512008f801f8023e005e008f842d8023e021e008f82eb8023e0bee008f80268023e00fe008f80478044e088e065c8087c0e34021f003f0087c0e44021f05510087c0454021f005d0263402de071a00b781c8802de018600b78184802de061600b78114802de0c2a00b783f0802de020e00b7839c802de003a00b78180802de05ee00b782a1802de0caa00b7832f802de00ae00b78040802de088e065c8024c002c009307e90024c20dc009302cd0024c012c009302450024c0054009300e30024c0b2c009300ef0024c03a40093024d0024c0a4c009306150024c0e2c009302cf0024c0e74009306970024c0fec009303870024c0e0c0093037f0024c0dec009303770024c0ebc009303730024c0e7c0093038d0024c0e44009302b90024c030c009300690024c0c24009300370024c21a4009302290024c0e4c00930049005bc0654016f0775005bc0a7c016f07bd005bc0a24016f0009005bc00fc016f050d005bc107c016f005d005bc023c016f066f005bc02f40b6100498107801260fd20049815f80126049a00498149801260c2a004981fd80126070e004981c18012606fe004981bd8012606ee004981d78012606e6004981cf80126059a004981c880126061600498114801260726004983f080126020e00498024802de016e010f83738043e01f6010f825b8043e0182010f81448043e0a16010f83a28043e00b2010f80378043e0f52029e805bc1854016f03fb005bc0e1c016f0383005bc0dfc016f037b005bc0ddc016f07e1005bc0e34016f0391005bc030c016f030b005bc08a4016f05d7005bc1a74016f03ed005bc200c016f0059005bc05d4016f0301005bc0c84016f0077005bc01e4016f054d005bc10f4016f06eb005bc1114016f03e7005bc0064016f058d005bc050c016f0465018640126071a004981c880126018600498184801260616004982a88012601ee0049802c80126024200498228801260bc2004982a180126062e0049800c801260f360444800ac1fa4002b000b000ac0934002b0293000ac1854002b038b000ac0b3c002b039d000ac1a5c002b03fb000ac0e1c002b0383000ac0dfc002b037b000ac0ddc002b03af000ac0dcc002b039f000ac0e34002b0391000ac0ae4002b00c3000ac20dc002b02cd000ac012c002b0245000ac01a4002b0037000ac21a4002b030b000ac0124002b02ad000ac1ed4002b03a9000ac0a24002b00b7000ac09d4002b0781000ac0b2c002b0033000ac035c002b00150087c175c021f06a10087c047c021f01290087c04ac021f06390087c18f4021f04af0218400560066001581c680056072200158061800560616001580b580056020200158087800560ea20015830e8005606ae0015800d80056002a01138095810c201af0113017e402de071a00b781c8802de018600b78185802de020e00b781ea802de063200b784018175a009307e90024c0e2c0093000b0024c0b3c0093039d0024c1a5c009303fb0024c0e1c009303830024c0dfc0093038d0024c0e44009302b90024c030c009308370024c0b340093004b0024c0914009300690024c00dc009308690024c08a4009306150024c0124016f0275005bc0654016f029f005bc1ef4016f0009005bc02cc016f02ef005bc0f04016f05d7005bc0a24016f0101005bc1dd4016f0773005bc0b2c016f01f7005bc043c016f0513005bc047c06ad004981fd80126071a004981c8801260186004981c9801260676004983f48012607160049818580126020e004981ea801260dfa004980a88012603be004982eb801260386004981988012602d60049840180126041a07428005c0e34001700690005c0c240017004b0005c00dc001708690005c1fa40017038b0005c0e440017030b0005c18540017042b0005c002c009301870024c0124016f00d7005bc030c016f01b1005bc03cc016f00b700b4c0d9c02d30169018ac0e1c062b0383018ac0dfc062b037b018ac1ed4062b0377018ac174c062b035f018ac173c062b0781018ac187c062b003f018ac00bc062b03a9018ac17e4062b0405018ac0514062b0147018ac07a4062b031501dfc0e7c077f037301dfc0ebc077f06a501dfc0bac077f032301dfc0ef40bed0315816f80c560d660315828b80c560106041c80f4c045405f9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x393000ac21a4002b033b000ac0e2c002b0633000ac0e3c002b0339000ac08a4002b024f000ac00540097022f0025c1d940097035b0025c1ca4009702070025c0954009702590025c06dc009701bd038840056106e001583f48005604ba00158083800560c2a0015836b8005606ee001581bd8005606fe001581c180056070e001580c38005607160015813080056072a0015801b8005610d2001581c7800560672001581c8800560616001581c6800560382001583fd800561036001582f88005604a60015812a800560356001581788005604a2001582c38005600de001580408005602ea001582d680056092e07ea8005c00dc001703930005c21a40017033b0005c10b4001707e90005c0e2c0017) (ReplayFast.packedGroup 2 0x4b83f48012e071e004b819c8012e0726004b84348012e0676004b82168012e096a004b81178012e106e004b812e8012e036e004b80de8012e0ff2004b82f88012e066a004b80d2810ca002b0615000ac1b5c002b0377000ac0dec002b037f000ac0e0c002b0387000ac20dc002b07e9000ac0974002b0645000ac002c002b))))
def a9 : List (Nat × Nat) := [(5,0xe203f81f20f207802b813009203e8100060020), (10,0x3880fe07c83c81e009c04c02480fa07102000c0040018), (36,0xaa80a802800dc06002f014809804001d00c805002200a), (37,0x3880fe07c83c815e0ad04e826012407d0388100040018), (107,0x80030815c0a004f01b8080032014), (135,0x1c404f01840ae02000f806402800e), (244,0x80030815c0a0037010007c032014)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x22900d2c1854034b082300d2c0434034b01a500ecc19f403b3067900ecc002403b301b100ecc099403b303b10323406c60ce201b1800f806c600ae050680d2c03cc034b018700d2c1fa4034b038b00d2c1854034b039100d2c0e34034b01a500d8c11740363026700d8c09bc0363000900d8c0bbc0363010500d8c04ec036306fd00d8c1a94036305a100d8c05cc0363017100d8c1534036306a902834069601e601a580c3806960fd201a581c5806960c6601a581c880696061601a581c680696020e01a580348069607aa01a5837e806960baa01a5814c80696058e01a582dd80696001201a5834e8069607da01a5839e8069602ea01a5818080696064201a582d6806960bfe062680b4c044c02d3001500b4c002c02d3003700b4c21a402d307e900b4c0e2c02d3063300b4c119c02d3038900b4c0e1402d3038100b4c0df402d3037900b4c20dc02d3038f00b4c0ce402d3061500b4c047402d3016900d2c1ecc034b07b700d2c08b4034b023500d2c091c034b07c300d2c08e4034b037300d2c0ddc034b03b100d2c0e54034b016f00d2c0dec034b037500d2c08f4034b037f00d2c0e84034b038300d2c0e1c034b084500d2c0ed4034b01bf00d2c1d54034b04e102f8405a6006e01698434805a60fd2016981c5805a60c6601698233805a60712016981c2805a60702016981be805a606f20169841b805a6071e0169819c805a60c2a016980e0805a60ff6016982f8805a60356016980b4806960cfa01a580b680696034a01b18132806c60762064680d2c0e34034b003f00d2c0e44034b00c500d2c061c034b030900d2c1fa4034b038b00d2c0c2c034b042b00d2c041c034b014300d2c04f4034b02f100d2c12dc034b058700d2c0164034b005f00d2c01bc034b008100d2c05d4034b03bb00d2c1544034b05f500d2c16b4034b049700d2c1b54034b03210314405b60716016d8319805b608ce016d81c4805b6070a016d81c0805b606fa016d81bc805b60492016d813c805b6073e016d81d980dca02d3038d00b4c0c2402d307e900b4c0e2c02d3063300b4c0e4402d3030b00b4c185402d3015100b4c1f8402d3027700b4c09a402d3026700b4c098c02d3037700b4c0e5402d3013d00b4c0bc402d300c500b4c00fc02d3037b00b4c0dfc02d3038300b4c0e1c02d3085500b4c213402d3084b00b4c14b402d3041f00b4c000402d300750222405460fd2015181c5805460c66015181c880546071a01518083805460286015180a8805a60b0e0169802c805a600be01698037805a6010201698062805a6071a01698184805a6072201698185805a6107a016981c3805a61052016981c1805a60ba2016981bf80dea02a307e900a8c0e2c02a3063300a8c185402a3027b00a8c187c02a3028b00a8c0ddc02a3039500a8c0dec02a3084500a8c0dfc02a3038701c14050e0fd2014381c58050e0c66014381c88050e071a014382e98050e04fa014381bd8050e018a014381bf8050e107a014381c380e0a023b0187008ec1fa4023b038b008ec18cc023b0467008ec0e24023b0385008ec0e04023b037d008ec0de4023b0391008ec0c2c023b0229008ec1854023b038d008ec206c023b010d008ec1ecc023b07c3008ec08fc023b0373008ec041c023b013b008ec039c023b06ff008ec0f54023b06a5008ec1a74023b0175021e4044e002a011380058044e10d2011383f48044e0716011383198044e106e011381c78044e0672011381c88044e06160113830a8044e0726011383258044e0522011381d68044e04e6011381fd8044e070e011381c18044e06fe011381bd8044e06ee011381d78044e06e6011380258044e0f66011380348044e0586011380868044e05560113809e8044e0f3e0113800e8044e0bba011383c48044e035e011382b78044e037e011381648044e0eae011381158044e0c2e0113802b8044e00fa0113824d816d2021b01bd0086c11cc021b04e102f8401a601d60069809d81bda009707e90025c0e2c009706330025c20dc009703ad0025c0fec009703870025c0e0c0097037f0025c0dec009706150025c192c009708690025c0e3c009703390025c0e440097030b0025c0e34009701c10025c1fec0097081b0025c17c40097029d0025c0aac009701ab0025c04f4009702870025c00fc0097004f0025c1fd40097007503fb4005600160015801b800560726001584348005606760015821680056106e001581c7800560672001583f4800560722001581c68005604ba0015800a8012e096a004b8025801a604aa006980348043604a2010d8062804360fd2010d812880436045e010d830a804360dae010d81bb8043606f6010d81bf80436106e010d812e80436030e010d81c58043604c2010d81ca804360c8a010d83198043608ce010d81c4804360722010d8185804360726010d80868044e0f12011383ac8044e04b60113808b8044e0062011382558044e00b60113803e8044e02e20113824d81482021b07e90086c0944021b013d0086c0974021b00f30086c1854021b06d70086c0ddc021b037b0086c0dfc021b03830086c0e1c021b03fb0086c061c021b038b0086c18cc021b03910086c0c2c021b042b0086c0e34021b02530086c0c1c021b02f10086c01c4021b008f0086c02dc021b03230086c0f140b5500b78114802de0c0a00b78346816ea011f02f10047c0e4c011f03910047c0e34011f030f0047c0c4c011f05bd0047c0dbc011f00bd0047c0144011f04c50047c14b4011f07330047c006c011f007d0283401c605e2007181c6801c6060e007181c8801c600e2008f80418023e0cc6008f82d68023e00c606648034c04f400d303930034c0cec00d3042d0034c12d400d3022f0034c185400d306d70034c0ddc00d3037b0034c0dfc00d303830034c0e1c00d301870034c0e2c00d302610034c0e5400d303910034c0c2c00d3038d0034c069c00d3048b0034c199c00d301bf0034c096400d302530034c041400d307950034c0bc400d300850034c05ec00d305ad0034c17fc0fd5) (ReplayFast.packedGroup 3 0x17981c8805e6071a017980b9805e602f201df80bd8077e0a9a01df82d68199200c702f10031c002400c7038d0031c0c2400c703910031c154400c700430031c02cc00c7007f0031c20d400c7006300efc127c088901d9807980766030e01d983f480766071601d9831980766106e01d981c880766071a01d980838076607aa01d981ad807660dfa01d982e98076606f601d981bf80766070601d981c3807660de601d982dd80766055201d980b5807660d3a01d981f6807660f1201d980378076602ea01d9818080766052a01d982d6807660d6204ec80d2c03cc034b01f900d2c1fa4034b038b00d2c18cc034b046700d2c0e24034b038500d2c0e04034b037d00d2c0de4034b039100d2c0c2c034b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x15980318056604ce015983c480566037e01598138805660be201598270805660eaa01598136805660886015980ac81bd200c703fb0031c04f400c700f30031c061c00c703910031c0c2c00c702290031c0e4c00c7038d0031c002400c702f10031c0bbc00c701790031c10f400c706230031c16ec00c7007f0031c018c03bf00b90296405e605e2) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x15981c5805660c660159841b80566071e0159819c805660c2a015980ec805660fc20159813b8056604d2015981bb80566072a015981bd8056606fe015981c180566070e) (ReplayFast.packedGroup 0 0x15980798056603f2015980c380566071a0159818480566006e01598434805660fd2))))))
def a10 : List (Nat × Nat) := [(10,0x1c407f03e41e40f004c02480fa07102000c0040018), (37,0x7101fc0f907903c015e09204881f40e2060020008003a019), (49,0x1d00e046af2aa07100fa07103080c005a0290100064028011), (52,0x55403e81c409a03c0180074032011), (56,0x3a01bb4aa81c408f82a00fa07101800b4052011), (71,0x1c08d5e5540e204781c009e03601840ae05001f00f006002d014808003e011), (91,0x702357838010007d03601840ac05402800ec04001f), (134,0x7101fc0f2078038019a0c105c02bc15a09c04c0248120040), (137,0x3880fe07c83c81e009c04c02480fa0710300100060020), (142,0xe203f81e40f007003041700af056827013009203e81c40c20400100064028010), (161,0x7101fc0e005602780fa061016008003a019), (168,0x2aa07101fc0f207002b015009e04901f40c20300100074032014), (172,0xaa81c407f03e41e40af056027013009203e81c40c20400180080032011), (180,0x3880fe07c83c81e009c04c02480fa07102000c0040010), (182,0x15541fc0a204f02480fc01e), (210,0x1c407f03c81e00e006082e015e0ad04e026012407d03881840800300100064028011), (216,0xfa05002680f006002000e8064022008)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7e90031c0e2c00c706330031c185400c706350031c212c00c703950031c05b400c501df83f48077e071601df83198077e072201df81c68077e0ba601df813e8077e06f601df80628077e007e01df80f48077e06fe01df82fc8077e070601df82dd80e1a0333018700ccc03cc0333000900ccc0bbc0333038d00ccc0c240333039300ccc0cec0333042d00ccc1fa40333038b00ccc18cc0333039100ccc0c2c0333061500ccc10ac033301a700ccc06740333048b00ccc06940333024900ccc066403bf02f100efc05a403bf078d00efc19e403bf05d500efc0e5400c50199810880666085a019983f480666071601998319806660452019981c880666071a019983c980666054e019981bf80666020a019981c1806660dfa019981c38066603be019982dd80666055201998346806660332025b810e813720493013b0124c04f4054d007580ac801d601e6007580c3801d6071a00758184801d6072600758434801d6067600758216801d60fd2007581c5801d60c660075841b801d6071e0075819c801d604520075830a801d60722007580de801d6104600758245801d60ef60075803a8092604f60249814d80926018a0249801f80926022e02498018809260bf20249833a8092601f60398803ac185400eb038f003ac0e4c00eb042d003ac0cec00eb01bd003ac1dec00eb048b003ac17c400eb00f3003ac061c00eb0203003ac0e3400eb0309003ac002400eb02ef003ac01d4049302190124c0e1c049301b30124c0e0c0493037f0124c0dec049303770124c1e940493003f0124c00c40735021983f480866071602198319808660722021981c68086603be021981428086603d200b680efc08a403bf039100efc0e3403bf00d700efc186c03bf068d02dd401d60012007580de801d60726007580db801d601e60075819d801d6085a007583f4801d6071600758319801d604520075830a801d608f6007581c7801d6071a00758111801d60276007583a6801d609aa0075810c801d603ea007580cb801d60a0e007582ea801d6009a0622800bc061c002f038f000bc0ce4002f0393000bc21a4002f033b000bc10b4002f04b5000bc0e34002f0309000bc00dc002f07e9000bc0e2c002f0633000bc20dc002f0615000bc0e44002f07b7000bc0ddc002f037b000bc0dfc002f0383000bc0e1c002f01d9000bc08e4002f013d000bc005c00eb0789003ac06fc00eb0241003ac122c00eb00e1003ac035c00eb0233003ac02dc00eb003f003ac045c00eb00fb033a4005e027a0017830a8005e0f6e001781bb8005e06f6001781bf8005e0706001781c38005e0fd2001781168005e0716001783198005e08ce001781c48005e070a001781c08005e06fa001781bc8005e046a001781d88005e06ea001781d08005e048e001781ca8005e071a001781848005e0722001781858005e046e001781788005e002e00758119801d6018a0075801f801d610aa00758426801d6109600758296801d6083e00758000801d600ea0444800bc0bc4002f013d000bc1fa4002f022d000bc0e2c002f0633000bc119c002f0389000bc0e14002f0381000bc0df4002f0379000bc1854002f0235000bc0ec4002f0375000bc0e84002f07b3000bc0dcc002f0247000bc061c002f038d000bc0c24002f042d000bc0e44002f030b000bc10ac002f0393000bc069c002f019d000bc0694002f023f000bc0414002f00e7000bc1bf4002f01df000bc0004002f0007000bc1114002f0075000bc005c0493052d0124c1e74049300850124c05ec049303210124c0c8c049305ad0124c1f74049305ff01e84077e071a01df80828077e0dfa01df81848077e045201df830a8077e072201df81778077e0d4a01df82d08077e0d1a01df80b98077e043a01df82868077e03fa035080ecc185403b3039300ecc0cec03b3042d00ecc12d403b307b700ecc0ddc03b3037b00ecc0dfc03b3038300ecc0e1c03b3018700ecc0e3403b3030900ecc1fa403b3038b00ecc18cc03b3039100ecc0e3c03b301bd00ecc122c03b3077b00ecc08cc03b3024100ecc031403b3003f00ecc045c03b300e100ecc035c03b305f900ecc19d403b300fb02dd40566071e0159819c805660726015984348056606760159821680566096a0159810180566071a01598184805660fd2015981c5805660c660159841b805660c2a015981d6805660486015981fd80566070e015981c18056606fe015981bd8056606ee015980ac80766055601d980ec8077e053a01df83c48077e035e01df80df8077e059201df83ab8077e0f4a01df80728077e006201df801f80e6a03b3013d00ecc185403b307e900ecc192c03b3038d00ecc0c2403b3039100ecc0c2c03b3039300ecc002403b302f100ecc05a403b302c300ecc069403b3028700ecc031403b3003f00ecc143403b3083500ecc017403b3007f00ecc16c403b300bd0296406960c2a01a580d38199a02d300eb00b4c008402d3079500b4c01f40a0d015983f48056607160159831980566075a015981fd80566070e015981c18056606fe015981bd8056606ee015981c98056606760159821680566096a01598121805660406015981c680566061201598114805660c2a015980de805661046015980d9805660f4a0159814e8056601ca0159801f8056600620159800480e6a022700150089c002c022700370089c21a4022707e90089c0e2c022706330089c119c022703890089c0e14022703810089c0df4022703790089c20dc0227038f0089c0ce4022706150089c044c02b3016900acc069402b3015900ecc076403bf026500efc0ec40c8d01d980fc80766071a01d9818480766071e01d9819c807660fd201d9830a80766020e01d9837d807660c8201d980bc80766037e01d982f8807660eaa04e080bcc0e3402f3030900bcc1fa402f3038b00bcc18cc02f3046700bcc0e2402f3038500bcc0e0402f3037d00bcc0e4402f3030b00bcc185402f3067d00bcc002402f3073500bcc1dc402f303b700bcc0a3402f3039f00bcc0ebc06e5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x6381bd8018e0dfa006381bf8018e0706006381c38018e05a2006380158018e0d6a006383558018e03ee0063814d8018e09ba0063823c8018e043a00638346816e20057007d0015c05c40d1d002780798009e030e002781c68009e0612002783f48009e0716002781c88009e06160027830a8009e0012002781778009e0332002780ef8009e027a002781788009e00c6002781c38009e0706002781bf8009e06f6002781bb8009e0c3e002780628009e007e002780f48009e106a002782fc8009e0a1a002781cd8009e0d3e002780368009e00fe002780b98009e0056002780138096e0bd2025b82d68096e092e025b836a8096e0d6603c88031c0bc400c7013d0031c002400c7038d0031c0c2400c7) (ReplayFast.packedGroup 2 0x6380798018e030e006382168018e0fd2006381c58018e0c66006382338018e0712006381c28018e0702006381be8018e04520063830a8018e0726006381c88018e071a006381028018e034e006380ce8018e0916006380d28018e037e0063814c8018e0492006382e88018e0cfa006382e48018e020a))))
def a11 : List (Nat × Nat) := [(11,0xe203f81f20f2057827413009203e81c40c20400180080032010), (19,0xe203f81e40e006082e015e0ac04e82480fa07103081000600290100064028011), (21,0x11104001f40d806102680c005a011), (49,0xe203f81e40c105c02bc15809f04e82480fa07103081000600280100064028011), (58,0x1c407f03e41e40f005782b413a09203e81c40800300100064028011), (137,0x1c407f03e41e40f004e026012407d0388100060020), (172,0xe203f81f20f207802bc13a09203e81c40c00400180080032014), (180,0xe206c02680f006002d0148080022008), (188,0xaaa1c407f02b015009c04901f40b80300100074032011), (210,0xe203c819a0c1057827c13a092), (236,0x1c407f03c81820b805782b413a09203e81c40c20400100064028010), (239,0x1c407f02b013c08003e81840a80500160080032014), (268,0x1abc3880fe070033813c08003e81b00c20540280080032014), (292,0x3f81980ac03f01f40e206d)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x42d0001c1fa40007038b0001c20dc0007038f0001c0ce4000706150001c0e44000700030004c171c001307d30004c07c4001303f70004c184c001301db0004c072c0013006b0004c025c0013000b0004c069c001300150004c002400370297000dc174400370295000dc0a840037067d000dc09ec00370073000dc0dec00370395000dc215c0037037f000dc0e1c0705000983f4800260c2a000981c880026071a0009800b800260012001b833d8006e02da001b80618006e00c2001b80398006e0e62001b80178006e012a05148004c1fa40013038b0004c0e440013038d0004c057c001300c50004c1c84001306610004c0dfc001302bb0004c0e0c001303950004c0e1c001302f10004c0024003707e9000dc0e2c00370633000dc057c0037084d04234005e0496001780ee809f2002b038b000ac18cc002b0467000ac0e24002b0385000ac0e04002b037d000ac0de4002b0615000ac08ec002b022d000ac08d4002b0237000ac0ec4002b02b5000ac0dd40741000b83f48002e106e000b83e98002e00d6000b81c58002e0c66000b81c88002e0616000b830a8002e071a000b800580056002a0017814b8005e04ce001782e88005e052a0017833e8005e0186001780398005e003a001781bd8005e1006001782a18005e06fe001783a78005e0706001783758005e0e7e0386800ac0e34002b0309000ac1f4c002b07e9000ac0e2c002b0633000ac0e44002b030b000ac0e4c002b0009000ac005c002b02a3000ac174c002b0269000ac0054003700c3000dc01840037037b000dc041c003700e3000dc03a4003700ef000dc178c0037037f000dc05e4003702a9000dc0a9c003702a5000dc0e0c003707d1000dc0e1c00370217000dc20ec00370651000dc15740037066f000dc0164003700bd02854005e0fd2001781c58005e0c66001782338005e0712001781c28005e0702001781be8005e06f20017830a8005e0722001781c68005e0f3e0017839a8005e0772001781328005e0186001783308005e07620646800ac1fa4002b0391000ac0e34002b02a3000ac09a4002b00c3000ac0184002b0107000ac178c002b017900244002e0fd2000b81c58002e0c66000b82338002e0712000b81c28002e0702000b81be8002e06f2000b830a8002e0462000b83db8002e045a000b811a8002e048e000b811c8002e046e000b81bb8002e0762000b81ca8002e06f6000b81ba8002e06fe000b81d08002e0706000b842280e1a000700370001c0e4c000708690001c0cec0007042d0001c1fa40007038b0001c20dc0007038f0001c0ce40007000b0001c000c002b025f000ac0b3c002b039d000ac0b34002b0697000ac0fec002b0387000ac0054002f04b5000bc0914002f0017000dc0ab400370027000dc0a7c00370789000dc06bc003701bf000dc0b2c00370757000dc038c0035002783f48009e0716002781678009e073a0027834b8009e07f6002781c68009e06120027841b8009e059a002781498009e071e0027819c8009e044a002781c88009e0616002782158009e0012002781788009e0036002780748009e01de002783c38009e007e002782868009e00da0027803f8009e077a002782cd8009e0a560027824b8009e0642002780328009e079a04a2800dc1fa40037024d000dc0a4c00370615000dc0e2c003702cf000dc0e7400370697000dc0fec00370387000dc0e0c0037037f000dc0dec00370377000dc0ebc00370373000dc0e7c0037038d000dc0c2400370027000dc0a240037003f000dc14340037039b000dc0134003704c5000dc006c0a0d002781c98009e0676002783f48009e034e002780d28009e0afe002781628009e0456002780108009e027e002780158141a002f07e9000bc0e4c002f033b000bc10b4002f04b5000bc0914002f0203000bc0e2c002f02cf000bc0e74002f0697000bc0fec002f0387000bc0e0c002f037f000bc0dec002f0377000bc0e34002f0309000bc08a4002f0615000bc06f4002f0823000bc06cc002f07a5000bc0a7c002f00e3000bc00fc002f0031000bc00240735001583f4800560006001581268005605260015830a8005607160015816780056073a0015834b8005607f6001581c3800560706001581bf8005606f6001581bb80056075e001581b980056073e0015841b80056059a0015812f8005600160015801b8005610d2001581c78005606720015813a80056002a001781228005e002e002781568009e0f3e0027800e8009e0f12002780d78009e037e002782a18009e0596002783ab8009e00ae0616800bc1fa4002f0245000bc09d4002f02cd000bc097c002f0391000bc0c2c002f0229000bc208c002f010d000bc0a7c002f02c5000bc0024002f00e900d84005610d20015841b80056071e0015819c800560382001583fd800561036001582f880056035601508001c002c000700370001c21a4000708370001c0e3c000703390001c0054000701130001c0564000701870001c005c000700f30001c01d4000700270001c018c000700fb0001c04f4000701730001c000c03bf038700efc0e0c03bf037f00efc0dec03bf05d100efc06bc03bf01bf03ab4000e030e000380798000e01f60003809e8000e02e6000380018077e072201df81858077e033201df83f48077e071601df83198077e106e01df81c68077e0c6e01df81698077e03d200b680b9c0e3402e7030900b9c185402e7017300efc0e1c03bf038300efc0dfc03bf037b00efc0ddc03bf05d100efc187c03bf078900efc00fc03bf05cf00efc00c40735017381c8805ce0616017380cc805ce106e017380b98077e0f12021880ccc1a840333018302d5405ce071a01738184805ce0fd2017381c5805ce0c660173830a805ce0cfa0173813d805ce007e01738425805ce07360173817b8131201f700f3007dc061c01f70837007dc1fa401f70391007dc0c2c01f70393007dc0e3401f70295007dc09f401f701df007dc1e2401f700c5007dc040c01f706f9007dc03ec02e702a900b9c030408c1) (ReplayFast.packedGroup 3 0x2590005c16f4001707dd0005c04ec0017044d03524002610d2000981c9800260676000981c780026067200098216800260006000981098002603b6000980f8800260be2000981b5800260fd2000981c5800260c660009841b800260722000981858002604520009830a80026071a00098166800260c96000981d68002604ba0009815b80026015a000981398002607f6000981848002601860009804d80026013e000980d580026070e0009815580026050e000981c18002607ea000980278002606fe000981618002606f600098085800260fe20009809d800260aca0009802f80026016a000980ba80026089a0009804380026082a000983ee8175a000700370001c0e4c000708690001c0cec0007))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4670005c0e24001703850005c0e040017037d0005c0de4001703910005c0c2c001702290005c18540017038d0005c116c0017025f0005c095c0017028f0005c093c001700c30005c026c0017009f0005c1f14001701070005c0954001702530005c06ac001703310005c0944001708050005c013c001705870005c201c0017005f0005c05d40017) (ReplayFast.packedGroup 1 0x17038f0005c0ce40017042d0005c0e4c0017033b0005c0dac001702130005c1fa40017038b0005c18cc0017))))
def a12 : List (Nat × Nat) := [(1,0x3880fe07c83c813009203e8100060020), (4,0xe203f81f20f2057027013009203e8180080020), (5,0xe203f81f20f2078030415c0a104e02600fa0610188080030014), (10,0x7101fc0e005702a013c09804902400fc0610180080032010), (11,0x3880fe07002b815809e04c02480fc06101800b0052020), (125,0x3880fe07c83c81820af056027812407d03881840580280100064028011), (204,0x8003e81b00c205502800f0040019)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x42b0008c0124002302cf0008c0e74002302450008c0a24002306970008c028c002300110025c03140097003f0025c0fec009701b30025c0c8c009703ef023b4012607260049819d80126085a0049825a801260fd200498052801260152004980ec808e2001300070004c21a4001303930004c0cec0013038f0004c0ce40013042d0004c000c001302130004c076c001301f10004c17c4001300370004c20dc001307e90004c08a4001306150004c0e34001300090024c13840093000b0024c0c24009300270024c01240097004b0026c013400b30275002cc091400b3029f002cc0ab400b30755002cc009400b302bf002cc150c00b30059022140136071a004d8184801360426004d81c7801360672004d83f4801360c2a004d8026801b6014e006d8134801b6052a006d837d801b60eaa02a48026c0e3c009b03390026c1fa4009b06150026c08dc009b075500364012e0422004b83f48012e0716004b83198012e0452004b81078012e1046004b80868012e046e004b81338012e053e004b814c8012e0e06004b83948012e06fe004b81c380e0a009307e90024c0124009700a30025c08e4009700a50122401260452004983f480126004e00498005801260426004982f88012609c2004982168012607260049819d8012606d6004981c5801260c2a004981c880126071a0049810780126021a004980248012e059e004b81ce8012e04ea004b81228012e058a004b834b8012e020e004b80748012e07f6004b837e8012e07aa004b83b18012e02d605d68024c02a40239002781c58009e0c66002781668009e075a002781218009e07f6002783968009e070e002781c180dfa001703a5011740026000e000984348002607260009819d80026071e0009819c80026085a00098001800260426000980ed8002603e2000982f880026006e0009841b800260fd2000981c880026071a000983fd800261036000980d5800260012000b80058009e009a002780138012604f60049806280122004f038d0013c0c24004f07e90013c0e2c004f03910013c0294004f02f10013c0b3c004f039d0013c09d4004f02890013c1f9c004f06970013c041c004f00c50013c00fc004f05870013c0164004f005f0013c1544004f05f502eb4002e10de02528004c001c001308690004c0e4c0013033b0004c0e3c001303390004c10b4001300030004c084c001301db0004c07c4001308370004c1fa4001302cd0004c09740013004b01394001e10d2000781c98001e0676000781c78001e0672000782168001e0006000781098001e03b6000780f88001e0fd2000781148001e000e000983068002600360009803180026032a0009804c80026047200098122800260136023a8003c21a4000f03930003c0cec000f038f0003c0ce4000f042d0003c000c000f02130003c076c000f01f10003c17c4000f00370003c20dc000f07e90003c0024000f000b0003c001c004f00990013c009c00eb01ab003ac08e400eb0245003ac026c0475002783f48009e0716002781c88009e071a00278013801d6018600758026801d601360075803d801d6059e007581ce801d604ea00758144801d610060075834b801d6020e00758027801d6096e007582eb801d60b0e0075802f816f2009b07e90026c050c04d10007841b8001e10d20007801b8001e0006000781c78001e0672000781098001e0be2000781c98001e0676000782168001e03b6000780f88001e0012000780058001e000e004d81c6801360612004d81b5801360fd2004d8114801360c2a004d8026801d609c200758031801d60e8a0075803a801fe057e007f813a801fe048a007f8077801fe0886007f807e801fe020e007f8090814c200eb038d003ac0c2400eb07e9003ac0e2c00eb0633003ac119c00eb0389003ac08a400eb006d003ac0c9c00eb072d003ac1bec00eb039701bf401b60fd2006d81c5801b60462006d83d9801b6047a006d80b780dca00c703a7011b40136041e004d841b8013610d2004d801b801360006004d81c7801360672004d8109801360be2004d81c9801360676004d82168013603b6004d80f8801360012004d800580136000e004d81b5801360fd2004d830a801360722004d81c68013603f2004d80d580136004e004d8061801360092004d819880136100a004d840380136009a006381628018e049a006381678018e0a460063813a8018e0512006380828018e096e0063801f8018e0b0e0063802c8018e00be006382a88018e0bea03c68026c0e3c009b02130026c0cc4009b08050026c0e34009b03910026c030c009b03090026c1fa4009b038b0026c18cc009b08370026c0c2c009b042b0026c022c009b004d0031c018c00db01070036c013c00db083d0036c161c00db05d50036c016400db015b0036c05d400db03d90036c04ec00db00e70036c147c00db04210036c08840cd5006381c68018e007e006383f48018e0716006381c88018e06160063830a8018e08ba006381378018e020a0063809d8018e01ce0063837f8018e0332006382fc81a92009b07e90026c0e2c009b06330026c119c009b03890026c0e14009b03810026c0df4009b03790026c0e44009b030b0026c1854009b038d0026c1b0c009b061f0026c05b4009b02830026c041c009b03770026c04ec009b00e70026c1f8c009b037b0026c1bfc009b01990026c05d4009b037f0026c1f74009b03830026c16ec070d004983f4801260716004983198012604ce004982e88012604f60049841e8012606f6004981c3801260706037e8003c1fa4000f00070024c06ac0037001b0024c02a40093009d015c4006e048a001b804f808ea000f038d0003c0c24000f07e90003c0e44000f030b0003c006c000f00c50003c00fc000f00270003c027c000f02930003c0b3c000f02750003c041c000f004f0003c12dc000f05870003c1594000f00590003c017c000f00390003c00d4000f05510003c1434000f05f50003c001c0093024d01e44009e0fd20027808c809aa00370289000dc027c04fd) (ReplayFast.packedGroup 3 0x2330024c1edc009302370024c08e4009303770024c1e240093013d0024c0dec009302410024c0dfc009300e10024c035c009303830024c0664009300b701c3400f60426003d82f8800f6034e003d8216800f60726003d819d800f606d6003d83f4800f60716003d8319800f60452003d830a800f60722003d81c7800f6071a003d8411800f603b2003d83bd800f604f6003d8396800f6007a0049814d80126018a0049801f8012606fe004982fc8012608ee004981c18012600ba0049842e80e1a0023038d0008c08a4002307e90008c0e4c0023033b0008c10b4002304b50008c002c002303090008c009c002302130008c17c4002301a70008c080c0023036b0008c0e2c002303910008c0c2c0023))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3d8434800f6006e003d8001800f60726003d819d800f6085a003d8109800f603b6003d80f8800f6000e003d8004800f60022003d8114800f60fd2003d825a800f6004e003d8005800f60be2003d80d3800f606d6003d801e801260092004b8053803ea009307e90024c0e2c009306330024c20dc009303910024c0c2c009306150024c0e340093) (ReplayFast.packedGroup 0 0xf6071e003d819c800f6106e))))
def a13 : List (Nat × Nat) := [(3,0x3880fe07c83c815c09804901f4080020), (4,0x3880fe07c83c813809804901f4080020), (5,0x7101fc0fc07802e015e09804801f8062018), (8,0x1c407f03c81e00e006082e015e09d04c02480fa04001880a4040014), (13,0x3f81e00ae04801f8062029), (19,0x3880fe07e03c01c00b804801f80c0031), (30,0x3880fe07c83c813009203e81c4080020), (49,0x7f03c015c0a804801f8062028)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4981c5801260c660049830a801260722004981c6801260b9a0049833d8012604fe004981bf80126098a0049806280126009e004981c1801260bda004981c3801260b760049826081822007b02dd001ec1fa4007b038b001ec18cc007b0467001ec0e24007b0385001ec0e04007b037d001ec0de4007b0615001ec08cc007b07b7001ec08d4007b0377001ec0ec4007b0875001ec0dd40741003781c9800de067600378216800de071e0037819c800de08f6003782b8800de0336003780d4800de0ada0037801b800f60912003d82f8800f609ee003d80f0800f603de003d80f5800f6066e003d80e8800f60666003d81928136a0023000b0008c000c002308690008c10b4002308370008c0e3c002303390008c1fa4002303910008c0c2c002306150008c0e4c0023038d0008c0b340023064b0008c0adc002302730008c090c002300c30008c0044007b0049001ec15c4007b0783001ec06a4007b022b001ec0b24007b05f1001ec0394007b003d0025c0d7c0097029d0025c070c05550049813980126056e004981438012607ea004980178012605860049807581af2007b038d001ec0184007b0307001ec082c007b0391001ec030c007b00e5001ec00cc007b0149001ec18ac007b03e3001ec0244007b008d001ec177c0ce50011813980046056e001181c98004606760011821680046071e0011819c8004603f600118008800f6053a003d801b800f6050e003d8172800f60b4e003d8115800f60556003d80e18076a006f0393001bc0cec006f038f001bc0ce4006f047b001bc15c4006f019b001bc15b4006f01a9001bc1224006f05f1001bc07bc006f01b5019b40046056e0011830a800460c96001181398004605ce0011832f8004603f6001181c68004607220011806180046085a001181c7800460672001181c980046002200378143800de07ea00378341800de05860037807581a2a0023038d0008c01840023020b0008c0e3c002303390008c1854002303930008c15c40023019b0008c1e0c002301a90008c08ac002304890008c0b24002301e10008c0524002303fd015e4002e0006000b80ff8002e10d2000b82168002e0fd2000b81c58002e106e000b81c78002e0672000b81c88002e0616000b830a8002e0726000b81c68002e0aee000b83e48002e0b3e000b842f8002e10ce000b81158002e000e000b800580046049a0011814980046059e001181ce8004605720011813a8004605120011814f80046055a0011834b800460186001180308004600e60011802780046060e001181788004607f6001181ef800460fce001181c3800460706001181bf8004606f6001181bb80046075e001181b980046073e001180e480046090600118181800460fda0011825880046008e05d68005c1fa40017038b0005c18cc001704670005c0e24001703850005c0e040017037d0005c18540017000b0008c0044006f0297001bc099c006f067d001bc09ec006f01c902e4400460fd2001181c5800460c2a001181c880046071a001181838004600220037809e800de006e003d83f0800f604d6003d81bb800f608aa003d8303800f606f6003d8098800f60266003d80a2800f606fe003d833b800f6070e0382801bc0bc4006f013d001bc0e34006f0307001bc1fa4006f038b001bc0e44006f030b001bc08a4006f042b001bc041c006f0037001ec0314007b004f001ec1f9c007b0587001ec017c007b006f001ec0204007b0175001ec0eec007b05bd001ec16b4007b0497001ec1b54007b043d001ec0c840c5100378083800de027a003781c6800de060e003783f4800de0716003781c8800de06160037813f800de0516003782ce800de08aa00378303800de072a00378040800de0252003780bd800de0266003780a7800de090e0037825d800de0b56003782a78175a002307e90008c0e2c002306330008c119c002303890008c0e14002303810008c0df4002306150008c0e44002302a30008c09a40023024b0008c0edc002305d30008c0abc0023028d0008c09f4002301070008c0ebc0023037b0008c0e54002305870008c0dcc0023037f0008c01bc002300910008c05d40023039f0008c0e0c002303870008c210c1081000b83f48002e0716000b83198002e08ce000b81c48002e070a000b81c08002e06fa000b81c88002e0616000b817f8002e0606000b800580046052e00118133800460b920011803980046020e0011809e800460a5a001180bd81082001701fb0005c0c0c001702ff0005c0b74001702fb0005c1fa40017038b0005c18cc001704670005c0e24001703850005c0e040017037d0005c0e440017030b0005c18540017038d0005c00240017013d0005c12cc0017000b0008c1f840023026b0008c09dc002302650008c1eec0023059d0008c1154002300850008c05ec002301310008c04cc002307c10008c16ac002302d701e94002e027a000b81818002e05fe000b83f48002e0716000b83198002e0722000b81858002e0c2a000b81c98002e071a000b80838002e05d2000b82108002e02ea000b80bb8002e02f6000b82ce8002e0a4e000b82968002e0b9a000b833d8002e04fe000b802a8002e0172000b83dc8002e06fe000b80228002e0706000b82f98002e0c0a03868004c0b74001307e90004c0e2c001306330004c119c001303890004c0e14001303810004c0df4001306150004c09a4001303b70004c174c0013028d0004c09f4001303af0004c21d40013037301cf4001e05ca02cc8001c0e4c000708690001c0cec0007042d0001c1fa40007038b0001c20dc0007038f0001c0ce4000702290001c0e440007038d0001c00dc000700030003c084c000f05f10003c076c000f01f10003c001c001300090005c12d4001701a70005c002c002300270008c0044007b003d0024c0b3c0093039d0024c0914009302890024c0a7c009306970024c03140093003f0024c208c009307890024c06bc009303fb0024c0ab4009302cb0024c0e1c009300e30024c045c009300310024c1d5c0d09) (ReplayFast.packedGroup 3 0x4b81c48012e070a004b81c08012e06fa004b81bc8012e0c2a004b81c98012e0722004b81c78012e071a004b81058012e0096004d83f08013604d6004d81328013604c6004d81188013606ee004d83dd801360186004d81d880136005e004d80798013606f6004d8323801360802004d832d8013606fe004d816a80136094e004d81c1801360d06004d804980136012a004d81c3801360dc2004d82d6819da009701870025c0b74009707e90025c0e2c009706150025c0e440097038d0025c041c009702e90025c0b9c0097003d0025c03cc009700490025c030c009700610025c1a240097016d0025c0e7c0097002f0025c013c009703730025c17b4009706a50025c13040c1100498083801260fd2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2330026c08ec009b07b70026c08d4009b02470026c0314009b03770026c0ec4009b03950026c0dec009b03750026c0dfc009b03a10026c0e0c009b04830026c0e1c009b04010026c1814009b042f0026c024c009b01770026c14e4009b07eb0026c02fc0959004b80c38012e0606004b817f8012e05f6004b83f48012e0716004b83198012e08ce) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1070026c061c009b07e90026c0e2c009b06330026c119c009b03890026c0e14009b03810026c0df4009b03790026c0e44009b030b0026c1854009b03930026c0e34009b) (ReplayFast.packedGroup 0 0x9b))))))
def a14 : List (Nat × Nat) := [(1,0x1c407f03e41e409804901f4080020), (3,0x3880fe078038015c09e04001f80c0030), (4,0x7101fc0e005702b013c09c04901f40c203001600a4040015), (5,0xe203f81f20f207802b812409103e8100060020), (8,0x1c407f03e41e40f0057027012407d0300100060020), (27,0x3880f9078030415c09f04c8250120040), (30,0x7101fc0e0057027812409003e8184060029010007402a010), (36,0x7101fc0ae04f027010007d03081500a002e0100074022004), (37,0x7101fc0e0057027813809204801f40e206101800a4040015), (38,0x7101fc0f207002b813c09204801f40e8071030815006002000e8048020004)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3382d1800ce06f6003381ba800ce094a003381bf800ce0742003381c1800ce070e003381fd800ce0fd600338243800ce0b5a00338206800ce05e604828011c0114004700110011c002c004700030011c21a4004707e90011c0e2c0047038f0011c0ce4004703910011c0c2c004706150011c0e4c0047038d0011c15c4004707830011c06a4004700370011c08ac004705f10011c0cb40047004b0011c0874004700230019c0b3c0067039d0019c0ae4006702750019c0914006702cb0019c1a5c006700c30019c041c006700e30019c00cc008f03fb0023c0d5c008f05590023c0e1c008f01230023c04ac008f001d0023c0e0c008f050b0023c0ab4008f037f0023c02f4008f01c30023c1ef40a29002384348008e0006002380058008e006e002381968008e00960023810e8008e071e0023819c8008e0352002382f88008e0726002382b88008e04560023830a8008e0f06002380228008e0022002383f48008e0716002383198008e08ce002381c48008e070a002381c08008e06fa002381c88008e071a002380238008e0046004983f08012604d6004981188012604ce0049813880126018600498079801260386004981af80eda004708690011c000c0047000b0011c0044004700450011c1854004707830011c0e4c004705710011c08ac004700370011c0cb40047004b0011c0874004700470011c0e3c004703390011c06a4004705f10011c066c0047042d0011c20dc004707e90011c0e440047030b0011c11ec004701070011c008c009300f30024c1564009303570024c07d40093001f0024c048c0093011f0024c04ac009301830024c142c009302010024c02f4009300bb0024c0304009304df0024c13b4009301f70024c088c009304ab0024c07cc009305030024c194c009301e10024c07ac009303430024c0d14009304fd0024c0744009304ef0024c08240093051501594008e0fd2002381c58008e0c66002382338008e0712002381c28008e0702002381be8008e06f20023830a8008e0722002381c68008e0476002381168008e046a0023811b8008e0482002380618008e0762002380e18008e01c2002380a48008e06ea0023811c8008e0ab2002381d08008e080a0023801180fe2008f07e90023c0e2c008f06330023c119c008f03890023c0e14008f03810023c0df4008f03790023c1854008f03910023c0e34008f00470024c09ac009302650024c08c4009302710024c030c009303b10024c03cc009301490024c191c0cad004780d48011e071e004780cd8011e085a004783f48011e0722004781858011e0c2a004781c98011e071a004780838011e008e004980798012606ae00498091801260256004982858012604020049805e8012601760049826f8012603ee004980248013608de067a8025c06a40097038f0025c066c0097042d0025c1854009703930025c0d44009704850025c068c0097065302814012601e60049830e8012606ae0049800980126023e00498399812aa008f01070023c06a4008f038f0023c066c008f042d0023c1fa4008f038b0023c0e44008f030b0023c1854008f038d0023c08ec008f07b70023c0904008f00c30023c0184008f03770023c0384008f01490023c0dec008f037f0023c0e0c008f03870023c0584008f01f70023c15cc008f04df0023c0874008f02010023c0d5c008f0123028540116002200458005801160006004581c98011610d20045819d80116085a004583f4801160716004581c78011606720045830a8011607220045817d8011605ba0045817f8011603f60045801b8011600920045814980116059e004581ce8011605720045813a80116048a00458144801160d2e004580838011605d200458173801160b4e0045801780116009e004581fd80116055a004581c3801160706004581bf8011606f6004581bb80116075e004581b980116073e004580228011e053e004783868011e03860047815f8011e03b6004780778011e0456005c8022c00bc008b038d0022c0e44008b00c30022c0c2c008b020b0022c0184008b082d0022c011c008b00450025c175c009704450025c05ac0097007701f24012605fe004983f4801260716004983198012608ce004981c480126070a004981c08012606fa0049841b80126072200498185801260c2a004980c380126009600498024801360fc2004d81358013604ee004d8131801360462004d81338013606ee004d81ca80136005e004d80798013606f6004d81bf801360706004d81c38013607f6004d802680166076e0059809e80166065e005982a38016602d6005980418016602f6005982d580dba009b00030026c21a4009b038f0026c0ce4009b07e90026c1854009b01c30026c0174009b07130026c041404dd0049841b801260096004980c38012606060049817f8012605ba00498434801260fd2004981c5801260c6600498114801260722004981c680126020e004981748012605ce004980268012601e6004980248016601860059802a8016600b2006d82d3801b6005e006d8027801b60bda006d802e801b60ba6006d81bd801b606fe006d81c1801b6070e006d8302801b60cb205ba802ec07ec00bb0303002ec0e4c00bb033b002ec10b400bb038f002ec0ce400bb0391002ec0c2c00bb0615002ec070c00bb0331002ec076c00bb0805002ec0d9400bb034b002ec07b400bb0347002ec13cc00bb01b9002ec07cc00bb0693002ec144c00bb0223002ec05c40841005980018016610d2005983f4801660716005983198016608ce005981c480166070a005981c08016606fa005981c7801660672005981c880166061600598114801660c2a0059830f8016602da005981bb801660e46005981bd80166076e005981bf801660e1a005980e180166070600598140801660e26005981c3801660e4a0282802ac041c00ab07e9002ac0e2c00ab0633002ac08a400ab0391002ac0e3400ab027b002ac174400ab004f002ac0dec00ab05ed002ac0dfc00ab0383002ac0e1c00ab0605002ac19640b75) (ReplayFast.packedGroup 3 0x49830a801260c3e004981458012602da004981ca80222008f038d0023c0c1c008f020b0023c1fa4008f038b0023c0e44008f030b0023c1854008f05cd0023c0aec008f067b0023c09fc008f037f0023c0e54008f00c50023c013c008f05870023c0e0c008f005f0023c01bc008f01750023c0e1c008f049d0023c17fc008f07eb0023c0194008f04930023c1314008f06f10222400ce071a00338183800ce0fd2003381c5800ce0c6600338233800ce0712003381c2800ce0702003381be800ce06f2003381c8800ce06160033830a800ce04660033811d800ce0f6e00338116800ce046a00338123800ce018a003382c3800ce00c2003381bb800ce0762003381ca800ce00de00338048800ce02ea))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3930019c0e34006703070019c00cc008f00f30023c011c009300c30024c0184009300490025c00bc009705870025c21640097005f0025c01bc009700910025c048c009701750025c02fc009700790025c1824009705a30025c14dc009704b90025c051c0d95004980c380126020e004980198012601e600498023801260fd2004981c5801260c66) (ReplayFast.packedGroup 0 0x19c041c006701870019c1fa4006703910019c0c2c0067))))
def a15 : List (Nat × Nat) := [(17,0x1c407f03e41e40f0057027c13809203e8100060020), (25,0xe203f81e40e0057027812409003e81c40c2030014808003a014), (34,0x1c407f03e41e40f0057027012407d02000c0040015), (42,0x7101fc0e0054027810007d03a01840a805001f00a004001d)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x76b0009c0a1c002700110009c090c002702110009c10b4002703910009c00bc002702ab0009c1e4c002700130019c0394006700f10019c03ac0067076d015e400be0616002f809e800be05e2002f800e800be0f42002f8040818420027038d0009c0c1c002703910009c1854002700030009c21a40027076b0009c20dc002707e90009c0a1c0027004f0009c0314002700110009c090c0027064b0009c10b40027030b0009c0e4c002701b70009c06f4002700230009c0fac002700130017c00bc006705870019c1bc4006700570019c1ccc0a25002f81c8800be0616002f817f800be0606002f801481082002701750009c05dc002705110009c1274002700130222400a6071a00298183800a60006002981c9800a610d20029819d800a6106e002983f4800a60c2a00298111800a602760029826a800a60586002980fa800a60e2e002982b480af20047020b0011c07dc004704c50011c139c0047035d0011c08240edd001180e08183a001700030005c21a4001708370005c0e3c001703390005c1fa4001702290005c1854001703930005c002c002300110011c17ac004706b70011c06b4004707d70011c0cac004707790011c1f540047022b0011c17c4004707850011c082c004706d30011c001c0047002d0011c086c004700230014c0ae4005302450014c0a24005302c50014c0ab4005302bf0014c00bc005300210014c04fc0053002b02c74008e0fd2002381c58008e106e0023830a8008e0722002381c68008e0492002380198008e01e600238011800a6018600298022800a6005e00298023800a6080a002980a2800a6028e00298014801260cee004981c3801260baa004982e5801260042004980158163a005303210014c0be40051004783f48011e0716004783198011e0722004781858011e0ba6004781528011e06f6004783938011e06fe004781c18011e070e0047805b8011e0626004782a78011e024a036e8022c1fa4008b06150022c05b4008b02830022c09f4008b06c50022c0084008b002b033f400ce0fd200338124800ce071600338319800ce072200338185800ce0c2a003381c9800ce071a00338119800ce0476003383db800ce048e0033811f800ce04720033811e800ce018a003381bb800ce072a00338073800ce0e4e003381bd800ce06fe003381c1800ce070e003381fd800ce016e00338197800ce018205ec8016c06b4005b03930016c0dc4005b07970016c06840ca500298079800a6061600298210800a602e2002980c2800a60306002980bd800a60956002981a9800a60a62002982a3800a601b602a48011c19ec0047027f0011c0acc004702a30011c0ac40047002b038e400460016001181c98004610d20011819d800460fd2001181c58004607220011818580046071e001181c6800460022002380228008e004600298014800b6059e002d81ce800b60572002d813a800b6048a002d8144800b60d2e002d8061800b6020e002d82d3800b6005e002d8027800b610b2002d82c3800b6055a002d8106800b6017e002d802f800b602ea002d82de800b60c12002d8217800b60a2e002d82eb800b60156002d825c800b60fce002d808d800b60d0e002d80fa80f6a005300030014c21a4005307e90014c0e2c005306330014c20dc0053038f0014c0ce4005306150014c0e34005301870014c00a4005b07e10016c09ac005b02770016c098c005b02310016c0ddc005b03950016c00bc005b00f30016c0dec005b037f0016c0e0c005b03870016c00b4006702670019c00cc008f01030023c0404008f06050023c16ec008f036f0023c016c008f01250023c12ac008f06250023c14d4008f01f30023c09b4008f02170023c1b94008f05750023c079c008f01d702af400ce0c2a003383f0800ce06ee003381bd800ce06fe003381c1800ce070e003381fd800ce0fd2003381c5800ce04ee003381ca800ce071a003381c8800ce04d600338061800ce030e00338319800ce08ce003381c4800ce070a003381c0800ce06fa00338185800ce0066004781db8011e00e6004782028011e028a004780a38011e090e004783f58011e02f6041c8019c1fa4006702670019c1854006707e10019c0ddc0067037b0019c0dfc006703830019c0e1c006701870019c000c006708690019c0e2c006706330019c20dc0067038f0019c0ce4006703910019c0c2c006703930019c0e34006701c30019c1c34006707130019c09b40067026f0019c04ec006707270019c1814006700b70019c1554006700c102f6400b607f6002d81c6800b60722002d8061800b60616002d8215800b60416002d8183800b600c2002d80b0800b6090e002d8190800b605ea002d809980fa2005301870014c000c005308690014c20dc0053038f0014c0ce4005307e90014c0e440053030b0014c1854005303930014c0e34005301070014c00cc005300470014c03cc005300490014c030c005300190014c1af4005300290016c013c005b05870016c2164005b005f0016c0244005b01230016c05d4005b00bf0016c01e4005b06090016c159c005b04b90016c105c005b01470365400a60fd20029830a800a602da0029813d800a60506002981ad800a604fa002980e181c4a0033002f000cc00a40033002d000cc05b400330445000cc00640097035d0025c150c0097005700e34012601e60049808380126030e004983f4801260716004983198012608ce004981c4801260c2a004981c8801260b9a0049833d80126052e0049813f8012606fe004981ad801260b0e004981c18012605460049809180126070e004983868012606ae0049823f80126072e0049807c81812008f07e90023c0e2c008f03910023c0c2c008f06150023c0e4c008f038d0023c08cc008f023b0023c1edc008f02470023c08dc008f00c50023c161c008f03770023c0e54008f00910023c05d4008f037b0023c17fc008f037f0023c0e0c008f03870023c1fac008f05a90023c12b4008f02390023c0834008f00bf0023c070c008f06930023c088c09d9) (ReplayFast.packedGroup 3 0x76b0009c20dc002707e90009c0a1c002700c50009c0044002702430009c192c0027038f0009c0ce40027030b0009c0c1c002700130014c0aac0053013d0014c0bc40053001d0014c1e84005305690014c0204005300830014c01f4005302bd0014c07840db9001383f48004e106e00138009800a6021600298161800a610d200298001800a6002200298121800a60c2a00298325800a607260029819d800a6085a002980db800a6037a0029838b800a60e220029815e800a6040e0029838a800a6001a0029809a800a6005200338164800ce0dd2003380ab8154a002707e90009c0e2c002706330009c20dc002703ad0009c0fec002703870009c0e0c0027037f0009c1854002700030009c21a40027))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x298319800a6075a002981fd800a6070e002981c1800a606fe00298008800a6048600298325800a6059a00298108800a6061600298114800a60f120029836f800a60f2200298164800a60f160029815e800a6027a0029800e800a6006200298377800a607b60029803e800a605fe05268009c0e440027038d0009c1854002700030009c21a40027) (ReplayFast.packedGroup 1 0xa607220029830a800a6000600298434800a60016002983b5800a6106e002983f4800a6050e00298027800a60716))))
def a16 : List (Nat × Nat) := [(5,0x7101fc0f907903c015c09203e8100060020), (8,0x3880c10578264122040), (9,0x7101fc0f907902bc12408003e81c40c004001800a404001d), (12,0x7f030414409e04901f80fa06102800c005e02000e805002200f), (17,0x15501820be05802bc15405001c00c005202000f807402200f), (20,0x1c407f03e41e40f005482480fa06002000c004001d), (22,0xe203e41e40dc0608274132092), (23,0x1f40e205c01d80c005a029010007c03a011)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd81c08003606fa000d81bc80036106e000d81c8800360616000d821580036071a000d810580036060e000d802480036018a000d8006800a60052002f83f0800be04ee002f8132800be04d2002f81bb800be072a002f81d8800be027a002f8178800be06f6002f8323800be06fe002f81c1800be070e002f81fd800be00e2002f8047800be016e002f8191800be0b56002f80bd800be078a002f8439814b2005300f30014c061c005307e90014c0e2c005306330014c119c005303890014c0e14005303810014c0df4005303910014c0c2c005306150014c041c0053002f0014c0edc005305d30014c0a340053024b0014c0dec005303af0014c0dfc005303730014c0e0c0053039f0014c0e1c005300330014c1ac4005300290025c0bfc009702f30025c161c009704c50025c015c009706f10025c1ccc06d900298083800a6071a00298183800a6030e002983f3800a60b5a00298302800a6024e03568006c0124001b01870006c000c001b03930006c21a4001b033b0006c10b4001b07e90006c0e2c001b06330006c119c001b06150006c0e3c001b038d0006c06f4001b00290006c1f84001b03770006c0dec001b037f0006c0e0c001b077f0006c0e1c001b03ab0006c1cac001b026f0006c1c5c001b026d0006c00340e11002981c9800a6036e00298079800a6030e00298319800a6106e0029830a800a6071e002981c6800a6020e002980148012e0066004b81c38012e0096004d82e5801360e2e004d838f801360baa004d83958173a0097038d0025c0c1c009703910025c0c2c009702290025c0e4c0097000d0025c04d4009703530025c056c0097015d0025c06140097048f0295400a6071a00298183800a60c2a00298111800a60276002980148012e09aa004b82688012e0baa004b81c38012e03ea004b81038012e0e2e004b82b48172a0093038d0024c0c1c009300f30024c061c009306150024c000c009308690024c1dac009303930024c0cec0093042d0024c1fa40093038b0024c18cc009304670024c0e24009303850024c0e040093037d0024c0de4009308370024c08a40093038f0024c1b0c0093061f0024c05b40093035b0024c0ddc0093027d0024c0dec009301b70024c06f40093037f0024c1dfc009303830024c0a14009303870024c1ca4009303a30024c1c44009307170024c081c009303970024c0034009301350024c1bd40093015d029540116002600458434801160006004580058011600220045830a801160ed6004581c980116067600458216801160fd2004581c5801160c660045841b80116071e0045819c801160722004581858011604520045823d80116071a0045811980116048a004583db8011606ee004581bd8011606fe004581c180116070e00458022801260462004983bb80126035a004983eb801260656004983ea80126005a004982f88012604920049811f801260436004980df8012601ce0049811b80126008e0049811e8012603c200498267801260912004980c680126039a004981a680126033e004980dd801260c9e004980e9801260eb600498194801260ad6004981a48115a008f01870023c04d4008f07270023c0d4c008f06050023c059406ad0045830a8011610d20045800180116001600458008801160f6e004581bb8011606f6004581bf801160706004581c3801160026004583f480116048a004580c3801160ed600458119801160716004583198011608ce004581c480116070a004581c08011606fa0045841b80116071e0045819c801160452004580228011e076a004784118011e0f120047811c8011e04820047809e8011e01c200328022c041c008b06150022c21a4008b00030022c0044008b07b70022c0ddc008b037b0022c0dfc008b03830022c0e1c008b07e90022c08b4008b038b0022c18cc008b04670022c0e24008b03850022c0e04008b037d0022c0de4008b02350022c0ec4008b03750022c0e84008b02470022c0e54008b01870022c1dac008b02330022c20dc008b03910022c0c2c008b02290022c0e34008b00450023c08e4008f013d0023c0bc4008f044d0023c1814008f00470024c161c0093006f0024c0204009301750024c16b40093049703f54011e0452004781c88011e0616004782268011e071a004780628011e0606004781738011e0842004784328011e02ee05f28022c041c008b06150022c21a4008b00030022c0044008b07b70022c0ddc008b037b0022c0dfc008b03830022c0e1c008b01870022c1dac008b07e90022c08cc008b03930022c0cec008b038b0022c18cc008b08370022c06dc008b01bd0022c00a4008b00330022c03b4008b00e70022c08f4008b0717011f400ce0452003381c8800ce061600338226800ce009e00338083800ce071a00338062800ce0bda00b68014c0e34005303070014c0e440053030b0014c088c005306b10014c1354005304d10014c0194005301310014c07d4005302070014c14bc0053006f03084004e10d2001380018004e0016001380088004e03fe001383f48004e0716001383198004e106e001381c78004e0672001381c88004e0616001381148004e0c2a001381c68004e059a001381d68004e0486001381fd8004e070e001381c18004e06fe001381bd8004e06ee00138009800a604e6002983d3800a60fae002983ea800a60be200298161800a6049200298155800a6037e00298010800a6053a0029838c800a602d20029815e800a603e6002980f08133a002707e90009c0e2c002706330009c20dc002703ad0009c0fec002703870009c0e0c0027037f0009c0e440027038d0009c1854002700030009c21a40027000b0009c1dac002702870009c0314002700110009c090c0027064b0009c0b34002702110009c0e4c0027033b0009c10b40027038f0009c0ce40027030b0009c00a40027029d0009c0c1c002700130019c08ac006701410019c076c006707930019c0bc40067001d0019c1e84006705690019c0204006700830019c01f4006702bd0019c07840db9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x39f0024c1d640e11002f8079800be030e002f81c9800be0676002f8216800be0fd2002f81c5800be0c66002f8233800be0452002f830a800be0722002f80db800be037a002f8411800be04ce002f82e8800be020e002f81bd800be06fe002f81c1800be070e002f8394800be0066002f814c800be0446002f8388800be09aa002f838a800be03ea002f81d5800be097e002f808b80d5a005307e90014c0e2c005306330014c119c005303890014c0e14005303810014c0df4005303790014c08a4005306150014c1b0c0053016d0014c09ec0053035b0014c208c04f9000d807980036030e000d830a800360006000d8434800360ed6000d83f4800360716000d83198003608ce000d81c480036070a) (ReplayFast.packedGroup 2 0x24c0844009300030024c21a4009307e90024c0e2c009306330024c119c009303890024c0e14009303810024c0df4009306150024c0e4c009302230024c04f4009306d90024c1b3c0093028d0024c092c009302950024c0dfc009303af0024c1e24009306df0024c0e0c009303730024c0eac009302a50024c0e1c0093))))
def a17 : List (Nat × Nat) := [(6,0x7101fc0f907902bc13809203e81c40c204001800a4040011), (9,0x7101fc0f907903c012407d0300100060020), (20,0xe203f81e00b8057827813809203e81c40c2030014008003c011), (23,0x3880fe07903c01c00c105c02bc15a09c04901f40e2061014008003e011), (25,0x3811abc3880e004001f40d8061028008003e01d), (34,0x7101fc0f907903c012407d02000c0040010), (35,0x1c08d5e0e003e81c40d806102e014009203c01800a404001f), (36,0x1c407f03e41e40af05602480fa0710368184080030014008003e011)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xed0009c039c0027023d0009c1c5c047d000d81c880036009e000d808380036071a000d8062800360426000d8185800360c2a000d81118003602aa000d826a8003609a2000d82f68003603ea000d8103800360bde000d83f381a92001706150005c1edc001703770005c0dec0017037f0005c0e0c001703870005c1fa4001702450005c08a40017038f0005c0ce4001708370005c009c001702130005c0e2c001706330005c006c0017023b0005c018c0017009b0005c15d4001702390005c08f4001707130005c03b40017023f0005c04ec0065000580018001610d2000583f48001607160005841b80016071e0005819c8001604520005830a800160016000583b58001600220005800980016008a0005800680016049a0005814980016059e000581ce8001605120005834b8001607f6000581c3800160706000581bf8001606f6000581bb80016075e000581b980016073e00058011800160bd6000580d6800160fae000583ea800160456000582f880016058a0005815680016037e0005807480016027e000580158001600420005814f800160a0e0005828780016000a04c48011c1fa40047038b0011c0034004702cf0011c0e74004706970011c0fec004703870011c0e0c0047037f0011c1854004700030011c21a40047000b0011c1dac004702890011c0114004700130011c0844004702290011c0e4c004703910011c09d4004701070011c008c0053029f0014c1e240053056f0014c1e44005302cb0014c08ac0053001d0014c038c005301170014c12fc06ad002381c88008e0c2a002380018008e10d2002380058008e0ed6002383f48008e001a002381448008e04ea002380278008e0026002380838008e049a002381498008e0716002381678008e073a0023834b8008e07f6002381c38008e0706002381bf8008e06f6002381bb8008e075e002381b98008e073e002381c68008e018a002380228008e0616002381058008e060e00238011800a6055a0029800e800a605e200298308800a60fce0029802f800a60102002982de800a6093e002982eb800a6022207408011c0034004707e90011c09d40047024d0011c0a4c004706150011c0e2c004702cf0011c0e74004706970011c0fec004703870011c0e0c0047037f0011c0dec004703770011c0ebc004703730011c0e7c004700030011c21a40047000b0011c1dac004702890011c0114004700130011c0e4c0047033b0011c10b40047038f0011c0ce4004703910011c0c2c004702290011c0e34004701b70011c06f4004701db0011c08ac004700290011c088c0047044d0011c008c005b00e30016c03bc005b02cb0016c1c7c057d002381c68008e060e002381c88008e009e002380838008e018a002382168008e0046002d82f6800b60bae002d826081822005303930014c06dc005307e90014c09d4005301070014c0e440053038d0014c0a24005300c50014c0c2c005306150014c1354005304d10014c07d4005303350014c1c54005304bf0014c1844005302cb0014c015c0053005f035c40036008a000d80098003610d2000d8001800360016000d8008800360c2a000d83b5800360fd2000d81c5800360c66000d8233800360712000d81c2800360702000d81be80036106e000d81c7800360672000d811480036030e000d807980036001a002980d6800a60fae002983ea800a60be200298124800a6037e00298014800b60532002d813d800b60ba2002d833e800b60b92002d8395800b606f6002d8015800b60536002d81bf800b60e3a002d802480e5a005308690014c000c0053002d0014c086c0053038f0014c0ce4005301ad0014c17c4005302290014c20dc005300110014c1f54005307d70014c18540053076b0014c0844005307e90014c0e440053030b0014c0e34005303070014c00a4008f00470026c0e1c009b05d50026c0e0c009b072b0026c0dfc009b05cf0026c1e4c009b00490026c0bc4009b00210026c15a40b95004781c88011e071a0047830a8011e0616004783f48011e0006004784348011e0ed6004780088011e0fae004781148011e106e004783ea8011e005a0047810d8011e0052004780628011e071e0047819c8011e035a004782f88011e037e004781248011e0656004780798011e0422004781c58011e0c66004781fd8011e0c6a0047802380136072a004d8026801660706005982e58016606fe005980f0801660092005983c980166099e005982448016603e6005980fe8016602d20059833c80166058200598038811da009b03910026c0c2c009b08370026c1fa4009b038b0026c18cc009b06150026c000c009b08690026c1dac009b00110026c1f5c009b02290026c1f54009b002d0026c086c009b00290026c0924009b00f30026c011c009b063f0026c061c009b04670026c0e8c009b072b0026c0eac009b00490026c0a94009b062f0026c0084009b002b0026c05a4009b050f0026c001409890049819580126035a004983bb80126085a004981c78012606720049830a801260726004981c68012603c200498267801260912004980c680126039a004980e780126069a004981b0801260a0a004980dd8012606c604568014c0924005300f30014c061c0053016d0014c0a0c0053027d0014c00840053002b0014c1e54005301690014c143c005300dd0014c1ccc005302db029240036008a000d8009800360c2a000d80018003610d2000d8005800360ed6000d83f4800360716000d83198003608ce000d81c480036070a000d81c08003606fa000d81bc80036106e000d81c7800360672000d8006800a6005200498017801260092004d8025801360fc2004d81328013604ce004d81bb801360762004d83c4801360dbe004d81bd801360c8e004d81388013604da004d81bf801360eb2004d81c1801360e1203868025c03cc009701870025c0e440097030b0025c041c0097004f0025c00cc009703870025c0e0c0097037f0025c0dec009705d30025c0074009706030025c1844009703010025c02040f41) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xb81228002e0f6e000b83e18002e06ee000b81bd8002e06fe000b81c18002e070e000b800580036001a0013811b8004e1046001383c48004e0472001381208004e027a00138070800ca001b00030006c0014001b038f0006c0ce4001b08690006c10b4001b03930006c0cec001b036b0006c084c001b060f0006c17c4001b01a90006c1fa4001b02330006c1854001b01ad0006c0e2c001b06330006c119c001b03890006c0e14001b03810006c0df4001b03790006c1f0c001b000b0006c1edc001b03770006c0dec001b037f0006c0e0c001b03870006c1ecc001b03730006c0914001b02290006c20dc001b00270006c0e34001b03070006c0294001b02390006c06dc001b000d0009c00cc0027) (ReplayFast.packedGroup 2 0xb80018002e10d2000b81c78002e0672000b80028002e0426000b82f88002e035a000b80d48002e0452000b83f48002e106e000b83078002e004e000b82168002e0726000b819d8002e06d6000b81c58002e0c66000b82338002e0712000b81c28002e0702000b81be8002e06f2000b830a8002e0466))))
def a18 : List (Nat × Nat) := [(2,0x3880fe07c83c81e009203e8100060020), (5,0x3880fe07c83c81e009203e8100040010), (37,0x7020e2038015807d03881b00c2030010007c03a011)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb82d18002e06ea000b81bf8002e0742000b81c18002e070e000b81fd8002e0cee000b82438002e08fa000b82a5820020013018b0004c082c0013046b0004c0e440013030b0004c0e34001303050004c0e4c0013034f0004c031c001300d30004c033c001300c90004c1fa40013038b0004c18cc001304670004c0e24001303850004c0e040013037d0004c0de4001306150004c00240017078f0005c09d4001707e10005c09ac001702770005c0994001703770005c1eec001704a50005c0e54001703b10005c0dec001705a30005c191c0017037f0005c0e0c001703870005c0fec001706770005c121c0017047d0005c152c1001000980c58002608d6000981c8800260616000981c680026060a000981c980026069e000980638002603020009806780026019200098065800260fd2000981c580026045200098083800260f620009834d80026091e000980048002e0016000d812f8003605c205508005c11ac001703910005c0c2c0017038d0005c0c14001703930005c0d3c001700c70005c0604001704a10005c0e54001700cf0005c1854001705ff0005c16b4001707eb0005c0e1c001703830005c0dfc0017037b0005c1734001703770005c202c0dad000981c8800260616000980c580026020e00098250800260c2a000981c6800260bae0009834f800260d4a0009834b8002608b6000981ce800260c16000982c8800260bfe000982d68002602720009816f80f42000b02290002c1854000b03910002c0e4c000b00030002c0d3c000b072f0002c1fa4000b038b0002c18cc000b08370002c0b34000b03ad0002c0adc000b02430002c0624000b03fb0002c001c000b03870002c1f7c000b085f0002c0e0c000b02730002c0974000b037f0002c0dec10150003841b8000e071e0003819c8000e0fd2000381c98000e10d2000382168000e06760003800180016000a000982e3800260fa6000980f8800260c26000980ed800260ae2000982f5800260426000980e58002600d600098005800260012000d814b800361062027a8004c07c4001305eb0004c1f4c001307e90004c0e2c001306330004c119c001303890004c0e14001303810004c0df4001303790004c1854001303910004c0e340013000d0004c0314001300090009c09ac002702650009c09a4002706610009c0ec40c8d000983f4800260fa6000980068002603e2000982f580026072200098185800260c2a00098083800260026000980048006608260019800e8006605e20019833d800660c220019802b8006601020019828380066093e07328009c07c4002705eb0009c0e2c002706330009c119c002700e30009c03a4002700ef0009c004c00330413000cc16cc003302b3000cc0ac4003301e103e84004e0fa6001381548004e054e001381528004e03c207d08004c0e44001307e90004c00340013004f0004c041c0013038b0004c18cc001304670004c0e24001303850004c0e040013037d0004c0c2c001306150004c0024002702a30009c0edc0027028d0009c092c002705870009c0064002703af0009c015c002703eb0009c1bc4002703730009c0e7c0ce5000d830a8003602da015e8005c1fa40017006b0005c0e2c001706330005c119c001703890005c0e14001703810005c0df4001703790005c1854001702330005c08b4001702350005c1f0c0017023b0005c08e4001702370005c0ec40017003d0005c0dd4001703a100e4400160006000581c98001610d20005819d80016085a000583f48001607160005841b80016071e0005819c800160452000581c880016000a000b81098002e06d6000b83078002e0be2000b80138002e0352000b80d68002e0016000d80068004e059e001381ce8004e05120013813a8004e0d2e001380838004e07f6001381c38004e0706001381bf8004e0026001f81088007e003e0021814f800860f12002183c8800860596002180128008601c60021808b80086097e0356800fc000c003f0005000fc0e3c003f0339000fc21a4003f042d000fc0e4c003f033b000fc0dac003f0213000fc183c003f000b000fc0034003f05f1000fc06a4003f07e9000fc0a24003f01ad000fc09d4003f0013000fc0e2c003f02cf000fc0e74003f0697000fc08a4003f0837000fc009c003f0615000fc0e34003f0307000fc028c003f01b7000fc007c004300e30010c03bc004302cb0010c1c7c057d001f81c88007e009e001f80838007e071a001f80628007e0616001f81148007e0bda001f800f80086044600218226800860bae0021808881a32003f0391000fc0e34003f00c5000fc013c003f0107000fc17b4003f030b000fc1344003f04d5000fc081c003f01f5000fc1f9c003f05ef02eb4004e0fd2001381c58004e059e001381ce8004e0d2e001381fd8004e070e001381c18004e06fe001381bd8004e0722001380278004e0452001381c78004e06720013841b8004e004e001380838004e071a001380628004e0426001381858004e0c2a0013800d8004e0132001380318004e0e1e001383868004e058a001382618004e0b960013800f8004e0bda001382f78004e0e3605d68006c002c001b00030006c21a4001b038f0006c0ce4001b00050006c084c001b05f10006c06b4001b01a90006c08a4001b07e90006c20dc001b060f0006c009c001b042d0006c0e4c001b033b0006c0dac001b038b0006c18cc001b00f30006c02a4001b072d0006c029c001b00a10006c0dfc001b03830006c0e1c001b000d0009c004c0043002f0010c09a4004302950010c041c004300330010c1e24004306df0010c0534004306b10010c0aa4004302a50010c0364004301170010c00c4004303570010c04bc01bd001381148004e071e0013819c8004e0e5a001381bf8004e0706001381c38004e0142001380548004e0426001383f48004e0716001383198004e08ce001381c48004e070a001381c08004e106e0013830a8004e04d6001381dc8004e0132001383948004e0e1e02b28006c09fc001b027b0006c208c04f9) (ReplayFast.packedGroup 3 0xcd000cc03240033046b000cc0e2c00330633000cc185400330391000cc0e3400330257000cc17340033067b000cc17dc0033003f000cc0dfc003305f5000cc0e0c00330387000cc18140033036f000cc106c0033005103ec4004e001a001381228004e0fbe02888006c082c001b03910006c0e4c001b034f0006c0e2c001b000b0006c1f7c001b02510006c09fc001b028b0006c0e541029000b81058002e08d6000b81c68002e060a000b81c88002e0726000b81a78002e0716000b83198002e08ce000b81c48002e070a000b81c08002e06fa000b81bc8002e0c2a000b81178002e0f6e000b81168002e046a000b81238002e0476000b81bb8002e0f76000b81d88002e072a000b82528002e06f6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xcf000fc0184003f05a3000fc034c003f04a5000fc062c003f0163000fc04b4003f00d5000fc0324003f0615000fc10ac003f06bb000fc0074003f0677000fc0e1c003f0383000fc0dfc003f037b000fc0ddc003f06d7000fc17dc003f003f000fc02c4003f031d000fc18a4003f0115000fc03dc0a69001d80a3800760262051a800cc08140033) (ReplayFast.packedGroup 1 0x3f046b000fc0e44003f030b000fc0e34003f0305000fc0e4c003f034f000fc031c003f))))
def a19 : List (Nat × Nat) := [(1,0xe203f81f20f204901f4080020), (2,0xe203f81f20f207802b812407d03000c0052020), (4,0x3880fe07903c015c09c04c02480fa06102080c0052020), (5,0x38812e09404601fc0f2057026012409004001f80e204101800a4040010), (6,0x71025c12808c03f81e40ae04e826012408003f01c4082030014808003c010), (9,0x71025c12808c03f81e40f0057027413009204001f8082030014808003c010), (12,0xe205041fc0e005702600fc06102080b804001f), (14,0xb802000e206702800c005e029), (15,0x76a0e202600fa071030814008203001780a404001f)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2581c680096060a002581c980096069e0025806380096030200258114800960c2a00258397800960fd2002581c5800960c6600258233800960712002581c2800960702002581be8009606f2002581c780096004a002783c78009e0fc20027822e8009e0462002781338009e06ee002781bd8009e06fe002781c18009e070e002784088009e04d20027819e8009e038a002781988009e100a002784038009e04de002780828009e0276002780738009e1026002782d08009e0dfe06a48012c062c004b046b0012c0e44004b030b0012c0e34004b03050012c0e4c004b034f0012c031c004b01810012c034c004b00c90012c032c004b08370012c08a4004b06150012c041c004b07b10012c1a6c004b04a10012c0e54004b001f0012c0e1c004b03830012c0dfc004b037b0012c0ddc004b06d70012c1f3c004b02e10012c182c004b05910012c2034004b05510012c04e4004b00bd0012c175c004b048701aa4007e0302001f81c88007e0bfe001f81148007e0726001f81a78007e0d36001f80658007e0f62001f80968007e01aa001f82358007e071a001f81828007e0c66001f81858007e0856001f83fe8007e0d9a001f83f58007e00ce001f80b3802c20013018b0004c0324001300cb0004c0e44001303930004c0d3c001307e90004c0e2c001306330004c08a40013038d0004c095c001305cd0004c09ac001302e10004c1a740013037f0004c1a6c001305510004c0e0c001305bb01c34001e000a000780018001e08d6000781c88001e0616000781c68001e060a000781c98001e069e000780638001e0302000780658001e04520007830a8001e0e5e000783f48001e0716000783198001e106e000781668001e075a0007815b8001e04860007814e8001e0312000781fd8001e000e000981c3800260fbe00098427800260706000981398002604ba000984358002606fe000983d8800260d36000981bd800260bae0009840682022000b00030002c11ac000b03910002c0c2c000b038d0002c0c14000b03930002c0d3c000b00c70002c034c000b00cf0002c08a4000b06150002c1cbc000b07e90002c0e2c000b06330002c119c000b03890002c0e14000b03810002c0df4000b03790002c0e3c000b020b0002c00140013018b0004c0024003f001f0012c1adc004b08670012c0914004b07b70012c08b4004b02350012c091c004b023b0012c1f1c004b03770012c1eec004b03b10012c0e54004b04a50012c0dec004b05a30012c0dd4004b037f0012c0e84004b03830012c0e1c004b03fb0012c19dc004b04870012c16b4004b047d0012c0bcc0905001f80018007e000a001f80c58007e08d6001f81c88007e0616001f81c68007e060a001f81c98007e069e001f80638007e0302001f80658007e0fd2001f81c58007e003e002580128009e059e002781ce8009e04ea0027834b8009e009e002783d8816da004b018b0012c11ac004b03910012c0c2c004b038d0012c0c14004b03930012c0d3c004b00c70012c0604004b00d30012c033c004b00cd0012c032c004b07e90012c0e2c004b06330012c119c004b03890012c0e14004b03810012c0df4004b03790012c1854004b00230012c0184004b04a50012c168c004b00250013c1f84004f02770013c0994004f03770013c0e54004f03b10013c0dec004f06470013c0dfc004f03830013c0e1c004f03fb0013c19dc004f04870013c16b4004f047d0013c0bcc0905002581c880096061600258114800960726002581c680096020e00258027800960882002583d880096094200258247800960b0e002582de800960b5a0025816e800960d3e03d08011c11ac004703910011c0e4c0047034f0011c1fa40047038b0011c18cc0047038d0011c17340047026b0011c0dfc0047004f0011c0e0c004705bd0011c1ff4070d001f80048007e0006001f80028007e0316001f82358007e0722001f81858007e071a001f81828007e0726001f81a78007e018e001f80c08007e019e001f80658007e0452001f830a8007e0e5e001f83f48007e0716001f83198007e08ce001f81c48007e070a001f81c08007e06fa001f81bc8007e0016001f80308007e001e001f842f8007e0c3e001f83618007e06ee001f80838007e06f6001f82478007e06fe001f83168007e0706001f81c38007e0512001f82ff8007e0b5a001f8099819da001f018b0007c0604001f012d0007c0354001f00cb0007c0e44001f03930007c0d3c001f06330007c119c001f03890007c0e14001f03810007c0df4001f03790007c08a4001f06150007c1ecc001f07c30007c0dcc001f01070007c1ec4001f069b0007c1a94001f04950007c114c0a65000b811d8002e10be027e8004c000c001300050004c062c0013020b0004c11ac001303910004c0c2c0013038d0004c0c14001303930004c0d3c001300c70004c04b4001300d30004c033c001300cd0004c0324001302290004c18540013072f0004c1fa40013038b0004c20dc001300090005c004c001700190005c01840017000b0007c097c001f024d0007c0a4c001f02cf0007c0e74001f05f70007c00fc001f08170007c1a5c001f05f50007c107c001f003b0007c175c001f05c50007c0ffc001f01150007c03dc001f000f000fc14cc003f0535000fc04140a79000b81c68002e0fd2000b841b8002e0006000b82358002e0722000b81858002e060a000b81c98002e069e000b80638002e0032000b80308002e040a000b819f8002e0316000b81058002e02c6000b806a8002e01a6000b80688002e019e000b80668002e0192000b81148002e0c2a000b83978002e0716000b82158002e0016001f82528007e0b3a001f82d18007e002e001f80c78007e003e002380738008e00420023833b8008e0f96002382f38008e007e0023840b8008e0bea0023820f8008e01620023801c8008e0d660023818e8008e079e002381758008e0832002380a7818b2004304ad0010c051c004301310010c16b40043020d0010c1474004302070010c088c09a5) (ReplayFast.packedGroup 3 0x23015c4007e0006001f80c58007e0452001f830a8007e0722001f81c98007e069e001f83978007e0fd2001f81c58007e0c66001f841b8007e0016001f80138007e06f6001f81bf8007e0706001f81c38007e07f6001f831a8007e0d2e001f81ca8007e0052001f81ce8007e020e001e8014c08c40053085f01314009e0c2a002781bb8009e0ba2002783e78009e109e061e8012c062c004b046b0012c0e44004b030b0012c0e34004b03050012c0e4c004b034f0012c031c004b00c90012c032c004b07e90012c0e2c004b02290012c0024004b00250013c097c004f02cf0013c0e74004f02750013c0b84004f069d0013c1a5c004f069b0013c15440bad002580c58009608d6002581c8800960616))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2670017c1b94005f026d0017c03b4005f05fb0017c1aec005f06a50017c0454005f00f5029a400b60302002d8069800b60196002d81c8800b60616002d81c9800b6071a002d8083800b6009e002d83d8800b60942002d82c3800b60bfe002d82db800b6072a002d8181800b60842002d829c800b60272002d805f800b6095a04688011c1fa40047) (ReplayFast.packedGroup 1 0x16c062c005b046b0016c0e44005b030b0016c0e34005b03050016c0e4c005b034f0016c031c005b012d0016c1fa4005b038b0016c1854005b002d0017c1174005f))))
def a20 : List (Nat × Nat) := [(2,0x7101fc0f907903c015c09203e80c0052020), (3,0x7101fc0f907903c015c09203e8180060020), (4,0x7102820fe057027013007d030810405c020), (5,0x7101fc0f907902b813209203f00b803c010), (7,0x1da838814104e02400fa0610208098040010), (15,0x7102820fe07c83c81e00ae04e026412407d03080a004001e), (16,0x5c025c12805e02b815a08c04001c40ce03e01b80c005e029), (17,0xe204781fc0f005702700fa06102080b804001f), (18,0x3880fe07c83c81e00ae04e02600fa06102080c0050020), (19,0x5f80e203e41e409904900a003c010), (20,0x7101fc0f9079027013209203f0078038010), (22,0x1c408003f81f20f2057027013207d038818408203001780a004001f)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1810011c032c004706150011c008c005b03870016c0e0c005b037f0016c0dec005b03770016c174c005b06d70016c1f84005b013d03054008e0316002382358008e0722002381858008e071a002381828008e0726002381a78008e018e002380c08008e025a002380648008e0196002383f48008e0716002383198008e0452002384138008e04d20023812a8008e0f620023834d8008e0d9a05fc8003c0604000f00d10003c033c000f02290003c1854000f03910003c0e4c000f034f0003c1cbc000f030b0003c0e34000f02cd0003c090c000f01890003c1fec000f081b0003c0a74000f02ab0003c04f4000f02f10003c112c000f06210003c16b40d9100058114800160c2a000581c88001607260005800180016069e00058397800160fd2000581c580016106e0005811280016071e000580028001e000e00238011800b6005a00318433800c60d6e00318122800c60f6e0031811d800c60466003181bb800c60062003b81bd800ee070e003b81c180dfa005b03930016c008c005b033f0016c000c005b00070016c062c005b046b0016c0e44005b030b0016c0e34005b03050016c0d3c005b00c70016c04b4005b00cd0016c0324005b02290016c1854005b072f0016c1fa4005b038b0016c00b40077025f001dc0b3c0077039d001dc091400770697001dc1f7c00770289001dc17dc0077003f001dc17d4007705d7001dc16f400770551001dc00d400770201001dc07ec0077021b001dc0414007704ff001dc06440589002d83f4800b6106e002d8001800b60452002d830a800b60722002d81c9800b6069e002d8397800b608d6002d8185800b6071a002d8182800b6018e002d8003800b60046002d8012800b6067e002d80c5800b6000a002d80c0800b601a6002d81c5800b6071e002d819c800b6044a002d8016800ee0066003b8018800ee070e003b81c1800ee06fe003b81bd800ee06ee003b82e8800ee0dae003b83e7800ee0072003b801d8011e06360047818f8011e0942004782a28011e020a004782e98011e0baa004780e28011e0e0a0806801dc0e340077046b001dc0e440077030b001dc0c1400770393001dc0d3c007700c7001dc0324007705f7001dc185400770229001dc1cbc00770387001dc0e0c0077037f001dc0dec00770377001dc1f3c0077033f001dc062c00770181001dc0344007707e9001dc0e2c0077042b001dc00ec008f021b0023c0414008f05d50023c0644008f003d0023c1a7c008f00450023c174c008f013d0023c112c008f06210023c18ec07a1004582e880116071e0045819c801160c2a004580e2801160e0a0806801ec0334007b00c9001ec16f4007b0551001ec0804007b01fb027f400ee0302003b8096800ee0616003b82ff800ee006a003b8314800ee0642003b809c8108200730393001cc0cfc0073038d001cc16a4007304ad001cc174c0073020d001cc063c0fb50035808a800d601ee05328018c00cc006306330018c18d4006303950018400ce031600338235800ce072200338185800ce071a00338182800ce0726003381a7800ce018e003380c0800ce025a00338066800ce062200338189800ce02d60033835d800ce020200338029800ce0222003383ee800ce0c12003382c4800ce01da00338070800ce0bfe0033820d800ce0a660033801a800ce09e20033807f814ea006303fb0018c08140063018b0018c11ac006303910018c0c2c0063038d0018c0c14006303930018c0d3c006300c70018c0604006301630018c0354006300d30018c0334006306330018c00c4006701050019c040c006705bb0019c0dbc006705bd0019c00ec006700350019c02f4006700c10019c12b4006704170019c19dc006706b10019c121c0067058b0019c10ec0067051d0019c13ac006700ed0019c04dc0a7d00318235800c6071a00318182800c60c66003181c8800c6061600318215800c60726003182ff800c60fd600318033800c6095a00318363800c6017e003182dd800c6064605388016c08a4005b06150016c0e44005b03930016c000c005b034f0016c1cbc005b07e90016c0e2c005b06330016c00bc005b03770016c0dec005b037f0016c0e0c005b03870016c18d4005b03950016400be0c2a002f83e7800be0fbe061e8016c1fa4005b08370016c000c005b02290016c1854005b03910016c0e4c005b034f0016c1cbc005b046b0016c0c2c005b038d0016c0c14005b00c70016c0094005b033f0016c062c005b01810016c034c005b038b0016c2044005b002d0017c0404005f043d0017c1f74005f05ff0017c1fac005f02230017c12b4005f020d0017c00bc006302370018c08e40063023f0018c0cc4006301970269400be0726002f819f800be0fbe002f813d800be04fa002f82c980a0a005b00030016c11ac005b07e90016c0e2c005b08370016c08a4005b06150016c0e44005b03930016c0d3c005b072f0016c0c2c005b038d0016c0c14005b00c70016c0094005b018b0016c2044005b02030016c0604005b00d50016c034c005b00c90016c00b4005f022f0017c1ecc005f02390017c0dcc005f002f0018c086c006301050018c040c0063023f0018c1a94006301970018c1544006301fb023a400be0722002f8185800be0c2a002f81c9800be071a002f82ff800be0fd6002f8033800be095a002f83f9800be017e002f8352800be064605388016c0e4c005b033f0016c0e2c005b06330016c0e3c005b03390016c0e34005b07df0016c0944005b027b0016c09f4005b05c30016c0714005b03310016c063c005b01f30016c10cc005b04f30016c1364005b01b90016c079408490025811d800960032002583ef809fa004700030011c001c0047018b0011c0014004708370011c0e44004703930011c0d3c004702290011c13e40047046b0011c0c2c0047038d0011c0c14004700c70011c0604004700cd0011c032c004707e90011c0e2c004700250011c007c004700230016c00b4005f02cf0017c0e74005f02750017c1a5c005f004f0017c1ec40b6d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xcf0016c032c005b02290016c1854005b072f0016c1fa4005b038b0016c00a4005b01070016c1284005b048f0016c17fc005b03950016c16b4005b07eb0016c0e1c005b03830016c0dfc005b037b0016c0ddc005b07cf0016c217c0c3d002380c58008e08d6002381c88008e0616002381c68008e060a002381c98008e069e002380638008e0192002380658008e0fd2002381c58008e0c66002382338008e0712002381c28008e0702002381be8008e06f2002381148008e0c2a00238011800b61036002d8117800b60f66002d83e1800b605c2002d834e800b606e6002d834d800b60aa206a48011c062c0047046b0011c0e440047030b0011c0e34004703050011c0e4c0047034f0011c031c0047) (ReplayFast.packedGroup 2 0x318235800c6072200318185800c6071a00318182800c60726003181a7800c6018e00318066800c60fd2003181c5800c60c6600318413800c604d200318027800c60b7a07fc8016c000c005b018b0016c11ac005b03910016c0c2c005b038d0016c0c14005b03930016c0d3c005b00c70016c0604005b))))
def a21 : List (Nat × Nat) := [(2,0x3880fe07c83c81e00ae04901f4060020), (3,0x38814107f03e41e40f007002bc12407e03e8180082030), (17,0xe203f81e40e0057827013009203e81c40c204101800a4040010), (18,0x7102820fe079038015c09d04c02480fc06102080b8040010), (22,0x3880fe07c83c813809904901f40e206101800a404001e), (23,0x17403880f204e824803c010), (24,0x6af0e203f815809c03e81c40c204101800a404001f), (25,0x7100fa07803881840b604101800bc04001f), (26,0xb002000c205c02b808003e019), (28,0x2fc071025c0ae054827412207103380f806002f), (30,0xa0837017809d04601840ae03e01b808003e019), (34,0x5f80e203e41e40cd05e02b4122028)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x49b001dc03b400770727001dc10f4007705bd0351400b60c2a002d83db800b606ee002d81bd800b606fe002d81c1800b6070e002d83d9800b606e6002d80c5800b608d6002d81c8800b60616002d81c6800b6060a002d81c9800b6069e002d8063800b60302002d8067800b6019a002d83f4800b60716002d8319800b60452002d81c7800b6104e002d811c800b6005a003b801d800fe0c0a003f8352800fe06d2003f835d800fe0892003f821e800fe015e003f80a9800fe0602052e801dc0e2c00770247001dc0e5400770391001dc0c2c00770615001dc0e4c0077038d001dc040c007705ab001dc17fc007707eb001dc04ec0077021f001dc16b40077023f001dc081c0d81002d81c9800b6067e002d83f4800b60722002d8185800b6071a002d810a800b6022a002d82de800b60402002d8060800b60aaa002d811f800b6032e002d8371800b609fe002d80f180d02000300230000c000c000307e90000c20dc0003046b0000c0e440003030b0000c0e34000303050000c0e4c0003034f0000c031c000300050000c001c0003018b0000c0604000300c90000c08a4000306150000c1cbc0003038b0000c18cc0003038f0000c0ce4000300010016c00b40077022f001dc1edc00770237001dc0ddc00770823001dc0dec00770239001dc0dfc0077013d001dc20ac00770383001dc10f4007705ab001dc1544007705bb01c3400b60006002d80c5800b60302002d8064800b60fd2002d81c5800b60c66002d8233800b60712002d81c2800b60702002d81be800b60722002d8185800b60452002d81c6800b60ff6002d840d800b60fbe002d82e8800b60b92002d8129800b604f6002d81bd800b6027a002d8415800b606fe002d821e800b610ba002d81c380e0a000303930000c008c0003033f0000c000c000307e90000c20dc0003046b0000c0e440003030b0000c0e34000303050000c0d3c000300c70000c0014000300070000c062c0003038f0000c0754000301810000c033c000300c90000c08a4000306150000c1cbc0003038b0000c18cc000304670000c0e24000303850000c0e040003037d0000c0de40003047b0000c0004005b022f0016c1ecc005b07b70016c091c005b03730016c0ddc005b03950016c0dec005b037f0016c0e0c005b03870016c209c005b02390016c06dc005b08250016c1f1c005b019d0016c074c005b02270016c00b400770551001dc00c4007706a5001dc040400770449001dc17fc007707eb001dc0c040b5900318081800c6064605388016c0bfc005b03030016c16b4005b06b10431400060416000180c58000608d6000181c8800060616000181c680006060a000181c980006069e0001806380006030200018066800060fd20001811480006071e0001840d800060fbe0001840f800060002002d835d800b60bea002d8224800b6087a002d80a9800b6015e002d8180812a20003018b0000c11ac000303910000c0c2c0003038d0000c0c14000303930000c0d3c000300c70000c0604000300d10000c033c000300c90000c1fa40003038b0000c1854000300010016c0e1c005b03830016c0dfc005b037b0016c0ddc005b05d30016c1b5c005b013d0016c0bc4005b082b0016c1264005b06210016c17dc005b06d50016c16b4005b055103144000608d6000181c8800060616000181c680006060a000181c980006069e0001806380006019a00018064800060fd2000181c5800060c6600018233800060712000181c2800060702000181be800060c2a0001831f800060c6e000184138000604aa000181db800060bee0001842e800060b86000181d7800060b7600018171800060002002d81b9800b60b7a002d81cf800b600a204448011c0014004700030011c11ac004703910011c0c2c0047038d0011c0c14004703930011c0d3c004700c70011c08a4004706150011c1cbc004707e90011c008c005b02450016c1fec005b081b0016c2064005b081d0016c097c005b085f01444008e0006002383f48008e106e002382358008e0722002381858008e071a002381828008e0726002381a78008e018e002380028008e000e002380c58008e0302002380968008e0196002381148008e0c2a002383978008e0716002383198008e08ce002381c48008e070a002381c08008e06fa002381bc8008e0046002d8016800c60062003b83d9800ee0f86003b811b800ee06e6003b8083800ee0f62003b834d800ee0dbe003b8352800ee047a003b80768153a0063002d0018c032c006300030018c1fa40063038b0018c18cc006304670018c0e24006303850018c0e040063037d0018c0e44006307fb0018c206c0063085f0018c099c006305c90018c09ec006301070018c20ac0b0d002d8001800b60316002d8064800b60196002d8114800b60c2a002d81c8800b60726002d81a7800b60e5e002d83f4800b60716002d8319800b608ce002d81c4800b6070a002d81c0800b606fa002d81bc800b6071a002d8016800c6045e003183d9800c60f8600318170800c60d3a003181b9800c60d36003182a881a92005b018b0016c0604005b00cb0016c0e2c005b06330016c119c005b03890016c0e14005b03810016c0df4005b07fb0016c206c005b02670016c1724005b02530016c04f40c15002380018008e0fd20023841b8008e08d6002381c88008e0616002381c68008e060a002381c98008e069e002380638008e000a002380038008e0316002380c08008e019a002380658008e04520023830a8008e0e5e002381c58008e0c66002382338008e0712002381c28008e0702002381be8008e06f200238011800b6005a00318018800ee1036003b83d9800ee0f86003b81b9800ee0f62003b834d800ee009e003b82de81a920063018b0018c11ac006303910018c0c2c0063038d0018c0c14006303930018c0d3c006300c70018c0604006300d10018c032c006306150018c00c400770387001dc0e0c0077037f001dc0dec00770377001dc174c007707e1001dc20ac0077049b001dc041c0a15) (ReplayFast.packedGroup 3 0x18002800060046000180008001e049a000781498001e059e000781ce8001e048a0007834b8001e0ff60007840d8001e10ce000783ef8001e07f60007814f8001e055a0007812f8001e0512000781c38001e1052000781c18001e073e000781bf8001e06e6000781bd8001e06ee03ae8000c008c000300030000c1fa4000308370000c11ac000303910000c0c2c0003038d0000c0c14000303930000c0d3c000300c70000c0014000300070000c062c000301810000c0344000300cd0000c08a4000306150000c1cbc0003038b0000c0e3c000303390000c0004005b08670016c1adc005b032b0016c091c005b02330016c00b400770237001dc208c007706df001dc08e40077023d001dc04f40077))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd30002c10ac000b00610002c2024000b05d70002c0c8c000b01090002c1694000b046d0002c1524000b00bd0002c0bcc000b046f0002c12440889000180018000608d6000181c8800060616000181c680006060a000181c980006069e000180638000601a20001806780006019a000180648000604520001830a800060e5e000183f4800060716) (ReplayFast.packedGroup 1 0xb046b0002c0e44000b030b0002c0e34000b03050002c0e4c000b034f0002c031c000b00cb0002c1a74000b))))
def a22 : List (Nat × Nat) := [(0,0x1c407f03e41e40f004901f4060020), (2,0x6ec2aa071013007d02080c005e0290100074032014), (24,0x5f010007d03d01840aa03c)]
def s23 := carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits4 (runProg 6 (evenMask 34) (s22,get4 s22 0) p22).1 a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step22 {f : Nat → Bool} (h : Good4 f s22) : Good4 f s23 := splice4 h ok22

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p23 : Prog := ReplayFast.packedGroup 1 0x2382a48008e017a0023816c8008e088a002382488111a000f046b0003c0e44000f03930003c0d3c000f038d0003c010c000f08090003c1584000f02090003c07cc09e9
def a23 : List (Nat × Nat) := [(3,0x38814107402e01600a904c015c0820300100074032014), (17,0xaa812e08e030017609802e010407c03c01d80e006e030017809404001d00d806402800d)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1089 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1089 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1089 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1089 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1089 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1089 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1089 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1089 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1089 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1089 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1089 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1089 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1089 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1089 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1089 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1089 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1089 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1089 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1089 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1089 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1089 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1089 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1089 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1089 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1089 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1089 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1089 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1089 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1089 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1089 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1089 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1089 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1089 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1089 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1089 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1089 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1089 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1089 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1089 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1089 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1089 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1089 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1089 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1089 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1089 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1089 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1089 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1089 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1089 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1089 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1089 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1089 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1089 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1089 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1089 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1089 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1089 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1089 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1089 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1089 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1089 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1089 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1089 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1089 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1089 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1089 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1089 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1089 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1089 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1089 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1089 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1089 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1089 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1089 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1089 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1089 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1089 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1089 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1089 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1089 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1089 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1089 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1089 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1089 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1089 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1089 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1089 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1089 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1089 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1089 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1089 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1089 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1089 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1089 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1089 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1089 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1089 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1089 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1089 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1089 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1089 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1089 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1089 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1089 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1089 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1089 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1089 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1089 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1089 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1089 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1089 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1089 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1089 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1089 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1089 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1089 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1089 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1089 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1089 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1089 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1089 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1089 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1089 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1089 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1089 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1089 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1089 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1089 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1089 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1089 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1089 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1089 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 33, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1089 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<8481) : outRef i%2≠0 → outRef i/2<1089 ∧ newAt (outRef i/2)=i := by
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
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<8481 → wantedMask (newAt (0+i.val))=get4 s24 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<8481 → wantedMask (newAt (64+i.val))=get4 s24 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<8481 → wantedMask (newAt (128+i.val))=get4 s24 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<8481 → wantedMask (newAt (192+i.val))=get4 s24 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<8481 → wantedMask (newAt (256+i.val))=get4 s24 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<8481 → wantedMask (newAt (320+i.val))=get4 s24 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<8481 → wantedMask (newAt (384+i.val))=get4 s24 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<8481 → wantedMask (newAt (448+i.val))=get4 s24 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<8481 → wantedMask (newAt (512+i.val))=get4 s24 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<8481 → wantedMask (newAt (576+i.val))=get4 s24 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<8481 → wantedMask (newAt (640+i.val))=get4 s24 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<8481 → wantedMask (newAt (704+i.val))=get4 s24 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<8481 → wantedMask (newAt (768+i.val))=get4 s24 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<8481 → wantedMask (newAt (832+i.val))=get4 s24 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<8481 → wantedMask (newAt (896+i.val))=get4 s24 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<8481 → wantedMask (newAt (960+i.val))=get4 s24 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<8481 → wantedMask (newAt (1024+i.val))=get4 s24 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 1, newAt (1088+i.val)<8481 → wantedMask (newAt (1088+i.val))=get4 s24 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1089) : newAt i<8481 → wantedMask (newAt i)=get4 s24 i := by
  by_cases he0_9 : i<576
  · by_cases he0_4 : i<256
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
        · have h := newPg3 ⟨i-192,by omega⟩
          rw [show 192+(i-192)=i by omega] at h
          exact h
    · by_cases he4_6 : i<384
      · by_cases he4_5 : i<320
        · have h := newPg4 ⟨i-256,by omega⟩
          rw [show 256+(i-256)=i by omega] at h
          exact h
        · have h := newPg5 ⟨i-320,by omega⟩
          rw [show 320+(i-320)=i by omega] at h
          exact h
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
  · by_cases he9_13 : i<832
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
    · by_cases he13_15 : i<960
      · by_cases he13_14 : i<896
        · have h := newPg13 ⟨i-832,by omega⟩
          rw [show 832+(i-832)=i by omega] at h
          exact h
        · have h := newPg14 ⟨i-896,by omega⟩
          rw [show 896+(i-896)=i by omega] at h
          exact h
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

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
