import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
  let v : Nat := (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then 0x7fe093e3aa4937807e0041bc473735d472e3958f5b39050173934f4a80760027fd5fdf0c28e9d0a0ce998005ff47f7815e359815c358cc252308a5c22208872df48a0227ca4121d9fdd7f7030124c827624b827424ac8c408081541c781521c6813f09703080304250093420402d8130 else 0x3db8f733de149d823e07d39a4e6739b0e6e8176037809200a7f9952930e952a54b15857e64ba12ec94f82eb5574566a07029e4a7e524e07a7ea48e023948e7509dfa87e59423523d41b50694e950654e67e9c28d50f9f944e66050812203e80ce0218019ff97f8cbc7413cbd94542005) else (if page < 3 then 0x67759ed6261bb262518926ea5b2f5f55b266c89958655595665499515f0988163f18f863c98f35d6987760f583860dd7505edd7b64d393514d5e0ae8292061815e04f80ee028803a0007fa95ba56f55bf48d5237490d16845b605e80e20257ff5fe754c553258ed044541d6325932090 else (if page < 4 then 0x7ad1d167161efd7165f2570cdbf17b65bf67b6df286e51b9b7ac1ead7c69a4168eda3a68f9a3868fda3968f14cd53398a47af1e7476f9c1d75c9ba3492124a4931b1845cd17645c117245d5a2168b1a1b68bda1c68a9d276289d296281d2072adcd75f9dccf5f95cca67899f267659fb else 0x5c497025b5d6d35ad96b15a9d69759a565c5941643589160457055ae568159055a55385145434429d0493deceaf39ccd7d34c8c432ed0a8225108ee1cf46cc15d83b20c68293086c1697d3df527df9f537dfdf8c7839e0f7865da37c0df677609d817565ee07b8df6a7445d177ae1d14))) else (if page < 8 then (if page < 6 then 0x25dc97625c896e255895e254c949215c85f216c845211084b210883920fc83520d082120988171f487bd1ef07c01ee47b71ed07ab1ea87ae1e987a41e507971e487851de476d1d9474b19386521940646191464818b862718852e5187460517d85f917d05f3179c5d617645d416d1154 else (if page < 7 then 0x2d60b532d18b3d2d10b3b2cc8b312cd8b2c2cacb0e2bfcafb2be8af92be0af62b4cad22b58ad02b3cace2b2cac02afcac42af0abb2ae4aae2ac8aaa2a90a9f2a68a9d2a60a902874a252884a0c282ca1127fca0627f09d027309cb27289c927209a72648991265898c262897b25e897f else 0x3cbcf373cd0f203c7cf243c74f163c54f1a3c4cf123c34f0c3c0cef73b0ce1e388ce20385ce113840e15381ce0b380ce0237f0df937ccdee37a4de23768dd73758dd43748dd13740dad363cd8e3654d8a3384ce5338ccd93360cdb32c8cae324cc833208c853200c7f31d0c7631b4b4f)) else (if page < 9 then 0x55e557318e9564556cf6100048d5452c6c034a00e334900e23488c7731a46be034c6b803486b516ec5aa094424f091814004c812f04ac0c302e00ae176c27f09a415a83ee0f383a96dc5a856785a0567d59b95ec57995d657515ca530d48351d52f94bc12e14b7d2d2400cfff3fbcfe4 else (if page < 10 then 0x6984d444a7529c41a522a5c61f887e0df827e05c717dcdf657d71a6f7ce5f217c5538e77f5d4d76edaf06c35b036c1dcb65dfdcaf5df9cad5da9afc5da5afa61f17bc5d517515d357bf5d5d74b55896a05a7169b3ab0d7a4ec161b586563458c4cd45881618565c6c8557955c192559e else 0x551156f5388a2f21a1611589962d5855595556148816a168d591d648013410250596995a69dfa483ddb745097005bba0f983c60f083a60e8839e0e583920e3838a0e183820df83706675055ddc7071dc56d354e05ebde3a70e81a269c9e16698c911760c6dc5ccdc685c702ae1b78bff)))) else (if page < 17 then (if page < 14 then (if page < 12 then 0x1050765711060035915f5840e76001c87303e58b141c546132508f8599129f1bf90473d341ae83ac006000c38c6bc86cd30158280111c085df17422f55bcb61c0c4d1640015314c01316705931680028009c02600880161a606971a586941a70695402cf4138b53472a30c6631955fa else (if page < 13 then 0x3df0c0635316ed19a1a1a779404b54e80376ff0cea5815ee57e15e25291d85d1b558345a2cf3f2f604c62d99e396e2d04d04059f97018b6e7394b8d771c8747b35af3265db59584886b3d00e2c30a18ae40717355cadd4061a86841b6c8e2739d03a7e1004978990bb5b1504c1c9cf3a else 0x5c95ef578c9dc6784c13d2fb55b967fdf3106d515d33a46864870cf80b0a0f439f937633b9a29392cd0840392215a0d3fa403c24b0a0004a352c369340c9026b9d03c01a0bce69b504e0d91c6976c5c6a6989716687487575883602ee4889583e0ed095579b5e70a3121a97666521942)) else (if page < 15 then 0x2ff0cf234142d907141c10b792984a643340ce507241ad06c0cc419a197c1960abc67e0ae17fc774981e786ddd66bd5efb0685e4c75b181d606d8e861c9d1c7388231045c1187775e22789d80308c19315fcd9407301c030b9180560357f75fc98af5fc57f5601de3864d592e64e9ce9 else (if page < 16 then 0x8ece8e35589201c386822fdd292711588c7590c865bac0db4259b485ff58b978297e06229bc206997715ea98685d1186219f19d42f3419e3704dc221c188d29548bb19717db419067829a028109ad7b24a68b1f066000403d40f63790fca11e44784fc480f4a809e351b80432ff8c00 else 0x1bb8730227034055095c57c28f4238b900c4d21417538d4895228f4338bd4e455695964d2500d3658d9706d81b10a30b7719b8900226154055ad54723bc6e1195c6d00b006765d9026f38cc33c1b4ce3b33f827c1b9c8780398f4f62b0d3a19f41c76180cef21b48723548d0f3a2091b))) else (if page < 20 then (if page < 18 then 0x163db9528b1155274ce21583594a295ca2833e48b62744b0100cd53b694c16a6e709a8579d4d9503cceb35146555aa20f55c6dd185e48d6b5818d0c2edd93f53294cb54f0b71404153f550554c2d85dd17635c980b4834e2e981b21b4488222646e61b8068577643454a6c1426bb81d1 else (if page < 19 then 0x19b4bec07701125f38eaa2901b6167c12f527ec762311c7832a2ce09287c1a557e0ab0778875a5c0ddb8376cbab552dc204b152f2584c1b464f95e11769d7621995c32dc895b195178e2e5ca0d5744b402118b413fac63c3cc45ba00b402e38488bf221953e59f0ced3850ccd83c8195 else 0x19586fd2fe1aea1bb17f969dc2212ef84130f943ff2d546c166819a119ac86002d088e09b00892250890056508966e98bd19bd9b066c999f66e199e66dc223653591f08917082ebd9f7696d9ac02149d667419a527198b8087c8b0676071d22d065908758d45355a0b66a8e3535dcd76)) else (if page < 21 then 0x7024c2922696f075e4c3730d525b3d759e568d13541b8899367798b541c106f304109541b8e476479d6b233d9ef67b99da1ebcc232a20e465a0160e1e1cd7830887451d008a31dfc10009c889634048c73644e265f05a753db19ad2de98f066d46ed2de4a8667819b9390c1e483b8cec else (if page < 22 then 0x28d0a35292c6e33500a4a4dcc88d22b9a762290ec523406b61b687312b156db01300dd23488c92ed505d02e88dd22a480720eca4c1ba422a28fcf3b66f495134a48850f883e321e889e227457a2228a5221f48812935a7422448b3359cb6b21f0e4a23c8a65487cb6a1b3c8ad22c48ba else 0x20fc257cb742db4b7328e8f3c4dd0b7b303c0d9)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then 0x65ca0ce833a0ce833a0ce833a0ce833a0ce087e0ce384887f21f4a92833a0ce833a0ce66c4e148338a91089089c8338f3609f99bb229887235b486b8338898560e0ce5f3d9938338be729840fe1cf0880743086c44d00002f9087e225c86d2d5997822303e222e826d09b88bb226d349 else 0x833a0ce8339663833a0ce8339988833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce3a660ce833a0ce833a0ce833a0ce83395b755b0ae43b1ce9a8338b301ce073f833a0ce833a0ce833a0ce3a6c7c883389e6833998f3bb60ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce) else (if page < 3 then 0x833a0ce833a0ce833a0ce8339dd9833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce23fa0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce83386ef833a0ce833a0ce833a0ce else (if page < 4 then 0x8339976833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce418e0ce833a0ce833a0ce8339789833a0ce05660ce833a0ce else 0x833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce0f9a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce))) else (if page < 8 then (if page < 6 then 0x833a0ce833a0ce833a0ce833a0ce833a0ce83395b5833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce8338a1a833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce else (if page < 7 then 0x833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce83395e1833a0ce else 0x833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce)) else (if page < 9 then 0x833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce else (if page < 10 then 0x833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce236e0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce else 0x833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce)))) else (if page < 17 then (if page < 14 then (if page < 12 then 0x833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce else (if page < 13 then 0x833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce else 0x833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce)) else (if page < 15 then 0x833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce else (if page < 16 then 0x833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce else 0x833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce))) else (if page < 20 then (if page < 18 then 0x833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce else (if page < 19 then 0x833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce else 0x833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce)) else (if page < 21 then 0x833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce else (if page < 22 then 0x833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce else 0x833a0ce833a0ce833a0ce833a0ce833a0ce833a0ce)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then (0x27611dbb03d80ec0377607b01d80aeec07602b00dcdc2533708fcd80ec03e01c00dc06402600b5b81dc06e017b703b80dc04f6e037013805f88104062029e204101880b6080c405a029e204101880be080c405e0298203101780b65a12996847e5a11d968466d015809401bac07602d015f602d015802fb01780b40572908fca423b2908cee02f013801f380dc052027dc052027003ee02f014809e040c2041010e102080840338408202100ee101080740330404201d00ce1020808403f8404201f00cc1010807c0330404201f00ec201f00e80663e1198e8467a01b00a8036d80ec03e01bec03e01b005db01d8074037d807403600bec03e01d00de102c808403364032017004ee01f00b801eb80dc032017dc032017003ee01f00c805e7807c01e0079e01f007802e680b403a00db403a00d002cd01680340176807401a00b9202900c8026900c802400b48064012007,0xa8a0a740a450a1609e709d109bb0957092808f908ca089c086e0840081207e407b607a0078a0774075e0731070306d606a90693067d0667063a060c05df05b205830555052704f904cb049d046f0441041303e603d003ba038e03600333030502d802ab027d024f022201f401c7019a016c013e011000e300b50088005a002d0000) else (0x36819409a02de206d03280b7881b40d602de206d0358136d2151b4852f881a4092029d206502480a7881a40ca029e206903380a6c2141b084b6c2129b0847ec2119c205d02c81470817c0a2021c205f02c81470817c0ba051c205f02e8166be109fe05f027807ff81840be01ffe06102f813f0817c0ae01ffe06102f815ff81840be05bae851f081740aa01dc205d02d8077081740b604dac852eb210dc20590248067081640aa019c205902b8067081640ae049a88436a2109e20610288127881840a204de205102681270814409a049e2061028813e8813c09a049c205f028813e9610d9e04d025802ed813c09a04ba3842728134092045a084ee82137a084be8212da084a68211fa0847682119a0030008203e01e00e0060020a0030010004101f00f0070030a0030010004101f00f00700208203f01d80de7611f,0x9e209b409860958092a091408fe08d008a2087408460830081a080407ee07d807aa077c074e072006f206dc06ae06800652062405f605c805b2058405560528051204fc04ce04a004720444042e041803ea03bc038e03600332030402d602c002920264024e0220020a01f401de01c801b2019c01860170010c00a8004400160000)) else (if page < 3 then (0x28413e099048d0827c13a091db05d826c117b60bb04f826eec13e09b045dd827413608bbb04f8274137ae0b704f825edc13e097043eb82dc132097b704f826412fa20cf048823ec415e091047e782bc12208fcf04f824411f5e09f048823e7c12208f043cf824411e08bd1066824411b620ad04882368413a091046d6827412208d9d048823410b5a091046822f24152091044e48264122089a904c8244113920910448216a4122089043cc82441120878103881840830207f0308106040fe071020dfc2e37f0b0dfc2837f09ddfc26f7f096dfc2537f08fdfc23b7f08cff03b81bc0bffc0f607702fc081fc0f605ff606b02d80eff81ec0b603bfe07b03580eff81dc0ae037fe07703380dee2141b884b6e2129b88476e2119e206d0348147881bc0d2051e206f03681a7f81c40de02ffe071037813ff81c40de067fe07103781aeda151,0xa2209f309c4099509660937090808d908aa087b084c081d07ee07bf079007610732070306d406a506760647061805e905ba058b055c052d04fe04cf04a004710442041303fd03e703d103bb03a5038f03790363034d0337030902db02ac027e0250022201f401c601b0019a0184016e0158012a00fc00ce00a00072004400160000) else (if page < 4 then (0x1f20e90728327e41d20e7054f083741b20a1e106e83641a3c20df06c8287841be0dd06cff83841be09ffd06e833413bfa0dd06a8337f41c20dd04efe83741b60cd8083e41c20d9f906c8324133f20e106c8267e41c20d9064fc83641aa0c9f907083641afe20e10688247c41a20c9048f08344192091f10688334123a20cd0648247841a20cf048e8833c192091d10678334123bc0d0067832818c08e02777034019e0ca063023809d9e0cd065822fac19e0cd065ea83341920c5ff05f82ec16f7e0bb05b827efc1760b7057fd02f81780bb05902a8135760ab04d80eefc17609b01dde82ec15603bf605f02e016e0b2053025bdc16e09701bfb82dc14e037b7053825c06f7e0b704b80defc16e0a701bf882c4152091f105882b4123620ad0548247c41620af048d882bc152091b105782b4123de0b105782afac1760ab045f582ec15e0abbb05782ac117760af05682afa41520a7052f382dc15e0a7b7057829c10fce0b7054829edc1520a7043db82bc1520a7e10508264123c20a104e82468413a099048f0828413e091,0xc5d0c2e0bff0bd00ba10b720b430b140ae50ab60a870a580a2809f909ca099b096c093d090e08df08b008810852082307f407c5076f071906ea06bb068c065d062e05ff05a9057a054b051c04c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x808207fc0fff607bf903cfb81dfd40ebe6073f1038f781bfb40dbd606be9034f28197840c3be05fdd02eed816f640b3aa055d1028e5812f2409362031af017d680b6ac05752029a7013d28096840433e01f9d00ecd806e640332e0179500ac880463c01f1a00d8b005c480261c00f0107c83c41c30107e83e41c30107e83e41e30107f83e41c30107f83e41e30107f83f41f3f60eb06d82eff41f60db05dfe83ec1d60bbf107683a4163e20ed0748347c41de0ed074ff83bc19e0aff1077833c15ffa0ed06682b7f41da0e5066fe83b41d60cd8083e41e20e9f90748324153f20f107482a7e41e20e9064fc83a41ca0a9,0x784076e07590744072f071a070506f006db06c606b1069c06870672065d06480633061e060905f405df05ca05b505a0058b05760561054c05370522050d04f804e304ce04b904a4048f047a04650450043b0426041103e103b103810351032102f102c2029302640235020601d701a80179014a011b00ec00bc008d005e002f0000)))) else (if page < 8 then (if page < 6 then (0xf005402700e002800e7002a013806001400730015009c02000a0039580a804e00b005001cfc04f02700f801e00e79827813801e00e78027813807000f0072b013c09c0160078039fc0fc04c01f80f8018fe07982600fc018fc07982600f8018fe07802600fc07000c7e03c013007c0380063cc1e00980380063c01300730380063f01c009803e0180031e60e004c0180031c00980398180031e00e004c01c00c0018fc06602600f804c00c79833013004c00c7e032013007c0240063cc15c0980170063f815809803f00b0031f80ac04c01f0058018f30560260058018f005602600e002c00c7002b013006001600632015809802400b0031fc0a804c01f8050018fc05402600f802800c7982a013002800c7802a013007001400638015009803000a0031f809803e008c031e60980118063c01300700118063cc13c09800f0063c013c09803800780315809e04c00b003c018f304e0260038018ac04e026005801c00c7f03f00fc07c009ff03cc0fc013fc07981f0027fc0f003f01c0027f80f003e01c0027e60f0038004fc0198070026004fc0190070024004ff818007e020004f80180093030010380180060020004fcc15c02e009fe02b00f802c009f982b0058013f005601c0058013e00560180058013fc05401f0050013fc04f01f003c013f304f0078027e009e0380078027e009803800600279e0bb05b813c076037,0x10040fbb0f720f290ee00e970e5b0e120dc90d800d440d080cbf0c760c3a0bfe0bb50b790b3d0af40aab0a6f0a2609ea09a10958091c08d3088a084107f807af0773072a06e106a50676063a05fe05b5056c053004e704ab047c044d041103d503a6036a032e02f202b6027a024b020f01e001a40168012c00f000c1008500490000) else (if page < 7 then (0x1fc0f304f01f803df80f304f01f003df809e03e01cc03df80f004f01f00e001ef307802780e001ef004f01cc0e001efe07002780fc06000f7e038013c07c030007bcc1c009e030007b8013c073030007bc01c009e038018003df80c804f01f009001efe06002780fc04000f78030013c070020007b8018009e030010003d9c0c004f013808001ecc060027809804000f64030013c048020007bf815c09e03f00b803df80ae04f01f005c01ef3057027805c01eae04f01cc05c01ef005702780e002e00f7002b813c060017007b2015c09e02400b803dfc0ac04f01f805801efc05602780f802c00f7982b013c02c00f7802b013c070016007b8015809e03000b003d980ac04f013005801efc05402780f802800f7982a013c02800f7802a013c070014007b0015009e02000a003d580a804f00b005001efc04f01f004601ef304f008c03de009e038008c03d5809e016008c03dfc0fc04e01f80f801cfe07982700fc01cfc07982700f801cfe07802700fc07000e7e03c013807c0380073cc1e009c0380073f01c009c03e0180039e60e004e0180039e00e004e01c00c001cfe06002700fc04000e78030013807002000738018009c03001000399c0c004e013808001ccc060027009804000e6403001380480200073cc15c09c0170073f815809c03f00b0039f80ac04e01f005801cf3056027005801cf005602700e002c00e7002b01380600160073f815009c03f00a0039f80a804e01f005001cf3054027005001c,0x111510d9109d106110180fdc0fa00f570f0e0ed20e960e4d0e040dbb0d720d290ce00c970c4e0c050bbc0b800b440afb0ab20a690a2009d7099b0952090908c00877083b07f207a90760072406f506b9067d063405f805bc0573052a04ee04a50469042003d7038e034502fc02b3026a022e01e5019c0160011700ce0085003c0000) else (0x1fc0fc05601f80f802cfe07982b00fc02cfc07982b00f802cfe07802b00fc0700167e03c015807c03800b3cc1e00ac03800b3c015807303800b3f81c00ac03f0180059f80e005601f00c002cf307002b00c002ce005601cc0c002cf007002b00e00600167f033815807e02700b3f019c0ac03e0138059f80cc05601f009802cfc06402b00f80480167982b815802e0167f03f015007e03e00a3f81e60a803f00a3f01e60a803e00a3f015007c03980a3f81e00a803f01c0051f80f005401f00e0028f307802a00e0028fc07002a00f80600147983801500600147002a00e606001478038015007003000a3f019c0a803e0138051e00ce05401c009c028fc06602a00f804c01470033015006002600a3f01900a803e0120051c00c80540180090028fe06002a00fc0400146002a00e604001478030015007002000a3801800a803001000519c0c00540138080028cc06002a009804001464030015004802000a3cc15c0a801700a3f81580a803f00b0051f80ac05401f0058028f305602a0058028e005602a00c002c0147f03f00fc07c011ff03cc0fc023fc07981f0047fc0f003f01c0047f80f003e01c0047e60f0038008ff818007e020008f80180060020008fcc15c02e011ff02b00fc02c011fe02b00f802c011f982b0058023f005601c0058023e00560180058023fc05401f0050023f305400a0047800a802000a0047fc0fc04f01f80f801e,0x10450ffc0fc00f840f3b0ef20eb60e7a0e310de80dac0d700d270cde0c950c4c0c030bc70b7e0b420b060aca0a810a3809fc09b30977093b08f208a90860081707ce0785073c06f306b7066e062505dc0593054a050e04c5047c044003f703bb038c035d032102e502b6027a023e020f01d301970168012c00f000b4008500490000))) else (if page < 9 then (0x1cc0af6c0af54027cc0ab5c0abe80ec05b0407a03be406e0198203901bca015ca02d012da025002e5014809690128016d0148096b011ce023aa01d00af402a005aa01900ae402a005e806402bb009dc0272c01a00bac01a00bf006802e7007801e7004801ee009003f802400f2803400b2802400ba009002c60138c0173005c6007ed4757e2c703d846affe07e03cc0fc07cfe07e01f80f8073fe07e03c00fc07c0387f03cc1e007e0387e03cc1e007c0387e03c00f80730387f03cc1c007e0307e03cc1c007c0307e03800f80730307983c01c00700307803800e60700307e03cc19c07c0277e03cc19807c0267983c01980700267f03000fc0730207f03c018007e0380103801800730300103c01c00c00380180081c00ce060018009c040fe07982b80fc02efc07982b80f802ef307802b80e002ef307002b80c002e,0x9e909d509c109ad09990985096509440924090308f008cf08af088e086e084e083b0828080707e807c707a807890777076507440724070606e606c606a7068906690649062b0618060505f305e005c805b00598055c052004d7049b045f042303e703ab036f033302f702bb027f0243020701be0182013900f000b40078003c0000) else (if page < 10 then (0x79037c1a80cf04f824a5c06e01f00c005e02a0135f80fe07a03b01c40dc06101f5f810007f03d01d80bc03eb802000e206c0340140061820bb02080ee8812408a0430213f41f20f5fb079fb83cfd41e7e40ea0730390145e60ebf3073f98397c81b40d606a024bcc1b7e60d7f306af203501900c50420113f417a0bbbd05d82b7e41720b7f405e02e01640a404a7a82569412b7a095bd052d6829410bca0a9052d4829410b5a0a9052ce825410baa09904acc825410b3a09904ad582341174e089043d2822410b2a089042c6822410b160878b042c38217a81940abec0e7dc0e7d40e7b40d602bd2067013ed0328117a81a40cbb40d2065e6067d6067ca023e6065ce065be05d02dd902a8057a81640ab740b2055e6013e605b,0x8cb0882082b07c70770071906ea06ae068c06770662064d061105fc05e705d205960581056c0557050e04ec04ca04a8045f044a04350420040b03e903c703a503830361033f031d02fb02d902b7029502730251023c0227021201f101dd01c901b50194017301520131011000fc00e800d400c000ac008b006a0049002800140000) else (0x1b68d5e0d606a01580a9b60d860d602b6b0343833809d6a0afe09c00e5a82bf8260031cb8e060e607201980c9d00e2a0ea07301a80cdcb0e2e0e603371637683900c9c08db20da02d6d835783500a9ac0d0e0cc02657e2aa8248025d58e820f003875639683a80d5cbc1d406aaa808a0420028009550114086005001b441974190048ed474107901cbab83c80e5c405d710075c405b71006ddac1fc07eed60fc03e756397f14376f0236deb0344eae343e8832fe8632ee5e31be5c31ae362fde342fcdfa2e9df82e8da62bfc6013006102480e006e02000f8064029e60c80247c83cc1d00d805c7f83cc19e0af04ffc83cc1d00d805bf983801b20c804c7983b81bc0d0067832819004ee606b032018e0868003fc1e60ee05f7f03f01e00e106f03701a00c00504600aa04901c006402c008f907903841b40d90494001fa0fa07c8370177fe0f206f835013e0929d01e807c03c01d80a80350007883b01d00d0057c7809e03e010007c034016af051024812208f0427903bc1c80cf057828aec14409f04d82181097807c03b010007c03a01600a00323c05e01f008003e01a00b58010006102f01700a0020,0xd590d0d0cdb0ca90c770c450bf90bad0b7b0b490b170ae50ab30a810a4f0a1d09f809b9097a0948091608f108db08c508af08990874084f0837081f080707ef07d707bf07a7078f0777075f0747072f071706ff0681065f062305e705ab056f050c04d00493042303cc0383033902f00299024f01f801af0166011d00ae00570000))))) else (if page < 17 then (if page < 14 then (if page < 12 then (0x10802400dc03e0170080024009e00e806002e015c0ac0548298148030f307001a80cc0640305c010007103701a009a030a804c00e00600290130080032016002df810007f03d01c40ce03e01bf5638181a80cc0649601c40ca03c01800b40553805c022009004001e00a00300138811e02f010403e01a00cf202d015804401900a8048014006bc04e82681320910465c010007503881b80ca030ae01f00c005d02d01500992e03700f806002f011f1026c11e02b80e004c02000f806bab1c5c1ca07f03881befc08003f81cc0dc03ee204d80fe06701f00e005e016eac71707503980e206f017cb00e206501d80bc05bc408f82a00d003801800a40400190046ec357cc0160088024010006802800c00484012003001000480180097e05b82000fe07a01f00dc03e017007f982f01700a404a4ec1a00b004e026012208e01e00e004001d00d006402dc00d006002c013c09c0488238118020f3052826412208a044c3009802c0080034014004fe07983801be09ef305e02e015209d042f9827013009504250018008003f81040780370107e03801ba0da06a0273a81b40cc065822bd00f807803a81c80d40660320150045e807c03c01d40e406402d01580a8012e406a033019004401200500180090f03901a80cc0640117202d01580a8022009002800c004a381c80b405602a004a1e07202d01580a8012ae81c80b405602a004ade022009002800c004b6808802400a0030012d2022009002800c004a8808802400a003001212022009002800c0049681d007803801900900292903a00f007003201200523e07401e00e006402400a4640e803c01c00c8048014a081d007803801900900291d03a00f007003201200531b17e415c02ebf45d105600b2fd1744150028cbc6350600102e9169c14409e011007ae916a4144022ba05a7051008b811bb41c0060,0x153114cd1450140713b0133312cf1290123911ca1173110410bb1064100d0fc30f520f060ebc0e580dff0db50d370d1f0cb00c590bdb0b9f0aed0a700a2709d00994094b090f08ab0862082607a9072c06bd0673060405ba0570052604dc0492044803fe03b4035d030602af0258020101aa01780146011400e20096006400320000) else (if page < 13 then (0x7101e60bd016f003781800be04f827013409804b00838813602f815c082026b4e0fc07981f23009802c00e006e02000f80640299e0be05b82bc1540a9048c001f20f307402e3901680a8037011006402e00a0027983800c005a02b0152aa002800c004f3078833817c0af04f703079808fcc1e007003501980c9fc0e006f83681ac0ced620f3fd07983b01c20bc8e01840aa03b00f8077880f305e02bc14e08d0455f823c0fe05d82780fe071037018407c03b00f806402de60a904e0254122089e060f307801c3cc19c0be05d82780594006001c408203e01e00e0041e60d005f02f01760b00500244116010f3067027803dfe0f3077038417d0007c83cc1c20b704cf8030010007103701b00a004101f00f0070030aa8085005001bcc1d00be05b82bc15209e048ff03cc19c09ebf04781fc0bb05b82000fe07102780ec06e02000ffc83cc1b00c805b82a2800f307002ec1700b704001fc08203e01e00dc03f0007c83cc1b00b79e04c017809203e01d80dc04001f00e8067f01e60f00768333cc1780b705682a4129e60bd05d80b0039c407e83cc19a0b80500274133c0c1e607f03881bc0c93804f0268104078037010007c03a01a00cdf807982b00597e01e60a80147982781380610208087241600a00488238119e60ac054010406202ff304f824411e084f306803241600a004e824411c084f307803b41980acf305702b015608ae005d827010007f03b01840bc05c02c00f807602000e8052000fe07a02b80f806e02000f806802df20f307803801700a804c01840920198003e41e60f005c02a3f01e607c03881bc0c802fe046af079f2035019006e02f013808802400a0024001fa0f307602f388033fe07c83d81e00e807003601800b804001e2800c0040010407c03b01c00c3901a80cc06402d015006e02200f805fa01760b805682a41480a2049024410c02c,0x156b153b14be1474144213d1137b133e12cf12861254120b11e6119d1154113c110010b6105f0fad0f640f320ee90e850e080dd90d9d0d530cbc0c8a0c270bf80b530b0a0a650a28099e0962091908dd0879082d07a30771073f06f606ad0664062805b8057c0540048204050388033e02e802c30247020a01f4016a0106008a0000) else (0xcc056027011a08a0427f83cc1e20e1067c001fe0f306782fbe41e60f106c02dff41e60f106e02ee30098012808003200f003f1010007f03d01b80bc0410106b106a81fc0c205f8003c41c20dc06c0280123da8db60da8c01840ae03701000640117e04001fc0f406102b80f806fc0c1e40238e02700c205b01d808003a014bf02000fe076030816c07c03beac7030e205fc15007103200b40520248e00ec03e01d00c8033a01c0e5c0ae038819c07c03701800bc055c4049810700150080034010407c03c01c00c00520260127101e20cf05782a8123c409701c40d603e01800bc0532c03881ac07803b01800b4049fc0b704001fc0d604101f00ec06e030017df81fc08003f81d80dc06b01f00efc41dc0ec074032415e0910385a00f007003481980c8048a083f816e08003f81ac07c03b01b80c005f1e04f00f804001f00b00340173a09601e807c03c01d80c005a024005f2035019006e0290138048014004e204d80b2057020809a820fe05d82dc15c08003f81b807c03b01b80c005e00e96013407803001680a80491e04f01fc0ae03e01b808003e01ad805c028013209604a74037681c40de064017d54017807c01e004fe06001fc0e206e03381780a004101f00c0041e40e106f835019e092fe06002000fe076037017808203e01e00e0061800ae04001b808203e01e00e006002f015003bc81e20ef07202bc145c4059ff83c81de0e4057828bc81c20df06a027c125900a804c022410c084ee06782f816e0af05482463809c02e010407602000f80740330007e83cc1e20ad9700f806e03001780a805200ee204001e20d005602a008202f01680a40418007402080f807803801900c004801d00cf4037681a80cc064e046b1e2047807c02000f806401c00bec05d82c015a0a2049023010d5a0a2049024411a086b4c09c00e5a604c0062dc15e0a90488217b817c0b005782a811ddc0be05782a814c08e,0x15e4159b155f152214e614aa145313ef13b01359133412dd1279125411f0118c110c10c210aa103910160f7f0f350ed10e6d0de30d720d0f0cb80c2d0bc90b4b0adc0a9209e00989091808cf0883084407ad076406cd063605ed05d7058e054504fc04a6043503f803940309027f0240022801c40161011800f300ce009200490000))) else (if page < 15 then (0x2c008003081700b00500104a00d003801800a404c0249601b007803001680a80492c01e00c005a02a01200325006801c00c00520240044a007003001480980480089601b007803001680900197e04001fc0ec06e02f00fafc08003f81e80dc05e01f4780bc03e00f806802c00e8f017807c02000f805801d7004001c40dc06c03400c2e008003881b80d00500185c010007103701b00a00308f00f804001f00d005801d1802c00e004001900a00223005801c008003201600a46007002000c80580280088e00f004001d00d00500191c02e00f004001d00d00523805c01e008003a0140065b82bc1520a40488223e41ec0e506c0324171e20c905c02b41520888003f41f40f407602ee000f907b03d01920b8f406e03601aa0c404a4001c20de06e03601a11802c00800320160044041fc0fc0780380181fc0f007783a81cc0aee805c02c01520a60447402e01600a90520223b01b80d00668310119940aa04d023811808bfa07703b01d60ca0557803001620ae05602a29406a027013009600aa3015809c048023801a8c066027012008e006f907b03d01d00d805c7e83e81e80ec06e02f2000fd07d03d01d80bcb8050026412c0940445280b404e026012c015bc0be04f826812c08ed0058024411c08c0445f02c015e0aa053023bb817c0b005782a814dfc0df06d035819c09e9601b006002d01500336017009904b0250111b00b8050026412c088d0058028012208e04468028012208e0460223401600a00488238119600a00488238118088d0058028012208c0446c02e014009904a0222000ff07d03d81bc0bede05f028013e0960475f028013e09a04b023b7817c0a004f826811de00e907303901900a8,0x1372131b12c4126d121611bf1168111110ba1063100c0fb50f5e0f070eb00e590e020dab0d540cfd0ca60c4f0c060bbd0b740b2a0ae00a970a4d0a0309b90970092708de0895084c080307ba0770072606dc0693064a060005b7056d052404db04920449040003b6036d032402db02920249020001b7016e012400db009200490000) else (if page < 16 then (0x8f812805401a00700300174103d01b80d806b02500aa8207603701a00ce0460135040f405e02e016c09401aa081d80bc05802b811802d1c02e00ec04001f00e8052c007f03881840b004f0105f80fe076038818409e03ef907083781b80d00505d82c015a0a4048822e000ff07983c017c0ae9601b0078030016808ff41e60f107083340f91c016808003a01a002f983c015c0ac02080c6000f90798380170098b805682a414c0910447602f015a0a90488232000fd07d03e419a0bbf305f02dc15209f043dd828013a094048822e000fd079838017609c8c016008201d00c8023cc1780a904c82179815c0a8053821ba815c0ac055822b901580a805282136813c09c04d822a000fe05c02080e006e0300100074034014f306f02f81760a7050027c132096048e002000c205e02e014008203e01800830013004101f00c004001d00c8058011d00d805c02dc1520a004c822006e028e806c02e016e0b005482641100370144780bc03e01b808003e01a00cf982f81760b0057829812208bb002000e206102f013404001db002000c205e02781240400198c012407002000c8058029e60be05b828013a099043dc010007103601a009e0308c01840ae03701000640292c02680ec05e02d01480765c06e01f00c005e026005c700b803c010007402800bcf064829812c08e044021efc07f03d01d80e205e01f5780fc05f02d015809c01e8c016007001900b00500110802400a002000900300121c04e00f004001e00a00343809c02e008003c014006b401e00d206603201200516e03f01bc0d406602700baa007002881380980480085400c00510270130090010ac01e00c005902b01500915803c01640ac0540240062fc08003f81e80ec06e01f5700f805d02d015009801cb601f00e006d03501900990c026007002000d0050012c008003081780b005001058010006102f01700b0020,0x1590153914e2148b143413dd1386132f12d8128f124611fc11b21169111f10d6108c10430ffa0fb00f670f1e0ed40e8a0e4e0e120dd60d9a0d5e0cd40c570bda0b5d0ae00a6309ff099c093808d4087d082707d00779072206cb0674061e05c70570051904c2046b041403bd0366030f02b80261020a01b3015c010500ae00570000) else (0x3880a803f81c40ce030014809002dc40a082000fe06e01800bc02fc408f01fc0b602000f80663c09e03f818408203700f806401dbb00b405602a74007001a80cc0640306ec06d03581a974c15802cba60a80145fb05700bb1b830008197c190048d120ce02768906601335703300997e015802cbf00a80146ae067013b6103500a9b6c1b405acb80c002063405700bae882b015002c0145fa05602a0058028e046af08c01840b40370100064011c409404600b003001480800320089d01ac0b603e01e00ec017c40bf047810007f02b808003f8008002c010407803700f80640291e030815c07c037010007c0351802c015406e02000f8067811abc0b405602a70236183540b4056e046af06b81680a9bb0388141030816807c02000f80740351e03f818407c03b010007c03a016dd80138c016006e02000e806402d1c01e008003a01a00c80323009802f815c07003701000640297609f04e824410b1c02680f007602000e80640172c02680f005e02d01500a78811e020808003e01a00c803a3009802c010403a01900b4a015006801b80bc05a0299401c40ce03701800a40494101d80c005a02000e802e3c07f02d80ec04001f00b46013005801b807c03a0199401a009203801800a400bc409701c40ce03e01780b78419e0b004c824411c08c9401c40ca03801800a404d1c02680f004001d00d00525003701800b40520260047982f81780b705482641152802480e006002901300923809c02e010403a01a00cc7809e04101b807c0340199481d80dc068033811804d2903a01b00d006502200923207a03701b00d604a01547c0f405e02e016c09401a,0x12ca125911f5119e112d10fb10af107d10581033100e0fe90fc40f9f0f7a0f550f300f0b0ee60ec10e9c0e770e520e130dd40d610cf00c990c350bc50b610b0a0acb0a8c0a4d09cd095c094408ed0896082507e90785072e06ca0673061c05c5056e051704c00469041203bc0365030e02b70261020a01b3015c010500ae00570000)))) else (if page < 20 then (if page < 18 then (0xf007203001680b205602a0120025f20f30788324133c407983701700a004e82640397e04001fc0dc06b02f00ec06fc4060024c08001caaa0fe05402880fc028ed46af03501980c9c4078833c15e0ad04758010007f030816c0b002000edd0051027012401c94012407003701800bc0520248c03e41d00b704c01dc0ea03801b80800335541800a204e024808001caaa0c0051027812404000f6af07901c80d406603200880140060026af07001800b405602a7c83c81b40d904c824aaa04600b003801b808003200a0044001fc0f90798384133c40a083f01e40e005602a013809203f818008203000e55507f038014409203f0183c81dc0d4068033c19a0c9057827c12404eaaa0fe064028812407e02476a357808e5c04f01f00ec06002f016809b811abc027c08d5e073ed4703e202c015e0a6051027c1240860424001f20f307882a7e41e20e50668216fc0fe05b82000fe07a03901c00da066032013807c03b01b80b804fc0c1c807203501980c94102e815407803801900928208003081780aa03c01c00c8048020e203e41ee0f2077039015e0a20477c83c81dc0e806a034019e0cd05b828813e092047013bc81dc0d4068033c19a0c904f824811c04eed407203501980c805a02b01538817e08f02000fe06102d80f804001fe205f825c0fe04001fc0ce03e01800bf8103cc0b405602a6b102d01580a9ac40fe06102f8152e8028813c09200f7c83d81d00d506482e3e41e20ee07083401920b0e2028e3805c01e00ec04001f00e80323c06102d80f807602000f803b811abc1c006102f815003fc408e82a00d00300148080032008e046af08c01840b403701000740320168e02700c205b01d808003a0198c01840aa037010007c0331e030816c07c03b010007c02d1e02f00f807602000f807402d3808003f81d80c205b01f00ec04001d00a7c83d81e80f107083601711e03f818407c02000f806801d7e04001fc0e605e01f71026c07602080a401e007e106d82ec14009d04a4a00e206501c00c0052008,0x172416b51679161515b11574152814e9149f143b13fc1398130d12b4125b11db118f114610d310890fd70f7e0ef40e9b0e760e120ded0dc80db00d3f0d020cc60bed0ba10b4a0acc0a5b09aa092008ba083c07be077f074d070e06cf06860630061a05b6055204f90488040803a4034d02e9028501fb01a5014100f700a000570000) else (if page < 19 then (0x1a20cba1c408f04601f20de06b83501a00cf066028013a09204880f804001f00c8053880c004c024c080020aa8027006802801355023803b01680ac04001d00d001b6016e0a004c824410f8d015c0ac01d80af8811e04f01fc0ae02000f8077880f30520274133c407c83cc1c209f04e8247a083c81e00c00380103c81c009c04901a80cc0640300072e9028813809800e0062aa83801580a20490180058022ba40a204f026003c018aaa0ac051027812402c011007aaa83801500a204901800515fc1f80a204e01f0039c08d5e1c409482700c202000e8064011ac41c0060b4e0a8051027805001ef907983a01c20b8e041c407c83cc14406000e0063f81f20f007383801b00c906002e016e080f907a039c1b00c905c02deaa83001500a20490100051c08d5e07f02f815003fc08d5e07f030817c0a9f20de06b833c1920b704fd5506403001440920240102aa83c81e00c005102480e0040eac70303f81c40de0648c015c0920370100064011c407c83dc1e40e406782bc14408eba055507e038014409203e01823c0fc07001fc0f803e010007c027f20e7067832416e0afba00a204c0063f81e40e003f01a80cc0640307102fc11e04001fc0b603e010007ee9028813c09c00f0072aa004fe41b80d806a8334192085bf03c01c008003f81cc0e003e00fd5507903c014409c04901c00395541e40f0070028812407003055507903c014409e04901c003d5541e40f0051026012407000c5d22aa83c014409e04901c003d8d8aaa0f0057028812407001776a03501980c805a009d5507e02b014409203e00b23005801c0080032013f207801c80e005a02b015002400a0030013a001c80b405602a00480140060025fa2d383c01500a203800a2c008003f81840ae0500100066c008003081540a002000e8067b5169c14405a02b01539f83f01e40f003e01c3a01bb4047d041e40f005401c0051da80b405602a008f9f1bb6300380100064026008,0x1649153a14f014b1143e13f513b61352131512be1272120211b611501104109e10450ff90f790f540f080ecc0e660ddc0d860d2d0ce10c950c3f0be60b800b340add0a6c0a060995094c091a08b7084607fa07e2078c071b06b5064f05e90583051d04b7046b041203c8033e02cb0272020e01aa015e011200ed00a10062004a0000) else (0xd62013e204d825c06701c00c005e02a00b58010007103081700b604f0107101f20c90548264129c4038819c0ae03e01800a404c02400b7c83701aa0d006783341920a20490244111c407f83e41e40f104955408c0260070030014809804001900b0050015c408f04601fc0e005782b013c09d04c024812207e03080f8058020ba01c4079027412401e0087101fc0f9079027013209203f0078038010bf01c407c83c813209201400780215541fc0a204f02480fc01efe056027013007e0160057880f90790274132092048f101f20f204f8264124091e046af08c01840b4037010007c032014e202a413a0990490244108018d403a01700b005501e00e006402d00a002400b55038812c094047823009e01f00f007003001680a404001f00ccb023c09e01f00f0076030016809004001f00b002eaa071025c11e02080c005e02000f8064009c08d5e5540e204781e40e106802c013a09102f013c09a04902080b404001f00cf02357955038811e07903841a00b004e82440bc04f0268124082029010007c0332801c00dc060029012006400ffc0f005602a00fc07002080c7880fe07902bc15a092048f903841ac0bb050027412408ce205040ae0410130080032014d005682a41440a004f8248123c20cd05682a414409f0490247880fe07e03e41e40f10708270132092048f101f20f205782a4124091e204001f20f2078838415e09f04e0260124091e202bc1540a90490246aa01c40d803c01b80b405202000e806803201600571015e0ad049024411fc405782b41540a4049024411d55015803e01e00dc06002f01680a804001f00e806802c00ae203e41e40e106d0264122081e205f81e40e105802bc13a09204881fc0f405700fc001fc0f9078838419c0c905b828013c091f207083741ac09d0497101dc0af0568274124091aa81c40bf82780fe05701c008003e01600265e0e2030013804000e7e03801b40d405e028013a09a04a0247880f204f8274124091e203c81dc0d4068030013e09204881380980480200072f015a0aa0548244119c08d5e55408c01840b405401b808003200f00571025011802c01240600290100067880cf04f8268132091ba01c4057827412202200c805f8813a09b04b023008003f81e80d4064030815c0780300168080033c409b04600ec03e014809404001900b00523006402600dc0580250110080032014009004001a00af207603981b80d006783341920a20467101e20de06b033c1900af048813be41e40f1070833415e0a2048fc83c81e20e106f028013a092048cb80e206e01f00dc05e02a014e3405702a006e027c6c5d105702a006e027,0x1e041dec1d7b1d171ccd1c4f1bc51b7b1ae11a0819af192418b11858180217ab175416d4167015d9150b146613d912d711d51171110e10b710540ff00f8d0f2a0e9f0e480db00d660cbf0c750c110b500aec0a4709bc0973091c088f084307c6077c06ca068105e70576052c04c603ed036202b0023301c2015f00ef008b004c0000))) else (if page < 21 then (0xe203fc1fa0f9070027bf01c009e04c01f0082021ed41c408f047023009c030816408202000f8067880f904881f7fc1f20f307882f815fe60e004f0270082021f30700278130041010f101fc0f305702a013c09803f0104079e60ae05602a0082031016f101e60be05682a4132091e203fc1f20f3078038415e091e205041fc0f305702a012208003f01c40d0041e046c308f03cc0c203e01d808003e01d00b7101e60af04f827012202c00e7101ec0b8057827c132091e203cc15e0ad04f8244119c40b803e41e60be05682a41220800388184061c40b803e41e60ad054824410c0800388184061e60e0057027008202e010f983c015c0a802080c7880f307002b813c08003881800614105e02b815a09104001c40ce04101f00dc06002f014f101f20f006c02bc15a0a8050024812208ee203fc1f20f3078038415dc40a083cc15c0ac04f01240820300160067880f305f02bc13e09d048f101e60be056827c13a091e203cc17c0b80568274132091e205041e60f005e02b815a0a804c023010004101800a4031c407c83c81e009c04881c00c2041010dd20e203e41e409c048818408202100f5540a081b809e04901f00e006e03001780a79f83f81e40f003f01c35881a80cc064ba01c407c83c81380910208084031c40bf02bc15409104001fc0f403e013ff038013c09c03f0180082021ba41c407c83c81380920488078038018e203e41e40ae04e024812202e00f007003155038804101e00bc05201f00cdd00e203e41e4092048807803155025003801800a404c019005001b8814103d00f807802000f80640174105e0274118080030815c07c037010007c03328038819c0820370148093f819c09e04901b80a4048019bf01c407c83c812409101600a2fc07101f20f205682a41240910147101600af050027c11c087e203fc1f20f2070824b6d1abc3880f907903c41c20ce057827412207a03601ac0bc054027813409202de203e41e40e106682bc13a092048e701fc0f406c035814009e04d01f00f007602d010807f880f2078839015e09d049024411bc4078833c15e0a00490247880a804001fc0f406701f00c005202400b756381871010007f03d01c40d806603200b405202100fd550e203e41e40c004e0248122061020008403dc407c83c41520a004c8247880f207802bc15a092048d5404001c40d806502800f007002d014d540148064014009eae6b1d62023,0x1b801b361ae01a461a1619cd1984193b18bd1867181017ac17141687162315cc157514dd144513ef13a61335128311f811a1111610bf106810040f450ec70e470dba0d6e0d3c0cc90c4b0be80b680add0a770a11099e092d0895083e07dc0776070306ac0662056004ef043e03cd037602eb0237019d014600ef006f003000180000) else (if page < 22 then (0xe203f81fa0f9078038015c0a804e0264122071030813808203001780a404001f00eeae0e203f81fa0f9078038019e0ad04c824410004101800bc05202000f8077b51abc38812808e02700e206a03201840ac05402080a404001dd5e1c40a083f80c203e010007c03a016e204d82500fe07e03e41c209904881f80e206a0330158082030014809b4304a02380fc078027013209104481f00d406102b015007603801800a404c02000ef101f20f20570260122041e203f013c09c03e0184082030016808003c019e203f81f80a804f01f00c20410140080033c407e83e41e40f10495540e2010405e02d00f8067880fe07c83c81c00ae0548278122071030010405e02ca081940aa03c01c00c805a019e046af0bf05802300fd07a03b017808003f81840b405401f00dc04001900af101fc0f907802b815209c04c02440e206102080bc05a01900b71028208003f81c406002f00beaf0e204b82580fe05702780fc07102080bc05a01ee7e0fe07e03c80fc07cafc09201b806402e00a00271025811c01e00c005a02000e80175887101fc07f03881900c205e02080c003341032815407803801900900334104001c40d206102c015407803801900c005a02a0120082e008003881b80ce06102480c25803c01800b4054009002eb10e203f80fe0710358184082019e046af2aa0710282061020807c033c407f03e41e40f004c02040f804100c7101fe0f907902601240910300063a01bb4aa81c407f02000fe04101780b404001de2047810007f037018408202000f805b8814107802000fe07803881ac0c204101680a0015ac438814104001fc0c203e010007c03bc407c83c815a0a90490244059c407f83f41f20f20700248123c407903c01c009204881c00c001e00e5c010007f038819408202f012c702300f2070033c1800be04f8270130092030815408202000e80678808003f81c00ca06102080bc05202000c8043880fe057026010007f038818408202f0148080032010ed41c404e0260100071037018408202f014808003a019d621c40bf047823008003f818404001f00cf0235787102fc11e08c02000fe061010007c033d58e065540e203f81fa0f404e026010007f03c01c80e2064030010405202000e8064025d58e061c40a083f81fa0f404e02000fe076038819008202900e8067581a1c2fc160079034019e0c904f824811c08003f81c40de06403081780b405601f008003babc3880fe07c83c81e00e0064827013008003f81c40dc064030810405202000e80675787101fc0f907903c01c00c904c02000fe07103701980c806102d010406002000e8067ab1abc3880fe04001fc0ec07103701980c806102080c004001de203f41f20f2070824b5787101fc0f204f02000fe071030810405202000f80675887101fc08003f81f00e2064030810405202000ceb10e205f81fc08003f81c40c803e014809f5887101fc08003f81c40c2041014808003fc08d5e5540e2047023009c03080f005202000e80678817e09702000fe06e02f00f806002f014eb104001fc0c205f02080dc06002000e806b58850410007f03b01c40dc06503080f807803801900c004801deac6b10bf03f810007f03b01c40cc06401f00ef8817e08f01fc0e205e01f009c04001faa81c409d04d825c11804c01fc08203001780a404001d00c805b8811e08e04601fc0fc054027813809803e01e00c00410140080033c409404600c204901800a4040019e204702300fc06402700f806102a0120040019,0x27ac269f25aa24dc245c237622672210217820ed20a3204a1f981f341e3f1d731d0f1c681c1c1bc31b521ac51a6119a2193e18e71874180117831712167815fa155514d51471140d138f132b125211ba110810540fc70f2d0e110d360c0d0afe09e2091408ca0816076f06e2065505ae0523049603c8032e02b001e2010900980000) else (0x1c407f03e41e40e005702440e206002080f807603701800bc04001f00ef101fc0f007002b813806002080bc03e01ce203fc1f20f2078038015c091020808003fc407c83c81e00e0057024408202e010007f880f907903c01c00ae048818408202000fd041f20f205c027013209204401840b603e01d808003e01dbf45d10e203e41e40a90490244059c407c83c815c0a80488107880fe078038015c09c02080bc04201fe203e41e40e0057024408202e010ca023803c01c00c00520260100074034005,0x615052f04a40419038e0303024401d1017a00fc008b0000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1419 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<8444 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank) i else 0x1000000000000000000000000000000000000000000000000042040001000000000000400000020000000200010000000248818001a0000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<8445 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<8445 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<8445 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<8445 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<8445 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<8445 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<8445 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<8445 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<8445 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<8445 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<8445 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<8445 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<8445 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<8445 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<8445 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<8445 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<8445 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<8445 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<8445 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<8445 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<8445 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<8445 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 11, refAt (1408+i.val)<8445 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1419) : refAt i<8445 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<8445, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1419) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<8445, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1419
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4982aa8012609ea0049853c801260aa20049802480bc6147602f1858180bc60a6202f1829a80bc60a7202f1829e80bc60a8202f182e980bc605e602f1817880bde06e202f781b680bde06d602f782c080bde157602f782ab80bde15d202f7803280bde146e02f7809f80bde021202f7836780bde010e02f7843e80bde012602f7804b80bde0bb602f782eb817ca05e302f30178c1b6405e30af30178c2c1c05e301fd0178c012405e30b030178c278c05e309e10178c153c05e305530178c020c05e304730178c11bc05e305550178c13d405e30a790178c08dc05e305510178c010405e30a450178c00f405e30a430178c019405e302f70178c14cc05e300870178c2aec05e305370178c024c05e300950178c04e405e309eb0178c14ec05e308af0178c1b3c05e3053f0178c150c05e30a3d0178c175c05e30abd017840bce0db202f3857980bce160e02f380fe80bce009202f3858180bce13c602f3853c80bce006e02f3801880bce160a02f3855d80c8a009306d90024c2bcc00930b070024c07f40093024b0024c27840093054f0024c154c009300830024c11cc0093046f0024c1554009304f50024c08dc009305510024c1064009309e90024c14d4009305390024c14f4009305410024c174c0093034f0024c0d4400930abb0024c0bcc009300890024c012406a7009301a9c025406a7013901a9c0db406a7036b01a9c0dcc06a7058101a9c155c06a70ae901a9c04fc06a708af01a9c1b3c06a705d702f940bce069e02f3836c80bce15e602f3858380bce03fa02f3820c80bce13c202f3803280bce00c202f3855e80d1a009306d90024c2bcc00930b070024c07f4009303510024c2aec0093034f0024c08dc0093024b0024c1064009309e90024c14d4009305390024c14f4009305410024c174c009309030024c2784009308a10024c0bcc0093004901a9c28fc06a7037501a9c249406a7014101a9c155c06a7056501a9c2b1406a70abd01a34012605e6004982a7801260aa6004980418012608e600498237801260aaa0049827a8012601120049809c80126012a0049804980126011a0049836c8012615e6004985838012603fa004981a8801261576004981a780126046e00498125801260832004984f4801260a6a0049829c801260a7a004982a08012613c20049813c801260286004981a98012600a200498410801260bae0049840c8012615be0049856c80126158200498084801260bc6004982ee8012609fa004980248238a06a7014301a9c04e406a7011901a9c025c06a7009501a9c1b6406a70af301a9c08f406a70a2f01a9c2c1c06a709e101a9c153c06a7055301a9c020c06a7047301a9c11bc06a7060901a9c155406a7055101a9c2af406a70b0901a9c0d3406a7053701a9c042406a70ae101a9c176c06a706cf01a9c14ec06a7053f01a9c150c06a70a3d01a9c2adc06a70a8d01a9c179c06a7006f01a9c164c06a704fd01a9c117406a7007b01a9c22a40edd02f382a780bce0aa602f3804180bce08e602f3823780bce0aaa02f3827a80bce011202f3804b80bce012602f3836c80bce15e602f3858380bce03fa02f381a880bce157602f381a780bce083202f384f180bce13c202f3811e80bce046e02f382a880bce146a02f384f580bce05e60353829980d4e02820353857080d4e0bb60353829b80d4e0d9e0353829d80d4e0a7e035382a180d4e147a035382eb80d4e157a02f081a8c0d3c06a306d901a8c08dc06a30b0701a8c092c06a30af301a8c07f406a3041901a8c27a406a3053501a8c14e406a3053d01a8c150406a305d301a8c08f406a30a2f01a8c278c06a309e101a8c153c06a3055301a8c020c06a3047301a8c11bc06a3055501a8c13d406a30a7901a8c228406a3054b01a8c0de406a3028901a8c0dec06a3033701a8c0bdc06a308c901a8c156406a3065301a8c019406a3069101a8c023406a3009301a8c025406a3054301a8c14fc06a3053b01a8c14dc06a3053301a8c2c2406a3058701a8c014406a3082101a8c175c06a30ad901a8c14bc06a306b501a8c159c06a304fd01a8c01240cd9034f836c80d3e046e034f858380d3e0496034f857980d3e03fa034f820c80d3e13d2034f811e80d3e145e034f84f180d3e13c2034f82a780d3e0aa6034f804180d3e08e6034f823780d3e0aaa034f827a80d3e14f2034f813c80d3e10da034f81ac80d3e06a6034f82c780d3e1466034f81a880d3e06aa034f858480d3e1576034f832980d3e0286034f829d80d3e0aae034f803480d3e1042034f81ad80d3e011a034f804980d3e01d6034f809c80d3e0a7e034f856080d3e0a86034f834880d3e0402034f854780d3e097a034f826580d3e1156034f806280d3e0dca034f828080d3e0472034f805880d3e13f2034e8265c11bc0997045d0265c031c0f8d04bd8034812f6028604bd82a7812f60aa604bd8041812f608e604bd82aa812f6023a04bd8374812f60ee204bd803d812f60be209428100c01a40403054f0100c154c040300830100c11cc040305550100c01f4040300790100c17d4040305f102f9407f6029601fd8125807f60aa201fd8269807f6114201fd8353807f60aaa01fd82a7807f603ca01fd80c3807f60e1601fd84bb807f60f7e01fd838b807f6099601fd825e807f6097601fd8100807f603fa09b380d6826ce02da09b38279826ce09d209b38270826ce033609b3810f826ce02f601bc820cc2c1c083306d9020cc2c3408330b0f020cc10641367006504d9c018413670abd01f4410660aa60419836c8106615e6041984f18106616220419858781066161a0419858981066003e04198583810660496041982a7810660106041982398106608de041982aa8106609ea041984508106601120419804681066162a0419820c826ce124e09b382ab826ce0aca09b3836e826ce0b0209b382e9826ce0a8209b3829e826ce0a7209b3829a826ce144609b38510826ce00a209b38410826ce0fca09b384d982c5e0032066c858ac153c162b0553058ac020c1629) (ReplayFast.packedGroup 3 0x84100c5c15040a79017b853c805ee0a96017b8464805ee0d22017b82a1805ee0a7e017b829d805ee0a6e017b836c805ee1142017b8186805ee0b1a017b848d805ee10c2017b84f1805ee126e017b829a805ee1596017b829c805ee0a82053c8024c1b64009305510024c134c009308a10024c1a9c009305550024c153c00930af30024c2c1c0093024b0024c052c0093004900bdc081402f701a900bdc1ef402f7074100bdc1cfc02f708df00bdc06ac02f7018b00bdc063402f704c900bdc131402f704c300bdc13a402f704f300bdc066c02f7021f00bdc05ec03790049836c8012615e6004985838012603fa004984f18012613c20049811e801260a9e004982a9801260106004982398012608de))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x18d846880636119a018d847980636102a018d8077806361102018d82f88063601fa018d8022806360ed2018d83d78063600a6018d83b9806360f2a018d821e816920317008f00c5c022c0317054b00c5c23240317055300c5c153c0317046d00c5c118c0317085f00c5c0b0c0317053500c5c004c0317089300c5c1eb40317053900c5c22440317) (ReplayFast.packedGroup 0 0x6360a9e018d8513806360aa6018d8239806360da2018d84648063608de))))
def a0 : List (Nat × Nat) := [(36,0x3880f907902b8122041), (189,0xe205041f80f907902b012206102080b003e01c), (197,0xe205041f80a804c01f00c203e016809404001f), (198,0x1da8d5e1c40b804b025008003f01c408203001700b4052024), (254,0xe203e41e40e10548264124091), (256,0x3ab1c0c38817e09602000fe071035010405a01b), (606,0x3ab1c0c38817e09601fc0e206102f015c08202d), (613,0x10007f0308154082037018008003a01a)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2f1804180bc608e602f1823780bc60aaa02f1827a80bc6011202f1836c80bc6009202f184df80bc604a202f1811b80bc6043e02f1817880bce10a202f381d580bce0a6e02f3855f80bce0a7602f382a1814fa05e3054f0178c154405e305530178c020c05e308610178c14d405e305390178c14f405e305410178c11cc05e3046f0178c155405e304f50178c022405e30af90178c01b405e300710178c023c05e3001f0178c211405e3008d0178c197c05e301430178c04e405e300910178c2c0405e308150178c0bc405e700d30179c24cc05e708870179c1dc405e708410179c155c128502f182a780bc60aa602f1804180bc610c202f1829a80bc60a7202f1829e80bc60a8202f1857c80bc6003202f1822880bc6011e02f1800f80bc6108a02f1804680bc60cbe02f1812080bc6028602f1807580bc6013202f1804880bc608e602f182a680bc6072202f1846480bc615f602f1842080bc6109602f1806280bc6113a02f184fd817ba043f0143010fc04e4043f008f010fc022c043f06d9010fc0124043f09bf010fc2284043f021f0178c214405e302f90178c0eac05e308530178c14dc05e309e30178c24dc05e3053b0178c2ab405e30543029f4087e0286021f836c8087e1142021f810f80bc611da02f1818780bc60b1a02f1854a80bc60a6e02f182a180bc60a7e053a810fc2184043f0535010fc14e4043f053d010fc1504043f0143010fc023c043f008b010fc0994043f0243010fc0124043f06d9010fc153c043f0553010fc020c043f08a1010fc278c043f09ef010fc2a54043f0a9b010fc150c043f0937010fc14fc043f058d010fc14ec0a6d018b81328062e0db2018b80248062e1412018b84df8062e14f2018b855d8062e0a96018b84648062e0d22018b82a18062e0a7e018b829d8062e0a6e018b80c58087e0336021f81e98087e00ce03f680cdc01ac0337006904284062e0db2018b81328062e1576018b81218062e0092018b85048062e137e018b82a78062e0aa6018b80418062e08e6018b82378062e0aaa018b827a8062e14f2018b84508062e0112018b80468062e0116018b80478062e0122018b80498062e0316019b81e98066e0736019b81518066e1216019b81fb8066e1206019b82e98066e0a82019b829e8066e0a72019b829a8066e0a62019b82c18066e0a5e019b82b38066e13b2019b849b8066e13c6019b84768066e003e019b84108066e15b2019b841d8066e0cda019b800c822420317054f00c5c154c0317008300c5c11cc0317046f00c5c1554031704f500c5c02240317009300c5c023c0317008d00c5c29e4031706d900c5c099403170abb00c5c152c031708c900c5c1a440317054300c5c14fc0317053b00c5c14dc0317004900c5c2824031709bf00c5c08dc031708a100c5c066c0317001f00c5c197c0317084500c5c087c0317082100c5c2b640317018b0178c217c05e303870178c0a2c05e3058b0178c14d405e305830178c14e405e3052f0178c14f405e305670178c150405e3066d0178c210405e3001904484062e14f2018b80248062e04a2018b836c8062e137e018b813e8062e04ca018b855d8062e046e018b85048062e0a9e018b82a98062e0106018b82398062e08de018b82aa8062e09ea018b80448062e0336018b810f8062e031602f1804680bc6012602f1856c80bc6104202f1832f80bc6003e02f180a180bc6023202f1804880bc6011e02f182a580bc60aa202f180df80bc608c602f1836880bc6144e02f180c680bc60a8202f1817880bce0a1a02f383b180bce052602f3842e80bce046a02f3840a80bce0be202f3810980bce049202f3812681a0205e304630178c154c05e304730178c153c05e300830178c11bc05e305550178c13d405e300890178c023405e300930178c2b6405e308210178c023c05e3001f0178c211405e3065f0178c090405e300910178c29e405e3054b0178c1b6405e302370178c154405e304d30178c114405e3006d0178c006405e308110178c203405e30af50178c17fc05e30b0b0178c24140b390293804780a4e0a9e029382a980a4e01060293842280a4e012e0293844880a4e0a1a029383b180a4e120a0293848e80a4e1166029382f780a4e09460884810fc023c043f054f010fc154c043f0083010fc007c043f0845010fc0234043f065f010fc0904043f0143010fc03ac043f054b010fc2324043f0265010fc11cc043f038f010fc0a4c043f0861010fc14d4043f0539010fc14f4043f0541010fc2104043f089b010fc0314043f0891010fc1b94043f089d010fc1edc043f089f010fc0064043f045b010fc112c0ba1019b80a18066e0a9e019b82a98066e0106019b82398066e08de019b82aa8066e09ea019b80448066e0232019b80498066e0122019b853c8066e0db2019b81328066e1576019b82a58066e04fa019b80248066e137e019b81288066e1142019b80bd8066e0316019b84f18066e11da019b81818066e0a62019b82318066e031a019b829a8066e0a82019b829e814e20317054f00c5c154c0317008300c5c11cc0317046f00c5c1554031704f500c5c02240317054b00c5c23240317069100c5c150c0317053f00c5c14ec0317053700c5c1b64031708a100c5c062c033700cf00cdc217c033702c300cdc0e1c0337028b00cdc162c0337053500cdc160c0337053900cdc14bc0337053d00cdc159c03370acb02a04033e0a9e00cf82a98033e010600cf82398033e08de00cf82aa8033e09ea00cf80448033e012600cf83688033e028600cf808c8033e012200cf80478033e011600cf81218033e0db200cf84508033e144e00cf80c68033e0a8200cf829e8033e0a7200cf829a8033e0a6200cf849b8033e002600cf84ec8033e112600cf84488033e019e019b82978066e0ace019b82298066e1232019b848e8066e0a06019b80778066e01fa019b806e813da019f01430067c0224019f00eb0067c024c019f05830067c2434019f045f0067c1fa4019f00b90067c033c033706d700cdc043c0f05) (ReplayFast.packedGroup 3 0x2f3845080bce0c1202f382a880bce08c602f3836880bce144e02f3817980bde01a602f7842480bde0c8202f7849980bde110e02f7854480bde117602f782ab80bde102a02f782f980bde108202f782a080bde0a7a02f7829c80bde0a6a02f7829880bde11da02f784f180bde126e02f7800980bde139e02f782f680bde10f202f784eb80bde08a602f782d481e6205e704630179c050c05e7054f0179c154c05e700830179c11cc05e7046f0179c155405e704f50179c022405e701190179c024c05e700910179c1b6405e700490179c26fc05e702510179c228405e7054d0179c063405e700cf0179c150405e709e30179c14f405e708ed0179c14e405e70535029840bc6028602f182a780bc60aa6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x490162c26fc058b085f0162c14d4058b05390162c14f4058b05410162c2284058b054d0162c23d4058b03050162c2324058b0acb0162c278c058902f380a180bce0a9e02f382a980bce010602f3823980bce08de02f382aa80bce09ea02f3804480bce027202f3804980bce012202f3804780bce048602f3802480bce04a202f3836c80bce046e) (ReplayFast.packedGroup 0 0x162c1b64058b))))
def a1 : List (Nat × Nat) := [(103,0x1da83880a804c01f80e206102080c005c02d014809004001f), (197,0x3880ff07c83c81e0091030810404001f), (205,0xbf40ac05401c4082031), (271,0x38814107f03e41e40ac04881c40c2041016008003e01c), (329,0xed41c40a081a80cc064030815008202e014808003e01a00b0040014004), (354,0xe205041fc0f907902440fc06102080a003e01c), (376,0x1c407f03e41e40ac04881c40c204101800b004001f), (377,0x3880fe07c83c8122071030810406002d014808003e01c)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9e3010fc1604043f0ac7010fc174c043f09d9010fc1504043f093d010fc14f4043f0531010fc14e40a69018b836c8062e0092018b85048062e137e018b82a78062e0aa6018b80418062e08e6018b82aa8062e09ea018b81328062e0316021f811a8087e043e02bf84e680afe028202bf82dd80afe011a02bf804780afe027202bf845880afe125602bf842480afe0aae02bf82b280afe0dba02bf815f80b160cbe02c5842080b160a8202c5829e80b160a7202c5829a80b1610be02c5803382182057f06d9015fc0124057f0a09015fc062c057f0235015fc087c057f09bf015fc2734057f0141015fc153c057f0553015fc020c057f0265015fc11cc057f0555015fc13d4057f05bb015fc04e4057f092b015fc155c057f0565015fc1b74057f008f015fc022c057f02c5015fc019c057f085f015fc0bfc057f0535015fc278c057f0539015fc0afc0597053d0165c2aac0a8102c5843080b16061202c5829a80b1613c602c5829c80b16059602c5829e80b1615560540810fc1b64043f0049010fc26fc043f054f010fc154c043f0083010fc11cc043f046f010fc1554043f04f5010fc194c043f006b010fc050c043f0069010fc066c043f03ab010fc087c058b05370162c2afc058b053b0162c150c0a7d023580c5808d60db202358024808d61412023584df808d60a9e023582a9808d6010602358239808d608de023582aa808d609ea0235811b808d6011202358046808d6011e02358049808d602720235811a80b16058a02e9817880ba60cbe02e9841080ba615b202e9817c80ba605d203d4817cc153c05f30553017cc020c05f3001f017cc211405f30265017cc050405f3092b017cc24cc05f30839017cc114405f30019048b40ba60aa602e9800f80ba6048202e982a780ba6010602e9823980ba608de02e982aa80ba609ea02e9804480ba6011e02e9804680ba60a9a02e9851f80ba6120602e9841d80ba6112a02e9844880ba605e602e88178c1b6405e300490178c282405e3018b0178c08d405e3054f0178c154c05e300830178c11cc05e3046f0178c155405e304f50178c022405e301390178c023c05e3008b0178c26fc05e302f1017cc217c05f303d5017cc241c05f302ff017cc14d405f30141017cc1b7405f309e3017cc14e405f302bf017cc14f405f30aab02a040bc6058a02f1836c80bc6009202f1850480bc6031602f1811a80bc60a9e02f182a980bc6010602f1823980bc608de02f182aa80bc609ea02f1804480bc6027202f1804980bc6012202f1804780bc6011602f1813280bc6048602f1845080bc60c1202f1823180bc605e202f980a080be6125602f9806980be6109202f9849980be60aae02f9845d80be610ee02f982b280be60dba02f9848480be6108202f982a080be60a7a02f9829c80be60a6a02f9829880be611da02f982c180be613c602f9829780be6126e02f984ec80be60bda02f982298159a05e3054f0178c154c05e300830178c11cc05e3046f0178c155405e304f50178c022405e300930178c024405e3008f0178c022c05e302430178c1b6405e308a10178c28fc05e3039d0178c0a9405e303290178c240c05e309e30178c174c05e302e90178c150405e309d90178c14f405e305670178c14e405e3052f0178c14d405e3053102c140b160db202c5802480b16141202c580c580b16046a02c582a780b160aa602c5804180b1608e602c5823780b160aaa02c5827a80b16011202c5809c80b16011e02c5804580b16011a02c5843080b1607f202c581f980b160a6a02c580a080b16109202c5849980b160aae02c5829c80b160aca02c5829e80b160dba02c582a080b16108202c5855580b160cbe02c5816580b1613c60308811ac153c046b0553011ac020c046b0473011ac11bc046b0555011ac13d4046b0089011ac024c046b008d011ac1b64046b0049011ac26fc046b0251011ac08dc046b08a1011ac050c046b02f1011ac0b14046b0821011ac2b64046b0293011ac08d405f3085f017cc23d405f30535017cc19b405f30539017cc006405f3053d017cc2be40a810293804780a4e0a9e029382a980a4e003e0293842280a4e011a0293832f80a4e0272029382aa80a4e0aa20293806980a4e0c820293841c80a4e12660293844480a4e110e0293822880a4e0032029382d481e62046b054f011ac154c046b0083011ac11cc046b046f011ac1554046b04f5011ac0224046b0091011ac118c046b0a27011ac024c046b06d1011ac0234046b0ad9011ac2084046b065f011ac007c046b0143011ac0464046b008f011ac1544046b01bf011ac0944046b08a1011ac1534046b018d011ac033c046b02f3011ac1434046b0763011ac0a4c046b085d011ac08d405f30267017cc205405f305f1017cc142405f30249017cc09340d0102f3823180bce0a9e02f382a980bce010602f3823980bce08de02f382aa80bce09ea02f3804480bce011e02f3800f80bce108a02f3804680bce012602f3856c80bce104202f3832f80bce048202f3804880bce0db202f382a880bce09a602f3822880bce00da02f3800c80bce102202f3840680bce045e02f382ff80bce161602f3848281672058b01430162c153c058b05530162c020c058b04730162c11bc058b05550162c13d4058b00890162c04e4058b008f0162c022c058b06d90162c0124058b09bf0162c2284058b02f30162c217c058b05350162c14e4058b053d0162c1504058b02c5017cc034c05f30887017cc155c05f302f7017cc0be4060b06910182c2aac060b05430182c14fc060b053b0182c14dc060b058b0182c23b4060b09e3049b40be6020602f9806980be6028602f982a780be60aa602f9804180be608e602f9823780be60aaa02f9827a80be6011202f9809c80be6012602f9804780be60aa202f984a180be6040202f982f880be60a0602f9844480be600f605cc817bc034c05ef054f017bc154c05ef0083017bc11cc05ef046f017bc155405ef04f5017bc022405ef008f017bc154405ef0ac3017bc01c40d59) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2c584bf826aa057f0861015fc14d4057f0539015fc14f4057f0541015fc025c057f008f015fc022c057f06d9015fc153c057f0553015fc020c057f0473015fc11bc057f08a1015fc1824057f08c9015fc1b9c057f054b015fc2a74057f02c9015fc2384057f0967015fc004c057f0459015fc210c057f075d015fc121c057f0a05015fc164c057f0025015fc28ac057f0991015fc049c0a05023581f8808d6153a03fe810fc153c043f0553010fc020c043f0473010fc11bc043f0555010fc13d4043f0089010fc024c043f0091010fc023c043f008b010fc090c043f06d9010fc0124043f09bf010fc29e4043f08a1010fc2874043f0abb010fc152c043f03cf010fc0c8c043f03ef010fc2324043f) (ReplayFast.packedGroup 2 0x2bf843080afe0a6a02bf829c80afe0a7a02bf82a080afe0ba602bf821780afe0db202bf853c80afe057e02c9834880b260b0202c9842080b26107e02c982a180b260af602c9854e80b26059e02c9822c80b26061a02c580e980b160db202c5835780b16011e02c5804580b16009202c582a780b160aa602c5804180b16030a02c5850c80b160fde))))
def a2 : List (Nat × Nat) := [(197,0x1c407c83c81e0091030810404001f), (271,0xe203fc1f20f205602440c0041018008003e01c), (282,0x3880fe07c83c815809203f01f00c002c), (329,0x38814107f02000fe07103080f805c02000f807402000a), (351,0x38814107c83c815809804881fc0c005a02b013808202c014808003e01c), (354,0x344197438814107c83c81c20d40678274122041010007c032014), (377,0x1da83880f907902640c204101800b405202000f807402e010), (379,0x3880fe04001fc0dc06102080c004001f)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2bd853c80af6114202bd817480af60ba602bd841b80af60a8202bd829e80af60a7202bd829a80af60a6202bd807980af6153a02bd81d180af60b0602bd829780af60ace02bd84ec80af60cda02bd849b80af6008a02bd82f082bda01e706d90079c153c01e7046f0079c228401e708d70079c24d401e7066d0079c0114102900b5836c802d6009200b58504802d6031600b582a7802d60aa600b58041802d608e600b58237802d60aaa00b5827a802d6011200b58048802d6012600b580b3802d6016600b5809c802d6011e00b58046802d6137e00b5853c802d60aa200b5811a802d6027e00b58320802d6109200b58499802d601e600b5805a80e9201e706d90079c012401e70a090079c218401e705350079c14e401e7053d0079c150401e7042f0079c154c01e704730079c155401e704f50079c29e401e7054f0079c2a7401e7054b0079c0f9401e708c90079c074c01e708410079c20fc01e7045d0079c1abc01e707f50079c098401e704850079c146c01e708470079c061c059d00b58430802d60a6a00b5829c802d60a7a00b582a0802d60ba600b582a7802d60aa600b58041802d608e600b58237802d60aaa00b5827a802d6011200b58047802d6027200b5853c802d60db200b58048802d6012600b580b3802d6046a00b5809f802d6126600b58424802d6003e00b5808c802d6011a00b5811b802d60c1200b581f7802d607d600b58470802d60b0200b58278802d609ae00b582ab802d608ba00b583fa802d60eb600b58409802d604c200b5845e802d6088200b58233802d6128600b5805a803ce0be600f38076803ce0bea00f383b4803ce04f600f3813681cb2016b0551005ac153c016b0553005ac020c016b0473005ac11bc016b0555005ac13d4016b0089005ac04e4016b013f005ac023c016b0641005ac0464016b0099005ac090c016b06cd005ac047c016b0071005ac1444016b06c5005ac127c016b05c3005ac1da4016b0765005ac02d401e700f303c84059e0aaa016782a88059e0092016780df8059e0db2016784df8059e0aa6016782398059e0a9e016782378059e14f2016784508059e143a0167855d8059e0a96016781e78059e083a016781f78059e0ab2016782318059e0da2016785138059e10ea016781338059e102a016782f88059e0d4a016781248059e049a0167838f8059e02ce06808059c153c016705530059c020c016704730059c11bc016705550059c13d4016700890059c062c016706d90059c012401670a090059c26fc01670a790059c087c016702bf0059c0b2c016703290059c02cc057b09e3015ec0bf4057b0a9d0181402ce0db200b38024802ce137e00b380c5802ce141200b382a7802ce0aa600b38041802ce08e600b38237802ce0aaa00b3827a802ce011200b3810f802ce057e00b38165802ce065200b3842f802ce0a6a00b3829c802ce0a7a00b382a0802ce0ba600b38217802ce011e00b3809c802ce027e00b38499802ce109200b382a8802ce0c8200b3853c802ce016602bd834880af6108202bd841f80af60b0202bd82a180af60af602bd854e80af6060602bd816180af608b202c48059c1b64016700490059c26fc0167018b0059c28240167054f0059c154c016700830059c11cc0167046f0059c1554016704f50059c02240167021f0059c0afc016702cb0059c0ca40167085f0059c14d4016705390059c14f4016705410059c023c016701390059c04fc016709330059c2124016705510059c1904016701190059c025c016700930059c022c01670a790059c08dc016704d30059c1824016708c90059c152c01670a9d0059c2384016702bd0059c0f2c016704590059c210c016700130059c2b9c016703070059c155c0167075d0059c1ecc0167025d0059c11a4016705490059c250c016703bd0059c254c0167034f0059c0be4016702010059c046c016708290059c01cc016706f50059c12740167079d0059c17e4016707670059c02cc0f21034f824980d3e0d9a034f82ba80d3e04ee07528194c153c065305530194c020c065304730194c11bc065305550194c13d4065300890194c023c065301390194c04fc065309330194c2124065300930194c0244065300490194c1b6406530a790194c2284065304630194c1b4406530a270194c0bc4065302f90194c15040653053d0194c14e4065305350194c14c4065308ed0194c0c24065309e3049b40c260db20309817c80c260a820309829e80c260a720309829a80c260a620309823180c260a9e030982a980c2601060309823980c2608de030982aa80c2609ea0309804480c2601260309804880c26011e0309804580c2604860309845080c2613b20309818280c26060e0309843b80c260b020309854e80c260a960309848e80c26121a030982978159a060f008b0183c154c060f04730183c153c060f046f0183c1824060f04590183c210c060f048702c940c160dce030582f980c160b06030582ab80c160a5e030582418159a05f305d3017cc23cc05f3054b017cc2a7405f30581017cc238405f305f3017cc11e40aad02f1809f80bc60a9e02f182a980bc6010602f1823980bc608de02f182aa80bc6102a02f182f880bc6049a02f1803d828e2059706d90165c0124059709bf0165c29e4059702e90165c174c059705410165c14f4059705390165c14d4059705310165c0b2c10bd02e982a680ba6119202e9848180ba60b0202e9854e82b720597054f0165c154c059700830165c11cc0597046f0165c1554059704f50165c0224059700930165c02440597008f0165c022c059702430165c1b6405970a790165c2284059708ed0165c278c059709370165c2764059708d70165c2a74059703a30165c0aac059705830165c14bc0acd02bf809c80afe011e02bf836c80afe009202bf84df80afe0a9e02bf82a980afe010602bf853c80afe0aaa02bf82a880afe046a02bf809f80afe0c8202bf842480afe126602bf816480afe13c602bf815f80b2e075202cb854e80e92059303070164c2a740619) (ReplayFast.packedGroup 3 0x53900f2c14d403cb053100f2c24dc03cb02bf00f2c0b1403cb087700f2c160403cb0a9d00f2c061c03cb01e5017ec152c05fb08b3017ec128405fb04a5017ec177405fb0593017ec144405fb026f017ec08e405fb024d017ec1a0405fb01af035b40b16011a02c582a980b1608e602c582a780b1608de02c5830480b1608ba02c5845e81fd2057f06d9015fc153c057f0553015fc020c057f046f015fc2284057f0609015fc17cc057f0305015fc155c057f066d015fc128c057f0045015fc006400e502bd82a780af60aa602bd804180af608e602bd823780af60aaa02bd827a80af6011202bd804880af608c602bd851380af6012602bd836880af6012e02bd804780af6011602bd812180af60db2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9300f2c2b6403cb082100f2c007c03cb013900f2c026403cb009700f2c024403cb008f00f2c154403cb004900f2c06fc03cb06d900f2c29e403cb04d300f2c228403cb060900f2c118c03cb06d100f2c289c03cb02bd00f2c04fc03cb064100f2c212403cb093300f2c0bc403cb02f900f2c0c2403cb054100f2c217403cb053d00f2c059403cb) (ReplayFast.packedGroup 1 0xf2c154c03cb047300f2c153c03cb008300f2c11bc03cb055500f2c13d403cb008900f2c023403cb))))
def a3 : List (Nat × Nat) := [(89,0x7101f20f207802440e2041018008003e01c), (90,0x7101f20f207802440e204101800b004001f), (121,0x7102500fe07903800fc07103501980c004101800a4014004), (179,0xe204b02500ff07c83c81580910388180082030), (242,0x3880fe07c83c8122071030010406002d014808003e01d), (354,0xe205040aa041012008003e01d), (356,0x3880f907902b013809203e018005801c), (357,0x1c407f03e41e409103f0180082030016808003e01c), (372,0x6ed0e203f81f20f204901f80f8060), (376,0x1c40bf04b02500af04881fc0e206502080c005a029), (386,0x7032e815541e40a204901a80cc064), (387,0xe205040aa041012008003e019), (423,0x3971c0c2fc0fe07c83981b00c905c02000fe06e035819007c03b)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x19d82a9806760106019d82398067608de019d82aa8067609ea019d804480676011a019d836c806760092019d85048067600ae019d80f28067608ba019d8063806760eae019d8119806760286019d81328067604be019d855d80676055a019d826580676047e019d83d38067604b6019d8517806760b1a019d829b806760a76019d829f806760a86019d84ff806761142019d8438806761402019d82c2806760aee019d82b3806760562019d80b0806761406019d83488067609ae019d8278806760232019d8075806760122019d82a880676037e019d82698067604f2019d83538067610ce019d827f806760e4a019d80d98067602e2019d80b78067609c2019d810e80676037a019d80cb806760aba019d827980676008a019d840a806761286019d815e80676048e019d8268806760962019d80ce80afe0ece02bf83bf80afe04d202bf812e8181a033b086700cec0584033b025900cec02c4033b00af00cec1c8c033b02c700cec2194033b019d045a40af610ce02bd812d80af6009202bd80b080af6028602bd82a780af60aa602bd804180af608e602bd823780af60aaa02bd827a80af6011202bd807580af6012202bd836c80af6114202bd830480af60aa202bd83be80af60b2602bd840680af60eea02bd813480af6090e02bd816380af6045e02bd83bf80af603a202bd839180af6015e02bd80ce80af6116e0864805bc14fc016f0543005bc1a44016f0431005bc280c016f0143005bc153c016f0553005bc020c016f0473005bc11bc016f0555005bc13d4016f0089005bc04e4016f00eb005bc0244016f0551005bc0124016f01bf005bc2284016f00cd005bc0474016f06ad005bc1fc4016f026f005bc250c016f05df005bc219c016f0815005bc0594016f0249005bc1a04016f0199005bc13a4016f0939005bc21a4016f00b1005bc02dc0f0502ad812080ab610c202ad829a80ab60a7202ad829e80ab60a8202ad80a180ab604ca02ad807580ab6011602ad804680ab60aaa02ad82a880ab6009202ad80df80ab60db202ad82a980ab609ea02ad82a780ab6069a02ad82a680ab613c202ad846480ab605a202ad84f280ab6112a02ad83d680ab6108202ad848780ab6156a02ad805480f9a04bf0241012fc218404bf0535012fc14e404bf053d012fc150404bf008b012fc023404bf06d9012fc154c04bf0473012fc29e404bf08a1012fc152c04bf091b012fc0d2c04bf08c9012fc2a4c04bf09e1016740796028601e58132807960a9e01e582a980796010601e582398079608de01e582aa8079609ea01e5804480796027201e58048807960db201e5853c80796046e01e58304807960aa201e580c580796157601e580f28097e0192025f805c8097e043e025f82c68097e0a6e025f829d8097e0a7e025f82a18097e1532025f840a8097e08ce025f856a8097e00de025f8371822aa043f08a1010fc27b411d900b980a1802e60a9e00b982a9802e6010600b98239802e608de00b982aa802e609ea00b98044802e6027200b98066802e6023a00b983f8802e60d5a00b98082802e2019308710064c28d4019309e3010f402e60a9e00b9808e802e6019a00b9823e802e608ee00b98075802e6012200b98045802e6150600b98488802e6017200c9800b803260dd600c98057803260f0200c983fb80326000200c983c48032601920730810fc0ab4043f09a1015840796069a01e584d080c3a0317030d00c5c268406950057836c8015e0092005785048015e137e0057853c8015e03160057802b80796016a01e580598079600ce0126805ac1b64016b006b005ac01a4016b03a9005ac2a740749005780c58015e04860057836c8015e0092005785048015e137e005782a78015e0aa6005780418015e08e6005782378015e0aaa0057827a8015e14f2005784508015e0112005780468015e011e005780488015e01260057809c8015e00ae00b58059802d6024e00b58231802d6016a01e5816280796003e01e584108079615b201e580c3807960cda01e5849380796143a01e5854e80796085201e5821180796054601e584b980796122e01e5812f80796126601e5843d8079613620ac880c3c0114030f001900c3c2044030f044303b14049e07a60127854e80f22016b018b005ac1b64016b0049005ac2824016b021f005ac29e4016b0057005ac02cc016b02cb005ac153c016b0553005ac020c016b0473005ac11bc016b0555005ac13d4016b0089005ac024c016b008f005ac090c016b0463005ac02d4024f0a9d0093c242c024f03270093c240c024f09e30093c2864024f05d30093c0b9c024f08630093c21ec024f03070093c1aec024f08770093c01e40d7100b5853c802d60db200b58024802d6141200b580c5802d600ae00b58059802d60a9e00b582a9802d6010600b58239802d608de00b582aa802d609ea00b58044802d6012600b58048802d6011e00b58045802d6048600b58450802d6124e00b5818f802d613b200b584f180b6a016703e90059c2a7407ed005782a78015e0aa6005780418015e08e6005782378015e0aaa0057827a8015e01120057809c8015e0126005780488015e011e005780468015e03160057836c8015e0092005785048015e137e0057853c8015e0aa2005780598015e02ce0057805a8015e10420057856c8015e03ca0057842f8015e0a6a0057829c8015e0a7a005782a08015e085e005782e98015e05d20057809f8015e0c82005784248015e12660057802b8049e153a012782a58049e078e012784648049e03a6012784208049e107e0127822e8049e0d5e012783fa8049e04c2012782428049e0a36012784238049e030e02c2802bc217c00af0535002bc14e400af053d002bc150400af0553002bc007c00af0099002bc025c00af008f002bc023400af06d9002bc153c00af0083002bc11cc00af046f002bc228400af0609002bc238400af0961002bc117400af02c5002bc19b400af075b002bc006400af00570093c223c024f07630093c1444024f04490093c049c00e5) (ReplayFast.packedGroup 4 0x8d005bc1544016f04d3005bc2284016f06a7005bc28bc016f058d005bc14dc016f053b005bc14fc016f0543005bc1a44016f0a01005bc280c016f00b7007cc06cc01f3045d007cc031c01f304cb007cc067401f30757007cc1e9c01f3023f007cc01f401f30079007cc278401f30233007cc17d401f30963007cc087401f30247007cc119c01f30465007cc134401f30a3d007cc250c01f304bb007cc23e401f3055f007cc065c01f300f900e4c034410cd00f980b2803e60e7600f9812b803e6039200f983fe803e601f20342810ec14fc043b0543010ec280c043b0143010ec0994043b0139010ec0244043b054f010ec154c043b0083010ec11cc043b046f010ec1554043b04f5010ec1544043b04d3010ec09e4043b0609010ec164c043b04a7010ec2a2c043b0a97010ec09dc043b077d010ec2034043b0269010ec21a4043b01e70303406ce048201b380a1806ce0a9e01b382a9806ce010601b38239806ce08de01b382aa806ce09ea01b38044806ce027201b38048806ce011a01b382a8806ce115601b38454806ce018a01b38372806ce024201b38371806ce0de601b383e1806ce08da01b38037806ce021a077c80cec1b64033b004900cec2824033b005700cec153c033b055300cec020c033b047300cec11bc033b055500cec13d4033b008900cec0794033b026500cec097c033b0abb00cec0ab4033b014300cec04e4033b04cb00cec01f4033b019d00d9c041c036700d103b7406760a9e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x553005bc020c016f0473005bc11bc016f0555005bc13d4016f0089005bc0794016f0265005bc097c016f0abb005bc0ab4016f04d7005bc13c4016f0143005bc04e4016f) (ReplayFast.packedGroup 0 0x5bc1b64016f0049005bc2824016f0057005bc153c016f))))
def a4 : List (Nat × Nat) := [(43,0xe203e41e40f0048810404001f), (89,0x3880f907903c015809203e01c00c002c), (90,0x3880f907902b015007c0388180082031), (91,0x1c407c83c81e0091038818408203001600a4040018), (92,0x1c407f01fc0f8071030815c0820300148080038019), (100,0x3880f907902b01240910160078038018), (147,0x3880f907903c015009203e01c00c0028), (195,0x4a023c03e01b80c005a029010007c034007), (197,0x3880fc07902b012409103e00b003c01c), (242,0x3880f907902b0122071030810406002c014808003c01c), (271,0x17403880f20490078038010), (303,0x38814107e03e41e40ac048818408202c014808003c01d), (342,0x7102820fe07c83c815809103f01c40c2041016008003c01d)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9d80418027608e6009d8237802760aaa009d827a802760112009d809c802760232009d8075802760126009d8045802760aa2009d802480276037e009d836c80276137e009d853c80276046e009d8269802761142009d8353802760c12009d810f802760172009d8437802760b16009d805b802760a6e009d811e802760a76009d829f802760a86009d83488027613fe009d8500802761406009d8464802760a96009d82788027609ae009d855d802760a9a009d8566802760146009d812d8027608ee009d805d8027615ce009d822c802760ec2009d83f980276147a009d856b802761286009d83af80276045e009d8433802760bea009d808d8027615a2009d8131802760476009d803680276088a009d80b28027600f6009d843480276159e009d83ce80276013a01b382ce806ce0e6601b38118806ce0ff601b38569806ce048e01b38268806ce031a01b38279806ce097e01b38498806ce0cfa01b384a4806ce02f204e080c6c063c0f4900a382a18028e0d2200a380a18028e119200a382a68028e140600a382a78028e0aa600a380418028e08e600a382378028e0aaa00a3827a8028e011200a380498028e027200a385668028e040200a3826b8028e0aa200a380df8028e046e00a384508028e0c1200a384548028e15ae00a3825e8028e04ce00a382f88028e01fa00a382358028e115600a381268028e00f600a380298028e0ee600a383718028e0ede00a380388028e04de00a380838028e10ce00a380b28028e0d0200a380c88028e09d200a3810d8028e031a00a3822b8028e018600a383e18028e0ff200a380578028e0e6a00a3805181e12018702610061c030c0367072d00d9c082c10c9018d808c806360116018d82c9806360ebe018d83ae806360932018d821e8063609ee018d80578063601c2018d83c2806360ff2018d805181cd201730237005cc1b640173021f005cc14c401730535005cc14e40173053d005cc150401730143005cc09940173054f005cc154c01730083005cc11cc0173046f005cc1554017304f5005cc022401730139005cc0464017300eb005cc024c01730091005cc022c01730049005cc26fc01730a79005cc182401730551005cc118c017306d1005cc289c01730003005cc152c01730abb005cc1534017302f1005cc28f401730543005cc14fc0173053b005cc14dc01730533005cc02dc017300b900c6c273c031b00f900c6c0634036700bb00d9c1164036708bd00d9c1dfc0367075f00d9c01c40367006d00d9c1df40367010d00d9c2b4c0367007b027d40636119a018d8465806360a9e018d8237806360aa6018d80418063608e6018d82aa8063609ea018d8044806360122018d823180636139e018d811e80636144e018d8049806360da2018d80a1806360272018d804c806360aa2018d8420806361296018d8090806360dc6018d8361806360ede018d80378063600e2018d82fb806360efa018d82d880636021607e8807cc28f401f30543007cc14fc01f3053b007cc14dc01f30533007cc026401f30093007cc1b6401f3054f007cc154c01f30083007cc11cc01f3046f007cc228401f30609007cc1b9c01f305f3007cc161401f30557007cc120c01f304a1007cc129401f30593007cc1b0c01f30457007cc19b401f30567007cc14bc01f30579007cc26840b0d00b78450802de146a00b784f1802de134209648001c153c000704630001c289c000705530001c11cc000706d10001c09440007018d0001c0bc411e500018132800060a9e000182a9800060106000182398000608de000182aa8000609ea000180448000601d60001804580006011a0001802b800060db200018024800061412000182a880006037e000184df8000614f20001811b800060002000384288000e10a6000381d48000e06720003829b8000e145e000384f68000e043e0003855d8000e13c20003829d8000e112a0003822a8000e07560003829f8000e0f5a000382a18000e11560003805d8000e156a000383f98219a000301430000c09940003054f0000c154c000300830000c11cc0003046f0000c1554000304f50000c0224000300eb0000c02440003008b0000c0234000300570000c1b64000300490000c2824000305510000c06fc000302370000c0794000302410000c097c00030abb0000c0ab4000300b70000c08f4000304550000c03e40003047b0000c02ec000300c70000c243c000304cb0000c21340003075f0000c1e04000307570000c1e9c000300af0000c08fc000300010001c000c0367023b00d9c098c036705d100d9c19f4066100f9805b803e60a9e00f982a9803e6010600f98239803e608de00f982aa803e609ea00f98044803e6011600f9836c803e6009200f98504803e600ae00f980f2803e608aa00f983d6803e6012200f98541803e6011a00f98120803e6112a00f9811e803e604ca00f9812f803e6157600f98156803e609e200f98430803e60a6a00f9829c803e60a7a00f982a0803e6028600f9853c803e604f200f98450803e6115600f98420803e60a8600f98373803e60a7e00f982ad803e60a7600f9829b803e60b1a00f982c1803e60a5e00f9807c806ce102601b382b4806ce03aa01b380ce806ce0af601b38083806ce036601c9823382a8a0367054f00d9c154c0367008300d9c11cc0367046f00d9c1554036704f500d9c02240367008d00d9c09040367089500d9c08f40367014300d9c09940367011900d9c02440367060900d9c289c0367069500d9c179c1541019d82a98067608e6019d8450806760aa2019d849c8067201f3023d007cc153c01f30553007cc020c01f30473007cc11bc01f30555007cc13d401f30089007cc024401f306d9007cc182401f30453007cc008401f300f900d9c159c0367069500d9c28140367046500d9c2b6c0f81019d822a806760482019d8419806761016019d8409806760466019d8130806760ad2019d84c6806760416019d8106813a201f304a1007cc114c01f30021007cc159c01f305b3007cc28141101) (ReplayFast.packedGroup 4 0xb982a7802e60aa600b98041802e608e600b98237802e60aaa00b9827a802e6011200b98045802e600ae00b98000802e6013a00b9822a802e60f5a00b98046802e6048200b9844a802e6047a00b9836c802e6009200b984df802e610be00b9829a802e60a7200b9829e802e60a8200b98049802e615b200b98410802e6028600b9809c802e60aa200b980df802e614f200b9813c802e6114200b98560802e6014600b98420802e6115600b98464802e60dce00b982a1802e60a7e00b9829d802e60a6e00b982c5802e60b0600b98297802e615b600b98413802e60f8200b983d9802e60ab600b9805c806760f8e019d84098067601b2019d8070806760ad2019d84438067603aa019d82ab806760366019d82a580676033a01c98083815ea0367027d00d9c02240367011900d9c1ac40367064900d9c1d9c0367049702f9402e6027200b9804b802e6012600b9836c802e60a9e00b982a9802e6010600b98237802e60c1200b98229802e6040200b982b3802e60aae00b98336802e6094600b98223801ca0147023d0051c0904014702650051c153c014705530051c020c014704730051c11bc014705550051c13d4014700890051c03ac0147008b0051c1b64014708a10051c02ec014700c70051c132c014708350051c1e040147023f0051c08ec01470adb0051c098c0147067d0051c25640a5d009d80a18027604ca009d82a7802760aa6))
def a5 : List (Nat × Nat) := [(0,0x7101f20f207802440e206102080c0058020), (1,0x1da8d5e1c40bf05c0258128057824410007102080c005a029), (78,0xe203e41e40910388184082030016808003c01c), (81,0xe202f815008003f81840aa04101800a004001e00e8064014004), (91,0x5d20e203e41e40920488078038018), (92,0x1c407c83c81e009103f81c40c204101800a0040019), (97,0x68907e83e81e80eb05e01840ba05b), (124,0x38187102820f204881a80cc06402080c005a02400f0070032006), (198,0x67832416e0af04b0238110087)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf9800a803e6104e00f983e0803e60f6600f9812e803e6088e00f981de803e612a600f984e3803e600e600f98470803e604ee00f98011803e60ea600f98405803e6102600f98274803e604c200f981e0803e6043600f9810581cb2018b0a790062c1b64018b00490062c26fc018b085f0062c14d4018b05390062c14f4018b05410062c174c018b02e90062c2284018b00570062c0274018b05430062c14fc018b053b0062c14dc018b058b0062c229c018b01610062c28bc018b05550062c1544018b01bf0062c096c018b04790062c155c018b00c5007cc060401f306a3007cc1c1c01f30703007cc05c401f301790270403160a9200c58304803160a9e00c58237803160aa600c582398031615ce00c5809f8031610be00c5829a803160a7200c5829e803160a8200c582e98031608aa00c5811e80316027200c5804980316011600c58046803160db200c58041803160aaa00c5827a803160aa200c5826980316114200c582c08031612c200c584a1803160cda00c5800a80316104e00c583d98031604ba00c5824280316077a00c584a9803160eb200c581a78080201730a79005cc1b640173009d005cc150c0173053f005cc14ec01730537005cc14cc01730139005cc046401730093005cc024401730049005cc26fc01730553005cc11cc0173054f005cc11bc01730237005cc087c017300b7005cc14c40173058b005cc14d401730463005cc14e4017306d1005cc289c017309cf005cc14f401730541005cc174c017302e9005cc04fc017302f1005cc000c017300f9005cc152c01730a9d02c0402760d22009d84ad802761192009d854e8152a0003054f0000c154c000300830000c11cc0003046f0000c1554000304f50000c0224000301390000c0464000300eb0000c025c000300930000c02440003008d0000c015c000300490000c1b6400030a790000c0994000301430000c0004013b009d005cc208401730ad9005cc02e4018b04630062c1b44018b0a270062c06cc018b0a2f0062c14c4018b05350062c14e4018b053d0062c1504018b00030062c152c018b0abb0062c1534018b02f10062c0724018b00290062c232c018b08cd0062c252c018b05570062c1b04018b077d0062c0314021b08410086c0474021b06bf0086c2a7c021b010d03c140316028600c58062808360242020d83e180836021a076e8014c118c005301390014c0264005300970014c024c005300910014c153c005305530014c020c005304730014c11bc005302370014c1824005306e70014c17cc005305570014c120c005304a10014c128c005304a50014c164c005301e50014c28e40053024d0014c14440053002903bc4079608c601e582a7807960aa601e580418079608de01e5830480796102201e584068079600e601e58222807960b3a05ce80e4c153c0393055300e4c020c0393047300e4c11bc0393055500e4c13d40393008900e4c024c0393046300e4c1b440393008d00e4c2b640393082100e4c050c0393009100e4c18240393047900e4c11ec0393045d00e4c132c039306c100e4c164c0393007900e4c1df4039304870569406ce0a9e01b382a9806ce010601b38239806ce08de01b382aa806ce09ea01b38044806ce012201b38231806ce144e01b38049806ce0da201b38046806ce013a01b3856c806ce104201b38120806ce028601b38132806ce023201b38045806ce0aa201b38024806ce037e01b3836c806ce14f201b3813c806ce114201b38304806ce112a01b3822a806ce139e01b3834a806ce0f5a01b38336806ce094201b38060806ce033a01b380d980726157601c982a58072615e201c984598072602c201c9813380726102a01c982f8807260d4a01c9812480726049a068080d9c12840367054d00d9c279c036708b300d9c05840367081500d9c17c4036705e700d9c09240367024d00d9c09bc0d01019d82a78067608de019d82a9806760106019d8239806760aaa019d827a806760112019d80488067608c6019d84e780676144e019d8049806760da2019d80a1806760c12019d823d806760176019d8573806760d82019d82d8806760efa019d823082b4a0183054f0060c11bc018305530060c1554018304f50060c118c018300830060c1824018304730060c1a54018302750060c1284018300890060c022c018304550060c1eb40183008d0060c0904018308950060c024401830a270060c024c018306d10060c04e4018302f10060c0304033b05b300cec10ec0b6900c182a78030608de00c182a9803060aaa00c1827a8030608c600c18041803060c1200c18239803060d2a00c1825080306011200c18049803060da200c180468030615b200c1841080306028600c180488030608f600c1805d80306099600c183608030600f200c1856981df201730001005cc154c0173054f005cc020c01730473005cc11bc01730555005cc13d401730089005cc015c0173009d005cc208401730143005cc099401730139005cc03ac01730093005cc1b6401730049005cc26fc01730a79005cc09e4017300b90060c28bc0183058b0060c14dc0183053b0060c14fc018305430060c1a4401830a030060c23240183054b0060c2aec0183054d0060c2b04018302010060c2a3c018304cb0060c1edc018304bd0060c22ac018308ef0060c0314018301210060c27ec018307c30060c1fe4018300b10060c1cd4018300c103c6402e60db200b98024802e6137e00b9842f802e60a6a00b9829c802e60a7a00b982a0802e60aa600b98239802e6000200b982a7802e6010600b98237802e60aaa00b9827a802e6011200b98046802e6012600b9802b802e6013a00b9856c802e6048200b98132802e6011600b9853c802e6046e00b9844a802e608aa00b983d6802e60172019d806b806761082019d8464806760a96019d855d8153201af008b006bc115401af07ad006bc050c01af00eb006bc02ec01af00c7006bc243c01af07d3006bc20d401af0781006bc02c401af00a9006bc111401af07a1006bc035c0f39) (ReplayFast.packedGroup 3 0xa2f0062c229c018b05390062c08f4018b04550062c0584018b053d0062c1504018b05d30062c0ba4018b013f0062c031401f300f90086c0f3c021b03870086c0a2c021b03d70086c0604021b05830086c14bc021b0adb0086c159c021b08270086c1f04021b07b30086c19b4021b022f0086c111c021b055b0086c271c021b01d90086c23fc021b07130086c008c021b02330419403e610be00f9829a803e60a7200f9829e803e60a8200f9822a803e6047a00f98120803e60a9e00f982a9803e6010600f98239803e608de00f982aa803e609ea00f98044803e6012e00f98045803e6011a00f9836c803e60aa200f98269803e6114200f98304803e609e200f9826b803e6153a00f984b0803e60cda))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4730062c153c018b00830062c11bc018b05550062c13d4018b00890062c0234018b00930062c015c018b00010062c1b64018b00490062c2824018b00910062c059c018b00b90062c2b64018b08210062c29e4018b009d0062c150c018b053f0062c14ec018b05370062c022c018b09bf0062c09e4018b08a10062c217c018b058b0062c14d4018b) (ReplayFast.packedGroup 0 0x62c154c018b))))
def a6 : List (Nat × Nat) := [(0,0x3880f907903c01220710308104060020), (20,0x1c0c38814107902bc12208003f81a80cc06402080c005a02900e8060014004), (78,0x1ac43880f907902480f8060), (92,0x1c40a083f81f20f204881c40c004101800b403c01c), (96,0x71015e09103f81f00f0071030810406002d014808003a019), (98,0x7101f20f207802440e204101800b4050020), (107,0x5040fc07103081680aa04101b80a004001e00e8064020004), (206,0x1c403901c40c205502080c005a0290100064014004), (242,0x71026c12803b010406002d01480980440180090040014004)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x728080c05040203054f0080c154c020300830080c11cc0203046f0080c1554020304f50080c02240203008b0080c1824020300bb0080c132c020308bb0080c20d40203023f0080c098c0203023b0392403ce048200f3807c803ce0a8600f3829f803ce0a7600f3829b803ce114200f382a9803ce0a9e00f3842f803ce120e00f382c5803ce122600f3829a803ce0dba00f38517803ce0a5e00f3829c803ce112a00f3856d803ce0a7a00f3844b81502018b02650062c0004018b00f90062c150c018b053f0062c14ec018b05370062c14cc018b00570062c1b64018b00490062c26fc018b0a790062c08dc018b021f0062c00a4018b00f30062c02dc018b05310062c14d4018b05390062c14f4018b05410062c174c018b09030062c242c018b04f10062c2aec018b00c5051f403e60d2200f98501803e60aca06dc8062c118c018b054f0062c154c018b00830062c11cc018b046f0062c1554018b04f50062c0224018b00910062c022c018b05510062c2a0c018b09cf0062c031401f30a05007cc19b401f30a2d007cc115c01f3006d03ae40316028200c582aa803160a8200c582e980316120600c584858031609ae00c582a7803160aa600c580418031608e600c582378031609ea00c580448031601d600c5804c80316012600c58304803160d8600c5802980316094a00c5813d80316024200c5835d803160ef600c582ab8031604da00c582b2803160e5a00c5836e8031604c200c58348803160ad200c580f78031603d600c582b6803160ad600c5805d8031615ce00c5845d803160efe00c580688031201e708a10079c249401e709a10494403160d8600c5802980316023e00c5835d803160ef600c583c980316020207868014c0bfc005309a1019e400060a9e000182a9800060106000182398000608de000182aa8000609ea00018044800060126000180488000600ae0001836c8000600920001850480006137e0001853c80006046e00018450800060aa200018000800a602ce0029804e800a60a860029829f800a60a760029829b800a6005200c58428803160b1a00c5843080316046a00c585178031613da00c5845380316043e00c5829a80316047a00c5829c80316018a00f3807c803ce01e6010d848d80436140a010d83e08043600da010d800a828b201e706d90079c2a7401e703eb0079c0a3401e500f9829e803e608aa00f9811e803e6027e00f9853c803e60db200f9804e803e60a8600f982a7803e60aa600f98041803e608e600f98237803e60aaa00f9827a803e6011200f9809c803e6013200f98045803e6011a00f98024803e6114200f9821b803e6004200f98416803e60f4e00f98419803e60ad200f98130803e6089a00f98288803e6094a00f98090803e60bca00f982d3803e6023a00f98418803e6002e00f983b8803e60f8200f983d9803e604de00f98083803e6045e00f982ad803e60af600f980ea803e613ea08d48062c0124018b01610062c08f4018b0a790062c1b64018b054f0062c154c018b00830062c11cc018b046f0062c1554018b04f50062c0224018b00930062c0244018b01670062c08d4018b09bf0062c0274018b05430062c14fc018b053b0062c14dc018b08510062c1544018b01bf0062c2284018b025b0062c11e4018b047b0062c155c018b00c5007cc03cc01f303ef007cc246c01f30181007cc1a8c01f30a05007cc1c1c01f3023b03e0403ce0aae00f38430803ce0a6a00f3829c803ce0a7a00f382a0803ce0ba600f3811e803ce027e00f382a7803ce0aa600f38041803ce08e600f38237803ce0aaa00f3827a803ce011200f38048803ce0db200f3813c803ce114200f38278803ce153a00f382c0803ce071200f384b3803ce140a00f3844082aa2018b08610062c14d4018b05390062c14f4018b05410062c174c018b04550062c04fc018b05430062c153c018b05530062c020c018b04730062c11bc018b05550062c13d4018b00890062c0244018b008b0062c0234018b0a790062c1824018b05510062c0084018b082d0062c1e9c018b08330062c15a4018b04850062c22f4018b02330062c2664018b084d0062c20d4018b04670062c156c018b022f0062c01c4018b01d50062c1c4c018b01810062c1604018b03ef0062c13c4154d0029836c800a6009200298504800a60a9e002982a9800a6010600298239800a608de002982aa800a609ea00298044800a6012600298048800a60002002980b3800a6011a0029802b800a614f200298450800a6017200298410800a615b200298062800a608c600298368800a6144e00298014803ce05d200f38079803e60ba600f9841b803e6153a00f982a0803e6070200f981d1803e60a7a00f984f0803e60a7200f98177803e60a6a00f984e7803e60a6200f98336803e60b0600f982978159a0053054f0014c154c005300830014c11cc0053046f0014c1554005304f50014c0224005300910014c118c00530a270014c024c005306d10014c023400530ad90014c2084005301390014c0464005300490014c1b6400530a790014c09e40053013f0014c0bc4005300230014c28bc00530029007cc14c401f30535007cc14e401f3053d007cc150401f305d3007cc000c01f30581007cc2a740a95002382a78008e0aa6002380418008e08e6002382378008e0aaa0023827a8008e0112002380488008e08c6002385138008e0126002383688008e0132002383048008e08aa0023834a8008e09420023813a8008e01f2002382da8008e08be0023821d8008e08c2002384e38008e0b66002380118043602420510807cc153c01f3046f007cc154c01f30555007cc13d401f30463007cc020c01f30609007cc11cc01f30695007cc128401f30089007cc024401f309cf007cc115401f3013f007cc289c01f30093007cc1b4401f3008d007cc2b6401f30821007cc04e401f3008b007cc154401f3047b007cc22f401f30487007cc1b0401f305b1007cc1d6401f30835007cc1df401f307e9007cc01f401f30071007cc042c0f15) (ReplayFast.packedGroup 3 0x78700e4c124c0d9101b382a7806ce08de01b382a9806ce0aaa01b3827a806ce08c601b38041806ce0c1201b38239806ce0d2a01b38250806ce0aae01b382b2806ce04ea01b38044806ce011601b3822a806ce0f5a01b38048806ce139e01b38541806ce011a01b38120806ce112a01b38049806ce15b201b38410806ce013201b3804b806ce0aa201b38269806ce020201b3848b806ce10ee01b38228806ce08a601b3848c806ce053a01b382a3806ce101601b38409806ce04ba01b38130806ce053e01b384a8806ce021a01b380a1806ce0ae601b38151805c609ae0171810d805c60416072c80a1c01540287011f0288404360a9e010d82a9804360106010d8237804360c12010d8023804360236))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x46300e4c273c0393008b00e4c2a0c0393045500e4c02340393009300e4c2b640393082100e4c1b640393060900e4c15440393025b00e4c11ec039300bb00e4c031c03930ae700e4c20d40393075900e4c1d5c0393023b00e4c01b40393023f00e4c01e40393000d00e4c1df40393072500e4c1dec0393051300e4c0e74039305a300e4c16840393) (ReplayFast.packedGroup 1 0xe4c153c0393046f00e4c154c0393008300e4c11cc0393055500e4c13d40393008900e4c02440393))))
def a7 : List (Nat × Nat) := [(0,0x1c407c83c81e00910388104060020), (17,0x1c403f81f00f0071032010406002d014808003a019), (20,0x3880f207802a012409103800a003c01c), (98,0x7101f20f207802440c204101800b404001c), (121,0x1c408e04601f20f207802a0124091038018405002000f0074014004), (124,0x1ac41e0070), (128,0x1c405f027c11c07f0308154082030012008003a019), (134,0x71026c07f0338104052016), (161,0x9d01fc0d603e01e00ec05a01a), (184,0x1fa0f4075837019a0bb), (217,0x3880f907903c017c09f04701fc0f8070030810406002d014808003a019), (228,0x7101e40f005f027c11c07e03e01e00e006102a810406002d014808003a019)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb384d080c8a00af0091002bc024c00af0167005c400a60db200298024800a6137e002982a7800a60aa600298041800a608e600298237800a60aaa0029827a800a614f200298132800a6007e00298020800a6006e00298517800a6016e00298043800a60a6200298299800a610de00298048800a601260029808c800a602720029829a800a60a6e00298231800a60a720029829d800a60da200298513800a60a7a0029829f800a60a82002982a1800a600060029851e800a60a9600298178800a61576054c8000c1b64000300490000c2824000309bf0000c154c000304730000c1554000304f50000c29e4000302370000c22840003054f0000c015c000300010014c02d4005300f90014c150c0053053f0014c14ec005305370014c00a4016700670059c0d1c016703f70059c21840167038b0059c0fcc0167028f0059c02cc018b058d0062c2684018b0a9d0062c2aec018b05350062c155c018b0a2f0062c087c018b05830062c2734018b05390062c1594018b052f0062c0504018b053d0062c1b74018b05670062c16ec018b05410062c0234018b008b0549400a60db200298024800a614120029802b800a600020029805a800a601f2002982a1800a60a7e0029829d800a60a6e002982aa800a60aa2002980df800a6137e002982a7800a60aa600298041800a608e60029827a800a614f20029811b800a610be002981e9800a6120e00298093800a60b160029819e800a6005200c5829a80316153a00c5855d803160dba00c585178031613da00c584f0803160a7200c584e68031608aa00c5829e80316028200c582a0803160b7600c5804680316011600c5844a803160f5a00c5842780316112e00c5842080316003600c5803880316018e00c5855a803160c3200c5806880f12016b0555005ac1544016b0049005ac06fc016b06d9005ac26fc016b054f005ac154c016b0083005ac11cc016b046f005ac13d4016b0a79005ac08dc016b0653005ac01ac016b0069005ac066c016b00b50062c0234018b008b0062c03ac018b08530062c0ea4018b03390062c14dc018b02650062c28bc018b09ed0062c087c018b0abb0062c2784018b053b0062c1154018b08950062c0eac018b053f0062c1eb4018b05430062c22ac018b00bb0062c2ad4018b07f304334000600ae0001836c8000600920001850480006137e000182a7800060aa6000180418000608e600018237800060aaa0001827a8000614f20001811b800060112000180468000601220001804980006012e0001800080316018a00f78059803de024e00f78231803de01e600f78410803de15b200f7807b806ce125e01b38336806ce086a01b38022806ce139e01b380f2806ce145e01b38251806ce0a6201b382ab806ce0a6a01b382b2806ce0a7201b3836e806ce0a7a01b382a0806ce0ba601b38481806ce0b0201b3854e8242a01ef08a1007bc249c01ef0a9d007bc0e6c01ef02a3007bc242c01ef0567007bc240c01ef052f007bc174c01ef0583007bc150401ef0531007bc14f401ef0539029a403ce14f200f3855c803ce153a00f381bc803ce134203268062c0004018b00f90062c150c018b053f0062c14ec018b05370062c153c018b05530062c020c018b04730062c11bc018b05550062c13d4018b00890062c022c018b008d0062c015c018b06d90062c0124018b0a090062c26fc018b02370062c2284018b00c50079c214401e7058d0079c218401e7038b0079c0fcc01e7028f0079c28bc01e709ed0079c087c01e705830079c14d401e705570079c14bc01e705390079c159401e705670079c14f401e706dd0079c2a4c0a8100c580008031600ae00c5836c80316036600c58062803ce050a00f384f080a0a018b06d90062c015c018b00010062c06cc018b01d90062c09e4018b02370062c0124018b02510062c031401e709bf0079c153c01e705530079c020c01e704730079c11bc01e705550079c13d401e700890079c023401e7008b0079c208401e700930079c2b6401e700f3007bc28bc01ef0531007bc14d401ef0539007bc14f401ef0541007bc174c01ef0265007bc29e401ef0903007bc242c01ef0abb007bc03dc03d70a3f00f5c050403d7046300f5c03ac03d7009700f5c024403d7055100f5c134c03d708a100f5c07ac040309e10100c248c0403066d0100c01140403077d0100c0794040302690100c09dc0403011d0100c181c0403025d0100c0b8c040308ef0100c155c040308410100c15940db901eb8231807ae01f201eb82a1807ae0a7e01eb829d807ae0a6e01eb8299807ae0db201eb82a7807ae08de01eb82a9807ae0aaa01eb827a807ae0aa201eb8269807ae04f201eb8450807ae056601eb8490807ae0cda01eb8022807ae101a01eb83be807ae03ca01eb82ad807ae04d201eb813b807ae03ce060680e4c1144039101d9815b8076613c20332807bc240c01ef0a3f007bc050401ef0463007bc154c01ef0473007bc153c01ef0083007bc11bc01ef0555007bc13d401ef0089007bc023401ef0093007bc2b6401ef0821007bc04e401ef00eb007bc025c01ef0091007bc182401ef0551007bc11e401ef047b007bc117401ef00c7007bc132c01ef08bb007bc155c01ef0593007bc1d5c01ef007d007bc01e401ef00d1007bc159401ef04a7007bc121c01ef000d007bc1dec01ef0909007bc1dfc01ef01c9007bc043401ef08c1007bc203401ef077d007bc1e4c01ef00f70364407260aa201c982a78072600e201c9803680792036706d900d9c0124036709bf00d9c015c0367054f00d9c154c0367008300d9c11cc0367046f00d9c1554036704f500d9c02240367008d00d9c022c0367000100d9c03140367082100d9c024c03670ad900d9c03cc0367046300d9c09040367026500d9c02440367055100d9c06fc03670a7900d9c09e4036708a100d9c18240367089500d9c1154036709cf00d9c1a54036707ad00d9c19b4036704a100d9c24940367016100d9c06cc039301c900ecc245c03b302a300ecc2aec0549) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xa1d005cc2aec01730ac7005cc278c064500b582e9802d608c600b58024802d60db200b582a9802d608e600b5853c802d60a9e00b58048802d6012600b5808c802d6027200b58513802d60da200b580b3802d605d200b5809f802d605e200b58001802d60a9600b5854e802d60b0200b584b5802d60be600b584f1802d605ba05568059c1b64016708a10059c28ec016709e3049b4015e0002005780148015e0db2005780248015e1412005782a78015e0aa6005780418015e08de005782aa8015e09ea0057853c8015e046e0057811e8015e00660057810f8015e0a620057829a8015e0a720057829e8015e0a82005782e98015e00ae00b38302802ce027e00b38174802ce143a00b3855d802ce14fa) (ReplayFast.packedGroup 2 0x14c0004005306d90014c012400530a090014c26fc0053054f0014c154c005300830014c11bc005305550014c13d400530a790014c00a400af009d002bc150c00af053f002bc14ec00af0537002bc015c016b00b3005ac14c4016b058b005ac14d4016b0539005ac14f4016b0541005ac174c016b00b5005cc18140173013f005cc0ba40173))))
def a8 : List (Nat × Nat) := [(0,0x7101f20f20780244082020), (20,0x3880f907903c012207102080c005a01c), (89,0x2e807101f20f20488104042018), (121,0x3880f907903c0124091038018003c01c), (228,0x1c409b04a008203001680a404401800b8040014004)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb98121802e6059600b9805a802e608c600b984ec802e6060e00b9805c803160a8200c5829e803160a7200c5829a803160a6200c5847680316127a00c580c280316131200c585098031610c600c5842e803160d7600c5803c820220173008f005cc21ec01730139005cc152c017308c9005cc1b640173054f005cc154c01730083005cc228401730555005cc174c017308cd005cc253401730841005cc160401730567005cc1eec0173095f005cc01f4135d00b58121802d6000600b5853c802d60db200b58000802d615da00b582a5802d6119200b58348802d60a8600b5829f802d60a7600b5829b802d6009200b580d1802d613e600b584df802d6114200b582a8802d610be00b582c5802d6060600b581e7802d6070e00b58145802d60a6a00b580c2802d6045600b580ee802d6131200b582c1802d60a7200b58509802d6130e00b584d6802d6078600b58297802d60a7a00b581e3802d604c600b581df802d60ace00b584e981502013b054f004ec154c013b0083004ec11cc013b046f004ec1554013b04f5004ec0224013b0093004ec0244013b008b004ec000c013b0a79004ec1b64013b0001004ec2bb4013b054b004ec2324013b0691004ec150c013b053f004ec14ec013b0537004ec14cc013b0049004ec26fc013b0237004ec2284013b021f004ec14c4013b058b004ec14d4013b0463004ec14e4013b09cf004ec14f4013b0541004ec174c013b08d1004ec2334013b0581004ec2624013b0569004ec1aec013b0053004ec00a4013b0567004ec14bc013b095f004ec26840b0d0003836c8000e0092000380008000e13e6000384e58000e15da000384df8000e0aa6000382398000e0aaa0003827a8000e14f2000382a78000e0006009d804e802d600ce00b581ff802d6031600b580a0802d602f605ba804ec1b64013b0303004ec268415dd0003836c8000e0092000380008000e13e6000384e58000e15da000382a78000e0aa6000380418000e08e6000382378000e0aaa0003827a8000e14f2000380448000e0006009d80bd8062a0007054f0001c154c000700830001c11cc0007046f0001c1554000704f50001c0224000700930001c02440007008f0001c022c000706d90001c000400070aed0001c27cc000700490001c26fc00070a790001c228400070003004ec090c013b0013004ec224c013b0aef004ec2244013b09d9004ec015c013b0541004ec14f4013b0539004ec14d4013b0531004ec0274016b03a3005ac0aac016b0583005ac14bc0acd009d809c80276011e009d8132802760a96009d836c802760a9e009d82a9802760106009d8450802760282009d849d802761092009d82b380276121a052e802bc04e400af008f002bc152c00af08c9002bc174c00af0841002bc240c00af0add002bc05041091000382a78000e0aa6000380418000e08e6000382378000e0aaa0003827a8000e0112000380488000e01160003853c8000e0db2000380008000e15da000382a58000e1192000383488000e0a860003829f8000e0a760003829b8000e0a66000380248000e137e0003811b8000e11420003810f8000e0a62000382c58000e0a6a000382318000e0a72000384e78000e0a7a000382a08000e11a2000384668000e0006005780148015e0ace005782978015e12be005784d08161a005305510014c153c0053066d0014c281400530a2d0014c115c0053006d03ae4000e14f20003836c8000e0002000384f98000e15da000382988000e0a6a0003829c8000e0a7a000382a08000e0ba6000384818000e15ba000382a58000e1192000383488000e0a86000382a78000e0aa6000380418000e08e6000382378000e0aaa0003827a8000e0112000380458000e0122000380248000e137e0003829f8000e0a760003829b8000e0b16000385418000e0ab6000380ed8000e0406000382318000e0132000380498000e0346000381388000e1142000383618000e00a6000380908000e0ef20003835d8000e0ef6000384278000e0466000382b48000e04da000381178000e0d96000383918000e0d52000384618142a000306d90000c29e4000300010001c000c00530029002bc090400af003d002bc00e400af0031002bc28ec00af0531002bc14d400af0539002bc14f400af0541002bc174c00af0903002bc242c00af0a9d002bc0dac00af09e1016d400a600060029807c800a60a860029829f800a60a760029829b800a60a6600298000800a60db20029853c800a600520057805b8015e01660057801b8015e0a620057829a8015e0a720057829e8015e0a82005782e98015e1206005784858015e153a0057816d8015e13c6031e8014c000c005300010014c1b640053003f0014c00cc01e5000380148000e00d200028014c0004005306d90014c012400530a090014c29e400530029002bc090400af003d002bc00e400af0a3b002bc027400af058d002bc150c00af0537002bc14fc0a7500298000800a60db200298024800a614120029853c800a60052005780648015e01660057801b8015e0b1a0057804e8015e0a6e005782a18015e0a7e053a8014c0004005306d90014c012400530a090014c29e40053003f0014c00cc005302c90014c062c005309a10014c2a740689000380008000e0db2000380248000e1412000384df8000e0a9e000382a98000e0106000382378000e0aaa0003827a8000e14f2000380148000e04820003801e8000e0072000380188000e14760003804e8000e0a62000382a18000e0a6a0003829f8000e0a720003829d8000e0a7a0003829b8000e0a82000382c58000e0ba6000380018015e0c0a0057809f8015e05d20057850e8015e1576005785638015e13c203708001c118c000705d30001c0124000706d90001c154c000704730001c29e40007054f0001c0244000700930001c0464000701390001c289c000706d10001c059c000702e90001c04fc000702f10001c000c00af054b002bc2a7400af0581002bc17cc00af0557002bc11e400af047f002bc120411c1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xb5836c802d6000200b58576802d60a9600b58464802d60d2200b582a1802d60a7e00b5829d802d60a6e00b584f9802d6009200b584df802d60a9e00b58237802d6046e00b58450802d60aaa00b582a9802d60aa200b58033802d610be00b582c5802d6060600b581e7802d607ba00b581c3802d60a6a00b5810f802d6134200b580c2802d6132a00b58115802d6131200b5829c802d6016a00b98509802e6130e00b984d6802e6078600b9829e802e6005a00b981e3802e604c600b981df802e60a8200b983d9802e6047200b9822c802e6110600b9828b802e60e3a00b98377802e6107a00b98130802e6004e00b98090802e6013e0800804ec000c013b0a79004ec1b64013b0001004ec2bb4013b054b004ec2324013b0691004ec0124013b09f3004ec272c013b01a3004ec26fc013b054f004ec154c013b0083004ec11cc013b046f004ec1554013b04f5004ec2284013b0551004ec0224013b008f004ec027401730861005cc0ea4017303ef005cc246c0173030d005cc062c01730535005cc08ac017301dd005cc2624017309a1005cc061401730539005cc0f8c01730a13005cc261c017309ad005cc14f40173057b005cc098c017303e1005cc27440a81009d82a7802760aa6009d80418027608e6009d8237802760aaa009d827a802760112009d8049802760122009d8047802760116009d8001802760092009d8000802760346009d836c8027615da009d84f98027614f2009d845080276013a) (ReplayFast.packedGroup 0 0x276013a00b58001802d614f2))))
def a9 : List (Nat × Nat) := [(0,0x3880f907903c0122041), (1,0x1c407c83c81220610208080038019), (20,0x155038812808c00e00600290100064014006), (43,0x6af0e205041fc0fc07901f00c205a02a010404001f), (78,0x1c407c83c81220410168080038019)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa581f2802960f6600a5810880296114603e0803fc29e400ff0049003fc1b6400ff09bf003fc000400ff09f3003fc2bb400ff0003003fc027c00ff0455003fc08f400ff0241003fc153c00ff0553003fc020c00ff0473003fc11bc00ff0555003fc13d400ff08a1003fc032400ff0067003fc0f3c00ff03dd003fc029400ff022b003fc262400ff0085003fc26f400ff03c3003fc0d0400ff000d003fc004c00ff001f003fc1b7c00ff0505003fc18b400ff007f0079c049401e703c70079c144401e7024d036a4032614f200c98024803260db200c984df80326000200c984f98032615da00c9800180326013e00c9811e80326048200c982a7803260aa600c980418032608e600c98237803260aaa00c9827a80326114200c9804480326104200c9804680326011600c9804780326012200c980528032608c600c984e780326005200c9806280326045600c980ee80326137a00c9805c80326002600c9840e803260d3a00c984478032604ba00c981308032604c607488062c152c018b08c90062c1604018b093d0062c174c018b05310062c1504018b05350062c14f40a7100b982a5802e6119200b98348802e60a8600b9829f802e60a7600b9829b802e60a6600b9819b802e6051200b982c3802e60a5e05668052c023c014b008b0052c0234014b0a790052c0124014b06d90052c26fc014b00010052c27cc014b0aed0052c000c014b009f0052c08f4014b02410052c09e4014b03cf0052c2a14014b022b04de4027e0482009f82a58027e1192009f836c8027e1396009f82aa8027e0aa2009f80df8027e0aa6009f82398027e09ea009f84508027e0a9e009f80528027e013e00b98430802e6123600b981ff802e60a6a00b980a0802e60a7200b982dd802e60a7a00b98046802e6011600b9854981502013f0555004fc1544013f01bf004fc0294013f0067004f4029604ca00a5822a80296047a00a58120802960a9600a58464802960db200a582a98029608e600a582aa8029609ea00a582a78029610be00a581ee8029615de00a5829a80296028200a5829c802960b7600a5829e80296011a00a580458029601d600a582a080296112a00a583d680296108200a5805d80296018e00a5855a80296121e00a583c080296014a03c6804fc08f4013f0241004fc152c013f054f004fc154c013f0083004fc11cc013f046f004fc1554013f04f5004fc0224013f008d004fc022c013f008f004fc027c01730a7b040e4027e0aa6009f82398027e0a9e009f80418027e08de009f82aa8027e09ea009f80448027e011a009f80498027e15b2009f84108027e0122009f80458027e08aa009f81208027e0a96009f80d18027e0aa2009f80df8027e0db2009f84508027e0c12009f85788027e02c2009f804f802e608c600b98541802e60d2a00b984e7802e6094200b98014802e60ab200b9805c80316017600c5806380316020200c58426803160eae00c5846980316045e00c581198031603b60722805cc11540173054f005cc1eb401730553005cc090401730895005cc11cc0173046f005cc245401730a81005cc114c01730901005cc076c01730833005cc08bc0173023303914027e08aa009f82a78027e0aa6009f80418027e08e6009f82378027e0aaa009f827a8027e0112009f80458027e0f5a009f81208027e011a009f844a8027e0a96009f84648027e10be009f81ee8027e0a6a009f80a08027e0a72009f80518027e0a7a009f84208150200070a790001c1b64000700010001c2bb40007054b0001c2324000706910001c150c0007053f0001c14ec000705370001c14cc000700490001c27cc000709cb0001c26fc0007054f0001c154c000700830001c11cc0007046f0001c1554000704f50001c228400070003004fc02dc013f0027004fc02d4013f0067004fc027c01730089005cc0b2c017300b90062c2364018b09c104b4402e60a9e00b982a9802e6010600b98239802e608de00b982aa802e609ea00b9836c802e6009200b984df802e6000200b98576802e6000600b98013802e613e600b984e5802e6016a00b98033802e6011200b98049802e6012200b98047802e6013e00b98231802e614f200b982a5802e6119200b98348802e60a8600b9829f802e60a7600b9829b802e60a6600b9805b802e6048600b98450802e60aa200b984f1802e605c200b98115802e6131200b980c2802e605b200b98509802e6130e00b984d6802e60d7600b98131802e605aa00b9803c802e6101a00b980368140a016b0a79005ac0c34016b09e301674027e0db2009f80248027e137e009f80008027e15da009f80018027e004e009f853c8027e0a96009f84648027e0d22009f82a18027e0a7e009f829d8027e0a6e009f82998027e016e009f84f98027e0a9e009f82a98027e0106009f82398027e08de009f82aa8027e09ea009f84508027e0c12009f80338027e08c6009f80448027e011e009f809c8027e013a009f84f18027e0d12009f81978027e0282009f80698027e1092009f84588027e1176090c804ec04e4013b008f004ec152c013b054f004ec154c013b0083004ec11cc013b046f004ec2284013b0609004ec0bbc013b0687004ec0504013b00d3004ec2124013b08b1004ec22ec12190027853c8009e0606002784f180b0a00070a790001c1b64000700010001c2bb40007054b0001c2324000706910001c150c0007053f0001c14ec000705370001c0124000709f30001c272c000701a30001c26fc0007054f0001c11bc000708a10001c154c000705510001c000c004f009d0013c2184004f02350013c0ea4004f03ef0013c0e3c004f091b0013c1634004f030d0013c062c004f05350013c08ac004f01dd0013c2624004f09a10013c0614004f09950013c14e4004f03e30013c284c004f09870013c26b4004f053d0013c15ec004f02630013c0f84004f05410013c0014004f09d10013c00b4004f05190013c1d1c004f09410013c0974004f08410013c1bbc004f0027004fc0484013f009f005ac09841001) (ReplayFast.packedGroup 3 0x3004fc29e4013f06d9004fc0004013f0aed004fc152c013f08c9004fc1a44013f0543004fc14fc013f053b004fc14dc013f09f3004fc0124013f09bf004fc153c013f0553004fc020c013f058b004fc0b0c013f03dd004fc0a2c013f03d7004fc28bc013f09e1004fc0504013f0839004fc1564013f065f004fc25cc013f08b1004fc00641229007f8001801fe0482007f836c801fe0092007f8000801fe13e6007f84e5801fe0346007f8576801fe137e007f82a9801fe08e6007f82a7801fe08de007f853c801fe1142007f811e801fe08aa007f804f801fe00fe00a581f780296045600a580ee80296131200a584de8029607c600a581a580296002600a5800f80296102600a58316802960056))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa58239802960a9e00a5823780296046e00a582a88029609a600a58450802960c1200a584b280296017200a5833680296008a00a5840880296101a00a580f2802960efa00a581178029606d200a5813b80296023a00a581348029603ce00a58452802960e5e00a582678029604ea00a5838c802960b2600a580b68029608ba057e804fc01fc013f) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xa582a580296119200a584668029611a200a5823180296012e00a58048802960d2200a582a1802960a7e00a5829d802960a6e00a58299802960a8a00a5836c802960aa6) (ReplayFast.packedGroup 0 0x29614f2))))))
def a10 : List (Nat × Nat) := [(1,0x7101f20f2048810404001c), (19,0x3880fc07c83c815009204880a0038018), (63,0x7101f20f20488104040019), (78,0xe205041fc0fc04c01f00c2041012008003e018), (79,0x1c40bf04782380f907902440c20410140080014004), (82,0x6af0e205041f80f904f02440fe04101800b405201e00e8060014004), (90,0x3880fc07c83c815809204880b0038018), (92,0x15541f80a204f02480f801e), (98,0x15541f80e005102480f8060)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf80008003e0db2000f84508003e0aaa000f82a88003e037e000f80018003e149a000f81808003e0312000f80d08003e0d0a000f83ec8231a000706430001c0cfc000703770001c1a7c000706450001c09bc000702690001c081c000707670001c02c40a550001836c8000614f200018450800060aa20001802480006137e000180008000e13e6000385768000e1396000382a58000e1192000383488000e0a860003829f8000e0a760003829b8000e0a66000380018003e048a000f85098003e00ae000f804d8003e0166000f82988003e0b1a000f82c58003e0a6a000f829c8003e0a7a000f82a08003e0af6000f82e98003e11a2000f84658003e119a000f81748003e0b02000f82c28003e0ab2000f81158003e03ba000f84c48003e0ad2000f80088003e00fe000f84b28003e135a000f80078156a00230aed0008c27cc002309e304e04003e01aa000f82318003e00ce000f836c8003e048a000f85098003e0346000f82a78003e0aa6000f80418003e08e6000f82aa8003e0aee000f82b38003e001e001180278004600be0011835d80046049a0011803c8004600a600118022800460c8e0011800c800460022076c8022c1554008b05510022c06fc008b08a10022c142c008b07150022c1c84008b018f03504003e014e000f806a8003e08c6000f80338003e0a9e000f82a98003e0106000f82398003e08de000f82a88003e101a000f80368003e008e000f80228003e0012000f83368003e1036000f81348003e01e2000f82878003e0d26000f81368003e023e0a168004c0094001300530004c0284001300090007c003c013b07ff03b64026e00ae009b80248026e0db2009b80008026e0006009b81228026e1426009b853c8026e15da009b82a58026e1192009b83488026e0a86009b829f8026e0a76009b829b8026e0a66009b82a28026e13e6009b84e58026e0346009b82aa8026e0aa2009b80df8026e137e009b82a98026e08e6009b82a78026e08de009b811b8026e09a6009b84508026e047a009b80198026e0072009b810f8026e0316009b82988026e0b16009b829a8026e00ce009b82318026e0a72009b829e8026e0a82009b82bd8026e0ba6009b84658026e05d2009b82c08026e0ab2009b81158026e1312009b82b48026e00fe009b84988026e135a009b84c38026e0ab6009b81318026e000a009b85128026e013a009b835d8026e049a009b802a8026e11e6009b81338026e01fe009b804d8027e01e2009f83548027e142a009f83bb8027e0e3e009f84e48027e100a009f80d88027e03be009f813a8222a013b054f004ec118c013b0a25004ec0014013b01dd004ec08ac013b05d3004ec154c013b0551004ec0164013b005f004ec2034013b0777004ec01b4013b0269004ec03c4013b0519004ec143c013b0693004ec09b4013b011f050d401fe0456007f84d0826f200af0003002bc29e400af06d9002bc000400af0aed002bc152c00af08c9002bc1a4400af0543002bc14fc00af053b002bc14dc00af0533002bc00fc00af0037002bc00f4016d0003836c8000e0092000380008000e13e6000384e58000e15da0003853c8000e0006005781208015e00fe0057802b80276013a009f81f78027e138202ce804ec1b64013b0049004ec26fc013b0001004ec000c013b0241004ec01fc013b0057004ec0274013f0a79004fc2bb4013f054b004fc27cc013f054f004fc154c013f0083004fc11cc013f046f004fc1554013f04f5004fc08dc013f08a1004fc019c013f0463004fc0294013f0089004fc2084013f02c5004fc090c013f001f004fc0234013f008f004fc0244013f0097004fc1f94013f0187004fc19b4013f00c5004fc2704013f02ef004fc1a1c013f02bb004fc25cc013f090d004fc0724103d009d85768027613e6009d853c802760586009d84e080f3a00af007f002bc000c00af0a79002bc1b6400af0001002bc2bb400af054b002bc232400af0691002bc150c00af053f002bc14ec00af0537002bc012400af09f3002bc272c00af054f002bc154c00af0083002bc11cc00af0555002bc13d400af009d002bc218400af03ff002bc163400af0535002bc050400af0a2f002bc14e400af05bb002bc14f400af008d002bc023c00af0139002bc150400af065f002bc22c400ad009d804f8027600ce009c804fc01fc013f0003004fc29e4013f06d9004fc0004013f0aed004fc152c013f08c9004fc1a44013f0543004fc14fc013f053b004fc14dc013f09f3004fc0124013f09bf004fc153c013f0553004fc020c013f0473004fc1554013f04f5004fc217c013f058b004fc0f74013f0535004fc28bc013f0141004fc14e4013f05bb004fc14f4013f008d004fc023c013f0139004fc1504013f065f004fc22c400ad009d803f802760006009d853c802760db2009d80008027615da009d82a58027613e6009d82a7802760aa6009d80418027608e6009d8237802760aaa009d827a80276046e009d8044802761042009d804680276011e009d8048802760126009d809c8027615b2009d804f8027608c6009d805280276003e009d832f80276013a00c980c380326108a00c9817980326107200c9844880326074600c9815580326085605ac8052c118c014b05530052c11cc014b054f0052c020c014b046f0052c1554014b04f50052c0224014b008d0052c000c014b00930052c2b64014b00970052c0244014b08210052c01fc014b0a790052c1b64014b00010052c2bb4014b054b0052c2324014b06910052c150c014b053f0052c14ec014b05370052c14cc014b00490052c068c014b09f30052c08dc014b08a10052c28bc014b05310052c14d4014b05390052c14f4014b05410052c174c014b08d10052c2334014b09030052c1614014b01c90052c2b74014b010d0052c0294019309e10064c0584019305770064c159c0193066d0064c0114019308110064c20340193077d0064c08bc019302d50064c076c019307230064c08cc019307790064c1dcc019300550064c125c11e5) (ReplayFast.packedGroup 3 0x4f50024c134c009308a10024c16fc0093017d0024c05cc009306210024c13cc009307050024c1f5c0093023b0024c06bc009304cd0024c08e4009305fd0024c1ecc009302070295401160aa2004582aa801160382004581328011600020045833f80116049e0045811e8011609de00458273801160aa60045827a8011609a600458353801160c2a00458180801160e6e004582958011602fa004584178011602e60045831080116037a0045831280116096e07cc800cc09cc003304e3000cc1b640033054f000cc154c00330083000cc228400330551000cc0dfc003308a7000cc0ddc00330357000cc1b3c003308af000cc14c4003305d7000cc22fc00330535000cc183c00330539000cc15040a79))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xf82a88003e09a6000f80008003e04ca000f83f08003e04fe000f80428003e0272000f808c8003e012a000f80498003e0116000f8007801160032004580228015e0092005781968015e064a005781888015e15c20ae28024c1544009305550024c0704009300010024c1f640093067f0024c093c009306d90024c153c0093046f0024c154c0093) (ReplayFast.packedGroup 0 0xf82a78003e0aa6000f80418003e08de000f82398003e0aaa000f827a8003e047a))))
def a11 : List (Nat × Nat) := [(0,0x1c407c83c8122041), (1,0x5c01fc0f907983c017c0b7057827812208003080c005001e), (4,0x5e027813407c03b016807c02c00b), (7,0x3880fe07c83c012206102080c005a0280100078038019), (8,0xe203e41e40f10708264124091), (12,0x38817e09704b01fc0f307802b813c08002080c005a01e), (36,0x38811807c83c015c0a904f827412204101800b4040019), (63,0x3880f907903c41c20af04f8260124091)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9b82a78026e0aa6009b80418026e08de009b82398026e0aaa009b827a8026e047a009b82a88026e09a6009b80008026e04ca009b83f08026e04fe009b80428026e0116009b80078026e08aa009b83d68026e011a009b81208026e112a009b809c8026e012a009b80498026e049e009b811b8026e013a009b83f18026e0032009b84108026e15b2009b80e08026e0136009f804f80286084e00a1806b802860a9a00a18464822b2013f0553004fc11cc013f054f004fc020c013f046f004fc1554013f04f5004fc08f4013f0551004fc134c013f0265004fc1f84013f027f004fc0214013f008d004fc024c013f024f004fc1f8c013f0ad9004fc2084013f008b004fc1154013f07ad004fc0904013f0895004fc19fc013f04ef004fc13b4013f0273004fc1a9c013f009f0050c14ac014305230050c1ecc014305290050c08ec014301b50050c064c014305cb0050c16f4014304ab0050c186c014301bd0050c08fc014304cb0050c19c40143066904564027e0a9e009f82a98027e0106009f82378027e08e6009f82aa8027e09ea009f80428027e0116009f82a88027e04aa009f81038027e0a4a009f812e8027e1232009f83e98027e106a009f800a8027e0f3a009f82ce8027e0732009f857080e4a013b0001004ec1b64013b08a1004ec1554013b0551004ec06fc013b009d004fc094c013f0069004fc0f44013f0377004fc0624013f0685004fc1f64013f07b90279402760aaa009d82a880276037e009d8007802760a9e009d82a9802760106009d82378027608e6009d827a80276047a009d8269802760002009d8132802760fc2009d813f80276010a009d808c802760126009d8046802760db2009d8450802761042009d856c802760006009d804d802760312009d80d0802760d0a009d83ec802760f7204f2804dc137c0137054f004dc154c01370083004dc11bc01370473004dc1554013704f5004dc02140137008d004dc090401370895004dc21640137008b004dc1154013707ad004dc1374013704db004dc18a4013703db004dc14d4013700a3004dc14e40137057f004dc15040a79000f82a78003e0aa6000f80418003e08de000f82398003e0aaa000f827a8003e047a000f82a88003e09a6000f80008003e04ca000f83f08003e04fe000f80428003e012a000f80498003e0122000f80478003e0116000f836c8003e14f2000f80078026e0df2009b81048026e044e009b812e8026e0a46009b81538026e0cf2009b81958026e0a5e009b82b38026e0136009d81ec8027600ce009d823180276109a009d85028027600a6009d83bc802760896009d8347802760d32009d81be80276080a009d80e082932013702a7004dc1b6401370679004dc14bc01370567004dc155401370551004dc153c013701a9004dc053c01370741004dc06ac01370189004dc027c01370405004dc2bac06f9000f82a78003e0aa6000f80418003e08de000f82398003e0aaa000f827a8003e047a000f82a88003e09a6000f80008003e04ca000f83f08003e04fe000f80428003e0116000f80078026e0496009b80338026e08c6009b830a8026e0a56009b804e8026e0486009b80098026e1126009b804d80286084e00a18538802860a9a00a181288033a013b0067004ec092c013b054f004ec154c013b0083004ec11bc013b0473004ec1554013b04f5004ec0214013b0139004ec0254013b0093004ec0994013b024f004ec08f4013b0237004ec1544013b009d0050c0064014307370050c07040143009f0050c0c94014303110050c2ac40659009f826f8027e09ba009f80be8027e105e009f80b98027e0c42009f830f8027e0e06009f80e881992013b0555004ec1544013b01bf004ec0274013f032d004fc293406fd009d82aa802760aa2009d80df8027608c6009d8033802760272009d8049802760122009d81398027609c6009d836c802760aa6009d8239802761142009d82a78027600ae009d852680276064a009d847680276144e009d83688027605e2009d829880276117e009d829a802760c1e009d829c802760a82053c802bc118c00af0067002bc04e400af0093002bc024400af0273002bc138c00af06d9002bc154c00af0473002bc228400af054f002bc229c00af0377002bc14c400af0a27002bc1b4400af02f1002bc14d400af08bf002bc14e400af060f002bc15040a79000f82a78003e0aa6000f80418003e08de000f82398003e0aaa000f827a8003e047a000f82a88003e09a6000f80008003e04ca000f83f08003e04fe000f80428003e0272000f80478003e0116000f826f8003e001e005780098015e1126005784488015e10b2005780228015e00ae009d8034802760cae009d821380276109208ac802bc154c00af054f002bc020c00af046f002bc11cc00af0555002bc13d400af023d002bc154400af04d3002bc000400af0265002bc1f8400af027f002bc021400af008f002bc004c00af0891002bc022c00af0893002bc025400af0093002bc137400af04db002bc137c00af0873002bc139c00af04e5002bc138c00af0057004ec026c013b0427004ec101c013b054d004ec175c013b0819004ec10cc013b08c9004ec15bc013b08ad004ec15c4013b07ad004ec158c013b046d03684026e0aa6009b82a78026e0106009b82378026e08e6009b82aa8026e09ea009b80428026e011e009b84488026e0272009b80498026e01a6009b84248026e05ee009b82818026e115a009b803c8026e0cae009b82f8818ba00af0001002bc090c00af0643002bc153c00af0553002bc020c00af046f002bc11cc00af0555002bc13d400af0085002bc046400af008f002bc154400af01bf002bc191400af069f002bc09a400af0207002bc09bc00af052b002bc2b0c00af0427002bc02c40ecd0045826e8011609b6004583148011607b60045829a8011610920045829c801160afe004582a0814f2001f024f0007c0004001f05550007c1544001f000f0022c1f8c008b00690022c06fc008b03770022c29340649) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x4d3004dc000401370265004dc1f840137027f004dc003c0137009d004dc153c01370553004dc020c0137046f004dc11cc01370555004dc13d401370085004dc022c01370455004dc1eb40137008d004dc090401370895004dc03ac01370095004dc024c01370091004dc198c01370543004dc14fc0137053b004dc1b6401370a79004dc08dc01370279004dc22840137009b004fc092c013f0067004fc118c013f0615004fc2084013f0ad9004fc273c013f0029004fc0284013f009f0051c028c014b06570052c0e64014b02a10052c247c014b08ad0052c167c014b00430052c1eac014b08cf0052c1e4c121d00a382a78028e08de00a380338028e0aa600a380418028e08e600a382aa8028e09ea00a380428028e012200a382318028e139e00a3811e8028e04e600a380ce8028e156200a3814a8028e072605ac804fc0234013f0553004fc0904013f0895004fc022c013f054f004fc1154013f07ad004fc019c013f0821004fc11cc013f0093004fc2b64013f046f004fc0244013f0463004fc273c013f00a1004fc027c00ad00a180338028604e600a1821380286074200a1815480286033a05ac804fc0584013f0555004fc1544013f01bf004fc118c013f0067004fc0304013f0101004fc195c11590057802b80dfa013b0455004ec0904013b054f004ec154c013b0083004ec11bc013b0473004ec1554013b04f5004ec0214013b008f004ec0234013b001f004ec1a74013b0847004ec03640bd9) (ReplayFast.packedGroup 0 0x137023d004dc15440137))))
def a12 : List (Nat × Nat) := [(7,0x3880fe07c82440c20410168080038019), (34,0x36d07102fc11e07f03cc15008002a00a004001f), (43,0xe205041fc0f307802bc13c09102080b405201e), (77,0x3880fe07c83c012206102080b4040019), (78,0xe202000c2041010007c03a019)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2382a88008e09a60023813c8008e01e2002383098008e04fe002381148008e010a002382128008e085a002381ec8008e0122002380498008e0272002380348008e05e200228079c003c01e700d70079c028401e7023d0079c000401e7054f0079c154c01e700830079c11cc01e7046f0079c155401e704f50079c29e401e705510079c134c01e702790079c1f8401e7041b0079c108401e7027f0079c194c01e700690079c024c01e700950079c025c01e700f3007bc100401ef0051007bc2b8401ef09fd007bc1b1c01ef05d702fd403ce0aa600f382aa803ce09ea00f38239803ce0a9e00f38041803ce08de00f38329803ce027200f38049803ce012200f38034803ce0db200f38078803ce079a00f381788008a01e305510078c155401e301c10078c228401e306850078c1f6401e301890078c0684118d00d982778036606fa00d981b7803660cc200d98114803660fb6061c806bc000401af067f006bc08f401af04ef006bc13b401af0a79006bc154401af04d3006bc155401af01c3006bc029c01af0957006bc089401af064d006bc035401af06fd006bc1c2401af0215006bc29dc01af01f3006bc182c01af00c103274035614d60a508053c1f84014f0221020f40286001e00a1812780286047a00a180008028609ba00a1836c802860a9e00a182a980286010600a182398028608de00a182aa8028609ea00a1853c802860aa200a1826980286014200a783218029e009200a78053803560df200d580528035604ba00d580f18035612ae00d5829580356040a00d5806780356018200d58537803560dee00d580448035603da00d5804580356012200d584cc80c02019f054f0067c154c019f05510067c1554019f02810067c284c019f01f704c54029e0aaa00a7853c8029e000200a780078029e047a00a780508029e009200a7833f8029e049e00a782778029e0aa200a782698029e013e00a780538033e0fc600cf80608033e019200cf83f08033e03da05148064c09fc019302290059403060db200c18153803060cf200c18202803060a5e00c182b382baa01670a57020d4029e000200a783218029e0cfe00a7811e8029e0db200a782a88029e09a600a784508029e0aaa00a780df8029e02ca00a780518029e0c2600a783f08029e0b7e00a780c48029e034200a780e98029e030a00a783dc8029e0e2a00a780a3813ca0147054f0051c004c0147000f0051c0004014706d90051c154c014700830051c11cc0147046f0051c1554014704f50051c29e4014705510051c09fc014700850051c022c0147008f0051c0244014700930051c04e4014700a30053c08a4014f054b0053c1094014f042d0053c0a9c014f06790053c2324014f00690053c2124014f09330053c14bc014f08ad0053c159c014f03070053c1164014f09d90053c091c014f075d0053c0f64014f022f03aa4028e0a9e00a382a98028e010600a382378028e08e600a382aa8028e09ea00a380428028e027200a380478028e011600a380098028e0aa200a382108028e109200a384998028e0cde00a381838028e08b200a381238028e08c600a383ae8028e079a00a3811781d52014300010050c19fc0143024f0050c29e4014305510050c134c014300a10051c028c014f00a50053c255c014f022b0053c0774014f096f0053c0814014f03110053c1a5c060100a583f080296044e041e8051c1544014705550051c0704014702370051c068c01470a4d0051c05840147032b0051c0c84014707e70051c0774014701810051c1c54014707110051c1944014704af037f402860aa200a182aa80286038200a18000802860cfe00a18127802860a9e00a182a980286010600a182398028608de00a1827a8028614f200a1826980286013e00a184b780286149a00a183f080286083600a1820080286084200a183f18028604fe00a183298028600a200a183678028615c200a1804980286012a00a1804b802860be200a184fe817ea013f04ef004fc0cac013f0321004fc08a4013f0661004fc1f6c0c39004982778012606fa0049817a8012606de004981148012603da05148007c08f4001f00010007c1b64001f054f0007c154c001f00830007c11cc001f046f0007c1554001f04f50007c29e4001f05510007c134c001f02650007c1f84001f027f0007c0214001f008d0007c022c001f00930007c003c009302230024c08840093054b0024c1094009306790024c2324009300690024c14bc00930049004fc0cac013f0455004fc2254013f0821004fc2b64013f07ad004fc2b6c013f08ad004fc02ec104d004980008012614f20049811e801260aa2004982698012604ca004983f080126001e00498110801260a9600498464801260c1e004982a0801260a7a0049829c801260446004982128012600d2004982aa801260386004982a7801260aa6004980418012608de004982398012609ea0049813f80126010a0049804a8012601260049833f80126049e0049804d8012606fa00498526801260092009f82028027e1306009f84ba8027e0bae009f8308813f20137008f004dc022c01370265004dc137c013704db004dc154c0137054f004dc004c01370893004dc2244013708ad004dc2114013707ad004dc28a40137023f004dc08e40137015704d14012614f20049811e801260aa20049826980126000200498132801260fc2004980078012604460049811080126084a00498034801260aaa004980e1801260a9e004982a9801260106004982378012608e60049827a8012604fe004980428012601160049852680122001f054f0007c154c001f00830007c11bc001f04730007c1554001f04f50007c08f4001f05510007c134c001f00010007c0994001f07e10007c09fc001f00850007c022c001f008d0007c1b64001f0a790007c003c01370241004dc115401370895004dc1eb40137009b004fc1be4013f0227004fc0974013f054b004fc19e4013f0835004fc2324013f052f004fc22b4013f00c7004fc1e9c013f0757004fc002c15b5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xa380798028e03a600a382a98028e014200a382aa8028e14f200a381278028e0cfe00a3806c8028e003e00a382a78028e002600a3822a8028e048200a3811e8028e09da00a382758028e0db200a380418028e08e600a382378028e09ea00a382a88028e09a600a380b28028e014600f7831d803de0c2600f783a6803de04ba00f780d0803de137600f78295803de103a00f78423803de0b9200f78126803de0c7200f78045803de0a2200f78329803de024a04268079c155401e70a790079c000401e7024f0079c19fc01e7000f0079c008c01e700d90079c035c01e7023d0079c154401e704d30079c1f8401e7041b0079c09fc01e700a30079c01a414ad002380078008e01ae002380508008e00020023833f8008e049e002382778008e0db2002382a78008e0aa6002380418008e08e6002382378008e0aaa0023827a8008e14f2002382a88008e01e600238011803de0fc600f78044803de104200f78046803de011600f78049803de15b200f7807b803fe0c7600ff812e803fe106a00ff856d803fe0a5e00ff833c803fe0cc200ff83ed8187201ef0095007bc024c01ef0273007bc154c01ef0551007bc153c01ef027f007bc08a401ef0425007bc10b401ef039f007bc0a9c01ef0405007bc014401ef0109007bc1b1c01ef05d7007bc183409f9002380798008e001e0023806b8008e0142002380008008e0db2002382a78008e0aa6002380418008e08e6002382378008e0aaa0023827a8008e14f2) (ReplayFast.packedGroup 0 0x28e000200a380078028e01ae00a380118028e0c86))))
def a13 : List (Nat × Nat) := [(7,0xe203e412206102080b4040019), (17,0x1c407c83c013e09102080b4040019), (36,0x7c83cc17609e03e018003c01c), (77,0xe041c40a083f01e60bc04e824410006101f008003e019), (79,0x1f20f307802f01760ac04e01f00c001c), (80,0x1c407f03e41220410168080038019), (81,0x1c407c83c015e09102080b4040019), (82,0x7c83cc1e20e005c02600f8060), (83,0x7f83e41e60e005c02600f8060), (89,0x1c407983c01c00ae04f02000c0030), (96,0x1c407e03cc15c07c02080b403e019), (100,0x38810107e83e41e60f005702780c0030), (103,0x3880f107083641ac0cf06402bc124091), (106,0x7101fe0f907983c01c2091), (107,0xe203fc1f2091030010405a019), (108,0x1f20f307802f01760ac04f01f00c001e), (120,0x7101e60af054827c124091), (121,0x1c407c83c01c009102080b4040019)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa182378028608e600a1813f80286010a00a1808c80286012a00a18007802860cc600a182a1802860a7e00a1829d802860a6e00a1836c80286046e00a1845080286014200c1852580306065a00c1847680306064a00c1818880306156200c180328030614be058a8050c1544014305550050c0704014304ef0050c153c014305530050c020c014304730050c11bc014304f50050c1a9c014303df0050c0ff40143030b0050c0fd4014307e30050c05f40143082f0050c05cc014301090050c1884014307030050c06f4014302630050c0934014306ad0050c01bc09f9009d82a8802760aaa009d804d802760382009d82a7802760aa6009d80418027608de009d82398027609ea009d811e8027609a6009d80008027604ca009d83f08027604fe009d80428027601d6009d804580276011a009d80078027614f2009d85268027614ca009d822a80276112a009d83d680276013a00a18110802860a4e00a182a580286084a00a1820b80286119200a1805480286121e08ac804ec137c013b054f004ec154c013b0083004ec11bc013b0473004ec1554013b04f5004ec09fc013b0085004ec0234013b0551004ec0704013b0a4d004ec2994013b0895004ec2164013b0161004ec1b64013b00f1004ec0994013b0237004ec1d14013b04d7004ec0274014301950050c067c01430a610050c1c8401430151032e402760a9e009d82a9802760106009d82378027608e6009d82aa8027609ea009d8042802760116009d822a802760f5a009d82a8802760382009d807580276011a009d8331802760a86009d829f802760a76009d829b8027609ba009d826d8027607fa009d83158027607ea009d81c6802760522009d8428802760336009d829a802760a72009d829e802760a82009d82bf80276018e009d8487802760202009d83d3802760eae009d80578027608ce098e804dc153c01370553004dc020c0137046f004dc11cc01370555004dc13d40137023d004dc1544013704d3004dc000401370265004dc1f840137027f004dc02140137000f004dc29e4013700c1004dc035c0137009d004dc18cc013700a1004dc08840137054b004dc0cac013708c9004d4028609be00a182a9802860a9e00a180418028608de00a18239802860aaa00a1827a80286047a00a182a88028609a600a18132802860fc200a1813f80286010a00a1804780286002600a184488028610b200a1804e802860c6600a1804580286112600a1809c80286014200f3807b803ce14b200f2807bc153c01ef0553007bc020c01ef046f007bc11cc01ef0555007bc13d401ef023d007bc154401ef04d3007bc099401ef07e1007bc09fc01ef0085007bc022c01ef0635007bc08e401ef052d007bc211c01ef052b007bc097401ef02070294403ce09be00f382a9803ce0a9e00f38041803ce08de00f38239803ce0aaa00f3827a803ce010a00f38047803ce112200f3842c803ce027200f38048803ce008a00f38538803ce01a600f38424803ce158600f38456803ce0cae00f38544803ce102a062e806bc030401af054f006bc154c01af0083006bc11bc01af0473006bc155401af04f5006bc08f401af0551006bc134c01af0001006bc099401af07e1006bc09fc01af0085006bc046401af000f006bc198c01af0543006bc14fc01af053b006bc14dc01af06d9006bc29e401af0237006bc228401af0349006bc0df401af08a7006bc0ddc01af0357006bc29fc01af0065006bc0dfc01af0ab1006bc162c01af0a5f006bc297401af01ab006bc051c0fbd00c182a7803060aa600c180418030608de00c18239803060aaa00c1827a80306047a00c182a88030609a600c180008030604ca00c183f08030604fe00c1804280306001e00c1836c8030614f200c180df803060caa00c1801180306013a00c180608035e044200d781098035e065600d784d480fea018300010060c137c018305530060c153c018300830060c11bc018304730060c1554018304f50060c08f4018305510060c134c018302650060c1f840183027f0060c02140183008f0060c003c018300230060c004c018308910060c21640183008b0060c224c018301bf0060c1954018301650060c04e4018304ef0060c1b64018308a10060c1a9c018307450060c135c018300a10060c06540183019f0060c19d4018309b50060c06f4018307210060c1854018304c70060c063c0183052b0060c13cc0183068b0060c07440183017502e34028609ba00a1826d8028607fa00a1831580286109200a1829a802860afe00a1829c802860a82053c8011c1554004705510011c06fc004706550011c0594004700910011c022c004706630011c150c0047053f0011c14ec004705370011c14cc004706d90011c153c0047046f0011c2284004703490011c0cd4004702870011c0ddc004701950011c067c004705870011c19d4004709b50011c1c840047052f0011c0cfc004702470011c131c0047018f0011c159c0047006b0011c273c004704f30011c08c40051000f811e8003e0002000f826e8003e0db2000f853c8003e0aa2000f82698003e0aaa000f81278003e0cfe000f80078008e01ae002380508008e004600c1837c80306014a00c1812e8030603c600c180f48030603ba00c1829580306118a00c18060803ce14de00f380df803ce019e00f38335803ce030200a28060c08f4018306630060c150c0183053f0060c14ec018305370060c1b640183054f0060c154c018300830060c11cc0183046f0060c1554018304f50060c2284018300890060c20840183008d0060c022c018300910060c024c01830ad90060c209c018309990060c2b6c018303850060c162c0183058302974028e0aa200a382aa8028e038200a3811b8028e114200a380d18028e02c200a3850f8028e0ca200a3838a8028e0e2200a38257813ca0047000f0011c00040047067f0011c093c004704ef0011c29e4004705550011c008c014700d90051c03cc014700a30060c1f8c018300c1007bc032401ef0661007bc1f6c0c39) (ReplayFast.packedGroup 3 0xd7844a8035e10b200d780458035e0a9e00d7822a8035e0f5a00d7826e8035e09b600d781d68035e0c5200d785708035e0a6a00d7841a8035e0a7200d7805d8035e0a7a00d782bf81502018304df0060c153c018305530060c020c0183046f0060c11cc018305550060c13d4018300850060c0234018302410060c2254018308590060c022c018304550060c1eb4018304dd0060c136c018303df0060c0ff40183062b0060c0fd4018307e30060c14d401830ae10060c14e4018308350060c14f4018300bb0060c15fc0a8100a182aa80286047a00a182a88028609a600a180008028604ca00a183f0802860aa600a1827a802860e8a00a1826b80286013a00a1804d80286038200a182a7802860106))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7ad006bc08f401af0663006bc150c01af053f006bc14ec01af04dd006bc136c01af06d9006bc228401af00d70079c2ac401e708550079c0a5401e703930079c163c01e705390079c14c401e7053d0079c160c01e705410079c14bc01e7057f0079c159c01e700bb0079c031c01e707d30079c1e9c140900d7826f8035e011a00d782a98035e0482) (ReplayFast.packedGroup 1 0x6bc137c01af054f006bc154c01af0083006bc11bc01af0473006bc155401af04f5006bc021401af008d006bc090401af0895006bc216401af008b006bc115401af))))
def a14 : List (Nat × Nat) := [(7,0x7101f209102080b4040019), (17,0xe205041e60f00578278122041016008003c019), (77,0x1c407c83c013c0910308104040019), (78,0x1c407c83c015e0910308104040019), (80,0x3880fe07c83c01220610208080038019), (81,0x3880f307883401780af050027c124091), (96,0x1c407f03cc1e00ae05602000c2041016008003a019), (107,0x7101fc0f305702a010007f03881840820300100074032010), (123,0x7101f20f305e02b4152061020808003e019)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x10059c08f4016700450059c029c0167000f0059c1b640167054f0059c154c016700830059c11cc0167046f0059c1554016704f50059c29e4016705510059c134c016708a10059c09fc0167009b0059c02140167008b0059c0254016700970059c0264016701190059c02cc017b01c1005ec292c017b00a1005ec1154017b00bd005fc255c017f0229005fc09a4017f054b005fc1094017f042d005fc0a9c017f0679005fc1014017f08c9005fc14bc017f0065005fc0424017f060f005fc159c017f0ae1005fc17e4017f0863005fc2a1c017f09c301ec402f6027200bd808c802f6012a00bd826e802f609b600bd826f802f610e600bd8139802f609c600bd82a7802f60aa600bd8041802f608e600bd8237802f60c1200bd82a8802f60b0200bd820d802f6084200bd8200802f600ca00bd8084802f60d8e00bd8457802f6117e00bd855b802f60bce05928059c153c016705530059c020c0167046f0059c11cc016705550059c13d40167027f0059c0214016701390059c02540167008f0059c022c016706d90059c02ac016702290059c152c016704250059c10b4016702a70059c19e40167037d0059c1014016708c90059c24cc016708490059c14bc016700130059c0194016708ad0059c159c016709d50059c0c1c016704590059c10fc0eb900ab820d802ae080200ab8032802ca004700010011c08f4004700450011c029c0047000f0011c008c015500a7853c8029e0aa200a782698029e01aa00a68055c0004015704ef0055c1b6401570a790055c1544015704d30055c1554015705530055c184c015707e10055c26ec015701b70055c0654015703fb0055c1984015707db030e4008e0aaa002382a88008e037e002380228008e001e002380008008e09de0023836c8008e14f2002384508008e0d4e0023804d8008e09aa002380ca8008e033e002380de8008e004600ab84db802ae136a00ab8390802ae02ee00ab8263802ae031e04f28011c1a9c004700010011c13bc004705550011c29e40047000f0011c01140047009b0011c1354004705510011c06fc004701950011c06f40047023f0011c067c0047054f0011c154c004700830011c11bc004704730011c13d40047027f0011c0214004700970011c023c0047008b0011c02340047023d0011c1b64004702370011c09e4004708a10011c190c004700230055c0594015700130055c26d4015707210055c091c015704c70055c09240157018f0055c0c1c015704f30055c1784015702310055c05d4015700a10055c11540157081d0055c1b7c015708130055c1ecc0157075d0055c1e3c0157043d0055c02fc0b8500a181958028604520320804dc0fb40137022901fd40116001e0045811e8011600020045826f801160db2004582a7801160aa6004580418011608e600458237801160aaa0045827a8011614f2004582a88011609a600458132801160fc20045813f80116010a004580468011601160045804d801160df20045811180116044e0045812e801160a46004582a580116054e0045833c8011607f600458464801160dda00458297801160ace0045804e80116080a004580228028606fa00a180e080286149600a181958028608aa00a1844a802860fa600a183d680286045e00a18456802860ea200a180638028607b200a183d382812008b05550022c1354008b054f0022c154c008b00830022c11bc008b04730022c13d4008b023d0022c1544008b04d30022c0994008b07e10022c09fc008b00850022c04e4008b008f0022c022c008b08930022c03dc008b0a31002240276034e009d82aa8027609aa009d8277802760d4e009d82a880276037e009d84db80276032a009d847880276037a009d8390802760cd6009d80bb802760cba0a60804dc153c01370553004dc020c0137046f004dc11cc01370555004dc13d40137023d004dc1544013704d3004dc000401370265004dc1f840137027f004dc021401370119004dc02440137000f004dc29e40137009b004ec0704013b009d0050c0284015702210055c152c015704250055c1014015703fb0055c019401570a4b0055c297c0157032b0055c0f6401570aaf0055c010c01570815030840286013a00a182a8802860aaa00a1804d80286038200a182a7802860aa600a180418028608de00a182398028609ea00a1811e8028609a600a180008028604ca00a183f08028604fe00a180428028601d600a180078028609ce00a1826f8028609ba00a18272802860db200a18450802860e8a00a183a18028609ae00a18050802ae048200ab8060802ae015600bd8129802f614b200bd83ec802f6098200bd831a802f60d1600bd8300802f60fda00bd832c802f6133a00bd83ee802f6040e00bd83ef802f6037600bd8107802f60a5600bd828f802f6035e00bd82db802f6017a00d7833e8035e04c600d783328035e0f6a00d783c18035e02c600d7812c8072a015700010055c003c0157023d0055c1544015704d30055c0994015707e10055c09fc0157009d0055c0284015700c10055c153c015705530055c020c0157046f0055c11cc015705550055c13d4015700850055c022c015704550055c1eb40157008d0055c0904015708950055c1d14015704d70055c026c015701c10055c0464015700eb0055c1b64015708a10055c035c015707d90055c130401570a5f0055c1a2c015706010055c195c015707dd0055c081c015708ad0055c083c0157052b0055c243c015700ab02094035e0a9e00d782a98035e010600d782378035e08e600d782aa8035e09ea00d780428035e027200d7804a8035e046e00d782a88035e01ae00f38213803ce07a200f38201803ce156600f38363803ce115e0666806bc090401af054f006bc154c01af0083006bc11bc01af0473006bc155401af04f5006bc021401af023d006bc137401af04db006bc137c01af0873006bc139c01af04e5006bc138c01af0237006bc035c01e7054d0079c101c01e703db0079c29a401e704330079c2abc01e700ef0079c17640add) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xbd8022802f6014e00bd8011802f60e8600bd8007802f609de00bd826f802f60a9e00bd82a9802f6010600bd8239802f608de00bd82aa802f609ea00bd853c802f60c8600bd8140802f603a600bd805e8035e017e00d7826a8035e034a00d782608035e0c6a00d783f68035e047200d780608035e0cee00d780458035e0ca600d782128035e0fb600d7828a8035e0b6e00d780fa81482018303770060c04fc06fd00bf81fe802fe027e03f4805ec153c017b0553005ec020c017b0473005ec11bc017b0555005ec13d4017b0551005ec0214017b008b005ec02f4017f04d5005fc18d4017f0239005fc211c017f075f005fc0ddc017f037f005fc0d5c017f00650570402f60fc60a4e8059c008c0167) (ReplayFast.packedGroup 2 0x1af054f006bc154c01af0083006bc11bc01af0473006bc155401af04f5006bc021401af008b006bc0f7c01af03fd006bc0fd401af07e3006bc0c2c01af0ae1041a402f6000200bd8275802f60aa200bd8269802f609da00bd8059802f60e9a00bd8295802f60c7600bd812e802f6047a00bd83f0802f60c2600bd8272802f609ce))))
def a15 : List (Nat × Nat) := [(17,0xe203e41e00af0488104040019), (34,0x7101f20910308104040019), (77,0x4041f20f305601f00c002c), (78,0x7101e60f105782b4124091), (80,0x4041f20f304e01f00c001c), (83,0xe203fc1f20f30780260122060), (85,0x1c407983c01c00ae04f02000c0041), (89,0xe204041f20f00488104040019), (94,0xe203e41e009e0488104040019), (95,0x3f81e60f0056020408202c), (96,0x3f81e60f004f020408201e), (107,0x1c407f03cc1e00ae056027010005802080b0040019)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x555002bc154400af01bf002bc195400af0165002bc0ad400af02ed002bc0b3400af02f7002bc065400af019f002bc09bc0d05002382aa8008e0aa2002380df8008e001e002380008008e14f2002381278008e0cfe002380118015e01b2005780338015e00ae009f80c48027e0342009f83dc8027e101e009f81758027e045202de8033c29e400cf02210033c0354083d0057813f8015e0a9e005782a98015e0106005782378015e08e6005782aa8015e09ea005780428015e0272005780478015e001e005780008015e14f2005784508015e008a005781148015e0a96005782168015e07b2005784648015e1266005784248015e08c6005784aa8015e058a08ac8022c0124008b01390022c024c008b00910022c1374008b04db0022c137c008b08730022c09cc008b04e30022c154c008b04730022c153c008b05810022c106c008b03cd0022c1084008b04630022c0bc4008b06d10022c289c117d002380008008e0cfe0023813f8008e0aaa002382a88008e037e0023836c8008e0046004580228015e101e005780cb826ea008b027f0022c153c008b05530022c020c008b046f0022c11cc008b05550022c13d4008b00850022c024c008b00910022c0004008b04dd0022c136c008b04df0022c21cc008b04e70022c1394008b04e30022c1b64008b0a790022c0124008b0045002bc088400af054b002bc109400af02a7002bc19e400af03d9002bc10cc00af052f002bc118c00af0567002bc1b4400af0a27002bc158c00af0571002bc15bc00af00fd002bc220400af05f1002bc205400af0773002bc014c12f500458000801160092004581328011604fe004582a9801160aaa0045827a80116008a07448024c01a40093006701e8401160002004583218011602ca00458011801160a9e004582a9801160106004582378011608e6004582aa8011609ea004580428011602720045804b8011601260045804880116011e00458046801160aa2004580df8011604a2004580078011609b60045811b80116007e0045856c8011610420045800180116003e0045832f80116108a0045842d80116008a004984588012605260049832b822b2008b054f0022c154c008b00830022c0e84008b054d0022c0f6c008b08c90022c072414cd0003808c8000e0aaa000382a88000e037e000380008000e00ae0002801fc0004007f0265001fc1704007f0643001fc153c007f0553001fc020c007f046f001fc11cc007f0555001fc13d4007f0085001fc03ac007f0551001fc134c007f0039001fc0974007f01e7001fc14ac007f003f0022c0bd4008b03250022c0cb4008b00b10022c034c0f05003f82a7800fe0aa6003f82a8800fe0aaa003f8140800fe09ce003f826f800fe09ba003f8272800fe0972003f80c1800fe0f62003f8318800fe11f6003f83eb800fe0a3e003f8130800fe0b6e003f83bf800fe04b201cc801cc153c00730553001cc020c0073046f001cc11cc00730555001cc13d400730085001cc04e40073008f001cc000400730551001cc134c00730529001cc18fc00730269001cc053400730033001cc0bd400730325001cc0cb400730301001cc034c00730463001cc2a240dad0033825c800ce0306070a8011c09940047054f0011c154c004700830011c11bc004704730011c1554004704f50011c0214004701390011c024c004700910011c1544004701bf0011c003c004700010011c29e4004708a10011c24dc004702eb0011c0b94004702b50011c14c400470a7f0011c01a4004705350011c190c004702ed0011c0bdc004705390011c09bc0047053d0011c1a7c004705410011c0b040047060f0011c0bc40c5d000f80008003e0db2000f82a98003e08e6000f853c8003e0aa2000f82698003e0aaa000f82a78003e047a000f80078008e048a0023801f8008e00660023801c8008e00920023801180116014a004584ab801160456004580ee8011612de0045813480116040a004581958011606020045826b801160d3600458330801160146004581858011604da004581888011600ce004582318011600a2004584128011600be077a8011c155400470a790011c00040047000f0011c00fc004700330011c00e4004700490011c08f4004705510011c134c004700230022c1f84008b096f0022c03cc008b032b0022c135c013d002380118011600020045811e80116001e0045801f80116014e004582a8801160aaa0045853c8011600660045801c801160092004580e08011609ba0045826d8011609be004584398011604e600458271801160a9e004582a9801160106004582398011608de0045827a8011604fe00458050801161496004584b7801160fc60045804d801160b020045820d8011608420045820080116010e00458028801160d8e0045804980116012a004582f8801160db608be8011c1544004705550011c29e4004700010011c003c0047003f0011c00cc004700390011c0124004701c10011c1b64004704d30011c2934004700f10011c02840c25000f811e8003e0002000f836c8003e0a9e000f82a98003e0106000f82398003e08de000f82aa8003e09ea000f853c8003e0aa2000f82698003e001e002380228008e004600f7837c803de014a00f7812e803de03c600f784ab803de045600f78295803de040a00f78059803de01ae00f78044803de011600f78048803de133200f781d3803de0d3603d8806bc02f401af069b006bc101401af006301ec402f60c4603de8059c0774016704dd0059c1554016705510059c06fc0167009d0059c033c016703fb0059c19ac016704d70059c06040145002380228008e001e0023811e8008e0002002382a88008e09a6002380538008e004600b38059802f60c7600bd83f0802f604ba00bd805e8035e12de00d780798035e017e00d68079c060401e705510079c155401e701c10079c134c01e700010079c184c01e707d90079c18ec01e704ef0079c1b6401e708a10079c135401e709c30079c1a2c01e709c50079c1f7401e701f90079c14540c6d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x5782378015e08e60057827a8015e010a005780758015e012e005780078015e09de0057826f8015e0db2005782698015e0d4e005783048015e0e8a0057826b8015e00ae006b8129801ae014a006b8053801ae1492006b80ca801ae136a006b80de801ae0e42006b8123801ae0f92006b8124801ae02a2006b82e3801ae04b2006b80e8801ae0c7e006b812e801ae0f06006b83bf801ae0cf6006b845e801ae0916006b8456801ae1192006b832b801ae0a9a006b80358035601a6033e8053c198c014f05430053c14fc014f053b0053c14dc014f019b01fa4029605ca00a5803580b0200af0265002bc155400af0551002bc06fc00af0655002bc059400af054f002bc154c00af0083002bc11bc00af0473002bc13d400af0085002bc046400af0091002bc13bc00af04df002bc1b6400af08a1002bc1a9c00af00570052c027c014b0a490052c0654014b019f0052c26d4014b01bd0052c1c84014b06830052c091c014b07c90052c0924014b018f0052c09bc014b01510052c1a34014b05c70052c09b4014b02590052c0744014b07650052c14ac014b080d01e84027e0a9e009f82a98027e0106009f82378027e08e6009f82aa8027e09ea009f80428027e0272009f80488027e011e009f83318027e0a86009f829f8027e0a76009f829b8027e0692009f81fe8027e0c56009f81fa8027e10a2009f80698027e05ee009f829a8027e1512009f829c8027e102a009f829e8027e0c5e009f83078150200af) (ReplayFast.packedGroup 1 0x5781328015e0aaa005780008015e0aa2005780df8015e00460057832a8015e02ca0057813f8015e0a9e005782a98015e0106))))
def a16 : List (Nat × Nat) := [(1,0x38814107f03e41e00af04f024410006102080c005a01e), (7,0x1c407c8244082019), (17,0x38810107c83c015e09e048810405a020), (25,0x1b00b804e8264122088), (28,0xe203f81f20f006c02a013c09904882000c204101800b404001c), (31,0x3880fe07e83e41e00be054027813209104702000c204101800b404001c), (34,0xe205041fc0f3078038015e0a8048818008202d), (36,0x1e60f0054010406202d), (43,0xe204041fc0f907802bc15009e0488184082020), (51,0xe204041fe0f907983c0122060), (79,0x1c407f03cc1e00ac054027810006102080c0058020), (82,0x3cc1e00a804c0104062018), (83,0x3cc1e00ac054010406202c), (89,0x7101e60f107083641900af04902440f802c), (94,0x3cc15c0ac054010406202c), (107,0x10007983c415c0a803e010406202c)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x27f000fc153c003f0553000fc020c003f046f000fc11cc003f0555000fc13d4003f0085000fc000c003f0001000fc29e4003f024f000fc1f8c003f0039000fc0884003f001f0064400e6049e003983f1800e6012a00398049800e609ba0039826d800e609be00398439800e609ce00398272800e609c60039836c800e60a9e003982a9800e6010600398239800e608de003982aa800e609ea003982a5800e6084a00398153800e60cf2003981be800e6080a00398219800e60a5e00398028800e60bae0039840c800e60ace00398308800e60ade00398355800e60ae200398359800e60ac60039823481b42003f0265000fc0004003f0003000fc093c003f07e3000fc19fc003f027f000fc153c003f0553000fc020c003f046f000fc11cc003f0555000fc13d4003f0085000fc04e4003f0095000fc024c003f008f000fc0234003f000f000fc1b64003f0237000fc0064003f0745000fc008c003f0039000fc1f44003f09dd000fc007c007f0657001fc109c007f0325001fc22c4007f0849001fc197c1159001f82a78007e0aa6001f80418007e08de001f82398007e0aaa001f827a8007e010a001f804c8007e012a001f80498007e011e001f80468007e09ba001f826d8007e09be001f84398007e09ce001f82728007e09c6001f801f8007e0a9a001f82038007e065a001f82198007e1192001f80288007e0bae001f840c8007e003e0045832f801160ade0045828880116108a00458456801160ae2004580918158a00730001001cc003c00730003001cc093c007307e3001cc153c00730553001cc020c0073046f001cc11cc00730555001cc13d400730085001cc024c00730095001cc04e400730019001cc008c00730551001cc190c00730281001cc134c00730045001cc060c007304b9001cc25c400730039002bc1f5c00af01ad002bc17140e51004582a7801160aa6004580418011608de00458239801160aaa0045827a80116010a0045809c80116011e0045800080116008a0057832b8015e084e005781e88015e064a005784588015e1092005782318015e058a08ac8022c0004008b000f0022c000c008b024f0022c1f8c008b00230022c0994008b02370022c00fc008b04070022c0f6c008b0aff0196400fe0a9e003f82a9800fe0106003f8237800fe08e6003f82aa800fe09ea003f8042800fe05ee003f8084800fe0622003f841080a4a00730001001cc003c00730003001cc093c007307e3001cc153c00730553001cc020c0073046f001cc11cc00730555001cc13d400730085001cc024c00730095001cc04e400730019001cc008c00730551001cc190c00730281001cc0994007305c1001cc1394007304e7001cc1d0c007304df001cc134c00730241001cc060c007304b9001cc18c400730039001fc00fc008b07d70022c16dc008b01e70022c05a40a41002381728008e05a6002381768008e021202f68001c003c000700010001c13bc000704eb0001c1b6400070a790001c1544000704d30001c1554000705530001c06fc000700030011c184c004701890011c0684004709bb0011c1ee4004701b70011c06540047080f0011c0bac0047072b0011c1f6c0c39000382aa8000e0aa2000380df8000e001e000380008000e09da0003853c8000e09a6000380118000e00060045853180116149a0045817580116055e0045811480116007a02de8001c008c000702450001c1554000705510001c06fc000700010001c13bc000706d90001c29e4000704d30001c2284000706a70001c00c4000706430001c000c008b01650022c011400af009b002bc135400af0195002bc067c00af09bb002bc26d400af01bd002bc1c8400af0a53002bc131c00af018f002bc07a400af04f3002bc05d414e90045813280116006e004583138011614e60045852480d22006300010018c29e4006302210018c019c0063003701be4000e00020003833f8000e049e000380118000e04fe000380078000e0db2000382a78000e0aa6000380418000e08e60003853c8000e0aa2000382698000e1142000382aa8000e00060031806c800c60062004584aa80116014200458464801160a96004582a68011604520045831e8011614e6004580228015e0d0a09dc8001c008c0007027f0001c00040007054f0001c154c000700830001c11cc0007046f0001c1554000704f50001c00dc000703770001c01a40007000300434008e04fe002382aa8008e0aa2002380df8008e001e002380008008e09da002381398008e09c60023836c8008e0a9e002382a98008e0106002382398008e08de0023827a8008e14f2002382698008e1142002380428008e0122002380498008e0272002380118015e14c6005780788015e02c20057849b8015e05d6005781728015e0582005780528015e0a620057826b8015e04420057829a8015e05da0057829c8015e0a7a005782a08015e0c1e0057802b801ae059a006b80ca801ae033e006b8530801ae0e42006b80a88197200af0553002bc11cc00af054f002bc118c00af02f1002bc1b4400af0a27045f4008e04fe002382aa8008e0aa2002380df8008e001e002380008008e09de0023836c8008e14f2002384508008e0d4e002380118015e0caa005780b28015e00d60057802b8025e01360097826a8025e032a009780cf8025e136a009780de8025e0e42009781238025e098e0097811f8025e0492009780c78025e0d16009782798025e02ea009780508025e012e00d5811480356102e02ea804bc153c012f0553004bc020c012f046f004bc11cc012f0555004bc13d4012f0085004bc04e4012f0097006ac023c01ab036f006ac108401ab05e1006ac0b1401ab093303374015e0aaa0057853c8015e0002005782a88015e037e005780118015e0caa005780358015e001e0057836c8015e0aa60057827a8015e04ca005783a28015e00ae00d5826b80356031200d580d080356137600d583dc80356032a00d5840780b3200d701650035c088400d702130035c0fec00d701950035c067c0d05) (ReplayFast.packedGroup 3 0x407002bc0f6c00af0aff0196401160a9e004582a9801160106004582378011608e6004582aa8011609ea004580428011602720045804880116011e004580468011604e6004580698011611620045817b8011615120045808280116020600458084801160726004581d68011606220045840a8011610720045832f8180a007f0a59001fc0244007f0663001fc150c007f053f001fc14ec007f04e7001fc1394007f04e3001fc1b64007f054f001fc154c007f0083001fc11bc007f08a1001fc1544007f0377001fc229c007f037f001fc0d5c007f033f001fc14c4007f0981001fc1b3c007f0a55001fc14d4007f0815001fc1584007f0539001fc15d4007f053d001fc183c0a810023801180ad2003f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x281001fc0994007f0083001fc11bc007f0473001fc13d4007f0085001fc000c007f000f001fc134c007f0a59001fc027c007f0023001fc00fc008b00570022c011400cf06570033c0f4400cf03250033c100c00cf060f057e4015e0aaa005782a98015e1492005780aa8015e037205e88022c0004008b00030022c2964008b02650022c011400af) (ReplayFast.packedGroup 0 0x1fc1554007f04d7001fc153c007f0553001fc1544007f0001001fc190c007f))))
def a17 : List (Nat × Nat) := [(1,0x3880f907802bc122041), (15,0x1c408083e41e009e048810405a020), (17,0x1c407f03cc1e00ae04f026010006102080c0040018), (24,0x1c408083fc1f20f004f0244082021), (28,0x7102820fc07983c015c09e04001f008202d), (31,0x1c407f03f41f20f005402781220800308104058020), (43,0xe203cc1780b80568274132091)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x868011c13bc004704eb0011c1cac004707db030e4007e0002001f833f8007e0aa2001f82698007e0032001f83098007e0006001f80078007e0db2001f853c8007e0aaa001f80338007e0046001f846d8007e0fa2001f801c8007e13ba07d4800cc000c0033000f000cc00040033054f000cc154c00330083000cc11bc00330555000cc13d400330a79000cc1544003304d3000cc09fc0033001f000cc0064006302210018c00c4006f0425001bc00fc006f008f001bc01a40c090019800f8006604fe0019800180066001e001980008006609ba0019826d8006609be001984398006609ce001982728006609c6001982a7800660aa6001980418006608e600198237800660aaa0019827a8006614f2001982a88006609a60019800c800de007e0037826b800de04520037801b800f60482003d801e801ae14b6006b804d801ae0836006b8210801ae0b02006b816f801ae00ca006b8367801ae008a006b8043801ae0ac2006b81e6801ae0122006b852a801ae0aea006b802182052006f0551001bc1554006f00370035c070400d702450035c13b400d704df0035c137400d7054f0035c154c00d700830035c11cc00d7046f0035c13d400d706a70035c01ac010b016b0042c06d4010b07c50042c098c010b06650042c265c010b01770042c05cc010b080f0042c296c010b032d0042c0c94010b03010042c2964010b01090042c021c010b00950042c04e41521006b82a8801ae0aaa006b80e0801ae059a006b852580aba006f00370055400fe0a9e003f82a9800fe0106003f8237800fe0aaa003f827a800fe084a003f8202800fe007e006b803281812006f0555001bc0994006f00370035c00f400d706270035c29cc00d703490035c18cc00ad0019800f8006604fe0019800180066001e00198000800660a9e001982a9800660106001982398006608de001982aa8006609ea0019853c800660aa20019826980066049e0019833f800660fc6001980438006601260019804a800660272001980118006600720019800c801ae006e00c8800fc09fc003f0003000fc003c003f0001000fc1374003f04db000fc137c003f0873000fc09cc003f04e3000fc153c003f0553000fc020c003f0473000fc11bc003f0555000fc13d4003f0a79000fc1544003f04d3000fc0214003f0091000fc0254003f0139000fc007c00d7008f0035c135c00d702210035c08a400d700230035c01ac012f041b004bc1004012f0421004bc1604012f009b004bc0b7c012f0065004bc1b3c012f08af004bc22fc012f0045004bc0f34012f0043040a4023e0aa2008f82aa8023e0382008f804a8023e0126008f82768023e0a9e008f82a98023e0106008f83538023e084a008f82028023e05d6008f801f8023e00d2008f80288023e0bae008f80b58023e0c22008f80da8023e049204fc8035c099400d705510035c155400d7001f0035c070400d7027f0035c153c00d705530035c020c00d7046f0035c11cc00d704f50035c021400d701190035c000c00d7000f0035c000400d704d30035c1d1400d704d70035c008c00d7006b0047c1f64011f008f004bc05fc012f016b004bc203c012f0177004bc05740e09008f80018023e001e008f80008023e05ca008f81698023e059a008f80328297200d705510035c134c00d700010035c003c00d700030035c153c00d705530035c020c00d7046f0035c11cc00d705550035c13d400d700850035c008c00d701c10035c090c00d700eb0035c13b400d704e50035c1a9c00d7006b0047c05fc011f016b0047c06d4011f07c50047c1f3c011f04b50047c098c011f015f0047c25dc011f025d0047c079c011f07830047c14ac011f02590047c02c4011f07150047c1c4c011f015901fa401ae14b2006b809c801ae012a006b8048801ae0cc6006b82a1801ae0a7e006b829d801ae04e6006b836c801ae0a9e006b82a9801ae0106006b8237801ae046e006b8450801ae0aaa006b82a8801ae126e006b8172801ae0572006b8160801ae05a6006b8176801ae059a006b8523801ae1302006b8369801ae102a006b852a801ae0212006b8345801ae0f52006b82d7801ae0d7a006b8548801ae045a006b806881e6a004705510011c1554004701c10011c02540047054f0011c154c004700830011c13d4004700230035c019c00d7017f0035c05ac00d7080f0035c05dc00d7015d03824019e049e006783f18019e012a006780498019e09ce006782728019e09c6006782a78019e0aa6006780418019e1142006782a88019e126e006781728019e05a6006781768019e0a62006783678019e0bae0067840c8019e0a6a006782b08019e0aea0067829c8019e0c1e006782a0814f20047024f0011c1544004705550011c0704004704ed0011c1394004706a70011c1cdc004700230033c05fc00cf016b0033c06d400cf07cf0033c12a400cf04ad0033c1ec400cf01450033c057c00cf070f0033c1c5400cf015b037f4008e0aa6002382a78008e05ca002381608008e05a6002381768008e00a20023808482612003f027f000fc153c003f0553000fc020c003f046f000fc11cc003f0555000fc13d4003f0085000fc000c003f000f000fc0004003f0a79000fc1544003f04d3000fc007c0047003f0011c0884004702290011c008c0155003f804a800fe0122003f826e800fe09b6003f826f800fe10e6003f8273800fe09ca003f8271800fe0a9e003f82a9800fe0106003f8237800fe0aaa003f82a5800fe084a003f81fd800fe080a003f8175800fe0866003f826a800fe00ca003f8022800fe07b2003f8021800fe0da6003f840a800fe14aa003f82b1800fe0ae2056e8011c09940047001f0011c09fc004700030011c003c004700010011c154c004705550011c13d4004705510011c134c004707450011c00fc004700230033c1f8c00cf00450033c0b9400cf006501694008e0046006780228019e0692006781ef8019e07fa006781fa8019e021202f68022c052c008b05510022c153c008b0a6d0022c06ac0fbd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x4df000fc21cc003f04e7000fc1394003f04e3000fc153c003f0553000fc020c003f0473000fc11bc003f0555000fc13d4003f024f000fc19fc003f0975000fc0184003f06cf000fc021c003f0563000fc0244003f0093000fc0254003f0139000fc22bc003f0571000fc15bc003f046b000fc23ac003f0779000fc1dec003f06bb000fc0f64003f0233000fc09b4003f049b000fc1054003f0a0b000fc1f44003f04d9000fc075c003f0183000fc16e40e79001982768006609ba001982aa800660aa6001982a8800660a9e001980df8006614c600198335800660b82001981408262a000700010001c1554000705510001c000c00330019000fc007c006301c303f54007e0aa2001f82698007e0002001f800c8007e0c26001f80078007e003e00318018800de017e00378022800de05ca0037809f80bb20063001f0018c0004006304eb0018c1544006304d30018c13b4006300190018c1d340063052b0018c184c006300030018c003c006304ef0018c153c006305530018c020c006304730018c11bc006305550018c13d400630a790018c00fc006304d70018c1cac006307db0018c008c0063026d0018c0114006302e50018c0b4c006302ed0018c0b5c006300650018c0424006300ad03244007e0032001f80018007e0002001f82a78007e0aa6001f80418007e08e6001f82378007e0aaa001f827a8007e14f2001f81278007e0cfe001f83f18007e0046001f82128007e085a001f809f8007e003e) (ReplayFast.packedGroup 2 0x3f0003000fc089c003f0001000fc29e4003f0551000fc134c003f022b000fc003c003f02eb000fc23f4003f0019000fc1014003f054b000fc2324003f060f000fc1504003f053d000fc14e4003f052b000fc10cc003f042d000fc09fc003f04dd000fc136c003f))))
def a18 : List (Nat × Nat) := [(1,0x1c407c83c0122041), (12,0x3880fe07983c41c00c805c02bc132091), (15,0x7102020fe07c824408202d), (17,0x8003f41f20f307802f01760ac), (34,0x7101e60b805682a4132091)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5910020c276c008307a7056d400fe0aa6003f82a8800fe0a9e003f8545800fe006e003f8038800fe1152003f805d820d2007b0455001ec217c007b0535001ec1624007b053f001ec150c007b0383001ec2284007b086b001ec14dc007b058b001ec160c007b052f001ec25f4007b054f001ec11c4007b0553001ec11d4007b011b001ec2234007b003d001fc04b4007f012b001fc04cc007f07ad001fc2b64007f08ab001fc02ec007f00c7001fc1d7c007f07a7056d400f6020a003d82a7800f60236003d822a800f610be003d829a800f60b12003d829f800f60a86003d84be800f608e2003d82aa800f60aa6003d82a8800f6003e003d82fa800f60fe2003d8131800f61152003d8378800f600fa003d81d9800f60176003d8063800f60eb2003d8015800f60226003d83af800f615a2003d811d800f6075e003d833e800f61292003d80bc813820073085f001cc14d400730589001cc14fc00730543001cc0ee400730557001cc154c00730475001cc15540073054f001cc0cec007300d3001cc003c0073001f001cc00dc00730039001ec00b4007b0059001ec1eec007b007902f8400e60772003982ab800e610be0039829a800e60b120039829f800e60a8600398069800e60a9e0039800f800e6006e00398133800e60aaa0039826b800e60aa60039823a800e60aa2003980df800e6114200398449800e6155a0039802e800e601ca003982f8800e6049a0039803c800e600f600398374800e60ede00398455800e604de00398083800e60766003980b2800e60d02003980c8800e609d20039810d800e6018600398280800e6100200398057800e604ae003981d8800e604160738801bc1a44006f0553001bc153c006f0943001bc23e41479001f808d8007e020a07708007c153c001f012b0007c04bc001f000f000fc224c003f087b000fc115c003f07ad04554006601a600198348800660aa6001982a78006608d600198234800661286001980078006611f2001983b88006602360a3c8007c153c001f00130007c11c4001f012b0007c04bc001f09a70007c224c001f087b04554000e0126000380458000e011a000384358000e0a6e000382a98000e08ea000384508000e0a9e000381c18000e0b160003842f8000e05f6000382c18000e0a6a0003822a8000e112a0003856c8000e1042000382978000e0b12000383d68000e15b60003829f8000e106a000382a18000e017608aa8000c29e4000305510000c134c000305550000c154c0003054f0000c13d40003046f0000c11cc000300830000c1b64000300010001c136c000704dd0001c137c000704eb0001c13b4000704ef0001c21cc0007000f0001c000c00330019000fc070c003f0223000fc29dc003f06fb000fc1474003f0673000fc2314003f074d000fc09bc003f0215000fc14ac003f074f000fc152c003f02a7000fc19e4003f02eb000fc0f64003f0405000fc105c003f08c9000fc14bc003f064b000fc018c003f0581000fc159c003f0a41000fc1814003f00410044400660006001980078006600020019826e8006609b60019826f8006610e6001982738006609ca00198271800660a9e001982a9800660106001982398006608de001982aa8006609ea0019853c800660aa20019826980066003e0019833980066118a0019813480066006e0019800c800e601ae0039801c800f60a96003d8216800f605d6003d81ec800f6080a003d8219800f61192003d846d800f60086003d82c0800f60282003d8043800f60d9e003d836b800f6012a003d809c800f60ac6003d8233800f6115e003d82b8815ba00730551001cc134c00730673001cc09a4007308c5001cc198c00730543001cc14fc0073053b001cc14dc0073054f001cc154c00730083001cc11cc0073046f001cc1554007304f5001cc1a6c007302cd001cc0f7c007303fd001cc2144007308db001cc010c007303ed001cc1f5400730141001cc25c400730247036b40066006e001980008006609d6001982a88006609a60019827680066003e001983a68006600060019837c800660db20019853c8006601660018801bc0004006f0551001bc134c006f001f001bc19cc006f0269001bc000c006f08c5001bc003c006f04dd001bc136c006f04df001bc21cc006f054f001bc154c006f0083001bc11cc006f046f001bc1554006f04f5001bc29e4006f024f001bc19fc006f0037001cc29bc00730039001ec152c007b042d001ec0bac007b03d9001ec1014007b08c9001ec236c007b0463001ec010c007b0581001ec05040dad00398000800e60cfe0039801b800e6049e003982a8800e609a60039800f800e60ce600398134800e6000600398462800e6001e00398277800e609d600398271800e60aa600398239800e60aaa00398395800e60fb60039810c800e6042e0039801c800f611b6003d83ea800f60306003d825c800f612e2003d83eb800f60f96003d82e2800f602a6070c801cc154c0073054f001cc0b4c007302c1001cc0b5c00730051001cc20940073005f0415400de000200378275800de0aa200378269800de09da0037800f800de0e9a00378001800de0df200378007800de09de0037836c800de14f2003782aa800de0032003780ee800de0c9600378018800de0a2a02ea800cc0004003304eb000cc1544003304d3000cc13b40033001f000cc1d3400330003000cc00640fc1003182aa800c60aa2003180df800c609ba003180fd800c6019e00318051819aa003f0003000fc003c003f0001000fc1374003f04db000fc137c003f0873000fc139c003f04e5000fc138c003f054f000fc154c003f0083000fc11cc003f046f000fc1554003f04f5000fc29e4003f0551000fc134c003f027f000fc08ac003f0227000fc152c003f042d000fc0bac003f0433000fc23f4003f052b000fc0064003f0405000fc007c006303fb0018c0114006303d90018c018c006300870018c1b3c006300910018c0254006301390018c158c006308eb0018c22bc006304670018c15c40add) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x410006c00340087005b0021c166c008708950021c129c1155000d82358003601fa000d813380036046e000d8435800360a6e000d82c5800360486000d810f8003608aa000d80b0800360706000d8450800360b06000d8297800360a9e000d8238800360aa6000d823a800360aaa000d82a880036037e000d82f8800360ee6000d81268003600f6000d8029800360016000d80068010e0ede0043856d8010e0762004381378010e020e004383d98010e0d02004381d98010e075e004380c88010e039e004382748010e116a004380f7805c20083046b0020c11540083054f0020c11c4008305530020c11d4008306090020c22a4008306f10020c02ec008300c70020c129c0083075f0020c1d840083) (ReplayFast.packedGroup 2 0x1b02370006c21ac001b05370006c162c001b03bb0006c2284001b094f0006c00e4001b02430006c087c001b04550006c2684001b085f0006c14d4001b05890006c14fc001b05430006c0e0c001b05830006c14bc001b03b90006c155c001b054f0006c11c4001b05530006c11d4001b06090006c1eb4001b003f0006c11ac001b))))
def a19 : List (Nat × Nat) := [(0,0xe203e4122041), (1,0x1c40a0830015009c049018408003001680a0040019), (6,0x7102fc11807f03f41e80f206002bc15009204882000e2066030810007c03001680a0040019), (7,0xd625540e205fc13c07f030808003e019), (12,0x1d58d625540e2027810007f038818407c02d012808003e019), (15,0xbf02000fe071033817807c037), (24,0xe203cc1e20e106e83641a00c805e02bc124091), (27,0xeac6b10e205f810007f03881980c805e), (28,0x5540e203f41e80f206002bc15009e04882000fe071030810007c03001680a0040019), (30,0x7101f20f2070030017c0a804f827013008003f81c40ce06102000f806002d014008003a019), (32,0x6b12bf071023009203f81940c205f016808003a019)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2d8009800b61192002d82ac800b60d22002d82a1800b60a7e002d82c4800b60a6a002d8298800b60b06002d8297800b60ace002d8012800b6005a004f80258013e00b2004f84eb8013e1046004f83688013e140a004f844081a4a004b054f0012c004c004b04630012c174c004b05530012c224c004b089b0012c013c004b00650012c0174004b08910012c1eec004b076b0012c0094133500658231801960a9e00658238801960aa60065823a801960aaa00658368801960d2600658077801960be20065803c8019600a6006583dd80196140a05d48027c154c009f054f0027c011c009f08230027c27dc009f004f0032c22441081005582a78015608e2005580008015610ae0055829e801560a8200558278801560aa60055823a8015611420055802a80196128a006584b68019606ca0065836e8019600ca006780958019e025e006780988019e026609d88032c034c00cb054f0032c004c00cb04630032c11c400cb05530032c11d400cb05550032c154400cb00650033c00b400cf004b0033c016400cf07bb0033c275c00cf09cf0033c01f400cf0a2d0033c01bc09f100658231801960a9e00658238801960aaa0065826b801960aa60065823a8019611260065855580196009e0065802e8019601020065807280196139e006580148019600a600658361801960ef6006580908019604da006585728277a00c7054f0031c004c00c704710031c182400c705550031c154c00c700470031c046c00c70a110031c01cc00c7007d0031c01d40f7500558231801560a9e005582388015600020055842b801560a7a005582a08015609e2005582a98015608ea00558450801560aaa0055801c8015600aa006380958018e025e006380988018e02660063809a8018e026e006383688018e00c2006380698018e11260063843d8018e0f76006384ec8018e00fa0063803c8018e0be20063851e8018e1326006382a18018e10820063829f8018e060a006382c48018e0a6a05308030c228400c308a70030c014400c305310030c28f400c305350030c150c00c3053f02c44015608c6005582a78015608e2005580008015610ae0055829e801560a82005582a98015608ea0055853c801561142005582aa8015600aa006182a1801860a7e006182c4801860a6a0061829880186114e006180098018601a600618443801860aae006180318018600c2006580168019600960065802c801960cb600658544801960f76006583be8019600f20065808581dea00c7054f0031c11c400c705530031c11d400c700630032c17c400cb005d0032c017c00cb0a89040a4018e0a9e006382388018e0aaa006382a98018e049a0063803c8018e00f6006383dd8018e1472006380278205200c3054f0030c228400c308a70030c004c00c305550030c154c00c300610031c017400c7065b0031c250c1555006182a78018611260061806980186110e006180098018608c6006182388018609e2006182a98018608ea006182a88018609a60061813c80186114200618304801860da2006182f98018615560061846680186009e0061803a8018601ca006184e78018600c2006380148018e0ace006382978018e0b060063822f8018e0fd2006383be8018e00e6006381348018e021e0063813b8018e0e5e0063812e81e0a00c300e50030c020400c3054f0030c11c400c305550030c135c00c305530030c11d400c306090030c10e400c300530030c1b0c00c305b50030c1dec00c301210030c165c00c3026d05724015608c6005582a78015608e2005582a98015608ea0055802a80186005a006180258018600b20061836880186147a0061802880186102a0061806982a2200ab0463002ac153c00ab0471002ac154c00ab0475002ac155400ab0551002ac010c00ab00fd002ac03bc00ab0051002ac034c00ab0aad002ac013c00ab005d002ac1df400ab077b002ac01bc00ab007b03d14014601fa00518133801460aa60051823a801461142005182aa801460aa20051847280146140e0051805480146015e005180588014606c2005181af8014606ba0051828480146127200518274801460436005180cc801460416005180e381ce200870a030021c153c008704710021c154c008705510021c2a2c008700370021c01c4008708a90021c02ec0087045903af400e610d60039829b800e60a66003982aa800e609ae00398450800e60aa6003982a7800e6092a00398023800e601da0039808d800e6020a0039843f800e6104600398228800e6002e00398009800e6002a00398026800e602620039808a800e6100e0039800f800e60bea00398371800e60fe200398568800e60ece003982fc800e60ed200398399800e604f60039803e800e601b6003981af800e604da003982d5800e60e5a0039822c800e603e2003983ac824c2001b00010006c25f4001b054f0006c11c4001b086b0006c14dc001b04f10006c154c001b04750006c1554001b05510006c06fc001b02370006c09e4001b08a10006c0edc001b03830006c0eec001b058b0006c217c001b094f0006c160c001b05350006c14bc001b05890006c14fc001b05430006c00e4001b02430006c2684001b021f0006c1154001b003d0006c00340087012d0021c04ac008701330021c225400870ad90021c1eb4008708ab0021c02ec008700c70021c1d7c008707a7056d40036046e000d8435800360a6e000d82c5800360776000d845080036129e000d801c800360486000d810f8003608aa000d84d08003610be000d829a800360b12000d829f800360a86000d81dc800360aae000d82a78003608e2000d82a98003608ea000d8304800360aaa000d80068010e00560043802c8010e112a0043801f8010e08d6004382f88010e0b2a0043803d8010e094e00438374822aa007f0111001fc0164007f0691001fc154c007f0943001fc28f4007f0037001fc03ec007f0055001fc047c007f0803001fc0344007f0769001fc1d94007f071b001fc113c007f00af001fc02c4007f0727001fc03d40f2d) (ReplayFast.packedGroup 3 0x8970027c05e4009f023b033e4011e08ea004780298011e000e0778800bc25f4002f0555000bc154c002f0551000bc153c002f0495000bc011c002f00ed000bc046c002f0105000bc21fc002f0823000bc1144002f023b000bc005c009f00150027c0134009f01310027c0454009f08070027c007c009f05f50027c1b8c009f07f10027c2b44009f07670027c1ccc009f02630027c036c009f007d0027c16ac009f067d0027c096c009f04590027c05e4009f07590027c1384009f03130027c2524062d002d8231800b60a9e002d8238800b60002002d842b800b60a7a002d82a0800b60ba6002d82a9800b608ea002d8450800b600aa002d814d800b60822002d81cb800b606ce002d8207800b60a9a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x55802380156009e00558026801560b3200558250801560aae005582f98015612960055844b80156018e0055811d801560eb20055811f819f2009f0a3d0027c150c009f054f0027c11c4009f053d0027c1504009f042f0027c2284009f05550027c1544009f09cf0027c2a0c009f055b0027c2524009f057d0027c00a4009f03050027c15b4009f) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x5582388015610ae0055829e801560a82005582a98015608ea0055830480156147a005582a1801560af60055829f801560b12005584d2801560a6a0055822a801560a62) (ReplayFast.packedGroup 0 0x156019a005580658015601a2005581318015608c6005584be801560a9e))))))
def a20 : List (Nat × Nat) := [(6,0xe203f81fa0f907903c01c00c005782a0130091040018407c03001680a0040019), (11,0x7101f20f2070030017c0a804f827013008003f81c40ce06102000f80780300148090040019), (18,0x7403811abcaa81c408c038015007103080f806002d014808003e019), (22,0x1c407f03f41f20f207803801800af0540278124091040018407c03001680a4040019), (28,0x7101fa0f406002a013c08003f81c40ce06102000f80780300148090040019), (31,0x3ab1ac438817e08c82000fe07803881980c806102d00c005a028), (33,0xd621c40bf04601fc08003f81c40cc06403080f8040019), (35,0x4b0076030016809003a00b), (39,0x65d2e8071025011807c83c81c00de067830017c09f04e026012406a03301900c205a02b00c0052024010007403200a), (40,0x1c407e83e41e40c0057827812408003881940c204001c00b405201e), (42,0x71025811807c83c81c00c005f027c13809803f81a80cc064030817c08003001680a4040019), (48,0x3880fd07c83c81800af04f024810007103501980c204001c00b405201e), (49,0x1c405402000fe06702f00f8060029012008003e019), (50,0x3a01bb4aa81c409602a00e206602f00f806002d014808003e019)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x52f0015c159c005700210015c00ac00d3004b0034c016400d300070034c273c00d30ad903364013608c6004d82a78013608e2004d842b801360a7a004d82a0801360aa6004d823a801361142004d84a28013612da004d818d801360dba004d8010801360056004d80258013600b2004d800380136139e004d856c819b2004304630010c153c004304710010c154c004304750010c2a4c0043004d0010c016c004309cf0010c011c0051001b80008006e12fa001b84d08006e08c6001b82a78006e08e2001b842b8006e0a7a001b82a08006e0aa6001b823a8006e0aaa001b82a88006e037e001b800b8006e0036002180158008600960021802c8008601c60021809580086139e002183688008600aa0021851e800860042006982a1801a6110e0069829f801a60aae006984d2801a60be600698023801a6112a0069856c801a6119a00698471801a60d82006983f4801a60efa00698087801a61222006984878210200ab0553002ac11d400ab0555002ac17c400ab0815002ac093400ab007b051c4008608c6002182a98008608ea0021802c800860da2002182a78008608e20021802580086139e002180718008600560021842b800860a7a002182a08008611420021830480086147a002182a1800860a7e002182c480086134a0021829a8008608aa002180238008615b200218298800860b2a00218336800860942002181828008611c6002184a58008608be002183f480086121e0021808781df200370161000dc00040037097d000dc268400370463000dc153c00370471000dc215c0037053d000dc150400370553000dc11d400370555000dc1544003701bf000dc228400370021000dc04b400370131000dc04cc0037013b000dc273c003706d1000dc019c00370055000dc28f400370543000dc14fc00370589000dc269400370535000dc115400370047000dc225400370531000dc1eb400370029000dc0c140037084f000dc210400370897000dc006c00d300c703c04019e027a006780998019e02620067807e8019e01de006782f88019e102a006783b48019e049a006781248019e04de06808010c0584004304630010c00040043097d0010c153c004304710010c154c004304750010c1554004305510010c06fc004304d30010c2284004306a70010c019c0043005b0010c045c0043005f0010c2a0c004300210034c01a400db02670036c03f400db00ef0036c205400db07af0036c13dc00db07690036c092400db006d0037c01bc00e702590039c02bc00e7026f0039c1e8c00e708b90039c1a0400e7007d0039c06d400e701970039c05bc00e704f30039c01cc00eb0455003ac20d400eb00e103ac401ce134200738000801ce133e00738189801ce062a007380f0801ce03de092c8034c017c00d30a830034c03a400d3005b0034c000400d3097d0034c268400d3054f0034c11c400d308570034c14f400d306090034c154c00d305510034c010c00d305430034c14fc00d3055b0034c269400d304550034c225400d307b70034c1eb400d3059b0034c15a400d301d50034c01a400e7006f0039c23a400e7026903be401a60fe2006983b8801a6154a057a8010c019c0043005f0010c2a0c004301170010c00040043097d0010c26840043054f0010c11c4004304f10010c1544004300d10010c008400d300fd0034c03bc00d308150034c13dc00d307690034c01b400d302590034c02bc00d300dd0034c09bc00d3075f0034c20d400d302390034c267c00d303130034c0c5400d301e10034c07bc00d301c503a540086019a002180658008601a2002181318008600be002185418008600b6002182318008612fa002182a78008608e20021842b800860a7a002182a98008608ea002182aa800860aa2002180df80086114200218304800860086002182a1800860af60021829f800860ab6002182c480086134a0021849c800860a6a0021822a800860a62002182cd80086000e002180278008604d600218081800860d9a002182748008603fe08e88003c11d4000f00070010c00841065006780b08019e0002006784be8019e1342006782a78019e08e2006782788019e0aa60067823a8019e1142006782aa8019e0aa200678033801a600d20073807e801ce01de007382f8801ce049a0073803c801ce00f600738029801ce1472007383b7801ce09f20073840a801ce04de00738083801ce00e200738026801ce022a0073827b801ce04b200738057801ce016200738039801d611ce0075822a801d6106a0075807081d6200e7097d0039c268400e7054f0039c11c400e705530039c11d400e70a050039c27c400e709b90039c1d1c00e702390039c267c00e703130039c0c5400e7025d0039c07bc00e701c503a5401a6110e006982ab801a608c6006982a9801a608ea00698368801a613420069842b801a60a7a006982a0801a61142006982a7801a6147a006982f9801a60a8600698466801a60a7e006982c4801a6134a0069829a801a608aa00698023801a60a62006983d6801a600d200738083801ce0af600738035801ce009a00738073801ce12ba0073844a801ce152600738002801ce128e007380e882a9200d704630035c153c00d704710035c154c00d704750035c228400d709cf0035c00a400d705670035c14bc00d705830035c117c00d707e90035c042c0ef9006982a9801a60aa2006982a7801a60ee2006983b7801a600e2006980908225a00cf04630033c154c00cf04750033c1b4400cf01610033c000400cf097d0033c268400cf054f0033c11c400cf05550033c154400cf01bf0033c228400cf06090033c098c00cf00cb0033c033400cf00550033c123c00cf04910033c03f400cf00ef0033c17c400cf024d0033c01e400cf007b0033c014c00cf0a390033c205400cf004d0033c045400cf00770033c1da400cf04f70033c09bc00cf01290033c037400cf00db0033c1a0400cf00730033c246400cf01af0033c063c00cf00150033c19f400cf05070033c17ac00cf06470033c1d6411cd) (ReplayFast.packedGroup 3 0x4b0016c1c4c005b08690016c01c4005b01490016c1e7c005b07cb0016c08e409a1001b82318006e0a9e001b82468006e020a001b83708006a00570a030015c1a44005704630015c154c005704750015c153c005700510015c250c005706e10015c006c005700610015c00dc005700fb0015c1b44005700df0015c045c0ec9001b80768006e1046001b800f8006e022a001b806f81d9a001b054f0006c11c4001b00010006c215c001b053d0006c1504001b05530006c11d4001b08a10006c25f4001b000d000dc118c0037002d000dc26840037004d000dc006c0057029b0015c0e5c0057054d0015c0c74005708c90015c1a44005705430015c14fc005705890015c14d4005705310015c160c0057))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x691000ec280c003b001b000ec118c003b001d0016c0914005b054f0016c11c4005b05530016c11d4005b024f0016c1554005b05510016c06fc005b06a70016c1b44005b0a3d0016c099c005b00fd0016c17c4005b00670016c1dcc005b0a070016c01ec005b00530016c0154005b02330016c0964005b00df0016c02c4005b04f90016c2814005b) (ReplayFast.packedGroup 0 0x3b053f000ec150c003b))))
def a21 : List (Nat × Nat) := [(3,0x47007602d010007403200b), (6,0x7101fc0fd07c83c81e00e006002bc15009804882000c203e01800b4040019), (13,0xeac7030e202a010007f038819c0c203e01800b4052021), (14,0x65f2aa07102580f405e02e015e0a8048823810007f038818407c03001680a4042019), (16,0x702357955038811804e018406002d014808003a019), (21,0xd621c407e83e41e40c005782a013c09204001fc0e206102000f807003001680a404201e), (38,0x3880f20780300138092038018408003001680a4040019), (42,0x7102fc12c09402bc12208003f81c40ca03e01c00c005a029), (51,0xbf82f815e08e04001c40ca03c01c00c005a029), (53,0x174038812c094046012407103780c005a029010006402400a)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0xb81338002e01fa000b80778002e0be2000b84408002e0ee6000b85038002e049a000b80258002e022a000b81198002e0016002f812c800be0f5e002f83b4800be0cda002f856d800be0e26002f8204800be04de002f8116800be0f3e002f849f800be0d02002f812e800be035e002f80c8800be0e5e002f8382800be0e02002f80a48141a003b0463000ec153c003b048d000ec046c003b0105000ec21fc003b06e1000ec1dc4003b023b000ec098c0e0d001381da8004e08c6001382a98004e08ea001383688004e048a0013814b8004e0532001381ca8004e1142001384ad8004e0a860013829f8004e0b120013829a8004e0a62001382c18004e0a5e001382b38004e081a001382ab8004e10ae0013829e8004e0a82001382e98004e0b02001382a78004e08e2001382aa8004e09ae001382a88004e037e001383538004e0026001d80178007610fe001d818c800760be6001d81338007601fa001d8077800760be2001d83b980076140e001d81268007600a6001d81198007604b2001d8502800761102001d808a800760f5e001d83b4800760812001d81378007602ca001d8340800760e26001d80c880076031e001d8274800760436001d80de8007602ea001d827980076097e001d825981342001b04630006c174c001b05810006c153c001b04710006c154c001b000d000ec087c003b0015000ec016c003b0059000ec017c003b0007000ec273c005100158231800560aa60015823a800560aaa001582a7800560da20015802380056140a0015800e800560be60015807e8005601de001582f88005611320015803c8005612f20015800a826e2003b0553000ec118c003b0047000ec11d4003b054f000ec03b4003b087f000ec2264003b0ad9056d4003608c6000d82a78003608e2000d82a98003608ea000d830480036001a001d802c8007600ba001d80998007610f6001d84248007611c2001d822c800761086001d82438166a001b04630006c153c001b00130006c21fc001b05d30006c1604001b04710006c154c001b04750006c1554001b06d10006c17cc001b00ef0006c17c4001b00790006c01ec001b00530006c185c001b0a050006c2204001b05d50006c012c001b087b0006c2374001b075d0006c122411c1000582a78001608e2000580008001610d60005829b800160aaa0005826b8001609e2000582a880016037e0005811b8001609a60005845080016001a0005801a8001600760005847b80016043e00058298800160b160005829a800160b120005829f800160a86000583488001614060005807c800161192000582a6800160056000584d08001602c2000585068001600360005800e8001602660005808b8001600be000580168001604ce0005807e8001601de0005840a800161102000583d7800160ed20005812480016000a0069818b801a604de00698434801a6127200698340801a6033204e88016c280c005b06910016c250c005b0a3d0016c00dc005b00fb0016c037c0ec9) (ReplayFast.packedGroup 2 0xb829a8002e0a62000b81ca8002e1142000b82c18002e0a5e000b814b8002e0ace000b80068002e048a000b82318002e0ba6000b82c08002e0a9e000b82388002e09e2000b82a98002e08ea000b82aa8002e0aa2000b80df8002e09a6000b83688002e0026000b81b18002e043e000b80b08002e08aa000b80238002e140a000b800e8002e0be6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xfb0009c047c141d000b811b8002e0002000b842b8002e0a7a000b82a08002e0816000b814c8002e076a000b82068002e0aae000b84ad8002e0a86000b829f8002e0b12) (ReplayFast.packedGroup 0 0x1d80cc813a2002705530009c17cc0027))))
def a22 : List (Nat × Nat) := [(2,0x3880fe07e83e41e40f0070030015e0a804c024410006101f00c005a019), (5,0x38812c07e83e41e40f0070030015e0a804882000fe06001f00c005a019), (6,0x7563579740afc5540e203c81c00a804902000fe07103000f806002d0148080032010), (9,0x3ab1c0c38808003f81c40cc06401680a404201f), (10,0x3ab1c0cafc5540e204b015009203f81c406002d014808003a019), (14,0x3c81cc0e405d82bc1560a2), (22,0x6b10e205f82e008003f81c40cc06403080c005a021)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1420 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1420 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1420 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1420 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1420 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1420 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1420 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1420 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1420 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1420 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1420 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1420 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1420 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1420 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1420 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1420 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1420 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1420 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1420 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1420 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1420 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1420 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1420 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1420 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1420 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1420 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1420 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1420 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1420 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1420 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1420 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1420 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1420 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1420 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1420 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1420 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1420 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1420 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1420 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1420 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1420 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1420 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1420 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1420 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1420 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1420 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1420 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1420 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1420 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1420 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1420 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1420 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1420 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1420 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1420 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1420 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1420 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1420 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1420 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1420 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1420 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1420 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1420 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1420 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1420 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1420 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1420 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1420 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1420 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1420 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1420 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1420 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1420 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1420 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1420 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1420 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1420 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1420 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1420 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1420 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1420 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1420 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1420 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1420 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1420 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1420 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1420 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1420 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1420 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1420 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1420 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1420 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1420 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1420 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1420 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1420 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1420 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1420 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1420 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1420 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1420 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1420 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1420 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1420 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1420 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1420 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1420 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1420 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1420 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1420 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1420 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1420 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1420 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1420 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1420 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1420 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1420 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1420 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1420 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1420 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1420 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1420 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1420 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1420 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1420 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1420 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1420 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1420 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1420 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1420 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1420 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 14, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1420 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<8398) : outRef i%2≠0 → outRef i/2<1420 ∧ newAt (outRef i/2)=i := by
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
    · by_cases he99_115 : i<7360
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
              · have h := routePg114 ⟨i-7296,by omega⟩
                rw [show 7296+(i-7296)=i by omega] at h
                exact h
      · by_cases he115_123 : i<7872
        · by_cases he115_119 : i<7616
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
              · have h := routePg118 ⟨i-7552,by omega⟩
                rw [show 7552+(i-7552)=i by omega] at h
                exact h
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
        · by_cases he123_127 : i<8128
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
              · by_cases he130_131 : i<8384
                · have h := routePg130 ⟨i-8320,by omega⟩
                  rw [show 8320+(i-8320)=i by omega] at h
                  exact h
                · have h := routePg131 ⟨i-8384,by omega⟩
                  rw [show 8384+(i-8384)=i by omega] at h
                  exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<8398 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<8398 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<8398 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<8398 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<8398 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<8398 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<8398 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<8398 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<8398 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<8398 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<8398 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<8398 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<8398 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<8398 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<8398 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<8398 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<8398 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<8398 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<8398 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<8398 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<8398 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<8398 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 12, newAt (1408+i.val)<8398 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1420) : newAt i<8398 → wantedMask (newAt i)=get4 s23 i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
