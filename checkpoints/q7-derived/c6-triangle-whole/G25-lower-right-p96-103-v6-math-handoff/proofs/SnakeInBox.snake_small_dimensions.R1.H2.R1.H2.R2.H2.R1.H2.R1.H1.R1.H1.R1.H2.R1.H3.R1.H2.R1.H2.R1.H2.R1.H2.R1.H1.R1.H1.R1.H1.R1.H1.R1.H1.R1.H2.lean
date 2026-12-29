import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  let v : Nat := (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x271e3c98e9e38c1e4c7a8478c6183db05fa41f060744d060b3d5e3c88e2c2ba3eea3c6092019130b85bd24f0aeb8ee23a38e20c2d1f2841e8e8a3870d349e40aa82a927789dd0a9a3861f4418506107c21f0418110a816f05b828e0a3441210443500d0433b0ce827d09ec22e08b415c else 0x31c4c5b31c8c5c31c0b2a2ccd6a5267499158f49995ed163b18b062e5c2563358c862b5a7969d8f3840611184455c9970e5c2035e0d7435c0b0d64f56d024e56c012004795be046d5b556ce412902a4008f9a3cb8efa3a98e38c92324d18e32dcc95474148a3134c3d3104c448f289bd) else (if page < 3 then 0x6e91ec96b35ace78bde636addc0f6e3dc117049b986e59ac36b0954d55395535541555556647091ba464908e419901e3ed8f4e3c58e594085f8e4218f463ae8e517d44c1d3115ef589491864208f417365ce17355cdd08d3e3d645590e449907e40d8f3e3c18eb17695db17683174c5a else (if page < 4 then 0x8989c075bad74d5d757575d69bb86ede23588ca2766b8dae288c222e88b6228889e226890d5d2574158d5621589564d59b562d595565e110844e169843616a86ca11285a13c04f453c17c5e16b4ae12b94ae9d24836dd1481f5c2e70b20977375ec872a1ca77ce5cbf7a95ea4727dba6 else 0x95e2188c4e3158d1221f8c623468d4e1f987f22ff8c0e1e08c023028cf633f870e1d08bee2ec85c216f85e22e384861208ae20f383ee2a2829a0a582b22737f3e2bc8afa2e68ab62af8aaa2ac7d35f548a5df528a5a2f47bb5ef47bb226b7bc1eeb89a9ef289a5d3674d62a874be263))) else (if page < 7 then (if page < 6 then 0x21387051c046fc1bd86ed1b3c6c81af86a61a24558154854e151853a14bc52614744fb13ac4dc132c48c11c845b54fe2245699958652d93064b591164318c862ed8a2613d8095fd17e65f557bf5ea57775acd64600054624d712234624f9137c8d4c31d49f726887e41ddc6381120362 else 0x58496084e8d39e4e6d3974e393844ded3744a6d2954a3128049c9269497d246445510e440d0db42fd0ae413d04540ed030409d01c4004ff63f94f243c84f1a3c4ceff3b64ecb3af0ea52b4cac92b14abe2ac4aa72a78a8f29cca552910a2f23f08f323b88e823788bd225888721c4860) else (if page < 8 then 0x27c89f559749f45f7d7dc1f8c7e257a87e15ed55e95ecc77357115c257057e42c8d0834f753442624f784b894601dc87711dc123548d12331d8c67c19b066b0a0018805ac15f044c10403cc0e805964ad92a191c63718d66345833609982260716d25b316975a4168c5a1967b59a961a else (if page < 9 then 0x58c634f803200b802a0097c71f198a01f1b8bddf1a8bd627e8bcde7a8945e798b7e2dc8b69e4388f623c88edd758b762cf8b2d9ac7d1a0ea877a1af7b9209d7b5e19c7b8e09c8595edd826216478a1e4779021a178fe1997ff9ff57fa9fe978cddb56ccda5967b18fb63dd8ac3a2c9f6 else 0x5ec97022b7890361c57da5f657975a6802c63a162a63d18f587fd6fb92ba4a7929a4a5928e4a292864a0927e49e927649c926e49a7a4dfaf042dedb6db1d7875de1ca75d22a56820ca01e089b3747078a32ea2611e10cef333147651ed55780494517ffd2d0796a0067351ece7246005)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x4c81fa7657de1813be20875d9d73874d4266dc99ae88e20f6270e23a748e0a75ab45c326fe4ab79099b1309da1627cdbfa65a99656dae03f32d9b7a73050767b45b4e6d3d1846d988e192a58c9318000d3089b786c0daf88b6464a003c667195c02500592d7449905d3cbd3d5610d782 else 0x759b634f2610084161d87d69c496829a077169a9a6a65c597159b8c8b96198864e18f7c02305875e1dc8765e8d7a317c26fe5f627eedfb46abda836a09a8c69d1a6e84ea138864195a6a19c46711dc5187b21ed87bda9881da07081c59596df201f65ae0d16a422148bf19480bf494a) else (if page < 13 then 0x8579af386a1af468659a473ca1c93244c9b24285a52588b207b0c60e7e7870e1f7d32c8a39fac7d121d44cd0cee33c41f94cbd330069547751e039a0e7c3b35d811bc46f43970fa01bc06921340b401d21c441cf0bb472c6f49a79861e0ef6a261c87881b607d65f577d61e597ee22b9 else (if page < 14 then 0x73691f56a5989e87461c1803c70b68622ea7a9c08d01fc2fb43d09c94c9e28c8421d4e0da1b614ade0f41c602af7b982fe1cac90c0b3815209c89d105349cc272c9cd053c72f4b3e0a288e5e4405ddd0a299e1ba88161b80769cb38755c9949d425f79ddb7714f1af57be5a15857e161 else 0x31891f4266c7867fc556d47ccd2e34f01a00e65fb555b147a0cf0d2a5579cc86dd98c1087218c00c218a0869c4b4889ff2620d78042c8adf241169c417cf315c117994f5d2d944a162c002080a604518773c02441584f72658201031a1ecf789c71d7d0de317a9977e796d7ad801d785))) else (if page < 18 then (if page < 16 then 0x5d059896d9dc9686201ec03e47320a81c9406bdb523a18e853f3178180755ff5801ed016ee4b081de0920bc870f75243741c2590205e457351b98405d115767bbc06084c83c07acdff301713466a5db737b2853e5cfd9477b14ee9074e0021871e7e803956b48257c634e61740f05923 else (if page < 17 then 0x1c643ab72c90553c712213195208252dfed713077b79349167929a9b242054811d480c448cf2b04e9ecb72a5fee7fd9e5280ee29c72d4ab504610f7648a0018021cf35e98062272918d1e9918c26303a72694cfa75b5e190a703aa4be43b90f1c39e06e9fab4f4038825e45751c55071 else 0xc317ab735dca566adc71111e29a24e41c245ecfd4103517910095f204962d67fe43a47d4c3720e1c05446812774e451a13364e8f31b4c660c385827d5407e81ad9aa25982d53270cac0f9436b04e00403938f7c241c1c10eb01d40a509c51e5cabc60696da357030f1ea530b2460574)) else (if page < 19 then 0x130f550f751684d39a9547d88794f30d2d18c55756f1d58e1e206366210d114ef8d3b46d15fe016d83e02891698b6129c324061a5c312ea247a2561e3492a251836930c063d0b589407ea97ac4be0798620571173e063030dc12424502565290c51809601b483e01332d42d30dc570b else (if page < 20 then 0x23dc4f1735fec7fdc064251025944f456500ee00d7c75ce64b0de855d4200310052c47ced7121c6de8360fd7391458c58017dcab72a974672b174380457474efc3b17a483814835efc10acc1d3215cee1f0d1d347c5af921e17b084b5ec201683934d1cc986f3135201c94945255c55 else 0x92e11f7015c0690d983f8)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x31be522948a522948a52272560127d5c7e87ffa522948a522457a522948a52294895a5000652252525227a7843631725229488d66948a06d89e077e948a522948a522948a522948a52279f83914cb43bb3248c915e35e8009740da05389e010ea001053d3fd31b8c7631dd1770e205b6 else 0x948838594883c29489d692c08ca19488a4b493a522948a52294895a160b83b35d1652242957465705ce67c288c32c0080773d252231c2522948a5227e5a522948987f948a522948a522948a00014783817ffe522948a522948a5227e1009b7aa1ef90e103c7948a2137dde522948a522) else (if page < 3 then 0x7ed65227ed9f215699d085282522738e5229489f75569ccc64a0a522725e522948a522948a5229488651948a5226f7a5229488c82948a52252b25229489495948a522948a5229488d3d4b9652256fd24b5e052081e7c34f948a5225fc0d129488c3c30f91d90f42522948a5223205487 else (if page < 4 then 0x948a522948a06b7b8e06e948937e948a5229489ece948a522948a522948a522948a5229489fa2948a522948a522948a522948a522948a5227d4a522948a522948a5229489f509489230948a52294892331cfa5227d82522818e522948a522948a52230d9283948a522948a5220f35e65 else 0x948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a5227e8dea07e76522948a522948a522816a5221f9a522948a522948a522948a522948a522739e522948a522948a522948825f672e522))) else (if page < 7 then (if page < 6 then 0x948a522948a522948a522948a522948a522948a5225fba52294897eb948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a52204ce522948a522948a522948a522948a522948a522 else 0x948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a5224e36522948a522948a522948a522800a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522) else (if page < 8 then 0x948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a52294882d99489f20948a5227b3e522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522 else (if page < 9 then 0x948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948894c948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522 else 0x948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a52294893fb948a522948a522948a522948a522948a52294887da948a522948a522948a522)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a52233ae5224fba522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522 else 0x948a522948a522948a522948a522948a522948a522948862d948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a5221ab2522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522) else (if page < 13 then 0x948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522343e522948a522 else (if page < 14 then 0x948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522 else 0x948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522))) else (if page < 18 then (if page < 16 then 0x948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522 else (if page < 17 then 0x948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522 else 0x948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522)) else (if page < 19 then 0x948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522 else (if page < 20 then 0x948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522948a522 else 0x252204d0126948a522948a522948a522)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then (0x9d02e80f403e01e00ec06401a9b847e6e1199b84466c0b601f00e006e032013005a6c0b603b00f8070037019005a040e2041018f102080c4023c4082031014c101880a4023c4082031016c101880b4023c4082031017c101880bc0230406202f014cbc23f2f088f602f015802fb01780b40572908fe202901380277017809c00f8408202100fc1010807c0230404201f00cc1010807c03b1f08ec7c2331f088c101f808403f7c03e01b00bfc036017007c742331d088dd00e806c01b6c07601f00ddb00f806c017d807c03600bb601f00e806fb00f8074037f00e806c01719088d701b807c02f5c03e017003ee01f00b801eb807c032017dc03e01900bfc032017003df027807c01f3c03e00f003de01f007801e7807c01e00bbc03e00f005cf00f804401f7807c02200f9a02d00e8036680b402200d9a01d0088036d00e804401b3402200d005f402200d005c900c804401348064022009c8044012007,0xaec0a880a720a5c0a4609e2097e094f092108f308c508970869083b080d07df07c907b3078607590743071606e906bb068d065f0631061b060505ef05c1059305670551053b050d04df04b104840456042903fd03e703b9038b035e0330030302d702a9027b024e022001f301c50198016a013c010e00e100b300870059002c0000) else (0x7f02f816c03f7c0b604f00fff030817c03f840be04f00fe102f816c03f840ba04d00ee102e816c03b840ba05b026f90308164033840b204900cf90308164093840b205700cf903081640af840b2057024e10288134023840a204f008f1030814409fc40a204f024e1028813c0934409e04d008f1028813c09b840a204f026d3c23f4e03701780a004f025011801d9e06f027803f3c0be04f007e781bc0be04fcf037814409f9e05f028813f6813408a00dba04d02280368813408a00db604d025802ed813c09a04bd205902481168812408a009b20510248117140aa045002e2813408a005c502a813408b8a0490228017140ca049022e28154092045a084ee82137a084be82129a0847e8211da0846682111a0020008203e01e00e0060020a0030008203e01e00e0060020a0030010004101f00f0070030a0030010004101f00f0070020a0030010004101e00e00600208102080e40630207f02080fff810407e01f8203f017807e080fc06e01f8203f01d807e7611f9d02e807c03c01d80c805401a,0xc170be90bbb0b8d0b5f0b310b030ad50aa70a790a4b0a1d09ef09c1099309650937090908db08ad087f08510823080d07a9077a074b071c06ed06be069006620634060605d805aa057c054e051f04f004c1049204630434041e040803f203dc03c603b0039a0384032002bc025801f4019001610132010400d600a8007a00640000)) else (if page < 3 then (0xa104e826c11bc20d9050826764132095044d0826412e089a104c825c12bae0b704c825ec412208d044d8828412208fb1048823c11b620af048823f3c15e091047e6827412208dad04e824411b920990488226a4132091044c081c40c20418103c8184083020790388106040fe061020c081fc0e20418103f81e40837f0bcdfc2e37f0b0dfc2837f09ddfc25f7f094dfc23f7f08edfc223fc0f605b01dff03d81ac0b7790a0de423f7908cde42230207903b8167c81dc0ae037fe07903b80dff81e40ee057fe07903b819ee2161b88506e211ffe06f033813ff81bc0d604fe206f033813f881bc0d604fe206d02680b7c81c40d2029f20710348127881a40ce049b0853ec2141b084dec211fb08476c21198103081640a30206102f81470817c0b2051fe05f027807ef815c09e01f,0x9700941091208e308b408850856082707f807c9079a076b073c070d06de06af06800651062205f305c40595057f05690553053d0527051104fb04e504cf04b9048b045d04470431041b040503d603a8037a034c031e030802f202dc02ae02800252022401f601c8019a016c01560140012a011400fe00e800b9008a005c002e0000) else (if page < 4 then (0x3841a20cf064f703781a00cf065031811dbc0d0067832818c08e0276f833c11e04fef06f833c09fde0cf063813fbc19e0cb027ee833418a08dd1066831411bda0d106683177419a0cb062ed833c19a0cbe90648314113b20c90628227a41b20c9062f483441920c5d9068832418bd20c90638317641920c7062e8832418e0c5d7067832418faa0cd0628117541920c5022c041820a1020e082c4142041c105c8284083820b90588106020c105f81070417e0a1020e082fc162041c105f82e4083fe0bf05b82bffc17e0bb057ff82fc1760b7bf05d82dc15ffe0c105f82dffc1820bf05de082fc1760afc105f82ec16f7c0bc05d82c815409a01d7d02f81780bb05902a8075f40bc05d82c815409a01d7d82fc17609bff07b82fc16f7c0b805b82c814c09601b7b02e016e0b2053025806dec0be05b82c814c09601b788304162091f105882bc15b620af0568246c415e0ad054f782fc15e08fbf05882bc11fe20e905882a7841820a1048f08304142099e10508264123820a104c8247841820a104ef0828413a091e10508274133820a104e82668413a099048ee827413608d,0xcfa0ccb0c750c1f0bf00bc10b920b630b340b050ad60aa70a780a490a1a09eb09bc098d095e092f090008d108a208730843081407e507b607860757072806f906ca069b066c063d060e05df05b00581052b04d5047f0450042103cb0375031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x1120098083f41c20c18083f41e20e18083f41f20e18083f41f20f18083fc1fa0c18083fc1fa0e18083fc1fa0f18083fc1fa0f9ff07b83bc17ffe0fb07b82fff41ea0ed06ec041fa0f506efe83ec1ba0bdfd07d83b41bbfa0fb07a8377f41f60f5076c041fa0fb076fe83ec1b60bbff07e83ec177fe0fd07d836fe41ee0e906cff83dc1ae0b7f907b835c16ffe0f907b82dffc1f20f706bff83bc19e0aff1077833c15ffe0f1077833ff41da0cd056fe83c41da0adfd07883b419bf20e906482a7c41d20c9054fc83c41d20a9f907883a419301070837c143c20df06c8347841be0dd068f0837c1ba0d9ff06f836c19ffe0e106f833f841be0d7067f0837c1b60cffd06e833413bfa0e106e8277f41c20dd066fe83741b609dfd06e836c19bfa0e106e836fe41b20c904cfc83841b2099e106c8324133f20e106c8327841b20d504cec835c192099f906c835c193c20d906b8267841b20d7064f8834419e091e1068833c123e20e1068833f4419e0c9048f8834419e0c9,0xbb10b9c0b6c0b3c0b0c0adc0aac0a7c0a4c0a1c09ed09be098f095f0930090108d208a308730844081507e607b707880759072a06fb06cc069d066e063f061005e105b205830554052504f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000)))) else (if page < 7 then (if page < 6 then (0x1500a304c00a0031fc0a303f004fe0146078009f8028c0e0013e005181800279c0a3027004ee814603a009db028c06c013ae05180b8027500a3014004e8c13801c009ff028c12007e0087c028c1200780085182400e6010f005182400e0010e005182400c0010ce051824009c010cc0518240098010c80518240090010ba0518240074010ae051824005c010ac0518240058010a80518240050010a304e0240038010a304c0240030010a3048004c0219e0c5060813c08a041e283138a044808207fc0fff607bf903cfb81dfd40ebde06fed036f481a7840c3be05fdd02eed816f640b3ae057d502ae881473409b92049bf01fde80f6e407362031af017d480a68c047420219f00fcd806e640332e0179500ac880463c01f1a00d,0x8d1089508660837080807d907aa077b074c071d06ee06bf06830647061805dc05a00564052804ec04b00474043803fc03c003840355030c02f602e002ca02b502a0028b02760261024c02370222020d01f801e301ce01b901a4018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000) else (0x70032014606002467032014604e0247f02e814607e01d7c02e814607801d5d028c0e603af005d028c0e003ae005d028c0c003ace05d028c09c03acc05d028c09803ac805d028c09003afe05b028c0fc036f805b028c0f0036f005b028c0e0036e005b028c0c0036ce05b028c09c036cc05b028c098036c805b028c090036ba05b028c074036ae05181cc05de00ae05181c005dc00ae051818005d900ae051812005d740ae05180e805d6c0ae05180d805df00ac05181e0059e00ac05181c0059c00ac05181800599c0ac0518138059980ac0518130059900ac0518120059740ac05180e80596c0ac05180d80595c0ac05180b8059f00a805181e0051500a303980a3c01500a303800a3801500a303000a3301500a302600a2e81500a301d00a2d81500a301b00a2b81500a301700a2b01500a301600a3f814609c03f0073e014609c03c00728c13807300e78028c13807000e70028c13806000e67028c13804e00e66028c13804c00e64028c13804800e5d028c13803a00e57028c13802e00e56028c13802c00e54028c13802800e7f028c13007e00c7c028c13007800c5182600e6018f005182600e0018e005182600c0018c80518260090018ba0518260074018b6051826006c018ae051826005c018ac0518260058018,0xebf0e830e470e0b0dcf0da00d640d280cec0cb00c740c380bfc0bc00b840b480b0c0ad00a940a650a2909ed09b10975093908fd08c108850849080d07d107950759071d06e106b20676063a05fe05c20586054a050e04d204960467042b03ef03b30377033b02ff02c30287024b020f01d301a40168012c00f000b40078003c0000)) else (if page < 8 then (0x5b025806ef816c0377c0b604bba05b00dfb02e816ef81740b7dc0ae017be05700bdf02b811ec815c02fdc0b2057b2057023df02c815ea811402bd40aa045ba055022d902a81179816e080f403b0407a02d8203d01df902080e6080e4033040720298203901bf501efa015e402b98057d019f2033ec06e033e806402bb009dc0275009ec01a00b8e017003dc01e007b802400f1404a0058a015002c500680162802400b6007dd86d9d846affe07c028c0fc078fe078028c0fc070f8078028c0f0070f005181cc0e1fc0e005181f80c1f00e005181e00c1c00a30398183c01c00a30380183381460730277803381460700277f033014607e0267c033014607802666028c0e604cf0066028c0e004ce0066028c0c004cce066028c09c04cf0064028c0e0048,0x91f08fe08dd08bc089b087a08590838081707f607d507b40793077207510730070f06ee06da06b90698067706560635061405f305df05cc05b905a60593058005600541052f051d050b04ec04cb04ac048d046c044b042a040903f803e003c8038c0350031402e502a9026d023e020201d30197015b011f00f000b40078003c0000) else (if page < 9 then (0x38a04d024fe83e41ebe60a3eb051f3828f94147f60db04ded832c137f60db065ef836c137f60df06dee836c137f60dd06dee836c197be0dd06dfb835c12fee0d7063ef835c12fee0df06bfb83641afbe0d906bea831412bea0d5062ee835418bb20d5062f903681ac0d40496d835f6c1abae0d5e406a03301900c50427e82f413bfa0bd056fe830417bfa0bd05dfc82e4133f20b9054dc82a4133f20c105ce082e4133820b9054fc82e416f720b704cdc82dc153820b905bfa02f01700b20520253d412b7a095f505cdc8256f4173660a3ab051d3828e941473a09904ad1824e8c11746087a3042fb039f7039fb03781af7819c04fec0b601b,0x7c607a30781076c07570742072d070b06e906c706a506830661063f061d05fb05d905b7059505730551052f050d04eb04c904a7046b04560441042c03e303c1039f037d035b0339031702f502d302b1028f026d024b0229020701be01a90194017f016a01550140012b0116010100df00ca00b500a0008b00770063004200210000) else (0x6d836183580adac0d0e0ce0275a82bf82700396a0afe09800c71637683900c9c08db20da02d6ec36183680b5b60d5e0d402a6b0343833009960012408a043021002400a0030013ab1d041e0070d1065d0640123b51d041e4072eae0f203971419c0c0e2830009dc08db7ac0d13ab8d0fa20cbfa18cbb978c6f970c6b8d8bf78d0bf37e8ba77e0ba3740b536a0b03698affb80c104e82681330007f83841b80cf06682823804501e008003a01a002c001c20c105f02f0160099dc05c827413408cf907903841b40d90497e83c81c20dd06b024a000fd07d03e41b80bbff079037c1a80cf0497f03c01de0ea073033b3813c090047822810d40060020008203e01800823c04f01f008003e01a00b4780b205701f008003e01a8003841820be05e02e015e0918f01780b603e01d808003e016a002fc16208002080e0041c506683263c05e01f008003e01a00b58010006102f01700a00208003f81e80ec06102f01600a003e0105f80fe07a03b01b80bc03ebf02000fe07a03b017807df00c105181e0083d00e2e0a3f805181e008203df807b836416c0a3df06b82e016e0a301b6b028c13c09804bf883841a80d1062828e000e106f03701a80c50518280123c20da06c828c133520a004c8258128091d506282f01700a3,0xeb30e810e4f0e1d0deb0db90d870d550d230cf10c7e0c4c0c1a0be80bc30ba00b7d0b650b4d0b350b1d0b050aed0ad50abd0aa50a8d0a750a5d0a450a2d09f1099a094308ec08b00867081e07d4078b074206f906a2064b05f40590052c04d504b2045b04040387033002d9029d0278023c020001b7017b013200c10085003c0000))))) else (if page < 15 then (if page < 12 then (if page < 11 then (0x38a0b701bfe83841bc0dc06803041415f812408a0430213601700a004c82581296c09001b0043f41f40f106e0334183fe0f2070837c1a8092f2070837c1a80cf0494001fa0fa07a033418a0bce282ec077ea0dc0500274119fa0f5066032018a0848003fc1c20d5068033c18b0007e83d01e20dc056ce817407a01f00ec05401a8003841bc0d50680316000f107703a01c20af048c001e20ee0760340153c5032813680079038810407601f008ce817403e01d80e405401ae046b1e4066032018a095f107203501a20cf0628212c0080030816009e049010007f5813c09804b821b301740a304f027009801bee05f02bc1540a604766027012008d0450213401980a004e024411c08a0440213701780a004e82681199e0be05802bc1540a6a003000e204101f00f0070020bc05802b41540a40465c82c015a0aa04e8246e008003881b809e04d01800b7f41aa0bc05c02c8148099bc04e82681320910466e02f013a0990488233ab1c5c1d40e603881bc05f8209d04d02641197401c00980300063761abfa084041e40c103f01c80e1bb0d8605f027807f901c40da066016808802400a0030012800c00400104078037010007ff419a0ad0518233a81b40cc065822b6817409e04d822bf81f00f7073035b901a80cc06402d01580a80220097202d01580a8022009002800c004bb81c80b405602a004a3607202d01580a8012bb808802400a003001236022009002800c004c6c5f905b00db1b17e415c02ebf45d105600b2fd1744150028cbc63505d00eb811bb41c0060db46af06b03500ac054,0x120611e3118d114e110510d6108d10440ffb0fa40f810f450efc0ea50e5b0e040dba0d630d190cf60c9f0c480c300bf40b9e0b3a0afe0aa80a5f0a1609a6095d091408b00867081e07ba0764071b06d20679063d05fe05e6058d054e04d2046e043203f603ba037e030f02a00256020c01c201780146011400e200b0007e004c0000) else (0x8c016004001900b0023701780a004e8250119fa0db05d828c13a03afe07783a81cc0ce0577f03c01de0ea07302ba000fd07a03b01b80bcfe06002fc1740ae04f70030014209e04c02433815c09e047822810d5c09e048023c114086f006002c415c0a80487402e01520a60520223a01600a90530290111e00c005882b0150090c005882b81580a80487603701a00cd0650232000f907b03d01d00d88003e41ec0f407402e2000f907b03d01b00b8f907b03d01d00d805c7d03781b80db065026a000ff07d03d81dc0defd07d03d01d80dc05e4001fa0fa07a03b01790007e83e81e80dc05e7c03641ac0d40640263801b20d606a03201317804001e40ec06802c7702c015e0aa053023bf81be0da06b033813d0007083781b80d80504001c20dc06c0340141d00d8068032418c088d805c026412c0940446c028013209604a0223601700a004c8258111a00b0050024411c088d0058028012208c0444001e20ee07603401610007883b81d00d00584001f20f4074036017190098048022410c084d805c028013209404460028413c09c04c02438014209e04e0260121c00c005082781380908003fc1ec0ee06f02fa000ff07d03b81bc0be8003fc1f40f606f02fae01600a90530290111f00f007483981c80a8f007483981c80c80547c03a41cc0e406402a2a01300900448218109d80bc05682a814808cec05e02c015a0aa0526602b012008d0450213c01da0ea0720330159b00c104e8264111fa0fa07c83701830007e83e81d80dced610007d03d81dc0de03f47007601f00e8064019fc0f206102800dc03e019,0x124811fe11b5116c112310da109010470ffe0fb50f6c0f230eda0e910e480dff0db60d6c0d220cd80c8f0c460bfc0bb30b690b1f0ad60a8d0a4309fa09b10967091d08d4088b084207f907b00767071d06d30689064005f705ae0565051c04d20488043e03f503ac0363031a02d10288023f01f601ad0171013500f8009f00550000)) else (if page < 13 then (0xf807b83981ac0b6ba04f027013608afe07d83a81b40bada04f027013608ad605b027812e086d404e026012a084f106782bc1460918003fc1fa0f406e02ee000fe07a037017808203e01e00e0060020c004001840bc05c028010407c0300104780bc03e01b808003e01a00cc780fe04f01f008003e01a008d8010006102f013c09202000cce817407f02d80f807603200ec001c20de06803341460a004cd000fe06102080f006e030008c001fe0e106c03501a00a3050460092038010006402c014bc02000f207402b80e002f7804001e40e805f02b80e2000fd07883b81d00cf066c001da0e106c033418a0a08003f41e80ec07082ec13b0007e83d01e20dc06682f2f008003c81d80e805801c58010006102f01600a0020b002000c205e02e01600412803400e00600290120022f007903b01d00d005801c5e010007903a01a00b003888014004001100700300117e04001fc0ec06e02f00fafc08003f81e80dc05e01f4780bc03e00f806802c00e8f017807c02000f805801d1e02f00f804001f00d003ae008003881b80d80680285c010007103701a00a0030b802000e206e03601400611e01f008003e01a00b003a5c06e01f00c005e02a0074400a0030010004401c0088800c004001100700300110007e83c41dc0cf06682c220050018008002200e0064600b003801000640280088c016007002000c80580291801c008003201600a00223803c01000740340140064700b803c0100074034014ed06683141600a0048823adc15e0a905202441110007c83d81e80c905c4001fa0f406e033415b700a004e826412c0888003f41f40f406e02ef701780a004e8268129b80bc04e826812808cfe06002fc16c0ae04f6002fc1740b6057027bf817e0ba05b02b813dec0de06c035c18c0968003841bc0dc0680282000e106f03701b00d0,0x14f814bc14801444140813cc13901354130a12801203119f113b10d71073100f0fab0f470ef00e990e420deb0d940d3d0ce60c8f0c380be10b8a0b330adc0a850a2e09d70980092908d2087b082407cd0776071f06c80671061a05c3056c051504be0467041003ba0371032702dd0294024a020101b8016f012600dd0094004a0000) else (if page < 14 then (0x7e83c41c20de06e02801235c0ac0518240082031f806402e01520a30445f805c028c11007903881a7f81fa0fa07c03d01c00dc06002f2000fd07a03841b60bbe806ed051eec009ec82841360970437f03e01ee0e606cfa030414609d04cd80049022810c08403081780b805802480f804001f00e8058024011002580049022810c084027807c02400f00247007802000e806803200cd600ce057013805dc509d01e807c03c01d80dc0357804001e40ec05502280e2000fd07083781b00cf066c001e20ec068033c1600af8003c81c20de06a03401920a004e824a3c03e01b807c034019008803b8417809d04d02501197c0b805b828c12c036ff07e83c41dc0e806802b63005801b808003e01900a504076030016808003a00b8003841bc0d006483041331c02e00f003e01d00c80323804d01e008003a01a00a47809e04101b807c034019880124060020008803801937023009802c00e004001e7604a015006801c00c005cec0f405e02e016c09401a8c811804c016007002000f1d03d01780b805b025006a2207a02f01700b604a00d47c0f405e02e016c09401a8f811804c016007002000f1c02e00ec04001f00e8053f81f00be05c02dc1460368003e41e80d806482a7fc1e20e106a833c18bfa0f907883601920958c016003e019008801e000f10770324152091ba457f05b027006c01cfd07a03c41c20cd05dfe83e41d00e10648306000fd07d035418a0bb8c016008201d00c80238419a0bc04e8268123fe0fd07a03841b60bce106482e0132096048dd80f0077033015806d1a02d00e803801b00579037c1ba0d404bf602f015a0a30465d007002400c0010df04f027013608afd06a828013a09ab604f026012e086fe07b83981ac0b6fe07c03dc1cc0b6,0x141713c11378132f12d61266121c11f711df11a31167112b10430fc30f6c0f2d0ec90e720e1b0dc40d460ce20c990c500bfa0ba30b4c0af50a9e0a4709f00999094208eb0894083d07e6078f073806e1068a063405ea05a10558050e04c40478042f03e6039c0352030902c00277022d01e301a7016b012c00f000b40078003c0000) else (0x70235783800be05a02a007eb81500a30480104063c08d5e07902d01640331e02f00f807602000f807402df00f005b82c01520a3fe07c0380146081020d602a014609002080c78014609e0480104043c00a304f0270082021f006002000e806802801100700300110007f03d01d80bc03e00f806802c00efd07083781b00d00507f03c01c00a30408106fc08003f81cc0bc03ed5c0fd051807402200da304f0270120041010fc03c014608103f8107f41e20e106c0274123e20bb056828c1199c0ae05181fc0e206ff9051806402200a004fe83e41ec0e106c02e28c13801c0050018009fa0f907403841b00b8b000a300c804802200a004f882e01600a90518260121e00c005702a0146031f807802e01600a9051eae0e281977601680ac054c6c0b605700d805d60413801cb0209800c6ae0660132fc02b00597e0150028d5c0ce0276c206a01532e02e80758d016c036c680ae01768606401224812008a043021002401000500180095fc13809800e00638b03901c006403075638b828c0fe06f017fe833415a0a3048df8054028c120019004d8005182400218d019e0be0518104062029aa808a043021381828f57835014607f02f815003ff20da06c828c133fa0f905d82e0146094c0040016008203c01b807c0320148003f41e80db05d82776414609e04b8257d01780b70518274133c08d5e05a02b01536414609e04c025f811b0c1aa05a02b7083681b20c9051f02357835c0b4054,0x10c7106e10250fd90f750f2c0ee30e9a0e510e080d8d0d100cc70c7e0c340be80b9f0b560b0d0ad10a880a3f09f609ad0964090b08b5086c082307fe07cc078d07680743071e06f906d406af068a06650640061b05f60579053a04fb04af0473042703f5039c036a035202f902bd0274020401ba017e013500f600ba007b003f0000)))) else (if page < 18 then (if page < 16 then (0xeac71707503980e206f027ee03301780ac05002741280900426e02f014009d04c82338419a0bc04e8250123fe0fd07c83d81920b88c01840aa03801000640111801c00800320160088017811abc0fe05c02b015009e04d01d808003a0148e00ec05a02000e8064017b80bc04e8268128091a0038018008003201600a004401c008bb05782b414809104663405702a006e027c6c5d105702a006e027c680ae05600ec057b68d5e0e106c82640ac054cd05e02c015a0aa0526b032e8714098048d5c1c50260123e41920b005482901336008f044017009e04c825010006102780f806002000f80479f1bb7b01760b005682a8153f20f1070833c15e0a98e018409a03c010007402800c8003081780b005001c008003201600a7c83c81b40d904c824a2004f02480c0040019008803b811abc027c08d5e07388014009e03001480800220078f017809e03e010007c02c011bf02000fe07302780fb801980c80518183a01c5414607f037813fb81820af05182380830007c83841bc0dc0680267ab1c5cb0012e05181fc09e03e01800bc0520120070013fc1f20f107703401920b08f016c09e03e01d808003e00ee106f03701b00d004e8267e41e20b0054828f76047814605e02a00f804001f00e804801c004f1051826011004101cf882e01520a30447882b414609d0467883241520a304cd182400ca010eac71705181c40de04fe820fe05181fb841bc0dc0678324140099a80518130090028d5e118051816807002000c8050011fe0f905f02dc147e00ae0518104062011f405e02e014609c04c710147f00f0070028c102041f005602a0146041018f0235781e40c205a02cf0028c13c0980208087fc1fa0f906c02de3c06102d80f807602000f803ba083e0146078,0x141813bf134f130612bd1274121d11c6112c10d5108c10100fc70f880f3c0efd0ea40e5b0e1c0dea0da10ce20cca0c810c380bd40b570b0e0aaa0a850a6009fc0998094e091208c6087d08260772071c06b806620626058c0543050704cb048f0460041403e2038c035002dd02a10258020f01f901b00167011b00d2009600320000) else (if page < 17 then (0x11802c00dc04001f00c80523c05e02080dc03e0190077e833414009d04d0246aa83f815809203f00b2fd169c1e00a803800a3c01800ac054028c063c08d5e06102f815003f5c0ac054028c0820318c01840aa03700f8067e01e00c105682a4147f20b0054828c1300908c016008201d00c805be41920a9053026412d1802c00dc03e01d00ce4831418209d04c825be41920a905302901111c02e010403a01a00cf4107802400e0010ba4098048006002174813809800e0062aa83f815c07e01755507f02a00fc028b000a300d803400df20d505e028c133600a90518264123fa0f105682a4147fa0f105802b4147ec0be05b828c12dd00c105682a414dfa0fa078838419bfa0d504e82681237401c009c0300072b814602e002d7028c0aa02ef806a828c0f1b20d705c02dc147c20d4068833c147c20d4068828c123f00a303c01565c0ae03901b80c803e01b80c005e02d0090038009b408003f81d80bc05c02d813c09a03e01d806b0010007f03b01b80bc04101f00f0070030b604001fc0ec06e02f00f8070037019005b0010007103701b00a004101f00f0070030c004001840bc05c028010407c03c00cdb01780b003e01b809804001f00c803b881700a004d02500b404001d00d7003601800bd04f02701320960104001fe0fa077035019e0be05b824bc81be0d405c028013609904a4b807c03b01800bc04c011005c780ae04f01f008003e0190075f80fe07903881b80bc03e01bc780bc03e01d808003e01d0074b80dc03701800bc05201f0074780bc03b010007c02c00e88014005a02000880380110007083781b00cd06282836c17c0bc05d82c815403ace03701a40bc050027812408a030010004401d28038812407003001680a40333c09204501c00c005a02901000740320119802c013c082037010007c03401900a780300100071037014009a04101f00e006002d,0x1579152214cb1482143613ea13a11355130c12c21279123011e6119d1153110a10c1107710380ff90fba0f7b0f3c0efd0ec10e850e490e0d0dd10d950d590d1d0cde0caf0c800c510c150bd90b9d0b6e0ac90a3209a8091e08940817079a072b06bb064a05e70583051f04bb045703f3039c034502ee02980201019d011400970000) else (0x8e017004001d00d003358197438a0558003841b80d80648280123ea0d806482801320918003f41d80e4066032018a0bc0424001fa0e106f0324182092048f14180051007c001fa0fa076038419b1803c815406e02000f8067e01d80dc06002f01680a401c008e7e0fe078033815c06f03200bf2e02e815c0ac015f17357853819c0a303701780a004f024803bc019c0ae05181bc0c802fae054028c0dc06502080dc01d9c0a30270130091ab838a005d6065d0e283573c17c0b0057828ec015c09e04101f008003e01d00c803bfc1fa0f9070836c13b8009002c013c09204101f00c0040019008803b380dc05e02c814009e04902280c004001100758004902400e206e02680dc06002f014808003e0120088030009d58dda17005182000e206c030813c08a030e407002d80d4066032018006dfc0ba05701f80e206f03200eae008003881940a004501858010006102f015408a020c680b605702a004fbb00fe05f02a007f7601840be05400fdd02000f404101f00ec06002000f80740196c07603700f807003701800bc04c01f00c8046000fe07083601aa0c5050027ac0024812002f00f804801e0048003e41e80f006c032018a0b80544001f20f007203301900c505c02a0109c08d5e16004001840bc0500268080033780b803e01e008003e01d00d00380198007f038819c0bc05002080f8060020a082000e206e030817809a0450180082b815007f03c81c407c03701780a401de40a004901b80c004001f00c804401d6002380a3016808003a012006801ac00248114086042006c01e0090025e025008003c81d80d0030014809b000f2071037014008203e01e00a67009e04d02080dc03e01d00d0066f016007c02000f806402c00e0044780fe06102080dc03e01900760010407c03000e806402c0088e00f003e01d00a00440173a03f81ac07c03b016806a6c0b602080ec06e02600b5d22aa83c01380920380072aa83c81e00e004901c00c1ac0aaa0fe06702480fc04eaaa0fe06402480fc0480114700b803b010007c03a00ce284d80ec04101d80dc02d7804001fc0f207402c00de3805c02080ec03e01d00cc780c204f01f007c02c011,0x18bc1872184017e917a0172f16cb169b165115fa158c152614e7145a140413a113651340130e12d21256120d117610df10110f840f210ebe0e670e100dd10d920d530cc90c320bce0b680af70a7909f9097d0900088208050789071606a3063205c2055204e3047f041c03c5036e031702be0265020c01b3015c010500ae00570000))) else (if page < 19 then (0x2c004b814606e02780f806002f01480480140049703e014607802780f806002f014ff83e41e20cf05b82a014606e01f00f006403001780b405000ecba0a3037813c05f980b0054828c13004101cf803201600a90518223c01580a30480104063e00ac051826008203100c7d030417c0bb05180ebd01820a304f0240082021d5c1c5028813c023820af051828411c041d0064828c14009c04c824411d0007f83841a80cf06082f815e0a3020e5c08f03e81820a302f00f804001f00e805b8014607102880472e828c0d4066fa060828c13c09c04d0104074021fa06082ec14609a01d5d02bf8278130041010eae0e285c010007103701b009e030d50518130091bb0d8611e051815009e03e010007c03a0120070012000f9070835019e0a30500182c004b814606e02780f806002f0150048009d0014606f02780bf5707141abfc0f805f02e014607e01b50018004101f00f006e0300105f807602a811804101880475707140c2051027f1426c05f02b81040760378c01840920290100074033ac0cba1c506603228013606002d808203701800bc05202000b4001840bc05002680b403a0198003c81d00e204902080f807803000f8066000e204d02080f0070030014808003e01d00c804401d748130090020808403fc5040818009a04101f00f0076037010007c03a0190095e02e00f807803b010007c03a00e0065b020008203e01e00e006e032018009803e0198003841bc0dc0648314141ab838a0558003f81e40ec07403701a00bc03e01bcd816c07601f00dc04c016d6065d0e2819758197438a071028813ff41e20bc05682a8148091d6065d0e2814409e0119701c409e03701800bc05201fd6065d0e2801758197438a05e01f00ec06e01f00e8066fc032418a0b8058028c1300920480210013be0b6057010407f8d816c0ae02080fc03fa20cd06282f01600ad05268832418a0b805802a41498d015c0ac02080c72418a0b805802a414c0a4c004001fc0ec06e02f010407c03c01c0082220ce03701780a004f026811407802000e805001c00c8801c40a0029010006402200ed6065d0e281840a204f,0x183a17a0172f1664162515cf1586153d14e7149e1448140913c0135d12df1252121611e41174112b10df106c103d0f960f320ea50e660e410deb0d870d2e0cef0c980c410c020b770b140a8a09d9098d08db085f07c80771074c06cf0678064605fa05a4055804f404c2044203b50379032d02d70281024201ec016200b0004c0000) else (if page < 20 then (0x35796a01a80c105181b80c805e01f00ec06002f00f8060022004c1056028c13a09a04c82428007f038810407c03c01c0080023820b805682a4147e20c1056828f57960025c0a3037019007c03b01800bc02400e0026082fc14609001b00bc03e019cba58008c044014603000f806402200e0057563a097e01820a304c024006202fcba5f808803041600a302f00f806002f014807c032012008d8008c028c07002000f806402800a0040013f0147820be05d828c13c09cff06782bc1520a3048fc82f81700b70518278130036fe07c03581820b70518262000e106a833c18a0a0027ec835c1820b7051ff03c01980ae056028c10007e02780f806e00eff06082f816e0a304f026006d0007083781a80d0067830414609df005182400a204fc6811807f830414605801c008003e01900a4001fe0f907a03c01c00d406402e01500a304c7f83c419e0cc064028c0c17005702a014609004001c40dc06c027f803201820a303c81a4090010e046af02f815009e01fae03f81c80dc06402480dc05e02d014804801c004f1054828c132091c1054828c132091f0057028c0de04f8003841a80d0067828c132091ae05181fc0de04fe280a3e2a0fe078028c0de04fff06082ec14609a01d4780c204f01f008003e01a00766831418209d04d02672e83c01b60c805181600a004f01800a404001100763405702a0082031fa05e02ec14609aae051813c03e00fbf20c0057028c08203c01800b405202000fe002b81580a8051827813004101e00b0041f20f1054828c1238d01820af051807c032017c1056028c13c09002080e80637c0b0054028c13c09002080c77c17409e04d822ab81500a304c0104062018cba0db051815a000f107703b01920c50584001c20de06a03401820a30500267761b0cb0011e051815009e03e010007c03201200700123c03e010007c02600ebf00b00518244082039bf0140078828c12208002080f80780300104001e20ee06a03401600a3050024411d7441e20b0051810407360014601f009004401e004c105b82b814609e02080fee815c0a304f010407f7c0b0057828c13c090,0x182a175c170616951659162a1583152014931420135f12d212bd1274122b11c81172111b10df10480fe50f740f380eab0e130dbd0d3f0cdc0c900bec0bb00b740b380ad40a980a800a3409eb0987093e08970858081c07e0075306c9068d063405d1056e053204dc04aa045303e2032e02e40298020b018d014100e8009200490000) else (0xc105f828c120036017807f041700ae0518240082031d5e11e08803501820a304c81780a803e01d80c003e0180088038009abc23c0a304e01780a803e01d808003e00e0026ed08f04401a80c1051827413205e01f00c003e018008803b2e974425c0c105c028c0dc03e01d80c005e00e,0x37c032602d001f5015b009a0000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1286 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<9400 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank) i else 0x2800000080001000000000000000000000040800080000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<9401 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<9401 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<9401 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<9401 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<9401 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<9401 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<9401 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<9401 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<9401 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<9401 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<9401 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<9401 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<9401 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<9401 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<9401 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<9401 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<9401 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<9401 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<9401 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<9401 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 6, refAt (1280+i.val)<9401 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1286) : refAt i<9401 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<9401, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1286) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<9401, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1286
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4fb01d8c1cec0763084b01d8c14f40763016701d8c1c7c0763007101d8c0e6c076304e50275405ce0f1e01738270805ce01f2017382db805ce09c601738147805ce13d201738207805ce081a01738205805ce0822017382bd805ce0e3201738089805ce029e017381d8805ce11e6017384d5805ce002a01738067805ce0c9a0173824e805ce055601738157805ce091a01738269805ce0e6601738267805ce087a01738265805ce099201738263805ce0dce0173838f805ce11be01738295805ce0de6017383c0805ce069e01738077805ce0f1201738146805ce09f201738156805ce07ee01738255805ce0cf20173831f805ce0512017380c1805ce0a6601738209805ce0f3a017382dd805ce02e604a580df8236a091b07190246c1554091b078f0246c135c091b04db0246c14ac091b06f30246c1e04091b00eb0246c181c091b00f103ee40ec6029e03b1808980ec601f203b182db80ec60e3203b182aa80ec60f1e03b184da80ec60c7603b1814680ec6062203b1829580ec60de603b183c080ec6069e03b1848080ec60c0e03b181fc81272069f09e901a7c106c069f041901a7c134c069f073301a7c10f4069f09ad01a7c06c4069f02c101a7c0964069f079d01a7c18fc069f049701a7c26f4069f013101a7c06ec0e610311814680c460f1e0311816380c4602260311846380c46029e031184f480c4605260311826d80c460e8e031184a180c4609ae0311832680c46093a0311839980c4607da031181fc80c46087a031184d680c460e8a0311816080c4604b20311837980c460f3a031183df80c460c7e0311809180c46024a05188061c1e3c018704e10061c03e4018700530061c27a4018702c70061c103c0187040d0061c102c018704110061c15ec018707190061c0214018703d70061c0c440187009b0061c0284018700a90061c044c0187013d0061c053c018708c70061c0d3c018703d50061c16dc018704a50061c26d4018708110061c2054018707830061c12340187028d0061c00d4018706070061c134c018704cf0061c132c0187073b0061c1324018704410061c131c018704fb0061c186c018707090061c237c018709430061c13b40187064d0061c1274018700210061c0ec4018700eb0061c0abc018704f90061c1f6c018704130061c030c101f07ed0407c190c0e3d061b82678186e0996061b82648186e081e061b82068186e0816061b82088186e0af6061b80128186e0056061b832d8186e09f2061b83988186e0576070a8303c1c640c0f05550303c1e3c0c0f04d70303c24040c0f04db0303c1e240c9904a583c78129609c204a5807c812960b6e04a5816381296118e04a5827181296082204a5820781296081a04a582058129611e604a584d581296019e04a5832681296093a04a582528181e09b60607846f8181e09ae060783738181e09a6060782638181e099e06078265813220b6f03bb02dbc0ef4093d04a580758129601ce04a5838c812960aaa04a5826f812960f1e04a5820d81296082e04a58295812960f1204a5837981296007204a58252816de01e205b781fb816de051205b784aa816de0fba05b78370816de0c7e05b78280816de09a605b78398816de0f3a05b78129816de038201a28246c044c091b00a10246c03e4091b07190246c1554091b078f0246c26d4091b08110246c2644091b08150246c1e0c091b028d0246c00d4091b048d02dbc134c0b6f04d702dbc24040b6f04db02dbc1e240c99048d807c812360f1e048d8163812360226048d846381236027a048d84f481236081e048d8206812360816048d8208812360af6048d838c81236099e048d8265812360992048d827d812360886048d8246816de0e1205b78012816de005605b7832d816de09f205b78398816de0576070a8246c27a4091b04430246c131c091b01130246c026c091b00f90246c103c091b040d0246c102c091b04110246c15ec091b078f0246c237c091b09430246c13b4091b049d0246c0084091b03b10246c0abc091b04f90246c203c091b04130246c1fb40e3d034f807c80d3e0f1e034f816380d3e118e034f820880d3e081e034f820680d3e0816034f817d80d3e0f02034f837980d3e0a56034f826d80d3e11be034f84a180d3e09ae034f832680d3e09a6034f826780d3e0996034f826480d3e098e034f837380d3e1022034f83c180d3e07da07448188c0f5c062300850188c014c062302b30188c27a4062305370188c148c062304ad0188c024c062303690188c0a64062303d30188c0f440623031101a7c0cf4069f048d01a7c213c069f084d01a7c0b9c069f006901a7414de02be053781ea8024a091b078d0246c1ddc091b029902564072613d201c9820d80726082a01c9823e807260f0a01c983868109a031b01c900c6c106c031b041500c6c27a4031b043f00c6c10cc031b053700c6c103c031b040d00c6c20d4031b018d0246c26fc0bdd018d80e480636038a018d820d80636082a018d84f480636087e018d8219806360a6e018d80c6812360f1e048d81648123608f6048d823a812360822048d820581236106a048d84ca812360b6e048d82b98123602ca048d830381236088a048d82468186e0c360a1182268284608d608f08507c1e3c141f07190507c1044141f040f0507c1034141f040b0507c0bdc141f05030507c13b4141f052b046f428360f1e0a0d816482836058e0a0d838c8283608220a0d820782836081a0a0d8205828360c720a0d84c88283609da0a0d846f82836016a087281dcc0ee4141b09910506c012c0c3d0297838c80a5e0aaa0297826e80a5e09b20297826a80a5e09a2029783c780a5e05920297816380a5e08220297820780a5e081a0297820580a5e0a0e0297817680a5e066a0297826480a5e016602978263813b200c702970031c27a400c707190031c155400c704dd0031c136400c704d50031c134400c7040f0031c103400c7040b0031c104400c7057b0031c131400c704190031c105400c700670031c018c141b08710506c247c10ed) (ReplayFast.packedGroup 3 0x4a5807c812960b6e04a584f481296081e04a5820681296081604a58208812960af604a5820d81296083204a58269812960e6604a5826781296087a04a5826581296099204a5826381296076204a58379812960a5604a5846f81296125204a584a581296128604a58373812960e6a04a584da812960c7604a583d581296051a04a5827d81296036204a582fd8129609e604a581fc81296006e04a581ff81296093a04a5827681296022a04a5801381296076a04a583988129601a204a580dd81296129a072e81d8c132c076304c901d8c131c0763029901d8c27a40763040f01d8c10340763040b01d8c10440763057b01d8c11ec0763041901d8c10540763078101d8c14dc076303db01d8c0f640763))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x57b0068c106c01a304190068c131c01a304fb0068c1b9c01a305fb0068c26d401a3063b0068c13d401a3028d0068c0fe401a300370068c0ffc01a309ad0068c06c401a3049d0068c13b401a302590068c045401a300270068c0ed401a3079d0068c143401a300d10299c06ec137904a5802981296018604a580b981296095a04a583c78129609c2) (ReplayFast.packedGroup 1 0x1a307190068c155401a304dd0068c136401a304cf0068c141401a300f90068c16dc01a309e90068c135401a3040f0068c103401a3040b0068c104401a3))))
def a0 : List (Nat × Nat) := [(49,0x2f01500a3048810406202f), (97,0x7c0300146080030810407601f), (104,0x74136c97e4b5011e05e028c100061028013c07c03a010007c038004), (185,0x50423c0f8060028c10006101f00e804001f), (198,0x3841820bf05d02b814609e04c8244082036), (228,0x7f83e41780b805b828c13c097), (331,0x1980a805180a0014006), (392,0x6ae0a0828c10006102f013c07c03a010006c02e012), (423,0x1d04cb817e051826810007902f013c07c03a), (472,0x3a097e02800f806002f014606102080f8062020), (476,0x3e01e008003e01d00d004c01c00c), (582,0x19742c00f805182000c205e02e816409e020), (594,0xcb811e07c0300146080030810407c01f), (667,0xa003000f206102080f8078020), (731,0x23c05e01f008003e013), (771,0xcba16005182000f206102f016809e020), (781,0x18d02f00bc051827410007902b80e003e017), (1286,0x160023c0a303080f804001f00d0038014006), (1287,0xb000e00518180014006)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x63f009fc04bc027f012d009fc1c24027f013f04af40ed613d203b5833180ed602fa06dc819fc27a4067f078f019fc0b24067f092b019fc08740e05023d84f4808f60532023d8425808f60ee6023d811e816c202e704d300b9c135c02e704db00b9c14ac02e706f300b9c034402e7079d00b9c030c02e7078100b9c0f5402e7047b00b9c1c6402e707c500b9c139402e7009100b9c140c02e7078f00b9c138402e7055500b9c23f402e709c900b9c1f1c02e7091900b9c237402e704e300b9c0a3c02e709e900b9c26ec02e704dd00b9c136402e704d500b9c134402e704cd00b9c103c02e7040d00b9c102c02e7041100b9c15ec02e7047700b9c106402e7041500b9c12b402e704a300b9c024c02e703c500b9c0f6c02e703d900b9c05cc067f01bb019fc1a04067f033f01dac212c076b07df01dac13ac076b09b901dac24f4076b007101dac01bc076b03b101dac0b44076b074101dac0c54076b06a301dac213c076b06e701dac205c076b085901dac051c10f903b183c780ec60ada03b1823d80ec6082203b182b880ec6106e03b184f480ec6081a03b1811280ec60bf603b1822680ec60e0603b180eb80ec60f5e03b1834281812067f04d7019fc136c067f052b019fc1bcc067f079d019fc0f54067f0719019fc1e3c067f04e1019fc1554067f08fd019fc2724067f04e3019fc27a4067f09bb019fc1374067f04d9019fc1354067f04d1019fc103c067f040d019fc102c067f0411019fc15ec067f0341019fc1424067f0317019fc04c4067f04c9019fc0894067f019b019fc26e4067f0875019fc25cc067f082b019fc213c067f0023027c4066e08f6019b83c78066e0e32019b82aa8066e11ba019b82088066e0ae2019b841b8066e13d2019b81648066e0492019b813d8066e0c52019b82d88066e0c02019b80f1824f202e7047b00b9c1e3c02e704e300b9c104402e7057100b9c27a402e702c900b9c182c02e700eb00b9c212c02e7027b00b9c0c5c02e706fd00b9c089402e701890243403ae0eee074a8068c1e3c01a3056d0068c030c01a304d30068c135c01a304db0068c14ac01a306f30068c1e0401a303d50068c11ec01a307190068c1f1401a304e50068c024401a305030068c138401a305550068c23f401a309c90068c138c01a309e90068c106c01a304190068c096401a301af0068c06b401a301bf0068c0a3401a309ab0068c18e401a300a10068c12b401a304a30068c024c01a303db0068c0f6401a300d10075c13ac01d707930075c1d2c01d700670075c1d2401d7033f0075c0c6401d7053b016b4034613d200d1813980346109600d1842280346139e00d18123803460dfa00d18352821c2018704d30061c135c018704db0061c14ac018706f30061c27a4018707190061c1554018704dd0061c13640187041b0061c10640187029f0061c02140187008b0061c14140187079d0061c10f40187025900d7402460f1e009182708024613d20091838c802460aaa0091826e8024609b20091820d802460832009180298024601f2009180618024601a20091814f8024601120091804380246011600918048803ae09a600eb8282803ae09ae00eb821e803ae035e00eb826d803ae04b200eb8295803ae0f3a06f28048c1e3c012304e30048c1384012309e90048c103c0123040d0048c102c012304110048c15ec0123041b0048c1064012304cf0048c1cbc012307310048c132c012308db0048c1324012302990048c05cc012301130048c042c012300eb0048c10f4012301af0048c0964012306af0048c0e840123029b0048c10b40123042b0048c0244033704f900cdc0f2c033703d900cdc03bc0337062500cdc1cec0337019d0390405ce099e01738265805ce099201738398805ce13d201738207805ce081a01738205805ce0822017382bd805ce0f1e0173820d805ce08320173808a805ce0e660173821e805ce035e0173812c805ce0d5e017383ce805ce074201738216805ce0de60173827c805ce0a5601738077805ce1286064c8075c0a6401d7078f0075c138401d707190075c155401d7047b0075c11e401d704770075c11d401d707330075c0ddc01d703790075c135c01d709230075c240401d701150075c139401d703d50075c136c01d7012b0075c024401d7052b0075c0f6401d706f30075c13dc01d7073b0075c067c01d7019b0075c13ac01d707390075c1ffc01d7011b031a40346018600d183c78034609c200d1807c8034600a600d184f480346058e00d1820780346081a00d1820580346082200d182bd8034601a200eb8050803ae021e00eb8256803ae118e00eb808a803ae09a600eb8399803ae099e00eb821e803ae099600eb81d8803ae099200eb8379803ae0a5600eb84a5803ae128600eb839a803ae093a00eb8075805ce01ea01738078805ce09f6017382fd813ca01d7078f0075c138401d700f90075c034401d7010f0075c014c01d700a10075c12b401d701150075c134c01d704cf0075c27a401d700c30075c1ccc01d7043d0075c0ec401d706f30075c14ac01d709430075c193401d702990075c138c01d704190075c105401d7073d0075c1f6c01d707df0075c03ac02e7090b00b9c124402e708db00b9c06ec02e705230398404560e32011582aa804560f1e01158480804560c9a011582468127201a300c30068c014c01a3078f0068c138c01a304e10068c27a401a307190068c155401a304dd0068c136401a304d50068c134401a304cd0068c11ec01a304190068c105401a301730068c12b401a302990068c129401a304d70068c237401a309190068c23f401a309010068c136c01a304f10068c14ac01a307c50068c1bcc01a304e50068c1e0401a305370068c0a7401a303db0068c0f6401a303b10068c133c01a305050068c0344022b04c9008ac1424022b084b008ac14f4022b04eb008ac01c4022b0067008ac01bc022b050b008ac141c022b08db008ac06ec022b0749008ac06fc022b050d008ac10dc022b079d008ac1604022b0859008ac059c10b5) (ReplayFast.packedGroup 3 0x48d800e812360032048d8373812360e56048d8263812360ce6048d84f2812360992048d8275812360a0e048d80678228207ff071901ffc272407ff09e901ffc204407ff07b101ffc1c2407ff04f501ffc196c07ff02bb034b405ce0246013e8068c030c01a304d30068c135c01a304db0068c14ac01a306f30068c1e0401a307190068c1e3c01a304e10068c155401a308fd0068c272401a304e30068c106c01a304190068c105c01a3056d0068c034402e7079d00b9c048c02e7013f00b9c053c02e7014700b9c12b402e7017301ffc0a6407ff01b101ffc150407ff028d01ffc26ac0c710123809180ffe024a095e809fc135c027f04db009fc1c64027f0555009fc1e3c027f08fd009fc1904027f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd18281803460f1e00d18270803460aaa00d1847e80346139200d183e38034611ba00d1827880346123200d182718034609ba00d1826c8034609aa00d1826880346082200d1820780346081a00d182058034601a2048d82828123607ae048d8049812360142048d809e81236029e048d80b9812360f3a048d81ff8123611e6048d84d581236002a) (ReplayFast.packedGroup 1 0x346018600d182698034609ae00d1826d803460a5600d18379803460f0200d181ea8034608f600d1838c803460f8a00d18272803460122))))
def a1 : List (Nat × Nat) := [(72,0x3e01800a3040018408201f), (97,0x635051810407e01f), (104,0x63507c03001780a3040010404001f), (117,0x7c03c01800b705802b8146031), (138,0x65d0b003e0146080030817809e020), (145,0x65d05181fc0de04f), (159,0x65d0bf028c10007f03c81b80bc03e), (185,0x65d0bf028c10007f03c817809e03e), (205,0x32e83c41c20dc06782c015e0a3), (286,0x10007883b81a00c90518240082031), (415,0x4001c20de06c83241460a0), (472,0x1ec0e106a033c1920bb05b028c13c09d), (474,0x8003841bc0d00678334146099), (511,0xdb26af0bc04781fe0e105e028c10007902a013c07c03b01c008003e00e)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3af820b80ebe013e03af804e80ebe027a03af836f80ebe0c8a03af815e80ebe056a03af80bc80ebe09f203af847780ebe0f2e03af831180ebe0e6203af814480ebe008603af80d280ebe034603af842f80ebe083a03af820f80ebe084203af821580ebe037a03af827d80ebe0d2e03af839080ebe0a3a03af811281fb202f3083700bcc27a402f3078f00bcc0b2402f3047b00bcc11d402f3041100bcc102c02f303b500bcc111402f3021700bcc1da402f3060100bcc12dc02f301d700bcc181402f3017902df40b9e0a5602e7849481d1205c307810170c20cc05c306f303a24028e01a200a382678028e099600a382648028e098e00a380488028e0f1e00a382718028e09c200a384f48028e059200a382078028e081a00a382058028e082200a382bd8028e08ea00a3805180b86072e02e1824880b86107602e1817d80b860f0202e1841980b8604e602e1811680b86106e02e1839a80b860de602e1829580b8611be02e1837380b8605c202e7827c80b9e137e02e781da80b9e05ce03af822280ebe042e03af83b480ebe0c0203af80c380ebe055e03af810e80ebe065203af827980ebe0ec603af8019822c205c3040d0170c103c05c304110170c102c05c3078f0170c138405c3052b0170c237c05c306e70170c0f4c05c309930170c0284012500a382678028e099600a382648028e13d200a382078028e081a00a382058028e082200a382bd8028e0e3600a3823d8028e083200a3820a8028e07aa00a382528028e014602e1825680b86012602e1814c80b86053a02e181ed80b8607b202e1827d80b860e7602e1829980b86109602e1829e80b86111e02e180b380b8600e202e08051c1e3c014700a301d7c24a4075f094b01d7c1cd4075f08df01d7c1294075f03d501d7c133c075f04cb01d7c1324075f04c701d7c1384075f09e901d7c103c075f040d01d7c102c075f041101d7c15ec075f00a101d7c04f4075f05b701d7c1b9c075f063901d7c18ec075f028d01d7c0ebc07ff095301ffc13ec07ff044301ffc186c07ff074501ffc00e407ff073301ffc0964135903af820680ebe081e03af820880ebe081603af826780ebe099603af826480ebe098e03af83c780ebe014603af846f80ebe09c203af837380ebe125203af84a580ebe0e6a03af825280ebe0af603af838c80ebe0de603af828180ebe0cb603af82c0813ea014704a50051c0f54014704cf0051c132c014704c90051c131c0147078f0051c138c014704e10051c0b1c014707190051c11ec014704190051c105c014704110051c103c0147040d0051c102c0147052b0051c1f14014707c70051c1bcc014705030051c1394014703ff0051c0a0c014709ab0051c0054014706e70051c092c0147071f0051c0ea4014703af0051c171c014705490051c19cc014709e50051c0a64014704a30051c13ac014707390051c028c0c93011b032440ffe0a5603ff837980ffe0e3203ff83e380ffe074603ff81ea80ffe099e03ff826580ffe099203ff83c780ffe09c203ff84f480ffe059203ff816380ffe081e03ff820680ffe081603ff820880ffe0af603ff832d80ffe09f603ff822180ffe0a6603ff82c080ffe014203ff809e80ffe029e03ff805780ffe016603ff805a80ffe0c7203ff84aa80ffe09e203ff814680ffe07fe034e832dc0f540cb7078f032dc13840cb703db032dc024c0cb700a1032dc053c0cb70639032dc20540cb7028d01a7416060f1e0581827181606045a058184f48160604e6058181ea81606099e05818265816060992058182638160609c20581820781606081a05818205816060822058182bd816060e320581822181606044a058182998160601420581809e81606029e0581831c816060c7605818146816060c36058181a7816060f620581801a816060e0a0581827681606106e05818010816060c06058180c3813e20a6709e90299c08940a6704430299c1e3c0a6704e30299c08b40a6702730299c0b240a67047b0299c106c0a6704190299c10540a6704110299c102c0a6704ad0299c024c0a6702990299c0f5c0a6703d90299c1ccc0a67073b0299c09640a6706710299c1f7c0a67053d0299c1a740a6701ad0299c15a40a6708370299c05fc0db104a581ea81296099e04a5826581296099204a58263812960f1e04a582718129609c204a584f4812960e3204a582aa81296081e04a5820681296081604a58208812960af604a5823d81296083204a5820a8129609ae04a5846e81296123204a5826d81296096604a58295812960f8a04a583e3812960de604a582818129609ca04a5837381296106e04a5813981296094a05338256814ce01260533814c814ce053a053381ed814ce07b20533827d814ce0e7605338425814ce0a7a05338275814ce02ce0533803881c7a094b07190252c135c094b04db0252c1f1c094b05550252c1e3c094b08fd0252c2464094b04cf0252c132c094b04c90252c131c094b09e90252c103c094b040d0252c102c094b04110252c15ec094b00a10252c04f4094b06390252c18ec094b048d0252c13ec094b04430252c0894094b061b0252c180c094b07090252c061c094b00370252c13b4094b0021027c412360e32048d826b8123609b6048d83e3812360aaa048d83c78123611fa048d848c812360822048d820781236081a048d8205812360066048d8017812360e12048d8014813b201a3078f0068c138c01a304e10068c27a401a307190068c155401a304dd0068c136401a304d50068c134401a3047b0068c104401a3040f0068c103401a3040b0068c134c01a304d70068c246401a308fd0068c136c01a3052b0068c1f1401a307c70068c272401a306f30068c139401a307810068c0f5401a300c30068c0344091b029d0246c10f4091b04430246c024c091b05050246c0284091b014f0246c2814091b01730246c23cc091b09ab0246c0054091b001d0246c0064091b00cf0246c1b9c091b079d0246c1cac091b04c70246c19cc091b09e50246c1324091b04eb0246c22840a0d) (ReplayFast.packedGroup 3 0x3ff83c780ffe059203ff820780ffe081a03ff820580ffe082203ff82bd80ffe08ea03ff81ed80ffe07ae03ff81ec80ffe09f603ff839980ffe0e7603ff811280ffe04b203ff82fd80ffe0c0203ff82c380ffe0e0603ff812281112075f03d501d7c1e3c075f04e101d7c03f4075f04cf01d7c132c075f04c901d7c138c075f071901d7c1554075f040f01d7c1034075f040b01d7c1044075f057b01d7c23f4075f03af01ffc024c07ff053301ffc0f6c09f503af83c780ebe058e03af81ef80ebe07c603af81f280ebe07c203af849480ebe054e03af84f480ebe04e603af81ea80ebe056203af826780ebe099603af826480ebe051e03af820780ebe081a03af820580ebe082203af82bd80ebe0836))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x981558002609f20009838f800260d4e0009827680026094a00098150800260e06000983ed800260d2e00098004814ce084205338313814ce0c860533814c82452094b078f0252c0b24094b04750252c1064094b04150252c102c094b04450252c1cb4094b07c90252c0a64094b00690252c1f7c0e7503ff84f480ffe04e603ff826580ffe0992) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x981398002609960009826480026098e0009816480026081e0009820680026081600098208800260af60009822180026044a00098301800260c02000980c3800260312) (ReplayFast.packedGroup 0 0x260f1e000984a58002611be0009826d8002613d2))))))
def a2 : List (Nat × Nat) := [(4,0x6ae2fc04602200ff07083781a00a304e814009e041010007c02400e), (81,0x1fe0f8060028c10005e02080f804001f), (104,0x31a83e01800a3040010404001f), (188,0x10007b03a01c20de06a033c146099), (368,0xf805181e00b4056), (371,0x37607140b4056), (471,0x63407f83841800a304001e40be05502080f804001f), (511,0xcb85f807f83841bc0d4068028c08203d), (582,0x1974b000a300f8074036017), (813,0x74132e030014608003c817808203e010007c03a00e)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4c9009cc131c0273078f009cc138c027304e1009cc0a3c0273040f009cc10340273040b009cc10440273057b009cc106c02730419009cc08a40273013900d1c0814034701a300fbc180c03ef060100fbc061c03ef018900fbc0aac03ef04f900fbc0ebc03ef071f00fbc1cc403ef001500fbc07dc03f3028d00fcc06c403f3073300fcc0de403f3037b00fcc040c03f3012300fcc04fc03f30147043e407de002a01f781e9807de100601f7836b807de079601f780508024a034709e900d1c08940347044300d1c1e3c034704e300d1c1384034702c900d1c1c640347055500d1c11ec0347041b00d1c10640347041700d1c1044034702b100d1c15c4034701f700d1c07e40347044f00d1c114c034708dd00d1c15240347075d00d1c15940347073300d1c26ac034706fd00d1c06c4034704ad00d1c0a34034700a1031c404e6045201398068804e601460139812e804e6099e01398265804e6099201398263804e60f1e01398271804e609c201398147804e6059201398207804e6081a01398205804e60822013982bd804e608f60139823b804e608360139820b804e6027201a382b88068e045601a384ef8068e0a3601a380c38068e031201a3827c8068e091601a3830d8068e034607308114c0344045300a30114c0974045309e90114c110c0453078f0114c138c045304e10114c0a3c045309bb0114c11ec0453041b0114c1064045304170114c10440453040f0114c09ec045309b90114c04e4045302b10114c15c404530229011bc07dc046f01f9011bc08dc085706870215c252c0857051d0215c15240857028d0215c14ac085701af0215c26ac085706f30215c0b04085706390215c1e7408570147031f404e601a201398051804e604ba013984f4804e6044a01398221804e6099e01398265804e6099201398263804e60f1e01398271804e609c20139809c810ae0826042b80c3810ae0bfa042b8140810ae0426042b838f810ae13aa042b800a810ae0bca042b8256810ae013606268109c27a4042702250109c061c0427079b0109c104c042704430109c1e3c042702c90109c11d40427040b0109c081c042707f90109c1da4042702130222404e601a201398051804e604ba01398215804e60e62013984f4804e6088601398267804e6099601398264804e6098e013983c7804e609c601398270804e6081e01398206804e6081601398208804e60af60139820d804e608320139827c804e60c3601398103804e6031201398260804e60ed201398143804e6055601398388804e60d9e01398401804e6079a01398248804e60272064381468190e110a064380d880dea0c37078f030dc138c0c3704e1030dc1c7c0c3709d5030dc00540c3705e5030dc12b40c37009b030dc02840c37062d030dc189c0c3706c5030dc000410a505e5814c8179611b607928260c008c098303cf0260c0894098304430260c081c098301890260c1fb4098307690260c0a34098302ab0260c12ac098308030260c0284098303cb0049410ae0146042b8068810ae099e042b8265810ae0992042b83c7810ae09c6042b8270810ae051e042b84f4810ae081e042b8206810ae0816042b8208810ae0af6042b82bf810ae0d5e042b8216810ae085604c1827c81306075e04c1839c813060e3a04c1825681306013604c1822481306040e04c180c481da2089304cb0224c1324089304c70224c1c7c089307210224c27540893001503164097613d2025d8112809760886025d83c78097609c6025d81478097608f6025d820d809760832025d820b80976082a025d820880976053e025d804480976010e025d8045809760e5e025d84a4809760e62025d83ce8097606f6025d82a080976085a025d8215809760de6025d80d7809760362025d8295809761296025d82b880976106e025d81d7809760ed2025d8300809760312025d80bf8097604ba0449813d811260b2605e481d7c11dc075f06ed01d7c1c1c109100a380688028e012200a383c78028e09c600a382708028e051e00a384f48028e0e3200a382aa8028e08f600a3820c8028e082e00a382088028e014603af814f80ebe011203af804280ebe010e03af839780ebe0e6203af812580ebe0a9203af80fc80ebe089203af81d781306088604c18252813060e6604c181b98130611ba04c1813981306089a04c181298168a094b09e90252c106c094b04190252c0964035d044984f48112608360449820c811260822044982248129604ae04a5840f8129604e604a581b981296087a080a81d7c27a4075f071901d7c1554075f078f01d7c11ec075f041101d7c103c075f067901d7c14cc075f04d701d7c2374075f04db01d7c1134075f052b01d7c094c075f050301d7c09cc0b4500a380688028e099e00a382658028e099200a382638028e012200a383c78028e09c600a382708028e051e00a384f48028e059200a382078028e081a00a382058028e082200a382bd8028e0e3200a3823a8028e014603af815880ebe019a03af806380ebe01fa03af808080ebe05c203af81ea80ebe05ce03af828180ebe04e603af81d781296139204a5826d81296129604a5826b81296106e04a581ff81296012604a5804f81296013604a5804e81296014204a584c881296001204a5827d81296094a04c1833c813060a6604c1801881306095604c182c081306088a04c18111813060982061b81da8186e09f2061b82d48186e0b06061b80108186e0e46061b845381cea0b03078f02c0c252c0b03083702c0c131c0b03040f02c0c10340b03040b02c0c10440b03057b02c0c0a840b03070302c0c1f6c0b03060102c0c0abc0b03088302c0c22240b0304f902c0c00340b0309bf038f414ce13d20533820d814ce083205338399814ce087a0533812c806b2094b078f0252c252c094b02b10252c27a4094b040f0252c1034094b040b0252c1044094b057b0252c112c094b021d0252c180c094b06010252c0aac094b017d0252c13e4094b05cd0252c0efc094b08690252c0a84094b00430252c1b1c0fb5) (ReplayFast.packedGroup 3 0x8fd0114c136c045304ed0114c00dc0e11020583c78081609c20205839980816069e020580dd80816029e020583978081600ca04ac80fcc0ef403f3078f00fcc104403f3040f00fcc103403f3040b00fcc14ac03f302e700fcc237c03f3003702764040e0f1e01038081807e601fa01f983ce807e60de602e680fbc104c03ef018703074068e014601a380688068e099e01a383c78068e09c201a384f48068e137601a380508068e028e01a382568068e053201a380348068e00da01a380388068e0e7601a3839c8068e109601a384dc8068e0eee01a381ce8068e073e01a383988068e020601a3809881902027300d1009cc028c0273025d009cc27a402730225009cc110c027304cf009cc132c0273))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x150102c04e4040b09e90102c0894040b04430102c133c040b04cb0102c1324040b04c70102c1c64040b05550102c103c040b040d0102c102c040b04110102c15ec040b028d0102c0ef4040b01f70102c13e4040b08190102c040c040b087d0102c18ec040b07310102c0084040b01f90102c1bcc040b07810102c0814045304d70114c24640453) (ReplayFast.packedGroup 0 0x40b00d10102c028c040b025d0102c068c040b078f0102c1384040b))))
def a3 : List (Nat × Nat) := [(81,0x7f83e01800a3040010404001f), (129,0x1fc0a302f815809e01f), (156,0x3e01c20c005f028c13a08002080e804001f), (209,0x23e0f8060028c10004101f008003e011), (251,0x1c20dc05e0274134099), (252,0x1bb0b000a302b007c036006), (258,0x7c03841800a304e820008203a010007c036011), (265,0x3841bc0cf0518274132091), (302,0x18d01fc0f8070830014609d02080fc07401f), (471,0x7f03e01b20be05b828c13c098), (548,0x17e02200f0054028c12004f018008003e019), (594,0x1fe0be05e02ec14603a), (665,0x65c07f828c13403a), (704,0x1ab8b5011c08003841bc0da067832414604101d808003e01d), (754,0x3c019e0be0518104062011)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4c9004ac131c012b04e3004ac1384012b041b004ac1064012b0417004ac06bc012b071d004ac0b04012b0497004ac053c012b014b004ac0254027307b5009cc0f640273072f009cc1cec0273019d02a04034608f600d18208803460ae20212805ac103c016b040d005ac102c016b0411005ac15ec016b078f005ac11ec016b0475005ac1bcc016b0493005ac14ac016b04db005ac1d1c016b094b005ac135c016b0727005ac15c4016b04d3005ac133c016b04cb005ac1324016b0959005ac131c016b0213038f4028e0f1e00a3823d8028e082200a381cc8028e0f3a00a381958028e062600a381748028e0de600a381098028e0a5600a384a5815c20083028f0020c106c008304190020c103c008300a30020c0104016b00b50068c0a7c01a300850068c021c01a3008b0068c252401a3037b0068c107401a3080b0068c19e4036100b58207802d6081a00b58205802d6082200b582bd802d601a200b58267802d6099600b58264802d6008200b5827d802d607b600b583c7802d609c200b58051802d6020600b58263802d609c600b58164802d6058e00b5838c802d603f200b580d1802d6019e00b58373802d611be00b5805a804e60272022b8295808ae0066022b8379808ae0e12022b83c0808ae0f3a022b8097808ae07aa090680d1c068c0457040f0115c10340457040b0115c10440457057b0115c0344045704cf0115c132c045704c90115c0104045704fb0115c0f6c0457078f0115c1384045700a30115c040c045704c70115c27a40457041b0115c1064045706390115c18ec045708150115c0a34045700330115c1234045707330115c10f4045701ad0115c0b040457025b0115c08a4045700930115c053c0457022b011bc196c046f06f3011bc14ac046f04f3011bc24a4046f094b039a408ae1376022b83c0808ae0742022b83dd818fa0453078f0114c0b240453047b0114c10440453029b0114c0f54045304810114c0b84045302a902264068e081e01a382068068e081601a382088068e0af601a380688068e099e01a382658068e099201a380208068e09f601a381ed8068e098e01a380508068e034602298256808a601260229838f808a60532098e80fcc103c03f3040d00fcc102c03f3041100fcc15ec03f300d100fcc133c03f304cb00fcc132403f3004100fcc13ec03f303db00fcc1e3c03f304e100fcc028c03f3010300fcc0bec03f305b700fcc0f5403f300a10049404e607b6013983c7804e6058e0139846f804e6097e01398295804e6013e01398379804e60126013981ea81e020083078f0020c1384008300a30020c040c008300d10020c133c008304cb0020c1324008304c70020c0244008304e30020c27a4008302c90020c0b1c0083040f0020c10340083040b0020c10440083057b0020c1c640083047b0020c04e4008300850020c0f5c0083022b0020c16dc0083004100fcc18e403f309ab00fcc005403f3001d00fcc006403f306e700fcc1c7c03f30a0f00fcc237c03f303ad00fcc02bc03f303a900fcc02cc03f3020700fcc062403f3067300fcc14ac03f307c500fcc255403f306f300fcc139403f3057100fcc1e0403f304eb00fcc084c03f3076900fcc0f5403f3053f00fcc13e403f302ab00fcc02740c4900418042801060b6e004181eb8010613d20041822180106098e004183c78010609c20041816380106081e0041820680106081600418208801060af6004181468010600720041801a8010603f2004181128010603ee0041827c8010607a60041804980106013a00418102801060dce00418020808a6075a022981d481882040b05b70102c1e3c040b02c90102c0b1c040b07190102c1044040b040f0102c1034040b040b0102c18ec040b08190102c0084040b04ed0102c237c040b00b50384407e60f1e01f9838c807e60a0601f98507807e605ce01f9800e807e60052063a809cc27a402730443009cc1e3c027304e1009cc028c02730103009cc0344027304cf009cc132c027304c9009cc131c02730091009cc103c0273040d009cc102c02730411009cc15ec02730719009cc11ec02730475009cc106c02730419009cc04e403f3037300fcc0bdc03f3050300fcc0e5c03f3039900fcc17ec03f3052b00fcc0f5403f3008b00fcc136c03f3074700fcc237c03f3092900fcc252c03f3022b00fcc135c03f3072700fcc1b9c03f3073500fcc113403f3049300fcc18e403f3063b00fcc264c03f302a900fcc0a3403f301f90102c13e4040b01b10102c06b4040b034f0102c009c040b014f0102c1cc4040b04ad0102c128c040b070b0102c06ec040b025f0102c26bc040b07d30485404e613d201398221804e60f1e01398270804e6014601398081804e601a201398267804e6099601398264804e6098e01398271804e6137601398164804e6081e01398206804e6081601398208804e60af60139823d804e608f20139823a804e6082e0139820a804e6044a0139812e804e60272020581158081604520205814680816040a023780fb808de0e3e0237827c808de040e023780c4808de1086023783f6808de0d32023781e9808de0a86023782b8808de083e02378212808de0aa6023780b3808de0ed20237837f808de03ca023780f1808de0e76023782c6808de0e06023784dc808de0bd2023781ec808de0ba6023782fd808de10ea02378160808de0cde037a8115c27a4045704430115c0344045704cf0115c132c045704c90115c131c045704190115c1054045700a10115c068c045704ad0115c1c7c045702990115c263c045700930115c0f640457073b0115c059c0a7902298267808a6099602298264808a6098e022983c7808a609c602298270808a6059202298163808a60e32022982aa808a6081e02298206808a6081602298208808a60af60229823d808a60c72022982db808a60956022984d5808a6002a02298373808a60e3e0229848c808a6015e02298059808a60e66022984aa808a60376022982b8808a60e6202298109808a6004604f88081c04040205) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x47b004ac1044012b078f004ac252c012b09e9004ac15b4012b05fb004ac1134012b040d004ac103c012b040b004ac237c012b04db004ac135c012b04d3004ac133c012b04cb004ac1324012b04c7004ac1384012b06e7004ac0244012b04e3004ac15ec012b028f004ac0104012b0959004ac0144012b071f004ac0344012b0395004ac1394012b0747004ac11d4012b0727004ac104c012b00b5004ac1e04012b03d5004ac110c012b004f004ac0134012b00a3004ac040c012b0045004ac0a44012b041b004ac1064012b0415004ac0a34012b0139004ac109c012b02bb004ac0604012b0731004ac04c4012b014b004ac06bc012b009500d1c0b040347033700d1c1dac0347028902414060602ea0181841c815e20297078f00a5c138c029704e100a5c26ec0297040d00a5c103c0297040b00a5c1c6c0297047b00a5c10440297057f00a5c04c40297060b00a5c19cc0297088f00a5c26e40297092700a5c0464029706f900a5c059406fd0139823d804e6072a01398272804e6099e013981ea804e613d201398221804e60f1e01398271804e609c2013984dd804e6081a01398207804e608160139838d804e6082a01398208804e608420139821b804e6085a0139839c804e60e6201398098804e6012a013980d5804e60c160139837b804e60ce601398113804e6030201398447804e61372013981c2804e60fd20139806b804e600de0139840080d2a012b078f004ac15b4012b04cf004ac132c012b) (ReplayFast.packedGroup 0 0x12b))))
def a4 : List (Nat × Nat) := [(32,0x3e01800a3040010404001f), (74,0x35703f81f00c005d828c13a09b040010403e012), (81,0x7f033c14607e0300070030010), (90,0x740067828c13c09d0300104042010), (104,0x3841a80cf0518274132091), (129,0xfe051817c09e01f), (192,0x35c1700b70518280132094), (258,0x2c0047814605e02d013c07c02000f806401c00a), (276,0x3e01b40bc0518168082039)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x47b0020c1044008300910020c0104008b02910022c0134008b0045004ac0254023b00a3008ec140c023b0397008ec0c8c023b0787008ec1dc4023b052b008ec0f54023b0443008ec252c023b04b3008ec047402d3016f00b4c1ef402d3022700b4c05a40ff5016f8209805be13d2016f8221805be0f1e016f8271805be08ee016f823a805be081a016f8101805be02ca016f847c805be0b56016f82dd805be0e16016f821b805be0cee016f80eb805be08c2016f82df805be0b36016f8138805be048e016f8339805be0baa016f82d1805be04b20608808ec11ec023b0411008ec1e3c023b04e3008ec1c64023b00a3008ec140c023b052b008ec252c023b04b3008ec11d4023b0747008ec1c9c023b0413008ec27a4023b0443008ec0e54023b04e5008ec0b24023b00b5008ec1fec023b060f008ec05a4023b0167008ec1ef4023b0385008ec0d2c023b0211008ec076c023b01e3008ec1134023b0257008ec11c4023b00d7008ec080c023b0393008ec09c4029500d781ec8035e0f1e00d782708035e08f200d7823b8035e0ffe00d7806b80476023a016f8035820a2029709e900a5c11e40297047500a5c161c0297058d00a5c091c029705b100a5c05bc03f900b583c7802d60e3200b58281802d60a5600b584a5802d613d200b5823d802d6082200b58110802d6044e00b58226802d6042207bc8051c1e3c014704e30051c1384014709e90051c0b24014704750051c102c014702730051c08b4014709df0051c20dc0147065f0051c180c0147033f0051c088c08890095802080256008a009580268025600a20095802780256052200958048802560f1e009582718025609c2009581478025613d20095838c802560aaa0095826e8025609b20095826a8025609a2009582668025609be0095820780256081a00958205802560822009582bd802560e360095823d8025602060095805180256012a00b583b0802d60ede00b5827d802d60e5200b58194802d6040e00b58264802d6099600b58267802d609a600b5826b802d611ba00b5847e802d609b600b582b8802d6137e00b583b4802d604f600b583f0802d6112200b58097804e2012b078f004ac138c012b0091004ac0104012b004f004ac0144012b004d004ac028c012b04e1004ac040c012b0045004ac0a44012b028f004ac27a4012b0719004ac1554012b04dd004ac1364012b04d5004ac1344012b04cd004ac137c012b047b004ac1044012b00b5004ac1e04012b009500a5c14ac0297050300a5c08940297012d00a5c1c7c0297085b00a5c131c029704c900a5c132c029704cf00a5c134c029708dd00a5c23f40297057100a5c20dc0297060300a5c1da40297027b00a5c1f840297085d00a5c04bc0271012d84f4804b6044a012d823d804b60e32012d83e2804b609ca012d83c0804b60886012d8148804b60f1e012d8271804b60aaa012d826e804b609b2012d826a804b60592012d826f804b6081e012d8206804b60816012d8208804b60af6012d823b804b608ea012d820d804b6082e012d8103804b6025a014b84ac8052e0996014b82678052e09a6014b846e8052e11fa014b82b88052e0dfe014b83b48052e09d6014b83768052e0e0e014b809c8052e0262014b80978052e0a1a014b82808052e034a014b81058052e083e014b83fc81112027302ab009cc1e3c027304e1009cc132c027304cf009cc134c02730173009cc055402730123009cc0f5402730719009cc1554027304dd009cc1364027304d5009cc1344027302c9009cc105c02730415009cc193c027305c9009cc0f34027302b5009cc04640273011b009cc20b4027304e9009cc141c02730299009cc07940bcd012d84f4804b6044a012d81ea804b60886012d83c7804b609c6012d8270804b61376012d8164804b60e32012d82aa804b601a2012d83fd804b6089e012d8229804b611ba012d8240804b602ce012d83ae804b60e16012d8269804b6086e012d84dc804b60e62012d8267804b60f16012d8098804b60e76012d81ec820b2012b0041004ac0144012b0091004ac1e3c012b04e3004ac0a3c012b040f004ac1034012b040b004ac1044012b057b004ac1c64012b04db004ac252c012b04d7004ac134c012b04cf004ac132c012b04c9004ac2564012b04c7004ac1c7c012b00d1004ac140c012b078f004ac138c012b094b004ac103c012b040d004ac102c012b0411004ac15ec012b028f004ac0104012b04db004ac135c012b04d3004ac133c012b04cb004ac2564012b0051004ac1324012b04c7004ac1c7c012b00d1004ac24a4012b0735004ac237c012b0747004ac0244012b00b5004ac1e04012b03d5004ac27a4012b0443004ac013c012b004d004ac028c012b04e1004ac040c012b0045004ac0a44012b06f1004ac1b9c012b00950096c1ccc025b012d009cc0a340273051d009cc0ab402730221009cc11cc027302e7009cc1fec027306f7009cc04bc02730169009cc1084027302bb009cc1ef402730165009cc23e402730613009cc0aac02730289009cc193c0273013b031e404b60826012d84f4804b60886012d823d804b608ea012d8208804b60c1e012d843d804b60a6a012d8157804b60442012d83de804b6070a012d80b3804b6089a012d8279804b60422012d805e804b60696012d801c804b6105e012d80a0804b611f2012d835e804b6112a012d8098804b6025a0139838582332012b078f004ac138c012b094b004ac103c012b040d004ac102c012b0411004ac15ec012b028f004ac0104012b04db004ac135c012b04d3004ac133c012b04cb004ac2564012b0051004ac1324012b04c7004ac1c7c012b00d1004ac104c012b09e9004ac110c012b0291004ac0244012b047b004ac11dc012b0475004ac106c012b0419004ac1054012b056d004ac17ec012b044d004ac0254027301b1009cc183c0273087b009cc06b4027307bd009cc098402730203009cc075c02730211009cc059402730427009cc1c2c027305bf009cc10dc0273060b009cc19cc0b35) (ReplayFast.packedGroup 3 0x8b008ec1ccc023b04a501cc40256081a0095820780256082200958205802560f1e00958163802560592009582508025606fe009580578025605ee00958270802560e3200958281802560a560095826d8025609ae0095826980256099e0095826580256099200958263802560dce009580558025607b600958147802560082009580228025608320095820a802560f560095805080256095a00958049802560532009581e880256131e009583ef80256066e009583d6825ca012309e90048c106c012304150048c110c0123041302134011613d20045823e8011608360045820a801160f0e004583b78011608260045821d80116088604268020c1e3c008304e30020c0a3c008309e90020c1c640083))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x11d820c804760822011d814f80476010a011d8043804760116011d8061804760e62011d8369804760f2a011d80ba8047606f6011d840581132012b078f004ac1284012b04e1004ac0b24012b02c7004ac1c64012b0503004ac0c8c012b037f004ac14ac012b00ab004ac136c012b0735004ac135c012b0527004ac0254023b029f008ec0214023b) (ReplayFast.packedGroup 0 0x11d8428804760876011d823d804760836))))
def a5 : List (Nat × Nat) := [(32,0x1f00c0051820008201f), (34,0x1f20e00518278082021), (72,0xf405c028c13a099), (74,0x3801a80cd06002f014609c040018008201f), (81,0xff07083001460a0), (90,0x3801ba0d90518274132060), (107,0x1d58e2e0c005182000e204d02080f807002d), (142,0x3e41780a304c810407e01f), (150,0x3a09abc1fc0f8070830014609e04e824410007f02f010407c021), (156,0x2e883641800a304001fc0f2076038817808203e), (165,0x4001fe0fa07403781b80d006783301940c6056028c12208d), (183,0x7f83e01bc0d806483001460a004f0274132091)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x74b0086c0a04021b05470086c0adc021b016b0086c171c021b02030086c0594021b02b90086c07d4021b05bf0086c0ad4021b01210086c1274021b010d0095c04ac028b063700a2c0c94028b038700a2c0f6c0f9d0121806f8048600de0121818a8048601ea0334808fc1e3c023f04e1008fc0354023f00f9008fc27a4023f0041008fc11f4023f028f008fc0b1c023f0719008fc11ec023f04ad008fc19b4023f0113008fc04a4023f02af008fc0f84023f064d008fc037c023f08c9008fc03c4023f073d008fc0e24023f031f008fc14ac023f04f1008fc1394023f00f3008fc13d4023f08cf008fc1c24023f02b7008fc0514023f05d3008fc096c0a9500f183c7803c609c200f1807c803c6014200f182db803c6058e00f181f0803c609c600f18149803c6115a00f180788047e01ea011f80678047e0242011f808f805d6064e0175831d805d607da0518806fc0c9401bf00f501c34035601be00d5806a80e1a024b078f0092c138c024b04190092c105c024b02990092c1d2c024b016b0092c092c0b8d009580208025610a2009584f48025608fa0095821d8025601220095814780256008a009583c78025605920095823d8025608220095804a80496024a01758137805d60ade0175812b805d60f9601758226805d6049a05da8092c0104024b011d0092c1054024b09e90092c11f4024b043b0092c106c024b04270092c0a1c024b00910092c1e3c024b04e10092c1064024b012500bac07e402eb01750115c12b4045702990115c1f7c035901f984f4807e608fa01f9823c807e6048201f9813b807e60ba201f98328807e608ce067a80bac053c02eb011300bac03e402eb078f00bac128402eb09e900bac26ec02eb09b900bac036c02eb064d00bac05d403f3049d00fcc18fc03f302af00fcc0b0403f305d300fcc0adc03f3024500fcc06b403f101758206805d6081e01758205805d60e3601758149805d6082201758445805d601ca017480fcc04a403f3078f00fcc11ec03f3063300fcc07e4045703250115c0e6c045700f30115c0b9c045704e50115c13ac0de500db806f8036e01b6038080fcc04a403f3011300fcc193403f3063300fcc0394070101458089805160142014582708051601f2014584da8051609520145847981932024b078f0092c1384024b00f90092c1284024b00410092c0474024b04150092c27a4024b047d0092c10ec024b041b0092c109c024b02870092c0244024b012500a2c087c028b025b00a2c12d4028b09ad00a2c174c028b027700a2c0a34028b02b700a2c0914028b014500fcc06b403f304ad00fcc028403f3011300fcc26d403f304a900fcc23cc0c9901ad814c806b612e601ad842781e2a02a3078f00a8c0b1c02a3041100a8c103c02a3040d00a8c102c02a3009f00a8c028402a304bf00a8c1b9c1369014583c78051609c2014584dd8051613720145815680516058e0145820780516081a01458205805160822014582bd8051608f6014584cc8051602ea014581738051609a60145837980516099e01458265805160e76014582648051609f6014580a2805460812015182728054609d60151803580546095a015180948233a028b078f00a2c1384028b00f900a2c18fc028b014500a8c051c02a308f304da404960f1e012582b68049609c20125807c8049600820125808e80496082a012584f48049608fa0125821d8049608360125821380496050e01258428804960122012581478049605920125816380496081e0125820680496081601258208804960af60125838c8049608f60125820c804960cf20125822680496035a01258154804960582012580ba80496024a0151827d805460e820151817580546063a0151826480546015e015180558054601b601518265805460dce015182678054609a60151826b8054602460151826d805460c7e0151838480546028e015180a8807e6136a01f981fc81272024b078f0092c1384024b00f90092c0104024b04e30092c1c64024b05550092c0f6c024b012500fcc032403f3090100fcc038403f300df00fcc036c03f3063f00fcc134c03f3038100fcc0b6c03f3014f00fcc133c03f309a500fcc263403f3067304d74049607b60125823d80496082201258226804960552012583c78049609c20125807c8049600820125815f8049609c601258163804960e32012580a280496077a012580198049609ea01258092807e6045601f9831d807e6019e01f980fc808de0c7e02378278808de02a208c68115c1e3c045704e10115c03e4045702c90115c0b1c0457041b0115c105c045702890115c08ac046f04f1011bc0f7c046f00ab011bc231c046f049b011bc044c046f02bd011bc148c046f01a501af408ae0512022b81de808ae0f1e022b8270808ae01f2022b8020808ae0836022b820b808ae09b6022b8188808ae09ae022b8291808ae09a6022b8398808ae04a201a48092c03e4024b00a10092c043c024b01470092c148c024b08c70092c1efc024b04970092c18fc024b05150092c04940d25014581ed805160f1e014582708051601f2014582718051613d201458163805160e32014580d18051607c201458079805160e120145826d8051609ae0145826980516099e014582658051609920145826380516028a022b830f808ae0ec6022b838f808ae03f2022b84da808ae0142022b8256808ae0126022b814c8263a03f304db00fcc135c03f304d300fcc133c03f304cb00fcc132403f304c700fcc1e3c03f308df00fcc138c03f304e100fcc104403f3040f00fcc103403f3040b00fcc033c03f306e700fcc18fc03f3014702db4051601f20145802580516028a01f984da807e6019e063e80d1c12740347010d030e405d601f201758206805d6081e01758205805d60e36017583c7805d6052601758208805d60656017583ce805d61116017581ed805d60de60175806d805d605ce01758079805d600660175824e805d6021a061c80b4c1e3c02d3056d00b4c106c02d3041900b4c103c02d3080b00b4c19e40361) (ReplayFast.packedGroup 3 0x9582088025610a20095821380256023a0095804a80436088a010d810d804360d52010d80868047e05ee011f82818047e0646011f81c28047e111e011f82958047e0166011f80588047e09b6011f839a8047e09ae011f82698047e099e011f82658047e0992011f82638047e0dce011f84a98047e0142011f82568047e0532011f80378047e0fb203368086c1054021b09e90086c0104021b047d0086c10ec021b041b0086c109c021b040b0086c11d4021b08510086c1e3c021b02c90086c1114021b021b0086c1aa4021b011d0086c0a1c021b00910086c138c021b04e10086c1064021b04170086c103c021b00f90086c0354021b011f0086c0a64021b01ad0086c1f64021b053d0086c1644021b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x78f0086c11ec021b04750086c1044021b03950086c0e14021b088f0086c0d2c021b04e50086c156c021b05390086c1e7c0e4d009584f48025600820095823e8025608760095804880256051e00958022802560f1e009582708025605920095816380256081a009582078025608160095838d802560e320095823d8025608ea0095820d80256082a) (ReplayFast.packedGroup 0 0x21b040d0086c103c021b040b0086c1c6c021b))))
def a6 : List (Nat × Nat) := [(74,0x7003001780a304c820008201f), (106,0x1e00cc05181840a204f), (109,0x1e00c805181840a204f), (111,0x3c01980a304e01c00c205d), (120,0x5041800a304e02000e206403081740b204d01f00c004001f), (134,0x2e00f007003301580a3040018009e030), (144,0xf006602a014609c0308174082031), (146,0x3fc1e00c0054028c122031), (168,0x2c0050414606102780f807802000f8074034012), (180,0x17c0bc05d828c13c09c), (209,0x10006102f01700a003c0100074034014), (214,0x1e00ac0518264082031), (252,0x3f81f20f106682f01740a3)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7190095c15540257078f0095c1384025704d30095c24040257047b0095c135c025704db0095c1f14025704e50095c14ac025706f30095c23740257042f0095c27a40257047d0095c1374025704d90095c106c025704170095c1044025703d30095c024c0257029d0095c0f2c025703d70095c1e44025705050095c17ec025701bb0095c1134025708390095c0944025705db0095c1764025701a50095c09dc025702890095c13ac0257074b0095c1f34025700670095c08fc025700ed01aa4007e012a001f81478007e0082001f82178007e13c6001f805d8007e008a001f84f48007e08fa001f83c78007e09c2001f81648007e081e001f82068007e0816001f82088007e0af6001f823d8007e0836001f820b8007e082a001f82678007e0996001f82648007e09f2001f81e98007e0192001f82408007e084e001f83c88007e050e001f800f804ae0256014582fd80516037a014580dd80516089a014580818051613560145812880516034a01458144805160c7601458050805160092014582568051609460145831080516135e0145813f81672025700c90095c02540257040f0095c10340257040b0095c10440257057b0095c132c025704c90095c13e4025703d30095c131c025700410095c02ec0257028f0095c01140257078f0095c1384025709e90095c1c64025705550095c1064025704150095c0dcc025707330095c0bcc025704d70095c2464025708fd0095c2404025704db0095c1b9c025701170095c12b4025700930095c128c025703d90095c1cec0257084b0095c14f4025703750095c059c02570071038f4045e01f2011780508045e02260117840c8045e136a0117824e8045e07f20708800fc1054003f09e9000fc0104003f047d000fc10bc003f041b000fc0324003f0427000fc0a1c003f0095000fc103c003f040d000fc102c003f0411000fc15ec003f04cb000fc1324003f04f9000fc0f4c003f04c7000fc02ec003f028f000fc0114003f078f000fc138c003f04e1000fc0f5c003f0093000fc0274003f00a1000fc053c003f00dd000fc23cc003f09ab000fc0074003f0019000fc007c022f00cf008bc0704022f0a0f008bc209c022f01170095c16dc09d9011783c78045e058e0117846f8045e0752011782958045e0f2e011783798045e07ee0117831f81e7201bb078f006ec1c6401bb0819006ec1ec401bb02e7006ec140c01bb00f9006ec26d401bb0035010240326012a00c9820780326081a00c9820580326082200c982bd80326099600c982648032609f200c981e980326098e00c9802080326017600c9814780326008a00c983c78032609c200c984f480326058e00c9814e80326088200c9821e80326088600c98049803260e7600c9827d80326013e00c9805080326022600c9806480376006200dd83f780376097e00dd825580376077600dd8010813b2019307190064c15540193078f0064c0dcc019307330064c03e4019306670064c24040193093903ee402ee051e00bb814f802ee010e00bb8061802ee0e6200bb82178278a012b0041004ac27a4012b0095005dc10f4017700bb0064c0a7c019300850064c021c0193008b0064c0d740193079501bd402ee13d200bb804a802ee087a00bb8220802ee053a00bb8211802ee008200bb823e802ee087600bb8048802ee051e00bb8022802ee0f1e00bb8271802ee09c200bb8163802ee082200bb8207802ee081a00bb8205802ee017600c9806e8032601f200c9807880326095a00c9804f80326013600c9805080326014a00c98089803260fae00c982db803260192011783398045e05a20117816c8045e05aa0117840a8045e0062011783668045e003a0117825f81caa0193078f0064c1384019300f90064c27a40193043d0064c11040193047d0064c10ec019300910064c138c0193028f0064c26ac0193063b0064c0a24019308210064c0aac0193021b0064c153c0193064d0064c0d54019303450064c0db4019300c9008bc016c0c5d00f1814c803c60f5a00f183b9803c60ce60870806ec27a401bb0095006ec110401bb029d006ec010401bb047d006ec10ec01bb0091006ec0a3c01bb0045006ec1e3c01bb04e1006ec1c6401bb0411006ec103c01bb040d006ec102c01bb02f7006ec140c01bb0323006ec0d2c01bb052b006ec136c01bb08df006ec24a401bb094b006ec135c01bb0735006ec134c01bb04cf006ec132c01bb04c9006ec131c01bb06e7006ec254c01bb00a1006ec12b401bb0093006ec0a6401bb0069006ec263c0d1500bb84f4802ee012a00bb821e802ee088200bb8020802ee08fa00bb821d802ee012200bb8147802ee008a00bb83c7802ee09c200bb8164802ee058e00bb8206802ee081e00bb8205802ee0e3600bb838c802ee052600bb823d802ee08f200bb823b802ee08ea00bb8208802ee035a00bb8256802ee014200bb8094802ee01e200bb8250802ee03aa00bb805d8037605ee00dd81ca803760a0600dd819180376111e00dd81a58037606e600dd81bf8037609ca00dd82958037601ba011784648045e0d9a011780578045e0156011783938045e0e6a011783ff8045e12a6011784ab8045e0c6a0117800e8045e022e0524805dc1e3c0177028f005dc010401770045005dc27a40177047d005dc10ec01770091005dc025401770441005dc06b4017704ad005dc03c4017704a1005dc04a401770113005dc02840177043d005dc138c017704e1005dc0b24017702c7005dc0a4c017700f9005dc231c017700db005dc16dc0177066d005dc1934017702ab005dc208401770289005dc127c0177063b005dc0fe40177001d005dc0064017700cf005dc047c017700af005dc02ec025700e50095c18d40257039b028b4047e063a011f83bc80db201e301290078c044c01e300a10078c27a401e3043d0078c110401e3078f0078c138401e3028f0078c0b1c01e3010d0078c03e401e300d50078c193401e3049d0078c0aac01e300df0078c208401e308c90078c0a2401e300f1008fc152c093d) (ReplayFast.packedGroup 3 0x1f81478007e008a001f83c78007e09c2001f84f48007e0e32001f82aa8007e085e001f84f18007e003e012b8269804ae09ae012b847e804ae09b6012b8295804ae1392012b8379804ae0a06012b8480804ae02560145808980516029e0145832680516093a01458155805160f0a014583ce8051602460145831f805160c82014581fb8051607d607088095c27a40257040f0095c10340257040b0095c10440257057b0095c1064025704150095c12b4025702990095c04ac028b04f900a2c1324028b014500b2c06ec02cb030700b2c0f5c02cb009300b2c0f4402cb098900b2c0bfc02cb097100b2c25dc02cb044103ef405160532014584cd805160606014583d68051600ce030c8095c12b40257))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3050064c1cc40193050d0064c0bc4019303d30064c134c019304cb0064c0324022f04d7008bc2464022f08fd008bc2404022f04c9008bc136c022f04c7008bc1b9c022f01170095c12b4025700930095c0a64025703db0095c0f64025704fb0095c0d040257084b0095c14f4025703670095c059c02570071038f4007e0082001f804a8007e0176) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x4e1000fc27a4003f0719000fc1554003f04dd000fc1364003f04d5000fc103c003f040d000fc102c003f0411000fc15ec003f0419000fc1054003f001f0064c0d940193) (ReplayFast.packedGroup 0 0x3f0041000fc0254003f00bb000fc0a3c003f0045000fc1e3c003f))))))
def a7 : List (Nat × Nat) := [(15,0x3801800a3040010406c01f), (74,0x3801800a304c820008201f), (93,0x1f20a304c010407e01f), (110,0x160023c0e0051813c07c03b010007c03200e), (120,0x3e41e20cf056028c082031), (143,0x4781900ba05182700bc04801f008003e016)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x12b8163804ae0e32012b82aa804ae11fa012b81f2804ae07be012b8299804ae0c46012b81eb804ae013a00928035c01ac025700410095c02ec025709e90095c007c025702790095c0acc0257078f0095c138c025704e10095c0b24025702c70095c103c0257040d0095c102c025704110095c15ec025705b70095c033c025704cf0095c132c025704c90095c13e4025703d30095c04ac028b001500a2c1b9c028b071f00a2c237c028b03ab00a2c0eb4028b00af00a2c0ea4028b00b300a2c2554028b095100a2c0624028b04fb00a2c0f6c028b009300a2c027c028b009d00a2c1b24028b04bf00a2c0fe40f2d012b82db804ae13d2012b813c804ae08fa012b8147804ae0f1e012b8164804ae058e012b823d804ae0836012b820b804ae0822012b831d804ae0c72012b843e804ae1032012b8144804ae0e62012b8217804ae034a012b8128804ae022e012b809580516089a014581538051603aa0145822a80516129601458240805160e260145804a805160886014580598152a025706390095c27a4025702ad0095c1bd4025702050095c00d40e650117838c8045e0aaa011783c78045e08f6011782088045e11ba011784cc81132019f05b70067c27a4019f02790067c11f4019f078f0067c138c019f04e10067c1c64019f05550067c1374019f04d90067c1354019f04d10067c1334019f047b0067c1044019f040f0067c1034019f040b0067c134c019f04d70067c2374019f09190067c23f4019f04db0067c15c4019f08370067c1b9c019f063b0067c18e4019f048d0067c0254019f08590067c0894019f06010067c12e4019f070f0067c2664019f05050067c00a4019f0035027640256081a0095820780256082200958205802560dce0095838c80256103200958010802560e120095801b813b200d700410035c02ec00d7078f0035c138400d707190035c155400d704dd0035c136400d704d50035c137c00d7041b0035c105c00d704c70035c1cfc00d704c90035c132c00d704cf0035c134c00d704d70035c237400d708fd0035c136c00d709c90035c01ac012b087d004ac18ec012b0819004ac1434012b0289004ac1404012b042f004ac09440349006b823d801ae0e32006b8263801ae0992006b8265801ae099e006b8269801ae09ae006b826d801ae0f8a006b8272801ae0a56006b8379801ae0f1e006b8270801ae0aaa006b847e801ae1392006b83e3801ae003e006b8159801ae0082006b8271801ae13d2006b813c801ae11ba006b84a8801ae1232006b839f801ae07a6006b805d801ae08fa006b815f801ae051e006b826e801ae09b2006b826a801ae09a2006b8149801ae0836006b820a801ae0822006b8207801ae081a006b8205801ae11e6006b84d5801ae002a006b800e801ae0032006b8067801ae0e56006b8288801ae0312006b8339801ae0e82006b833a801ae09d6006b81ed801ae0126006b80a7801ae00ae006b8286801ae085e006b84f1801ae084e006b8389801ae0382006b8220801ae0a0a006b83ce801ae0a12006b83bc801ae0c82006b803580256004a0095845781a4a00af078f002bc1c6400af0555002bc134c00af08dd002bc23f400af04d7002bc136c00af04f1002bc272400af09e9002bc137400af04d9002bc1b1400af0917002bc00cc00af0505002bc1bd409e9001f80208007e0f1e001f82708007e051e001f838c8007e0822001f82078007e081a001f82058007e008a001f804a8007e0176001f800f8015e00ae0117804e8045e0142011780898045e02220117817b8045e0a06011781858045e0a560117826d8045e11be011784948045e12960117826b8045e0e6a011782698045e0a4e011782678045e10fa011782658045e0dce011782648131a022303cf0088c1e3c022302c70088c103c0223040d0088c102c022304110088c15ec022300f90088c16dc0223010f0088c134c022304cf0088c132c022304c90088c131c022304f90088c008c0223087d0088c1b9c022303ad0088c0ea40c41010f807c8043e0b6e010f83c78043e058e010f84638043e0e32010f82aa8043e0822010f82078043e081a010f82058043e09ae010f848c8043e1202010f826d8043e0c9a010f824e8043e0216010f83738043e0e7e010f83338043e116607dc8085c03e40217063b0085c26d4021703ed0085c0fe40e1100f5838c803d60aaa00f58207803d6081a00f58205803d6082200f582bd803d60f1e00f5827d803d60e8200f58394803d6064600f58175803d6099200f58011803d601f200f58265803d60c7600f58267803d60dce00f5848c8134a01e707190079c155401e7078f0079c135c01e708fd0079c136c01e7052b0079c272401e705030079c240401e7064d0079c127401e700f50079c03cc021707dd0085c03940e110057800f8015e079e005780208015e012a0057805d8015e051e005780228015e0f1e005782708015e0e32005782568015e0a460057814e8015e078a005781e58015e07b6005781ec8015e0192005780768015e099e005782698015e09ae0057802b8042e09b6010b8281814aa01db02990076c27a401db07190076c155401db04dd0076c136401db04d50076c134401db040f0076c103401db040b0076c104401db057b0076c131401db04190076c105401db04cb0076c1cec01db04c90076c212c01db053d0076c131c01db04fb0076c059c01db071f0076c21ac01db006d0076c01c410ed00c9814c8032613d200c9838c803260aaa00c9826e8032609b200c9826a8032609a200c9826680326083200c9820a803260e7e00c9842c80326060200c98425803260a7a00c981868032602ce00c9803881c7a00af0719002bc155400af078f002bc240400af08fd002bc135c00af04db002bc272400af057f002bc137400af0417002bc105400af0023002bc1f3400af00ed002bc1f7400af04e9002bc0a8c00af08b3002bc042c00af010f002bc044400af0621002bc18ec00af0077002bc09fc00af00570064c0074019300190064c2184052d) (ReplayFast.packedGroup 3 0xfd807e8059605620165800f80596008201658163805960e32016581d1805961392016583828059607ca016581ef80596106e016581ff805960e2201658004805960e6201658255805960512012a80a2c1c64028b055500a2c1e3c028b04d700a2c23f4028b09c9026d404ae0836012b820b804ae085e012b812780692001303d30004c1e3c001304e10004c040c001304e30004c031c001300cd0004c0ac40013001f0004c103c0013040d0004c102c001304110004c15ec001307190004c0a34001300430004c04ac001309c90004c136c001304d70004c134c001305330004c133c001303d70004c00c4001304cb0004c024c0013009b0004c02740013000900a2c132409f5012b81e9804ae0f1e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4cf0004c132c001304c90004c13e40013078f0004c1384001301450004c134c001304e30004c0334001309910004c040c0013001f0004c0104001300fd0004c252c001308370004c002402cb04ab00b2c1b1402cb028900b2c04ac0e6100fd83c7803f609c200fd80a2803f609a600fd8267803f609c600fd8066803f6132200fd8081803f60202) (ReplayFast.packedGroup 1 0x1300410004c02ec0013078f0004c13840013040f0004c10340013040b0004c10440013057b0004c01ac001301450004c134c0013))))
def a8 : List (Nat × Nat) := [(4,0x8f0300146098040010404001f), (15,0x1c00c0051820008201f), (43,0x63508f04001e80e1051813c08203e01b807c03a019), (74,0xd5e58008f028c0a804f01f008003e01b00c805c024004), (100,0x5e028c13004101880b0038018), (103,0x31a960023c0f9070830014609802f00f804001f), (118,0x5f807c82f014609802080c405801c), (121,0x65d0b00380146080027808003e01d), (122,0x4781c00a304e026009e03e01b808003e01c), (133,0x3811abc23c06102e81640a804f01f008003e00e), (135,0x19742c011e051826010006102780f804001f), (136,0x16008f0460146098040018409e04101f00dc04001f), (139,0x32e8358146056), (149,0x1fe0f905b828c12c036), (162,0x65d051817c09e01f)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7f0049c12ac012702890049c10740127028f0049c103c0127040d0049c102c012704110049c15ec0127041b0049c105c012704150049c133c012704cb0049c1324012704c70049c024c019b03cf0066c0f4c019b03d10066c1cc4019b04f90066c1ce4019b01a70066c04ac019b05f30066c040c019b08150066c0054019b071f0066c058c0c31009382678024e0996009382648024e098e009380438024e0062009380048024e13d20093821e8024e003e009380268024e0f1e009382708024e00fe009382558024e0776009382208024e053a0093820e8024e09c6009381648024e058e0093820b8024e082a009382088024e081e009382068024e08160093804b8024e0a7e0093814c8024e1216009380788024e12e6009383c58024e1212009384f28024e0702009380818024e015e009383738205200ff0087003fc00c400ff004d003fc002400ff09e9003fc10f400ff001f003fc110400ff029d003fc107400ff078f003fc138c00ff02c7003fc012c00ff0049003fc020c00ff04bf003fc01fc012704d30049c133c012704cb0049c1cec012704c90049c024c019b00970066c03c4019b02990066c131c019b004d0066c103c019b040d0066c102c019b04110066c15ec019b04170066c1054019b01ad0066c1e2c019b059d0066c13e4019b027f0066c0efc019b07ef04f54024e09a6009382678024e0996009382648024e098e0093839d8024e081e009382068024e0816009382088024e0af60093820a8024e0792009381e78024e07a6009381e88024e0aae0093830f8024e0e620093827c8024e0e72009384748024e00160093838f8024e02c60618803fc012c00ff004d003fc021c00ff0009003fc27a400ff043d003fc007c00ff028f003fc103c00ff0443003fc19f400ff029d003fc107400ff02c5003fc1e3c00ff04e3003fc1c6400ff0555003fc11ec00ff0411003fc135c00ff08dd003fc136c00ff052b003fc1f1400ff06f3003fc139400ff007f0049c13ac012701610049c05640127053f0049c140c0127079d0049c0f24012703d30049c15c4012708370049c0104012706b10049c0f3c012703050049c0abc0f6d007f8041801fe0096007f8043801fe0062007f8026801fe0012007f84f4801fe087a007f800f801fe0882007f814e801fe058a007f83c7801fe09c6007f838c801fe0aaa007f8078801fe012e007f81e1801fe0792007f803f8024e0d8e009383588024e0582009382778024e055e009381208161a010f00090043c27a4010f043d0043c007c010f028f0043c103c010f04430043c19f4010f04410043c0a74010f041d0043c1e3c010f04e30043c1384010f07190043c1554010f04dd0043c1364010f040d0043c102c010f04110043c15ec010f05050043c0c6c010f07330043c0bcc010f04cf0043c0134010f04d70043c2464010f01450043c132c010f04db0043c1324010f052b0043c131c010f06f30043c1b9c010f008d0043c0284010f00870049c0f3c012703d30049c0f44012707310049c13e4012707390049c01040127079d0049c056c012701590049c140c012703750049c08640127023b03a8402360c72008d8246818ea010f078f0043c138c010f00970043c14fc010f00f101ba401be043e006f80f48175a0083047b0020c10440083078f0020c1c64008305550020c2374008304b30020c27a4008307950020c1e14008301a90020c20e4008307f70020c11340083093d0020c087c008302570020c07a40bad001f814f8007e010a001f80438007e011a001f80618007e0e62001f83ca80dea001309e90004c010400130009000fc007c00df029f0037c021400df00870037c022c00df00c30037c047400df07310037c10f400df079501bd4007e0082001f80048007e0876001f800f801be00d6006f80c7801be030e006f8148801be0f1e006f8270801be13d2006f8164801be0e32006f82aa801be081e006f8206801be0816006f8208801be0af6006f80378024e054e0093822a8024e11ba009384a58024e10a2009383898024e09a6009383998024e1392009382208024e099e009382658024e0e76009382648024e098e0093827d8024e0e3e009380188024e002a009380348024e0c7200938050812b200df00410037c007c00df09e90037c002400df043b0037c01ac00df017d0037c1d4400df02b50037c1d5400df02bd0037c063c00df01870037c0a4400df02790037c1e3c00df04e30037c138400df09bb0037c0b2400df047b0037c11d400df04110037c103c00df040b0037c15c400df08370037c0ed400df06010037c111400df05470037c12dc00df02390037c079c00df024d0037c118400df09d50037c26e400df05bd0037c040c00df04230037c01bc012709730049c12b4012701290049c053c012706350049c1904073d006f83c7801be09c2006f84dd801be1372006f820c801be082a006f82c9801be0a7a006f815b801be0532006f8256801be0252006f80a7801be0c6e006f832080e7a001300410004c007c0013006b0004c0a440013078f0004c138c001307190004c1554001300bb0004c002400df00a10037c12b400df00cd0037c133c00df04d30037c03f400df08dd0037c01bc012500fd814c803f613d200fd81e9803f607a200fd817f803f610d600fd83d6803f612ee00fd8391825c200df08370037c11ec00df04110037c15c400df07190037c134c00df04d70037c136c00df07c50037c139400df052b0037c1bcc00df02990037c27a400df02790037c11f400df05550037c137400df04d90037c1e3c00df03db0037c0f5c00df03d90037c141400df06f50037c12e400df06dd0037c180400df093d0037c089400df06ad0037c0c5c00df03150037c212c00df006f027540336095a00cd820780336081a00cd820580336082200cd82bd80336099600cd82648033609f200cd81e980336012600cd814e8033607b600cd81ec803b200d709e90035c09e400d702b30035c1e3c00d704e30035c138400d702c90035c277c12a1) (ReplayFast.packedGroup 4 0x49c021c012700310049c0024012709e90049c10f40127001f0049c01340127078f0049c13840127007f0049c0284012704ab0049c0eec012702c70049c0a740127009f0049c12fc0127028f0049c103c012704430049c19f40127041d0049c0b14012704e30049c1c64012705550049c1374012704d90049c13540127047b0049c10440127040d0049c102c012704d70049c2374012701450049c136c012708150049c14ac012707c50049c26ac012700150049c0074012700190049c1b9c012706f30049c13940127072b0049c131c012706730049c1324012704eb0049c132c012701610049c0564012705030049c25440127079d0049c063c012700410049c1cfc012709170286401fe010e007f8018801fe009a007f8004801fe13d2007f821e801fe003e007f8147801fe081e007f8221801fe0cfa007f814e801fe083a007f8162801fe0f1e007f8271801fe09c2007f838c801fe0aaa007f823d801fe0822007f8206801fe0816007f803f8024e0956009381dd8024e012600cd82698033609ae00cd846e80336123200cd80a28033609b600cd840a803360a5600cd83e280336135600cd800a80336003a00cd800c803360de600cd8272803360e5600cd83398033609d600cd80b08033602b200cd829f803360a0600cd84a8803360f3a00cd81e78033607a600cd80c780336008203048049c021c012700310049c0024012709e90049c10f40127001f0049c01340127078f0049c13840127))
def a9 : List (Nat × Nat) := [(4,0xc0051820008201f), (15,0x3e41740a3040810407e01f), (32,0x32e83fc1f20cf05c02dc14609a), (53,0xf907083001460a0), (55,0x3f41f40de06d833c19a09a), (63,0xa003e41800bd051810403e01d), (67,0x3e41800bd051810407401f), (70,0xcba58008f028c0bc03e010007c03a00e), (73,0x32e83e41800bd051810403e01d)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x40f0049c10340127040b0049c10440127057b0049c1314012704190049c0d340127030d0049c21dc012703670049c008c0127093b0049c1884012703590049c000c012702e30049c06740a75006d838c801b60aaa006d826e801b609b2006d826a801b609a2006d8207801b6081a006d8205801b60822006d82bd801b6098a006d820c801b60532006d8039801b610ea006d843b801b60a76006d803680b8a00ff00a1003fc012c00ff001f003fc27a400ff047d003fc002400ff02c5003fc0a3c00ff078f003fc0b2400ff02c7003fc11ec00ff0419003fc105400ff040f003fc102c00ff007f0049c0f6c0127009300bac059402eb029900bac01cc02eb010100bac1f7c02eb053d00bac0e6c02eb038700bac0a0402eb054700bac139402eb047f00bac02c402eb04eb00bac0e0402eb06f300bac074c02eb073500bac059c02eb043b00bac10e402eb030d00bac049402eb06e500bac160c02eb076700bac00cc02eb037500bac1bd409e5016783c78059e058e016781648059e03a60167814c8059e058a016782718059e082e0167820a8059e0f22016784848059e018e0167809281d9a02cb007f00b2c0f6c02cb09e900b2c11f402cb02c500b2c1e3c02cb04e300b2c0b2402cb047b00b2c11d402cb041b00b2c105c02cb041500b2c104402cb040b00b2c251c02cb009700b2c0a6c02cb03d100b2c120402cb042700b2c1e4402cb016300b2c01ac02cb057100b2c20dc02cb021900b2c1edc02cb03b500b2c05dc02cb075500b2c12dc02cb044500b2c094402cb086701984058e0ece016380668058e06ca016380b080d9a020309e90080c11f4020301ad0080c1e2c0203043903c8403360392012a8063c20dc137d009381478024e00120093800f8024e01420093803f8024e07b6009380238024e13d20093823e8024e058a009383c78024e09c6009382708024e0e32009382aa8024e09ba0093826c8024e09aa009382688024e05920093823a8024e08360093820a8024e0822009382078024e081a009382058024e010e009380788024e128e0093804b8024e0536009381e18024e07a2009382408024e084e009383c88024e0aa2009380208024e0e72009382838024e0662009381968024e05da009382678024e0992009382698024e098e0093826b8024e12320093826d8024e0dce009382958024e0de6009380478024e0e3e009384df8024e0ce6009382818024e065e009380ad8024e12f2009384bd81e72011f07190047c1554011f078f0047c002c011f091d03134021e13d2008783c78021e05920087820c8021e082a008782078021e08160087848f8021e0aca008781218021e0d1a008780f88151a00ff09e9003fc11f400ff02c5003fc1e3c00ff04e3003fc01fc010f00870047c0c94011f008f0049c031c012700970049c0a641095008f82078023e081a008f82058023e0822008f82bd8023e09f6008f82648023e0996008f82678023e13d2008f838c8023e0aaa008f826e8023e09b2008f83c78023e0592008f820c8023e082a008f81eb8023e07b2008f82828023e062e008f848f8023e0aca008f83ad8023e03e205468043c103c010f040d0043c102c010f04110043c15ec010f04fb0043c1324010f04cb0043c133c010f04d30043c135c010f04db0043c14ac010f06f30043c27a4010f07190043c1554010f04dd0043c1364010f01610043c0564010f053f0043c0c8c010f079d0043c0f5c010f06970043c1414010f06790043c09641359007f8207801fe081a007f8205801fe0822007f82bd801fe09f6007f8264801fe0996007f8267801fe09a6007f826b801fe09b6007f8295801fe0de6007f83c7801fe0e32007f82aa801fe11ba007f84f4801fe08fa007f8162801fe09ba007f826c801fe09aa007f8268801fe099a007f838d801fe0836007f820a801fe0536007f81e7801fe07a2007f8213801fe0f22007f8351801fe062a007f8020801fe1122007f80b0801fe02b2007f8191801fe12a2007f83ce801fe02ee012a8020c27a40083047d0020c1e9c0083023b0020c05ec0b5d001f80048007e0f1e001f82718007e09c2001f81478007e13d2001f838c8007e0aaa001f826e8007e09b2001f826a8007e09a2001f82668007e081e001f82068007e0816001f82088007e0af6001f820e8007e053a001f82208007e087a001f82218007e0cfa001f800f80106010e0041803f8010609f6004183a08010605d600418264801060996004182678010609a60041826b801061232004184918010611fa004180a28010609b600418373801060126004185028010601420041803080106018e004181e78010607a200418047801060d460041818a80106008200cd81958033602b200cd80ad80336024600cd819280336064600cd84fa803360fa203188063c1e3c018f04e30063c025c018f053f0063c03c40649009383c78024e0e32009382aa8024e081e009382068024e0816009382088024e0af6009384f48024e08860093803f8024e09f6009382648024e0996009382678024e09a60093846e8024e0012009381628024e09c6009381478024e0522009380298024e12a2076e803fc021c00ff0009003fc27a400ff043d003fc007c00ff0441003fc0a7400ff078f003fc138c00ff04e1003fc0b1c00ff0719003fc104400ff040f003fc103400ff040b003fc013400ff0031003fc01fc0127009f0049c026c012700a10049c0294012704bf0049c12ac012703bb0049c024c018f04d30063c133c018f04cb0063c1cec018f04c90063c131c018f06e70063c0544018f08150063c1ec4018f00c70066c032c019b01010066c040c019b02e70066c140c019b006b0066c03f4019b071f0066c033402c7072f00b1c1f8c02c7090b04a7403f600d200fd80058189a019b078f0066c138c019b024b0066c133c019b04cb0066c1324019b04e10066c103c019b040d0066c102c019b04110066c15ec019b04190066c105c019b016b0066c063c019b05490066c13e4019b01c10066c1b140e61) (ReplayFast.packedGroup 3 0x9383c78024e09c20093838c8024e0aaa0093826e8024e09b20093826a8024e081a009382078024e08160093838d8024e00da0093804b8024e0796009381eb8024e07b200938049805ee02b2017b80bd80726044a01c980ba80726038201c9822480726099e01c98286807260a0a01c98011807260ce201c983108072605d201c9800182152038309e900e0c0c1c0383067101894063e1356018f81818063e120602d680bdc002402f7016100bdc1e3c02f704e100bdc1d9c02f7036500bdc0cdc02f7037300bdc129402f7091b00bdc06fc06ad017580c4801aa012700090049c01b40127029b0049c01f4012700490049c0284012707190049c1554012704dd0049c1364012704d50049c13440127))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4e300e4c27a40393040f00e4c10340393040b00e4c10440393057b00e4c10640393041500e4c13e4039302cf00e4c13240393091f00e4c19cc039304cb00e4c03c40393030100bdc0f641351009382178024e08720093821d8024e05360093803f8024e00c2009380238024e0092009380508024e003e009384f48024e08fa009380048024e058a) (ReplayFast.packedGroup 0 0x393001f00e4c1e3c0393))))
def a10 : List (Nat × Nat) := [(15,0x1f20c005e828c08201f), (32,0x8003e41e20b8054828c132095), (54,0xf006002e41500a304e8204082031), (63,0x11f07c830014609c02080f804001f), (67,0x4001e80f105e02b414609c), (71,0xcba110051813c06002d010007402200e), (73,0x23e0f907803001720a302080f804001f), (99,0x4001c20d4067828c132091), (102,0x7f83e41780b805b828c13c036), (126,0x88014008202d010007402200e), (128,0x7c83c01780ac0518270082031), (177,0x1f20f007002f01700a304f0204082036), (178,0x14007c83c01800bc051827813808102080f8060020), (179,0x7a03c01920c005e02e014609c0488204082031), (186,0x1f20e1060028c13a091), (189,0xbf20c0057028c08203001680a404001f), (199,0x8802b814609804801c40a004f01700a404001f), (224,0x8003d01b80a304c01f8074018), (228,0x3e41e20c00518260082029010007c030010)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x293008ec11ec023b0475008ec1044023b0093008ec0474033b076700cec0894033b017500cec15c4033b083700cec1804033b01f500cec0aac033b055300cec1854033b097300cec067403ab015900eac0ba403ab088b00eac005411a9019d83c78067609c2019d8171806760702019d800a82352023b078f008ec138c023b0009008ec007c023b02c9008ec1204023b0093008ec01fc023b0059008ec27a4023b047d008ec0b14023b04e1008ec0a3c023b0419008ec105c023b00bb008ec058c023b06c5008ec008c023b028d008ec0334023b00f9008ec0584023b0881008ec21f4023b02e3008ec0a0c023b09ab008ec2794023b024b008ec2744023b05c7008ec0674042900cd83c7803360e3200cd820880336081e00cd820680336081600cd817b803360a0600cd82958033609b600cd846f80336125200cd826b803360e6a00cd8269803360a6600cd829380336099e00cd840880336099600cd837380336099204c6805dc11ec01770411005dc12cc017709e9005dc11f401770225005dc20dc01770697005dc12e40c01009384f48024e08fa009381628024e08f6009382088024e061a009380b08024e02b2009381858024e0626009381128024e0ae20093841b8024e0d2e0093825c8180200ff011d005d40166003e005984f48016608fa0059800480166051e0059803f801660126005980488016603aa0059802c80336079e00cd81e980336060a00cd818680336019a020380ac80c4a00b30009002cc0b1400b3078f002cc0b2400b309e9002cc11f400b3001f002cc11d400b30415002cc106c00b30093002cc109c00b3007f002cc075400b30203002cc085400b30553002cc15bc00b30287002cc120400b30091002cc012400b300a1002cc0a3c00b3047b002cc104400b301c1002cc016404770767011dc058c04770257011dc1b3c0477044d011dc0aac0477024d02ed401660012005984f48016608fa005980508016600fe00598049801660122005980ea801660382005981018016600b2023b823a808ee082a023b800f808ee0836023b8213808ee0f1e023b8164808ee042a023b82a9808ee050e023b8240808ee0092023b8162808ee09c6023b8147808ee08f6023b820b808ee0822023b8206808ee0816023b80ba808ee0ae2023b836e808ee0b5a023b84b9808ee0556023b8386808ee0bd2023b804b808ee10fe023b812a808ee07b2023b80d280d0200b30009002cc0b1400b3078f002cc0b2400b309e9002cc11f400b3001f002cc11d400b30415002cc106c00b30427002cc085400b30553002cc15bc00b302c1002cc120400b30091002cc051c00b30059011dc1384047709bb011dc10340477040f011dc102c0477071b011dc0a4c0477047b011dc11dc04770411011dc1e2c04770599011dc22dc047705dd011dc1164047705cb011dc12e4047702bd011dc235c04770103011dc26e404770499011dc0e7c04770313011dc21e404770855011dc222c047703d30403408560f1e02158164808560902021584f48085608fa021581628085608f20215823a80856094202158115808560b1a0215810a817d2040701d50101c007c0407078f0101c0b24040700930101c12040407007f0101c27a40407047d0101c0024040702c50101c138c0407028f0101c11d40407040b0101c08dc040704450101c08ac040702150101c080c047701f5011dc0f3c02c50237811381852045709e90115c11f40457078f0115c0b24045704170115c1054045706ad0115c079410c1020380048080e13d20203823e8080e01420203803f8080e0126020380488080e03aa020380e08080e003e020383c78080e0592020382408080e00fa020381628080e09c60203823a8080e08160203810a8080e0b9e0203830a8080e0406022b845a808ae078a022b830b808ae03ea022b804b808ae0ece022b814c808ae0e96022b81358236a042b09e9010ac11f4042b02c5010ac1e3c042b02c9010ac11ec042b0475010ac1044042b040b010ac0884042b0225010ac089c042b044d010ac1d9c042b08b5010ac09340c2d0203800f8080e0f1e020381648080e0902020384f48080e08fa020380048080e058a020382718080e051e0203823a8080e08160203830a8080e116a0203830b8080e057a020380fa8080e0ece020380b18080e049e02038011801d203eb047b00fac104403eb057100fac20dc03eb0215030040706058a01c184f480706061a01c180b08070602b201c1829f80706061601c181eb80706044a01c080eac27a403ab047d00eac01fc03ab009300eac024403ab001f00eac002403ab02c500eac1e3c03ab04e300eac07c403ab01d500fac213403d101f184f4807c608fa01f183c7807c6059201f18206807c6081601f181e9807c607a201f183d4807c605fe01f184d2807c6047601f182d6807c603ca05ae80eac1e3c03ab04e300eac03c403ab001f00eac0b2403ab009300eac120403ab09e900eac11f403ab007f00eac024403ab00a100eac002403ab02c500eac1c6403ab055500eac137403ab047b00eac104403ab009700eac0f5c03ab03d900eac0c0403ab073b00eac0d0c03ab01d500f8c1c3c03e3044d00f8c20e403e3025102ed4024e00fe009380508024e003e009384f48024e08fa009380048024e058a009383c78024e09c60093838c8024e0aaa0093826e8024e05360093821d8024e0872009382178024e012601f18078807c6012e01f181ec807c603d201f18180807c603aa073a80f4c27a403d3047d00f4c1e3c03d302c900f4c11ec03d3047500f4c106403d3041500f4c104403d3040d00f4c102c03d3091f00f4c159403d3024300f4c165403d3022100f4c114403d3022700f4c154403d3044d00f4c23dc03d3020f00f4c075c03d3023902df403c613d200f1814c803c6109600f080eac0f2c03ab03c500eac01f403ab004900eac136403ab04d500eac133c03ab050d00eac134c03ab002300eac1b3c03ab065d00eac01d403ab02ab00eac13a403ab02bd00eac08e40bbd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x11d8147804760592011d823d8047608ee011d823a804760836011d820a804760822011d8207804760816011d824080476084e011d808e8080e033a020380ea8080e088a020383548080e0c2e020381158080e041e020380f48080e089a020381108080e0e1e020382e78080e04ae020382398080e0d06020382bf8080e13c6020382f98080e0ce6020382c78080e0be2054280eac089c0ca1019d84f48067608fa019d83c7806760592019d823a806760816019d8112806760ca2019d80fa81112023b0415008ec27a4023b047d008ec007c023b041b008ec109c023b078f008ec0b24023b0481008ec01fc023b0009008ec0b14023b04e3008ec1384023b040d008ec103c023b040b008ec1c6c023b) (ReplayFast.packedGroup 2 0x85613d2021580ea808560f1e021582718085609c20215814780856081e02158205808560b9e02158101808560ce6021583f6808561356021581468085608e60215831c808560a3a0215812c8040a040705f103fe40476003e011d84f48047608fa011d800480476058a011d83c78047609c6))))
def a11 : List (Nat × Nat) := [(44,0x8f83e41800a302080f804001f), (63,0x1f20bc051810407e01f), (73,0x3e41e00d406782f014609d04c0204082018), (93,0x10007f83e41c20d406782f014609d), (102,0x4781fe0e006a028c134060027808003e016), (120,0x1f20f1067828c082031), (142,0xf906002e014609d04c010404001f), (206,0x10007c83c41c20d406782f014609d), (224,0x14007a03c01800a304e826010204101f00e0040018), (234,0x4001fa0f4078833417809d), (244,0x2000f9078833c1780ad054028c13a098), (248,0x8003e41e20b80518260082039), (250,0x8003e41c20dc06a033c1920a3), (257,0x7003701980c005e02b013c09d04c0250120084), (266,0x8f04001e80f107003701800bc056028c13a09804a00f804001f), (277,0x10007c83241520a3), (283,0x2000fd07a033415a09d)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1103e7403860f1e00e182718038600e600e1807880386003e00e1803f8038613d200e1823e80386005600e183c880386053600e181ed80386012e00e1804d80386001200e1816280386010e00e1821c8038609c200e181858038605fe00e1818080386039200e1800a8038601c2019d80058189a023b078f008ec138c023b00f1008ec007c023b007f008ec0164023b04e1008ec0b1c023b0719008ec008c023b06c5008ec2264023b03bd008ec00cc023b002f008ec0ea4023b0757008ec0074023b063b008ec2064023b00f9008ec140c05cd001d83c78007609c6001d8270800760822001d820780076081a001d8205800761356001d800e804760ce6072a8039c007c00e709e90039c11f400e7002b0039c1e4400e7042f0039c01fc00e700590039c002400e7078f0039c138400e70073008ec1d9c023b023f008ec03d4023b00cd008ec1b14023b028d008ec00c4023b01bf008ec0dd4023b016101b940336061a00cd80b080c2a012701d70049c083c0c0900738206801ce051e0073800f801ce13d20073823e801ce0056007383c8801ce085e00738342801ce001200738162801ce0f1e00738271801ce05920073823d801ce08ea00738208801ce081600738035801ce0b5200738103801ce00e60093834b8024e045a009382b38024e0972009382268024e0dba009381268024e088a009380eb8181200e7001f0039c27a400e7047d0039c00ac00e707910039c10bc00e7007f0039c016400e700090039c0b1400e7078f0039c138400e702c70039c104400e7040f0039c103400e7040b0039c040c00e700930039c12ac00e7063b0039c033400e701590039c01cc023b032b008ec0c4c023b036b008ec2264023b0057008ec0ea4023b08a5008ec133c023b04c7008ec132c099100cd84f4803360f1e00cd823d80336073600cd81928033609ca00cd83bc80336006600cd82758033606ea00cd8379803360dea00cd82958033609e600cd849480336129607348049c01b4012701590049c0c340127002301b3401b60626006d801180daa0057001f0015c01fc005700590015c27a40057047d0015c00240057078f0015c13840057011d0015c107c0057029b0015c10e40057042f0015c06740057006d0015c024c0057002b0066c040c019b07670066c05d4019b06d50066c2754019b02810066c029c019b00150066c1f04019b06270066c026c019b01c10066c008c019b036b0066c056406cd00a781718029e02b202e88015c0854005700930015c00240057011d0015c10e40057019d0015c01b40057042f0015c0a6c0057001f0015c01fc005700590015c27a40057047d0015c0b140057078f0015c138c005702c90015c0b1c005707190015c15540057047b0015c11dc005704750015c10440057023b0015c06fc005700cd0015c02ec005704b90015c074c005708dd0015c252c005705990015c134c005705330015c0e8c005705df0015c1cc4005703d70015c00e4005707050015c0af4005700970015c00ac014f00a7044340336001200cd83c78033609c200cd838c80336047e00cd812780336061600cd828180336004600cd829580336129600cc8127c0024049f078f0127c1384049f09e90127c11ec049f00f90127c0584049f039b0127c0c34049f03750127c1394049f00230127c0f5c049f00390127c13ac049f07c10127c025c049f06f30127c0b8c049f009d0127c13cc049f08430127c21bc0e69023f81b3808fe02c20364810ac024c042b0009010ac0474042b0439010ac0674042b006d010ac1034042b028f010ac10bc042b0685010ac0a6c042b001f010ac01fc042b0059010ac27a4042b047d010ac0b14042b078f010ac138c042b04e1010ac1c64042b0555010ac1374042b04d9010ac1354042b04ab010ac0854047f023b011fc06fc047f0227011fc0f5c047f0097011fc026c047f00a9011fc08e4047f02c1011fc1b84047f0305011fc1434047f0367011fc1124047f0161011fc05d406c9023984f4808e608fa023983c7808e605920239823d808e608ea02398208808e60816023982e7808e60ade02398228808e6088a02398226808e6096602398107808e603ae0239812681812037f09e900dfc09641359009380ce8024e023a009382178024e003e0093803f8024e00b2009384f48024e08fa009380048024e058a009383c78024e09c6009382708024e051e009381648024e081e009381468024e042a0093811c8024e04760093828e8024e0ada0093812c8024e094a0093834e8024e037e00938049808fe1356023f8362808fe136a0364811dc08840477025702e7408e613d202398207808e6044a0239834b808e60ce2051c810ac007c042b007f010ac0164042b0009010ac1e3c042b04e1010ac040c042b0767010ac18e4042b0175010ac0054042b02e3010ac056405d1019d808e80676085e019d821c80676083e019d800f8067600fe019d802c8067613d2019d823e806760012019d8162806760f1e019d82718067609c2019d8164806760e32019d82aa80676081e019d8206806760816019d8208806760af6019d823a8067603aa019d80f480676033a0215822280856127a0215822880856089e0215826980856042a023983ae808e6099e02398398808e60b1e02398265808e6097602398264808e6051a02398362813e2033b078f00cec138c033b000900cec0b14033b001f00cec0474033b043900cec07a4033b042f00cec107c033b007f00cec0164033b09e900cec11f4033b04e100cec0a3c033b02c900cec0b1c033b071900cec11ec033b041100cec1034033b040b00cec074c033b023900cec0804033b019d011dc085404770221011dc1134047702a9011dc083c047701d7011dc177c047705bf011dc093404770595011dc040c04770673011dc26ac0477060b011dc18ec04770639011dc0a34047701b1011dc089c047707b1011dc0b9c047706f3011dc140c0477015b03ce4089e060e0227801180d720363078f00d8c106c0363041900d8c15b40361) (ReplayFast.packedGroup 3 0x4110070c15ec01c304fb0070c0c5401c303170070c132401c3017b026540046003e001184f48004608fa00118015800460f22001182178004600fe0011802c800460f1e00118270800460e32001182aa8004609ba0011826c8004609aa0011826880046099a0011820780046081a00118205800460822001182bd80046002200e1807a81a8a0023078f0008c138c002300730008c03c4002300090008c0b14002309e90008c11f40023001f0008c00ac002300870008c1e440023042f0008c10e40023029b0008c01fc002307190008c1554002303db0008c025c0023009f0008c0274002300e10008c0efc0023011d0008c1cc4002303310008c0d94002303410008c134c0023093f0008c1f740023))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xcb81ed8032e134e00cb80bd8032e099600cb82648032e098e00cb81428032e039200cb81df8032e00fe00cb814d8032e012e00cb80528032e013a00cb802c8032e09c200cb84d58032e132200cb81638032e004600cb83628032e10fa00cb802b8032e0c4200cb80178032e019600f58397803d60752097e8070c103c01c3040d0070c102c01c3) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xcb80398032e005600cb80088032e00d600cb82d48032e0ce600cb800f8032e13d200cb823e8032e0f2200cb821c8032e001200cb81628032e010e00cb80788032e01c2) (ReplayFast.packedGroup 0 0x32e051e00cb83c78032e09c6))))))
def a12 : List (Nat × Nat) := [(8,0x7c83801800a304c010404001f), (14,0xf1060028c03e012008003c014004), (21,0x7c830014609d04c010404001f), (54,0x3f816c0a304c01f803e017), (57,0x7c83c01800a304c010404001f), (73,0x3e41ec0de06b833c192096), (83,0x3f81e00a30480204082010), (101,0xf9060028c13004101b80a404001f), (102,0x3c01c00a304c0204082018), (112,0x30015c0ac054028c138041018008003e01c), (216,0xbe05e02ec14609a), (223,0xff05e02ec14609a), (275,0x2e816c0a304c00e803e017), (284,0x10007f83e81f20da06782f0146096), (285,0x4001fe0fd07a036c17809d)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9c5002cc247c00b30209002cc091c00b3052b002cc252c00b304b3002cc010400b304a1002cc05bc00b30211002cc076c00b301e3002cc02d400b3044d002cc1fb400b305fd002cc095c00b3047100a54010613d2004183c78010605920041823b8010608ea0041820580106088a004182cb8195a003f09e9000fc1e3c003f02c9000fc11ec003f0475000fc1044003f040b000fc277c003f0571000fc20dc003f0769000fc180c003f033f000fc088c088900118147800460022001f81488007e00d600448008c007c002309e90008c11f4002300090008c0b140023028f0008c1e3c002302c90008c11d40023041b0008c1064002304150008c103c0023040b0008c00440083043b0020c0244008304270020c033c00830041002cc0a6400b30101002cc1f7c00b3053d002cc154c00b3016702a340106051e0041800480106058a0041800f801060022004180678010613d20041823e801060876004180488010610a20041803f8010600b2004183c78010609c60041827080106008200f1814a803c602ca00f1804d803c6014a00f18070803c6094200f18078803e600ae00f98081803e60ece00f98063803e613aa00f98053803e60f8600f9800a803e60c7200f98313803e610a600f983a0803e6001a00f981c3803e602b2038c8078c002401e3001f0078c0a3c01e302c50078c033c01e302950078c038401e3078f0078c0b2401e3043b0078c27a401e3047d0078c086c01e305af0078c077401e301e70078c078401e300910078c214401e304e30078c138401e3047b0078c104401e3040d0078c112c01e300f1007cc058c01f30767007cc15fc01f304b3007cc095c01f30677007cc173c01f305b9007cc119401f305a5007cc03d401f309ab007cc270401f30813007cc0d6401f3016101ab403d6049600f580b5807f201e309e90078c11ec01e304110078c15c401e3021d03db40386082a00e184f48038608fa00e1820d80386087600e1821380386058a00e183c780386059200e1823a803860aa600e1845b803860ade00e1838a80386043200e1812b81d9a019f04150067c27a4019f047d0067c106c019f043b0067c109c019f00910067c2144019f078f0067c138c019f02c90067c11ec019f04750067c1044019f040b0067c1544019f001d0067c154c019f06510067c0904019f01eb0067c087c019f07cb0067c1134019f00570067c176c019f02510067c117c019f01f90067c116c019f01690067c182c019f02490067c1b6c019f019700fe40076043606a8800cc1e3c003304e1000cc005400330019000e4032e028a00cb82db8032e0e3200cb82aa8032e0f1e00cb848c8032e082200cb82078032e081a00cb82058032e0dce008c8020c1054008309e90020c11f40083001f0020c106c008300110020c10ec008304270020c02440083007f0020c0164008300090020c0b140083078f0020c138c008304e10020c1c64008305550020c1374008304d90020c1354008304d10020c033c008300cb0020c010401c306730070c0c5401c307390070c141c01c302d30070c133c01c304c90070c005401c304d30070c131c01c3014500464032e082a00cb84f48032e08fa00cb800f8032e083600cb80088032e087600cb82138032e10a200cb80048032e058a00cb83c78032e09c600cb81648032e081a00cb82078032e081600cb838d8032e08f600cb823a8032e082e00cb82088032e019600e1803580386043200e182b880386106e00e180bb803860dba00e18300803860aa600e1810e8038610ce00e1802b80386067200e180ac82152019700110065c10ec0197001f0065c00240197028f0065c1e3c019701630065c15fc019500cf820a8033e13d200cf823e8033e003e00cf820d8033e002200cf821d8033e084e00cf84288033e001200cf81628033e0f1e00cf82718033e051e00cf80158033e019e00e180b1803860afe00ca8067c0a3c019f078f0067c138c019f00090067c0b14019f00110067c007c019f08510067c1054019f09e90067c11f4019f041b0067c10ec019f04270067c00ac019f04e10067c26ac019f00910067c01fc019f00590067c1c64019f05550067c1374019f04d90067c1354019f04d10067c021c019f00410067c0384019f07390067c141c019f03370067c133c019f04c90067c03e4019f04d30067c131c011900cb820a8032e13d200cb823e8032e003e00cb820d8032e002200cb821d8032e084e00cb81438032e012200cb84288032e00fe00cb80048032e058a00cb81478032e0f1e00cb81648032e08ea00cb820b8032e081a00cb80b28032e0ece00cb804f8032e00ae00cb82258032e04ae00cb833b8032e0b9e00cb82b78032e055e00cb82348032e0aa600cb80df8032e10ce00cb81998032e0d6203148039c106400e704150039c103c00e7040b0039c151c00e705eb029e4015e0876005784f48015e08fa0057823d8015e0822005783e58015e089a005781268176a0057043b0015c27a40057047d0015c1e3c005702c90015c11ec005704790015c11dc005704750015c10440057040f0015c1034005702190015c031c005705710015c20dc005705db0015c1b74005705ed0015c1804005705530015c0874005704b70015c1aa4005701d70015c147c0057024d0015c17dc03f90011800f8004600fe0011802c8004613d20011823e80046001200118162800460f1e001182718004609c200118147800460056001183c8800460872001182178004600e6001180438004601e2001180088015e00d6005782d48015e0ce6005780708015e01960057839c8015e06620057817f8015e00ae04ce8065c0a3c0197078f0065c138c019700730065c00ac019700110065c01ac019705a90065c19cc0197001f0065c27a40197047d0065c1e44019704390065c0024019702c50065c021c019700f10065c0384019703db0065c269c0197042f0065c01fc019700590065c13840197017b0065c132c019704c90065c131c019700cb0067c1cc4019f04d30067c0514019d) (ReplayFast.packedGroup 3 0xf980e9803e60a5600f98494803e60e6a00f98293803e608f600f98208803e609c600f98259803e609b600f9826b803e609a600f98267803e6099600f9846f803e60de200f98147803e613d200f984a9803e60c7200f98420803e6051a00f98221803e6082600f980c1803e602de00f9805a81fb201e303d10078c1e3c01e304e10078c124401e3097d0078c0294012d0059838c801660de6005982818016602be07808029c004400a700090029c0b1400a7078f0029c138c00a704e10029c0a3c00a709e90029c0b2400a707190029c11ec00a704190029c105400a704110029c0a4400a70053002cc007c00b3076f002cc1e1c00b30771002cc1dd400b3078d002cc140c00b30443002cc104c00b3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xf98271803e60eea00f98123803e600a600f98162803e609c200f98339803e60d4a00f984d5803e6135e00f98397803e60e7200f98044803e607a200f98078803e602be00f98080803e6012e00f98050803e6132600f9807c814b2020309e90080c1064020304150080c0a74020303d90080c247c0e7500f983c7803e609c200f98163803e60592) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xf98004803e6002200f9802c803e60a5600f98494803e60e6a00f9826d803e609ae00f98269803e6099e00f98265803e6099200f98263803e611be00f98378803e60f1a) (ReplayFast.packedGroup 0 0xf983c7803e6058e00f98164803e603a6))))))
def a13 : List (Nat × Nat) := [(8,0xf9060028c08201f), (12,0x3c41800a300f804801e004), (14,0x1fa0f90788324132095), (15,0x2000e1067828c14004f), (21,0x2000f9070835019e0ae0518278132095), (32,0x10007c03c41dc0d406783201500a3), (41,0xc0051810404201f), (43,0x4001fe0f906d0350146099), (44,0xdda0f8070028c102041), (57,0x1e00cc06002f015c0ad054028c138090), (101,0x65d2c0047814604f01f008003e01d), (103,0x8003e41e20c005e028c13c099), (112,0xf907803201780a80518264102041), (120,0x1f00c005181e008203e01800bc052020), (122,0x7f83781a00cf065031815e091), (124,0x3801920c0051824408201f), (128,0xbf00f1051824408203d)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x41100c1c15c4030701ff00c1c13840307000900c1c0b140307001f00c1c014c0307028f00c1c27a40307040f00c1c10340307040b00c1c15ec0307041b00c1c10640307018300cec06740383056d00e0c10f4038309ad00e0c06bc0383029f00e0c067c0383060100e0c0aac0383017d00e0c082c0383070300e0c0c4c038304ff00e0c17ec038308d9027d4067e13d2019f82078067e044a019f810e819e2033b079d00cec1bcc033b052b00cec136c033b04d700cec134c033b04cf00cec132c033b04c900cec0bf4033b078f00cec0b1c033b02c900cec05ac033b04a100cec0e34033b00b300cec0064033b04e100cec040c033b047b00cec138c033b00f900cec1044033b01d300cec15c4033b01ff00cec014c033b000900cec0b14033b09e900cec103c033b040d00cec102c033b057b00cec0dec033b008500cec0654033b060100cec0894033b021d00cec13ec033b081500cec012c0b010195807c806560f1e019582718065602d6019580ff80656058e019581648065603a6019582708065600120195816280656003e019580be8065603c6019580b080656053205b080c1c0bf40307078f00c1c0b1c030702c900c1c05ac030704a100c1c0e34030700b300c1c00640307079d00c1c1bcc030704e100c1c040c0307047b00c1c138c030700f900c1c1044030701d300c1c15c4030701ff00c1c0024030702c500c1c007c0307005300c1c27a40307047900c1c05fc0307067b00c1c0dec0307021d00c1c02140307060100c1c05f4030701e300c1c05840307029902d8405fe0582017f8295805fe09b6017f826b805fe09a6017f8267805fe0996017f8264805fe0f1e017f8163805fe0592017f80e9805fe0162017f839a805fe051e017f84f4805fe081e017f8206805fe0816017f8208805fe0af6017f821e805fe04b6017f8381805fe09e6017f8300805fe017a017f8157805fe044a017f827d805fe02d2017f8019805fe053e017f835a818e202d700f900b5c004402d7000900b5c0b1402d7028f00b5c1e3c02d7016b00bfc05dc02ff017b00bfc252c02ff083b00bfc14ac02ff015700bfc1e740de5017b83c7805ee09c2017b8271805ee003e017b84f4805ee0592017b823d805ee08f2017b823a805ee0822017b8205805ee0ae2017b841b805ee088a017b81da805ee0446017b836e805ee0b9a017b8225805ee108a017b833d805ee0d42017b8210805ee1072017b8020805ee13d2017b821e805ee0482017b83c7805ee09c6017b8270805ee03e6017b8124805ee0bc2017b8305805ee0362017b80bf805a202ef075f00bbc0e8402ef015d01cf405ae01f2016b8029805ae0022016b8004805ae058a016b83c7805ae09c6016b8270805ae13d2016b8164805ae081e016b8206805ae0816016b8208805ae0af6016b823a805ae0832016b820a805ae045a016b80bb805ae106e016b8222805ae02d6017b81da805ee048e017b8125805ee02ce017b84d5805ee0de6017b8295805ee0de2017b826d805ee11be017b8494805ee09ae017b839a805ee09a6017b8267805ee0e5e017b8265805ee07fe017b8044805ee0992017b8263805ee09f2017b84c9805ee07a6017b8050805ee012e017b814c805ee1216017b822081f7a02ef078f00bbc0b2402ef094b00bbc1aac02ef052b00bbc059c0de5016b83c7805ae09c6016b807c805ae045a016b8008805ae0012016b8162805ae051e016b84f4805ae0592016b823a805ae0832016b820a805ae0816016b841b805ae088a016b81da805ae0dba016b82e6805ae08b2016b82ea805ae0b46016b812c805ae053e016b8020805ae02ce016b8379805ae02c2016b814c805ae02d60177843a805de088207de80b5c1e3c02d704e300b5c103402d7040b00b5c25d402d7077700b5c16b402d709e503044059e08f6016783c08059e02ba016781cd8059e09ca04ea80b0c014c02c3078f00b0c138402c3040f00b0c103402c3040b00b0c104402c3057b00b0c14ac02c306f100b0c136c02c308df00b0c24a402c304d700b0c1cd402c304d300b0c1ccc02c304cf00b0c0f5c02c304cb00b0c132402c304c700b0c13e402c306e700b0c0f4c02c3099300b0c0284012d004182058010608ea004183c7801060592004182228010613d200418020805860cae016180ca818a201f30011007cc002401f302c5007cc1e3c01f304e3007cc27a401f302c9007cc11d401f3040b007cc1dd401f3078d007cc091c01f30059007cc14ac01f300f900b0c252c02c3044500b0c010402c3065700b0c06540c5100f98004803e6002200f9802c803e60a5600f9826d803e609ae00f983c6803e60f1e00f98271803e60eea00f98123803e6058a00f984f4803e6059200f98163803e608f600f98208803e603a600f98259803e601f20161814f80586010a016182d08058604b20732807cc002401f30011007cc016401f3052b007cc136c01f304d7007cc134c01f304cf007cc0a3c01f3078f007cc138c01f302c5007cc1dd401f3078d007cc03e402c3015f00b0c1cec02c303d900b0c091c02c3020100b0c08f402c304e100b0c132c02c304c900b0c131c02c3071f00b0c25ac02c3040d00b0c103c02c3041100b0c102c02c306f100b0c237c02c306e700b0c014c02c302a100b0c1f6c02c3011d00b0c189c02c3004700b0c026c02c302c700b0c0b2402c301d300b0c24a402c3073500b0c15ec02c3099300b0c025c02c304f900b0c0f5402c303d100b0c1e8c0679015f823d8057e0822015f83c78057e058e015f81648057e03a6015f82598057e0402015f82508057e048e015f84f48057e08f2015f82078057e081a015f82058057e0882015f84258057e0486015f83688057e033e015f83468057e03ba015f82f68057e0a8e015f80fe8057e0a3e015f82378057e04420586808ec136c023b04d7008ec134c023b04cf008ec132c023b04c9008ec27a4023b040f008ec1034023b040b008ec1044023b057b008ec0a04023b000f008ec1d8c023b073b008ec1e9409f5) (ReplayFast.packedGroup 3 0x1c180508070612a604fa80d2c27a4034b029900d2c212c1215019d83c78067609c2019d80818067608f6019d8271806760822019d8163806760592019d80e9806760ae2019d80ff80676003e019d81478067613d2019d823b806760836019d820c80676082e019d8206806760ada019d821e8067602fe019d84d680676035e019d80cf806760c16019d8300806760c22019d82bf806760dda019d837780676084201a480c1c1e74030706f300c1c14ac030704db00c1c135c030704d300c1c133c030704cb00c1c13240307078f00c1c0b1c030702c900c1c05ac030701d300c1c12840307038d00c1c02c40307073500c1c0bf4030700b300c1c0064030703a500c1c11ec030704e300c1c03e40307))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x89820680226081600898208802260af6008980ab8022607aa0089817e802260f3a008981c6802260de600898059802260162008982958022600320089839a8022609b60089826b8022609a6008982678022609960089826480226030600898124802260e5e0089804480706033a01c181bd8070607ae01c180d28070602c201c1804b80706030e) (ReplayFast.packedGroup 1 0x2260f1e00898163802260592008980b58022603a6008982508022609c200898271802260012008981628022601f20089800f8022600a60089800880226081e))))
def a14 : List (Nat × Nat) := [(32,0x8003e01e20ee06a033c1900a3), (68,0x3f81e20c005181e408201f), (124,0xe0060028c08201f), (142,0xd5c0f1051813402200d), (175,0x10007f83c419e0c9056828c13c090), (176,0xdd80d406002e814609802080f806001f), (179,0xe820f8078028c102041), (181,0xc8060028c08201f), (187,0x1fc0f8078028c102041), (189,0x2000fe07c03c41c20d4064030014609e), (191,0x1bb02000fb07083781a00c905d828c0bc04f026808003e00e), (202,0xdd80f107703641800ba051810407c01f), (206,0xdd810007f03e01c20c906002ec15c0a3026808003e00e), (207,0xe106e828c13c09b), (210,0xc680f1057028c082031)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5382b88014e03fe005381628014e003e005380298022613d2008982bd80226082e0089820a802260ada008980428022601120097825b8025e09fe009783008025e0556009780be8025e03ca009780f18025e09f2009780b08025e1032009780128025e11b20097814c8025e0092009782ff8025e09f6009782f38025e031207208044c02140113040d0044c103c011304110044c102c011300090044c0044011300190044c059c011306f30044c1bc40113078f0044c14ac011308df0044c1384011304db0044c135c011304d30044c133c011304cb0044c1324011304c70044c1b9c011302c70044c0b240113016b0044c074c011309290044c1cd40113047b0044c138c011300f90044c15c4011301ff0044c014c011302c50044c27a40113057b0044c112c0113020b0044c13cc011306010044c1ec4011302250044c012c01130581027d4006608f6001983c78006609c60019807c80066082200198163800660592001980b58006603a6001982b88006603fe001982508006600a600198008800660012001981628006609c200198147800660e320019823c8006608ee00198207800660112001981238006602fe0019800c8025e010a009781eb8025e0152009782ea8025e0b420097815e8025e03520097833f8025e0c12009782258025e03ae009783398025e0a3e0097811e8025e03fa009780c38025e0506009780cb8025e0a56009782d88025e0de60097815a8025e0f02009781ea8025e012e01718050805c6027a017183d8805c60e02017181f1805c607be06468054c0064015303d70054c02140153028f0054c0024015302c50054c0044015300f90054c1e3c015304e30054c05ac015301ff0054c11ec015304110054c0b1c015302c90054c074c015305710054c0224015302470054c05fc015304a10054c13840153001f0054c014c015309e90054c11e40153040f0054c0b04015302570054c1c0c0153044d0054c147c015306010054c075c015301fd0054c0abc015302250054c098c015302650054c0984015302830054c1574015309970054c021c015302990054c05c4015305e30054c065c015305a30054c094c015301870054c060c015303610054c152c015309470054c02a40dc10187807c8061e13d20187823d8061e0f1e018782718061e0822018781638061e0592018780b58061e03a6018782b88061e0012018781628061e03fe018783818061e0c02018781128061e07ae018780428061e00a6018782078061e081a018782058061e0af60187826d8061e09ae018782698061e099e018783988061e0996018784a38061e09920187804f8061e0b0204fa80c1c1e3c030702c700c1c0b24030700b100c1c02cc0307071900c1c27240307070100c1c2814030700bd00c1c00e40d6900198147800660012001981628006600220019807c800660f1e001982718006602d6001980ff8006608f60019820880066058e001981648006603a6001982b8800660112001981238006602fe001982508006609c20019800f8006600a6001984f4800660e32001982aa8006609ba0019826c80066081e00198206800660816001982bd8006608f200198399800660a0a001981b78006605e60019826b8006612320019847e80066028a001982678006609b60019800c8060e0996018382788060e0992018382638060e0306018781608061e04ae018783818061e089a0187828f8061e09ea018783008061e03ae018780fe8061e017a018781578061e044a018781318061e04ca018781308061e09f6018784cb8061e010e018780198061e0532018780b88061e0e760187835b8061e011e071e80c1c0a3c0307000900c1c0b140307001100c1c03e40307078f00c1c138c0307016b00c1c07fc0307047b00c1c1044030702c700c1c0b24030701d300c1c15c40307008900c1c091c0307017f00c1c1c640307055500c1c1374030704d900c1c1414030704cf00c1c132c030704c900c1c131c030702f300c1c1ccc0307091900c1c0064030704d700c1c136c030704e100c1c0514030708fd00c1c12840307036f00c1c014c030709e900c1c103c0307040d00c1c102c0307057b00c1c11dc030705d500c1c1684030701a900c1c0a7c0307067f00c1c123c0307060900c1c1c040307060100c1c19cc030702af00c1c08940307071f00c1c13ec0307000d00c1c0f6c030700330458405fe13d2017f83c7805fe0ada017f821e805fe04b2017f80df805fe094a017f82ea805fe033e017f80de805fe091e06008044c11ec0113078f0044c138c011300f90044c1044011302c70044c0b240113016b0044c074c011305710044c07fc011304a10044c014c011300110044c0024011302c50044c1384011309e90044c106c011304190044c040c0113008900bfc124402ff02fb00bfc1e0402ff03a100bfc0e2c02ff06f300bfc022c02ff00b300bfc14ac02ff001900bfc136c02ff04d700bfc134c02ff04cf00bfc132c02ff04c900bfc131c02ff018300bfc15b402ff043d00bfc05fc030f019d00c3c26b4030f01af00c3c19cc030f024900c3c0a34030f01bb00c3c1c7c030f023d00c3c19a4030f073100c3c0284128d018380088060e0112018383c08060e0de6018382958060e09b60183826b8060e09a6018382678060e0996018382648060e098e0183817d8060e0f1e018381638060e0592018380b58060e0942018381c58060e01660183800c8060e0742018380458060e0922018382708060e02060183823d8060e09c60183807c8060e0822018380e98060e0ae2018380ff8060e0012018381628060e003e018380298060e0e66018380c18061e0ce6018781248061e0e3e0187811e8061e032a0187808e8061e02c2018783008061e030e01c1815780706125e032880c1c00440307008900c1c1e04030706f300c1c14ac030704db00c1c135c030704d300c1c0e840307008b00c1c1e3c030702c700c1c0b240307016b00c1c074c0307005300c1c1cbc030701a500c1c03c40307016100c1c1e8c0679) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x8f5000cc12bc003304a1000cc1c6400330555000cc1374003304d9000cc1354003304d1000cc133400330417000cc1054003306cb000cc24cc00330011000cc073c003301cd000cc071c00330969000cc062c00330909000cc2824003309ab000cc279c0033031b000cc0ccc00330733000cc14140033036f000cc0bcc003302d9000cc0c1c00330983000cc0d4c003303db000cc0efc0033000d000cc0514003304cf000cc0364003309ed000cc25e41209001184f480046067e07688004c0a3c001309e90004c1e3c001302c90004c0b1c0013040f0004c10340013040b0004c10440013057b0004c11ec001304e10004c138c001300090008c0b1400230011000cc03e40033001f000cc05ac003302a1000cc074c003301ff000cc15c4003300190029c059c00a701770029c1bcc00a7052b0029c136c00a707db0029c135c00a704d30029c133c00a704cb0029c132400a700530044c1ccc011305330044c10f40113017f0044c0a340113019f0044c1294011306010044c06f40113026d0044c05f4011303b10044c1cc4011304f90044c227c09f5005382068014e081e005382088014e0816005380048014e00220053800c8014e02ce005383798014e0de2005383c78014e0a560053846f8014e09c20053826d8014e09ae005382698014e099e005382658014e0992005382638014e0dce005381638014e0592005380b58014e03a6005384948014e0e6a005381d28014e08f6005382718014e01f2) (ReplayFast.packedGroup 1 0xcc10340033028f000cc1e3c003302c7000cc0024003302c9000cc0b2c0033040f000cc1044003309e9000cc09f40033))))
def a15 : List (Nat × Nat) := [(4,0x60028c08201f), (8,0x4001c20de06803241460a0), (12,0xe106f03401920a3027810407401f), (191,0x2000ff07c03b81c20de06802ec14609e), (193,0x6af06b828c13807a02e013c09a03e01d808003e00e)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x970054c06c4015304a50054c202c0153096f0054c0a34015305c50054c0b04015304470054c115c0153045b0054c1174015305c10054c2124015302a50054c1224015308350054c12c4015309b90054c12bc015307b90054c26ac015309130054c02a401730421005cc10940173047d005cc15ac01730a09005cc207401730177005cc0a0401730933005cc18e401730047005cc051c01730627005cc18fc05d100a98004802a6081a00a98147802a60f1e00a98163802a6059200a98165802a6081e00a980c5802a613d200a98112802a604fa00a982e0802a6106a00a98257802a608ee00a9823c802a6091200a98258802a60f7200a984d5802a6137600a984dc802a608ea00a9820b802a6081600a984b6802a60ca600a9831c802a6056e00a9832a802a60b1a00a98093802a6028e00a98222802a603c200a9834f802a6108e00a980bb802a60c7e00a984e680e7a012f09e9004bc0894012f047b004bc11e4012f0411004bc103c012f099d004bc1a1c012f060f004bc15cc012f0425004bc02240b9d003d800c800f60562003d8004800f613d2003d813e800f6051e003d838c800f60aaa003d826e800f609b2003d83c7800f608f6003d823c800f60822003d8207800f6081a003d8205800f613ce003d8399800f60a0a003d8179800f60636003d846e800f61232003d8267800f6009a003d82b9800f60996003d81bd800f60992003d8045800f60246003d8263800f60dce003d8065800f60092003d8069800f6028e003d801e8025e09d2009780298025e092a0097823e8025e086a0097830b8025e01120097822d8025e096e05888044c11ac0cf5005380ab805ca007b0719001ec1554007b04dd001ec1364007b0505001ec133c007b04cb001ec1324007b04c7001ec1e3c007b0733001ec248c007b0475001ec135c007b04db001ec14ac007b04f7001ec0b1c007b02c9001ec0b2c007b09e9001ec09f4007b043f001ec103c007b040d001ec102c007b0411001ec15ec007b08e7001ec2484007b00b9001ec2474007b00b7001ec0dd4007b069b001ec1c7c007b01a1001ec12f409f1001980048006613d20019813e80066087e00198147800660f1e0019816480066058e0019823a8006608320019820b80066082a001982068006608160019800c800f6007a005382b08014e088a005381118014e0afa005381488014e039e005380e68014e038e005380c98014e0322005380c58014e1302005383ef8014e0b5a005384f38014e1412005381a18014e0b3a0053818d8014e06da0053816c8014e060e005381998014e07a60804801ec0064007b0009001ec27a4007b027d001ec10fc007b078f001ec0b24007b0475001ec102c007b003d0029c014c0113018b0044c0894011305c30044c113c011304450044c07bc011301ed0044c15ac0be9005381528014e0f1e005381638014e0012005381648014e0596005384f48014e04fa0053821f8014e051e0053838c8014e0aaa0053826e8014e09b20053823d8014e08f20053823b8014e08ea0053820c8014e13ce005383998014e0a0a005381bb8014e0636005381b68014e09ae0053846e8014e1246005380a28014e127a005382678014e09ca005380268014e09b6005382448014e106a005381118014e03de005380f68014e0a56005381ba8014e05b2005382908014e0bea005384a28014e0de60053827b8014e002a005381a18014e05760053823e8014e0f02005380b38014e0ffe005384048014e011e005381ea8014e11a60053809b81912007b02a5001ec0064007b0009001ec27a4007b027d001ec10fc007b028f001ec1e3c007b02c9001ec11d4007b0415001ec102c007b029f001ec0714007b01c7001ec070c007b0481001ec1114007b0489001ec20d4007b0223001ec2034007b090f001ec07bc007b01ed001ec0aac007b09a1001ec23c4007b05f5001ec0aec007b047d001ec15ac007b0495001ec1d24007b0761001ec00f400a707330029c0b6400a703750029c0c6c00a7036d0029c0ccc00a700150029c26c400a7015d0029c0f6c00a709370029c1214060d003d8147800f60ec2003d8004800f6038a003d80e1800f60e92003d824a800f60556003d814f800f613d2003d84dd800f60e32003d82aa800f609ba003d826c800f609aa003d80db800f60366003d80da800f604b6003d8081800f602ee003d84dc800f61356003d8242800f6007a0053850581d0a007b078f001ec0b24007b02c7001ec238c007b003d0029c264400a7087d0029c0c3c00a703090029c0c0c00a703130029c0c0400a702ff0029c02bc138d003d81ea800f60142003d809d800f60132003d8442800f607b6032a800cc0024003309e9000cc09f40033043f000cc0a3c003309bb000cc1e3c003302c9000cc0b1c0033047b000cc11dc00330419000cc105400330411000cc103c0033040b000cc1284003308f5000cc074c00330019001ec0a94007b0489001ec0784007b01d9001ec077c007b069f001ec014c007b092b001ec0abc007b0225001ec12dc007b019f001ec1d84007b0547001ec00f4011301b10044c256c011301bf0044c0a7c011301b30044c06d4011301c50044c0b04011301030044c05dc011309b90044c1a04011309ab0044c14f4011306050044c0a240113063b0044c051c0113063f0044c276c06d5003d8147800f60ec2003d838c800f60aaa003d83c7800f60e66003d81b7800f605b2003d81ba800f60636003d826b800f611fa003d800a800f600e2003d8006800f609b6003d8380800f60c4e003d8019800f6007a08fe8029c002400a709e90029c1e3c00a702c90029c078400a7069f0029c125400a703d50029c0b1c00a701d30029c122400a7040d0029c0a3c00a702cb0029c103c00a704af0029c128400a704150029c0a4400a701cf0029c073400a701c70029c25a400a701910029c062c00a7090d0029c282400a709ab0029c279c00a7031b0029c0ccc00a7036f0029c0b6400a703070029c0dd400a703db0029c05741269) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xa9801e802a6036a00a984d5802a608f600a98208802a6003200a984f4802a6087e00a983c7802a6059200a980e1802a6090200a982b9802a6038e00a9814f802a6056200a98163802a6059600a9813e802a6051e00a984dd802a60e3200a982aa802a609ba00a9826c802a609aa00a98268802a6099a00a98112802a60bf600a982e2802a608ae00a9822d802a60b8200a983aa802a6054a00a98244802a6106a00a980bb802a6137200a98504802a6015200b984ad802e60b0e00b982e7802e6051a00b9815b802e6084a00b982b5802e6103a00b98140802e6126600b9831c802e6008e00b98093802e60c4e00b9831980b8a015300090054c070c015301b50054c2824015309e90054c0894015301b30054c071c0153029f0054c09f40153043f0054c1c64015305550054c1374015304d90054c1354015304d10054c1334015302c10054c06ac015301f70054c183c015305430054c24cc015304250054c0a04015306530054c0adc015300a9005cc18ec0173006d005cc18fc01730143005cc054c01730627005cc18cc05c500a98023802a6028e00a98313802a60c7e02e8801ec0064007b02b1001ec1e3c007b02c7001ec0024007b02c9001ec0b2c007b09e9001ec09f4007b043f001ec0a3c007b09bb001ec1c64007b0555001ec1374007b04d9001ec1354007b04d1001ec1334007b047b001ec11e4007b0477001ec106c007b0419001ec103c007b040d001ec00f40153018b0054c08940153) (ReplayFast.packedGroup 0 0x2a60012))))
def a16 : List (Nat × Nat) := [(12,0x3841bc0a3027810407401f), (30,0x38417c0a3027810407401f), (41,0x65d0bf028c0fe07902f013c08203e), (68,0xfe07d83a81be0ba), (75,0x100070837c1780ba051828013c09d), (84,0x7082ec14609d027810407401f)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6783998019e0a0a006781bd8019e06e20067826b8019e11ba0067847e8019e099e006780458019e09b60067841b8019e09960067838b8019e13ae006780548019e09920067818d8019e0522006780e78019e039a006780e38019e0326006780c88019e098e006781ed8019e13020067816c8019e1412006781838019e0f22006781a98019e0026006781e98019e08fa006780468019e092a006780508019e02ae0098801fc00f4007f0019001fc0024007f09e9001fc09f4007f043f001fc0a3c007f0719001fc1554007f04dd001fc1364007f078f001fc1044007f040f001fc1034007f0067001fc1294007f0733001fc1414007f02f3001fc0dc4007f04d7001fc2374007f0919001fc133c007f0965001fc136c007f0837001fc132c007f0983001fc0d4c007f052b001fc275c007f04c9001fc1bcc007f031b001fc131c007f004d001fc0f6c007f00a9001fc0734007f0193001fc0644007f02d9001fc17b4007f0a09001fc22e4007f0307001fc1e44007f03d3001fc0efc007f047d001fc02e4007f0601001fc0aac007f09d3001fc00fc01a7009d0069c00b401a708970069c026401a7074f0069c059c01a7062b0069c27dc01a7000b01a1402e6106e00b984f4802e60f1e00b98164802e608f600b9823c802e608ea00b98208802e6081e00b98205802e6044600b9810e802e6096e00b98222802e60a3e00b980eb807ea015309e90054c09f4015307190054c15540153078f0054c00440153057d0054c088c1279006784f48019e04fa0067821f8019e0f1e006781648019e0e32006782aa8019e038e006780e18019e036e006782408019e0e66006781b88019e106e006780088019e0afa00678111824f2007b0019001ec27a4007b0009001ec10fc007b003d0033c08b400cf03710033c06dc0949003d8004800f613d2003d813e800f6087e003d8147800f60f1e003d8164800f6007a006782278019e0902006780e6822ea007b003d0033c0ac400cf00190033c002400cf09e90033c09f400cf043f0033c0a3c00cf078f0033c0b2400cf07190033c155400cf040d0033c103c00cf040b0033c1c6c00cf047b0033c11e400cf04770033c106c00cf04190033c104400cf05710033c13f400cf088d0033c0dc400cf04d70033c022c00cf01b10033c05a400cf080b0033c25bc00cf04d30033c0a3400cf019f0033c062c00cf05c50033c0b0400cf04cf0033c115c00cf04cb0033c170400cf04c90033c122400cf08350033c131c00cf038f0033c12c400cf04af0033c1c7c00cf01590033c1ee400cf00510033c1cbc00cf07590033c004c00cf063f0033c051c0c71003d8158800f60032003d8004800f613d2003d813e800f6087e003d8147800f60f1e003d8164800f60e32003d82aa800f6081a003d8207800f60816003d838d800f608f6003d823c800f608ee003d8208800f6053e003d80e2800f6038e003d80e1800f60902003d82b8800f609fa003d8446800f606e2003d826b800f60366003d80da800f609a6003d8398800f60bf2003d8397800f6099e003d801e8019e08d6006782e28019e08ae0067822d8019e01a6006783aa8019e071e006780bb8019e0e920067824a8019e0eb200678033802a6102e00a9839c802a6118a00a98098802a6029200a980aa802a6023608a2801ec0064007b0719001ec1554007b047b001ec1044007b09e9001ec0024007b043f001ec1e3c007b02c9001ec070c007b0481001ec15c4007b04fd001ec135c007b04d3001ec133c007b04cb001ec1324007b04c7001ec0dc4007b01b3001ec1cc4007b03cf001ec06d4007b072f001ec1cdc007b052b001ec1bcc007b0391001ec1394007b040d001ec103c007b040b001ec1c6c007b088d001ec071c007b01c5001ec0a7c007b027d001ec0a3c007b057b001ec105c007b0415001ec256c007b046d001ec067c007b05c5001ec161c007b0589001ec173c007b0457001ec1954007b0495001ec1094007b0569001ec1704007b0383001ec04c4007b081d001ec23ec007b0909001ec1224007b055b001ec13e4007b09ef001ec1c7c007b08c5001ec23941179001980048006613d20019813e80066087e00198147800660e32001982aa8006609ba0019826c800660f1e001981648006608f60019823c80066082200198207800660032003d8158800f6007a00a9814f802a6038e00a980e1802a6090200a982b9802a6015200b984ce802e60e6600b98282802e6012e00b981bd802e6011200b98267802e6063600b984ae802e6099600b98264802e6098e00b98065802e6028e00b98029802e6092a00b982c4802e6046200b9825b802e608b607548054c11ec015304110054c0064015309e90054c00240153043f0054c1e3c015302c90054c00f4015301c30054c1204015305730054c071c015301c50054c0a7c015302b10054c0b1c015302cb0054c09f40153028f0054c26ec015304790054c11dc015304190054c10540153040f0054c1034015301b30054c06d4015309ab0054c17bc015305f90054c02a401730689005cc256c017302c1005cc11ac017305c5005cc0aa401730457005cc116c01730755005cc1254017303d5005cc034c01730177005cc1d24017309b9005cc02e4024f00f90093c0134024f03db0093c18e4024f00330093c0b9c024f06f30093c1e74024f066f0093c2824024f08710093c20d4024f05910093c098c0b8100f9838c803e60aaa00f9826e803e609b200f9826a803e609a200f98266803e6081e00f98206803e6081600f98208803e60af600f9838d803e6112200f98195803e60d4600f9818c803e611560314805cc051c01730009005cc18fc017300b9007cc0134065500d384f48034e0f1e00d381648034e091200d382d98034e04c605c0805cc051c017300a1005cc27a40173043f005cc1e3c017302c9005cc12040173027d005cc10340173040f005cc102c0173071b005cc18fc01730857005cc0cac017303db005cc026401730067005cc28240173039f005cc20d41315) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x131820c804c6036201318405804c6033e01318226804c6125601318301804c60b8601318243804c613ba01318106804c606fa01318152804c609120131825c804c60e3e013181b1804c612b20131827c804c6015e013181c7804c6092a01318038804c6130e08a88093c27a4024f043f0093c071c024f018b00b44034e13d200d3813e8034e087e00d383c78034e059200d382278034e090200d380e6822ea017309e9005cc09f40173078f005cc0b2401730475005cc102c01730837005cc275c017309e7005cc071c01730011005cc15f40173022302224019e007e0067801e8019e0032006780048019e13d20067813e8019e087e006781478019e0e32006782aa8019e09ba0067826c8019e0f1e) (ReplayFast.packedGroup 2 0x1318147804c6001201318033804c6024e0131800c804c60e32013182aa804c6007a0131801f804c601a60131805c804c609fa0131826b804c609a601318267804c6099601318264804c6098e0131817a804c613d20131813e804c6087e013183c7804c6059201318163804c6081e01318206804c6081601318208804c60af60131823d804c60836))))
def a17 : List (Nat × Nat) := [(12,0x1c20a3027810407401f), (30,0x1c20df051810407401f), (31,0x1fe0e1051810407401f), (51,0x1c20ba051810407401f), (84,0x19741c20de06803041460a0), (92,0xe106f035019e0c105d828c13c041), (105,0x3f81c20d5060828c13c041), (124,0x3f81e00b605702a014609c03c80f803800e), (147,0x3841820bb051828413c041), (152,0x1c20be051810407401f)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x69840a801a6095600698141801a61356006984b3801a6134604f8800ac00c4002b078f000ac15b4002b02c9000ac0b1c002b0719000ac02c4002b0069000ac1324002b04cb000ac133c002b04d3000ac135c002b04db000ac14ac002b0701000ac1bcc002b001503ce401a60f1e00698163801a6059200698059801a6006200698207801a6081a00698205801a60822006982bd801a6098e0069801e801a60d8e00698025801a60b6e0069837382052007b0287001ec0efc007b04f9001ec10cc0af10015805e8005602820015835c800560d7a0015836380056078e06648007c0aa4001f00850007c1e3c001f056d0007c0a3c001f02c90007c0b1c001f07190007c1d84001f000f000ac1c7c002b02dd000ac0b44002b02df000ac0ba4002b04c7000ac02c4002b04c9000ac132c002b04cf000ac134c002b04d7000ac014c002b04db000ac0534002b07f1000ac1c04002b03c703324003e051e000f83b08003e0552000f80428003e0f1e000f82b68003e0012000f81648003e058e000f838c8003e0aaa000f82068003e081e000f82058003e0e36000f82088003e007a000f84fb8003e001e0015839b8005607060015819080056111a001581a4800560162001580068005602ae00158034800560e02001580a0822fa001f03d50007c0f5c001f00850007c1e3c001f056d0007c0054001f008b0007c0364001f00a50007c0c5c001f032b0007c01a4001f000f0055c055c015706270055c026c013100a58006824ba0117028f0045c152c0117031f0045c0d1c0117000b0458400fe086a0754801ec0a3c007b0761001ec00f4007f09d5001f401460012005184f48014604fa005183c78014605920051823a801460816005180388014600a2008b841b8022e0022008b82be8022e044604448038c114400e3044f02e1401460012005184f48014604fa005183c78014605920051823a80146081600518028801c60022007182be801c6044604448028c006400a303d70028c021400a3078f0028c15b400a300090028c27a400a3027d0028c10fc00a3028f0028c0b2400a304750028c102c00a302a50028c122400a308350028c014400e3092b0038c170c00e304450038c0aac00e301ef0038c07b400e305210038c23c400e305f50038c25cc00e302c10038c108400e302bb0038c11f400e3056b0038c125400e307610038c019c00e300710045c0e3c011703210045c0d240117015d0045c002c117d00718205801c608ea007183c7801c6059200718222801c6054600718042801c6058e0071823d801c6002a007180388022e05f2008b81cd8022e064a008b81c08022e069a008b82728022e015e008b80558022e01fa008b82758022e0e6a008b80238022e0de609528038c002400e304950038c0f5400e305590038c057400e3009b0038c04f400e3062d0038c191400e3027f0038c046400e3011b0038c1bec0f31006781ea8019e05c60067816d8019e02ba0067808c8019e01320067809e8191200a308350028c1e3c00a302c90028c122400a302a50028c006400a303d70028c021400a309e90028c002400a3043f0028c0a3c00a302c70028c1c6400a3047b0028c11e400a304770028c11d400a304190028c105400a304110028c103c00a3040b0028c0abc00a302250028c088c00a304b70028c1d8400a305470028c111400a302a90028c078400a3069f0028c125400a303d50028c00f400a3003f0028c1c7c00a302dd0028c0b9400a307a10028c0b4400a302e30028c131c00a300b10028c139400a300310028c057400a304c90028c132c00a304cf0028c134c00a304d70028c136c00a3052b0028c1c0400a304f70028c02f400a307ff0028c208c00a302d50028c1a3400a3053d0028c0adc00a302990028c18cc00a30129004c400fe07ae003f8042800fe0f1e003f8164800fe058e003f823d800fe002a003f801f8014607360051819280146070e00518272801460162005180068014609d60051839a80146125e005183798149a007f0015001fc0214007f078f001fc0b1c007f047b001fc11e4007f0477001fc11d4007f0559001fc0574007f0071001fc027c007f009b001fc0284007f0129001fc189c007f07b1001fc2324007f02e7001fc13dc007f003f0028c0c9c00a3031f0028c139400a300c50028c1ffc0c65003f800a800fe13d2003f83c7800fe058e003f838c800fe102a003f8358800fe0ec6003f81f282722007b028f001ec1d84007b038f001ec0b7c007b0321001ec0e0c007b0559001ec00c4007b000d001ec027c11fd001980048006613d20019813e80066051e001983c780066059200198163800660e32001982aa80066082e0019820a8006608220019800c800f6007a003f801f8014600ce005180698014601720051839b8014609fa0051817a801460a560051826b801460faa0051826980146099e005182658014609920051826380146024e0051809880146038a005180e1801460366005180da8014606c600518371801460116005181508014611ea00518495801461212005180088014611c20051838f80146141200518112801460e7200518244801460ab6005180598014600a200a5819080296071e00a5847580296001a08d08045c00640117028f0045c00240117003d0045c019c0117003f0045c034c011700b90045c04c4011701b30045c0d8c011703cf0045c1c64011705550045c06d4011706e30045c0714011701270045c13f4011704d70045c134c011704cf0045c132c011704c90045c131c011704110045c10340117040f0045c102c0117071b0045c22340117008b0052c1cdc014b052b0052c11ec014b03910052c1394014b02f50052c27a4014b027d0052c10fc014b078f0052c0b24014b02c70052c11d4014b04190052c1054014b037d0052c1114014b00ad0052c02bc014b02230052c1f7c014b04f70052c180c014b04870052c2684014b03490052c1c94014b04890052c1c7c014b08b90052c0f64014b08310052c0e3c014b00510052c029413f5) (ReplayFast.packedGroup 3 0x698018801a609a600698380801a6099e006980a0801a6099600698264801a6098e0069801e801a60d8e00698025801a60d720069840a801a612c60069805f801a6076604ec800ac0f5c002b0085000ac0024002b078f000ac0b24002b02c7000ac103c002b040d000ac102c002b0411000ac15ec002b00150034c13ec00d307410034c0bac00d3031f0034c0cac00d304c90034c02cc00d300b10034c132c00d306e70034c133c00d304d30034c135c00d300530034c136c00d3014705024005605420015838c800560aaa0015820780056081a00158205800560822001582bd800560f1e0015801880056002a006983ee801a609a600698267801a6099600698264801a6007a00698358801a60096))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x15820780056081a00158205800560822001582bd800560e360015800a801a60e6e0069827e801a605ea006981c1801a6064200698446801a609ae00698059801a60162) (ReplayFast.packedGroup 0 0x1581eb80056010a00158004800560f1e0015816480056058e0015838c800560aaa))))
def a18 : List (Nat × Nat) := [(7,0x1fc0d706a03381980a304e02400f205e02e010407601f), (10,0x7f03e81b00d706803381980c9051828013809604881e40bc05c02080ec04001f), (12,0xe1051810407401f), (30,0x2d415fc1b00c1050025803a015), (31,0x1fa0f907b03841b00c1), (40,0x1c20de051828008201f), (51,0xf0064028c12007903a016008203e01e00c0040010), (56,0x2000e106f035418a0a0), (82,0x1780b804d01f00f007602000f807402200e)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4b80c98012e051e004b80e78012e038e004b84c08012e1412004b81488012e07ae004b80508012e0132004b80ab8012e0f1e004b81638012e0062004b80258019e097e006780418019e00fa006780248019e0592006782408019e0ada0067813e8019e08f6006782088019e0782006783708019e0102006781608019e00b6006784438019e057a0067809a8019e10ca006781898019e0ae6059e802dc104400b7040f002dc103400b7040b002dc0eec00b70027002dc008c00b7073f002dc0c0c00b7005d02764014600620051838c801460aaa0051826e8014609b20051826a8014609a20051826680146102a005183bc8014605120051802780146009a005183358014610b60051800980c0a009f078f0027c106c009f04170027c15fc034d004d82bb8013600260742800ac1e3c002b056d000ac1c64002b0555000ac1374002b04d9000ac1354002b06e1000ac158c002b0743000ac016c0681000f800c8003e07ae000f80428003e0012000f84f48003e04fa000f821f8003e0f1e000f81648003e0e32000f82aa8003e081e000f82068003e0816000f82088003e0af6000f80288003e0562000f800780056002a004d80268013e0062004f80278019e08a60067846e8019e0902006782e78019e09a6006782148019e0866006781608019e099e006783988019e0996006783708019e0992006780418019e0cd604f88027c0054009f004d0027c003c009f00510027c0ac4009f00190027c0f5c009f00850027c1e3c009f056d0027c0024009f09e90027c09f4009f028f0027c0b24009f07190027c1554009f047b0027c11e4009f04770027c11d4009f04110027c103c009f040d0027c15c4009f05730027c0224009f05890027c161c009f04950027c0f54009f004f0033c170400cf06550033c122400cf08350033c12c400cf01770033c163400cf04af0033c1ee400cf086d0033c1df400cf00990033c028400cf08150033c26ac00cf02df0033c004c0dc5004f80048013e001e004f84f48013e08f2004f83c78013e0032004f82b68013e00a2004f823d8013e0822004f82b98013e0112004f82c48013e092a004f81ea8013e04fa004f821f8013e0b9e004f815d8013e0b0e004f82b88013e002a004f80268013e0562004f81eb8013e010a004f81478013e0592004f838c8013e0aaa004f823b8013e08ea004f82078013e081a004f82058013e0556004f80278019e095e006780348019e042e006782228019e0aea006781228019e0962006780bb8019e12e6006783dc8019e0132006780338022e0142008b840a8022e1356008b800981b8a00d3004f0034c11ec00d304110034c014400d304570034c113400d302ab0034c002400d3000f0034c27a400d304790034c1e3c00d300190034c15b400d305730034c022400d305890034c125400d303d50034c09f400d3043f0034c173c00d302bb0034c108400d300150034c013400d3028f0034c025c00d302b10034c0f5c00d300850034c0b2400d304170034c105400d3040f0034c102c00d309e10034c173400d304a10034c079400d301e30034c151c00d305e90034c01a40117008b0055c0264015700a10055c04f4015707790055c193c015703f30055c01b4015709990055c2214015704d303984022e009a008b800c8022e07ae008b80428022e0566008b83c78022e02ae008b817e8022e06d6008b81c68022e126203128034c106400d304150034c0a6400d3053d03b94013e00a2004f822b8013e046a004f81558013e13d2004f80048013e04fa004f80078013e087e004f823c8013e0f1e004f800c8013e0ada004f823d8013e0822004f82b98013e0112004f82e78013e0576004f82108013e0b12004f824a8013e0ae2004f800a8013e0062004f80268013e051e004f804b8013e0562004f81eb8013e010a004f81648013e081e004f82068013e0816004f8027801a613c2006982e6801a60942006980f2801a603c6006982a2801a60506006982f7801a602da0069840a801a6094e006982da801a600960069809d801a6033200698140801a60abe00698372801a602ee00698189801a6110a03048027c0a14009f02ab0027c0024009f000f0027c27a4009f04790027c1e3c009f00190027c15b4009f00510027c11ec009f04110027c15cc009f00890027c1624009f04950027c0f54009f027d0027c10fc009f05cf0027c0aec009f05710027c0054009f004d0027c0ac4009f03d70027c0214009f02c90027c11dc009f04750027c102c009f09c30027c085c009f04450027c1c8c009f05750027c1e2c009f04b10027c05dc009f00990027c0284009f013d0027c2054009f06450027c0a0c009f09cb0027c1ee4009f01190027c26ac071d0015800780056051e001584f48005600120015821f8005604fa001583c7800560032001582b68005600a20015804b80056056200158042800560e32001582aa8005609ba0015826c8005609aa0015826880056099a0015826f80056081e0015820680056081600158208800560af60015823d8005608f20015827d800560e82001581758005609920015826580056099e001582698005609ae0015846e8005612320015847e8005609b6001582b8800560ae60015819080056011200158195800560dce001582c4800560b9e0015824a800560576001581ea8005602ae0015802980056028e001580aa80056140a00158027800560ec20015842c80056106a001582e0800560556001583f080056025e064e8007c0a3c001f09e90007c0024001f043f0007c09f4001f078f0007c0064001f056d0007c0144001f00970007c0ac4001f07190007c1554001f04dd0007c1364001f04d50007c1344001f04cd0007c0b24001f047b0007c11e4001f04750007c1044001f040b0007c0abc001f04510007c088c001f04630007c08c4001f04b70007c08cc001f068f0007c15c4001f05730007c1114001f045b0007c19ec001f003f0007c1254001f000f000ac005400d3004f0034c013400d308590034c10cc0d29) (ReplayFast.packedGroup 3 0xb84fb8002e0e9a000b81a08002e0e42000b800581db200a300090028c27a400a3043f0028c003c00a301910028c062c00a301cd0028c1e4400a3047d0028c125400a303d50028c064c00a3028f0028c073c00a301c70028c260400a30a090028c0a4400a300190028c0f5c00a300850028c014400cf00a10033c011c00cf00990033c055c00cf015d0033c012c00cf09490033c276400cf07190033c155400cf04dd0033c136400cf04d50033c0bc400cf05770033c1cc400cf050d0033c1d0c00cf03050033c0d9c00cf04d30033c27b400cf074d039c4012e0012004b84f48012e087e004b80078012e0322004b80c58012e039a004b83c88012e08fa004b824a8012e07aa004b800c8012e010a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb84f48002e087e000b80078002e0322000b80c58002e039a000b83c88002e08fa000b824a8002e0326000b81478002e039e000b80e38002e1302000b85048002e0522000b81eb8002e0e32000b82aa8002e09ba000b826c8002e09aa000b80ab8002e02ba000b84a48002e13b2000b82bb8002e0a1a000b81828002e009a000b81b38002e077e) (ReplayFast.packedGroup 0 0x2e0032000b80188002e0012))))
def a19 : List (Nat × Nat) := [(5,0x38414608102080d803e01d), (7,0xe1051828008201f), (10,0x2740b605702b014607a01f00f007601a), (37,0x47c1c20a302080dc03e01d), (38,0x18d816c0ae04800d803e00f), (39,0xbe05c02dc146096), (40,0x1c20a302f010403e01d), (45,0xae0518260076037015807c02e004)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xef002ec026400bb02af002ec044c0c95005b81eb8016e07a6005b80098016e000e005b81478016e0ee2005b80048016e00b6005d821480176086a005d8218801760396005d84cf80176001e005d800b8017609b6005d826b8017609a6005d8267801760e5e005d8398801760fce005d839c801760782005d847680176125a005d839d8017613ee078c802dc0f5c00b70013002dc001c00b7028f002dc1dc400b70009002dc27a400b7040f002dc103400b7040b002dc104400b7057b002dc1e3c00b70719002dc282400b7000f002dc005c00b704db002dc237c00b70929002dc135c00b704d3002dc133c00b704cb002dc132400b704c7002dc13ec00b704ed002dc006c00b70019002dc09d400b70503002dc230c0731005181de80146051a005184f480146087e0051838c801460aaa0051826e8014609b20051826a8014609a2005183c780146058e005182078014608160051813f80146075200518001801460002005183a7801460eae005183a980146098e0051834380146099200518265801460a0e005182678014608620051837d8014613f2005182698014609420051826b8014611fa005182c78014609b600518278801460a8600518110813d2009700130025c001c0097028f0025c1dc4009700090025c1c64009705550025c1374009704d90025c13540097078f0025c105c009704150025c1034009701cf0025c0734009701d10025c169c00970a090025c006c009704c70025c1324009704cb0025c133c009704d30025c135c009708fd0025c136c009707010025c1c240097052b0025c1dfc0097054d0025c0094009705030025c013c0097000f0025c03a40097050d0025c09fc009708250025c16740fc9001b80038006e0e9e001b80058006e09a6001b800d8012e0512004b80118012e009e0730800dc1d3c003703d7000dc1e3c00370411000dc103c0037040d000dc102c0037000f000dc005c00370929000dc006c009708df0025c006409d9001b84f48006e0012001b821f8006e0f1e001b81648006e0902001b839a8006e0562001b80038006e051e001b838c8006e08ee001b82068006e0a06001b81738006e1186001b82798006e0552001b81cc8006e0442001b812b8006e0a9a001b82c48006e0b3e001b8027819fa003303d3000cc001c003309e9000cc00240033043f000cc106c00330415000cc230400330019000dc026400370059000dc041c0037047d000dc1fac0037028702134006601360019804e800660c5a0019808281a9a002f03d3000bc001c002f078f000bc0b1c002f0719000bc14ac002f077f000bc140c002f03e5000bc1fd4002f07eb000bc0274002f0107004c4003e07ae000f81e98003e000e000f83c78003e058e000f838c8003e1022000f844e8003e0142000f80238003e0132000f83168003e0c56000f80848003e016e000f80608003e0a06000f829581f6a001707190005c15540017078f0005c10440017040f0005c10340017040b0005c135c001709190005c23f4001704db0005c13b40017077f0005c1c240017052b0005c0084001705030005c03a41139000784f48001e00120007821f8001e051e0007838c8001e0aaa0007826e8001e09b20007826a8001e09a2000782668001e081e000782068001e0816000782088001e0af6000783c78001e0032000780428001e001e000781488001e039e000780e68001e038e000780c98001e0322000780c58001e0f22000784c08001e08fa000785048001e092a000780098001e000e000b827d8002e0e82000b81758002e05a2000b842c8002e0632000b82648002e0996000b82678002e09a6000b826b8002e1232000b847e8002e09b6000b80058005e00720017801a8005e0e02001783848005e0ef6001783a98005e0e9e001782a68005e004a001783538005e009e0017844e8005e00f6001784a081a8a0017040f0005c10340017040b0005c10440017057b0005c13ec001704c90005c132c001704cf0005c134c001707410005c1e3c0017056d0005c002c002f0049000bc011c002f0061000bc020c002f09f1000bc2804002f081b000bc0174002f0403000bc158c002f040504af4002e0e32000b82aa8002e09ba000b826c8002e09aa000b82688002e099a000b82078002e081a000b82058002e0822000b82bd8002e0c62000b836b8002e0512000b802781a8a000f00090003c003c000f01930003c0a3c000f01cf0003c071c000f09810003c004c000f01910003c0a44000f00190003c0f5c000f00850003c1e3c000f056d0003c1c64000f05550003c1374000f04d90003c1354000f04d10003c1334000f040f0003c1034000f040b0003c1044000f057b0003c00c4000f00510003c002c000f03c10003c012c000f09910003c18c4000f00270003c0fc4000f00230003c216c000f073f0003c13e4000f04c90003c132c000f04cf0003c134c000f04d70003c2464000f08fd0003c136c000f04ed0003c016c000f07090003c001c002f0081000bc0fec0d7d0013838c8004e0aaa001383c78004e0822001382078004e081a001382058004e00260017838f8005e059a0017816b8005e098e0017800b8006e0036006782648019e0e56006782658019e1232006782698133a002707190009c1554002704dd0009c1364002704d50009c004c00cf083f0033c0bbc00cf050b0033c261c00cf04cb0033c1324098d000b84f48002e0012000b821f8002e001e000b80c88002e0316000b80e68002e0f22000b823e8002e038e000b81478002e0016006784ec81aba0017000b0033c27a400cf00090033c10fc00cf000f0033c064400cf018b0033c073400cf07910033c0aec00cf047d0033c125400cf03d50033c014400cf00190033c021400cf01930033c0a3c00cf01cf0033c071c00cf09810033c282400cf02910033c0f5c00cf00990033c04f400cf06590033c027c00cf07190033c155400cf078f0033c15dc00cf07310033c0c1400cf04d30033c220c00cf05830033c23f400cf03f50033c1c240ec5) (ReplayFast.packedGroup 3 0xa0b0021c20f40087083f0021c0d6c0a2d000b801a8002e0072000b81eb8002e077a000b81468002e0026000b80038002e051e000b83b88002e0012000b838c8002e0aaa000b826e8002e09b2000b826a8002e0f1e000b80258002e00a2000b802d8002e0512000b80218002e0046000b80128002e05ce000b802e8002e009e000b82868002e0e62000b82658002e09a6000b82648002e098e000a802ec1c6400bb0503002ec0f4c00bb0771002ec27a400bb043f002ec155400bb04dd002ec136400bb04d5002ec134400bb04cd002ec103c00bb040d002ec102c00bb0411002ec15ec00bb041f002ec10a400bb0435002ec10c400bb01cb002ec1a8c00bb0369002ec016400bb099f002ec183c00bb))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb80058003e038e000f80e18003e00a2000f85048003e0086000f80078005e002e0019826d8006611be001984948006609ae0019826980066099e00198397800660996001984f9800660992001982bf80066098e00198276800660032004b802a8012e0a06004b84498012e05ce004b81f781b02008702930021c0084008700230021c00940087) (ReplayFast.packedGroup 1 0x2e077a000b80098002e000e000b81478002e0ee2000b80048002e0f1e000b838c8002e0822000b82078002e081a000b82058002e07ae000b801c8002e006a))))
def a20 : List (Nat × Nat) := [(3,0x70828c08201f), (5,0x57028c13009002080f807601f00e006c032011), (9,0xae051824003e00f), (13,0x16002000be05c028c13a09802d010407c03b018008003e019009004401c00a)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb83c680262000709e90001c00240007043f0001c1e3c000702c90001c1204000707190001c15540007047b0001c11d4000704d70001c248c000708fd0001c136c0007052b0001c1f14000704f10001c1c04000706f30001c13dc000704e50001c13d40007000b0001c1c940007000303ce4002e09ae000b826d8002e0e32000b82aa8002e0f1e000b84918002e1232000b84f48002e087e000b81648002e0902000b85008002e099209fe8001c27a4000702570001c09d4000702c30001c1c64000704d70001c136c000707c50001c11ec0007052b0001c1bcc000704e70001c1394000705550001c1e3c000709230001c11d4000704f70001c0b24000704790001c11dc0007040b0001c0ae4000709790001c14c4000704fd0001c13ac0007022f0001c01bc000705510001c1684000705850001c1114000701c50001c06e4000707b3033f40006077a000181468000600260001800380006051e000183b88000613d20001800480006087e0001838c800060aaa0001826e8000609b20001826a8000609a20001826680006081e0001820680006081600018208800060af6000183c78000608f60001823c8000608ee0001823a800060002000381858000e10b20003839f8000e09f2000381878000e0606000382648000e09ca000380328000e0996000382678000e09a60003826b8000e11ba0003848c8000e12460003847e8000e09b6000382958000e09e2000384398000e0de60003827b8000e0006000b801c8002e006a000b83848002e09ea000b82768002e0442000b80148002e0c76000b80308002e13ea000b83928002e0a62000b83ce8002e0a52000b81868002e0476000b812b8002e13ee000b82ba8002e084a000b82c781832000700070001c0c2c000707190001c15540007078f0001c103c0007040d0001c102c000704110001c15ec000704f90001c1324000704cb0001c133c000704d30001c23f4000704d70001c136c000708730001c2374000704f10001c24640007047b0001c0c3c000704e50001c0c0c0007073f0001c0ef40007028d0001c004c0007028f0001c1dc4000709e90001c00240007043f0001c0c1c000709b70001c06c40007095b0001c17ec0007004b0001c0b04000704f50001c0014000700370001c051c000704ed0001c009c0c75000181de80006051a0001800980006000e00018147800060ee2000184f48000600120001821f800060e32000182aa8000609ba0001826c8000609aa0001823d800060016000180008000e07ba000381fe8000e006e000382008000e09ca0003800180086136e002180d8800860366002180e1800860096002185048008610fa0021802480086008e0021803e80086028e002180108008e0e5e002382858008e09a6002382658008e13e2002382648131a004303d30010c008c004307f30010c001c004304110010c103c0043040d0010c102c004300050010c134c004304cf0010c132c004304c90010c131c0043074f0010c13b4004309eb0010c0154004303c7003b400160e32000582aa800160f1e0005823a8001609ae000584918001609b600058295800160de6000582818001609ee000583ce8001602b600058392818fa000707190001c1554000704dd0001c13640007078f0001c10440007040f0001c10340007040b0001c1ccc000705050001c0d4c000709190001c133c000700650001c132c000704c90001c131c000704ed0001c00840007063b0001c01240007004704f840006077a000181468000600260001800380006051e000183b88000613d20001800480006087e0001838c800060aaa0001826e8000609b2000183c7800060002000380d88000e06e6000383998000e0a0a000381a98000e09ae0003847e8000e099e000380328000e09b6000382658000e0efe000383848000e0992000380128000e01d2000382638000e0c760003844e8000e0e9e000380238000e000a000381db8000e0c4e0003807181f72000303d30000c004c000300070000c0a3c000307710000c27a4000300090000c10fc0003078f0000c106c000304150000c0714000301c30000c28240003004b0000c008c000300010001c010c000706910001c0edc000700030016c18ac005b009b0016c00b400a300470028c17fc00a306210028c21f400a303cb0028c0a1c00a303e70028c026400a304270028c0b9c00a3047d002c4000e0012000380e18000e038a000380038000e081a000382078000e08160003838d8000e082e0003820a8000e04fe000380028000e0006005182ce8014606660051819b801460f32005180db8014601c60051842a801460c4e005180238226a008709e90021c00240087043f0021c1e3c008702c90021c1204008703bd0021c0b1c0087047b0021c105c008704150021c1044008700430028c09fc00a300050028c000c00a3059d0028c0c5400a303330028c1e6400a3033b0028c17ec00a300b10028c113400a302a902894010e0046004383c78010e0afe004381e98010e077a004381638010e05260043800c8010e0a1e004381db8010e0c56004380168010e008e0043803c8010e0bfe004383108010e10fa004381ef8010e078e004381f38010e0a2600438203801d2000300230000c0e9c000300010021c010c0d21004b85058012e06a2004b80d980d4a008709e90021c00240087043f0021c1e3c008702c90021c070c008704810021c0ef40087028d0021c001c008702c70021c1c64008705550021c15fc008700430025c0b9c009706f30025c140c0097004b0028c015400a30051002dc144c00b708fd002dc0f7c00b70533002dc209400b700fb03ce401460f1e005182bf801460012005182038014606ee0051849280146036e0051803e801461136079c8025c20f40097035b02894010e13d20043823d8010e0822004381548010e089a0043800b8010e0632004382fd80d4a003303ab000cc1fcc0033002d03154005e00aa001780078005e0c760017844e8005e07d206b28007c0f9c001f03ef0007c1aec0bfd) (ReplayFast.packedGroup 3 0x384f48000e00120003821f8000e0f1e000381648000e0866000382408000e0516000380038000e0e32000382aa8000e09ba0003826c8000e09aa000382678000e0a16000382698000e09ae0003848c8000e11fa0003826d8000e0efe000385038000e00be00028010c0f5c004300090010c10cc00430a090010c0a2c004300130010c001c0043028f0010c1dc4004307190010c15540043040f0010c10340043040b0010c10440043057b0010c1e3c004300a10010c01840043000b0010c13ec004303190010c1324004304cb0010c133c004304d30010c135c004308fd0010c000c0043077f026d4002e13d2000b821f8002e13fa000b82618002e0dd6000b84fb8002e0442000b823e8002e0452))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4810001c0a34000700130001c001c0007028f0001c1dc40007040f0001c10340007040b0001c10440007057b0001c11ec000704750001c0f5c000700390001c0084000700030005c132c001704c90005c13ec001709b30005c14bc001704c30005c002c004704450011c0a04004702210011c026c0047062b0011c11340047027f0011c08440b15) (ReplayFast.packedGroup 1 0x700090001c0004000704330001c2824000709e90001c10fc0007078f0001c0b240007))))
def a21 : List (Nat × Nat) := [(0,0x15c0a304c024008203e00f8070036011), (1,0x15c0a3048010407c03b00f8070036011), (2,0x1d58cba17e07f038014607a02f010407c02f), (7,0x5f02b809804001900b0038010007), (11,0x15c07c037017808003e01900b0038010007), (12,0x8a03801800800320160088038010005), (37,0x6082fc15c0a304800e806c01f)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0xd8330800360c76000d808980036029e000d801380036118e000d83b2800360e02000d846f8145a001700010005c00cc001700310005c0f6c0017028d0005c004c001700070005c0a3c001707710005c27a4001700090005c10fc0017078f0005c0b24001707190005c11ec001704110005c02840017000b0006c26dc001b01b10006c256c001b01c30006c012c001b025b0006c1204001b0a090006c1134001b02a90006c0b9c001b06f30006c140c001b066103ce4002e051a000b80188002e028e000b80108002e0996000b82648002e098e000b80238002e0066000b81de8002e000e000b838c8002e0aaa000b83c78002e0822000b82078002e081a000b82058002e06e6000b83998002e06a6000b826b8002e1232000b847e8002e091a000b80328002e09b6000b83bf8002e0e12000b80018002e0fba000b83618002e01ca000b801d81ba20007000d0001c038c0c4d000181468000600260001800380006051e000183b8800060012000184f480006081e0001820680006081600018208800060af6000180008000e0866000385048000e0006000b80058008e008e002380a38008e0042002382658008e09920023827d8008e13fa002382978008e0986002383758008e13ee002381408008e04c2002383138008e12b6002384b080dd2004300070010c0024004307190010c1554004304dd0010c1364004304d50010c1e3c0043047b0010c133c0043050b0010c134c004305050010c135c004308fd0010c26dc0043095b0010c136c004302c10010c14ac004307c50010c140c004304e50010c21cc0009000b80018002e0012000b80008002e0866000b85048002e13d2000b821f8002e0f1e000b81648002e0902000b81458002e051a000b80098002e000e000b81478002e0ee2000b838c8002e0aaa000b826e8002e09b2000b826a8002e08f6000b80058008609920021826580086099e002182858008609a6002182828008609ae0021848c8008611fa002184db800860362002184ad8008609b6002180258008605820021812d800860a56002183e28008609e20021827a8008609ca002181fe80086006e00218002800860c76002180a180086004e0021850181d4a001700030005c0024001700010005c10cc00170a090005c27a40017043f0005c1e3c001702c90005c1204001703bd0005c0a34001700130005c001c0017028f0005c1dc4001707190005c15540017040f0005c10340017040b0005c10440017057b0005c11ec001704750005c1064001704150005c131c001704fb0005c26cc001709fd0005c14bc001704c30005c0614001706eb0005c104c001704450005c27dc001709f90005c0a04001702210005c09a4001702670005c0984001708630005c1134001705910005c256c001702890005c1a3c001701810005c1184001701c50005c0dcc001707330005c0d4c0017036f0005c0dd4001703330005c18ec0017035d0005c167c001700fb0005c2464001709230005c232c11a1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x29826d800a609e200298295800a606e6002984f4800a604ea0029821f800a605920029827a800a60e120029812b800a6004e0029811d800a60ade0029818d800a60006036e8013c0f3c004f09e90013c0aec004f047d0013c1254004f00590013c039c004f0133032740096000e00258004800960e32002582aa800960f1e0025831c800960c62002581f88009600460025801080096001a002581b9800960e660025807b8009609ae0025847e800960e1204da8011c1e3c004707190011c03ec004700ff0011c140c05cd002183c7800860732002183ce8008601ee0021837980b9a001b09e90006c10fc001b01b702524002e0012000b81478002e0e32000b82aa8002e09ba000b826c8002e09aa000b84c282442000300130000c001c0003028f0000c1dc4000307190000c1554000304dd0000c13640003078f0000c0004001700310005c00cc0017000b0006c0034004307330010c1414004304d70010c23f4004304cf0010c136c004304cb0010c1dfc004304c90010c131c0119000d8005800360002000d8017800360066000d80188003607b6000d81de80036051a000d800980036000e000d8147800360ee2000d84f4800360012000d821f800360f1e000d816480036058e000d838c800360526000d823d800360822000d84db800360362000d84ad800360386000d80258003604b6000d8240800361412000d8226800360552000d8173800360de6000d8281800360f3a000d807d8003602b6) (ReplayFast.packedGroup 0 0x2983c7800a60e32002982aa800a6001a00298399800a611ba0029847e800a609ae))))
def a22 : List (Nat × Nat) := [(0,0x57028c12004101f007c036011), (1,0x88018409a030010007402200e), (5,0xae051810407e01f), (6,0xff06082ec14603a), (16,0x3f81c00a303f017c0ac01f), (17,0x1c00a303f817c0ac01f), (18,0x11e051810407c03a010007c03400e), (19,0xdda17807a83801820a3030815c082037), (20,0x2f011007f83801820a302d0104074037018008002200e)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1289 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1289 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1289 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1289 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1289 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1289 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1289 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1289 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1289 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1289 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1289 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1289 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1289 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1289 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1289 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1289 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1289 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1289 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1289 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1289 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1289 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1289 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1289 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1289 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1289 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1289 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1289 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1289 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1289 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1289 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1289 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1289 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1289 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1289 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1289 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1289 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1289 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1289 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1289 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1289 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1289 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1289 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1289 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1289 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1289 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1289 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1289 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1289 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1289 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1289 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1289 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1289 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1289 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1289 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1289 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1289 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1289 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1289 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1289 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1289 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1289 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1289 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1289 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1289 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1289 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1289 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1289 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1289 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1289 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1289 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1289 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1289 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1289 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1289 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1289 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1289 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1289 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1289 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1289 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1289 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1289 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1289 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1289 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1289 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1289 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1289 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1289 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1289 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1289 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1289 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1289 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1289 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1289 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1289 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1289 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1289 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1289 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1289 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1289 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1289 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1289 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1289 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1289 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1289 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1289 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1289 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1289 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1289 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1289 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1289 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1289 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1289 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1289 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1289 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1289 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1289 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1289 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1289 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1289 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1289 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1289 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1289 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1289 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1289 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1289 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1289 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1289 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1289 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1289 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1289 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1289 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1289 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1289 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1289 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1289 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1289 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1289 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<1289 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<1289 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<1289 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<1289 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<1289 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 64, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<1289 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg143 : ∀ i : Fin 64, outRef (9152+i.val)%2≠0 → outRef (9152+i.val)/2<1289 ∧ newAt (outRef (9152+i.val)/2)=(9152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg144 : ∀ i : Fin 64, outRef (9216+i.val)%2≠0 → outRef (9216+i.val)/2<1289 ∧ newAt (outRef (9216+i.val)/2)=(9216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg145 : ∀ i : Fin 64, outRef (9280+i.val)%2≠0 → outRef (9280+i.val)/2<1289 ∧ newAt (outRef (9280+i.val)/2)=(9280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg146 : ∀ i : Fin 64, outRef (9344+i.val)%2≠0 → outRef (9344+i.val)/2<1289 ∧ newAt (outRef (9344+i.val)/2)=(9344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg147 : ∀ i : Fin 64, outRef (9408+i.val)%2≠0 → outRef (9408+i.val)/2<1289 ∧ newAt (outRef (9408+i.val)/2)=(9408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg148 : ∀ i : Fin 34, outRef (9472+i.val)%2≠0 → outRef (9472+i.val)/2<1289 ∧ newAt (outRef (9472+i.val)/2)=(9472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<9506) : outRef i%2≠0 → outRef i/2<1289 ∧ newAt (outRef i/2)=i := by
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
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<9506 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<9506 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<9506 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<9506 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<9506 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<9506 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<9506 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<9506 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<9506 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<9506 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<9506 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<9506 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<9506 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<9506 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<9506 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<9506 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<9506 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<9506 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<9506 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<9506 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 9, newAt (1280+i.val)<9506 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1289) : newAt i<9506 → wantedMask (newAt i)=get4 s23 i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
