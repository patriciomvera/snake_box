import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
  let v : Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then 0x91aa45f914e4431514fed0d7112c0d6a46891050d90b541fb3fbc1f93f946871b7ca9e917245091009a5913e43f2f48bcf2f5c3480d1cbd30d14bd12f4034490f89ad26789ae07a41e826889a0267c1e5150053414b052b0fd83f8049c30d0c243070b082d30b202c3048811e06e41b8 else (if page < 2 then 0x5f98d1e349cd2e3470b782e00b822dd8859587246f149568d59c9590152e46e918a447103840d55c440b0d8c36257c436057b02dc0b6d56a0b655630819591562c17a05e5576381ce123810e174a08e064f3ce10922e46c9184ba92efa48a91ac96e3f4898425bcff21ffc82742f6476 else 0x92ba49e926247f91d2467916e44d92e64b7928649d924647e91ce466916a44c5319738531d73753664b6925a47d91ca465916644b500140f5c614135c6e4ac928e495923e47c91c6464916244a4cdd33b4cf13394cf580e4a552ae5a8180658c96305ff57f443b110057997ca43ed5e3)) else (if page < 5 then (if page < 4 then 0x78693aa507541a5071d9676961038585bf08595bef858e1626dc1b6d8375aeb6baa0de6ba5ae78351ae674b1d5979ddd717aa5f747b29b666b4de386b35acc7631cca7171c656849a0f7179c586831a0b6ed1bb16eb9b686d81b5c680da0268019fe6ab1aa96a95841610984592ea4b8 else 0x8f0e38d8fa23907c79f0d8dbdf188f023667c6e3d18da1dc58d81dc68d8a3867301666594d65b59596ba5a9d6a95ae56b271be33c6fe5bf88de5bf68dde3766dd1b738cd9b726dc632e6bc5af08d41aee8d2e34a561da6f5619a6d8cc602480b21c080ce1c6888df2b538d4e953814eb) else (if page < 6 then 0x4d392b644e91043ff0fb23c98d332fa0b8c26f4880155040f0d902df081c17d901640790264338bba2ef8bc24328a962b08fb63ec8ace3ee909e24789262518f6224889423d7894e3d9907a1a286821ad852a148854e374822608b822208c822a3dd813a0458e963f17fb1fdd8e4dfe5 else 0x3fe95973fe4faf55f4fb055f17e85cd8be45cd09bc55dd574346149e3448b72438cb5c4f2cb6643709463eb945424f935f4d7935d05b093905409340c3830b06ec12f8ca956162d58ab627d8810005863617d81360258025fe17ed5d0d73a5cb971c5c016d758cd5f957a15985569455))) else (if page < 10 then (if page < 8 then 0x8d45e068d0e3c58d09e078d063d38f0a3be67c555d8661fb58a19fc08649ef384f1edd8879eea84d5de778260bc78022ce7812279780de02883220a69660ae68c1dff77eda2d77e1bf46f7dbc56f09bab6bb1ad16ae1aad6a91a2f684da0668119fd6ab9a0867e585c44d97fe5ff0ff7 else (if page < 9 then 0x4a8d2f354016954b180066e79b8c227c01724a93c0495918c41f0c7f5f196f55fec05461f2283526a21b4f198a6626a4e293864df93724db936a4d9935802b0579cae817e3807088bae8312361255d31857523c88f1e43085b6171909a37d9096423839a353906e41c7d5e3e98de9e45 else 0x8fe22c78b25e540a5d71f7d8dc8b6bd5cac7fe9b4c6c39af46c4dcdf72458b86a75b278d6a0f283d238370edc35826e1798fbd8a5895da71021c3a293b940e8c941d4508ddd8772c5fb02315166d2a21153b10cf8cf58b92ec233f939d351562627b3200a846d7dcad635c02570854d0)) else (if page < 12 then (if page < 11 then 0x5aec8fe23854484c1c1d134503372465b4e54ed50b53fc28e51003ed085953654e447411c847d127c4e04c5d6c14cb131a4c7047113f82300dc4261239039b69921946c3e19d77cdddb7fc9ff78ec9c118bdda7c67e9cf56ca5b3371423276e8215b6d11c5389ce26f89b173b7ce22e4 else 0x89ae26a5b99212573d66e586518e41f97324f092585b8d02054122a25014bbf7ba44177039a732de4f8009b89042dad4d44eec3043f80f9b2648fdb2f2030006c4916851627d81e9ae46c2db326cd1adb8b0c1ab06b22527d41f226a19a946e69a9666fdb876e2227e6a25e27656a3bc) else (if page < 13 then 0x24785163ee048a3e04d0012444b02454b6511ecb6e649148f74152de7724b9f8a6983b5eb84f638e89760ac64e83d9c8db53257e28254ff53fd06395e3483f69112e20ab500568c9ecb69186aa01ce2690abc0890e3842d04e24ef5929fb85b7440a7c59e9e7b0a076738e078778daf6 else 0x8f2d441828e280108842b0edd9f015497d82e19de903b4af4147893038a5c3289795650245668685d0d73ff9a5e8d762645ecd2e30dd131e5c789702ebc2347bc06ed25dc68e4394f780ee9319333833d50188ed23ea1362e6dbea6f901ed8904aa6864c59515f49ff2789e1101a488a)))) else (if page < 21 then (if page < 17 then (if page < 15 then 0x242964c7cbcf18439d70a7119a5c786dc52577c17b902a0bd38912f48b163a912322bb01e13a56f1170422222f18d5d50812c8b7b75ec63a2a14dba32048893ce4f3a34d98c23f41b311f048fd616044258750d58a09db47ee9e5a07c9afb5ac0296212943e44d097208a9b2c23cda76 else (if page < 16 then 0x1a4d3487fae128827dbe86b24327430dfe301ec49c6c0928d7669c373c6e0727551e0e4f88b8951edb7b65e9b510121d6b71f991e5c758c46d4191f88c5b526a0991c64208a664858bb400418255cd785788db1c6c023ce024952e54622e66a5614611a50f12a184f48a7d7de24e9427 else 0x44080c4d3d33f4cfa3da4e9e098842c86926dd9be0d4d40c5564f1a8ad99dc089455e4b518766515b37710d34c09a59a27ee405703d8bc04b3c4a82401354261850a2bc480350e041f0f2037552a97c464f13218b6d4150c882750949da7384ccb68644341668cff60c51c2484221ae)) else (if page < 19 then (if page < 18 then 0x81a1bbd841df117afe2d4221dea06fae1aa670638f7559fe776a1c29775e4087e46209872e1db642a0cd679e0488e820d6867e3ac8f363db875e3b7902df314d911518b28ab174d60a171c99ad8658d031d5103b51195154021bd05df1d9b12f441011d9c0090b5f93533d7c366992df else 0x6581d5502d9be70dede3f50b954d69d157988cd39708d62b86488e2023fd4495df5e5652b147726c5a1804de2f66b15a684cad7d55a0dbbe0bd4be7699a07c63393b9673e0d167dd7f093516e10d0c1db04162071241a3d749008b5f485044e8da404d4008e2ea99ab45499d0400a35e) else (if page < 20 then 0x80dc33b1251da6765c04f0382226750d2637751e8868e40836949ca66ddd0c94c494ce8d21b4b3bec0496128b206af555578c5b4f76a4236783cf203c8cf244d64158628db435025d2205fd31b7b920476cd4f1f0b8236e51361ab5f6e36a7fb5fef10e5edf025046a66f1ee501e5849 else 0x432051119a419f49d48811c1406a345d5aa7ced5b210612f88911a9770fca826601ed0208c6f3139e1c33b6d00767082e912cdb576509ff432840510368e32373dd7a49d9d3e6f2402a74700fd7cb96ac65459e04e5130e76093044bc986705504d3653a2d566a606b39c901d6779ba7))) else (if page < 24 then (if page < 22 then 0x1199c62b2d6f31bac50d10a98fd5aba2245ab5e9d4ca52af2675582555131f49f9d8363b52ec50dd39d09906c1798e22880bded24ba864b653d1027c4947a77b222c3845bec8d957491bb9a4f624200a0501c5b73f9eb16b71f898a84b731f11512751e2431dfd99a6985eec7fa02b3 else (if page < 23 then 0x4c0dc387fb9aa03de93ba6e062a08ac92d2282c84137819985a95e60838d99352262544be883866659e87a49f9b7db96af803880b406d0197eec48f7d4e1c950ad2bc432882a63fc258044d5244b59302843151a6710e084c299951415315797551b4a9c50b6a3551c645d64d6700042 else 0x4130a4a4df121b36049de2ffc9fd353cc4d3628a1a45d517045a4a5d30b123136615b83178c59314d5fd48a8d924188c1c164861e18105f216b461818485d556b85e428a4d5e4078d6b4530c3a40d4a3502adf155218d3532610bb7c8c0b21e7d9d6599568563147c3610d99672ddf24)) else (if page < 26 then (if page < 25 then 0x1d787081fe996611159671d604d2213805a676c466673555865e06db65c59744f38750655d529660c9d913204824dbc56518ec5d818d51638bc8c3d24f4c7b18d95cd41ed254495561731f0db82a00a7e494d07a8e762fb8bea2fc59c14955258a1c2701044311115b28fd20f35e1162 else 0x2a3c0f75ee8c3c16d46065ee4de51e8c8867e85d6a75a184862cd2da5ee0e6059422f8019c452027dcc26adc6ec7e899463230e711e7846b21f86d921ecf1775a5a45117e2d625c528c4ad554555180d0034d3f44fcd8a23c787a11a9c6a6037c41c14208462da5f17388c6ad00cc684) else (if page < 27 then 0x20f58471b68845211c83e2100afe49a5bfa3bad0b761fd87e39ad2e94540efc610130f48040bc5edc0930235ee863a5ef92aac0e30400e1c54add3303a61c8038859879440e474f0cbf81297f66604f1632d63b072f8a9a5538d323885ffb038599d8ec4a9d2aa8e222b04a9b0394ccf else 0x93d5d1117dd548237c8de4cbd3ec552ccca44f45f87514e6d0371330343cceb39e44117a24d1634800ea2b84b701260af516f52d5331ca994d98e7b39f142512054264c8c80d1d10854)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then 0x1d3e4b53c364b592d4a0492d64b592d52fa92d482492d484192d4084210046492d49a10904b675465f78220800081c8dfa74e5bb965b05bd12388476ae44c989886ee2211d48770876061d40cc1a104b76564934210887e016198804c593517dd13e118d99217e130b2b2588816e175d else (if page < 2 then 0x92d599692d4a9792d64b5648e4b592d64b555464b592d5cf085acaaa92d64b592d5e7392d4adb92d4e0792d64b5738a4b592d64b51db0af301a24b592d64b592d64b592d52c592d64b52bd24b56524a9b92d64b592d64b592d64b5715e4b592d64b592d64b592d615b92d64b592d64b5 else 0x92d64b592d64b592d64b592d42a392d64b592d64b592d64b592d64b592d530892d64b592d531d92d64b592d64b592d64b592d59f892d64b592d64b592d64b592d64b592d64b592d64b5116e4b592d64b592d64b592d64b592d64b592d45b292d64b592d64b592d64b503464b592d58bd)) else (if page < 5 then (if page < 4 then 0x92d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b52e524b566824b592d64b592d64b592d64b592d64b592d64b592d64b592d64b54c664b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b57efe4b592d64b592d64b5 else 0x92d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b5) else (if page < 6 then 0x92d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d4af992d64b592d64b592d64b592d64b592d64b592d4f1592d64b592d64b5 else 0x92d64b592d64b592d64b592d64b592d64b592d531792d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d484b92d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b5))) else (if page < 10 then (if page < 8 then 0x92d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b5212a4b592d64b592d64b592d64b592d64b592d64b592d64b592d64b5 else (if page < 9 then 0x92d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b5 else 0x92d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b5)) else (if page < 12 then (if page < 11 then 0x92d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b5 else 0x92d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b5) else (if page < 13 then 0x92d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b5 else 0x92d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b5)))) else (if page < 21 then (if page < 17 then (if page < 15 then 0x92d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b5 else (if page < 16 then 0x92d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b5 else 0x92d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b5)) else (if page < 19 then (if page < 18 then 0x92d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b5 else 0x92d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b5) else (if page < 20 then 0x92d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b5 else 0x92d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b5))) else (if page < 24 then (if page < 22 then 0x92d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b5 else (if page < 23 then 0x92d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b5 else 0x92d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b5)) else (if page < 26 then (if page < 25 then 0x92d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b5 else 0x92d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b5) else (if page < 27 then 0x92d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b5 else 0x92d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b592d64b5)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then (0x25e11f9784765e119978447780bc05600ffc06202f013eb01d80ac017ac07602f015f602f015802e5211f948447881a4062029c4052027004e701b809c00f9c06e02f013ee02f013801f701780a404f0807c0320118403e01d008c201f00e80663e11d8f84663e111fc03e01b00bc742331d088dd01080740370807c03a01bb603b00f806ed807c03600bec03e01b005db01d8074037d807403600bb601f00e806fb00f8074037f00e806c01719088fe03700f805e100f806402f5c06e01f00bd700f805c00fb807c02e007ae03700c805eb807c032017dc03e01900bfc032017003cf017807c01f3c05e011007cf00f804401f7807c02200f8403a011006cd00e804401bd008803400b3403a00d005cd0088034017d0088034017080640220099202900c8026480a4022009a4032011004c900c802400b9008802400b48044012007c8044012007,0xa3e0a280a1209fc09e609b8098b095d092f090208ec08d608a8087b084d081f07f207c50798076b073e0728071206fc06cf06b906a306750648061a05ec05bf059105640536050904dd04c7049a046d043f041103e403b60388035b032f030102d302a50278024b021d01f101c301950169013c010e00e000b300850059002c0000) else (if page < 2 then (0x3c81c40d2067fa05d0268077e81740aa01dfa05d02d8076e816c09a01df20590248067c81640aa019f205902b8066c815c092019e205102480478814409e04da7847e9c06e02f014009e04a023003b3c0de05f027e7817c0a204fcf028813c08f4409e047007d3423f4d08ed34223b409a045006dd026811401bb40ba04d022cd025811401bac09e04b005db027812c017ac0b604f025cf026812c0176c09e04d025e9024811401364092045004e902c812408b2408e045004e9024811c08b9c09e047003e702b813c08f5c09e049023e2819408a005c502a811400b8a06502a8117f80fc05e01ffe03f01b807ff01b80bc03ffc07e03b00fff01f80ec05ff80ec05e01ffe03f01d80dff01d80dc03f3b097cec23f3b08ece817403e01e00ec06402a00d4e817407a01f00f007603200d4dc25f3708fcd816c03e01c00dc06402600b4d816c07601f00e006e0320134d816c07601f00e006e03200b4d816c07601c00dc06402600b5b81dc06e027e20310148047880c405e011e203101780a65e129,0xc0e0be00bb20b840b560b280afa0acc0a9e0a700a420a1409fe099a096b093c090d08df08c908b3089d086f0841081307e507b70789075b072d06ff06d106a306750647061905eb05bd058f05600531050204d404a60479044b041d03f003c20395037f0369035302ef028b0275025f01fb0197013300cf00a00072004400160000) else (0x5fc29f7f09ddfc26f7f094dfc23f7f08edfc2337f088df42f37d0b8df42837d09ddf425f7d094df423f7d08edf42337d088fb035816c077fc0f606b02dfd03d816c077f40f606b02dff03e81ec077790b8de426f79094de423f7908ede423379088f903b815c06fe40ee06701bf903b819c0affc0f207701bff03c81dc0af710a7dc42937109bdc425f71094dc423f7108edc423371088c081c40a20318103881a40630207103680c7881b40d20318103881bc0630207f03881bf881bc09e02ffe07103780bff81c40de04f8103e81c40dbf40e206d026f103681ac09bf40e206d035c081e40e2069e206902480a7c81c40d2029f20710348127c81c40d2065e206903380a7881a40ce049,0x8570841082b081507ff07e907d307bd07a70791077b0765074f07390723070d06f706e106cb069d066f0641061305e505cf05b905a3058d05770561054b051d04ef04c104930465044f04390423040d03f703e103cb03b5039f03700341031202e402b502860258022a01fc01cd019f01710143011400e600b8008a005c002e0000))) else (if page < 5 then (if page < 4 then (0xf605f02e016e0b2053025bd817c0b805b82c812c036f705b825c06f6e0a704b80defc16e09701bd882b4152091b105782b4123620af05682a6c415e0ad055f582b415608beb05d82b4157760ad055822fac15e0ad055dd82bc15a0abe905c82a4113620a90538226fc16e0af053f382dc14e087e7057829c10fce0b7057829edc15e0a7043db82a414e087e705782a414f5e0a9053821f84142099048f0828413a091e10508274133c20a104f82478414209f04cf0828413e09de106c82841334209904b82275c16e097043eb82dc13e097b704c825c10f3e09904b821f841a20a1048e782bc12208fb1056824411b9a0ad04e82373415a08d042d6827411a085cd056824411b5a09d0488236b412208d042ce824411a085cd05682341175a09d046822eb412208d045e482a4132089c9054824411392099048822724132089042d48264112085c9048822410b32091044821724152089043d4826411208799048822410f0207d03c81c6040fe079038c081fc0fa071bf85e6fe171,0xbdc0b860b300b010ad20aa30a740a450a1609e709b80989095a092b08fc08cd089e086f0840081107e207b307840755072606f706c80699066a063b060c05dd05ae057f0550052104f204c3049404650436040703d803a9037a034b031c02ed02be028f02600231020201d301a401750146011700e800b9008a005b002c00160000) else (0x3f41c20dd06af083741aa0cdfd07083741b7c20dd06d8337e41c20d904cf08364192099f90708364193c20d906a8267e41c20d906af083641aa0c9e106c835c133f20e106c835f841b20d7064f0834419a091e10688334193c20d10678247841a20cf064f0834419e0cdee06f034019e0ca063023bb81bc0d0067832818c04eee068033c1940c6047013bb81bc0d0067832811c04eee06f034019e0c6047013bbc1be0cf027e7831c11e04fd1067823c09fde0d1067813f4419e0c7027ee833418a08ded06e833418bd60cf065822f6c19e0cb045f5836c19e0cbcf066832c117d60cf066832f6c19e0cd065f4832418a089d90648314113d20d90648317441920c5044e4831c18a089e9064831c18bce0cf063821f5c19e0c7043f3835c19e0c7cf064831c10fce0cf064831f5c19e0c9063ea833418a045d5066831410baa0c90628117541920c5042ea83341920c5ff05f82bc13ffe0bf05b827ffc17e0b7057ff82fc17609fff05f82ec15ffe0bf05d82dfe817c0bc05d82c815409afb05d826c077f60bb05580eeec15609b01dfd82f417603b,0xcaa0c7b0c4c0c1d0bee0bbf0b900b610b320b030ad40aa50a760a470a1809e909ba098b095c090608b0085a080407ae077f0750072106f206c3069406650636060705d805a9057a054b051c04ed04be048f04600431040203d303a403750346031702e802b9028a025b022c01fd01ce019f01700141011200bc008d005e002f0000)) else (if page < 6 then (0xb1018d780beac05752029a7013d28096840433a01d9b00dcc80665c02f220118f007c680362c0171200987003c28016020fd07c8386020ff07c8386020ff07e8386020ff07e83e7fc1f60f705fc041fe0f705fc041fe0fb05fc041fe0fb07bff83ec1b60bbff07d83ac177fe0fb075836ff41f60eb06dff83f41f60bbff07e83ec1b7fe0fd07d83afdc1ce0d705bff83dc1ae0b7ff07b839c16ffe0f7073835fe41ee0d705bfc83dc1ce0b7f907b839c1affe0f907b82dffc1f20f706bff83e41ee0e7fd076833415bda0eb06682b7f41da0eb056fc83a41920a9e90738324153f20e907382a7e41d20e7064c041c20d1050c041c20d9050f083641a20a18083841ba0a1e106e836414301070837c1b3fe0e106f827f841be0cf04fff83841be0cf8083f41c20ddfd070837413bc20dd0668277f41c20dd066f083741aa09d,0x9f809e309ce09b909a4098f097a09650950093b0926091108fc08e708d208bd08a80893087e084e081e07ee07be078f075f072f06ff06d006a106720643061405e505b605870558052904fa04cb049c046d043e040f03e003b103820353032402f502c6029702670237020801d801a90179014a011b00ec00bc008d005e002f0000) else (0x1dc0ce027ee067023e9033809f2811404bd40ca045da065012ed03281175819fd817c0b7740b601bf605d02df702b805fa815408b640aa045fa03d00efd01e80efd01d8077c80e4033e4072029e4052019f203901bf203700cf2037014f500afa025ea039cc02be80cf9019f6037019d2025002d500e8057a015002f4032015ac01a00bd80340177004801e2803400bc506271408901040ff81fff40fbf607bf903cfb81dfd40ebde06fed036f581afa40d3ce067dd02eed816f640b3ae057d502ae881473409b9604bc9024e3811efc07f72039,0x69d067c065b063a061905f805d705b605a205810560053f051e04fd04dc04bb049a047a04590438041803f703d703b703a30390037c0369035603430323030302e202c302a40284026502460225020f01f901e301ce01b901a4018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000)))) else (if page < 10 then (if page < 8 then (0x1b20d7063ea831412bea0d5062fa83741abba0d5062ec835412bb20d5062ed835f6c1abae0d5e406a03301900c50427203301900c50420113f417a0adbd0568277f417a0bbbd05d8276f41760adf905c8267e41720a9b90548267e41720b7b905b8266e416e0a9f405e02e01640a404a7a8257d414b4a095f505ede8257d417372095b304adc82ceec16e0b3ad0528216b41520a5d504a82175413a095d504c82566412a0859d04c82572c15608bcb04d822f2c11e08bab047822e3c11a08bc7053821e9c12e08797047821f1c1120878f044821f1412a085c5046821714112085a50448216341120858b043c582161c10bf40f2075da06b015fb03681af781b40d79c08e027,0x82d080b07e907c707a507830761073f072a0715070006b7066e064c062a060805e605c405a20580055e053c051a04f804af049a04850470045b04460431041c040703f203d003ae038c036a03480326030402e202c0029e027c025a0238021601f401d201b0018e016c014a0128010600e400cf00ba00a500840063004200210000) else (if page < 9 then (0x75638181c40de064017dc010007103701a009a030be02000fa0740360170079d58e06071037819009f0007d03d01d00e206e03601a00780309802c011004802000d0050018009d40da066032c115b40ba04f026c1152703901680ac05400949c04401200500180097903a00f007003201200531b17e416c036c6c5f905700bafd174415802cbf45d105400a2d415fc13801ce5870307201936d1ac41a8054eac72d07501aaaa022810800a00276b07c01e3880bae200eb880b6e200dbb583f80fddac1f807cd5c687d1065fd0c65dc6c5fbc685f9bf45d3bf05d1b4c57faa808604200180091c02280f004001d00d0017b81760b0057829811dfc0fc07803841bc0dc06803001410007e03841bc0da06c03501a00ccdc05c827413408c9d01e807c03c01d80a8035ea0e805802a414dc506683263c05e01f008003e01a00b5c010007103601a00a0030e28134093fa0f506afc83d41abfa0f907af5832c157f60eb055fd83bc1d7da0eb065fd83b41d7de0ed075fb839c14fd20e7063fb83a41cfd60e7dd06d826fec1ba0dbdd06d832fdc1ae097,0xca30c570c000ba90b5d0ae00a710a3509f909af0965090e08dc08aa08780846081407e207b0077e073f071a070406ee06d806c2069d06780660064806300618060005e805d005b80579052204d9046903f803bc03650329030602af02580235021301f101cf01ad018b016901470125010300e100bf009d00880066004400220000) else (0x10007f83e81ec0ee06f7e83e81e80ec06e02f2000fd07d03d01b80bcf806c83581a80c804c4a00d003001480980117804001e40ec06802c7e03741b40d406602737817c09f04d025811da00b00488238118088ee05802bc1540a60477f037c1b40d6067027ba01b00d00648318111b00b804c8258128088d0050024411c08c0446c02e014009904a02230014209e04e0260121bc0be050027c12c08ec8054024011208604263029812c08e044021ee01600a90530290111f00f007483981c80c8f807803a41c80c80547c03c01d20e607202a3f01e00ed0750390199d80bc05802b414808cec05e02b41540a40467602f01600ad0550293c01da0ea07203301590007e83e81d80dced610007d03d81dc0de03f4001f20e806a8314171c50648216aa007c02200f00247007601f00e8064019d00e077804001e40e807103380dfa01b00d006483181891e01f00dc04001f00d004400fc505b80df5c18e0b80500264129b00b8050026412c094b604800d802155005e01f0078012000fe07d03701b00bc05b02680fbe41d00e1067832418c088e202cf8a0bb01df5638185c0100071032013c09a030014c001fe0e106a834019e0c5c805402601120860424e817407a01f00ec05401a8003841bc0d50680317811ac66c0b602b811c07c03801b80cb880c5022ff83d81dc0e706f036817c0bab4c09c00e5a604c0063901a80cc06282a4122089ee05f02bc1540a604766027012008d0450212aa002800c004dc05e028013a09a0465f010007d03d01c40ca03b,0x1191114710fe10b4106b10210fd70f8e0f450efc0eb30e6a0e210dd80d8f0d460cfd0cb40c6b0c220bd90b900b470afe0ab50a6c0a2309da0991095408fb08b1088e084f080507ed0796074d06e906c6067d0634060505c60556050004ea04c7044703f003a70350030602ee028a0267020401df01ba0164011b00d200a000570000))) else (if page < 12 then (if page < 11 then (0x71019e04f8c01a409204501c00800320148c012407002000c80580297804001e40ec07103280e2e008003881b00d004f01846006e02000c8050022007be02000fa07402d80ec03b1c02e00f004001d00a002e3807b02d80f004001d00a7c839c1b00d006783241117e03f81e80ec07102f00faf808003e81e80e806c01e5f00fa07a03a01b00b803c9401a007003001480900117804001e40e806802c00e29806c02e014009a04a0064400a00300088038018008bf02000fe076037017807d7e04001fc0f406e02f00fa3c05e01f007c0340160074780bc02000f806802c00e8f017807c02000f805801d1e02f00f804001f00d003a5c06e01800bc0540260075c00e206e03601a00a0030b802000e206e03601a00a17004001c40dc06c03400c2e008003881b80d00500185c010007103701b00a00308f00f804001f00d005801d2e03700f806002f015003a20050018008002200e0044400a0030010004401c00c8c016007002000c80500111802c00e004001900b00523805c01e008003a0140066282f01600ad0550216000fd07a03ac1760ade105c026412c0940444001fa0f406e033415be80dc06c0354188094dc05e028013a09a04a6002fc1740b6057027bf81800bf05d02d813d0007083781b80d80686e02f014009d04a0232020fe07e03e01e00c0ae04f024011e08a04362029012808c0440217c01800b105702a0121d00b80548298148088e805c02c01520a40447603701a00cd0620233b01b80d00668328189940aa04d023811808bfa07703b01d60ca0556c03401920c60620223b01b80d006683281190007c83d81e80e805c4001f20f607a0360171f20f607a03a01b00b8be02000fa07a0360173e81bc0dc06d8328135fe0fa07b03b81bc0be,0x141713f41390133912e2128b123411dd1186112f10d91082102b0fd40f7d0f260ecf0e780e210dca0d730d1c0cc50c6e0c170bc00b690b120abb0a640a0d09b6095f090808b1085a080307ba0770072706dd0694064b060205b9056f052604dc0493044a040103b8036f032602dd0294024b020201b9016f012500dc009200490000) else (0x3f41f20f60708360171fa0f907403841b00b8d620d702d01531b02d815c03601765f064012344833809da2419804cbf00ac0165f805400a36d83680b58d016c036c680ae0176b106b03500ac054bf40ac05400b00517c04001f40f407902e00f2000fd07a03841b60bbbc01e40ec074038816006fc509d01e807c03c01d80dc0350007f03e41e80e106b02d81331e01f00dc03e01a00c804401dc20bc04e826812808ce2833410b7804001e40e807102480665007103380dc0600290124600b0037010007c0320088e013407802000e80680297803f81e40e204901b8066f808003e81d00e206b01dfb039c17c0b705902a406d7102500a803400e006002ef207603701a00ce0460134a40e806c03401940880249b81d80bc05802b811802d1f03b01b80d0067023009a3e07a02f01700b604a00d47c09402a00d003801800b8f811804c016007002000f1c03e816c07602000e8052000f907a03601920a9fb07503841ba0cd05d7c83841bc0dc0680283a01700b0054829010f700ad0548298122088e705c02c01520a404473832416e0a90520222dc1600a9052026410ffe0fd07a03841b60bc93019805c028013801a4c06601b00a004e006ff07e83e41d00b7fc07d83a817409bfd06a828013a09ab604f026012e086e605b02a014e086ea05d02b815608ae605b02b814e086e405602a014a084ba04f027013608ada04f027013608afc07d83a81b40bad605b027812e086d605b0278130097d404e026012a084fc07c03d41c80d4,0x1152110910c0108e104f102a10050fe00fbb0f960f710f4c0f270ee80ea90e520e080db10d4d0ce90c850c3c0c190bc20b6b0b140abd0a660a0f09b90962090b08b4085d080607af0758070106aa0660061705ce0585053c04f304aa0461041803ce03840348030c02d002940258021c01e001a40168012c00f000b40078003c0000)) else (if page < 13 then (0xe806801e00e006403001480980480148003e81d00e206b01f00ec06002f0074001f40f407103280f0070030014809ad80bc05801f00dc04c02000f806401d0007d03c819c06e0300148092000fa07402d80f807602a00ec780ae04f01f008003e0190074780bc03e01d808003e01d0074001f40e805b01d808003a014fa07903881b80a004901800663c05e01d808003e0160075e010007d03c815c06e019d806402e01500a004c8250120084db05f02f01760b205500eb8419a0bc04e82501237003881b80d80680278124061c407c824758871025208003f815004001f00d7e83d01d60dc06682ef5883c00e1ac40d40660324b80e206e01f00dc05e0290076b103f817c0a801fe202000fe07a038819c07c02900b5540148064014009eae6b1d62023d62013eac7030be02000fa0710330170077d58e0607d03881b40cdf20e705b82c01520a4c680ae05400dc04f8d8ba20ae05400dc04f5f8120010d620e00305c010007f03881b009e030008e6832415a099042dc010007d03881940a004901855400c8044014009c680ec05d80b8058028d806482e0132096042fc83241600a90520267d018a0bc05c02c8132085aa8110027813406002000c8047ab1c0caa812e037019007c03001780a401c0048003e41ec0e106a82e2aa012402200a004d54027804401e004aa8110028013c08a030010004401910027812406002000c804401d1002800c00400110070017b51c0fb81bc0d0067832810e04eec070834019a0ca05682775881680ac054be02000fa074026811407800d8003e41c20de06e0340133c20de06e03601a009d04cf083781b80cf0648280133fe0e106e03601a00a08003841bc0d8068030013c0980487e83841bc0d80680283841b60bb0500274129c20b00488238118088,0x147413f8137b12fe1281121e11bb115710f31090102e0fd70f800f100eba0e710e0d0dea0d770d2e0d090cd70c730c340bc30b840b6c0b540b3c0ac90a7d0a3409f509a90984095f08fb08bf085b081c07d00787073e06e8068205e8059e055f052004ad044903f203da0384032e02fc0298024101eb0195014c00db009200490000) else (0x197c38a0d5bc02000fa07903401600719a0cb06282f01600ad0527f03ec1de0da05d4400e2050014807c0320110074400e205001480800320110074700b802000e80680190007e83b01c80cc0640314178084e283000a200fcbe1c5032eb103c81680b2019f405e02dc1640ad0548252aa071023c02f015808003e0048c01e40aa037010007c033ac425c07b03b81b80c803e01800bc01d6e08003c819407803701900c0052014d6205f02a013c03f760b005682a814808c8003e41e80e706382e32f8314098048022d5402780bc01e004ee07303781ac0d0067832819004ed006282c012208e042f5638185c010007d03881b80a0030014e3405b02b8150027c505c02d81600ae0548216000ff07e03841b40d806a033c1980c98003fc1f20e706c0324171d58e060e607201980c9d58e0617004001f40e206e0280124061780b803e01e008003e01d00d0038019d58e0617007201f40f20710370140061d58e0617807201fc0f207103501900b10007903b01d00d003e01b80c804c0168003e81e80e806c01f00ec05401abc05801f008003e01900b0038011c407a03301900c505e02e0133fc0fa07102780ec03e01d008f1010007903a019c07c02900b44009e049018007c032011fe07d038819408803b014ca00d003701800bc0520248e017007602000f80740197003e81c40dc06802800c23e08003e816c07602000ec7009a03b010007403200bbc02000fe07903a016006f1802c00dc04001f00c80523005802b80dc04001900a7b03b81ce0cf06482dc1531e03f813c05e02000f806bac19a0b00568290117760b0056829013a08b8c015c09202000c801fe41e80e706c032416f1802c00dc03e01d00cff83ac19e0cd05d82b6e9027012001c0085d204c0240030010ba409e04c007803174813809800e0063e41aa0a004c825b58955023c0d402f015007c02000f807401c004bc02000f207403401800b405402400e0030012,0x1629160415ad1557151b14b714531409139813681343130412ae124811f1117110f410b5106c10220fe30fa40f340eeb0e6b0e2c0dd60d580d010cb50c350bb90b390ab90a3c09cc095d08f90897083307dc0787073006d90682062b05d4057d052604cf0479042203d90390034602fd02b3026a022b01ec01ad016e013200980000))))) else (if page < 21 then (if page < 17 then (if page < 15 then (0x47009a03b010007c03a014ee06f034019e0cd04d822c09dc507d02f81780bb055026ae9027813809804800875881c40d406902280a72f87140b4056fc07803901b80d0066831015808cc505c02c01520a6042f141ec0b805b82c814c096fd07603541a00cd06482335883581a807902c81278a04d002eb10e203fc1fa0e1c906282e01600ad054829b8803f00ff5638187142e008003f81c40d004d0184001fa0f40758370179fe0fa07c83d81dc0e1067c780bc037017808003e0190074001fa0f4075832c179d58e0655409701b80c803e01b80c005e00e0027b02f816e0a604b00db880fa05f02f011e08bcbe1c502aff03e41ea0c0008f101fe0bfcbe1c50660323ab1c0c2f808003e81e80e807103300f35884780ac05402780f804001f00e803b8185e01f80f807801c8092019e283841aa09f048dd00480042e8026003174013c01eba009c00e7f03f01f20c0008dd02d3808ae916a4045748b4e09e011007aec13e09b0430212fc04a015009804801e40e20300137c03c01c80c805c02c01520a40445d004e02600420118003e81e40ae0370100064029ac40e710027813406002000e804401d7004001c40dc06c034013c09b7004001e40e206e02800c0053fc0fb075037c175fe0de068033c1940c60578246000fd07a033415a09de106e02f013a09a04ccb80dc03e01800bc05201f003e8033c15e0ad048823011100070835419e0c5050013fe81c40dc06802800c00520260045fa05602a00e2031008de010007d03c81a00ae038be02000fa07403881ac07802b9b02d80ec03e01b809802d1002800c003a01100700239c1920b005782a41480888c0160092029010006402997c38a085,0x135312fc1299124211f611aa1178110810bf106810120fc60fa30f640f0e0eeb0e6b0e210dcb0d670d1d0c830c3a0bf00bcb0b8f0b6c0b3a0aba0a3a09d409970972094d0928090308c708a2087d083e0802078f071f06e0067d06650601059d053904fd049a0450040703a3034d02f60287023b01e40180012900d2007c00250000) else (if page < 16 then (0x11802b812403e019008f8030015c0a804800c6000ff07e83d01b609df6073833c1920af054fe83ac1600af0568293341760b005682901179e0c905782a412c0878e00ec03a019008802f8812e03881ac05e0298003841bc0d80680277ab1c0caa812e037019007c03b01800bc01c0048f017806e02000f806801d800b704f027013209604a0240111c401f80bff419a0ad0548246ec1600af056829011974013c0980480087fc1fa0e106f034019a0a0e406e033c1980c505d82b414009d048ec035416e0a004c825afc07f03c81c40bc04f01f00df5883f41a80d006782800f205900cf5836c17c0bb04580eb601700a004c825011a08ade06782f81760a004f8264109920910450226bf00dc03201700500134015a0a9050027c123a00ad054828012208eaf04f823c109b6c1b4057ee07302f816c0af055027c10c084c50548244114089cf04f823c1090007f83901a80cf05f02df2415208a044e682b411a086cf048823c109dc0be05782b415208e04257e2aa804b3c15e08f0424502181098d8ba20ee04c823810803601700b005197c38a005cbe0c5038814409e045cbe1c507e83e419e0a00307f839c1bc0d806b831812db00a004c8258111e00d006002b81500a00488238111dac2000ff07d03e01dc0e606f035b58974013c084027803c009ac42fc08003f81f40dc06402f015007dac42fc0e406a02000fe079032015009e03eff07d03e41dc0de05f7b82d81500a70434001f20f4070832415378092037017808003e01900a003ae008003881b80d8050014c780bc03e01b807c03a01a00ccb80ce04f01f00c005e0290077f83e41ec0ee070833c17797c38a06a0335d204f027013001e00af56381847c0fa07903b01c4076038,0x13d11387133e12f412ab1262121911d01186113c10f2105810010f910f6e0f320ee90eaa0e540dd70d8e0d2a0cb70c6e0c180bb50b860b3a0af10aa80a790a5409e409a80979092208f308c40895083f081a07eb07c90749072406d8067f062905ed057d050a04b1043103a4035b031f02d50266020f01ab014700f100bf00730000) else (0x6b12aa04b80dc06402780f806e03001780125c06e02780f806002f0150047fc1de0cf018e3405702a00e2031c6c5d105702a00e20318003e41ec0e806c7b03a81c80be05b82a412c036f707382e01600a905264831c18a0b805802b415397438a0f0028813c02374013c09801b805f901980c806282f01700b205202123c05b02780dc04001f005eb10bc03e010007403881a80c8037e203f818009e01fe5e0600278130090010c001fa0fa06a8314179c80cf05f02dc1600af0425001f00c004001f00d005802200e0045d204e02601200150085c0100071032813c08a030ed610007703901bc0d405f01f80f1fe0e406782bc15a09f0488213a01600a90530223b01600ad0550233c01800ae05602a006374023009c04c00e00400160046a033c1760b7050027c109fa0d0066832815a09daa805e02e00f807801f00e806401c00c0026b12aa047810805402780f806e02000f8012740ee07603ac1940ba01f00f007603700d63405b02a00fe07903881b80bc05001f00c2000fe07d037017807602f010007c03a00ebc046010007903a012408a02000c8052f013605b02000fa07903380f806e032b603f81e40e206e02f00f806e03200b75638184b80e206401d80dc06002f0074001fc0f204f01b80bc04001f00cc001e40e807103701600a0029008fd03c81d80e206e034013c09a038d005001800a404801f00c804401d7c08e02000fa06c026808003a00cbc05c01f00ec04001f00e80380197e04001fc0e205b02780f8077ac438817c0bc01f40f20710326783341960c50500264122084cbe1c50b801fc0fa07102800c3fc1fa0fb07c83901c20cf05f7082ec16e0af053827c108037a003c018007c03a014008802f8811d03400c005202000c80238813c07c02f0150080022008cf064831c18a0af05682463e06702c015c09e03700ff1427406b01d80dc03e01de283fc1d60be05d82c815b1e02f00ec05e01f00c802f7819e0bb05b828013e084bc01f40f207103380e004fc408f008003e019007002f880fd076037015a09b0467c83a01ce0af05682a6000ff07e83d01d60ad,0x1807177a171616e716a8165c161f15bc1573151d14d11492142213cb1358131b12cf1285122f11b311671110109d103a0ffe0fc20f790f130ebd0e740de70d5a0ccf0c420bb80b3a0abc0a3f09bf094f08df087008010790072106bd065705f4058e052b04c80466040203a0034a02f3029c024501ee0198014100ea0093004a0000))) else (if page < 19 then (if page < 18 then (0x2000fd070835019e0c90628283e41c80de068033c19a0b005682a411c08bfd07c839015e0ad054fe83e41c20d40678334133c4070827c133fe0f907203841a80cf05f7101f20e10600047880e104e82679019e0b005782b414c08bfd076839815bc80cf05f02bc1540a60427083741ac0cdd606682ec14009d048f083741ac09de202bc15a091e106b02ec14009d0467c83681a80b70500264129c407f83e41c3c4070827c13b740b6059c001fe0f907703781a80bb057ff83bc1c80afee07202f81600af0548238109d58e5a0f607703a81d00e4063029b901bc0d0067832818c0af04270837c1a809fe106f835019fd40e405b82a414fda0e606682b7fc1de0e4067fe83841ba0d6f907083681b3de0e406782bf681ac0d4ea0730393880ff07582f015e09ae200cf8807101880b3f41f40f40760384179ac438808003e81e403e01d00cf0833c1600ad04c8247f41cc0e405d82c015a0a4ea06d033819608de203fc19e0a004f8213f41f40f406e03341780ade204e80fe05b01500763c05b02780f807602000f80472f07102800c005400c0051ac42f008003e81e40d005d02d00e38803dc681c401700b0051b80bc05d82b413a094045eb10e203e40f8060e202b4152091d6211e02a013c076037010007c01d74823c09e04e024007c03b010005802000e8f00f807602000f807402c00ec005e027813a09a04c025012008cd621c407f03f01f00f0d606682ec15a0a004ef0303e81ec0cc06401deb10e204bc0fa0790388193fc1a80cf05b828013e084b802000f2071037013c092030,0x11fe119a111010c7107110410feb0fae0f7e0f280ef90ea30e740e2b0dfc0dcc0d830d2d0cfd0ccd0cab0c470c180bb50b420adf0ab00a810a450a1609e709b80989095a0938091608cc08b60886083d07d7078e073806fc06b2065c061205ae055504e204cc048d043703f803c8035502c8026401f401a8015f011300ba00640000) else (0x1c80d406783281920c606002bc14209e04e0260109c80d406783141600a004e8246aa01c40dc04d01f00dc05e0290100044009d80bc05d82c015a0a4045dd208e027013009001e008003401000673032018e097bc02000f206802a81140718d016c09e03f80ff8a0d5042e5d066032018a055022c001fe0ee07203781a80be05bf2035019e0cd06582f816e08401b5e02c015c07c02000f806401c0088003f41e80e606e0314179b00c805b82a014009904a02401099781800b603f80fc03f1802b811c07002000c8053ab1c0c2f00ff07b839016e08003c81c40cc038d621c407f81f00c1f00f706c8350190098bf02000fe06b02f013c07c03bbe05e02ec1640ad04e822c075c40bc04a010007903880a402f9c09e048023c10b1002280c00400110070016e807101f20e10606c032417009904b025010fe80d505e02e01640ad042eb10e201f40f2071037019406197438a0cc06401975881fc0be054027f703ac1bc0d6068033c19008e045d54094046006e03001480980400190055d004f02700b601bc505e02e81600ae0568217f41f20e106f0340141900a8048023c112084d7064031c17c0b805b82c814e036f6074039019e0bf05782b4156084c705b02a014fc80e106a034419e0c50426b103c81c40d4069d625d02aaeb1070836419205602a71027407d03580f803400b9401a006e030014804400f5502f206e03400f806002f0148098009f80f807203501980c806282f01700b28003f81e40e805702780f804001f00c803b5c18a0b8050026410bc80d4068033c18a0b005002641236a012004f017804801e004cba1c50428196d80dc06702b80f807003701900c005e00ec6c5f905f02e01640a604b00dbe41b00c5050026410bac426c0b602d016408a03e01c00dc06555009e01f00780138a13a01f00f0076032015006bb81a80d006782f814009f04272033c17c0b0057821007403601672033c17c0b005782b41098d8ba20e406782f811c08401700b00510007e03841bc0da06a03401980c9,0x17151671160e1581152b14ab147c142513e613c31377131312a3123411dd116d112110ca10300ff10fa80f440ee10e7d0e410dea0dab0d550cff0c990c5a0c1b0bab0b2b0aec0a960a4d0a040994092408f5089f0860083b07ef0798074106c1064405ba0571050104a8047603ec0386033d02bd027e021a01b7014700f100710000)) else (if page < 20 then (0x2000ff072035019e0bb04fc7007802b010007403200bcba5d00e2847813805e01f008003e01900772034019e0c505f02bc15a091c505d82dc15a0a9048e5d2aa071423c08a02780f804001f00e8028009974aa81c508f021409e03e010007c03a0048003fc1c80d406782ec16ffe0fd070833c132091eac7030b802000e2068026812406002fe106482a414009904a70833415a09d04cdc02d814009e04c8217ab1c0cc6855409702d815c06e03200f806000e0026e03141780a004e8217880e106a028013e08ee106a834019c0cd0620230115a242f017009403e01e00ce06602dc10003701800a72f85c01f00f0066032010004f0187030be03f010007903901b00cc06401df101d00e406c03501a00cc064831ba01aa0d006483181119783880c005600b00435f806e01f00b8028009ac43880f804081c78808003c812405202000cdb8280132094048821f880c0057027807fc407703a01ce0d606703201320979904882281130007e838419a0b00568247701a007c03001780a404c00e00470835416e0a004c825b8415a09e04c0244043c5056824404374013c09c04c0086740ba03681ac07c03c01d80ca3004501b808003e019002f6b07e83d81dc0e106f02ec0fdce0d8068033c1920a90445d008c027813809802c00df3c15e0a9050026412397438a0cc0640016e007903881b80d80500187102000ff077037815a099e204001fe0e4067827ee015e0ad05482981117403880e10480086fc02a0130090004f083681b20c9ed61c40bc03f41c208003c81d00d00388003f41f40f407302b72e87141980c8035019a000f9073835c1930007e83d01d60e104ec001fa0f4076038413b5502200500278114060027010007402200ee807083401920c605482671b155015c09e027803c009600ae04f01f00e004001f00c805001d0007c83901c20d40678314140084f006602e415c099d625d009702780dc06401b80c005e00e00276b07e03e0102071,0x1666160f15b8152b14c8147f13e51358130112b8123811ef11b3116a10c3107a10300fcd0f260eb30e330dc20d790d2d0ce10ca20c4b0c020bc50b540b250ace0a5f0a1609cd099d095e08fa08a3083d07e7078e0745070606af0658060e05c50586054705180498044e040203c5037b033102a4024e01f50179010800cc003f0000) else (0x6b10bc04a016e08003c81a806e030014de025c07d03c81c40ce03e01c00c005e00eaa8110028013c08a0300100074032011aa8110028013c08a0300100074022006d621c50bf05e026c08003f81e40e203e01c00dc05ffc0f906002ec16e0a404a00472e955038a110042813c06002000e804758974023c0d404f01fc0a803e010007401c004d6217c07e03e010007a02b011407801dcba1c50428130091fe0eb070836c19e0cd04d65d0e28354098048ba055408e00f8076038010007c03a019008803ae008003c81c40ce05002780c3f41f20e106f03601a00b7cf06282dc15e0ad054821bf419a0ad05502a4119ac4ba455504c0063fc1c20d406782bc13e09904267831416e0af05682a4133ac425c066032013c07c03b01800bc023550220050027811406002901000740232e038813c07c030017809801d0007f83901bc0d405b82bf5887101f20600106362e8871005c02c0147f833c17c0af055029810955023c11c01f00ec06e02000f807402200ad6265d2aa071423c0d406603200bc03e010007c03a00eff07203501a00cf064831416c09e04c024411c0898003901c20d4067831413a0910424001ec0ee06f030017e0b6057027b2e955038a11e042813c07c02000f8076aa04780bc04f01f00dc04001f0050012aa071417c0bb05b82b410801f00e806c00997438a0fe02f813c03f974ba01c508f027010a04f01f008003fc4070833c13e091bf02000fe079038816c07c03b01b80bf841b40c905b8264123fa0d505d827412208bc6c55409702b813c06e02780f80760300178018009c507083341800b605882b813e099048f56381955025c06e03200f806002f014807c009c505f02f01760b7055026a000e106a833c18a099048813f9019e0be05782b4122084ff072033c1760b00578213fc1c80d4068033c19a0c605d82dc11c08401b65d0e285c02020e106a81c40dc04f01872035019e0c505782b4140091eac70332e85c01980c804001f40e206402780c2e008003e81c40dc04f02680c3b583841bc0d005001f00f11802280e004001900b001758974023c09e04c015009e03e01d808001dfe0fd07203841a80cf0628280122084ff07e83901c20d406782fbfc1a80cf05d828013e084ff07083541a00c50506b12e8047823009e04c021009e04501f00e006e020bf00e405782ac14e02c0147f839019e0b705802bc1095e0ad054827411808b,0x1b631ae31a5819d8195818b1184e17ce173416b41675161f15e0154614e2148c143613ed13ae134b12f5127511f51191113a10fb10af10590fcc0f180e740e030d920d120c920c050bb90b390afc0a7e0a3509ec094508c7082d07d60772071c06c6062f05af054c04b2044e03f5039e03110294023e01e8019f00f8009f00490000)))) else (if page < 24 then (if page < 22 then (0x65d2e807140b401f00c805c014004e4067832c1740b005782b0152084d621c40bc02000fa0790100074033ac42f00e106c826410007f0340152000fa074036013407601f00e80478a07d03701ac07603701800bc01da00b005001800a4040019008803bb81760af05682a413a08e0424001f20e1067831413e099027ff839c1c80d4067831c1760b78003841a00cf062827413204f8003e41c20d4067831413a099cbe1c50b802000fa07103200c32e87141a80cf04881c40de02fcba5d00e2827003e01b00c805f8419e0c906282dc13a099022e362fc83f81800ba057027807fac438807d03c81c40dc0500185f810007f03d01e40e2037017f2035019e0c505802b4140091ff070835017609f04882381097003c81c40dc06c0278134061f40f2071033815c09e04d01c5f02dc1640b0054829010e036fa079038812404001900b002290079033813c092019008ee03601700ad04f8274133fa0f907083781a00bb05bc001fe0ee072035016e09fe283f419e0af05682a41337003c81c40d604f02680c2300790248080032014008f2033c17c0af05482441097804001f40f207603880a6000fd070837819e0cd04cfd02f81780bb059022c075fa0f9073838415a0a904a4001fe0ee07203781760b79b02d80f205701d80dc03fce0e406782bc15a0a9045c001fe0fd07c838419e0c9e061c408f81fc0f207102f4780fe04f01d807c03a011c505e02e814009e04e8217b587101c20cf03f01f3fc19e0af055029813f1c01d807c03a011002db82c015a0a90488237601520a004c8250123c20b7057827c1335e0ad054826410ff20e1060027c13bfa0f90708364177800b605400e40337403880e10108047f01800ac04e00f7f41f20e104c8246000ff07d03b81a80cf05be5d2aa071422008502780c0052020008f141c80de06a034019e0bb05b82bc13a084c505b82c015e0a9042fb03781ae0cf06482dc133fe0fd07c83841b209daa811e02f011407c02000f803801a009,0x16af163c15cc155914e6147614051396133312cf126c120811a4113e10d81072100f0fa90f430edf0e7c0e190db50d530cf00c8e0c370be10b8b0b340add0a860a2f09d90982092b08d5087f082807d1077b072406cb0674061e05d20589053f04f604ad0471043503f903bd03810342030602ca027301f30168011f00c900800000) else (if page < 23 then (0xd1217006602000f2071032013c061d80bc05782b414808cfd07c83d01d80e104eeb832416e0a6047022010fabc38812e09403e00e206601800bc052024d7067831c17c0b805b82c814e036ae053827812008f0454001fe0fd07c83b81c20cf05dff83f41f20ec05df5638185c0100071034014009e0450185f80e283f419e0af01600a00317007e83e41e80e407082ec10007f038813c060011d621c40bf047810007f02a008003f0007f83f41c80e106c83501a00c505802b415209d0424001c80e106f033c18a09d04c821009fc80e106282e81640ad054827813a0998003e41ce0d8053f703841a80d006782f813e09d0427f836c17c0bb0590274075fe0fd07c83701b00c505e02e3ab1c0c2e00e404001e40e206c028013c0617004001e40e206c02480c0023c80cf05f02ec16e0af0568274109c407f83901c20cf06482bc109c20d405d82dc13a0998003f41c20d4068833c18a0a004eff833c18a0bb050027c13bfe0fd070833c18a09f04e813f880e106783341920ad054827e5c07102780dc06002f0150046fd17443880f906a8274058028bf45d107a02f016e0b204a00b0051c407e833415a09dd6211e02a013c07c03b010007c03200e8003f41e80db05e026e000ff072035019e0bb057f5638185041fe0ee072037817c0b703e81e40e206601e00e31a15f826c12e09402d815c0a804201b809e04501f00e00618d026c12e09402d815c0a8037011407c03801800a781839010007f03901c40c805e028013c07c02f008f141fe0e406a034019e0bb05b82b413a08e04255404001f40f2071037013c09a0450148044011d58e06554097019009e03e01d80c005e004cba1c50bf033019008003f81f40dc04f01f65d0b8033019008003c81c40dc04f02280c32e85c01980c804001e40e206e032013c061fe0fd07b83901c20d405d82c015a0a9d6217e06a02000fe079032015009e03ee283e41c80cf05f02ec16e0af05302135885f81a808003f81e40c8054017807f2e87142e008504001e40e206e02780c2000ff07203841a80cf062828013a084b603c81b80ce03e01b80c806002f0077030b801fc0f207203881a80c80500187101fe0fc07202c015a0a904f0270133ac42fc0d404001fc0fa06402a013c07dac438817e09702dc10007f038819005fd58e0612e038819007603701800bc01dc506b82f816e0b205702a0132086d6217e04001fc0fa06402a013c07dc407f83901c20d0067832411c084ff072038419e0c9050027411c04ee203701b00d506603201780a504255408c00a404001f00c8050014004,0x1d5c1ce91ca01c571c011b741b041abb1a571a1b199b19351890181d176b16ed1670163315c3156d150a147d141913a9134512fc128b123511d2116e110a10a410310ff40f740f2a0ed30e120d510caa0c030b6b0ad10a4409b7092a089d082007a0072206a2062205a4052704a7042903a9032902a9023801c5015400e400730000) else (0xc005d02a0074028c005d0260074018c005d02d8074036c005d02b807402ec005d027807401ec004e0260038018c004f027003c01cc004f026003c018c0054027805001ec005d027007401cc8060027809001ec00540260050018ce06002b009c02ccc06002b009802cc806002b009002ccc0600260098018c0056027005801cce06002b809c02ece060027809c01ece064030009c048ce060027009c01ccc060027009801cc8060027009001cce0660138099980c0057013005d980c004f013003d9c0c00540138051800a804e00a00398009c04800700219c0c00480138021800ba04800e8021800ae04800b80218009e0480078021980c00480130021900c00480120021800a804800a0021980c80600130091800ac04800b0021800ac04c00b0031800ac04f00b003d800ac05400b0051800ae04f00b803d800ae05600b8059800ae04e00b8039800ae05400b8051800ae04c00b803197caa8110062813c08a030014808003e0110024001fa0e106f03641a00998003f41dc0eb06d033c1760ad04f0270075c20c004f026012202c010807b58974038808003e81d00ac054017808003e01dd621c404001fc0f203001780a75419a0bc0568274135ac4cbc0e406002d810007f03201780a804f010007c022004d6265f2aa071429c11004201fc0bc05002780c0040011e203f41c80cf05782b410955419c0c00276b10e205f810007f038815009fc407e83ac13e08604265e0e20300138021008e362e8871015a09103f81e40e3f20ee06782bc15a0a904e8213fc1d40e405f02dc15e0aa0477f83781b60cf06682ec13a09a,0x126c123011f411b8117c1140110410c8108c105010140fd80f9c0f600f240ee80eac0e700e340df80dbc0d800d440d080cd90c9d0c610c250be90bad0b710b350af90abd0a810a450a0909cd09910955091908dd08a10865082907ed07b1071706c0063505d2053804d2048903c8031402bd028b022501db018f012900c600630000))) else (if page < 26 then (if page < 25 then (0x38a0fe07203841a00c005b827813009004200fc04201f008e5f2aa071422003001000740237809402f81700b705902000f207402480d8060029008f141f80e106a032417c0bb05b82a414009c04c82122004f02480c005201d008803b8a0fc07083501920be05e02ec16e0a004e0264109ac438a0e406002e813c09804202000fe07d03c81900bc03e010007c023ac4ba017f04f026010007f03e813c08a03e01d808001dd04c680e406783001760b70480210062011cbe5540a7044018a084037017809e045018008002200e00272033c1760b705802bc109d58e5a65f2aa07142f814e07083501a00bb05b828013208404001f40e806e02f012002200eee072033c16e0b005782a8109c507f03541800b604f00ffb81c80e106a034019e0c505d8274132084cba5d00e282d810007f03e81e40bc03e01b808003e01d008f203841ba0d406282a414009d04c8213b81c80e106e83501a00cf06282b414009d04c82132f871423e0ba05b02000fa07901f00ec06fac423c05402780ec06e02000f8047f01f00f407203001740b605602a013809804a02132f04001fe0ee06f03001740b604f027013009002780fb8a10007203841bc0d405002641097401fe0ee07203501a00cf06282fc15a0a004f8210038018d625f908f03001740b602a013c04001f0076b12e804781800ba05b027813005402780f80400170077141fe0d4068033417c0bb05b82a413208401d00db2f071018001c00c00438a0ff0708354140010cbc1c406000b8058010aaa0c00480043f81800b605702b007e02caaa1c506a83030015c09c04801c406201cc0057027013002e00ae5e0e2030013801ccbc0c00480042aa8320180048aaa0c005400a2aa830015c02eb4e0c005700baaa833018004caaa0c004e0072aa830013c01eaaa0c004c00638a0c004c0214031c506603201800ae0177141980c806002a0051c506763706065e31a83032e03038a04ec6a0c005d00eb2f030017403ab905b80a00314209e0300078038018c005b02a006c028c005b027006c01cc005b02b006c02cc005b026006c018c005b02b806c02ec005b027806c01ec005d02b007402c,0x189217d3176d16bb161615b2150d1425137112e4122311cd10a410410fea0f600e9f0e220d7e0cf10c7e0bda0b260ab509f4096708b3080e07c20778072c06fa06a40672061c05d305940562053004fe04cc049a04680436040403d20395034b030102eb02d302ae02960280024e021c01ed01a40168012c00f000b40078003c0000) else (0x1ac438a0ff07c83841800b0057827011c08403e80f807802000f8070033ac4aa811e04201fc0a804f01b808003e004eac7032fd17441fa0f907203841bc0d006481c40d2064d625d10e283e41c20c0050827012207d03480c0039ac4bf25540e284782000ff060027813009001f00800217e438a0de068030013c09d04801fc07e010eac70332f97e8ba20ff072033c16e07903881a40c9ac4aa81c508f04001fe0fd072037818006f010007f58974038a11e07f83e41c20d4066032018009e04c01b8060020008c041f20e106000478a0ff07e83841a80a004ef141fe0f90708274123fe0fd07083781a009d048f6b0e283e01c209d04882040e3ac43880f90780206e008003c81c40d804d02480c3ab1c0ccbe0ff077039019e0b705481e40e20690326b10e205f81c80e104001fc0e206401c00bc041e00ed07203781a00cf06602b011c04ef10606b12aa035010007f03c81900bc054017808003e01d0070012200c004e013c09a030014808002200eaa80cc06403000dc05e02780f806002f010007c0320110026e03601a00ce066831016e09e04c825012008fd805b826412808f043c700fa04d01d807c03a011e204001fa0d50500277841bc0bb05b827c122084aa81c40bc81d00bc04f01c00a404001f00ee892e804001fa0e106f034013c09c04c01fc09e03b01c00dc04197cba01c504f02700b805602400c0040011d6214e08c03b81c20de06c834019e0c906282380dc05e02a014009e038010006402800eed60fe07e0300102011d6265f2aa07141a805e01f00c004001f00e8047b583f818008103f81f402374038a10007203841a809e04882100430007e83841bc0d004e8247880f4056826410b97caa81c509782100dc05e018008002200e8003fc1f20ee072035019e0beb604001fc0ec06e02f00f806e02600b7f030016c09e01f80bf8a0fe07c03841a80c005b828413009104001f40f202fe283f81c20d406002e814209804882000fa07901f65f0e283f81c20d4060028413009104001f40f203ed620e106a030014209804882000fe07d032015009e03e00f8060009974ba05540e282700dc05e01f00f005e029010007c03a019002634057027807e037fe06002b813c03f01be5d0e284001f20d505b81fae807142000f9072038413c090010eb12e8071422009c04c0140060020008eb132f955038a03e01d80c005e02000c804758997c38a0c005b02b813807d01d80c005c02000c80475895501a808003f81f40c805402780f804001f00e80132f871410007f03e81e404001d00c804401d97c38a0b603e81e407c03b01b80c005e00ecbe5d00e2827013008003e81e4060011d6212f04001fc0f206e02780f806e0198003f41c20de06e03401339781800ba05b00fc03f97caa81c508800c0040019008c401800be05d82c813c09d042013c09a03a018007802200800265f2aa0714220030010007c032011,0x210120191f8c1ed81e311d7d1cf01c491ba21ac71a8a1a3319e91993192d18ee188a17e3174916cc16b715f6157814b7142013d71380133612e01253118510f80fdc0f900ef60e9d0e1d0dc60d890cfc0c980c1b0bd20b200a7b09d408f9082b07ec07a3074a06d7065705ca0516046203d5034802c8024801f101a5013f00730000)) else (if page < 27 then (0xeac7030b802000fe07903901c409a030008eb12e807101fc0f8072038413c09804802000e3ac4aa817904001f407c03b01b808003e01d008eb12e807101c209e04c02000fa07903880c0023ac4ba21c4066030010007d03c80c0023ac42e00ff07203301800b705602000fa07902700c0023ac43880e404001f40f207102780c0023ac43880fe07c03901c2080038808003e019d621c4097030013c090032013c06002fdb068033c1760ad050026412208e0466b10e203f81c80e106002781300910400083ab1c0c2e008003e81e40e206f02480dc06002f014eb12e8071013c09c04c02000fa079d621c406002b013c09c04c02000fa079d621c4067033018009e04c024410007d03c8138060020d621c40b802000e206e030013c09a030d626362e887102e20fe04001e40e203e01800b3589a243880fe072038418009e04c024410004f01800875887102e208003e81e40e3d58e0617007202000fa07903881bc09e030d620c0016d540b883301900c004201b80bc05002781140600200088013ab1c0ccbe0e405802bc15209903c81c40d2064c004f024009e00f00260024009e01f0078013fc1fa0f907203501800b604ce5831415809c0468212000ff07e83e41c80d406783001339781800ba05b013c03e01d00ceb12e804781a809e04201780a804f01f008003a004d625d008f027813008402f015c09e03b01000132f87142fc08003f80ec03fac42fc07f03e81c40dc06402f015007dc20d506282a4132091d625d008f027813008402a013c07c01d0027f83e41c20d406782ec15fac4cbc1c506a030017e0af04f026010807f03e81780a803c0100074009c507f83841aa0c005802bc03a010cbe1c508003f41f00e106a031c131ac4ba00e406a027813008404001fc0f206402a013c07c02000e80132f87141c20d4058026412397838a0ff07203841a80c005802bc15209100f80772f87142000ff07e83e41c20d404ff56381997cbf45d10e284001fe0f907083741b00d004f02640e2069e106a033c17c09f04c8212e907142000e4070835013c09c0480210043ac4cbe5d00e2844012003000f80778a0ff07c83841aa0d0cbe1c508003f41f20e407083781a00b70476db08003f41f20e106f034017605e01f00f006e02000f80740339781fa0f907083781a00c004f01fc07fc508003fc1fa0f907203841a80c004f026003b7e41fa0f907083781a00c003f80fc03f97c38a0ff07e83e41c80e106a027b5897e423c0ff06a030017e09802a013c04001f00e80138a0ff07e83e41d00e106a0278109c507f83f41c20d50686b12fc84781fe0c005f815009e02000f80740337e41fe0c005f82bc09e01f00e80672f03f41d60c003f80fc03fac4cbe5d00e2847013c07902c80f004001d00ce5d2e807142f205501e00e004001f00e806758974023c09e04c02100a804f01f008003a004e2830013c09804001f40f206c02a80f004001d,0x212c209f20051f6b1ed11e511d9d1d1d1c901c101b931b061a5f19ec196c18b81838179e16ea1691160415df151e1484143b13f2138f134612d5126f11c8112e10d51055100c0f7f0f290e410dd00d5d0c820c290b820b0f0a3409de095108de08940807073906b9062105a1052e047a040903bf032502b2025901bf013200980000) else (0x1974c681c50b803f81e00e407083781a80d00678300140099048823010007f03c81c40dc04f02280f806002f014803b8a0f007203841a80ad04e8264123ac438a0e4070835018009e04c0200060010d6265f2fc87142fc0e106a034018008003f80fb2f955038a11c08c01f405202000e806402c014d6255408e04600f204d014808003a01900b005358997cbf45d10e285c01c80e106f034015a08003f81c4061ac4cba5d00e283f81c809e04e0260108080037019007c037cbc1c507203841800ad04881fc07f97838a0e406002b413c098048823810007f03c81b80bc03701000778a0e406f03501a00c005f02ec15809d04200e806c02e0166b10e283fc1c80e106a030013c08001800438a10007f83841b0099048eb12fc871426c12e08f047023010007f83901bc0d406002fc13c09c04c01f4060020d6211e060027813808402a013c07c0370100070009ac4cbc5d00e283fc1f20e407083501a00c004f02701300800186b132f174038a0ff07c83901c20d4060027813006401b80c003bac4cbc5d00e285f42000ff07203781a80c005f827813008403e808003bac4ba01c50be827813008401f00dc041ac4cbe1c50be05e029c0ff072030015a09004001f40f205e00e804001d97c38a0ee07203841a80ad04e82672f87142f817804001f40f207101d8076f808003e81d00e204d00eeb12fc871425c10007f83901a80c005f82dc13c0640180078009ac4cbe17c0bc03f01e00c504001e408a01d00ceb132f87142f817807e03c010007901b806758997c2f81780a703f01e00e406282000f206803201780a804f022806401dac4cbe5540e285f02f011e07f83c01c80e106a02000f2037010007c033ac4ba21c50be05e01fe0e4070835018009e04e8260100079010804358997c2e00c504001e40e206e0278114061ac4cbc5d00e2847823810007f83f41c80de06a030013c09801f00d804001dd621c50be05e02380ff07e03901a80c005682000f2036010007c03a019d6265e0e285f01fe0e406a030015a08003e81d007803a01b6b12e8071423c11804f027013007901b808358974038a17904f027013007901b80835885f02f00ff07e03841ae0d005002000f207102280ec071c5097047817c0bc05d82dc0dc05e01f00c005e01f00b003bab1c0ccbe1c50be05e01f808003c81c409a03b01c6b10e203901a80c004f02000c0030d126362e887102e00fd072033410007f03c81c406002e01600475887101fc0f0072038410007901f00c005e02000f80475897403880e104f027010007f03c81c407c011,0x1d3d1bc61b551ac81a2e199418fa183917781705162a156b14de1487137812d112031135104d0fcd0ee50e720df20d9b0ccd0c330ba60ab109c908ee0861076c068405c3053604b603f50336028f021c014e009a0000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1770 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<9461 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank) i else 0x200000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000100000000000000000000000000004001001240118001000000010202100182024000000080204001820000004000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<9462 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<9462 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<9462 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<9462 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<9462 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<9462 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<9462 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<9462 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<9462 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<9462 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<9462 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<9462 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<9462 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<9462 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<9462 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<9462 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<9462 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<9462 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<9462 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<9462 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<9462 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<9462 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<9462 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<9462 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<9462 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<9462 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<9462 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 42, refAt (1728+i.val)<9462 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1770) : refAt i<9462 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_14 : i<896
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
    · by_cases he7_10 : i<640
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
          · have h := seedPg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
  · by_cases he14_21 : i<1344
    · by_cases he14_17 : i<1088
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
      · by_cases he17_19 : i<1216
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
          · have h := seedPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
    · by_cases he21_24 : i<1536
      · by_cases he21_22 : i<1408
        · have h := seedPg21 ⟨i-1344,by omega⟩
          rw [show 1344+(i-1344)=i by omega] at h
          exact h
        · by_cases he22_23 : i<1472
          · have h := seedPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
          · have h := seedPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
      · by_cases he24_26 : i<1664
        · by_cases he24_25 : i<1600
          · have h := seedPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
          · have h := seedPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
        · by_cases he26_27 : i<1728
          · have h := seedPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
          · have h := seedPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<9462, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1770) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<9462, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1770
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1b3800f806ce150201b382ec806ce01ca01b382f5806ce10fa01b381e9806ce03aa01b384d1817a2000b0c1f0002c2314000b0c190002c305c000b0cd90002c0384000b086d0002c0ba4000b08cb0002c0cc4000b04970002c1864000b06590002c1934000b08570002c2db4000b04790002c0c6c000b05470002c0c7c000b015d0002c0c0c000b000500d9c097c0367025d00d9c286403670b2500d9c112c0367045700d9c0b5403670b6f00d9c16740367018b062a405760c32015d847a80576141a015d822b805760d82044a8002c3064000b0c170002c3364000b00e10002c21b4000b06590002c1934000b04970002c0cc4000b08570002c11e4000b05470002c0c7c000b0c1b0002c1104000b043d0002c1cfc000b02e90002c2184000b06190002c0574000b000500d9c1754036704c100d9c2c6c03670a1900d9c115c0367044b00c5c107416f5015d860d805760882015d821e805760e7e015d839e805761aae015d82f88057601c2015d81748057610c2015d860c80576182e015d866c8057610da015d860f805761196015d824b805760c32015d839d805761932015d86da80576009a015d801b8057600a6015d80a28057602ba018b822b8062e1b22018b86ca8062e05ae0d968002c3064000b0c170002c3364000b00e10002c21b4000b06590002c1934000b04970002c0cc4000b08570002c11e4000b05470002c0c7c000b0b6d0002c0c6c000b045f0002c355c000b04410002c17c4000b0c1f0002c232c000b06190002c062c000b05e90002c00140367045700d9c33b403670d1100d9c1fb40367044b00d9c09cc0367010f00d9c28640367045b00d9c08ec0c290005866c800160cb2000582a380016063e0005818d80016087a00058495800161aae000582f880016092e0005830c800160c9a00058390800160d8200058496800160bde0005822580016070e000581dc8001605ae0005850680016050e0005840b800161322000582638001605c200058002806ce000201b381e2806ce058601b3828d806ce087201b380ea814aa0317033100c5c305c03170b6d00c5c0c6c0317085700c5c11e403170c1f00c5c23140317061900c5c062c0367045700d9c344403670b8500d9c112c036706d102f74062e08f2018b82a38062e063e018b830c8062e0e42018b85328062e0d82018b82f78062e0d8e018b82258062e03e2018b80e98062e05ae018b82158264201c30c1f0070c232c01c303330070c355c01c304970070c186401c30cd90070c196401c30c1d0070c110c01c30dbd0070c113401c30dcf0070c038403170bb500c5c1d0403170c3700c5c2efc0317043d00c5c1c040317092f00c5c371c0317018100c5c350403170dcd00c5c2f0c0317030300c5c33d4031700af00c5c02b4031703df00c5c2f04031704ad00c5c2174031701ef00c5c0f54031703bd00c5c23ac03170a2700c5c19940317058b00c5c0eac031708bd00c5c2dd4119d00e186e780386092e00e1830c803861b7a00e1822680386183e00e1846580386066600e186ab8038619b200e1832c80386183a00e182218038604c200e180e780386123600e180708062e0e02018b83da8062e06d2018b80978062e0302018b80a88062e08ea018b821e8062e08ca018b86e68062e1436018b80d98062e03ea018b81818062e193e018b856f8062e09ca018b82348062e1ada018b80c581286077a04a18585822f208eb0c17023ac125c08eb0619023ac113408eb0751023ac250c08eb0c1f023ac1c0408eb07b5023ac1ea408eb0333023ac098408eb01cf023ac246c08eb0cd9023ac307408eb092b023ac1cf408eb079b023ac350408eb04750250c26ec09430a1b0250c06cc094301f50250c374409430cfd0250c13940943073b0250c062c094306830250c0c0c094300af0250c17e409430bf90250c0ef409430d6d0250c2c2c11790475824b811d60c3204758226811d61a820475860f811d61196047580e7811d60e0204758629811d60ea204758130811d61aae0475860e811d60886047582f8811d60882047586e6811d6182a04758181811d6015e04758056811d608ce04758234811d6135a047581ea811d6077a047582f2811d608ea04a1822b81286163e04a180eb8128603b204a183d681286117604a18121812860fa604a1846781286117a04a18518824d208eb0497023ac186408eb044d023ac336408eb0659023ac0c9c08eb0109023ac148c08eb0af9030240da6182e0369819880da60666036983d380da6022e0369824b80da60c320369841080da61b320a148070c373c01c301cf0070c305c01c30cd90070c196401c304970070c186401c30dbd0070c113401c301170070c307c01c303330070c0cc401c30d570070c306401c30c1b0070c110401c3043d0070c17c401c3073d0070c26ec01c30dc30070c286c01c30a390070c17a401c300230070c374401c3073b0070c038406d3012f01b4c060406d3013301b4c1a6c06d3055501b4c157406d3055b01b4c00f406d30369023ac1b8c08eb00b1030940386183600e1822080386087a00e1866c803861aae00e182f8803861ba200e1839d80386182e00e1860f80386066600e180e780386143600e182f480386004600e1813080386123600e180fa803860bde00e1860c80386147200e180d980386092e00e1830c80386089a00e186e180386137600e1832c80386022e00e1846580386066200e18326803860c9600e183248038610ae00e18250803861ba600e1822b80386142a00e182d780386127200e1813b8038607ba00e1841e8038606c600e1836880386062e00e1848880386182600e18070811d60f6a047581ef811d61ada04758272811d609e604758170811d6138a04758411811d6048a04758171811d603d204758266811d60a26047581e5811d605de04758257811d611be0475834d811d60d8604758175811d60d9e047582db811d6066a047486e9c073c1ba70c1f06e9c09841ba70c1706e9c045c1ba708cb06e9c0cc41ba70cd906e9c374c1831) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5817480016066600058198800161aae0005824b800160c320005832c800160c9a0005860d8001610c20005822080016087a000582f88001612560005839e800160e7e0005800f80016000a01b38097806ce025201b38099806ce02a201b38358806ce0c5201b3830f806ce0dee01b382a0806ce193201b384a7806ce14da01b382f7806ce0c6601b38000806ce125e01b3819d806ce087201b380d980b56060602d5847a80b56141a02d5822b80b56089602d581ae80b5603a602d5865080b560bd202d582f580b56023602d5805280b5607a602d580ea80b560aa202d5860980b56101202d5859780b56077a02d584ae80b56073e076e80e9c1ebc0f6501b38319806ce067601b3819c806ce05c2) (ReplayFast.packedGroup 2 0xb5605d202d586ab80b56183a02d5822180b5608ca02d585d880b56176602d5849580b560fbe0c8080d9c19340367049700d9c305c036706ed00d9c11e40367033300d9c0cc40367061900d9c2b9c03670d9900d9c112c03670d15022b40016183e000584628001618320005860b8001619b2000580708001610da))))
def a0 : List (Nat × Nat) := [(2,0x358997838a0ff07203841a80c004f0260100030), (112,0xd621c507203841a80c004f0200060010), (174,0x75638185c01fe0e4070835019e0be03881b80a0030), (197,0xfd07c83b01c209d), (217,0x358997c38a17007f83901c20d404f02000e2030), (233,0x3b819e0be05782b4152084), (362,0xd6265f0e284401800ac04f0260060011), (436,0x358997c38a17007083781a00a004001fc0e2030)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1386ab8004e1836001382208004e0be20013866c8004e0cb20013808b8004e092e0013830c8004e0c9a001383608004e002600d581f38112a00030c170000c007c00030c1b0000c11040003043d0000c1cfc00030c190000c33640003086d0000c0ba4000303310000c04bc000301290000c253c000305410000c14fc000306290000c1ac4000302e10000c267c00030001006ac2a0401ab0a6d006ac10e401ab0961006ac02bc01ab01d5006ac0f4c01ab09a302f44004e003e001386ab8004e1836001382208004e0be20013866c8004e0cb20013808b8004e0e4e0013824b8004e10ae0013831c8004e0e420013858a8004e063e001382f78004e070a001381dc8004e002600d5805480356015e00d583188304a002701170009c2cc40027055b0009c17a4002701710009c2df4002702e5029f4001601c20005817480016183e0005860b8001606660005819880016092e0005830c8001619b20005832c800160c9a0005860e800160886000580028004e0dda001383808004e0ea2001383d48004e08f2001386a88004e0366001380948004e0272001380a88004e02da0013819c8004e087a001381cf8004e07560013822b8004e002600d5818180356141a00d5806a806fe085601bf8642806fe1b4201bf8614806fe08d201bf836f806fe19e60d9e806ac307c01ab00e1006ac001401ab0cd9006ac196401ab01b3006ac04a401ab0139006ac0e7c01ab0497006ac186401ab0331006ac0ccc01ab0c17006ac1c0401ab0751006ac1ea401ab064d006ac1bb401ab0479006ac0eac01ab0457006ac004c01ab0303006ac283401ab02d5006ac0f9401ab0339006ac10f401ab016d006ac054401ab092f006ac0ba401ab0c1d006ac0cec01ab0467006ac0354037f0bf100dfc02ac037f00a500dfc301c037f0bfd00dfc2cbc037f03bd00dfc2d6c037f095500dfc22f4037f07ad00dfc2dcc037f02bb00dfc06fc0ea900d5824b803560c3200d5822b80356089600d581c480356182e00d58174803560f5200d586a8803560ea200d5837680356183200d5866c8035610da00d5860f80356066600d58198803560cb200d58393803560c9a00d5860e80356088600d5802e8035606ba00d58007803560e8a00d586d080356180600d582af803560db200d586798035601ae00d5806a80dbe1b3e036f82b180dbe0a0a036f81b781baa075702e901d5c35440757092f01d5c232c07570ced01d5c2c64075707ed01d5c0bcc0757027301d5c10ac0757061d02fb40e7e182e039f817480e7e0f52039f86a880e7e0c9a039f866c80e7e0cb2039f824b80e7e0dda039f823c80e7e0ea2039f838080e7e1832039f843680e7e0666039f819880e7e183a039f822180e7e087e039f83bc80e7e0a7e039f821580e7e0c3a039f864280e7e0db2039f800c830aa002700e10009c001400270cd90009c1964002701b30009c04a4002703390009c0b54002701390009c04cc0027012f0009c305c002702e90009c1ea400270d510009c1934002704970009c1bb4002704790009c1d44002707010009c307c002708c50009c30640027086d0009c0ccc002703310009c192c002706490009c0e7c002705410009c14fc0027042b0009c1874002706f50009c3214002700010009c0eac002706d90009c30a400270c310009c004c08db00d10236c1b7c08db0a530236c11b408eb00e7023ac1d6c08eb038102cf410ae05d2042b86a8810ae183a042b8221810ae087e042b852e810ae17e2042b836f831b207570c1f01d5c1c04075707af01d5c10f40757044101d5c305c075702e901d5c1ea407570d5101d5c1d4407570c1901d5c33640757086d01d5c196407570c1d01d5c110c075706f501d5c32140757046301d5c30a407570af101d5c2cf41829039f807080e7e000a039f866c80e7e0cb2039f80d980e7e0252039f816a80e7e07ca039f819c80e7e087a039f80b680e7e02a2039f809980e7e025e039f860b80e7e05d2039f83d480e7e1aa2039f832680e7e092e039f837680e7e08f2039f83a880e7e183a039f822180e7e087e039f817980e7e19d6039f819d80e7e08ce039f852980e7e05ee039f81cf80eae14ba03ab85f880eae145203ab859580eae10fe03ab836f80eae08c603ab85fe80eae180e03ab81e980eae041603ab81de80eae1b1603ab81758244a073f049701cfc1864073f044b01cfc0c9c073f0c1701cfc0ba4073f07a901cfc3544073f064d01cfc3364073f065901cfc1bb4073f047901cfc307c073f08c501cfc1c9c073f0c1d01cfc110c073f005d01cfc0d74073f0da101cfc1d14073f0c2901cfc300c073f0a7d01cfc2fac073f062701cfc2574073f06c701cfc1a7408c5033b824b80cee0c32033b817980cee19d6033b822580cee0712033b819380cee01c2033b800280cee19b2033b832c80cee0366033b809480cee0672033b821e80cee05aa033b80b680cee02a2033b809880cee0f52033b838080cee0dda033b860f80cee118a033b832680cee183a033b822180cee087e033b83d780cee0676039f852e80e7e073e03ab823480eae097203ab843280eae0d8e03ab82e480eae17fa03ab857880eae041a03ab80f280eae08c603ab847580eae021203ab80ed80eae124a043881cfc307c073f070101cfc1ebc073f02fd01cfc125c073f061901cfc33ac073f044b01cfc0e24073f033301cfc24bc073f064d01cfc3364073f065901cfc305c073f06ed01cfc11e4073f0c1901cfc21b4073f08cb01cfc0cc4073f0d5701cfc3074073f021101cfc2a24073f090301cfc2ff4073f083101cfc0d6c073f0d8901cfc3634073f076b036c40cee183e033b838080cee0f5e033b817e80cee092e033b830c80cee0896033b819380cee0c9a033b866c80cee0cb2033b860b80cee0dda033b823c80cee0666033b819880cee1aae033b839380cee183a033b802e80cee001e033b86d080cee0e8a033b861480cee1806033b836c80cee0422033b85968240a067302e9019cc24ac067307df019cc32140e7d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x44d0053c0384014f00130053c1d44014f09430053c307c014f03330053c1c04014f092f0053c1bb4014f0cd90053c1964014f01170053c3064014f086d0053c232c014f03310053c1924014f0c1d0053c3664014f01810053c04a4014f01310053c04e4014f01510053c1e5c014f03390053c0e7c014f043d0053c1104014f00a7006ac2e4c01ab07b1006ac30a401ab043b006ac350401ab0b1d006ac02b401ab0c15006ac30bc01ab0a8902344029e067200a7821e8029e060600a7816a8029e064e00a7860f8029e066600a783808029e125e00a783d48029e092e00a7830c8029e089a00a7860b8029e066200a786ab8029e19b200a7832c8029e0e4e00a7860e8029e088600a7821f8029e01aa00a783448029e001e00a780b88029e193e00a782338029e15be00a782348029e014e01bf81de806fe190601bf85e6806fe0db201bf84b4806fe108e074480b8c0bf402e307af00b8c241402e3090300b8c07bc02e3010900b8c13dc02e302f704754035605d200d5860e8035618fe00d58056811a200270c170009c3364002706590009c125c002706190009c1134002701170009c30640027086d0009c0ba4002703310009c355c00270c1b0009c2184002704410009c10f4002705f10009c24ac0027073d0009c28e4002700010009c18e40027031f0009c004c01ab0457006ac1ce401ab074f006ac0f9c01ab018b006ac22cc01ab0b69006ac326401ab0329006ac304c01ab0171006ac02a40ab5) (ReplayFast.packedGroup 0 0x14f0c170053c125c014f06190053c0014014f))))
def a1 : List (Nat × Nat) := [(0,0x65e2aa07142e20c005682600fe05e018008003e011), (2,0x1ac438a0ff07203841a80c004f0260100030), (9,0x358997838a0fe072038418009e04c0200060011), (83,0x1ac438a0e4070835018009e04c02000f2030), (184,0xc6c5d1094039019e0be05782b410807903880c0058008), (412,0x6b132f974038a11004f0260060011), (463,0x1ac4cbe1c50a7044018009e04e0260060011)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3824b8000e0dda0003823c8000e0ea2000384628000e000a000381988000e1aae0003860e8000e0886000380018012e0036004b82328012e1b56004b80258030e18fa00c386368030e0dbe0bf28025c10f400970c190025c305c00970cd90025c21b4009705410025c307c009708cb0025c0ccc009703310025c125c009706190025c196400970c1d0025c110c00970c2b0025c1c94009706d90025c30b400970c770025c041c009700c30025c118c0097004b009fc112c027f02d7055d4012e0882004b83808012e183a004b86d48012e0dfa004b860a8012e06ae004b82348012e04160c4a800dc24ac0037073d000dc1b7c18d90003866c8000e0cb20003806a8000e0366000380b68000e02a20003809c8000e0266000380988000e02520003860b8000e01c2000381748000e0f52000386a88000e092e000383768000e08be000383808000e183e000384628000e000a0003860c8000e10da000384658000e0666000381988000e1aae0003830c8000e0c9a0003860e8000e0886000381798000e18a60003816b8000e0896000381c48000e027e000380aa8000e08ca000380018006e1852001b85f98006e0e0e001b800d8012e1b52004b81b18012e1b4e004b85fb8012e179a004b836c8012e0d1e004b83118012e08b6004b80678012e021e004b83858012e08f6004b8025817120007043d0001c110400070d570001c3074000704430001c119400070c1f0001c2314000704970001c1864000708cb0001c1c04000702f30001c314c000702d70001c112c0007013f0001c0e24000703270001c0ccc0007092f0001c193400070cd90001c196400070c170001c1bb4000704790001c117c000707a90001c1d44000706df0001c016c00070c2b0001c000c037f046700dfc06fc03af00ab00ebc0c0c03af00a500ebc11a403af0c1500ebc0f5403af03df00ebc0ef403af0c6900ebc31d403af0c7b00ebc1d2c03af0c4b0231406fe087a01bf8220806fe1aae01bf860e806fe088601bf8232806fe183e01bf8465806fe18a601bf816b806fe066601bf8497806fe0c9a01bf866c806fe0cb201bf824b806fe182e01bf823c806fe165601bf8514806fe0eae01bf860a806fe08c601bf8234806fe07be01bf8105806fe077a01bf8625806fe07b201bf863c8248200070c2b0001c10f4000704410001c355c00070c1d0001c110c000704650001c0e24000703270001c307c00070cd90001c19640007064d0001c125c000702fd0001c1ebc0007000300dfc302c037f086500dfc12e4037f05c900dfc1b1c037f0c1500dfc0834037f01e500dfc240c037f08eb00dfc0424037f092500dfc076c08710003860f8000e0f5e0003817e8000e0886000382328000e118a000382598000e0422000385018000e0f56000380b88000e03de00038001806fe11d601bf80eb810e202ab073d00aac348c0e75013f81c4804fe064e013f860f804fe0666013f8380804fe125e013f83a8804fe0dda013f8465804fe0662013f86ab804fe19b2013f832c804fe1b56013f8631804fe1802013f82e4804fe125a013f83c2804fe10ca013f8604804fe15c2013f83a5804fe050a013f8306804fe0626013f8135804fe09ea013f809f8179a01ab0c1f006ac231401ab0005006ac306401ab0c17006ac336401ab00e1006ac21b401ab02e9006ac0ccc01ab0331006ac355c01ab0497006ac186401ab0659006ac306c01ab0441006ac10f401ab05f1006ac24ac01ab073d006ac007c01ab00d500aac115c02ab0ced00aac23d402ab027700aac2ba402ab0d4900aac326c02ab030300aac1cec02ab044b00aac0554037f012f00dfc04a4037f013300dfc28dc037f054100dfc263c037f0a7900dfc2954037f033700dfc06fc0bdd015584628055619b20155832c805560c9a0155824b8055610ae015585b68055608be0155823c805560636015582a38055610ea0155818f80556021e0155815780556055a015581698055608b60155845e80556047e015582888055603ce015580f5814aa01ab00e1006ac305c01ab0c1b006ac110401ab043d006ac1cf401ab001f006ac24ac01ab0d57006ac17c401ab0c1f006ac231401ab0005006ac306401ab0cd9006ac21b401ab0331006ac125c01ab0619006ac196401ab064d006ac004c01ab012f006ac04a401ab0133006ac054401ab016d006ac035402ab054100aac14fc02ab02e500aac05540677073b019dc263c06770a73019dc29e406770a55019dc0cdc067705ef019dc06fc06770303019dc2834067701d3019dc112c06770ca1019dc17a406770389019dc0d8c067700a506c9406fe183601bf860f806fe182e01bf8529806fe111e01bf82f4806fe182601bf81068074a02ab0c1f00aac305c02ab033300aac0ebc02ab01cb00aac0f9402ab00a700aac149402ab0a8b00aac239402ab05ef00aac0f64123900d5819380356088200d5821e803560e7a00d5860f80356118a00d5819980356066200d5824b803560c3200d583268035605e600d5802d803560e7600d584f48035607ca00d5867580356089600d581c480356014e00d5826080356122e00d581cb80356155200d584f18035612da00d585a78035611c200d5818b803560bf600d582f580356097200d58432803560c8a00d580aa81412014f09e90053c232c014f092f0053c3174014f060b01f54004e183e001384658004e182e001381998004e06620013830c8004e10ae001385b68004e16ae001385328004e08f20013818d8004e0212001383228004e1636001382f78004e0896001384978004e05ae001386448004e1576001385d08004e1186001385928004e0442001380ce813a2000b00e10002c0ba4000b0c1f0002c232c000b0c170002c0ccc000b04970002c1864000b0cd90002c1964000b00050009c1134002700130053c1c04014f092f0053c029c01ab0457006ac33b401ab0739006ac1d3c01ab0987006ac181c01ab04e1006ac09cc01ab018b006ac1d2c01ab031f006ac1c6c01ab0639006ac04a405a9) (ReplayFast.packedGroup 3 0x381748000e183e000384658000e182e000381998000e06620003824b8000e0c320003866c8000e0cb2000383268000e183a000382218000e087e0003806a8000e0dda000383808000e0ea2000383d48000e03660003823c8000e125e000386a88000e025e000380948000e0272000380018030e08ae00c386768030e11ea00c383078030e15d200c381818030e1a4a00c380258030e185200c3863e82fca009706df0025c31b4009705530025c30ac0097003d0025c1c94009705fb0025c23a418590003866c8000e0cb20003806a8000e0366000380b68000e02a20003809c8000e02520003860b8000e01c2000381748000e0f52000386a88000e183e000381998000e0e02000384978000e0c9a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x441006ac336401ab0659006ac125c01ab0619006ac113401ab0117006ac0bb401ab086d006ac0cc401ab0d57006ac1c9c01ab064d006ac215c01ab0b6d006ac0c6c01ab00c3006ac17a401ab00d5009fc115c027f0739009fc09dc027f03dd02fe40356183e00d5830c803560e4200d583608035616d6044a8061c02bc1661000380028000e01c2) (ReplayFast.packedGroup 0 0x6ac306401ab0c17006ac28e401ab))))
def a2 : List (Nat × Nat) := [(1,0xd621c507f83901c20d40600278100030), (2,0xd621c507203841a80c004f0260100030), (9,0x3ab1c0ccba5f80e285c01fe0e4070835013208003c81c40a0030), (13,0x6b132f974029c110062827810806e02a013c08a030010004401c004), (37,0xd6265f0a704782200e106e831418009c04201b80a804f02280f806002000f804401c004), (83,0x3b81c80e106a033c18a0ad0500274132084), (97,0x70307202000fe07203881900bc05002780bc03e011), (106,0x6b131a07142e00fe072038418009904000c003e011), (170,0x6b132f974038a11004f0270120030)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc1b00ebc110403af043d00ebc1cf403af002300ebc336403af065900ebc306403af0ae500ebc33a403af073b00ebc0c0c03af0d5700ebc17c403af09bb00ebc1cfc03af092b00ebc098403af08cb00ebc0ccc03af033100ebc27ec03af005700ebc01fc03af054300ebc294c03af09fd00ebc0bdc03af01bf00ebc02d403af0ca300ebc116403af05ef00ebc07d403af03db00ebc16ac03af08fd0245406fe00fe01bf802b806fe060601bf860d806fe088201bf821e806fe0e7a01bf8495806fe182e01bf8198806fe0c9a01bf824b806fe1b6601bf82f5806fe041601bf8609806fe007601bf821b82caa01c70cd90071c001401c70d570071c306c01c704410071c17c401c709bb0071c10f401c70c1f0071c232c01c7032f0071c125c01c706190071c196401c703270071c043401c70ce50071c260401c7073b0071c283401c703030071c038c037f012d00dfc04ac037f012f00dfc36441b2d00e3866c8038e0cb200e3860f8038e183200e3860d8038e182e00e384658038e088200e3821e8038e0e7a00e3839f8038e0e7600e380708038e0bd200e385728038e141a00e381818038e1aae00e382f88038e07ce00e381ae8038e0c9600e3839b8038e087600e384958038e01c601bf803f806fe01aa01bf80df8075e0baa01d782608075e0cc201d7856a82eda01c70c170071c306c01c704410071c10f401c7073d0071c307c01c708cb0071c1cfc01c7073b0071c038401c705e90071c008c01c70cd90071c196401c70c190071c2b9401c70a0d0071c0c0c01c70d570071c17c401c703e70071c26ec01c709fb0071c038c03af09a900ebc06fc03af007d00ebc01ec03af0d9106cb40356182e00d5860d80356088200d5821e803560e7a00d582f480356004600d5860f80356183200d5857280356141a00d5818180356066200d5860e8035600ae00d580368035600fe00d580498035614a600d5817b8035601aa01d782f78075e166a01d7838b8075e041601d786098075e097a01d7819a828b201ab0c1f006ac283401ab0303006ac0f9c01ab0333006ac1f8c01ab01f5006ac122c01ab00d500ebc0fac03af085100ebc0a8411d901bf860b806fe004601bf866c806fe0cb201bf860f806fe183201bf8572806fe0a8601bf86ab806fe183601bf8220806fe0be201bf8198806fe063e01bf81b9806fe070e01bf806a806fe0cae01bf83c4817ba01c30a510070c2ce41a8d00d5860d80356077200d580fa803561a5a00d58265803560bd200d5817d8150a000b06590002c338c139d0003831d8000e092e0003830c8000e19b20003832c8000e0c9a0003860e8000e08860003821f8000e1b0e000381998000e182e0003860f8000e1196000380708000e05d2000380028000e000600d582268035601aa01bf8223806fe0e0201bf83a8806fe0f5201bf8497806fe08ba01bf86a8806fe037e01d7822b8075e19da01d7839c8075e04ee01d781ee8075e0e9e01d783078075e15d201d7855d8075e0bfa01d7818b8075e04f601d786928075e0e9601d782f98075e063601d783e18075e060e01d782d98075e0ec201d786618075e08c601d7809483352037f0c1700dfc125c037f061900dfc000c037f044d00dfc0354037f075100dfc250c037f0c1f00dfc0ccc037f070100dfc24bc037f0cd900dfc1964037f011700dfc0014037f0c1900dfc0384037f086d00dfc232c037f033100dfc0c9c037f0d9900dfc04a4037f013900dfc0544037f01bf00ebc30a403af0b9300ebc0bcc03af0c5300ebc148c03af028900ebc181403af060b00ebc2be403af010702fb406fe092e01bf830c806fe000601bf8226806fe01aa01bf8376806fe182e01bf83a8806fe19b201bf832c806fe066201bf8199806fe022e01bf86cc806fe030201bf8590806fe060601bf809c806fe026201bf8094806fe064e01bf84a1806fe183e01bf8380806fe125e01bf8002806fe183201bf8070806fe10da01bf86ab806fe0e4e01bf860e806fe088601bf8061806fe1a8201bf8056806fe037e01d7821e8075e08ca01d782208075e08ce01d782348075e182a01d7845f8075e0f5e01d780e98075e02e201d781ef8075e03ca01d781de8075e120601d782448075e05c201d780058075e0cca01d780ec8075e0bee01d7845e8075e133a01d782698075e044204e880dfc305c037f02e900dfc1ea4037f0d5100dfc307c037f033300dfc1c04037f092f00dfc1d44037f0cd900dfc1964037f049700dfc1864037f044d00dfc045c037f08cb00dfc0cc4037f0d5700dfc006c037f015500dfc04fc037f0dbf060040356092e00d5830c80356000600d5822680356000a00d5860c80356182e00d5866c8035601c200d584368035605d200d5819880356183600d5822080356087a00d58495803560e7a00d5851c80356003e00d5806a806fe025e01bf8094806fe037e01d7822b8075e19da01d7839c8075e04ee01d781ee8075e193601d782ff8075e0bfa01d782a08075e0a7e01d785408075e081601d78684822ea037f00e100dfc0014037f000300dfc306c037f044100dfc10f4037f073d00dfc0354037f012900dfc0604037f012f00dfc3064037f0c1700dfc28e4037f092b00dfc355c037f05f100dfc125c037f061900dfc1134037f0cd900dfc21b4037f0c1f00dfc0ccc037f033100dfc1964037f072700dfc0c9c037f01bf00ebc175403af04c100ebc245c03af096d00ebc030c03af0b2100ebc17a403af097100ebc02a403af0a5900ebc304c03af05ef00ebc2d3c03af0a8b00ebc016c0e7501bf860b806fe183601bf8220806fe087a01bf839e806fe003e01bf860c806fe147201bf866c806fe10da01bf860f806fe066201bf809f806fe0a8201bf829f806fe150201bf8181806fe12e201bf8054806fe015e01bf8609806fe0bd201bf85a7806fe117e01bf80e9806fe0e7601bf852a817ba027f0c1f009fc232c027f0333009fc3364027f02f3009fc016c027f0c53009fc1cec027f0523009fc0a24027f09e9009fc182c07d5) (ReplayFast.packedGroup 3 0x6190071c196401c70c190071c306c01c70c370071c110401c7043d0071c17c401c7092b0071c1cf401c7073f0071c26ec01c700e300dfc115c037f085500dfc33a4037f030300dfc1cec037f0d1900dfc0384037f044b00dfc17a4037f011500dfc0d8c037f01d700dfc245c037f01bf051f4075e183601d782208075e087a01d786748075e0e7601d7824b8075e0c3201d7868c8075e089601d781b18075e182e01d7860f8075e119601d7839e8075e0e7e01d780708075e0bd201d786ab8075e0be201d784dd8075e118a01d781998075e066201d786d88075e03ae01db836f8076e01f601db81b38076e016201db82b38076e1b6601db81948076e151a05ea80ebc307c03af07b500ebc305c03af))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xbf839d802fe00ae00bf802a802fe01d200bf8097802fe061200bf819e802fe135200bf8073802fe12be00bf83ba802fe127a00bf80eb802fe0db200bf807a802fe017e053c80ebc03dc03af00d70379406fe0be201bf868582eaa01c70cd90071c001401c70c1f0071c231401c7032d0071c232c01c70c170071c0cbc01c70d570071c125c01c7) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xbf824b802fe0dda00bf823c802fe066200bf83d3802fe0f5200bf8465802fe0e8200bf839f802fe0f3600bf83da802fe148600bf865c802fe06ba00bf84fd802fe04b6) (ReplayFast.packedGroup 0 0xbf83a8802fe182e00bf836f802fe183e00bf8199802fe0e0200bf8497802fe0c9a))))))
def a3 : List (Nat × Nat) := [(1,0x35883901a80c004f02000c0030), (2,0x35887101e0081), (95,0x1ac4cbe65d2e807142000ee07203841a80c604f02600f207101f00c003e010), (106,0x65e2bf155038a11f07f83f41c80e106a030015c0ad04f024410807101c00c003a019), (112,0x65e08003fc1c80de06a033c1800af027807c03a019), (113,0x35899781fe0e4070835018009e04c0204060010), (159,0xba01c507f03e01c80e106a030015a099042008403e011), (223,0x1fe0c005f82b009e02e016007c03a019), (235,0x8e01b40b604d022808003a01a)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2d382a180b4e14a602d381bd80b4e0f0a02d3836380b4e00e202d3815580b4e0f0e0c148065c0ccc01970c1f0065c1c0401970a430065c1ed4019707510065c305c019706df0065c261c019702f30065c125c019706190065c34540197044b0065c24bc0197064d0065c3364019706590065c1bb4019704790065c0cc4019707a70065c1ea4019708cb0065c30640197092b0065c1cfc0197079b0065c1cec0197033d0065c0a84019703630065c015c019700550065c01fc019700e90065c04bc019706a90065c0c6c019702d30065c02f4019705f70065c1b64019704290065c09cc019706cb0065c03f4019703370065c149c019704070065c2114019705710065c150c019704030065c0b94019704590065c0bec0a2500bd860b802f6066200bd8199802f60f4e00bd83d4802f6020200bd8060802f6017a00cb80628032e0f0a00cb80738032e0d7200cb806580cee019e0afe819bc1c04066f0333019bc307c066f0987019bc0bcc066f02a1019bc015c066f0363019bc0cf4066f092f019bc1ea4066f08cb019bc1d2c066f0bcf019bc09cc066f06cb019bc03f4066f0527019bc21d4066f0407019bc2114066f0571019bc100c066f02ab019bc0b94066f0459019bc144c066f01ed045d40b4e063602d3846580b4e19b202d3832c80b4e0c9a02d3824b80b4e14a202d3811f80b4e0bee02d3808080b4e0afa02d3836380b4e10060a94811fc2054047f0a4502534034e060600d383268034e19b200d3832c8034e092e00d3823c8034e1aae00d3860e8034e088600d382328034e0be200d385d98034e17be00d380df8034e125600d383cd8034e088200d386868034e00fe00d384c18034e165600d382348034e04160c14805fc3364017f0005005fc307c017f0333005fc038c017f0701005fc24bc017f07a9005fc1bb4017f08c5005fc232c017f032f005fc355c017f0497005fc1864017f0659005fc192c017f0c1d005fc110c017f043f005fc0c9c017f0981005fc34cc017f0a0d005fc0abc017f02f3005fc02fc01a70bb10069c2efc01a7073d0069c30a401a707330069c1a2401a707b50069c290c01a7043d0069c123c01a7033d0069c096c01a704410069c034c047f012d011fc04ac047f0133011fc0b0c047f0da5011fc076c047f030b011fc2ce4047f074b011fc3054047f0a45011fc1a94047f0715011fc067c08b100d3866c8034e000a00d381998034e183e00d383808034e065e00d385218034e0c9600d3860e8034e088600d3821f8034e0e6600d382478034e067a00d386ab8034e176200d384978034e092e00d3830c8034e0cb200d381938034e130200d381578034e05e600d385068034e0ea200d3822e8034e0c9a00d3860b8034e0dda00d3823c8034e08be00d381988034e0f4e00d383d48034e088e00d384628034e135200d38069808fe03b6023f803e808fe00f6023f8161808fe1586023f8020808fe08b6023f811f817b20587073d0161c0ccc058703310161c3074058704430161c2f34058706d90161c1f8c058700f50161c1c0c08c50041818a801060c960041860e8010608860041821f801060e6600418247801061aae004185d880106092e0041830c8010619b20041832c80106064e004184c080106000a0041860f80106182e0041819880106065e00418326801061586004180eb8010608b60041802080b0e173e0bf680edc307403b70c2900edc305c03b7098b00edc1cf403b7043d00edc119c03b7030300edc193403b70cd900edc196403b7049700edc11e403b70da500edc1d5c08d100d380f98034e138600d382f98034e158600d3822d8034e100200d381e681fda017f0c1f005fc0ccc017f0701005fc24bc017f02af005fc0bcc017f0a0d005fc0c0c017f0327005fc34cc017f0751005fc1174017f064d005fc3364017f0659005fc125c017f0c17005fc1bb4017f0479005fc117c017f0331005fc1e9c017f08c5005fc355c017f0c1d005fc110c017f0c19005fc02fc01a7043d0069c119401a701db0069c034c09c102af860f80abe119602af819980abe11fe02af83ee81d2a01a707510069c305c01a706df0069c307c01a70a0d0069c0c0c01a703270069c34cc01a703330069c1c0401a7092f0069c193401a70cd90069c196401a704970069c1bb401a704790069c0cc401a707a70069c1ea401a708c50069c232c01a70c1d0069c110c01a7043f0069c1ed401a7025b0069c0c2401a702af0069c344c01a7007f0069c03a401a7012f0069c26a401a702c30069c119c01a701f30069c342c01a70b390069c270c01a70a5d0069c2ff401a70be10069c243401a7035f0069c00ec01a700d70069c034c0d8502c3860b80b0e066202c3819980b0e0f4e02c3801180b0e0a8602c3852980b0e01ce02c381c380b0e070207848157c0c9c055f0d330157c307c055f08cb0157c2314055f03330157c1c04055f092f0157c1ed4055f025b0157c0c24055f0a0d0157c0c0c055f0c170157c0cc4055f07a70157c1ea4055f0c1d0157c110c055f043f0157c1a1c055f0c2b0157c2434055f02a10157c01fc055f00930157c03a4055f00e70157c04bc055f07a90157c305c055f0c2b0157c2434055f0c1f0157c2834055f03030157c0cc4055f03330157c1e9c055f0c1d0157c26a4055f02af0161c119c058705430161c294c058703870161c0e040f0902af81ae80abe183e02af850680abe060602af846580abe182e02af860e80abe03e602af852880abe167202af84e180abe08d202af85f680abe17aa02af801380abe068a02af856180abe011a02af81be81e12054307a90150c305c0543090d0150c19cc054305550150c154c054307750150c009405430045024240a261376077880edc307c03b708cb00edc336403b7065900edc193403b70ce700edc33ac03b7028700edc310c03b702f300edc33dc03b7009d00edc04bc03b709a900edc0c7c03b704c700edc0ca403b702bf00edc0b0c03b702c100edc116c03b70bc300edc17b403b7038700edc011c0935) (ReplayFast.packedGroup 4 0x19707010065c0ccc01970c1f0065c261c019702f30065c125c019706190065c34540197044b0065c0c0c0197092f0065c193401970cd90065c196401970c170065c1bb4019704790065c0cc4019707a70065c1ea4019707510065c232c01970c1d0065c110c0197043f0065c1b7c019700cb0069c310c01a706070069c1a2c01a70d510069c0c4c01a702690069c09cc01a702a10069c179c01a70bbb0069c04bc01a709670069c03140d5100cb83808032e066600cb860f8032e130e00cb81798032e092e00cb830c8032e1a2a00cb82258032e060600cb83268032e19b200cb832c8032e182e00cb83768032e08f200cb81988032e0f4e00cb83d48032e0ea200cb84658032e148600cb80698032e019602d3821e80b4e05a60337835480cde025a0337809580cde025e0337809980cde026a0db88169c0c0c05a70c170169c1bb405a707010169c1d4405a707a90169c0ccc05a70c1f0169c261c05a702f30169c290c05a700d30169c032c05a7043d0169c110405a707b50169c125c05a706190169c345405a7044b0169c24bc05a708cb0169c336405a706590169c307405a7031b0169c33e405a70d130169c01fc05a7009d0169c0b4c066f0467019bc342c066f0a51019bc2ce4066f0c07019bc08fc066f0bfd019bc17dc066f0811019bc04040f0902d3832680b4e19b202d3832c80b4e092e02d3860b80b4e0dda02d3823c80b4e183e02d3846280b4e0046))
def a4 : List (Nat × Nat) := [(32,0x3969ac42e011c077030013c09c04081e40da05b02680c004001e), (94,0x197ccba5d00e285380e206e034817809203e010007c03200e), (95,0x35883fc1c80e106a030013c09804081e4060010), (101,0x358997c38a10007f83e41c80e106a030017e09e04c00c003e010), (237,0x1ac438a12e08003fc1c80d406002fc15c09e03200c003c004), (287,0xff07c83a01c80e106a034019e0c906282d815e0ad04f026012208e), (324,0x174838a0ad04f0270130021), (336,0x65f2aa071423c05e01f008003e019), (343,0x65f0e284001fe0fd07083501a00a0), (353,0xcbe1c508c03f41800ad04f02440f204c0100078032014)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x10185798040608c6010186198040606720101802980a82017f0751005fc305c017f0d57005fc3074017f0443005fc1194017f0bb1005fc2ecc017f02d5005fc24ac017f06df005fc014c0541007b860f801ee092e007b830c801ee089a007b8506801ee0606007b8193801ee1832007b860b801ee19b2007b8436801ee05d2007b8465801ee0666007b8198801ee1aae007b832c801ee1836007b8430801ee0882007b821e801ee0be2007b8495801ee0e7a007b839f801ee07ce007b81ae801ee00f600bf805f8040605ba010182ea804060982010181dd80406072e010184b6804060dbe01018669804060bd201018528804061672010185be804060bd60101860980406063e0101862c80406025e09a8805fc305c017f0c1b005fc1104017f043d005fc1cf4017f001f005fc1cfc017f0d57005fc17c4017f02e9005fc2184017f0c1f005fc125c017f0619005fc1134017f0a0d005fc0c0c017f08c5005fc3064017f0cd9005fc21b4017f08cb005fc0ccc017f0331005fc24bc017f0607005fc0c4c017f0af3005fc17bc017f0081005fc3264017f073b005fc0134017f0037005fc014c017f0a0706cb402060772008182268020616ca008180f880206010200bf8133802fe046600bf84ce802fe046a00bf8160802fe0ff600bf8262802fe0f3a00bf81e2802fe081e051a8040c0fac010309590040c06c401030a5f0040c211c010309b30040c0eb40103041b02c9401ee182e007b860d801ee0882007b821e801ee0e7a007b800f801ee0e7e007b8495801ee1aae007b82f8801ee05d2007b8430801ee1832007b866c801ee10da007b860f801ee1196007b8199801ee0662007b832c801ee0c9a007b824b801ee08f2007b808d801ee19e2007b848b801ee06f2007b82f4801ee00a6007b8497801ee105a007b864c801ee0c0e007b82f7801ee03e20b648036c18ec00db0cd90036c000c00db00050036c307c00db08cb0036c305c00db03330036c0cbc00db0d570036c125c00db06190036c196400db064d0036c307400db04430036c10fc00db00bf0036c113400db011d0036c061c00db01850036c115c00db044b0036c107400db01010036c1bb400db07010036c1d4400db07a90036c1e9400db092f0036c117400db02f30036c042c00db0cb70036c1ed400db006d003dc347c00f70bb1003dc1cf400f70c29003dc1a2400f70783003dc2fcc00f70c03003dc038c00f700cb003dc327c00f7074b003dc2eb400f70273003dc1e4400f70cfb003dc21fc00f70527003dc2fbc00f7063f003dc01f400f7007b0040c0204025703170095c1ab40257093f0095c0d3c0ae1010b820e8042e176a010b83038042e01c6010b813981d2a00db07010036c107400db04970036c186400db044d0036c307c00db07b50036c01b4021703e70085c038c0217074b0085c09cc021705270085c09ec021708c30085c0884021709950085c22ec021709990085c14d4021707590085c1be404b5006d860f801b60e02006d83da801b61a3e006d865b801b6182e006d83a8801b61286006d8376801b6088e006d820e801b61aae006d866c801b60cb2006d8326801b6092e006d860e801b60886006d8232801b60be2006d85d9801b617be006d8604801b61256006d868b801b60542006d819e801b610d6006d81aa801b6198a006d802a801b600da010b84258042e0a76010b82bd8042e1802010b81708042e0626010b82fb8042e1a3a010b82b68042e0b66010b81a78042e0d8e010b82e881792020304970080c1864020304570080c112c0203041d0080c113402030c1f0080c232c02030c170080c0ccc02030d570080c3364020306590080c306402030c1b0080c30dc020304410080c098402030cb70080c10f4020305f10080c285402030d1b0080c26e40203073d0080c1cfc02030a390080c032c020305e90080c0304020300230080c245c020309fb0080c01fc020300e30080c0fac020302730080c1e4402030a630080c1b3c14a500e38141814c2019703e70065c232c019702610065c32dc0197041d0065c06d4019701f30065c1b4c019709c30065c0fac019702730065c20540197097f0065c149c019707590065c230c01970995045d40306183600c1822080306087a00c1839d80306182e00c1819880306183200c182f480306004600c184fd8030600ae00c1802a8030600fe00c180608032e066a00cb84da8032e097a00cb82f58032e15920c128060c306c018305e90060c11040183043d0060c24ac0183064d0060c125c018309e50060c2cac01830ac90609402fe19b200bf8002802fe183e00bf8465802fe182e00bf8199802fe066200bf8197802fe092e00bf830c802fe0cb200bf8326802fe065a00bf8462802fe01c600bf8376802fe0e0200bf83d3802fe08f200bf805f8030608ae00c1842a803061a2a00c184c380306089600c1817980306019600c185df803060e7a00c1852180306087a00c18060804060d5201018096804060256010180978040602660101809a836e2018304970060c186401830d150060c112c018303330060c307c018307010060c290c0183064b0060c3074018304430060c10fc018307330060c123c018303630060c1e0c018307b50060c1a2401830c290060c1cf401830d570060c2ec4018309870060c0bcc0183092f0060c1ea4018306ed0060c232c018303310060c3364018306590060c19340183031b0060c034c018301db0060c01f40183007b0060c0304020305f70080c1b64020304290080c09cc020306cb0080c03f4020305270080c21d4020304070080c14e4020305710080c100c020302ab0080c0b94020304590080c144c020301ed045d403060e7a00c186ab80306176200c1866c803060cb200c1832680306092e00c1860e80306088600c18060804060afa01018381804060202010b81aa8042e08c6010b83638042e1806010b81dc8042e03ea06428069c0c6c01a708cb0069c294401a7023f0069c17dc01a701010069c042c01a706c70069c200c08c5) (ReplayFast.packedGroup 3 0x7b80c3801ee021a007b84c0801ee089a007b8506801ee118a007b8181801ee00f6012b8380804ae0f52012b8497804ae1aa2012b8157804ae0c0e012b8179804ae09c2012b8189804ae017e012b8040804ae0202012b8344804ae15e60bee8080c305c020302e90080c1ea402030d510080c193402030cd90080c1964020304970080c1bb4020304790080c1d44020307010080c0ccc020303310080c3074020304430080c10fc020306df0080c04040257073f0095c297402570be90095c10f402570cb30095c2e8c02570a290095c014c025704670095c210c02570a510603404060ea20101860b804060dbe01018174804060f52010186a88040618320101866c8040610da0101860e804060886))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x12b83ae804ae0b36012b8217804ae0bae012b81e7804ae0a16012b818d804ae053e012b8579817ba021b0c1f0086c0ccc021b02f30086c2184021b070104c3401ee1832007b866c801ee000a007b860b801ee10da007b8174801ee183e007b8465801ee0666007b8197801ee092e007b830c801ee0cb2007b860e801ee0886007b821f801ee064e) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x12b84c3804ae0c0e012b8270804ae0526012b8189804ae1182012b8139804ae07ca012b81f5804ae0362012b811c804ae0c2a012b8153804ae118e012b8155804ae0f0e) (ReplayFast.packedGroup 0 0x12b821e804ae0e7e012b8462804ae05d2012b8465804ae125e))))))
def a5 : List (Nat × Nat) := [(54,0x6b1072035018009e04c0180060010), (61,0x1ac41c80e106a030013c09804081e4060011), (64,0xed610007e83e01dc0e407083781b20d4068031415a0a904e826010807e), (95,0x1ac4cbe1c506002b013c09801f00c0040011), (96,0x1ac4cbc1c507e83e41c20de068030015c09c03701900bc03e018008003e019), (101,0x4001fa0f907203841a80cf062830015e0ad0508278130091), (105,0x1d58e0665f2fd17442000ff07c83901c20d4068033c18a0af056827813009104701c40d2064), (113,0x2000fd07a038419a0ad), (128,0x1ac4cbe1c508003fc1c80de06a030015009e04c01a00b003e018008003e011), (133,0xcbe1c508003f41f20e106f034018009e04c0240058010), (134,0x7142000f907203841a80c004f0260120021), (149,0x2fc04001fe0fc07c83901c20d406783141800ad04f0260108050018008002200e)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2ed0020c0ccc008303310020c19340083092f0020c2d8c00830c530020c0fac00830c890020c0c1c008303170020c230c008303110020c0404008306ed0020c1d44008307a90020c1b64008307750020c330c0083045f0020c11e4008300c70020c10f4008301150020c30a400830c0f0020c31f4008300190020c0134008300d90020c04a40083004102b04045605d2011586a8804560dbe0115808a8051600a601458074805160e4a01458615831b2022b02e9008ac3544022b0c1d008ac1d1c022b08a3008ac36dc022b0bed008ac27c408d10101860f8040611960101855d804060666010181f580406125e01018644804061186010181108040617420101860b8040616c60101824b804060c32010182268040600f6010185068040606060101860c8040619b2010184368040605da01018198804061aae0101832c8040618360101822080406087a01018495804060e7a0101839d80406003e010180808045600a60115803f8045614aa011584c78045616d601158529817a20203001f0080c355c02030c1b0080c1104020305f10080c0c44020304970080c18640203044d0080c2834020303030080c2314020308cb0080c3364020306590080c1d1c020303650080c0d9c02030101008ac22ec022b0801008ac0afc022b03c5008ac0f3c022b0a8d008ac1314022b05eb008ac0c94022b0401008ac177c022b04e7008ac0514022b02e102a040406089a0101815b804060f46010184d98040605d6010184478304a017f0c1b005fc19c4017f0553005fc304c017f0039005fc27c4017f0a3d02f5401ee183e007b8465801ee05e6007b8629801ee19d6007b8380801ee1836007b8220801ee087a007b839e801ee00b6073a8036c336400db00050036c307c00db08cb0036c305c00db03330036c0cbc00db0d570036c125c00db06190036c196400db0c1d0036c110c00db043f0036c306400db006d003dc115c00f70277003dc0f7400f70ae9003dc01ec017f044d005fc0614017f044b005fc2a3c017f041d005fc23e4017f05fd005fc17fc017f0bb5005fc1d04017f0c37005fc310c017f0bbf005fc2f1c017f074b005fc0a74017f0325005fc10f4017f0701005fc1d44017f07a9005fc28e4017f025f005fc2664017f0d25005fc3544017f0d17005fc0ca4017f0683005fc05dc0ad5007b8197801ee19b2007b8002801ee183e007b8199801ee092e007b830c801ee00da007b822b801ee15d2007b813b801ee1196007b860b801ee0662007b832c801ee0c9a007b860e801ee0886007b821f801ee1a92007b847a801ee1b76007b8225801ee0606007b83a0801ee186e007b8621801ee177e007b85e3801ee022a007b8376801ee0e02007b83a8801ee0f52007b83d3801ee0dbe007b823c801ee125e007b8692801ee1aa2007b8307801ee0d06007b8694801ee025e054e8036c336400db00050036c307c00db08cb0036c305c00db03330036c0cc400db032f0036c355c00db0c1d0036c110c00db043f0036c192c00db07350036c125c00db06190036c196400db064d0036c0c9c00db01870036c260400db044d0036c27bc00db0a0d0036c2aec00db08c50036c2ed400db063d0036c30dc00db0c430036c2efc00db03030036c2ef400db0dab0036c118400db06ed0036c1c0400db07510036c1ea400db07a70036c1b7c00db0d250036c11e400db092f0036c117400db0d510036c322400db06830036c09ec00db00570036c04bc00db05ed0036c26a400db003d00eb400060c760001866c8000600060001800280006183e000184658000606660001819780006092e0001830c800060cb2000180368000605d20001803d8000608ae000180868000602020001822680006197e000183a780006023a0001865d80006017e000181f38000601c60001809680006072e000181cc8000603b60001838080006183e0001860b8000604920001812580006092e0001860c80006066600018174800060e9e00018086800060c320001822680006017e0001807180006025a0001848b8000608be000181cc8000607760001866c8000610da0001860d8000608820001821e8000612560001839e800060e7e0001851c80006003e00018000807d603ea0233864c808ce0e7602338029808ce1556023384fd808ce18260233853a825c203eb00e300fac04b403eb039900fac0e5c03eb03e700fac336403eb065900fac193403eb018b00fac264c03eb088d00fac2d3403eb031f00fac23b403eb0b3b00fac0a5c03eb054f00fac22f403eb0b5f00fac0c6c03eb02b104684076e08ae01db850a8076e0c0e01db82708076e118201db859d82232025b08cb0096c24bc025b03eb0096c09cc0c0d00bf860f802fe119600bf8199802fe1aae00bf82f8802fe176200bf8220802fe183600bf8380802fe017e012d84978345a0203032f0080c3364020300050080c0ba4020304970080c18640203007b0080c115c0203010d0080c306402030c170080c21b402030c1f0080c232c020303330080c19640203064d0080c2314020308f50080c0c0c0203012d0080c110402030c1b0080c1bb4020307010080c1ea402030d150080c02fc020304790080c24bc020309870080c112c020306070080c1384020302930080c0454020303130080c2304020302730080c0f940203074b0080c06c4020302390080c1854020302a70080c231c020302ab0080c1e1c0203075d0080c166c0203042f0080c175c020303cf0080c142c020306db0080c0c6c0203029f0080c233c0203054f0080c040403b7013300ed404b605d2012d8086804b61832012d860b804b619b2012d8436804b6183e012d8465804b60666012d86ab804b6087a012d82f8804b60e7a012d800f804b6025a01f58497807d6130e01f58095807d60c0e01f5854181382025b0c170096c1cf4025b001f0096c1cfc025b092b0096c3364025b06590096c1934025b04970096c3064025b05d50096c1304025b09170096c11e4025b0cef0096c014c025b061d0096c18a414d9) (ReplayFast.packedGroup 3 0x7b860f801ee0666007b8574801ee04ee007b8179801ee12220d248020c18ec008300030020c00040083006d0020c3364008300050020c307c00830c170020c0cbc008304970020c1864008306590020c3064008304570020c2604008301870020c113400830a0d0020c0c0c0083007b0020c0104020307010080c306c020304410080c10f40203092b0080c1cf4020300d90080c1cec02030a370080c014c14e500d980e5833aa0083063b0020c000c0083032f0020c3364008300050020c00040083006d0020c125c008306190020c1964008309810020c115c008301870020c11340083007b0020c307c00830a0d0020c0c0c008308c50020c232c00830abb0020c306400830c170020c21b40083))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x958497802560e720095847a802560606009584628025611960095832680256092e009581f58025608620095836480256080a00958363802560eba0095854680256064a009582f580256096a009584e88025600ca0095801d802560e120095860980256012a0101869c8279201cb064d0072c125c01cb04790072c0394020300b10080c02d41a89) (ReplayFast.packedGroup 0 0x95860d8025608820095821e80256125600958242802560c960095839b802560876))))
def a6 : List (Nat × Nat) := [(0,0x35883901a80c004f02600c0030), (32,0x35883e01c80d406002780c0030), (54,0xd620e4070835018009e04c8204060010), (61,0x174838a10007c83901c20d404f0264120021), (74,0x1ac4cbc11e08003f01f20e407083741b00d4067833018a0c005c02100dc064018008003e01d0088038014004), (95,0x65e2aa04782000ff072035019e0c002f013c07c02000f807401c004), (108,0x7141fe0fd070835013a099), (114,0x1ac4ba011e06a033c18a09e04201c40de04f02280f804001d), (150,0x10007c83901c20d4067833018a0c004f0260120084)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4570058c3364016300050058c1294016303ef0058c1964016302610058c28c401630a9f0058c18240163027d0058c0fe4016303d10058c0bd4016300b10072c111c01cb05f70072c33840be500b186ab802c619b200b1832c802c6183200b18222802c6089200b18622802c616ee08a08008c0bcc00230cd90008c0014002304a50008c1154002304510008c113c0023030f0008c0fb400230d570008c125c002306190008c196400230c1d0008c110c0023043f0008c000c002304470008c0044016305f50058c01b4016307670058c1084016303e30058c113401630d5d0058c2e3401630bb50058c1d04016307790058c05e4016301810058c060c016303b50058c2224016309dd05a0401b6088e006d824b801b60c32006d822b801b6000a006d832c801b60c9a006d8225801b61116006d86ad801b61ab2006d850b801b615ba006d8440801b60be6006d8186801b60bee006d813e801b604da06088008c0bcc002304970008c1864002304570008c3364002300110036c0cac00db0aa70036c01b4016309b90058c01041995006d822a801b607c6006d8210801b619b2006d8002801b6094a006d8228801b61aae006d832c801b6183a006d8221801b6087e006d8232801b6170e006d85c8801b60ef2006d85e0801b6076a006d85cc82d02008304550020c0f8c0083027f0020c10840083057f0020c0bcc008304530020c0fb4008307410020c26e4008302610020c1ed4008309bd0020c239c008303b50020c28bc008305990020c1eb4008302070020c13f400830cdb0020c1324008304150020c1044008302910020c095c0083052f0020c08940083049301f44004605e60011824b800460c320011822b8004619b2001180028004608aa001181f6800461aae0011832c80046183a0011822180046087e00118225800461116001186ad8004600220041823280106137a004183bc8010605020041844480106177a004180898010619c2004185dd8010604da0041812f8182200230cd90008c1964002300050008c356c0023057f0008c0bcc002304550008c355c002307410008c26e4002307b50008c26f4002308e70008c2c1400230be50008c2f8c0023011306704000e186e000384de8274a0003063b0000c355c000304970000c186400030cd90000c196400030c1d0000c110c0003043f0000c000c0003032f0000c0014000303330000c307c000300010008c01b4002302e90008c0104002302770008c0f740023007b0008c00440163041d0058c3524016305fd0058c17fc0163044d0058c102c0163011d0058c22ec016300950058c1c04016303b10058c0e5401630c1b0058c14cc016304410058c1004016305f10058c22f4016302c504cc4025607ba0095813b802560bfa009582ff8025608160095845d80256183e0095847c802561a920095820e8025605d200958465802560666009586ab8025619b20095832c80256183a0095822180256125e009581f580256191200958531802560b660095811680256046e009584618025608020095827380256078e009581e5802560eb200958467802560a3a009580258025608ca009585f2802561812009582f280256175600958620802561256009583b4825ea009708ed0025c266400970419026540046183a0011822180046087e0011831d800460006001181978004619b200118002800460002001180368004605d2001180208004600f60011860f8004606660011857480046182e0011860c800460e720011847a800460606001180088012e0e02004b860d8012e0882004b821e8012e1256004b839e8012e0e76004b851b8012e00a60a728008c3364002300030008c001400230c1f0008c01040023063b0008c00040023006d0008c1ce4002308f50008c0c0c002304970008c18640023044b0008c3074002304430008c10fc0023032f0008c0ba40023007b0008c09dc00230c190008c305c0023086d0008c0bb4002308cb0008c0ccc002306590008c19340023092f0008c314c0023060f0008c0044009706ed0025c11e40097004b004ac1cf4012b0c29004ac303c012b0d29004ac31f4012b012903544012e182e004b81748012e0f52004b86a88012e0c9a004b866c8012e0cb2004b824b8012e0dda004b823c8012e0ea2004b860f8012e1196004b83078012e0666004b85748012e04ee004b860c8012e10da004b81988012e183a004b82218012e00fe004b86948012e0d52004b80978012e0252004b809c8012a00ff0751003fc305c00ff06df003fc24ac00ff0cbd039d40046183e0011846580046066600118497800460c1e0011818b800460e720011847a8004606060011824b800460c320011822580046183a0011822180046087e001181748004600f6001185748004607ba0011813b8004618320011860b8004619b200118436800460662001186ab800460cb20011860d8004608820011821e800460be200118495800460e7a0011839d80046003e001181b180046002e0011804a8004600a60011803f800460a7e0011852a80046131e0011852980046002200b182f7802c60bd200b1822c802c6077200b180f8802c60f5e00b18316802c611fa03ea804ac3064012b0c17004ac3364012b086d004ac0c5c012b0c1b004ac1104012b043d004ac1cf4012b001f004ac125c012b0619004ac112c012b0363004ac005c012b092b004ac307c012b0739004ac23d4012b0303004ac0ccc012b0331004ac1964012b00e5004ac02fc012b0095036f4005e002e00b1830d802c6067e00b18026814e2012b0497004ac1864012b044b004ac0d8c012b0c17004ac007c012b0c1b004ac1104012b043d004ac24ac012b0d57004ac17c4012b0c1f004ac1ce4012b08f5004ac0c0c012b08c5004ac3064012b0cd9004ac21b4012b0333004ac0cc4012b0341004ac02cc012b00b1004ac206c012b09f5004ac0254020302470080c23a4020302790080c0914020302ad0080c1e1c0203075d0080c1424020305890080c0f24020303cd0080c07b40999) (ReplayFast.packedGroup 3 0xe580fd8039603f200e580fb80396076600e581388039611e200e5824b803960c3200e5822b8039606ae00e5866c80396000a00e5844e80396094a00e5822a8039608a600e586ab803960cb200e5832680396183a00e5822180396089600e58445803961ab600e581c480396118a00e58145803960a0200e5819480396040200e5816480396040a00e5845d80396149600e5818c80396139200e58322803960e9200e5859b8039602ca00e580b38039602d200e580b780396016200e583a080396177e00e585e380396178200e5802480396085a00e5803880396125a00e5853f80396084a00e585a080396061a00e581fc81822016304510058c0f54016303b30058c09c4016304970058c18640163))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x11581958045608420115813f8045607c601158553804560a5e0115808080456176a011583a0804561722011585a08045617320bc08080c1144020303d50080c1154020303e30080c1294020303d10080c098402030a310080c2a7c020306b70080c163c020301ab0080c208c020302a902864039608a200e582278039605e600e5800880396137e) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xe581d98039604e200e5817980396092e00e5830c8039608ae00e5866c80396000a00e582528039608aa00e582288039607de00e586ab80396183a00e582218039601ca) (ReplayFast.packedGroup 0 0x3960022))))))
def a7 : List (Nat × Nat) := [(0,0x1ac41c80d406002780c0030), (1,0x65e0e2038418009e04c00b0042010), (8,0x6b10e203e01c80e106a830013c09804200c0042010), (11,0x5c02800f006002000e804401c005), (32,0xba01c408083f41e00e4070835419e09e04c0210042010), (37,0x10007e83d01d60e605e02c015a0a4), (54,0x358997c3880fc07c03c01c80e106a828009e030), (63,0x1ac4cbe5d00e2835013803e018008003e011), (74,0xd621c508003f41f20e4070835018009904201b8040011), (88,0x35887102e014009704a01fe0f8070835419e0c005e02801320910360198060010), (114,0x6b10e203e01c80e106a833c18009e04200c0042010), (128,0x7101fa0f407203841b80da06c033c18a0a004c8250122084)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x457003bc336400ef0005003bc129400ef0455003bc114c00ef0451003bc0c3c00ef0d57003bc196400ef0c1d003bc110c00ef08f1003bc0ecc00ef00770080c1d9c020304210080c0f8c0203044d0080c218c020300e50080c1d0402030bbf0080c2f1c02030b410080c194c0203003b0080c2ab40203065d0080c2d9c020304270080c060c12a500e5821080396094a00e5822a8039607c600e582288039607aa00e5813f8039604e200e581d9803960a5e00e583158039607de00e581f680396039e00e5851880396020200e5835b8039609d600e581328181200ef03b3003bc23c400ef0011003bc125c00ef0619003bc115c00ef0cd9003bc001400ef0453003bc355c00ef0659003bc193400ef044b003bc222c00ef0d5b003bc0e2400ef00770072c0394022b01cf008ac2ed4022b0bbf008ac2f1c022b0cb5008ac0fec022b03f9008ac0514022b0bbb008ac045402cf0bc500b3c35641101011580e780456186e011582238045619b20115832c80456000a011586ad804560162011582f98045604ba011480a2c0eec028b063700a2c065c028b0bbd00a2c147c028b0da700a2c03f4028b02e500a2c05840d550115861b80456088e011586ab80456176a011581dd804560e9a0115866c804560cb201158002804561ab6011582288045607aa011582528045608aa01158227804560c9a0115824b80456020e01158058804560be60115834780456035e0115845d804560a3e0115828b804560572011580e080456032a0115818f8045603fe011585dc804560a96011580ec804561ad20bc08058c044c19c10077866c801de1116007783a6801de092e0077830c801de08ae00778225801de07120077832c801de000a007786ad801de076600778138801de11e200778008801de089e007781ab801de08aa00778228801de061e007786ab801de0c9a0077860e801de0162007785da801de0e820077861b801de1886007785df801de178e00778223801de00ee011585e2804561ab20115836f8045615ba011584a38045611020115818680456110a011585bf804561ade011582fb8045604fa011585e080456149a0115810b8045619a2011580f280456198e011585c180456063a0864803bc115400ef0d57003bc02c400ef0bb5003bc0f7c00ef0741003bc336400ef088b003bc125c00ef0619003bc112c00ef0451003bc0f5400ef03b3003bc09c400ef08f1003bc004400ef0457003bc001400ef0659003bc307400ef0443003bc231400ef028b003bc269c00ef0077008ac26fc022b07e7008ac0a6c022b0295008ac0b84022b011500a2c0f34028b014500b3c2d4402cf0b0700b3c067402cf094b00b3c147402cf052100b3c0e9402cf03a7036e405161aae014585da80516118a014584d3805160afe0145861b80516088e0145822a8051607be014583a0805160e9a0145866c805160cb20145800280516092e0145830c805160896014586ad8051608a2014581ea80516094a0145832680516183a014585dd80516020e014580a28059e05f2016785898059e031a016785268059e03c2016783d68059e13da016780ff8059e03d2016782f98059e059a016783be80822028b04dd00a2c24dc028b039d0129404560712011582278045606ae011582528045608a20115832680456092e011582978045607a2011585a08045609260115817a8045602120115833b804560aca0115832280456029a011580b2804560b820824803bc231400ef0bbf003bc114c00ef0bc7003bc00ec00ef0763003bc355c00ef0bb5003bc1d3400ef0389003bc336400ef0005003bc227400ef0455003bc114400ef044f003bc196400ef064d003bc125c00ef0c1d003bc110c00ef043f003bc0bac00ef01bb003bc07e400ef01fb003bc1eb400ef0501003bc07a400ef0329003bc0b2400ef0a4b003bc22ec00ef0bc1003bc0c6400ef0645003bc1d2400ef06bb003bc058c00ef0071003bc224400ef092d003bc01dc08ed00b1866c802c6111600b183a6802c60cb200b18002802c6092e00b1830c802c608ae00b18225802c61ab600b181d9802c604e200b1844e802c608aa00b18229802c608a200b18227802c607de00b181f6802c60c9a00b180e7802c6146200b184e5802c6137e00b1808a802c60f5a00b180fd802c604c200b18462802c6051600b183da802c60a0200b18304802c6128200b18194802c6040200b1818b802c6117600b182f1802c6063200b180b5802c602ca00b180b3802c60c8a00b08008c1154002303ed0008c355c00230c1d0008c110c002302f30008c0044028b00e500a2c051402df09bd00b7c119402df09b900b7c069411c10145817980516183a0145822180516087e014585da805160ef2014580d68238201cb03b70072c125c01cb06190072c115c01cb0cd90072c001401cb04510072c355c01cb06590072c193401cb09bf0072c09c401cb03d50072c0bac01cb04e30072c064401cb01950072c065c01cb0bb50072c2efc01cb0bbb0072c2ee401cb0cb50072c1d8c01cb01070072c0c8c01cb04210072c0fe401cb06b30072c112c01cb088b0072c182401cb06450072c356c01cb030d02124004605e6001182528004608aa001182288004607de001181f6800461aae001180088039604e200e581d98039607aa00e582718039601ca0145808a805160ece014582108051604fe014581f18051609d601458297805160c0a01458249805160462014581f48051604ca014585da805160dd20962808ac0ecc022b0271008ac1144022b03d5008ac138c022b02e1008ac26fc022b02eb008ac0bb4022b0497008ac1864022b0457008ac0c3c022b0d57008ac3364022b044b008ac0474022b0c37008ac3114022b0c49008ac2a7c022b07e5008a40476088e011d8036817d2022b0389008ac3364022b0005008ac22dc022b0453008ac113c022b0d57008ac1964022b0c1b008ac3114022b0441008ac0bf4022b05ef008ac1904022b0109008ac1af4022b04f7008ac050c022b0165008ac15cc0c25) (ReplayFast.packedGroup 3 0xd5b00a2c1154028b044f00a2c1934028b049700a2c1ed4028b0b0700a2c17dc028b00b100a2c35a4028b05f300a2c251c028b054b00a2c1a3c028b045f00a2c043c08b50115866c8045611160115824b804560c32011582258045608ae011580028045608aa011581f6804561aae0115808a80516023a0145860d8051608820145821e805160be2014586b380516035208e0808ac3364022b0659008ac0014022b0d5b008ac1154022b0d57008ac15fc022b0261008ac2314022b028b008ac1ed4022b0b07008ac094c022b0101008ac3594022b0be3008ac0f84022b00b1008ac2f94022b03b503314040619b2010183e38040611c6010183cf80406073a049c803bc004400ef0497003bc186400ef))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xdf82218037e022a00df80e68037e036e00df86b38037e1aca00df821e8037e112a00df84718037e088200df82318037e08ce00df831f8037e183600df80848037e088e00df80a28037e0bea00df86ac8037e0aee00df856e8037e128e00df80878037e0c8a00df84428037e106a00df84328037e028200df806f8170a028b044700a2c0424028b) (ReplayFast.packedGroup 1 0xdf824b8037e0c3200df822b8037e089600df81c48037e19b200df832c8037e000a00df86ad8037e111600df82298037e089e00df83268037e183a))))
def a8 : List (Nat × Nat) := [(8,0x1ac43880f807203841aa0c004f00c0042010), (59,0x1ac43880f807203841aa0c004f0264060010), (88,0xb802000fa0790388134092030), (111,0x6b10e203f01f00e4070835418009e04c0244108030), (114,0x1c407f03f41c80e106a8278132091), (128,0x7101a00c8063830015a0a004c024411c084), (142,0x358997c3880fc07c03c01c80e106a8338140030)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8c500a9c115402a703df00a9c336402a7065900a9c001402a70d7300a9c356c02a702e900a9c0fb402a7064d00a9c125c02a7014d00a9c03b402a70b5500a9c2b7402a7063500a9c0c7c02a7038300a9c191402a7045f00a9c0c6402a7045b00a9c1b5402a7068f00a9c07ac02a7024300a9c121c02a70b030266405360e9a014d81c480536089e014d81ab8053619b2014d800280536113a014d82298053608a2014d86ab805360cb2014d832680536092e014d82fb8053617a6014d861a8053617d6014d860d805360076014d83b1805361af6014d825c8053612ba014d8322805360a02014d8194805360e92014d835d8053602c2014d80b18053602ca014d80b4805361546014d806f805360dce014d84938053614fe089a808ac3364022b0659008ac0014022b0497008ac1864022b08f3008ac115c022b044b008ac35cc022b0389008ac356c022b088b008ac09c4022b08f1008ac1154022b0453008ac1144022b044f008ac1934022b07d9008ac06ec022b01f9008ac07ec022b07ad008ac07a4022b0077008ac0454029b0bd700a6c2f6c029b0b8f00a6c1d8c029b0d7b00a6c12e4029b064500a6c2d54029b0af700a6c2f64029b0bd100a6c09f4029b026303044045605c60115866c8045611e601158445804560e9a0115832c80456000a0115824b804560c320115822b804560896011586b9804560712011586ad80456113a0115822a8045608a601158227804560c9a0115846280456051601158475804560a02011584e4804560652011581648045611760115818c804560c8a011583a48045616aa011580b08045602c60115806f8045604be0115811180456160e011581d48096201bf0bd3006fc30d401bf0a4905f5401de19b200778479801de11160077824b801de0c3200778225801de04e200778478801de08ae00778002801de1526007785c4801de1aee0077808e801de04fa0077812e81822000f0cd90003c0014000f04a50003c1154000f04530003c1144000f00010003c0fb4000f063b0003c355c000f04970003c1864000f06590003c1934000f0c1d0003c110c000f043f0003c001c00ef065f003bc253400ef08dd003bc293c00ef0897003bc107c00ef026f003bc0f5c00ef0bb5003bc2efc00ef044d003bc218c00ef02f3003bc0f7c00ef0153003bc252400ef0011003bc1a2c00ef0779003bc00cc00ef03b5003bc0a0400ef0b43003bc222400ef03d1003bc14bc00ef0651003bc2c0c00ef0493003bc1a4c00ef06af036340046094a0011820f8004608a2001181eb8004608aa001181ef800461292001182298004602a60011832f80046089e00118342800460766001182718004605d6001180fd800460dd2001185a08004607a200118170800460a0e001183338004606a6001183288004605ea0011818d80046053a00118363800460aca001180b281202000f0cd90003c0014000f06590003c3074000f04430003c10fc000f00110003c01dc000f0007006fc1d9c01bf0d6b006fc2efc01bf0d7103454001e00ee000780088001e089e0007824b8001e0c320007822b8001e06ae0007866c8001e000a0007822a8001e08a6000782288001e1aae0007832c8001e0c9a0007860e8001e08860007821f8001e0896000784458001e0e9a0007806f8001e176a000785df8001e0d16000781ef8001e0ec6000784588001e004e000783468001e076a0007808a8001e029a000782bf8001e118a000781458001e000e0167855a8059e0776016780d68059e0536016782eb8059e05de016781018059e040e016782668059e0a02016781928059e0572016783c08059e1176016782a28059e082a0167817380952029b0d5700a6c2ed4029b028100a6c1154029b03df00a6c0ed4029b089900a6c30dc029b044700a6c3364029b065900a6c0014029b0d5b00a6c1934029b049700a6c2f14029b0d5900a6c2b74029b094700a6c2204029b030d00a6c2dfc029b05f700a6c085c029b01b104ef4001e05020007822a8001e07be000781da8001e1132000783d68001e18860007861b8001e0e9a000782528001e08a2000781f78001e19b2000782bf8001e118a000781458001e16a60007855a8001e17820007814d8001e05320007830b8001e000e014d82fb80536160e014d8112805360736014d84ea805360a1e014d81fd80536042e014d83748053608e6014d82048134a000f044f0003c009c000f03890003c2b3c000f05d30003c001c029b014b00a6c1164029b04ab04034045605020115861b804561aae011585da8045619b20115832c80456000a0115824b804560c320115822b804560896011586ad8045611160115822a8045607da0115808e804561112011585de804560162011582fb8045604da0115812f8182201bf0497006fc186401bf044b006fc115c01bf0cd9006fc001401bf0c1d006fc110c01bf00df008ac0b74022b03b7008ac0454029b01cd00a6c359c029b0d6500a6c10f4029b03bb00a6c2254029b08e300a6c069c029b044100a6c118c029b046700a6c306c029b014d00b3c17dc02cf021900b3c064c0a3d014d866c805360cb2014d8002805361ab6014d822980536089e014d832680536092e014d860e805360886014d821f80536139a014d86b48053614ba014d85f880536128e014d825580536110a0834808ac0edc022b0cd9008ac1964022b0005008ac125c022b0619008ac115c022b044b008ac356c022b088b008ac1154022b03ed008ac0514022b0d67008ac3594022b043d008ac0454029b044100a6c2824029b021900a6c0874029b0c1b00a6c0984029b09db06b140516034a08e0808ac0e34022b0cd9008ac1964022b0005008ac356c022b0455008ac113c022b064d008ac125c022b0c1d008ac110c022b03bb008ac2254022b08e3008ac069c022b08e1008ac147c022b0d67008ac0b84022b07cd008ac10f4022b0463008ac18fc022b0441008ac119c022b0109008ac306c022b04f7008ac17dc022b014d008ac0594022b0d69008ac251c1049) (ReplayFast.packedGroup 3 0x8985e88022604fa0089813180226042e0089866880226003a008985ee8022611360089846a8022603ca0089808480226157a00898244802260d02008980448059603b2016580ab805960cf606c6800ec1d8c003b0389000ec113c003b0357000ec114c003b001d00b2c2e6c02cb067d00b2c24b40e190153808a8054e05e60153822a8054e07be0153866c8054e11e6015384458054e0e9a0153832c8054e000a0153824b8054e0c320153822b8054e0896015386b98054e0766015381388054e11e2015381748054e08a2015384628054e05160153855a8054e05360153814a8054e02a6016585a880596160e01658667805960a42016583a9805960752016581648059604b201658111822ea02a7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8981388022611e20089817680226089e008981ab8022605d20089844e8022608aa008982298022608a200898187802261aae00898326802260c920089808a8022605e6008980a9802260bea008985eb8022617b6008985c780226088e008983b1802261af60089860d80226097200898220802260c8a0089821e8022616aa0089857b8022617b2) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x89831d80226000e00898479802261116008983a6802260cb20089800280226092e0089830c8022608ae00898225802261ae6008981c4802261ab600898000802260766) (ReplayFast.packedGroup 0 0x22619b2))))))
def a9 : List (Nat × Nat) := [(3,0x35887101c80c004f0180060010), (8,0x1d58e065fa2e887101f20e406c035415a0a004c82000fe07d03880f806002c), (14,0x1ac4ba01c40bc02000fa079038815006002f010007c03a011), (59,0x35887101f80e407083541800a004c80c0042011), (68,0x1ac43880fc072030015a09e04c82100c0030), (111,0x11e08e032018009e04e012007c03b01b808002200a), (162,0x3841ac0bb0500274122085), (166,0x35887101fe0ee07203781900c004f02700fa07902400c0040011)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x89860f80226011200df86aa8037e05e600df83898037e19da00df82918037e118a00768044c18640113044b0044c305c011303310044c0ccc0113021f0044c086c011309450044c11e401130a1d0044c2864011306a90044c26040113031b0044c0f7409850077839e801de07ee007781fe801de043e0077810d801de07e6007781f7801de19b200778094801de1aaa00778179801de00b600778504801de0e7600778126801de07ca00778292801de0e3200778172801de034200778238801de0abe007783d6801de0fa200778170801de130a007783d0801de041a007780f2801de07420488800ec355c003b06ff000ec306c003b0441000ec17c4003b064d000ec3364003b0659000ec125c003b0c17000ec0cc4003b0333000ec087c003b0c19000ec086c003b0945000ec11e4003b09ab000ec30fc003b0c1f000ec1864003b0c37000ec073c003b0d3d000ec2894003b08af000ec311c003b05ef000ec2874003b01f3000ec1134003b0133000ec17a4003b0dc305144001e00020007831d8001e1aae0007824b8001e0c320007866c8001e0cb2000783938001e0c9a0007860e8001e08860007821f8001e089e000782288001e08a60007822a8001e000a000780038007605d2001d84798007608ae001d800e801de00ee008983b38022608420089813f8022607c6008982268022610c6008986be80226087a00898232802261abe00898220802261afe0089860d80226088e008982f980226167e00898453802261b0a0089832d802260ef20089819480226040a008985cc8022615b6008986c1802261176008982318022602ea008980bb802260306008983448022617e6008981dc8022614be008983f8802260b96008983db8022601be008980c78169a00ef0497003bc186400ef08f3003bc115c00ef02e9003bc336400ef0005003bc115400ef0453003bc114400ef0d57003bc196400ef064d003bc307400ef0443003bc112c00ef088b003bc356c00ef0d73003bc35e400ef074d003bc10f400ef0465003bc35dc00ef0441003bc0f7c00ef027d003bc306c00ef0447003bc17d400ef08c5003bc0a2c00ef068f003bc097400ef08bb003bc0c6400ef02b9003bc191400ef0501003bc2d5400ef0207003bc17dc00ef0b97003bc09b400ef04e1030440076089e001d824b800760c32001d831d80076000e001d84798007608ae001d81ab8007619b2001d800280076113a001d82298007608a2001d8000800761aae001d832c800760c9a001d860e800760886001d8478800760766001d81ea80076022a001d8225800761116001d8044800761ab6001d81c4800761ae6001d83a68007605ba001d803b80076003a014d8232805361762014d86ba8053617be014d85f3805361256014d83b180536097e014d813e80536043a014d812e80536118a014d8145805361af6014d83b9805360972014d84ae805360722014d8322805360a02014d8299805360652014d8175805360ad2014d80b18223a003b0153000ec0454003b0077000ec23c4003b03ef000ec0e34003b058b000ec3364003b08f3000ec222c003b074d000ec1964003b0005000ec125c003b0619000ec115c003b044b000ec35cc003b0271000ec0ba4003b0455000ec114c003b0451000ec113c003b030f000ec0f7c003b0cb5000ec0fec003b014d000ec2544003b05f5000ec2f5c003b0bdb000ec2e3c003b0447000ec1d8c003b0c1b000ec35ec003b0441000ec10f4003b001d00b2c2f7402cb01e500b2c22e41705014d83a68053608a2014d81ea8053611e2014d824b805360c32014d84798053608ae014d822a80536089e014d8462805360516014d84d3805360536014d80b280536029a016783178059e032e016780fd8059e0a1e016782808059e044601678164822ea02cb045500b2c0f7c02cb0cd900b2c196402cb000500b2c356c02cb064d00b2c125c02cb00ed00b2c2d5402cb00b100b2c18d402cb0add00b2c0e0c02cb045f00b2c11fc02cb045b00b2c1a3c02cb08b905e74054e022a0153803b8054e05ba0153866c8054e0cb2015380028054e092e0153830c8054e11e60153822b8054e0896015386b98054e1116015382288054e07aa015381d98054e04e2015384788054e08a6015386ab8054e183a015382218054e0fb2015382718054e05d6015381708054e032a015380cb8054e09aa015380a98059608ca016585d88059617be016585f1805961256016583b180596097e0165801d8059601da085a80a9c114402a703d500a9c0ecc02a7027100a9c138c02a7039300a9c065c02a7019500a9c113c02a707d900a9c07ec02a702eb00a9c0e3402a707d100a9c125c02a7061900a9c112c02a7038900a9c336402a7065900a9c001402a70d5b00a9c0fb402a7064d00a9c32d402a703f900a9c182402a7030d00a9c2b7402a7032100a9c054c02cb0bdb00b2c2f2c02cb0bd900b2c271c02cb076300b2c1acc02cb063503634054e08aa015381ef8054e0e9a015382298054e05160153812e8054e0a02015381648054e040a015382688133200ef02f3003b4045607660115847880456092e0115830c8045611e60115822b8045619b20115800280456094a0115822a8045608a2011586ab804560cb201158393804560c9a0115860e804560886011583b3804560842011581f180456089a01158431804561b020115821e804561abe011585a0804560882011586bf8045617320115860d80456088e011586c2817ca0113063b0044c23c40113044f0044c125c011306190044c001c011308f30044c115c011303570044c0ba401130cd90044c0014011304550044c114c011304510044c00040113030f0044c355c011306590044c193401130c1d0044c110c0113044b0044c222c011303890044c35cc0113074d0044c0224022b0465008ac2ec4022b0bdf008ac2f9c022b092b008ac2684022b0763008ac35ec022b08c5008ac0a2c022b04b9008ac2574022b001d008ac1404022b0bab008ac0b24022b0205008ac1ebc1705) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xdf81fe8037e07e600df84b78037e187e00df860f8037e0e4e00df80c38037e164e00df80618037e1aaa00df86118037e05e600df85628037e12c600df8632820fa00ef03e7003bc0c3c00ef073d003bc1b7c00ef079b003bc0fdc00ef021f003bc086c00ef03f3003bc125c00ef0619003bc336400ef0659003bc231400ef02d7003bc01dc01bf06f1006fc0c7c01bf09a9006fc115c01bf03dd05ac4022618320089860b8022619b20089837f8022618360089822080226087a0089839e80226003a0089843680226061e0089836f8022612de008981988022606660089810f802260436008984d5802260f36008986ab802260be200898326802260cb20089824b80226128a0089823c80226187e) (ReplayFast.packedGroup 2 0xdf824b8037e0c3200df82268037e183200df860b8037e19b200df84368037e05d200df81878037e0dfe00df860d8037e088200df821e8037e0e7a00df836f8037e1aae00df82f88037e0c9a00df832c8037e066200df81998037e043e00df810d8037e128a00df823c8037e1356))))
def a10 : List (Nat × Nat) := [(3,0x1ac43880e406002780c0030), (14,0xd621c507203841aa0c004c80c003e010), (59,0xd625d02aa03fc1fa0e4070835419e0c506002b413c09904201b80a004f02280c0022004), (68,0xd621c507e03901c20d50600278132030), (111,0x35887141fc0fd072035418009e04c81e4060011)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2f30081c15340207010f0081c116c0207068f0081c2f0c0207003b0081c040c022b0c4f008ac154c022b0a03008ac029417810103861b8040e01d2010380a58040e02c60dac8075c1e9c01d703070075c1b6401d701130075c1c8c01d7078d0075c0c6c01d704630075c263401d703d90437401de183e00778457801de186e007783a8801de182e007785df801de0dbe00778621801de0f5200778486801de178e00778044801de071200778199801de0e0200778497801de0c9a0077866c801de0cb20077824b801de0dda0077823c801de08be00778198801de0f4e007783a5801de0bee00778083801de0a9a00778087801de00ee00eb822d803ae060600eb8347803ae120a00eb85e1803ae014a0bc08044c30dc011301390044c05440113016d06d6401de115e007785e3801de19b20077832c801de0c9a0077818f801de021e0077822d801de0d1e0077811d801de17860077803b802260c12008982868022604d6008980d180226117a008982c6829aa00ef08e9003bc091c00ef05fb003bc213c00ef02fb033a400761aae001d866c800760cb2001d845a80076183e001d860b800760666001d81988007605fe001d824b800760c32001d8326800761832001d81878007612de001d837f8007607e6001d810d80076043e001d81fe8007607f6001d81fb800761836001d861b800761356001d84a2800760882001d8130800760f6a001d822f8007608f2001d821e800760be2001d839e80076115e001d836f80076003a00778225801de07ce00778687801de011200778226801de0e76007786e1801de1a76007780bb801de00a600778197801de030e0077824c801de09f6007784b2801de0ebe0077822b801de04a20077838f801de16be0077855b801de086a08788029c0f9c00a703f70029c0fec00a7030f0029c125c00a706190029c193400a7055b0029c157400a703290029c217c00a704fd0029c0b6c00a702a50029c115c00a7045b0029c04ec00a701590309400761aae001d866c800760cb2001d845a800760dfe001d860d800760882001d821e80076183e001d817f80076186e001d82f880076115e001d839f80076061e001d860b800760e7a001d836f800761376001d84b7800761832001d8198800760666001d810f800760436001d84d5800760f36001d832680076092e001d84a28007608f2001d81fb800760c32001d800e8014e089a005380c28014e1b86005383cc8014e02ee005386388014e13f6005386098014e039a07da800ec355c003b0cd9000ec1964003b08b5000ec1bfc003b0c1b000ec1104003b043d000ec307c003b02ff000ec30dc003b05f1000ec22bc003b073f000ec0c3c003b0c17000ec1cf4003b06df000ec26ec003b096f000ec3064003b0331000ec0ccc003b021f000ec086c003b09ab000ec1e6c003b0261000ec125c003b0619000ec311c003b049f000ec3484003b01cd000ec0cbc003b0457000ec1cec003b0d35000ec21e4003b05e9000ec001c003b0d3b000ec1d6c003b00a5000ec17ac003b09f706094001e067a000781c48001e06620007802a8001e0296000780b18001e1076000786d3829a20003063b0000c355c000304970000c186400030cd90000c19640003064d0000c3064000300010003c0c3c000f0007000ec0cc4003b0333000ec305c003b0c1f000ec30fc003b096f000ec1bfc003b03f3000ec086c003b021f000ec0ff4003b03fb000ec0fdc003b0c1b000ec26ac003b0945000ec1104003b0479000ec10f4003b05f1000ec1cf4003b079b000ec1b7c003b001d0029c1cfc00a700770029c0ba400a7086d0029c017400a70d550029c287400a707130029c138400a703e50029c037c00a709650029c1bc400a7031f0029c26a400a7054f0029c115c00a7031b0029c2adc00a704c30029c21d400a7099f0029c0f5c00a702ab0029c150400a70c650029c17ac00a7005304214037e0c9a00df866c8037e0cb200df824b8037e08f200df81f98037e0c3200df860c8037e089600df850c8037e0d5200df865f8037e130200df818d8037e098600df843a8037e07b600df81558037e0bde00df808181b1a00ef030f003bc305c00ef06df003bc355c00ef06ff003bc306c00ef0441003bc17c400ef043d003bc193400ef0cd9003bc196400ef0497003bc0cc400ef0333003bc087c00ef0c19003bc086c00ef0945003bc11e400ef03f7003bc0fec00ef03fd003bc0fcc00ef096f003bc307c00ef0619003bc30dc00ef09bb003bc098400ef0077006fc0f9c01bf0d0f006fc113401bf0dc3006fc022401bf09fb006fc04bc01bf0177006fc287401bf04fb006fc1bc401bf0329006fc0c7c01bf055b006fc15ac01bf0187006fc0c9401bf0457006fc21d401bf031b006fc153c01bf0661006fc03ac14d1008980d480226039a0524803bc1bfc00ef0c37003bc355c00ef0c1b003bc110400ef05f1003bc0cc400ef0333003bc087c00ef0c19003bc086c00ef0945003bc305c00ef030f003bc125c00ef0619003bc336400ef0659003bc193400ef044b003bc01dc0113044d0044c061401130dc30044c2864011301810584401de092e0077830c801de08960077860f801de0dfe0077861b801de04c20077860d801de08820077821e801de0c9a0077866c801de0cb20077860b801de066200778199801de043e0077860c801de0436007784a2801de08f200778393801de188e00778690801de093e007780e6801de08ae007784c0801de143a0077839d801de0712007780a8801de02da007783a2801de1b4e0a68800ec1bfc003b0c1b000ec1104003b043d000ec1cf4003b0d57000ec17c4003b064d000ec3364003b0659000ec125c003b0c17000ec0cc4003b0333000ec087c003b0c19000ec086c003b0945000ec11e4003b09ab000ec0fdc003b03fb000ec25bc003b0c3f000ec307c003b03ed000ec1864003b001d003bc21b400ef0089003bc0f9c00ef0077006fc037c022b0457008ac33b4022b03dd008ac1894022b05db008ac0acc12c9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x778198801de0f4e007783a0801de11960077830c801de183a00778221801de087e0077803b8022608ae0089816c8022611ea0089813b8022600f60089830780226060600898694802260d06008980978022601d6008982a6802260e960089818f80226021e0089847480226048e0089822d80226055a0089842780226083204fe803bc307c00ef08af003bc2f1c00ef0333003bc30dc00ef0701003bc24bc00ef064d003bc336400ef0659003bc125c00ef0c17003bc1bb400ef0479003bc117c00ef0c43003bc1ea400ef0bbf003bc243400ef0751003bc1b7c00ef0331003bc1e9c00ef0741003bc10f400ef0c1d003bc110c00ef0089003bc03ac00ef074b003bc17dc00ef00770081c041c0207) (ReplayFast.packedGroup 2 0x11308e90044c091c011302450044c0ab40113084f0044c1e1c011304ff0044c10640b610077860f801de115e0077861b801de1b56007785e3801de066600778380801de125e00778326801de19b20077832c801de092e0077860b801de0dda0077823c801de08be00778621801de0f52007785df801de121a007783a8801de0dbe))))
def a11 : List (Nat × Nat) := [(0,0xd620e406002780c0030), (3,0x197438a11f06a82000fa079038808003a019), (14,0x35883901c20d50600278062010), (41,0x72d35885f81fa0e106a831415a08003f81b80bc03e), (59,0x1ac438a0ff07703901c20d406002c015a09e04c82000fa010), (68,0x8003fc1f20ee07083781ba0cf06683141600ad), (111,0x35897e02e010007e03901aa0cc0640314180064028013c060011), (117,0x65f2fd17442e00e1068032418a0b0056826410007d03881b809e045)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4688011c125c004706190011c112c004703890011c305c004707510011c1b7c004706ed0011c117c004707a90011c26ec004703330011c0cc400470cd90011c196400470c1d0011c110c0047043f0011c008c020f01250083c2974020f0107009cc1a0c02730307009cc058c02730da7036c40496182e0125805c804960ce607468083c3364020f06590083c17dc020f01070092c1d2c024b0c170092c1d44024b06df0092c1934024b04970092c1bb4024b04790092c0cc4024b03330092c1e9c024b07a90092c307c024b0c1d0092c110c024b043f0092c2974024b06830092c04bc024b014b0092c058c024b054d0092c36a4024b010f0092c2ff4024b068f022d4008e183e0023860b8008e06660023860e8008e0046012584868049608ce01258613804961a1609f88090c355c02430cd90090c1964024308b50090c305c0243079b00634040e1aae0103866c8040e0cb20103845a8040e183e0103800e8040e06660103817f8040e15b2010380e68040e1376010381308040e00920103860b8040e092e0103830c8040e1836010382208040e087a0103839f8040e0e760103803b8040e10f2010382f48040e0046010380798040e08ae010384c08031a01e707b50079c098401e708cb0079c0f6c01e700f30081c0fac0207048b0081c09cc0207086f0081c0a8c09d100f38130803ce035600f3847e803ce0f7e06008063c125c018f06190063c112c018f073b0063c0d8c018f073f0063c355c018f0cd90063c1964018f08b50063c305c018f0c190063c0d74018f00b90063c27ec018f06df0063c03cc018f0d010063c3414018f0121037e402e6064e00b9819e802e6092e00b9830c802e6089600b981b1802e6066200b9802b802e600aa00b980a5802e602c600b986ca802e60d2200b98334802e60dd600b982b7829ba00ef0c1f003bc305c00ef0333003bc27e400ef020d003bc08441a8d004986ab8012619b20049832c80126116a0049860f80126003a004984658012606660049817f80126092e0049830c8012601720049845780126186e004985df801260e0200498024801de00ee00c782268031e022a00c780638040e0396010384f48040e050e0103830580faa018f0bbf0063c305c018f0c370063c1d44018f06df0063c1ea4018f0d4f0063c1174018f03330063c307c018f07010063c24bc018f07410063c10f4018f0c430063c232c018f04970063c1864018f0cd90063c1964018f0c1d0063c110c018f043f0063c2f1c018f01030063c0cbc018f01870063c2aec018f0c890063c3494018f04570063c0fac018f0bbd0063c0c5c018f027b0063c230c018f06830063c1074018f05ed0063c2654018f00c70092c00f4024b09990092c0ca40b75010381958040e182e010383a88040e0dbe010383d48040e183e010384658040e092e0103830c8040e19b20103832c8040e1b9a010380bb8040e0306010383418040e05e6010383028040e142a0103813a8040e15f201038083817da00ef0d57003bc336400ef0659003bc22d400ef0c1f003bc0bfc00ef001d003bc02e400ef08af003bc2efc00ef0c17003bc30dc00ef0751003bc1b7c00ef064d003bc125c00ef06ed003bc11e400ef0049003bc1ea400ef0d4f003bc117400ef0333003bc1c0400ef092f003bc0cc400ef07a7003bc310c00ef08cb003bc186400ef0c1d003bc110c00ef043f003bc0cb400ef087b003bc283400ef00d9003bc0b5c00ef0303003bc2f1c00ef0abb003bc322400ef0d25003bc2ef400ef0317003bc09ec00ef08c3003bc1a0c00ef05ed003bc015c00ef00e9003bc031c00ef003d003bc039c00ef05bb003bc1bcc00ef0329003bc005400ef04c5003bc121400ef02b7003bc02ec0d8d004986ab8012619b20049832c80126116a0049819980126183e0049800e8012605fe0049805c80126115e0049861b801260e0200498497801260e820049821e80126177e0049862180126182e0049819880126092e0049830c80126183a0049822180126087e004982258012600ee0049822680126030a0049808b8012602060049822b8012607ba0049813b80126022a004986e6801260092012580c0804960d1a012580758049613d2074a808ac0c0c022b00af008ac24141781004986ab8012619b20049832c80126116a0049860b80126092e0049830c80126089a0049808b801260896004980c28012618320049851c80126183e0049817f80126115e004983d4801261a9e004983a8801260dda0049821e801261196004981998012606620049860e801260886004986e6801261926004980bb80126030200498179801260092011582ac8045601d6011582198045605d6011583a580456095e0115812380456048a011581e380456079604ce8081c125c020706190081c112c02070cd90081c19640207044d0081c061402070c1f0081c355c020700b90081c22bc02070bbf0081c306402070c170081c28e402070c370081c1ea402070d4f0081c0ccc020707010081c24bc020707510081c1bb402070c430081c3074020704430081c10fc020703270081c148c02070aeb0081c349402070bc70081c324c02070cd70081c0c0c0207090505e0402e6176a00b982f8802e61a5e00b9860d8110200ef0d57003bc336400ef0659003bc22d400ef0c1f003bc21ec00ef032d003bc125c00ef0619003bc112c00ef001d003bc232c00ef0c17003bc0ccc00ef0331003bc0bfc00ef064d003bc307400ef0443003bc10fc00ef08af003bc30dc00ef0c43003bc2efc00ef06ed003bc1c0400ef0751003bc1ea400ef07a7003bc36ac00ef06df003bc243400ef0479003bc24bc00ef0bc7003bc01dc0173032f005cc049401730981005cc06240173007b005cc183c01730855005cc0f7401730277005cc0c0c01730683005cc03a401730089005cc0fac01730bbd005cc10c4017306c9005cc0c5401730405005cc1b1c01730775005cc2a34017304c5005cc02e4020704ad0081c0c94020700e70081c16f4020700c90081c01940909) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1070068c0fac01a305f30068c240401a301130068c20ac01a30da70068c0c5401a300d10090c0d34024307750090c257c01cd0107816c8041e04c2010784658041e0356010780448041e0c02010782938041e05c2010781898041e04d2010784b38179a01f3033d007cc0d8c01f307a9007cc1d4401f30dcb007cc2c0401f30029007cc15c401f300f903094008e1aae0023866c8008e0cb20023845a8008e182e002383a88008e0dbe002383d48008e0dda002384dd8008e183e002381998008e0662002383268008e092e0023860e8008e08860023821f8008e02420023821e8008e0046010783438041e1856010784868041e0542010780748041e0296010780b18041e1b3e010786d08041e19e6) (ReplayFast.packedGroup 2 0x1a302d90068c305c01a307510068c1b7c01a3064d0068c125c01a306ed0068c11e401a303310068c0ccc01a307a70068c1ea401a304470068c307c01a307b50068c26ec01a302610068c186401a3044b0068c232c01a3073f0068c1e6c01a30d030068c0cf401a300570068c015401a300e90068c058c01a3))))
def a12 : List (Nat × Nat) := [(17,0x1ac4cbe0ff07e03901a80d006002b413c09c04c024410808003c80f806201f), (36,0x35883901c20c004f0264062010), (59,0x32f07141fe0e4068030015e0ad048807c03a019), (92,0x1ac438a11f07f83f01c80d406002b4100079010007c03a019), (99,0xd625d007f83f01c80d406002b413c09c04c02000f203e018808003e00e), (104,0xd6265f2e807141fe0fc07c83b81c80e106a02c015a09e04c024410808003880f803e01d), (121,0x3e41c80e106a033c18a0b005682a4122084), (124,0x358997caa81c508e04600fa029010007c03a019), (129,0x1ac4cbc0ff07e03901c20c0056827812208401f00c403e010), (131,0x35883fc1f20ee070835019e0cd06282c015a09104701780a803e010007c03200e), (138,0x39019e0c005802b412008403f80fc03e010), (146,0x6b10e283fc1f80e406a030015a08003c815007c02000f807403200e)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x80d0083c011c020f04590083c17ec020f01a10083c23940905010381f28040e0e96010382fb8040e050a010380d88040e0ba6010382418040e0296010381778156200b30d57002cc336400b30659002cc22d400b30023002cc30dc00b30751002cc305c00b30bbf002cc1b7c00b30c43002cc1ea400b3090d002cc1c0400b30741002cc10f400b30c1d002cc110c00b3043f002cc012400b3068b002cc007400b30c1f002cc0bfc00b30497002cc186400b302f1002cc0164020704e10081c160c020700fd0081c115c020705810081c02e4020701250081c344c020709050081c1ff402070bc10081c0be40207075b0081c0294020704ad0081c2f0c020703bd0081c0f7c168100fd860f803f6066600fd816c8261a00470d570011c3364004706590011c22d400470c1f0011c21ec004704970011c18640047044b0011c01240047001d0011c305c004703330011c0cc4004702ff0011c306400470ad90011c0984004709bb0011c073400470023007ec0b7401fb05d5007ec130401fb0701007ec1b4c01fb0c25007ec25b401fb0c1b007ec06d401fb045d007ec110401fb0879007ec10f401fb092b007ec1cf401fb073b007ec034401fb09f3007ec0cf401fb0057007ec03f40207032f0081c260402070cb10081c0f6c020707710081c1b34020708c90081c082c02070a8d0081c304c020702c70081c16d40bd900fd86ab803f619b200fd832c803f6116a00fd860b803f6004600fd84dd803f60e0200fd860d803f6088200fd821e803f6125600fd839e803f605ba00fd860c803f6066600fd860f803f604c200fd817f803f60da600fd80da803f601a200fd800e803f615b200fd80e6803f60e7600fd84f9803f610f200fd8198803f60baa00fd8260803f612da00fd822e803f605ce00fd843d803f6092e00fd830c803f6089600fd8024803f6018e00fd822b803f605b200fd847a803f607b600fd83b8803f60d9a00fd8464803f6041600fd8546803f6182600fd8163803f60d4e05ec8011c355c00470cd90011c1964004708b50011c307c0047001d0011c0ccc004702ff0011c2b64004701cd0011c125c004706190011c112c004700490011c305c0047064d0011c3074004704430011c10fc004707b50011c008c01fb073d007ec1a2401fb0783007ec2fcc01fb043d007ec110401fb0c1b007ec1bb401fb0479007ec03f4020704570081c260401a500fd860f803f604c200fd843d803f6119600fd8199803f605fe00fd816c803f601e600fd843b803f601fa010382148040e04e6010384808040e102a010382938040e0806071c807ec0b6401fb0c1f007ec1ed401fb0261007ec0ccc01fb074b007ec06ac01fb0089007ec180401fb0527007ec127401fb08c1007ec0e7401fb0239038e4034e182e00d381988034e066600d383d38034e06c600d384dd8034e071200d38069803f6060e00fd836c803f601fa010380898040e1b4e010380b08040e02da0103829c8040e0f1a010381728040e08c6010380cd8180200470d570011c3364004706590011c22d400470c1f0011c1ed40047001d0011c0ccc004702ff0011c2b64004701cd0011c125c004706190011c112c004700490011c3074004700230081c0c0c020708f50081c288c020704570081c2604020700d10081c01440207043d0081c21dc020704410081c119c020700ab0081c0294020704690081c27dc1829005181c4801461376005181998014606620051839f801460e76005181ae80146067a005181b18014601a600518183801460db2005186d38014602c2005180af801461a0e005182e68014600a2053a8069c0d7401a709bb0069c1d2c01a705f70069c06ac01a700f50069c174c01a706010069c051c01a702e1029e40346183600d1843c803460bd200d1865080346014a00d182f58034613ee0c128011c355c00470cd90011c1964004708b50011c307c004707b50011c0074004703330011c0bfc00470ad90011c0734004709bb0011c21ec004704970011c18640047044b0011c0124004708cb0011c305c00470c1d0011c110c0047043f0011c040c004704470011c1d44004707a90011c008c01a3032f0068c260401a30cb10068c03cc01a300d10069c10f401a708770069c118c01a704410069c235c01a702110069c305401a704690069c0d8401a703530069c034c020f0cff03434034e183a00d382348034e068a00d381b08034e0f5200d383a88034e0dda00d3860b8034e066200d3824b8034e1a2600d3801d8034e012600d3804e8034e0bba00d380ab8034e110e00d383ba8034e121e08128068c1b7c01a307b50068c2b6401a301cd0068c098401a304970068c186401a3044b0068c232c01a3092b0068c1cfc01a3073b0068c1e6c01a303630068c041c01a303eb0068c17cc01a302730068c240401a300fd0068c149c01a304030068c211401a3025b0068c0b9401a3022f03004008e0206002386ab8008e19b20023832c8008e116a0023860f8008e0f6a0023800e8008e06660023817f8008e15b2002380e68008e1376002381308008e10f60023824b8008e0c32002382258008e0092002384658008e183a002382218008e087e002380118034608ae00d1816c8034601e600d180688034e0d0e00d3839d8034e087a00d3843b8034e088200d3846b8034e19fe00d381b08305201a302ff0068c355c01a30cd90068c196401a308b50068c0ccc01a30c1f0068c007401a304970068c186401a300490068c098401a30ad90068c073401a301030068c008c01a304570068c03cc01a308f50068c0b6401a3064d0068c305c01a306ed0068c11e401a3045f0068c0cc401a307a70068c1ea401a307510068c1ed401a309bb0068c21ec01a3044b0068c232c01a30c1d0068c110c01a303630068c034401a7043d0069c21dc01a704410069c344c01a70d0b0069c235c01a702110069c034c0243009d0090c04bc02430c150090c301c0243054d0090c00ec024308110090c0c7c024301130090c116c02430be10090c08ec1081) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4580198011601fa0045858c8011608ae004581c480116020600458090801160ab2004580228011e05de004785108011e120a004785e18011e059e004780218011e008e0125822c804960bf6012582f68049611ca012581208140a0243014b0090c058c1b350045866c801160ffa004581dc8011617820045861b801161aae0045832c80116116a0045819980116066200458183801160db2004581ae801160ea20045860b801160dbe00458621801160f5200458486801160e02004583768011605fe0045832680116092e004582ac80116020e004585e1801160d2e0045822c801160f7200458022804860eea012182f68048615a601218301804860d8e012181e1816a2020f02ef0083c0f94020f) (ReplayFast.packedGroup 2 0x45800e801161aae0045866c801160cb20045845a80116186e004583a88011608ba0045860b80116177e0045836f801161886004583d480116121a0045838080116183a0045822180116087e00458024801160d16004583a080116183e004584658011606660045817f80116092e0045830c8011605e6))))
def a13 : List (Nat × Nat) := [(17,0x1ac41fe0fc07203841800ad04f0244062010), (34,0x1ac41fe0e4070830015a09e04e824010007d01f00c4042010), (40,0xd6265f2e807141c20b00568278138098048823810007d03c81c407e01f), (44,0x35883fc1f80e4070830015a09e04000c403a010), (104,0x197818a0c005702b413c09103880fc06201f), (105,0x65f2fd174438a0e105802b412208e04001f40f20710370074032014), (126,0xe283fc1f20e40708350140084), (131,0x358955023c0e1056828013a08402f015007602f00f806c032004)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x458198801160c9a0045860e80116008a00598376801660ea2005983d4801660f4e005986538016608be0059858880166194a0059822b8016602ee005980c08016601e600598150801661256005986198016610ee005983c680166063e0059808980166021e005986168016608b6005980d58016603ce084e8022c0bfc008b0d570022c3364008b06590022c22d4008b03330022c307c008b001d0022c011c008b09bb0022c0984008b00230022c3064008b0c170022c28e4008b04970022c1864008b044d0022c045c008b044b0022c0614008b00490022c306c008b04410022c10f4008b092b0022c1cfc008b073b0022c0d8c008b033d0022c011400b300f3002cc21e400b305ef002cc27e400b30359002cc016400eb079b003ac34dc00eb09fb003ac03ec00eb0057003ac015400eb05710580401660e76005981b180166182e005981998016606620059805980166016a005985888016602ea005980b980166086e005985718284a008b03330022c307c008b00470022c306c008b04410022c10f4008b073b0022c1ed4008b09bb0022c2b64008b044d0022c115c008b0ca90022c3704008b05eb0022c32ac008b0c6b02f44008e092e0023830c8008e0896002380248008e003a002386ab8008e19b20023832c8008e116a0023860f8008e182e002381998008e05fe0023860e8008e08860023843d8008e0046004585da8011608ca004582f8801161762004585d98011608820045860d801160e02004583a8801160f520045836f801160f3600458023801161372004585488011617be0045802280166065e005984c080166196200598685801661a26005984268016600ae0059804e8016607b60059802c801d617c6007583c8801d60546007580cd801d6079a0518802cc305c00b301bf002cc0c0c00b3033d002cc17c400b30441002cc306c00b30c1f002cc307400b3078f002cc11a400b3020b002cc2a3400b30c01002cc0ca400b3003b002cc16d400b30097002cc1dd400b30347002cc03bc1311004586ab8011619b20045832c80116116a00458011801160be2004582208011618360045838080116003a004580248011605fe0045819980116183e004585da80116008e004582c18011617be004583da8011604c2004585d98011617620045843d80116092e0045830c801160896004580228016606060059847a8016608ae005982c08016600b200758501801d614420075855f8315a00b30389002cc0c0c00b3064d002cc336400b30659002cc125c00b30d57002cc22d400b30c17002cc17c400b30441002cc306c00b306ed002cc11e400b30331002cc0ccc00b307a7002cc307c00b3087b002cc307400b3084d002cc2eac00b30075002cc02ac00b300a5002cc11a400b30c01002cc0f4c00b30cdf002cc0164016f0307005bc1b64016f0113005bc369c016f016d02a640166077a0059860b801660dda0059823c801660e020059860f801660e96005982fb80166143e005982e980166060a005985768016612ea005983638016603fa005981928170a008f01cd04be40116182e004586ab801160be2004582208011618360045838080116183a004582218011608ca004583d4801160f36004585d8801160ea20045836f80116092e004583768011608be004584958011617660045830c8011608960045860f801160666004581988011619b20045832c801161832004584dc8011617be004584fd8011600ae0045802a801160296004580b18011601f2004586d180116175e0045822b8011605b20045847a80116008a004785f18011e0db2004783c88011e06460da68022c355c008b0c170022c06fc008b012f0022c03a4008b033d0022c17c4008b04410022c306c008b07510022c1b7c008b045d0022c1934008b0cd90022c1964008b04970022c1bb4008b04790022c0cc4008b03330022c1e9c008b0c1d0022c110c008b04650022c307c008b0c190022c02f4008b078f0022c1534008b04690022c043c008b020b0022c2a34008b045b0022c3004008b02c70022c1a9c0bd9002386ab8008e19b20023832c8008e116a0023860f8008e10f6002380248008e003a002384658008e182e002381998008e06620023824b8008e0c32002383268008e183a002382218008e087e0023801180116186e0045862180116177e00458345801160dda00458380801160ea2004583d4801160f4e00458486801160dbe0045822f8011608f20045849780116008a004781978011e1302004780968011e0c0e004784c38011e1962004780868011e0616004784608011e04d2004782708011e0606004781508011e0db20047811c8011e0bce0047802a8011e01d20047830a8011e016e0047834a8011e054e004780738011e090a004780678116a008b0d570022c3364008b06590022c22d4008b03330022c307c008b001d0022c008c008b0c370022c1c04008b092f0022c2efc008b02ff0022c3074008b04430022c10fc008b00590022c1a34008b00450023c0c0c008f09050023c1ff4008f0bc10023c0ee4008f00ab0023c0294008f04ad0023c2f0c008f03bd0023c2cbc008f06970023c2b440a410045801180116183a0045822180116087e0045802c801160d1a004586ab8011619b20045832c80116116a0045819980116183e0045800e80116186e0045838080116125e0045832680116092e0045860b801160dda0045823c801160ea2004585df801160dbe00458621801160f5200458486801160662004583d380116009200458345801160c3200458225801161196004580228011e0542004780978011e008e0103822b8040e05b2010380968040e0c0e010381858040e0626010384608040e04d20103836c8040e0472010382f38040e0c2a010384b38040e063e0103806281532008f01630023c052c008f00e90023c30dc008f07510023c1bb4008f07410023c307c008f0c170023c0ccc008f03310023c3364008f06590023c1934008f04970023c3074008f04430023c367c008f0da10023c33cc0959) (ReplayFast.packedGroup 3 0x557003ac015c00eb0055007c4016607ae00598175801660052005980fe80166056a05e68022c0bfc008b0d570022c3364008b06590022c22d4008b03330022c307c008b001d0022c011c008b09bb0022c0984008b00230022c3064008b0c170022c28e4008b04970022c1864008b044d0022c045c008b044b0022c0614008b00490022c011400b305d5002cc130400b30701002cc1b4c00b30c25002cc2ca400b30c1b002cc0b9c00b30177002cc110400b3043d04fd401161aae0045866c801160cb20045845a8011613760045860f80116003a004581998011605fe0045856c8011600460045860c80116182e0045851c80116092e0045830c80116089a0045808b801160896004580c2801160092))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3330022c0bfc008b0c1d0022c0984008b09bb0022c011c008b00450028c0c0c00a30dc30028c02a400a300af0028c02b400a309f90028c1c0400a307510028c1ea400a30bf90028c2e9400a30c050028c119c00a30ba90028c30c400a307b50028c0ef400a309f70028c28ec00a3043d0028c17bc00a3090d0028c014400eb0457003ac016400eb) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xd570022c3364008b06590022c22d4008b00230022c3064008b0c170022c28e4008b04970022c1864008b044b0022c1134008b01850022c0124008b001d0022c307c008b) (ReplayFast.packedGroup 0 0x8b))))))
def a14 : List (Nat × Nat) := [(17,0x6b107f83f01c80e10600278062010), (34,0x1ac41f80e4070830015a09e04880c403e010), (35,0x7203841a80cf06282c013a091), (44,0x1ac41f20d405f02dc16405401b007c032017)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17d0059c0604016700b3005bc115c016f02db005bc03cc016f00cb043b402ce087a00b386ab802ce19b200b3832c802ce116a00b3860b802ce022e00b3860f802ce0f6a00b384dd802ce066600b3860e802ce015600b38059802de08d200b78348802de0f1600b7801e81baa01670d570059c3364016706590059c22d401670c1f0059c22fc0167043d0059c1104016707b50059c0ccc016702ff0059c193401670c1d0059c110c016700970059c31ac01670c670059c118c01670c150059c0bec016701e70059c1e340167003b0059c126c01670385022d402ae087a00ab817f802ae08ce00ab843b802ae106600ab804b811a201070d570041c3364010706590041c22d4010707a90041c1d44010706ed0041c305c010704970041c18640107044d0041c045c01070c1f0041c1ed4010702ff0041c0ccc0107001d0041c011c010709bb0041c098401070ad90041c008c010700490041c232c01070c1d0041c306401070dc50041c34c401070d3b0041c115c010701770041c0b6c010700f30041c032c01070d1f0041c3734010705ef0041c020c0bf1006986ab801a619b20069832c801a6116a0069800e801a600920069860f801a604c2006984dd801a605fe00698199801a6008e00698013801a600ea0069860c801a6182e0069851c801a6092e0069830c801a6089a0069856c801a600460069860d801a608820069821e801a60e7600698034802ae08ae00ab816d802ae01e600ab8065821e200d30c1b0034c110400d3043d0034c355c00d30cd90034c196400d308b50034c305c00d301170034c307c00d307b50034c26ec00d303330034c0cc400d302ff0034c306400d3035d0034c370400d305eb0034c025c00d305ef0034c21e400d300690055c31ac01570c130055c0d7c015700a50055c341412e500a5801d8029606be00a5849580296182e00a5819880296014a00ab8486802ae1a6200ab869d802ae06ee00ab80bb802ae123e00ab84138184a014b0c170052c0ccc014b03310052c02d4014b04370052c05d41641009783f18025e091600978550813ba00eb0c19003ac305c00eb0a39003ac125c00eb0619003ac113400eb0c1d003ac110c00eb043f003ac1cfc00eb0a5d003ac2fd400eb043d003ac110400eb0c1b003ac1d4400eb07a9003ac373400eb090d003ac05dc0d05002786ab8009e19b20027832c8009e116a0027860f8009e0f6a0027817f8009e06660027800e8009e008e002784dd8009e04c2002780118009e0092002784658009e182e002781988009e092e0027830c8009e0c9a0027860e8009e10f6002785068009e05ae002784e18009e07d6002785578009e08ae002780228009e0dda002783a88009e0f52002783d38009e1a660027823c8009e0dbe0027812d8009e06120027803a8009e06ba0027803b8009e087a002780288009e0882002785018009e1442002786858009e08d2002785228009e182a002786158009e1086002780138025e068a0097838a8025e121a009780498025e011a009781728025e033e009780a08025e08b2009783c28025e008600978039816e200ef07b5003bc011c00ef0261003bc232c00ef073b003bc340c00ef079b003bc0cf400ef0057003bc015400ef00e9003bc330400ef00e7003bc149c00ef095f003bc0c5c00ef0613003bc24f400ef05bb003bc1bcc00ef0329003bc0b9400ef0a8d003bc29140c01007586ab801d619b20075832c801d6116a00758199801d6003a00758011801d605fe0075816b801d61386007581f5801d6060e00758198801d600920075860f801d60f6a00758022801d60db2007583d4801d60ea200758376801d6155e00758506801d610f600758023801d6137600758130801d611960075860b801d6183a0075839f801d617ea0075821e801d6088200758689801d600ae0075804e801d6029600758028801d6140600758510801d608d20075860a801d60efe00758408801d606a208648028c0bfc00a302d70028c270c00a30c1d0028c21dc00a3048b0028c13bc00a30aa10028c14ac00a30b2305204011605fe0045816b8011613860045860f80116141a0045843d801160666004580238011604c20045846580116182e0045860d8011608820045821e801160e7e0045839d8011600ee0045843c80116091600458277801161542004586a38011616460a408011c01240047001d0011c355c00470cd90011c1964004708b50011c307c00470c170011c0ccc004702ff0011c125c004706190011c3074004704430011c112c004700230022c1134008b01850022c011400a30bb50028c119400a305f10028c2ec400a300470028c24ac00a3073b0028c110400a309b90028c306c00a306ed0028c1c0400a307510028c1ea400a30c930028c0c0c00a300a90028c02bc00a300ad0028c241c1755004586ab8011619b20045832c80116116a0045860b80116092e0045830c8011600460045822680116022e0045822580116030a0045802480116003a0045860f801160666004581988011605fe00458326801160c960045860e8011608860045821f80116008a005185df801460e7a00518399801460d120051813080146008e0051821e80146091e005183c18014608820051860d801460dda00518380801460f4e0051822f801460f6a005180698014608ae005180798014617de0051843b8014613f200518181801461b9a005180c0801460f1a0051818f8014602260051808780146179a0051822d801460356005180f38213a008b0d570022c3364008b06590022c22d4008b0c170022c125c008b06190022c008c008b044d0022c045c008b044b0022c0614008b00490022c307c008b001d0022c232c008b03330022c0bfc008b0c1d0022c110c008b043f0022c3064008b0a390022c011400a307410028c30dc00a30c430028c1a2c00a3043d0028c1c0400a307510028c24bc00a301150028c373400a301770028c0a8400a302f30028c1de400a304330028c239400a302850028c17ec00a30bbd0028c044c0951) (ReplayFast.packedGroup 4 0x13c0bfc004f0d570013c3364004f06590013c22d4004f03330013c307c004f001d0013c011c004f09bb0013c0984004f00230013c0f9c004f00490013c232c004f0c170013c0cc4004f04970013c1864004f0c190013c009c00d3038b0034c175400d304c10034c1c0400d303990034c069c00d303bb0034c1b4c00d303950034c309400d3096d0034c306c00d304cf0034c06d400d3024f0034c110400d305e90034c23b400d3093b0034c21e400d3043d0034c16a400d309f70034c2adc00d30a370034c0c0400d305eb0034c165c00d304570034c015400d300930034c052c00d301770034c26bc00d30a770034c0c4c00d300f10034c113400d307a302f34009e05fe002786ab8009e19b20027832c8009e116a002781998009e183e0027800e8009e008e002784dd8009e04c2002780248009e182e0027824b8009e0c320027860c8009e004e00698226801a614720069803a801a600d200838041802ce185600b3839d802ce054200b3821e802ce02ee0dcc8041c125c01070d570041c3364010706590041c22d4010700690041c1bb40107045f0041c305c010703310041c0ccc010707a70041c0074010700490041c307c010702610041c26ec010702ff0041c011c010700270041c01d401070c190041c28e4010706190041c113401070ad90041c008c01070c1d0041c020c0167043d0059c3734016701730059c05dc0167))
def a15 : List (Nat × Nat) := [(17,0x35883f01c80e10600278062010), (19,0x35883901c20c0056827812208001f00c403e010), (34,0x32f07141fe0fd07203841a80c0056827813009104701c406201f), (40,0x17441fe0fd07703901c20de06a034018a0c005f82b815a09e04882380e2031), (58,0xd621c507f03841a80d0060027013008001f008003e018), (59,0x1ac4ba010007f83b81c80e106a033c1920c5058027813009104201b80bc054028013c09403e01c0080032004), (75,0x3f41c80d4068031416e0b005682a412208e), (82,0x1ac4ba01c5072035013c09804202000fe079038815007c03b010007c03a019), (85,0x31b17441fa0e406a034018a0ae056824411c08003f81e40e204f018808003e019)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x73f0015c0d7400ed002780118009e002a002781978009e05fe002784e18009e1aae0027866c8009e0cb20027845a8009e06660027860f8009e003a002780238009e1376002781308009e07ce002780248009e11960027860b8009e06620027824b8009e0c320027860c8009e1836002782208009e087a002784958009e0e7e0027839d8009e067a00278013800ae0716002b816e800ae0982002b81cc800ae034e002b81dd800ae0da6002b81ca800ae121a002b84b6800ae099e002b80da800ae049e002b836f800ae11da002b8068800ae10f2002b849d800ae148e002b82d4800ae156e002b84fb800ae00aa002b81e2800ae08ae002b82f5800ae0b2e002b8350800ae0bc2002b80c3800ae0626002b845e800ae0f46044c8013c306c004f0d570013c3364004f06590013c22d4004f0c1f0013c0074004f03330013c0bfc004f0ad90013c0054004f032f0013c008c004f00490013c125c004f06190013c1ed4004f00450013c1134004f01870013c115c004f00f30013c032c10f10015801180056003a001586ab8005619b20015832c80056116a0015860f8005606660015817f80056183a0015801380056177e0015839e8005604c20015821e8005608820015860d800560e02001583da8005600660015800a800ae0606002b84fc800ae175a002b843b800ae012e0cac800ac125c002b0619000ac00cc002b044d000ac009c002b073d000ac10f4002b0441000ac306c002b0049000ac3074002b0443000ac10fc002b02ff000ac355c002b0cd9000ac1964002b08b5000ac0ccc002b0c1f000ac0074002b0bbf000ac011c002b0783000ac192c002b0733000ac123c002b0261000ac2b64002b0b9d000ac1a24002b0023000ac3734002b0175000ac05cc002b017b000ac01a4002b09f9000ac0054005704570015c0b6c01950015860f80056117e0015860b800560e7a0015821e8005608820015860d800560ea20015824b800560c320015822680056128600158380800560f6a001583268005619b20015832c800560dda0015823c800560f520015832580056183a0015822180056087e00158399800560876001586148005606ba001581618005600e600158234800560a520015809e80056086a0015817b80056195e00158047800560056001583e58005606920015830980056002a008382e68020e06da05388039c31ac00e701df0039c305400e708ef0039c1a9408b1006980bf801a602e6006980ba801a61aae0069866c801a60cb20069845a801a6182e00698013801a60e7a0069821e801a608820069860d801a60ea20069824b801a60c3200698019801a6089a006984a1801a6183e006985df801a60e02006983da801a60c9a00698376801a608f200698198801a60666006983d3801a60f5200698024801a6183a00698221801a6087e0069817f801a6003a00698023801a60f0600698325801a60e6600698247801a604c2006985ce801a60d1200698614801a600460069843b801a61316006983f1801a6077200698079801a60916006981f5801a6179a0069822b801a609de006981ae801a6033e0069822c801a60d4a00698064801a617ee00698073801a6115a006984af801a6125209b08019c355c00670cd90019c1964006708b50019c307c006700270019c2efc0067073d0019c10f4006704410019c306c006707010019c1ed4006704970019c1bb40067045f0019c1ea4006702ff0019c0ccc0067001d0019c011c0067064b0019c3074006704430019c10fc006707330019c123c006702610019c012400670b9d0019c1a2400670c290019c008c006708cb0019c19340067087b0019c2834006702d70019c3454006703030019c0144006709c30019c280c00670a210019c0fac00670bcd0019c11a400670a450019c3054006707150019c0d7c006703450019c067c006704590019c00fc006706a50019c026c006701490019c242c006700730019c116c006708650019c0c8c1001002780118009e07ce002781958009e0092002786ab8009e19b20027832c8009e116a0027860f8009e003a002784658009e182e002781998009e06620027817f8009e092e0027830c8009e0c9a0027860e8009e08860027821f8009e004e003383a0800ce186e00338621800ce0d160033821e800ce0dda00338380800ce0ea2003383d4800ce0f4e00338486800ce08f200338497800ce0dbe00338033800ce089a0033808a800ce1b9a003380bb800ce0302003380c1800ce054200338179800ce0ef200338019801a60c0a0069850a801a60faa00698143801a60ab20069835f801a605de006981b8801a60a5a00698241801a60d8e006981e5801a60786006981e0801a6036200698434801a6177a0069811a801a60222006982d4801a60f1a0bb88033c0ccc00cf0c1f0033c30dc00cf07010033c24bc00cf07a90033c305c00cf0c430033c243400cf0c1d0033c110c00cf043f0033c1a2c00cf08cb0033c0bfc00cf0cd90033c0cb400cf087b0033c283400cf02d70033c345400cf03030033c0abc00cf06070033c0bcc00cf04e10033c0c4c00cf00810033c0a8400cf07fd0033c2ee400cf00550033c280c00cf04ad0033c19e400cf006702e74009e0046002781f38009e0092002786ab8009e19b20027832c8009e116a0027860f8009e003a002784658009e182e002781998009e06620027817f8009e092e0027830c8009e183a0027860c8009e04c2002784dd8009e008e00278013801a60606006984fc801a6141a0069864f801a601a200698226801a6147200698380801a60ea2006983d4801a6015200698057801a60f6a006985fc801a6174a0069861d801a608ce006985d4801a6186200698602801a6121a00698564801a6012e0069851d801a608ae006982f7801a606ba00698014801a60aae0069802b801a600aa006982bd801a61b9206d88014c0bac005300250014c00a400d304390034c179c00d3038f0034c0fc400d3058b0034c289c00d301eb0034c22ec00d301dd0034c0af40ea9) (ReplayFast.packedGroup 3 0x2ff0019c270c006704470019c17cc0067074b0019c1ea4006703330019c0074006700470019c26ec006702610019c048c0067011f0019c049c006700490019c232c006704970019c186400670c1d0019c21ec00670a0d0019c3454006703030019c115c00670d330019c096c006703090019c00ac0067043d0019c0144006704410019c280c00670a210019c11a400670a450019c3054006707150019c0b94006700330022c342c008b0db70022c024c008b00dd0022c2acc008b05610022c24a4008b03170293400ce182e003383a8800ce0dbe003383d4800ce0e020033860e800ce08860033821f800ce14ba003385fa800ce121a00338421800ce105200338049800ce01ee0033855981dd20057))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x338380800ce0e96003383da800ce00660045822680116030e0045822b80116083a00458139801160a4e0045846180116132a00458110801161176004584cc801160eb20045820b8096a00670d570019c3364006706590019c22d400670c170019c009c006707510019c1b7c00670c1f0019c1c04006707b50019c008c006700150019c0cbc0067) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x27800a8009e065e0027817f8009e1386002786ab8009e19b20027832c8009e116a0027860f8009e04c2002781f38009e003a002784658009e092e0027830c8009e004e) (ReplayFast.packedGroup 0 0x9e0046))))))
def a16 : List (Nat × Nat) := [(10,0x6b107203841800ad04f0200062010), (19,0xd620e4070830015a09e04880c403e010), (20,0x1ac4aa81c5072035017c0bc05d82dc15a09e04e02100a803600f806402e004), (21,0xd625d008003fc1dc0e4070835019e0c906282c013c09804882100f206e02f01500a004f02500f8040004), (51,0x3b587141fe0fd07203841a80c0056827813009002f00c403e010)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2f000cc015c00330039000cc00cc003302d7000cc2aec00330c89000cc2f3c00330317000cc09ec00330019001ec17b4007b093d0379400e607720039860f800e6051600398199800e619da0039813b800e60c5a00398293800e60112074a8019c125c006706190019c112c00670cd90019c1964006704570019c26040065002f81dc800be1862002f82f4800be182e002f83a8800be0dbe002f822e800be0f52002f860f800be183a002f8341800be0606002f801c800be182a002f8050800be0cd6002f8602800be05d6002f82d2800be0f5a002f821c800be005e003d82f3800f60576003d8542800f610e6003d834c81d2a007307a9001cc0f7c0073003f001cc17e4007307e9001cc0bbc0073003d001cc00e4008b05ed0022c1164008b02cb0022c07a40ef5003f8251800fe07b2003f8199800fe0966003f8625800fe077a003f83a5800fe101e003f846481d92006703890019c0f64006703b90019c0ccc006703310019c33640067014b0019c058c00670da90019c369c00670bf90019c1b6400670bcf0019c0c1c006707f50019c1cb40067018d03d6400b60666002d860f800b6003a002d8497800b60516002d8196800b605d2002d860b800b60662002d824b800b60c32002d866c800b60cb2002d860d800b60882002d82f4800b6087a002d82f7800b61406002d8510800b60bd6002d8609800b6190e002d8011800b610c2002d839f800b61b5e002d86a3800b60e76002d85c2800b6004e002d816b800ae010207ec8013c125c004f06190013c115c004f03550013c112c004f09810013c0e24004f05c90013c24b4004f00270015c25cc0057014703724009e0712002781b08009e068a002783268009e092e0027862c8009e0126002780a58009e15660027841c8009e0c26002780ab81d22004703b90011c1ebc004703d90011c2a6c004707ad0011c2ac4004708bb0011c090c004706990011c096c0047086f01f540076182e001d800f8007605d2001d860f800760666001d8198800760c9a001d824b800761832001d81f680076061e001d861f800760dfe001d81f9800760436001d810f8007607fa001d836f800761836001d84d580076128a001d8611800761842001d8220800760f5e001d8501800761442001d8482800760772001d821e800760bd6001d860980076190e001d846c80076068a001d800e8008e10c2002382c28008e0e7e002384358008e1422002386a38008e06aa002380498008e0e76002380488008e011a002381f28008e05ee002381928008e06fe002384348008e11de002382768008e1266002383638008e0f5a002382068008e03c604da800ec2364003b001f000ec1934003b0497000ec0f64003b0a9b000ec2d84003b07ad000ec10e4003b0587000ec1cec003b02e3000ec23bc003b0ab1000ec00b4003b04e7000ec016c003b0a3d000ec0bdc003b06c7000ec0b84003b00bb02db400561aae0015866c800560cb20015845a80056183e0015860b8005606660015817f80056092e0015830c80056183a0015822180056003a00158465800560092001580118005606560015800a8009e176a002782328009e0be2002785d88009e1766002781308009e008e002784958009e0e76002782208009e13720027819e8009e1836002782238009e0dda002783808009e0ea2002783d48009e0f6a002784868009e004e002b8226800ae00560033822b800ce142a0033816d800ce083a0033868f800ce1a2e00338604800ce14e200338435800ce06aa00338662800ce00aa003382bd800ce109600338600800ce17c600338170800ce0bc2003383c8800ce09de0033845e800ce109a003386a5800ce0442097e8015c355c00570c1d0015c110c005704650015c24ac00570bb10015c2434005706df0015c3364005706590015c061c00570d310015c335c005703030015c02a4005700ad0015c241c1755002786ab8009e002a002785d88009e19b20027832c8009e116a0027860b8009e0be2002782208009e1836002783a88009e0dbe0027860f8009e176a002783808009e0f6a002783268009e092e002783768009e08f2002781988009e0666002783d38009e0f520027860e8009e0886002782328009e00920027817f8009e003a002780238009e13720027839d8009e04c2002785d98009e0046002784658009e0c320027843d8009e141a0027816b8009e1a2a002781818009e1a160027822b8009e1a66002784268009e04b6002781848009e1a96002780158009e0c02002783a58009e047a07be800ac008c002b0049000ac355c002b0cd9000ac1964002b08b5000ac307c002b001d000ac232c002b0c17000ac0ccc002b0497000ac1864002b00150013c0cbc004f00270019c30dc00670bbf0019c1c04006707510019c24bc006706df0019c042c006700670019c115c0067018702264009e002a002781978009e0046002780248009e003a002786ab8009e19b20027832c8009e116a0027860f8009e06660027817f8009e092e0027830c8009e183a0027856c8009e138600278013800ce0e7a003385e6800ce0846003385f5800ce098200338019800fe089a003f80c3800fe08ae003f8079800fe019608768019c355c00670cd90019c1964006708b50019c307c006700270019c008c006700150019c0cbc006702ff0019c270c00670bcd0019c108c00670beb0019c1304006707b50019c1cf40067043d0019c110400670c1b0019c1da4006703330019c0074006700470019c2fcc006700490019c3074006704430019c10fc006707830019c1a2400670c290019c26ec006702610019c2b64006701230019c049c006708cb0019c125c006706190019c21ec00670a0d0019c3454006703030019c0144006704570019c34cc00670a030019c28840067097f0019c300c00670a450019c3054006703090019c1c540067035f0019c0b940067019f0019c1164006706a50019c00fc0067004f0019c026c006700db0019c1774006705610019c0dac006707750019c1bac0d3d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x19860b80066003e00198174800660c9a001986d5800660032002f83d7800be1406002f8510800be120a002f8011800be17fe002f8181800be1792002f82f7800be181a002f81a2800be06be002f801d800be00b6002f8627800be013a002f8408800be0132002f83c2800be08b6002f817d800be0632002f8276800be1262002f82ca800be119e002f81c7800be082a002f811d800be090e084e800cc0bfc00330d57000cc336400330659000cc22d400330015000cc021400330087000cc307c0033087b000cc00740033002d000cc36ac00330751000cc117400330333000cc24bc0033028b000cc305c0033001f000cc0ba400330c1d000cc1ff400330c3d000cc119c0033005b000cc10f40033) (ReplayFast.packedGroup 2 0xe61b22003986c7800e602be0d9c8017c0f7c005f03bd037440066092e001986ab8006619b20019832c80066116a0019817f80066002a0019804280066010e0019860f8006610f600198016800660dda0019822f800660ea20019819980066003a00198497800660516))))
def a17 : List (Nat × Nat) := [(10,0x1ac41c80e10600278062010), (12,0x1ac41fe0e4070830015a09e04c821006201f), (14,0x35887141fe0ee07203841aa0c005802b413c08401700a003e011), (17,0xee07203781a80d006783141600af05682a4132084), (19,0x1ac42f80fc07c02d80e204f02280f8076037010007c032011), (21,0x76b08003f41f00ee07203841bc0d4068031415a0a904e826010807e), (22,0x358997838a0ff07703901c20c005802b413c08401700a003e011), (23,0x1e80bb05b82b4152094), (25,0x358997c38a11f07e03e01c80c005802b815a0a904c821005c01d), (28,0x358997cba05540e284781fe0f007203841a809e04e026010007901b808003e019)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3f8197800fe030e003f804a8115a00670d570019c3364006706590019c22d4006706ff0019c305c006704970019c18640067044d0019c045c006700850019c0ba4006702ff0019c3074006707fd0019c119c0067043d0019c00b40067003f0019c30f4006700330021c33b400870095039c400fe075e003f80e5800fe13d2003f84f581d2a00670cd90019c1964006704970019c1864006704570019c061c006703d90019c0ee400670033001fc00d4007f0bf9001fc22b4007f05a9001fc0674007f018d001fc1d2c007f07f503d6400d6182e003586a0800d602ee0aaa8019c3364006706590019c125c006706190019c115c006701870019c0ee400670c310019c1bfc006707a90019c1d44006706ed0019c305c0067044b0019c00cc006b06b5001ac324c006b0cfd001ac2fe4006b0303001ac3014006b03df001ac1694006b03bd001ac1eb4006b07f5001ac25e4006b0ab9001ac104c09a1002d860f800b61196002d8179800b6027e002d86768314a003b02ed000ec3064003b0c17000ec28e4003b0497000ec1864003b044d000ec307c003b0333000ec355c003b0441000ec17a4003b043d000ec17bc003b0b6b000ec1ebc003b08bf000ec2414003b0a59000ec112c003b0cbf000ec1ce4003b0303000ec14a4003b05eb000ec115c003b0af1000ec1cec003b005b063040066002a001986ab8006619b20019832c80066116a0019860b80066003e0019804380066010a0019860c8006610da0019817480066183e001981998006605fe0019824b800660c32001981968006610f60019814580066003a0019849780066005a001983a88006600320035801a800fe1406003f8510800fe120a003f8181800fe0072003f801f8010e0086004985c280126008a004980248013e05ae002a8024c058c0093014b0024c125c009306190024c115c009303330024c0cc400930cd90024c1964009307270024c1934009309810024c0124009f0c070027c2fec009f035d0027c1d14009f0d89036c40126092e0049830c801260896004980b18012602960049866c8012618b6004986d082ff2008b06df0022c1554008b0c4f0022c10f418990043817f8010e1aae0043866c8010e0cb20043845a8010e002a004380428010e010e0043860f8010e10f60043800e8010e005a0043800c8010e006a004381748010e18320043860b8010e10da0043800f8010e1406004385108010e00720043801f8010e120a004381818010e0666004384978010e09c20043807e8010e00860045816b80aba008704970021c1864008704570021c355c00870cd90021c1964008708b50021c1d4400870c170021c30740087044b0021c2604008700c70021c10f4008704410021c11a400870c4f0021c316c1829003f81dc800fe183e003f8482800fe1406003f8326800fe19b2003f832c800fe092e003f860b800fe0dda003f823c800fe05d2003f8199800fe0662003f830c800fe183a003f8221800fe087e003f8179800fe0ef2003f802e800fe01fa003f8675800fe1632003f8603800fe08ae003f8225800fe05a2003f81ab800fe007a003f8183800fe0ff2003f836c800fe0d8e003f80a0800fe01fe082e801ec0f94007b00fd001ec0ccc007b0c1f001ec24bc007b028b001ec1d2c007b0285001ec1bec007b0609001ec233c007b03ff027c400e6183e00398482800e60606003983d7800e6182e003983a8800e60dbe00398326800e619b20039832c800e6092e00398376800e608f2003983d4800e60e4e00398324800e6183a00398221800e608c6003985f4800e6186600398606800e617fe003983ef800e605420039854a800e610d6003981a2800e601260039804e800e601d200398048800e6011a0039817b800e606fe00398477800e609da003983c2800e60f5a0039822c800e605f600398067800e605be00398021800e6093600398073800e60b42003980ad800e6092a046e801ac0064006b02ff001ac355c006b0cd9001ac1964006b08b5001ac0054006b0085001ac021c006b0c1f001ac21ec006b002d001ac0ccc006b001d001ac24bc006b028b001ac0cb4006b02e9001ac125c006b0619001ac1ff4006b0035001cc0b5c00730d15001cc0abc0073002b0270400d6002a0035800c800d619b20035832c800d6010a003585d2800d600ba00358618800d605d2003583fe800d61aae0035845a800d6182e0035817f800d6010e0035860f800d610f600358016800d60ea20035836f800d606660035800e800d6125e00358145800d6003e0035801c800d6187a00358012800d619da0035847a800d60fda00358181800d604d200358139800d60542003582f3800d60bee0035802a81ffa004b04970012c1864004b044b0012c2e94004b0c170012c1d44004b06df0012c1bb4004b0c1f0012c0ccc004b03310012c3364004b06590012c1934004b04570012c2604004b0025001ac03a4006b014b001ac058c006b0d9f001ac3684006b0cdf060240096183a0025823380096087a0025861880096174a0025860b800960ea20025836f8009608ba002583d48009605420025818180096006a002585fc800960142002586a1800960cd600258602800960bce0025817580096004a003d815d800f60872003d80ea81d52006b02a1001ac0c0c006b035d001ac0ee4006b07a9001ac307c006b0c17001ac0ccc006b04a3001ac1a5c006b07ad001ac1164006b003b001ac17e4006b0035001ec1fa4007b0867001ec0bbc007b0775001ec17b4007b0669001ec1ca4007b0143001ec2e04007b0b5b001ec053c007b034b001ec022c007b074b001ec0efc007b02f703b2400ee0966003b81de82b4200730497001cc18640073044b001cc307400730467001cc10f400730c31001cc2e9400730c17001cc1d44007306df001cc1ea400730cd9001cc1964007302f1001cc0cf4007304e1001cc160c007300fd001cc115c00730581001cc260400730389001cc02e400730039001dc30140077002f001dc2fe400770d43001dc19bc0c25) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xc1f0019c0bfc006700150019c021400670c1b0019c17a4006709050019c0c0c006700870019c1104006705ef0019c0ee40067001d0019c10f40067073f0019c22fc006707af0019c0ba4006708610019c306400670c170019c006400670a390019c125c006706190019c11340067001f0019c0ccc006704570019c061c006700330021c0f9400870af10021c304c008705290021c0f4c00870a610021c077c008705ad0021c1d94008704d90021c135c0087039d0021c0c640087003f0021c232c0087092f0021c0fac008706fb0467400fe182e003f851c800fe092e003f830c800fe089a003f8199800fe0662003f8187800fe043e003f859e800fe132e003f80bb8255a0067035d0019c306c006704410019c10f40067092b0019c355c00670cd90019c1964006708b50019c305c0067001f0019c0ba400670c1f0019c125c006704bb0019c30640067073b0019c27ec006700570019c05dc00670a670019c1f5c00670c130019c31bc0bd5001d86ab8007619b2001d832c80076116a001d860b80076092e001d830c800760032001d822680076022e001d860c800761472001d800a80076003e001d804380076010a001d860f800760666001d817f80076003a0033860d800ce0dda003383a8800ce0f520033837f800ce119600338497800ce0066003f845f800fe120a003f86d5800fe0046003f8181800fe1792003f8619800fe0bde003f802d800fe0d06003f80bb800fe1a7e003f86e6800fe0896) (ReplayFast.packedGroup 0 0x670d570019c3364006706590019c22d40067))))
def a18 : List (Nat × Nat) := [(12,0xd620ff07203841800ad04f021006201f), (14,0xd620e4070830015a09e04c821006201f), (18,0x1ac4cbe1c507f83f01f00ee07203781a80c005802b815a0a904f0274130084017008003e00e), (22,0x5d00e283f81c80e106a030015a099042008403e011), (25,0x1ac4cbc0f807203841800ad04f021006201f), (26,0x32f871410007f01d807c03a011), (28,0x6b132f87141dc0e406002e816c0b005782b415009e04c024010805001700a003e00e), (29,0xe282f81760b705802a4148087), (30,0x197c38a0ff07203841a80c805802bc15a0a40500274130084), (31,0xd6265d0e283f81aa0c8040019807c03b010007c03200e), (34,0x6b108f03001740b604f02600a804f01f008003e00e)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3d866682f92006303050018c007c0063064d0018c125c006305e70018c184c006302210018c08a4006302270018c0334006305f70018c10e4006306c70018c2744006306230018c01940b6d001d81ec80076060a001d819980076183e001d849780076182e001d836f80076092e001d830c8007605e6001d802d8007601fa001d839d8007608ae001d81d78007618be001d8258800760c12001d82f3800760626001d8018800761566001d80a1816fa00330cd9000cc196400330015000cc021c00330085000cc306400330d57000cc22d400330c17000cc21b4003302e9000cc307c00330333000cc0bfc00330497000cc18640033064d000cc192c00330c1d000cc110c0033043f000cc0064003b073d000ec1ccc003b0bad000ec2fbc003b043d000ec22fc003b0441000ec306c003b06ed000ec1c04003b0751000ec1ea4003b06ff000ec11e4003b07af000ec2414003b0d51000ec232c003b092f000ec0c0c003b0023000ec1234003b0051000ec1384003b048f000ec1e0c003b001d001ec0a24007b044d001ec013c007b0943001ec115c007b0187001ec0d74007b0b21001ec3244007b0173001ec05fc007b044b001ec2b04007b0605001ec330417d5001d819980076183e001d839e80076087a001d8220800761836001d8380800760dfe001d846580076117e001d8497800760046001d80288007609c2001d832580076183a001d822180076087e001d839980076091a001d866c800760cb2001d832680076092e001d8501800761442001d86018007617ee001d81aa80076003a003d807e800f200a303330028c307c00a307010028c1bfc00a3092f0028c232c00a307af0028c0ee400a308bf0028c010c00a3074b0028c011400a307ad0028c1ee400a301d10028c1c1400a304ed0028c079c1175004580d082802008703e50021c0ee4008702850021c06c4008706fb0021c143400870a010021c233c008708c70021c08ac0f59003d8325800f6183a003d8221800f6087e003d8399800f6091a003d839e800f6087a003d8220800f61836003d837f800f6092e003d830c800f619b2003d832c800f609c2003d8247800f60f06003d801e8010e05ae02ae801ec115c007b044b001ec2604007b0389001ec19bc007b072903ba400760666001d860f800760e02001d837f800761196001d845f80076125e001d801180076120a001d860b800760dda001d823c800760772001d8198800760c32001d8179800760ef2001d807e800761632001d867580076007a001d822b8007605a2001d822580076060e001d83fc800760db2001d8363800760282001d807f820ba00330cd9000cc196400330015000cc021c00330085000cc0ba400330d57000cc22d400330c17000cc0ccc00330331000cc0bfc00330497000cc18640033064d000cc306400330019000ec0b74003b05d5000ec1304003b0701000ec245c003b03bb000ec0e5c003b0395000ec25b4003b0c23000ec3084003b0c1b000ec11e4003b07e1000ec1b7c003b0a87000ec1104003b0c13000ec17ac003b0c87000ec10f4003b0345000ec00740087044d0021c00cc008708610021c21ac00870b950021c20dc00870cbf0021c23ec08ad0033860f800ce19b200338562800ce07b20033839c81cb2003b0701000ec0eec003b0333000ec0e5c003b07e1000ec304c003b0c1b000ec1754003b04c1000ec3084003b0a87000ec17ac003b0345000ec1104003b043d000ec321c003b0c19000ec0cc4003b096d000ec0e64003b038d000ec305c003b001f000ec0ba4003b0d57000ec3364003b001d0019c3094006708610019c01140067086b0019c351c006703550019c024c0067073b0019c0244006703e50019c0bdc006705370019c2df4006705d70019c1dc4006701e70019c11c4006703c50019c168c09a1001d854380076072a001d81dd800760732001d81c58007619b2001d81ec8007613ce001d83b8800760e5a001d8299800760386001d85028007619da001d82c3800760a6e001d81568007607920508800cc005400330d57000cc336400330659000cc22d400330c17000cc007c00330087000cc0ba400330c1f000cc0ccc003302ff000cc125c00330619000cc306400330019000ec1134003b0a39000ec0074006700330021c1bb4008707510021c1bfc008708cb0021c24bc0087004f0021c115c008701870021c010c00a307af0028c22fc00a309050028c0c0c00a307970028c05dc00a30051002ec0ee400bb005d0033c155400cf02eb0033c019c00d303e50034c2bc400d305290034c31cc00d30a610034c112c00d307f30034c1d2c00d306fb04234019e0dfe006783a88019e18320067860b8019e14720067803a8019e0542006783398019e0e8e0c2a802ec0ee400bb0c1f002ec241400bb08bf002ec1ebc00bb02e9002ec0ccc00bb0c1d002ec110c00bb043f002ec1de400bb005d0033c0f9400cf0af10033c14a400cf0c110033c298400cf01df0033c1d9400cf04d90033c1d2c00cf039d0033c1bec119d0051860e801460886005182318014617d200518619801460fbe02a08027c0ba4009f0ced0027c1ce4009f041d0027c038c02590043866c8010e0cb2004380428010e174a0043802e8010e1862004381748010e0ffa004386ab8010e116a0043837f8010e0ea2004383768010e182e0043817f8010e030e004380218013e187a004f80248013e0f2e004f80bb80a82009303b90024c0c0c009300a90024c02b400930bf90024c3014009306970024c00ec0f590043866c8010e0cb2004380c38010e174a0043802e8010e183a004382338010e087a004381dc8010e0dfe004383d48010e0ea2004383768010e182e0043800f8010e092e0043830c8010e006a004386988010e1922004385fc8010e0606004380568010e0896004384568010e180a004381e98010e077a004384388171a006700190019c3364006706590019c0054006700870019c021400670c1b0019c1104006705e90019c17bc006700330021c23ec0e71) (ReplayFast.packedGroup 3 0x2a10018c0d54006300550018c024c006300e90018c0234006300910018c039c006303250018c0dfc00630031001ec1b1c007b07ff001ec1fe417c5001d8182800761aae001d8604800760666001d860f800760be2001d8220800761836001d8380800760dfe001d8497800761196001d860b800760ea2001d836f800760c9a001d866c800760cb2001d824b800760dda001d823c800760f52001d832580076183a001d82218007608ca001d839b800760876001d800f800761256001d860c8007610da001d830c80076003a003d8449800f600ae003d8049800f601d2003d8073800f60062003d8188800f61566003d822b800f619da003d86a6800f615d6003d8307800f60896003d85ef800f611d2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x751000ec1b7c003b064d000ec3364003b0659000ec125c003b06ed000ec11e4003b07a9000ec192c003b0c1d000ec110c003b0465000ec1cdc003b043b000ec007c003b092b000ec3064003b086d000ec0ba4003b0a03000ec2884003b0c09000ec3004003b0afd000ec0d14003b08cf000ec0c14003b001d0018c1cfc006307df0018c21ac0063) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xc1f000ec22fc003b0d57000ec17c4003b0441000ec306c003b0701000ec1ebc003b08d3000ec0c0c003b0333000ec1bfc003b092f000ec232c003b0bb1000ec305c003b) (ReplayFast.packedGroup 0 0x3b))))))
def a19 : List (Nat × Nat) := [(12,0x1ac41c80e106002b413c031), (14,0x35887141fe0e407083001600af05602a413c011), (25,0x1c507f03901900c005802bc15a0a90520264110011), (33,0xe407083781a00cf06683141600af05682a413a084), (34,0xaf05682a413a08b), (36,0xe283001600ae05682a413a08403f80fc05c01f), (39,0xfe07c83901c20d406783141800ad04f0260108011), (40,0x65f0e283901c20b005782b415209d)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x43f000fc192c003f0735000fc1924003f0333000fc307c003f001d000fc1bfc003f092f000fc0034003f0031000fc2f04003f07a9000fc2464003f0c43000fc1934003f0cd9000fc1964003f0497000fc1bb4003f0479000fc0cc4003f07a7000fc1864003f0457000fc007c007b068b001ec00f400af04ad002bc015400af0b49002bc283400af0bc7002bc0c0c00af020f002bc21fc00af0bc3002bc04cc00af009f002bc0d7c00af0345002bc26a400af0b17002bc26dc0f09003180e481f22003f000d000fc0ccc003f0c1f000fc0074003f06ff000fc24bc003f07a9000fc1ef4003f0c17000fc0a3c003f0c1d000fc110c003f043f000fc192c003f0735000fc125c003f0619000fc1924003f01c7000fc349c003f0c53000fc1f1c003f0883000fc282c003f0303000fc0b5c003f0bc1000fc2464003f04ad000fc2f0c003f0c8f0225400360c9a000d866c800360cb2000d824b80036182e000d800e800360dda000d823c800360662000d8199800360f4e000d837f800360f52000d860f80036118a000d860e800360886000d821f800360c96000d839a800360c32000d832480036003e000d8018800361782000d848c800361772000d834580036001a0057816c8015e11ea005786958015e158e005784ff8015e0606005782258015e095a005785e18015e0caa0057857a8015e0266005783bb81aa2001b0c170006c3074001b04430006c10fc001b064b0006c1cd4001b06490006c1ea4001b09190006c310c001b03330006c307c001b06ff0006c24bc001b064d0006c3364001b06590006c125c001b06ed0006c11e4001b03310006c1e9c001b06190006c115c001b01090006c00f4001b04ad0006c017c001b00550006c2d24001b0a0d0006c0b5c001b0bc70006c0c0c001b020f0006c0abc001b06550006c2704001b0bc30006c0bcc001b007d0006c003400af064f002bc1a940db10055824b801560c320055822b801560dda0055832c801560896005584c08015615ce005580a88015602da0da0801ec24bc007b08c5001ec3364007b0659001ec1934007b0497001ec084c007b07bb001ec2834007b0b5d001ec0574007b032f001ec2f1c007b0151001ec05b41b4500318199800c6183e0031837f800c6125e00318326800c619b20031832c800c6092e0031860b800c60dda0031823c800c60f52003183a8800c6118a003183de800c606620031830c800c603920031856b800c6141e0031807e800c6110600318484800c60896003184c0800c608ae00318181800c615ce00318098800c602660031809a800c602a2003180b6800c60062003d85d3800f61866003d8606800f60dae07568018c125c006306190018c112c00630cd90018c1964006301090018c0d6c00630b330018c1c3400630c150018c36340bcd001f81998007e183e001f800e8007e0dfe001f84978007e0c9a001f866c8007e0cb2001f824b8007e182e001f83768007e08f2001f83d48007e0f7a001f81988007e051e001f860e8007e0886001f821f8007e0c96001f839a8007e0c32001f83248007e038e001f86938007e18a6001f807e8007e1106001f81818007e065e001f822b8007e1b32001f80998007e003e0031856c800c61886003185e0800c612320031831382ee2003f01c7000fc3364003f051d000fc28ac003f079f000fc06640e95001d860f80076118a001d83de80076182e001d819980076092e001d830c8007619b2001d832c800761836001d861b800760882001d82f48007604c2001d80e4800760e86001d808d800760f92001d8507800760f3e001d807e800761106001d8484800760bde001d8367800760896001d81708007608ae001d8181800760212001d8388800760dde09c0800cc00040033063b000cc0a3c00330d57000cc125c00330619000cc336400330659000cc193400330c1d000cc110c0033043f000cc113c00330451000cc1154003304a5000cc2274003308b7000cc0014003308db000cc23dc0033095b000cc1d9c003308dd000cc3324003303df000cc216400330bc7000cc1a2c00330457000cc1d0400330c37000cc310c00330bc1000cc0d5400330389000cc1f9400330019000ec160c003b0581000ec0054003b0b41000ec18fc003b0109000ec1b84003b067f000ec2214003b047f000ec0d0c003b07ef000ec248c10c90019824b800660c320019846e8006608ae001981c480066000a0019822980066089e00198187800660032001d8179800760e52001d83378184a003308dd000cc1d9c003308a9008e400560b06001582c0800ba0003063b0000c355c000304970000c186400030cd90000c196400030c1d0000c110c00030001000ac0bfc002b08b5000ac0ccc002b0c17000ac307c002b0015000cc0ba400330085000cc0064003b0465000ec17c4003b0bb1000ec1c3c003b0bab000ec24ac003b0441000ec22fc003b0c1b000ec1c04003b0751000ec1bfc003b07af000ec234c003b06df000ec232c003b092f000ec0c0c003b001d000fc1134003f001f0018c1cfc006307df0018c0a84006301770018c37340063032f0018c32fc006301870018c181c006304570018c2a5c00630d1f02944007e092e001f830c8007e003a001f82268007e183e001f845f8007e1aae001f82f88007e0882001f860d8007e0e02001f83d78007e11a6001f81818007e0666001f837f8007e125e001f85d88007e182e001f83a88007e0dbe001f83268007e19b2001f832c8007e0dda001f823c8007e0f52001f860e8007e0886001f82328007e003e00318179800c60396003185ef800c61a8a003180bb800c61b9a00318197800c6197e003180c3800c6012a0456800fc125c003f0619000fc1134003f0c1f000fc22fc003f0441000fc306c003f0701000fc1ebc003f08d3000fc0c0c003f0333000fc1bfc003f092f000fc232c003f0751000fc1bb4003f0cd9000fc1964003f064d000fc314c003f032f000fc33b4003f0523000fc3734003f0457000fc1814003f0183000fc354c15f1) (ReplayFast.packedGroup 3 0x7c5000cc113c00330451000cc11540033081d000cc07940911000d8000800360c76000d860e800360886000d821f800360c96000d839a80036092e000d830c8003619b2000d832c800360c9a000d8324800360032000d819980036182e000d860f80036118a000d800e800360dda000d83d4800360dfe000d823c80036125e000d80068007e0062001f86218007e1782001f848c8007e003e003d854c800f605b2003d847a800f601fa003d85e3800f615de003d8695800f6158e003d84ff800f60606003d8179800f60d16003d842c800f60896003d8256800f61786003d843f800f606aa003d81a2800f615ea003d803e800f60f0a003d82da800f6122a0774800fc305c003f0c1d000fc110c003f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd832c800360c9a000d860e800360886000d821f80036001a001d810a8007611aa001d800c800760662001d819980076182e001d860f8007610a6001d861b800760dda001d837f800760f4e001d823c80076125e001d852d80076141a001d85ae8007611ea001d80ae800760d16001d84c080076178e001d822b8007602a2001d80b68368a0033) (ReplayFast.packedGroup 0 0x360002000d831d80036092e000d830c8003619b2))))
def a20 : List (Nat × Nat) := [(0,0x6b1072030013c060), (6,0x6b107f83901800ad0420180060010), (10,0x3f01f00e406a02ec16e0ad0548270130084), (12,0xe203b81c20be05782b413e084), (24,0x1c20d005682a413e091), (42,0x6b132f87141f80f807800dc060019)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4690039c305400e70b0d0039c0d1400e700790039c027c00e70b170039c14fc00e707850039c01cc00ef013304d4401ce01ae007384db801ce0db2007381af801ce0c3a06868037c305c00df00210037c193400df0cd90037c196400df04970037c1bb400df04790037c1ea400df0c190037c21b400df092b0037c326400df073f0037c01e400df0c970037c305400c10069824b801a60c320069822b801a60c9a0069866c801a60cb20069860b801a60dda0069823c801a6183200698436801a6183a00698225801a6130200698360801a6071200698646801a60266006980a8801a602da0069821e801a608d2006985a2801a610ca0069802a801a60e16006981b182fd200cf04970033c186400cf04570033c018c00cf03330033c307c00cf00130033c1bfc00cf092f0033c193400cf0cd90033c196400cf0c170033c1bb400cf04790033c231400cf0c190033c21b400cf03310033c0a3c00cf0c1d0033c110c00cf043f0033c084c00cf08830033c25ac00cf015d0033c283400cf0b5d0033c0bcc00cf032f0033c04a400cf01370033c054400cf016d0033c112c00cf0c8d0033c14fc00cf05410033c0e2400cf043d0033c110400cf000b0033c118c00cf00150033c305400cf03610033c172400cf0da90033c184400cf07850033c1a1c00cf0acd036c4002e00160067866a81b6200c7064d0031c336400c706590031c125c00c70c170031c004c00c706ed0031c11e400c706ff0031c307c00c708c50031c0ccc00c703310031c0a3c00c706190031c071c00c70d270031c029c00c70c530031c03f400c708830031c282c00c703030031c0cbc00c702d70031c115c00c7044b0031c366400c701510031c05b400c700630033c2ea400cf0da905fc4018e19b20063832c8018e06620063860b8018e0c9a0063824b8018e0dda0063823c8018e0666006386cc8018e02da006380a88018e0266006383d48018e0042006380308018e182a006386478018e1b520c0a8030c193400c304970030c110400c309e50030c10f412550013860f8004e118a0013860c8004e182e0013866c8004e10da001381998004e06620013832c8004e0c9a0013824b8004e1836001382208004e0bd20013821e8004e0042001384958004e00260061854c8018619da0061839d8018615de0061839f801860e560061803280186067a0061802680186006e0061803c801860252006180308018e158e006384ff8018e0bd6006386098018e0aea006383f88018e161a0063805a8121200c30ced0030c305c00c300210030c306c00c304410030c307c00c308c50030c306400c30cd90030c21b400c303330030c0cc400c3032d0030c196400c3064d0030c125c00c30c9d0030c086c00c3021f0030c17ac00c309450030c2c3400c300df0030c2dc418250013860d8004e08820013821e8004e12560013866c8004e0cb20013860b8004e0bd20013808d8004e00420013860c8004e10da0013860f8004e0666001381988004e092e0013830c8004e0c9a0013822b8004e00260061802d8018600c2006385a48018e141a006380328018e0606006381098018e041e0063803c8018e0252006385298018e0bd6006386098018e1352006380318019e06e60a568030c0ccc00c30c1f0030c24bc00c304970030c186400c304570030c306c00c304410030c10f400c3092b0030c336400c306590030c305c00c3011b0030c008400c308c50030c306400c3086d0030c0cc400c307270030c193400c3044b0030c260400c306c10030c0e2400c301290030c04cc00c301510030c05b400c3005f0030c17ac00c30b450030c12e400c306450030c019400c30b5d0030c071400c30b4b0030c0c0c00c30c130030c294c00c309d90030c01bc00c300610033c02d40909006583958326200bf0c1f002fc084c00bf0883002fc2d7400bf02f3064c401760262005d8094801760882005d821e801760e7e005d8174801760bde005d8397801760dea005d83678017605e60882802dc1cfc00b70c1f002dc305c00b70333002dc0cc400b70619002dc086c00b7021f002dc003c00b7044b002dc2d2400b703e7002dc0b5c00b7073b002dc1cac00b706f1002dc29ec00b7031f002dc04a41351000f81998003e07ee000f81fe8003e0e7e000f860b8003e0d82000f83368003e0252000f85348003e0c52000f81798003e001e005b83958016e0abe005b81f28016e05ca0524802bc115c00af0c17002bc0cc400af044b002bc260400af066d002bc2cb414d10013866c8004e0cb20013860b8004e1836001382f48004e0236001380108004e08820013821e8004e183e001384628004e1832001384368004e0666001381478004e092e0013830c8004e0c9a001381768004e038e0013801e8004e125e001384848004e1106001385058004e18a6001386288004e0606001382f58004e1826001381978004e05ae001381ab8004e068a001380098015e08960057858b8015e02a2005780b68015e07120057833e8015e0c8e005782b98015e125a089e801ec071c007b0c17001ec17a4007b011b001ec0084007b0441001ec10f4007b0c19001ec3364007b086d001ec307c007b0333001ec0cc4007b0271001ec0ecc007b021f001ec0fdc007b0713001ec2614007b0acb001ec2874007b04e3001ec1cec007b0129001ec0b840e0d001f80008007e0c76001f81478007e092e001f830c8007e19b2001f832c8007e0c9a001f80028007e11b6001f847b8007e12b6001f846e8007e08ae001f86ad8007e1ae6001f800e8007e088e001f82fa8007e134a001f84548007e0f7a001f84628007e0536001f812a8007e160e001f82fb8007e01da001f85aa8007e0162001f831a8007e0d8a001f81c18007e0be6001f822f8007e0476045a800ec0e24003b044f000ec0d5c003b0cd9000ec0014003b0453000ec306c003b0c39000ec2e24003b0441000ec10f4003b092b000ec1cfc003b033d000ec2bec003b066f000ec0524003b0147000ec1bac003b07f1000ec18cc0a79) (ReplayFast.packedGroup 3 0x738031801ce06660073860f801ce00260073837f801ce125e00738326801ce19b20073832c801ce182e00738376801ce08f2007383d4801ce118a0073860c801ce10da0073860e801ce004200738033801ce00d2007385ae801ce1692007380e2801ce169600738181801ce089600738360801ce026600738030801ce182a00738647801ce0fd600738234801ce087a092a8034c305c00d300210034c125c00d306190034c115c00d3064d0034c336400d306590034c1bb400d304790034c1bfc00d30c190034c21b400d30c1f0034c0ccc00d303310034c307400d304430034c10fc00d300690039c283400e702d70039c0c0c00e7020f0039c0abc00e702f30039c01bc00e7043d0039c110400e7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7a9001bc3064006f0c17001bc3364006f086d001bc307c006f0333001bc3074006f0073001bc119c006f0c31001bc2e94006f043d001bc1884006f0067001bc17e4006f0055001bc2d24006f0a0d001bc2ea4006f0c3b001bc0194006f072b001bc083c006f004d001bc00dc00ef0bf9003bc15d400ef07f10242401ce092e0073830c801ce08ae) (ReplayFast.packedGroup 0 0x1bc018c006f0013001bc1bfc006f))))
def a21 : List (Nat × Nat) := [(5,0x65f088031418009c0278114060029010004401c009), (7,0xeac70332e9740aa81c5072035415a09803e81e40e206e02800c002200e), (9,0x6b132f07141fe0e4070830015c0ad04f8210060011), (14,0x6b132f071018009c04c01f40f2011), (15,0x6b10e203fc1c80c00420180060011), (27,0x6b10e283fc1f00e4070830015c0ad04f8210060011), (30,0x31a07141c20d506002b815a09f04c81c4060011), (43,0x1daccba5540e283f01f00d503881b80a00300148064022008), (45,0x7563819974ba05540e283fc1c80e106a82b413e09804201e40e206e02800c002200e), (46,0x31a05c41fe0d406782b815009f04c02100f207102800c002200e), (47,0x358974038a11007f83b81c20d406802dc13e0980420140060011), (48,0x1ac4c6812e05b02b80dc06401f00c001c004), (49,0x6b10e283fc1c80e106002b815a09f04c8210060011), (50,0x6b12e8071422009c04c0140060011), (52,0x6b132f87141fe0f807203841a00c005b02b813e09c04c00c005e011), (55,0x1ac4cbe5d00e283001740b6057027013003e01800bc040011)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x1382268004e08a6001380518004e11ee0013846d8004e000a001382528004e08a2001386ab8004e0cb20013860e8004e08860013821f8004e051a0013851a8004e1016001383a08004e0d160013842c8004e1782001381798004e1abe0013808c8004e1732001385dc8004e1682001381fa8004e07fa00138009800861776002185a380086001a002185de8008608fa0021818d8008604be04b68009c028c002705cb0009c03d4002701470009c060c0027069f0009c28cc0c25000d811180036044a000d85c5822ea00170cd90005c001400170d570005c125c001706190005c306c00170c370005c3114001704410005c197c001708950005c17bc00170b99022b4002600020009831d800261aae0009824b800260c320009866c800260cb20009832680026183a0009822180026087e0009860c80026001a0009800f8002606620009819980026182e0009860f8002610da000983de80026118a000980098002605fa0009810a800260f66000984828002603de0009801080026006e0009822080026183600098376800260f520009837f8002608f200098497800261212000985068002616ba0009847a8002602ba00098179800260896000984c08002608ae0009809480026026200098646800261206000980b8800260016000980048013614ba0620801bc307c006f08c5001bc004c006f07bd001bc0854006f07b3001bc2414006f01ef001bc0084006f0aa5001bc0bdc006f0c19001bc305c006f0cd9001bc21b4006f0333001bc0ba4006f0497001bc1864006f0659001bc10f4006f00370026c24bc009b0b5d0026c23d4009b00650026c115c009b006b0397400de087a00378495800de183e00378462800de0026003783de800de042a003783d9800de120a003780f7800de00420037860c800de182e0037866c800de10da00378199800de066200378147800de092e0037830c800de0cb200378326800de04360037810f800de1356003784a2800de0c420037823c800de00b60037822b800de153200378676800de0f2a00378032800de103e003780948037a00430aa50010c0854004307bd0010c0a3c004301c70010c2a7400430a5b0010c1f3c004304df0010c0fbc004301b90010c1f040043079302484004e183e001384628004e06660013824b8004e0c3200138009800860dfe002184978008600c60021801b800861532002186768008611ea0021807e800861a56002185638008613fe002181818008605e600218225800860042004d85d280136192a0bf88010c193400430cd90010c1964004304970010c305c004306ed0010c11e400430c190010c21b4004303330010c0cc400430c1d0010c110c004300210026c01bc009b043d0026c1104009b04690026c3054009b0b0d0026c2bd4009b00790026c04cc009b07850026c1504009b06a90026c0c64009b02e10026c002c009b031b0026c0314009b04630026c17dc009b03b90026c0f6c009b051b0026c09cc009b04e90026c0e8c0b21) (ReplayFast.packedGroup 4 0x217001bc1db4006f065b001bc22ac0a29001382278004e092e0013830c8004e08ae001381ab8004e0012001382268004e027a0013866c8004e1116001380058004e088e0013822a8004e07be001382298004e0146001380008004e0c760013847b8004e11b6001380028004e116e0013844e8004e094a001382288004e1aae0013832c8004e183a001382218004e087e00138009800de119a003782c1800de1992003783a0800de178e00378345800de10b2003785e0800de1abe0037808c800de1732003785dc800de168200378191800de00420037801b801360bea004d864580136161e004d80be801360306004d83518013610ca004d83758013600e208a4801bc113c006f0357001bc1154006f0451001bc125c006f0619001bc2124006f02f3001bc3374006f0183001bc172c006f099b001bc1a8c006f05f7001bc0c6c006f0313001bc2d1c006f025f001bc003413ad00218082800860af2002182a58008606ea046a8009c3364002700090009c222c002704970009c1864002704570009c11340027000b0009c111c002700050009c1154002700010009c18ec002706590009c0fbc0027030f0009c10840027027f0009c004c004305f50010c045c00430b8d0010c060400430d610010c2204004305f30010c17dc004302a90010c196c004302170010c098c0043076d0010c22ac0a290013866c8004e1116001382108004e061e0013824b8004e0c320013822b8004e08aa001381ef8004e089e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x4d801b80136119a004d84f080136117a004d817980136037a004d82788013605de004d839880136100a004d85bc8013605ca004d81708013610320976801bc1084006f) (ReplayFast.packedGroup 0 0x4d85bf801360a92004d82fb801360552004d814180136061a))))
def a22 : List (Nat × Nat) := [(4,0x35883fc1c80c005682100c0030), (5,0x35899783880c005681fc060010), (6,0xe203f41c80cf064831c13e084), (9,0x1ac43880f8072030015c0ad0420180060010), (16,0x17004001e40ec07403881b80ca03c01c00c8060014), (27,0x1fa0ec06e03681aa0d006703341920bb), (38,0x68932f974838817007e83841b40ce05f02ec16e0ad053027c138098048023810808003c81c40dc068032013c09003c01800a4032010)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1770 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1770 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1770 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1770 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1770 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1770 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1770 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1770 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1770 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1770 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1770 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1770 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1770 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1770 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1770 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1770 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1770 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1770 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1770 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1770 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1770 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1770 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1770 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1770 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1770 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1770 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1770 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1770 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1770 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1770 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1770 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1770 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1770 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1770 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1770 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1770 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1770 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1770 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1770 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1770 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1770 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1770 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1770 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1770 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1770 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1770 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1770 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1770 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1770 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1770 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1770 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1770 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1770 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1770 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1770 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1770 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1770 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1770 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1770 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1770 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1770 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1770 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1770 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1770 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1770 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1770 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1770 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1770 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1770 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1770 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1770 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1770 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1770 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1770 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1770 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1770 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1770 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1770 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1770 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1770 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1770 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1770 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1770 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1770 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1770 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1770 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1770 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1770 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1770 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1770 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1770 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1770 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1770 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1770 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1770 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1770 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1770 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1770 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1770 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1770 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1770 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1770 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1770 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1770 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1770 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1770 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1770 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1770 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1770 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1770 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1770 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1770 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1770 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1770 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1770 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1770 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1770 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1770 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1770 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1770 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1770 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1770 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1770 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1770 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1770 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1770 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1770 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1770 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1770 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1770 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1770 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1770 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1770 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1770 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1770 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1770 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1770 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<1770 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<1770 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<1770 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<1770 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<1770 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 64, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<1770 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg143 : ∀ i : Fin 64, outRef (9152+i.val)%2≠0 → outRef (9152+i.val)/2<1770 ∧ newAt (outRef (9152+i.val)/2)=(9152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg144 : ∀ i : Fin 64, outRef (9216+i.val)%2≠0 → outRef (9216+i.val)/2<1770 ∧ newAt (outRef (9216+i.val)/2)=(9216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg145 : ∀ i : Fin 64, outRef (9280+i.val)%2≠0 → outRef (9280+i.val)/2<1770 ∧ newAt (outRef (9280+i.val)/2)=(9280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg146 : ∀ i : Fin 53, outRef (9344+i.val)%2≠0 → outRef (9344+i.val)/2<1770 ∧ newAt (outRef (9344+i.val)/2)=(9344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<9397) : outRef i%2≠0 → outRef i/2<1770 ∧ newAt (outRef i/2)=i := by
  by_cases he0_73 : i<4672
  · by_cases he0_36 : i<2304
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
        · by_cases he27_31 : i<1984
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
              · have h := routePg30 ⟨i-1920,by omega⟩
                rw [show 1920+(i-1920)=i by omega] at h
                exact h
          · by_cases he31_33 : i<2112
            · by_cases he31_32 : i<2048
              · have h := routePg31 ⟨i-1984,by omega⟩
                rw [show 1984+(i-1984)=i by omega] at h
                exact h
              · have h := routePg32 ⟨i-2048,by omega⟩
                rw [show 2048+(i-2048)=i by omega] at h
                exact h
            · by_cases he33_34 : i<2176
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
    · by_cases he36_54 : i<3456
      · by_cases he36_45 : i<2880
        · by_cases he36_40 : i<2560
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
              · by_cases he43_44 : i<2816
                · have h := routePg43 ⟨i-2752,by omega⟩
                  rw [show 2752+(i-2752)=i by omega] at h
                  exact h
                · have h := routePg44 ⟨i-2816,by omega⟩
                  rw [show 2816+(i-2816)=i by omega] at h
                  exact h
        · by_cases he45_49 : i<3136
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
              · by_cases he52_53 : i<3392
                · have h := routePg52 ⟨i-3328,by omega⟩
                  rw [show 3328+(i-3328)=i by omega] at h
                  exact h
                · have h := routePg53 ⟨i-3392,by omega⟩
                  rw [show 3392+(i-3392)=i by omega] at h
                  exact h
      · by_cases he54_63 : i<4032
        · by_cases he54_58 : i<3712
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
              · by_cases he61_62 : i<3968
                · have h := routePg61 ⟨i-3904,by omega⟩
                  rw [show 3904+(i-3904)=i by omega] at h
                  exact h
                · have h := routePg62 ⟨i-3968,by omega⟩
                  rw [show 3968+(i-3968)=i by omega] at h
                  exact h
        · by_cases he63_68 : i<4352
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
              · by_cases he71_72 : i<4608
                · have h := routePg71 ⟨i-4544,by omega⟩
                  rw [show 4544+(i-4544)=i by omega] at h
                  exact h
                · have h := routePg72 ⟨i-4608,by omega⟩
                  rw [show 4608+(i-4608)=i by omega] at h
                  exact h
  · by_cases he73_110 : i<7040
    · by_cases he73_91 : i<5824
      · by_cases he73_82 : i<5248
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
              · by_cases he80_81 : i<5184
                · have h := routePg80 ⟨i-5120,by omega⟩
                  rw [show 5120+(i-5120)=i by omega] at h
                  exact h
                · have h := routePg81 ⟨i-5184,by omega⟩
                  rw [show 5184+(i-5184)=i by omega] at h
                  exact h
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
              · by_cases he89_90 : i<5760
                · have h := routePg89 ⟨i-5696,by omega⟩
                  rw [show 5696+(i-5696)=i by omega] at h
                  exact h
                · have h := routePg90 ⟨i-5760,by omega⟩
                  rw [show 5760+(i-5760)=i by omega] at h
                  exact h
      · by_cases he91_100 : i<6400
        · by_cases he91_95 : i<6080
          · by_cases he91_93 : i<5952
            · by_cases he91_92 : i<5888
              · have h := routePg91 ⟨i-5824,by omega⟩
                rw [show 5824+(i-5824)=i by omega] at h
                exact h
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
              · by_cases he98_99 : i<6336
                · have h := routePg98 ⟨i-6272,by omega⟩
                  rw [show 6272+(i-6272)=i by omega] at h
                  exact h
                · have h := routePg99 ⟨i-6336,by omega⟩
                  rw [show 6336+(i-6336)=i by omega] at h
                  exact h
        · by_cases he100_105 : i<6720
          · by_cases he100_102 : i<6528
            · by_cases he100_101 : i<6464
              · have h := routePg100 ⟨i-6400,by omega⟩
                rw [show 6400+(i-6400)=i by omega] at h
                exact h
              · have h := routePg101 ⟨i-6464,by omega⟩
                rw [show 6464+(i-6464)=i by omega] at h
                exact h
            · by_cases he102_103 : i<6592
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
              · by_cases he108_109 : i<6976
                · have h := routePg108 ⟨i-6912,by omega⟩
                  rw [show 6912+(i-6912)=i by omega] at h
                  exact h
                · have h := routePg109 ⟨i-6976,by omega⟩
                  rw [show 6976+(i-6976)=i by omega] at h
                  exact h
    · by_cases he110_128 : i<8192
      · by_cases he110_119 : i<7616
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
              · by_cases he126_127 : i<8128
                · have h := routePg126 ⟨i-8064,by omega⟩
                  rw [show 8064+(i-8064)=i by omega] at h
                  exact h
                · have h := routePg127 ⟨i-8128,by omega⟩
                  rw [show 8128+(i-8128)=i by omega] at h
                  exact h
      · by_cases he128_137 : i<8768
        · by_cases he128_132 : i<8448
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
              · have h := routePg131 ⟨i-8384,by omega⟩
                rw [show 8384+(i-8384)=i by omega] at h
                exact h
          · by_cases he132_134 : i<8576
            · by_cases he132_133 : i<8512
              · have h := routePg132 ⟨i-8448,by omega⟩
                rw [show 8448+(i-8448)=i by omega] at h
                exact h
              · have h := routePg133 ⟨i-8512,by omega⟩
                rw [show 8512+(i-8512)=i by omega] at h
                exact h
            · by_cases he134_135 : i<8640
              · have h := routePg134 ⟨i-8576,by omega⟩
                rw [show 8576+(i-8576)=i by omega] at h
                exact h
              · by_cases he135_136 : i<8704
                · have h := routePg135 ⟨i-8640,by omega⟩
                  rw [show 8640+(i-8640)=i by omega] at h
                  exact h
                · have h := routePg136 ⟨i-8704,by omega⟩
                  rw [show 8704+(i-8704)=i by omega] at h
                  exact h
        · by_cases he137_142 : i<9088
          · by_cases he137_139 : i<8896
            · by_cases he137_138 : i<8832
              · have h := routePg137 ⟨i-8768,by omega⟩
                rw [show 8768+(i-8768)=i by omega] at h
                exact h
              · have h := routePg138 ⟨i-8832,by omega⟩
                rw [show 8832+(i-8832)=i by omega] at h
                exact h
            · by_cases he139_140 : i<8960
              · have h := routePg139 ⟨i-8896,by omega⟩
                rw [show 8896+(i-8896)=i by omega] at h
                exact h
              · by_cases he140_141 : i<9024
                · have h := routePg140 ⟨i-8960,by omega⟩
                  rw [show 8960+(i-8960)=i by omega] at h
                  exact h
                · have h := routePg141 ⟨i-9024,by omega⟩
                  rw [show 9024+(i-9024)=i by omega] at h
                  exact h
          · by_cases he142_144 : i<9216
            · by_cases he142_143 : i<9152
              · have h := routePg142 ⟨i-9088,by omega⟩
                rw [show 9088+(i-9088)=i by omega] at h
                exact h
              · have h := routePg143 ⟨i-9152,by omega⟩
                rw [show 9152+(i-9152)=i by omega] at h
                exact h
            · by_cases he144_145 : i<9280
              · have h := routePg144 ⟨i-9216,by omega⟩
                rw [show 9216+(i-9216)=i by omega] at h
                exact h
              · by_cases he145_146 : i<9344
                · have h := routePg145 ⟨i-9280,by omega⟩
                  rw [show 9280+(i-9280)=i by omega] at h
                  exact h
                · have h := routePg146 ⟨i-9344,by omega⟩
                  rw [show 9344+(i-9344)=i by omega] at h
                  exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<9397 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<9397 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<9397 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<9397 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<9397 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<9397 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<9397 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<9397 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<9397 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<9397 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<9397 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<9397 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<9397 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<9397 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<9397 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<9397 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<9397 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<9397 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<9397 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<9397 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<9397 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<9397 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<9397 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<9397 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<9397 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<9397 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<9397 → wantedMask (newAt (1664+i.val))=get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 42, newAt (1728+i.val)<9397 → wantedMask (newAt (1728+i.val))=get4 s23 (1728+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1770) : newAt i<9397 → wantedMask (newAt i)=get4 s23 i := by
  by_cases he0_14 : i<896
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
    · by_cases he7_10 : i<640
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
          · have h := newPg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
  · by_cases he14_21 : i<1344
    · by_cases he14_17 : i<1088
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
      · by_cases he17_19 : i<1216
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
          · have h := newPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
    · by_cases he21_24 : i<1536
      · by_cases he21_22 : i<1408
        · have h := newPg21 ⟨i-1344,by omega⟩
          rw [show 1344+(i-1344)=i by omega] at h
          exact h
        · by_cases he22_23 : i<1472
          · have h := newPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
          · have h := newPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
      · by_cases he24_26 : i<1664
        · by_cases he24_25 : i<1600
          · have h := newPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
          · have h := newPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
        · by_cases he26_27 : i<1728
          · have h := newPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
          · have h := newPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
