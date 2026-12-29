import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x5ab16a2279c8b73a387b71ea8e5e1ea4ee739756a15a7c965259cd3525896ba37107c91f4d6b935345a116e0af55a6cbd55ad969a2c784c8144449114f074d128886513a169919fd69808347dd1f702095a5c67b1a0c13b19f067a19e413706fc394070827609d0273078c1c807181c5 else (if page < 2 then 0x47f11fa47e51d345c116e3d14f463d1cfbc3ef56f75bd96f45bc56ed5b916df5afd6af5a996f35bc0dd93c18f8f5bc96ef5b1d6a43560d633bb8d573590eef3e056ee5bb16cf5b196bd5ad16ad5a8ccc22f80bec3a6ce993e2cb2c0004e662cc0e635bad6e95b996e15b6d6c55af16b3 else 0x10a841610143ee0f683b80e9d0174028ff63fd0fdb3e78f943e40f873dc8f553c30efd3bc0ed73a70e683898cd52fb8b5a2cdca7e29489fe25f48ba1fa87bc1a3428308941d3053c10256a55b659494d853594de519140058753b6347135152514e7539921a4865190463d18e4635180)) else (if page < 4 then 0x282864617e45f808441e704f01225c8d71f3074c1c305cc163050c0e3018c022fecbf92fdcbf52d90b632d80aa12a80a9e2a74a832858a1023948e323508c5214082520908232084820207c81e205080c1fc06d41b4c6d21b446d01b246c31ac0696180443210c443010bc42d10b042b else (if page < 5 then 0x3fa4ff2403d0085c757175c597155c497115c4170f5c3970d5c3170b5c250000074d3936f430f273169053c14ef59f967459c96574cad55351ed3324448fd52d64f8c38b8f7e3dfc7e839c068c1a24e2d22acbdb2298dae22a0bd71e98b261e24d301e7cb1f1938df235ecce12928a0c else 0x5b4230062c61f06246320579505542140d515018d599d5c44a911b75720ef34f6d4514a695d8576926e45a11b0519d2a6584419b5c807523564440483d71a216001848e4de625a0e122f9d718002c00917d000e34a8c292e58acd36a4f443af88571c20f7c3da4ece3a1cf8a00f4e54))) else (if page < 9 then (if page < 7 then 0x5634ad02ff4bfe3da8b972b38d2b30a8daa3954e883a24b982b3cf0136acd2c30acebf1a94a942a54221052c7a23498a222d1867004746362f7012b46308302838d7646d918a4a18118045963221f08a704a818a06d4f0e3a78a3906941a40568e0738282eb0ba82f20c40ea43254c98 else (if page < 8 then 0x491d187353cfff0f943fa0f086bd1af86f8200c6a7184cc1e307cc0f2b30b79288466605b85483b309a4352022a0c7c25004242f0371c1e6065cd465c6ca1f1860f7a51b046d3d0850751c106d37b45cd1859391068cf0d004571e5624f5a18744773ae0a1e185d721161822f0cb8dcf else 0x2470b922438ac4200870a1b54ebb1c10f372480859281ca0822ed1b541b85763f4818e2c442da11e41ab17507b00b8cd6e1cd04c9298d1ba125c2980a9425304d07b636c8d272c4c2a712d4f5e1dacef20978760054c5b908ecbac06609bd1ef8d5b376063837205893a4d217484ceec)) else (if page < 11 then (if page < 10 then 0x12601f53fc09192344e533cb45ef0c394ab1efc13619543ff27b89fa09acdd0220cd9847780342b2cf352a9091b2e4c6f624006c82db0c182e291c741485f7406cd402a04ea0396c4354590163220015b22c4b2e4770b34294c64827e4a23351cf574f248913b007ad0998852238046e else 0x287446c26cc7e946a043f0b1cb3f53941195c1c7b95c1813000548264131280199ca6511ac9ec4edc01455494933f30fcb53b562e59b8a44537d72451d817c10f8bf3346946f4858687320c3ab5c643a501405ed31d825119a42b216889b50668231573d5ce34505810b205a41cc9215) else (if page < 12 then 0x39849661d74a6711c48993f60a0b354d31e2b5118b569c3e421a8b2926ed36702084ff55cd70852d8707247c3c121ccfef04142272cf001b3f3ca922b4465d44a132100cc9f624195f031cc1d45448dac1178f403fa0f413f2070617f08554d24dfa3878e241ebcd960b901502d50c74 else 0x6088954ca02b627b507d41149ea024521419e061b22c09eb15ccdf52ea45a707410142c950ae1a88692273ce0813d04c7044458418785cb0a98846215876e35492811cf8d32324077b18cc58234784cd19cc2b332082dd1370a6626485944335566509c47846fc5922cd8d9713589be)))) else (if page < 20 then (if page < 16 then (if page < 14 then 0x1774eaa546d5615991446397c1d14e413ee589966c54b952f4e9552a548d66d5a4d4354a4d3875095420505541650b511353054d2547556456795fc59cc282395d11659d54b753f9506510543f516c4231b3cc282a4cac9204c6a411743f91044b903cc041741191923f240954e0d048 else (if page < 15 then 0x46b896958815ff549906557cd24450ccac052f14ff53094c3468cc8b0534e7138a4224465d12358e56764528e2a25c49723c58f8d3e003a30e881ef3a48281518cf13074936e0e4897325d4f9a5a4948144e154b572d3fc566966b4a3ce10037161644356354ce95f60e3961358dd614 else 0x4390bcf27006a81a408041afce4a02245cf1308b6e39204f53d8c1f903a423e0aa048104b42393b2006c0cbd14745204344fe114d0c253e43dd54840e4d3252c355bc2a8d0c6432c181418c48259315fd58c0ec61c0533c3fa8f642ee8d664dc512e52e95d3376c521137963103d9439)) else (if page < 18 then (if page < 17 then 0x154509e520cbd246f4afa2624ffd57b547a4a882f13510ee03a6143451602bd4de13654530f743dc099159e54a258fc9d33acceda3dcc106452d63e3f9560157b16403b7167a4fdd46652f54c73924a9627106a14a2d23252c14ad43b84b94eacf6232b54a112b90f3547cf993e70527 else 0x3b614b43014c794900a9a3b794b543c832c49d542c3e4d4b25224a995731713438d3301f550d72708dc2350cc8a36e8d493c9537249c143d490cdc33ad07753280e014190d6f3de04f81f18d3b13bd43b44d1201041d394322567844e53f042d513b5a04bf63b109de58f4ab63b7cedb) else (if page < 19 then 0x4ea54855934bb859dc27748a93fa2d7907246c8d654d807b83b8cee438749943c6885349c86bc49b528743850da1ae90e256990b2557806f4db137a43547eb587d3ba0ec49213dbd1b343210d6367512d0ebd11043f0f7132cca8e25b8eca1f591c04f08a4c2db45712ed8b0e321417a else 0x4e1105e5340db32c601030e689cd3cf515d2248af83a74cab32c9417436c305507803127592994500fde326542f34c49ca1dd80a44cf8cb6385ccb732e136a407850111d0b073b5867236853c31ff927f33d47fd1fbd06244a8e2306cd3b83b656684524dbc403910335b42cb44e9581))) else (if page < 23 then (if page < 21 then 0x2045380e589e244bd0dd432850514d44761a7c01301e504236dcd410c70e3e38fce45391d0ab0ab071543253fb4ec49781df431b2190cbf369cbbd174079a2bb4b0c179529f58f13be14894fd4e4c0a527600c724ad38826e450c222cc1232a536427648855064c8d36d8e020298979 else (if page < 22 then 0x382c74c1ef4cb91d08cb414bd0a92ecc88c25a80ac1c9462132a871d02b4f602f380e315181660b1053315bc4c413ec72a142428e0cf10b9275c9d422d49b20b382d50b449b11ddc9af27850774a6c9c114e8545158056e381056d0adc2d24ef457243311ea03c0dff18a056215593e8 else 0x3e750b642f04f634f451a3088b5c1464c262c18325407d3824e14b142da04152da90aa43650b31d850a803684f954705931e150b140c453d1d705751fc4ccb0be050b41642c321e4997122833b2c413694d9899626689f7327c9f52c5889b415503841bc5ce4fbc4f742ec0941c44f95)) else (if page < 25 then (if page < 24 then 0x4dc15dd4a751224dd50764dac5ad401c6954ddd0a42bacbc64e788292a6d39c167c5a031e0bc74ee428a10cc4862c542632ec527a22908684e613a83f91278548826741c50fe10e14222eb93a10b14bef2ec1478569557749d8e252ffd07e4d58dfd4a852a041fc4e62c3d5310b08b69 else 0x34f105c333539f511d04e3f8112c3b5529041e87385108af428d93763f7cfe63ce82af1e6cf3916e90e640e905641512a543a8c8f32702130f4d0a041b0a9f43a07883e7cbf241c06fa1be46a0417ce0934e8a9120a8fc03310cc60b806e23864bf0434537f4dcc5b71a5cca516d80e4) else (if page < 26 then 0x15304ad12a07581554727511492a25d84af15685241388ca82ab8532010076526b879e126cd332530ca22ca04d525849602c683fd2664fbf3d244283274f4a41f0cd916d058d14805a534dcb0511045d20b78aee266054724dccb50c8450e14b493a2208c191c7110137687a70bbc736 else 0x5c9cc253f18c7c1364b1712204362c20c2112d8fc352a45d313384d40f347310f2c77340083be3090fc20ac4b0a2c2514544fc29a0a4c2993ac848544944bd0a7029d0a6c5a31524b6712f03c5121c3b22be458e3f14757527c6a90fecfc71290fc10f18cbd12d0a8412647bb12c8c8e)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x58b562d3fed62d58b562d58b43d858b562d3c144f40aed62d58b449058b417801d162d24c843e58b562d58b562d169562d1164f0d58b562d58b4a9658b407a249056758b4faf3ef051c1c88b663eb870c4f1c5213f04292302452d147c0401598001001c91c2d9445a248cb941458b97 else (if page < 2 then 0x58b562d260562d58b562d58b4b93148162d58b562d58b562d58b562d58b42a058b44e658b562d58b562d58b562d58b562d2fac32458b4a5a2040ff23eb4526029d62d58b562d58b562d58b562d58b4c0a58b562d35b162d58b562d58b562d58b407b1c9849158b4fef2ff506d58b562d else 0x58b562d58b562d58b562d315962d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d1c2162d58b562d58b562d58b562d58b562d58b562d58b562d58b446b58b562d58b562d58b562d58b562d140162d25c162d14a500058b562d128562d58b562d1c3c52c)) else (if page < 4 then 0x58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d158962d58b562d58b562d58b562d else (if page < 5 then 0x58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b441158b562d58b562d58b562d else 0x58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d))) else (if page < 9 then (if page < 7 then 0x58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b4a9b58b562d58b562d140d62d58b562d58b562d58b562d58b4a8c58b562d58b562d58b562d58b562d58b562d58b562d else (if page < 8 then 0x58b562d58b562d58b562d58b562d58b562d2a6962d58b562d58b562d58b562d58b562d58b48bb58b562d296d62d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b450558b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d else 0x58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d)) else (if page < 11 then (if page < 10 then 0x58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d else 0x58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d) else (if page < 12 then 0x58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d else 0x58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d)))) else (if page < 20 then (if page < 16 then (if page < 14 then 0x58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d else (if page < 15 then 0x58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d else 0x58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d)) else (if page < 18 then (if page < 17 then 0x58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d else 0x58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d) else (if page < 19 then 0x58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d else 0x58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d))) else (if page < 23 then (if page < 21 then 0x58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d else (if page < 22 then 0x58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d else 0x58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d)) else (if page < 25 then (if page < 24 then 0x58b562d58b47a658b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d else 0x58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d) else (if page < 26 then 0x58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d else 0x58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d58b562d)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then (0x16108cd84223840ba059010fd030817403bf40ba05b026f90308164033840b204900cf90308164093640ae04900cf903081640af840b2057024d3c22349088ff01f80dc03ffc07e03b00fff01f80ec06ff80ec06e01f9d847ff81ec07e03b9d02e807c03c01d80c805401a9d02e80f403e01e00ec06401a9b847ff81dc07e037e20310148047880c405a011e203101680a65a111e206d01880b65211f948447881a4062029c202100c80470808403a0118403a019008e1010807c0238404201f00cc201f00c80470808403e01d8403e01d008c7c223f807c0360178e8446d807c03600bb601f00e806fb00f8074037f00e806c01719088d9010806402ff80dc03e017ae01f00b801eb80dc032017ae01f00c805f700f806402ff00c805c00f8804401a009c4042011007e20110078026680b402200d9a01d0088036d00e804401bd008803401724052011004c900c804401348064022009,0xab90aa30a8d0a5f0a310a0309d509a70979094b091d08ef08d908c3089508670839080c07f607c80764070006ea06bc068e06600632061c05ee05d805c2059405660538050b04dd04af048204540427041103e403ce03a0037203450319030302d502a8027a024c021e01f101c50198016b013e011000e200b50089005b002d0000) else (if page < 2 then (0x6682b411a08bcd04e82341175a09d046822f24152099044e482a4112087a904c822410f020790388186040fa071030c081fc0e20618103f81e40e30207f03e81c6fe17dbf85e6fe171bf8586fe14fbf84eefe137bf847efe119bf8446fa171be8587f81f40f603bfe07d03d816ff81f40f606bbc85c6f2161bc84a6f2111fe07702b80dff81dc0ce037fe077033815fc81dc0ae037fe07903b80dff81e40ee057fe07903b819ee2161b8853ee212db884a6e211fb88476e2119b88447881bc0d2031e206d02680b7e81c40da02dfa0710368137881b40d604dfa07103681af881a4092029f207103480a7c81c40d2049e206903380a7881a40ce049b0853ec214db08526c213bb084dec2129b0847ec211d,0x88b085c082d07fe07cf07a007710742071306e406b506860670065a0644062e0618060205ec05d605c005aa0594057e0550052204f404de04c804b2049c046e0440041203e403b60388035a0344032e0318030202ec02d602c002aa027c024e022001f201c401960168013a010c00de00b0009a0084006e00580042002c00160000) else (0xba057024007402e0085702b012002e0160042b815009001700a00215c09e04800b803c010ae04e024005c01c00857026012002e00c00433012004c009804202081fd03efd81efe40f3ee077ef037f681b7ac0d7d2069e5032f08187740bbb2059d702bea81573409b92049bf01fd880c6b405b5602ba9014d3809e9404b420219f00fce80766c037320199700bc680362c0171200987003c28017ec1d60db05dfe83ec1d60bb8083e41d20d9f90748324153d20e706482a7e41d20e7054f083741b20a1fd06e833413bfa0e106e8337e41b20d704cfb02f81700b7059025806d7e0b7059825efc15e0ab053f582ec15e0abeb05d82b4157760ad055822ebc15a0ab045f382dc14e087e7054829c10f6e0a9053821ebc1520a7043eb826412e087,0x90408bb0872082907e00797074e071206fc06e706d206bd06a80693067e06690654063f062a0615060005eb05d605c105ac05970582056d05580543052e0519050404ef04da04c504b0049b04860471045c04470432040303d403a403750346031702e802b9028a025b020501d601a701780149011a00eb00bc008d005e002f0000))) else (if page < 4 then (0x4e023e806402b7009d40272c03600bd80340173805c00f7004801fa01cb78b1c0ff81f80ae03f01f005dfc0f805701f80f002efe07002b80fc0600177e038015c07c03000bbe01c00ae03c018005dfc0cc05701f809802ecc06402b80980480177002e815c06001d00bbf816c0ae03f00d805dc00b6057018006c02ec805b02b80900360175d02d815c03a01b00bbe015c0ac03c00b8059c00ae056018005c02cba05702b007402e0167f02b815007e01700a3f015c0a803e00b8051c00ae054018005c028ba05702a007402e0145702b015002e01600a2e816c03a01b008ee815c03a017008f8015c09e03000b803d740ae04f00e805c01eae056027805c02c00f5702a013c02e014007bf81f809c03f01f0039fc0ae04e01f805c01cfc05702700f802e00e7c02b813807801700733015c09c02600b8039900ae04e012005c01cba057027007402e00e5b02b81380360170072b815809c01700b00395c0a804e00b805001cae04f027005c01e00e7f02b813007e0170063f015c09803e00b8031f00ae04c01e005c018ba057026007402e00c5b02b81300360170062b815809801700b00315c0a804c00b8050018ae04f026005c01e00c57027013002e00e0062d813c03600f004ff815c09003f00b8021f80ae04801f005c010f805702400f002e0085702400e602e0087002b812006001700433015c09002600b8021900ae048012005c010,0x1037102410050ff30fe10fc00fa10f810f620f4a0f320ee90ea00e570e0e0dc50d7c0d330cea0ca10c580c0f0bc60b7d0b340aeb0aa20a590a1009c7097e0942090608bd0874082b07e207990750070706be0675062c05e3059a0551050804bf0476042d03e4039b0352030902c00277022e01f201a90160011700db009200490000) else (if page < 5 then (0x1da41f80f803e01e3b583e00f1dac1fc07eed60fc03e70236deb0344eae343e8832fe8632ee5e31be5c31ae362fde342fcdfa2e9df82e8dd02d4da62bff6907f03f00fc07caa808604200180097e04001fc0fa06e02f00ec06f7e04001fc0fa06e02f00f80770006102f01600a003e010007c03400eb002000c205e02e0140041fa0f907afd83ac157de0eb055f5839fac1cbce0e5fb06e836fd01780b80590290129760b7059d682a414b3a09904ac38217e81e40ebec0d602bf606d035e9033811fb81a40cfac0cfec0b601bba05b025f702b805eb811c02fdc0ae047fa03d00efd01e80b7d0168077e80f4077e80ec03be80ec05be4072019f2039014f202900cf901c80df901b8067901b80a7a8057a80f7d01cf6037019da029012d6023,0x8fd08be08990874084f0837081f080707ef07d707bf07a7078f0777075f0747072f071706d80699063505d1055404fd04db04b904970482046d0458043603ed03cb03a90387037203510330030f02ee02cd02b90298027702560235021401f301d201b20191017101510130010f00ef00ce00ae008e007a00660053003300130000) else (0x4400a0030010004401c00888014006002000880380191802c00e004001900a00223005801c008003201600a46007002000c80580280088e017007802000e80680291002800c00400110060022000fd07a03ac1760ad8003f41e80dc06682b7f817e0ba05b02b813d0007083781b80d00504600b002000c80580110107f03f01f00f00704001fa0f40760370179e00b105702b0150090e805c02c01520a40444001fa0fa07a03b01797804001e40ec06802c7e03801ba0d40660272000e106f03601a00a0e005082781380980484001fe0f6077037817d0007f83e81dc0de05f6f02f814009f04b023b1814c096047022010f700b00548298148088e805c02c01520a60527803801a20cc0640243f01e00ed07503901991803a8160040019004740381ff03c81840a003700f8066f008003c81c40ce05801bdb024006c010ee05f02c015e09b045f02358da604e0072aa002800c004bc05802b41540a40465f010007d03a01b00b803cbf02000fe07d037017807601fbf02000fe07303700fbab1c0c1c8071036819805bbb0d5fc80d4066032008802400a0030013901680ac054011004801400600245c0e405a02b01500251701100480140060026362fc82d806d8d8bf20ae0175fa2e882b00597e8ba20a801465e31a82e8075c08dda0e00306da35783581a805602a5a82bf82700396a0afe09800c72c38b83980cdcb0e060e40326da35883500a9ac0d0e0cc02675639683a80d55501140840050013441974190048,0x111f10c81071101a0fc30f6c0f150ebe0e740e2a0de10d970d4d0d030cb90c700c270bdd0b930b4a0b000ab70a6d0a2309da0991094808ff08b6086d0823080b07b6075f073006e706cf06aa0678062f05d80574052a04d104b9044a03db03910347031502e302b1027f024d021b01cf019d016b0139010700d500a3007100320000)))) else (if page < 9 then (if page < 7 then (0x3f41f20e807083601717e01d00e705c02dc1600ad0145f905b02b806c02ec6c0b605700d805dc501c8064ba60ac0165d305400a2fd82d806d7ec15c02ec6e0ba01d65f0640123448330099ab819804cbf00ac0165f805400a36d83680b597017403ac680b601b63405700bb5883581a805602a57f04e0260038018ba20ac05400b00517e81580a801600a27406b02d80f807803b005cd816c07601f00e006e032003de00fe079038812406e019f607382f816e0b205480da5004901c00c00520260125c40f406e03601ac09402ab081d80bc05802b811802d61023009802c00e004001e3805c01d808003e01d00a5f010007d03a018409a02d8c016003e019008801fa01700b0054829010f748afe0b604e00d80392c03600f006002d011de010007903981a0071ce0b805802a4148088b705802a4148099043f702f815e0aa054823a2c05601b007802e0068b015806c01800b801bf01f00f50720352c008003881840bc04d0100076740ba03f816c07c03b0190076300370100064028011003c600b003800c8058028008a401a00b005002481180117e04001fc0f4076037017ac008003081780b80580284b00d803c01800b40540249401a007003001480900112801c00c0052026012002220050010004401c00c0045f810007f03b01b80bc03ebf02000fe07a037017807d1e02f00f803e01a00b003a3c05e010007c0340160074780bc03e010007c02c00e8f017807c02000f806801d7004001c40dc06c0340142e008003881b80d00500185c010007103701b00a0030,0x11ca1181111b10dc109d10781053102e10090fe40fbf0f9a0f750f500f2b0f060ee10ebc0e970e720e330df40db50d760d1f0cbb0c640c0e0bb70b600b090ab20a5b0a0409ba0971092508db0891084807ff07b6076c072206e60682061e05c70570051904c2046b041403bd0366030f02b80261020a01b3015c010500ae00570000) else (if page < 8 then (0x1d60cd05d82c015a08cb7054828013a099043de00fe07d03c812406fcfc1fc0fc03f01f2e9027012001c0085d204f024003c010ba4098048006002155413c09800f0062e9027813001e00c55507002600c0018ba409e04e007803974813809800e0063b501a80cc064009d5507e02b80f802eaaa0fe05701f805d5541980ae02600baaa83f815007e0145a705b02b006c02ce06023b604001fc0ec06e02f00f8070037019005a2007103080c00400110070022c008003f81840b004900f80475883500fe07b03c81dc0c8054fe07d03881840bc04d01d8082fc07f03c81c40dc05e01f00de2007103080c003e01100700323c05e01f00ec04001f00e803a000fa06102f014003a019006720350198052025009002800d1e02f00ec04001f00b003af808003f81f40e804d01dc7807c02000f805801a00b8c01840aa03801000640117e04001fc0e206702f00f806fd5cd63ac4047ac4027d58e0607d03881b40cdf20e705b82c01520a4afc0900086b10700182000fa071037013406002000e8047341780b005682a8149f20e706402c01520a404c02401097c04001f40e606c01e5c010007d03881b809a030008d54009fc83241600a905202665003801800a4046008bf02000fe073037017ba001c80b405602a004801400600273e376c001f20f60708354171da8d5e06a0330192000c205e02c014007002000c80580291802c012407002000c8050023abc1c006002d01580a9da8d5e023e046af009f6a381ca00d004901800a404c0118003081780b8050018008002200e0064780c205b01f00ec04001f0075f010007f03e81b00b803b,0x1295124c120311b9117a113b10fc10bd107e103f10000fc10f820f430f040ec50e860e470e080df00d660d020c9e0c380bd60b720b0e0aaa0a4709e5098e093708e008890825080d07f507dd07910748072306fe068e064505d5058b0527050f04c6047c043203bf03a7035d031e02a1023d01f101cc01a7018f013800bb00570000) else (0x2aa83f813c07e00f55507e02b00f802caaa0e004f018003d5541c00a803000a2aa827813801e00e5d004c0062aa82b813002e00c76a2d381680ac054aaa0fe04c01f80315541fc0e003f0182e8027803d74013801cba05a70115d22d4808ae9169c13c02200f7c03c01c80c805c02c01520a40447403201700b005682a41300900425d004e0260042011d620738c01e40c202000c80580117004001e40e206e02800c005310030813406002d010004401d0006102f012407001900a0047e81c40dc06802800c00520260045fa05602a00e2031008d8010006102f01700a00198f00f804001f009803af008003e81e40d005701c4001840bc05002680b403a019ba409e04e00840320119b02d80ec03e01d80e006e026e805c02c015a0a90444001840bc04d01e00740320118801c40a002900f806402200e8801c40a0029010006402200e8e017004001d00d00323005801c0080032014003eb103c81680b2019e8070235785f810007f03701900bc05401f00efe41ce0be05b82c8152036eac7030b802000fa07103701400600298801c4092030010006402200ee204d01e00b405202000c8047ab1c0c1cc0e40330193811abc2c008003081780a004d0100067ab1c0c2f00e403f81e40e206a0320162000e206e036014007803001680900190007903081780a0049014808003340076030016809002200e0058022000fa07a03a01c40dc05001680478812406e02d014808002200cbe04b010007d03580ec06002df2071030817809202000c8023e81c40dc068030817809a020b082000fa07a02e008003a01abc02000fe07903a016006f7c04001fc0fa07403600ee3807d02680b404001d00a5f010007d03601840b603b8003881b80920290130046f807d03d01c40c204deb06682c015a0a4045dd82c015a0a404e822ef007f03c81a00c2057,0x151614d714981459141a13db13b61377133812f912ba12951270124b122611e71177110710c810b010590ff50f910f2e0ebf0e730e1c0dd20d7b0d180ccc0c680c1f0bbc0b580af40aaa0a530a14097a092408a4084007de079207120692061505a5053604c604640400039e033c02d80281022a01d3017c012600dc0093004a0000))) else (if page < 11 then (if page < 10 then (0x4700fa04d00e80640231c01d8074032011005f3f07f03e00fc078e820f804f01e003d55415009e014007aaa83f819007e0246af07001cc0c17e04001fc0fa06e03201780a803e01b80880251e02f00dc04001f00d003b341780b005682a81536104001f40f4061010007403518030812404001900b001e000f206803081780a002000c805ae90278130090030808402174013c0900308086e80278130090010ff03e81c40dc05e02800ec06e0300168033b585f01f80f803f8170077ac42c00f804001840bc0500100077ac1b60be05d822c075b00b8050026412808d0455d004c00dc0440170050012aa83f015007c01455507e03800f8060aaa0ae05400b80515541f809e03e007aaa83f815807e0165550640260090018aaa0c804f012003d5541500980140062aa82b815802e01655507002b80c002eaaa0e00560180059920a90450227b817c0af05682a411c084afc555009450218109ac42fc08003f81b80c805e02a00f806f8d8ba20ee04c823810803601700b00510007d03d01c40dc06c03401700a1ac42f00d606a02000fe079034015009355415c0900170043dc16c0a8053821ac014007003001000640280110070023e81e80e206c03081780a002000eec02800c005a02a0088038018008b002000c205e02c014003b7004001c40dc06c02800a6f01740b005702b414808c04574037681c40d4069014dfa2e882b0150025ba409e04e026003c015ba409e04e02601200218003881b80d005001c00c00520260124001fc0f207403701a00bc03e01bf0303901a80cc064cb05d0270137748130090030808403bac41f006102d01640a9c0c2f00fc07c03c00e404900cc001c40dc06c02800f005a02900655507f02700fc01caaa0ac04f00b003d740120010,0x142f13e5139b135c131d12de129f126d11d5117e113510d1107a100a0fb10f720f330eaa0e510dde0d950d3f0ce60ca70c680c290bea0bab0b6c0b2d0aee0aaf0a700a310a0209ac0987096508e5086507f50775073606fa067e060f05a0054904f2048f0443040403b8036c02ef027f0240021101c50179011300a3006400250000) else (0xaa8023ed45550480042c00fc07c033019008003081780a00480105d004f02700b601bf807003501900b80500264128088f605f02ec17009604800d80210006102f013406001d008803b2e04e817409e04e00f80780320156582e81580abba003b016809403a01b0036b12e81557579740aaa0e003c8164033da8d5e5d02aaca00d003701800a4022007ed455503501980c802200500180096a0aaa0ae04e00b8039bc0d405f028013e09d0470213781ba0d906a02f814009f04776b07f03e016c080037017807c03801b80c802ddac1fc0f805b01b80c205e01d80dc04dac4ba45550480042e902781380900308087e41b40d904ceaf03901a80cc064011002800c004ba05b02cfa81c80b7054829fab81cbb51d040e5de0e907202af681ac0d4ea0730392e904b013809003601340780300168093e41d40e9054f6839ffe83981c80bb05802b41491002800c005a02000e80440119781740b604800cc0219781740b605700cc05dec0ea07202f816e0a904b00dbdc1ce0b805802a4149960bc05802b414808bba009e04c00dc02f7003c81c40dc06102480c2e9027013009000a8043b51d04d5f6a0aaa0900090043a004780e405e02a00f806e02000f807401c004bf02000fe07d03701900bc05401b808803e012c680b605401fc0f207103701780a003e0185d00f807603001680a804001d00d0032d80fe07903881b80bc03e01b80c802d840bc04d01f00ec03e01d008803a000f207403881b80b0050014804758858010007d03081780a00490104001e40d006102f01400400190047c03c010007c03a0130070032000ff07e83b81c80de06a02fa000ff07c83b81c80de06a02faf816e0b2054826410e0369601f409a030016809002310030813406001d008803ae007903881b00c2029008c600c204901480740339a0bb05802b414808b,0x150c14f414c2143713f81388132512c2124f122011c711a21149111710c0104d10010f9e0f3b0ea10e210de20d960d670cf40cd20c960c7e0c590c2a0c080be60b660b370b1f0ac90a650a1909cd096a092108d80899084207f607d1079206f8066005d3055604d9046a03fa0387031702b6025201ee0198014100ea009300490000)) else (if page < 12 then (0x5c00f207103701b00c2049bf01fc0f206e03080dc03f0007902480c005202000ccd816c07f03c80ec06e0268c00a404001900980465807102680b405201d8403f81f40f607903bca00f207101800a40477803f81e40c205501bfc835c14009f04c82525807d03880b4054029af05682a4132087fd07c83841b20bbaaa09c0480070021fc0fa06101d807c03b7804001e40ec06102480a75885801f008003f81840bc05002680835819741fa0d4066027c13a099aa811e02f00ec06e02000f8044009740aaa12c08e00f006002d0100074023fa0f907083781b00d005bf3e2aaeb032e83f41f20e405802b4153ac4ba455504c0063b51abcba455504f007aaa826012001800870235785e023808003c81c40ce06101d80dc04001dba055507f03e00fc078ba0555002dd02aa802f5817442580cc05602a00780300156af2e803800c005602a007c0360060025d02aa81cefc039015e0ab05380b00517e01f20e705b82c015a0289b02d807c03801b808c02d700b60500278132085f906482a414009904a57e01b807c02e00a0025d004f02700c2021aaa0cc04f013003df00f707803a41c80c88003e81d00e206c03401700a003c0185f805402601200098003f41f40f407302b6e815542740ba03d00f807803bba455507002400c0010d5e5d02aa83800c1740aaa0fc07c01f00f1da8ba05550700183b583f01f0081038f6a3579748aaa09800c4600920380100064027ac4ba455504e00731c16c09804bf3f35785f81fc0fc07c01e00dc064030815007d8d016c09e03f80ff2e02e816c09e01feb10b002000fe06102b01500a004d00cdf02f01760b2056827411603a8f017804001f009803ae8155400f74415c0ac03580ec0570007f03b01c40dc06c02f014007c030,0x142713d01379132312cc1282123811ef11a5115b111210c8108c105010110fc90f720ef20e8c0e190d990d430d2b0cc50c860c3a0bfb0b540b080ae30abe0a4b09cb09a6094d08f4089d0854080b07bf0780074106f8067b063c05f2058c0540050104b50476043703eb03a1036203330299025a021b019b013800ee00c9007d0000) else (0xbf055505602701200500180080022008e206e034014009a03001680a403bfa0cd056828013a094aa811002800c005202000e804401d7401380900308087b01980bc05802b414809c0480213781a80c9056828013e09d04c8238109740130090030808758955023811803c813407602000e8064028004af05682a413a08bd620f906a02f816e0b202a00d803e01900beb12aa047023007902680a404001d00c80580297c04001f40e80710268076e803f41f20d404f8264120061010dd007e83e41a809f04c8184042011d6217e03f81f40e206e03201780a803ebc02000fe07d03c81c40dc06801f80e006002deac70307202000f2071037013406002d0150046e9026012004901480275883f01f00e0040de010007f03c81d00ce038014ea032416e0ad0500274132084cb80dc0460070031978afe0a10110070031ac42c00f804001ec0c205e0280082fc08404001fc0fa079037017807dc08d5e5540b0818407c03b00f8074023ac42c008003f818409a02000c8046aa007402200d0036ae096033015807101e00900230007903081780a0038010006402c014b802000f20710360124060011aa8110038818406002d010006402200eba455507002700c001ced45d22aa8270039ac4cba160066032010007f03081500a002000cf403811abc2fc07f03d81dc0e206402f015006f0007f83901bc0d405d02d81600af04f823ac00cc06402000c205e02a014003a019e0617e04001fc0dc06402f00f8076037e0617003f81e40e407103501900a0030d5e5d02bf15542300e003c80800330007d03081780a002000e806802900071037014009a03c0168090023ec0be05b82c01520a6050826406d0007903401840bc05001480640239701740b604001fc0f206e02f005a800c005a023010007402200e8003c81d80e206e030812406100071037013405a020008803a000c205e028013403a01a008db01fc0fa07903600ec06e026f207103701840bc0490180082000e206802680f005a029008fc83241760b005682a413a084fd07c83841bc0d005d82de000ff07703901a80b704fc600f20490100064028011ea074039016e0b005482225007102480e005a029008de010007d03c81d80e2029fa05f02f01760b204580eac00800308178092019008d800fa071030817809a020,0x1a4c19cc195d191418a1186217f217751736169c166015d3153914e2146f13fc137c12e4124a11fe11bf115b10f810b9106d0ffa0f890f090e960e570df10d740d100c900c440c050b6b0ad10a4609c8094808c8085507e5077507050695062205c0055d04fa0497043403d2036f030c02b6025f020801b2015b010400ae00570000))))) else (if page < 20 then (if page < 16 then (if page < 14 then (0x710288047881840a37e0b7057dc82dffc1c20df8002f81600a0d2059024d9024802784142099e10508277841bc0dc06c0342020fd070f082f81780b805840017c0bc05c02c2e4133fe0ef057ff82fc15f0107f8386020ff07cff837c13f5e09f047d0827c1337e0b704fdf82bc13f7e0a104ff0828413f7e0bb04fc48216c415e0a9b9054df82ec15f7e0bb05bde82efa41b20c9e9072ed0268036681263410bda0e5b105682a6c415e0adbd056c001780b80580282f81780b805802832f83e41c20a0aaa0ac04800b00215541580980160063b5155415c02eaaa0ac05400b00515541f00a803c00a2aa82a013802800e55504e0260038018aaa0e0048018002155413c09000f0042aa82a012002800855507c02b00f002caaa0f807001e00c18d8bf20b101700b0021bc0ad054827c13a09904702139c1920b0054821fb583f81f0081038d5405f02dc1640a904200d803e01900b8013e41920b6054828013e099f906f035019a09f04e826411c084,0xb7b0b5a0b390b170b020ae00ab00a8f0a6e0a4c0a2a09ee09cb098f0952093d091b08f908d608b30891086f084d082b080907e707c507a3078e076c07570735071306fe06dc06c706a60692067d066806460624060f05d205960564052504e604b40475043603f703b80379033a02fb02bc027d023101ce0192015300c600700000) else (if page < 15 then (0x6c0274132088bf01fc0fa07101d807f9419bca0c9ef07202bebc11e084cd064f602b415208cdf06a027e020a803e01e00c0028e105f02b4153c20be05c02bc15bc20bb05782a6000bb05782a67c13209604a0222e008003881b80d804d01857023801f5816c0979c092047d604b005f3831c10f2a085e506afa83979410ba4092047be05700fdf02d807f7817f881bc0d7c40de067de00fbe00f8803c017b40ba04dba04d006c0417e0a1fe06102fe902480268413a099f804401f840be01ffe05f00fff03881be020fd07cf282969410b0105e82c7f417b7a09df905cc041f20e1ee06f03401940c60475f80fe076038818407da005d5066f203501980c80426c83575412baa0c9a701b80bc050025011801dba0d1066ee8357841a20cd,0x8ef08c008760861084c082a080807f307c407a20758072906ed06be068e065205fb05da05b90598057705550540052b0516050104e004bf049e048a0469044804340420040103e003bf039c037b035a0338031902f802d702b60293027e026902460231021c020701e4019b01510140012b00ef00da00c500b00059003700220000) else (0x39017c0af05502981097004001f40e206801800b6c007f03e818409a020ba00a100e0062e9028403c01c00c5d0050807803974014201e00c6ae0260122aa0538220084037017809a03001000440097004001fc0e206c0180046aa044009a03001000640238d016202e0166b032e8130091fc0fa07101d807c03a011ed46af03881bc0c91002800c005a020008802e200300168080022005aa811002800c0040011006440092030010006402200e8f017807c02000f80580231002800c0052020008801ec00c005202000c805002200cd5e0e003f817c0a955002200f0024780b603e01d808003e00ec9042e682175415c0900170043e41c20be05d8277570216e8047813c05701f00880400190075f02e016009f04eeae032f402b41520a6aa8110018008002200fe406b03501900bc050027c13a094eac7030b802000e206402680c00530007e83e81e80cd05e66032015c0a801700a35017c0a004f8274109a80be04f827410955022008402800c00400110044f823c1091e03080f803e016008fe83e41d00d8fd07c83a01c20c9e106f83535881840be054f8066032013007800c648274132096ed610103e01e3ab1c0c0e206f0325c0100071037013406002db701bec032415209d04cec02e0140099042f3039019a0bb05682a7fc1f20e406a02faec0776003f81f40c201d008c780fe03e010007c034011ff06f83523807d030808003a0058002b41520a0,0x106e10250fce0f840f520f130ee10eaf0e8a0dfd0da60d4d0d1b0ce90c940c550bfe0bb40b5b0b040aad0a5609f409b50983092c0917090208c6088a087207ff07c307ab077c073006c0064d060305ba0571053504cf04ad0463043403f803d603a4035b032c02fa02bb0264024f021301d7018e0152013d00f3009c007a00300000))) else (if page < 18 then (if page < 17 then (0xd6065d2aa04400600290100047901a809d04d026412c084c905c02c015a0a90537563819ac0cba17004001c40dc030016f402b4152088b801f40f207101680a7e81e40c205e02680b4041cfc2020e103f01f32f8330191580a8052ea82b014009d0486af08f03801a805401f008003e0160077f03e81e80f205801f00df7601680ad7004001c40dc06c0340137841aa09f8003841aa0a088013406002000e804401d0005802741339a09d04d02672f82172f81975802140cbac40f207103201840a804901800832f8396000f907803541700a8cbe0d5e0465d0b002000fa06102f0140041ac0cba071028eb032e81575819740cbac0cba005d6065d042eb032e8357b583b01b807c03c7e83e41d80e8064eb032e8330191ab81abab80abab81cb0007082f817009dc905c02c01520a605240017c0ad054c001f20f606482c015397c098048bf45d107602a8058028b002000c20550280082e8037011801c00c7703ac17c0af056823b7013a09904674039816c0ae05682a7bc1c80b605702b41560a9e405f02bc152084aa8110042014006002d0100064023000708350192099d5e0fe03881bc0c97004001c40dc0650184001f20f407803601900b805444009203000f8064023c80be05782b41090007f83e41a80bb057f1507f03f00f8071037f5638b83a81cc071037c40092030014808003e011,0xfac0f460ef00ea70e270df80dae0d590d1a0cf50cd30c970c170bc20b9d0b460b240af40a9d0a6d0a3e0a260a0e09e90976095e091408fc088908570832080d07e807c3079e075f072306f106d906c106a9066c062305f305a90584053804ee04af0466043703ee0398035c02e902ac026d022301bf0175013900ef00a300570000) else (0x65d0728157941780b805802b41535c085026012005d9741fc0fc07803800c003e0187602c015a0a40465f805880b0051c08cba05a02b64831c1700b005682a7901760af05682135884780a803b01b808003e00ee105b827c13208efd07082f817009fd6068705682a413a07d03881b6ec15e0ad054eb82f81700b7059029afd174416202c0144001fe0e406f035018e0bee2c6b032ef203301900bc05c02c8148084e505e02e01640948003f81f40dc05e01d80dc035dc0d406802f814009f04265f0b001fc0fa06102a014004197c2fc08003f80f80777e04001fc0e205701f00dee007903881b80d804d0185f810007f038816c07c03bbf01fc0f207102f00f806ffc0f007001bc0c1c20c90548274133c20be04f825811d0005e02e015e0a0fd06682b415208cc6810007f83b81bc0b604f027013009001f00ef2f81c40a397c2c008003f81840a002000ce5f0b801fc0fa07102800c35885f81a808003f81f40c805401f5682a411e084bc02000f206502c00e32f81a80cd1e03f80ec03e01d008dd01fc0fa07101d80b403e01ad6065d03f81f40f206e01d80def013407c03b018007c03a011be05c02bc15a0a0bc05d028013c09d042fc83901bc0d006682c015a0a9047022f2f80172f83e416e0b005682a41337004001c40d604d0186b032e8396e01600a905302179819a0ad05482775017c0a004f82641096c0b005702a410bfa0f907b03a32f02fc16e03a01b00bb5783f80c205f02a6b032e858010006102f0160041da8aaa0d5aaa0a8026012005197c0b4056cbe055,0x11e311be1175113910d31097106510330fea0fae0f480f0c0ed00e6a0e3b0df20db30d5c0d370cd40c980c350bdf0b790b2d0ad60a7f0a2809d109950959091d08e008a4080a07e5077f072606b30684063a061505cb0568050204a00464041b039e0386032d02e302be0282024601fd01c101920146010700a1007c003d00180000)) else (if page < 19 then (0xfd07082f8133ca0b805802a414dfa0f907503635885c0100071032013406002ded46b02aa8396e8026813202d0088037f01c00d406602f014009d04a0233f41c20de06a033017809dd6065e2e8823807402e0167283201600a904c02401096e0af0548290111dac1920b803f81f00ee0378003e41ca0e006a0320131dac1ce07c0308164033ac40fa06102e815bb519740fe07b03301900ad980c805d02d813c07f01fdd0088027813809002680c0041fc0e0066032013c05fba00de06a02f813e08e0420072dc14009f04c823ae802dc11c01e00c6f027c1340960475b82bc15208e8003e41c80e106a0280109c80af054827c1097401a80be0420078031fa0e407083501400848003fc1c80d405df2037c1a809d04c8213f81f20f407403981c20b6aa801f0078013501760b70500274133a80bb05b8274133a80b7050027c109748afe0a10110078039fa0f9077839019bac0cba1000708266e9028412001e00c0042e803fc1fa0ee072035003d97410a065e705782a4148088d4057827c13a084d405d828013e084fa05e02ec16e09a01d6b82e0140099042dd205082400380180087203841a80d10427202dc1600af04265d06603200cb9742e00cc06402000f207103700c2fc029811002c0146af07f017c0a801fd6207f02f8153b583f81f80f804001b807603700d7282e01600a90447f03f01b40bb05b826b1b17441620a801700971b174416202e01658010006102f0160040011eac7030b80390100071037012406002dd5e17007c02000e206e02680c00537004001e40e206e02480c3080f806e03000f8064022008,0x12741245120911da1174114210f6108610300fd70f810f450eec0e950e490e0a0db10d5b0cf50cac0c460c0a0bcb0b8f0b600b090acd0a810a3809fb09b2095c092a08e108a50869081d07e107a2075606fd06d8069c0660062405db059f0553051704db04a9043603f703b80386031302d7028e0242020301ac012c00b900620000) else (0xd405d82bc14009f04cf703901760b00578238109ac0cba10007e83e41c20de05b82a75799742fc0e407002000fe07903201800a803e01de5d0b8038010007103000c00539741980c8002e6032012001f007eaf0b003f810006102e01400415541c00cc06401835819741c20c804e826410d00071037013406002d01200775885c0100071037014005a029d6265e2e882fc15007f03e81c40dc06402f01500a197c2e008003e81c40c8030cba17004282000f207103700c3fc15e0aa053027fb81c80af056827c109974ba011e04e017807c02000f806401dc80bb05782b413f974ba005a00f806402e00a0025801fa0f904001840bc0500106c032016e0a80500264128090e805c02c0152085e7e10107f01f80f8078d5e17007f03c010007e03601400610007f83901a80bb04fc001fc0fa07902c00f8076037d6216004001840b005001070232e8580100061028008003355023c08403080f807601f00c8013541700a004c825b2e85c01f00d504001c40dc030cba17e07e03e01a80cc06402000fe06e01f6b032e85c01f80f804001c40dc030ed66b032e85c01f80f804001c40dc030d6065d07c82dc1520a004e8267f413e09d04c82181097402c205001800b404001d008d001b80c005201f00c80500237809402000f204901e80c00539741980c802adfc0fe06702c015c02dfa0db05e02ec16e09d01d7d02ec16e09aba00bb04700780397401a80bb04f827411d978bf20be057827c074036ba00d405f021003c01ccb803a01700780393a09904782138416c09e04c8216bc10a03f9401940700300148022000f90728384133ac01ca055fd07c83941c3aa085bf02000fe06b02f00f80775541fc0cc06401fbfc1fa0f007202bc1097804001e40d005501c6802480e0060029012008002200eeb05682a410b0007f83e41ca0b7,0x14f014a7145113de133712d1129f126311fd11be11651102109c0ff50f9c0f360efa0eb10e310df50d8f0d2b0cc80c8c0c400bcd0b830b200ac70a6109ee09b2094c08bf084c07cc0766071d06b7065505f105bf0575051f04f004b10465040c03c003810352031602f402aa026d02480219020401ad016e012500db006c003d0000)))) else (if page < 23 then (if page < 21 then (0x15f823c05e01f00ec06e02000f80440091e02b80f806e02000f8046e803841a80bb042004401fc08d6065d0b002000f20610107c03801700a004c8217841760af04f82138415e09f04e821358974023c11004f018407c0300100074023974afc11e03080f8076037010007c0230007903881b80920380180080032014008dd00478210038018cba06402a0130090022005001800955023c07f01f00dc04001f00e8044009a80c705b028013e09d04c0238109da8d5e17e04001fc0c805401f00ef5885f81c808003f81900a803e01bf6a35819741fc0e004000f806e02000f807401d97410a04c0246b004281300919741aa04c0245550728130091fa0d4064827c13a0990426b032e9550220030010006402200eba01d80dc03e01d00cff835015e09f04e8213f41c20de06a02f013b000708334133c081c005f00ff0232e85801c00800100067811ac0cba0fe070020007c037010007c03a00ee046b032e85801fc0e0040008003e01ded465d0b803f01f00f004000c32f18d41dc0af05680ebb519742e008003881900a0030016dc01fa0f907a03901c20bb04001fc0e2030008f033581abccba1780b80380100079038814007003000cdf025808003e81e409a03001680a75785c01f008003c01c40c804d01800a6e815541e0051008ea82e01500a004c8243f41f20d5be05e02ec16e0aa04d6af2e815542c00fe07e038003a011d6065d05f02c015e0adfd05782b4152099aa80be05d82dc15a08400f8074036004cba5d00b003e01c009e04c02000c205001076a3579974c6c5d008f03f815c09e04c015007c02000276a3579974ba00f8070027813008002800f804001fb7057827c133ac0cba16004001e40c205e0260083811ac0cba16004001840bc0500100074023ac0cba16004001e40e206102f008003babc1fc0e0057017c0a802eeac70332e85c01980c804001f40e20640184001f20e507002635885801fa0f904001840a0020d6216007e03801000500100076dc1600af054827ee008003e81c40dc04d0187403811abc2fc0f004001fc0c805401f00ef5885f810007f03e81900a803ecba55409b03f816c07901f00ec06e01d00d80132e83f80be01f,0x18f91879182217c91763171a16de16a216151595150b14cc145913d9136912f6128311e911b711851153112110cb1058100f0fc60f7d0f4d0f1b0ec20e280da80d420cf60c830beb0b370ac60a460a0709be099c095308e00894085807d8074b069705f005c1054e04c1044103e8035b031e02b80252021601bf013200cc00320000) else (if page < 22 then (0x3969ac42fc0fd070835415a08003f81b80bc03ecbe55408f017807c02000f80663806d02d813404001d00d6b132f85c01c20de068028010007f03880c358997c2f817807e03c010007900e806758997c2e008003c81c40dc030d6255407c01c40c205e016808003e011fd054828013e09d04c821358997c2f812c04001fc0fa07903881b80c203f01800b75899742c00d504001c40c202000ee5f0bf02000fe03b00feb12e803901a809e04c021010007f03c81900a803e010007400997c10007d03c81c40dc06c02800b404001d00ceb132f955010007f03c81c407e03b01800b404001d00c8053ab1c0ccba17007282000fa07103200c32f84b010007903880c005a0290100074033ac4ba011e04f026010805401f008003a004eac70332f83901bc0d005802bc1580a904201e40e20690326b132f85c01c8080038819006002d88014004001100700175899742220e004000f806e01f008c4009a02000e804401c00888012406002900e804401dac0cba5540b083800c203e018008003e011bf055408802b015005001000472f9550220030010006402355022006101800a404001d008eb032e82000fa079030808003a019d6065d2e8155022009e04e024006002000e80472f82000fe07d03c808003a019008803b811abcba011e04f02700ac05401b808001d0007203841bc0d40500264109ac42c00f804001f40c20500106b132f858010007d03081780a0020d6265f0be03e010007f03e815803b97c1fc0fc070020007c020fa04d01680a40400110077d02680c005a02a010004401dac0cba08003e81e40c205002600c0052020008803b2f83f81f00e4070035010003e0106b032e85801f80e004001840bc02000ceb132f83901a808003f81e40c203e01065d0b0035410007f03c8184041f20cd05d82a014009d04c824010997c1fa0c905b82b014009d04c82432f85801f008003f81e40c20540280082000fe06e030815c0a003b010007c0237e0ba00a804c02400c203e01b80c003e011d6265f2aa053822008403f81780a00300100047581974ba016007e827c10007f03c81840a0020008e5d0bf03f010808003f81e40dc06402f00fb2f85801f008003f81e40c205e0280080023974ba00f807002000f206102f00c005202000e804401dac0cba08003c81840bc04c01800a40400110076a02f815e0a004f826ac008003f81840b0020008fc83b815e0ad0548274109ac0cba0e105e02c015e0ad054822a3005801c0080032005e8070235785f81a808003f81e40c805401f6b032e85c023008003881ac0a00380180080032014e046b032e955010007903881b80c205e0180080023da8cba55404001c40a003001680800230007e838413e09d,0x1ee21e481de21d8b1cfe1c7e1c181b981b421a8e1a1b19cf1901186717a617261699160c154b14d8148e141b13c4136d12e0127a122111bb114810ae102e0fa10f3d0ed70e640df10d980d430ce10c3a0bc70b470ac70a6109f1097e08fe088107f4075a06b30626059904e5044b040203ab035502e20298020b016400bd003d0000) else (0xcba0fe03881bf5819741e00e105802b415209f04c8213841a80b005782b415209904276b07f03f00e203b00f8074023dacd6065d07f03f01f006e01d80df2f18d41c20be05c02c015e0a004f01fc0fa07101600740237e41fe0e106a02c013208401763405c028006c02e0165d02b815809e03f81f40e202e01600740237e41fa0e106a026405dac410007f03e81e40e206e02800f0060029d6265f04001fc0fa07903881b807c01d0076a02ec16c0b005702b415209904302135416c0a004f02675016e0a004f8267b585c01fc0e104f02640e206e02800c00538d8bf25d105c028013e02e01676b31b17e4ba20e104f02640e203701700b0052010c6c5f92e882e016e0a001700b3f415209f04e8264109a80bb05b82b415209f0427c83781920a9050027c132084ed465d07002000e206402800c005a02000cea03341520a004f8274132084afc55407c83341760b8050027413208400271030814009a02d014808003a0118003fc1c80d405b82bf5783e0100071028013407802d0148046000e206e02480c005a02900cf703901c20d40568274132084fc07c83801a80bc054028013a09904802301097401dc0e4070835015a099042008403e0118003881b80c205e02801240600290100066e8035017c09f04200840237e01c80d405401c406201e00e7c83c01bc0c905702b415209d047021006397c2f814e08e04600fa07103701840bc04d010007403200eeac70332f95502f814808e02000fa071030817809203b018808003a011f907703901bc0cd05e02c015a0a904702132f84401f20cc05802a414802000e804401dac4cba5d008f04701a809e03f817807602000eeb132f85c02c008003881b80c205e01800832f9974ba055408e046013808003e81840bc050010007c03a019008eb132f97401a809c04802000c205e02a00c004000eeac70332f85c01000710320140060029cbe0f905682a414009d04cea82e015a09f04e826758997c0f207103201840a80300106b12e8053023811804e02600f2071030817809a0310105d005682780c2021eac7030b8039010007d03c81c40a0030ba40ad04f02700c2021eac7030b802000fa07102800c0053ac4cbe55403f81f40e206801f00ec06e02900ee5f07c83b81c80de06802dc1600ad054823810997c1f20e406f03401760b605802b815a0a904c024011c084cbe0f907203201760b005682a41300900426b12e8044013809802800c002397c1c80e105802bc15a0a904ee5f04001fc07601f00e8047901bc0d406802c015e0ad0548264109ac4aa80e406a02f81780bb05b82b413c09c042015006c01f00c805c009ac4cbe55408e04600fa029010007c03a019cbe5fa2e885c01c20d006482c015a09904001f40e206e,0x1f381f061e861e231dbd1d4a1c891c231bd71b4d1b011a7419e7196a192e18f2186517ff175816f216a9165315f0156315001473140413ba133a12d7127411dd115010c6106d10070f7d0ebc0dd40d4a0cbd0c230b960abb0a140994093b08f2087f07cb078c070c06c0064d05b30519045803cb036502ff02a60229014100b40000))) else (if page < 25 then (if page < 24 then (0x7e83e01c80e006a02ec15209d04cc041f80f8078038017ff80f907203801a80ad0540274132090fc070035014009d04a0216020f8078038017e0ae0568274133f80f9072038015a0a805002741320900427c038017c0b7056828013a099d6065d2fc155016209d04c82000fa07903881b8058011ed60ff072035017c07ce407082fc15e09903880c005a01c00c72038417c0af04e8267f81f00e407082f81780bb05b82bc13809904276b07f03f01f008003881b807e03001680a75883901c20d405f02640e205001800b7841aa0be05782672e838417e0af04c81c40a003000e5f807282f017002c01470835415a099ed663407f03f01f00e1054027413209004001c40dc03001480475883f81f80f804e82640e206e01800a4023dacd6065d07f03f01f0080038817807c030ed66b107203841a80be04c81c40a0030016ff03e41c2099d5c5f805f02bc0e205001800b403a018008803b1a026410a02e00876b32e03f81fa0f007202f815e09904201fc0e206e02800c005a01d00c0047b585c01fc0f803881b80a0030014c001e40e206c02800f006002d01480332e83f81e00e005782640e206001f00c005bdac1fc0fd07c83b81c80d4066826411dd58e066b032e83fc1e00e005781c406002d00ef563819ac0cba07f03e81c409a030016807c03bdacd6065d07f03f41f20bf05702a4133fa0fb07c82ec133dac1a20cd03e01e2000fe07e83e41dc0e406a034019a0ba04c823b5819741fe0e105f02bff81f40e206e02800f005a0290067282bc1520980480213901c20d405f02c015e084d600ff07e03841a80af05000b8021fe0e1057827f5883f01f007a0388140078030016fe838415e099d6065d2e8844015008003881b80a0030016807402200efe07803841aa09e04c824007c0300176b132e83f81f80f804001c40bc03e01800b7541760b70527f83901c20d405dff83901c20d405bea02ec13e0990477202bc15a03fc6c5f907082f01600360174001fa0eb05802b415209c0480213901c20d405802b815a0a904f8270131ac42fc0fe07c03500e206402a00fb941600ad04e0243fc1e00b805802bc15a09c0487f82c015e0ad04e0240109ac0cba5d008f01fc0bc037010007c03a011e0617007e03e01c007103701800a0030014fe83e417c0b80586b032e9550220030010007402200ec680b8050027c05c02c,0x1ae71a771a2d19b0195a18e9185f17fc174816fc167f1636159f15121492145613e313971368129a120d118010f310c4102a0feb0ef60e830e060d790cf90c5f0bc50b450b090aca0a3209e60977092e08d80865083607c3079406e0066305d605a7056b052f04f304c4046b03fa037d030a02ce026b0215018800fb00bf004c0000) else (0x1dacd6065d07f038413a08403700ec06f0007e83e41c80e106a02b411c084d600ff078038015e09f0480210063fe0fd078038015e099fd07c82c01410007e83e41dc0e4070035013a08e04276b07f03c01c80e0057827812008403e01e3e01c009f04c82175802140ab0007e83e41c80d4064823af815009f04c8240109fc0f206e030814007c03700e8067f81f00f007002f81700b005068832e84a01fa0e4070035015e0a004e826412008403c80c005a029d1065d09403801a80c8050026412807901800a40490005c02bc13a099ed60fe072038015e0a904f024010807c03c76b07283800f8078aa8101078038415c0840305f805402780f207101800b40320110077d03c81c40dc0490180066aa04041e00ae05682100c15501fc0fc07c83801600ae05682a413c08404001f40e206002800b8023fa0e405b82c015a0a905382135819741f20de06402c015a0a904c024011c084d6065d07e03e41e00de06802dc1600ad0548238109fa0de068032416e0b005682a411c084f007003441600ad05482435017c0bb05b82c015a0a904265d0b803f81f80e005402000e206e03001400617005682a413009004202000e206e02800c23805b026808003a00bfe07e03e01e00e106a02e816c0ae054028012008404000c4032010fe07c03c01c20b005702b41520a004f8260109fc0fc07c03c01c20d405802b815a0a904f0260120084d620e406a82fc1600ae056827813009004202000fe07d03c81b805c028e806f03401920b605802b815a0a90426b107f03f01f008003881b80a003e01800a40339741fc0f0037eb107f03e01c80e106a02fc15c0a004202000e206e02800c005df00f006f03501a00c805802b41520980480212aa018003155013206000c5d0070035019809404602200380188003fc1f80f807202c015e08e0426b132e85f80fe07d03c81b80bc03eed610107f03f01e00e4070035015209d04c82100fe06e02f00ec06f7e8ba20e407082c015e09d01600a3c01c209903880c4039ac4cbe17807203841a80a904e8264100071bf00ac04801c40637441fe0e104c81c406397caa81710370178060020008803b5883f01f00e106a02bc13a09803880c0031978bf20e106f03401740b604001fc0fa07901f76b31b17441fc0fc07c02c415007101f80c005d0007203841a809d0427e83e41a809d04ceb032e83f01c20af05602741337007e038010007103701800a00300168047f01f20f007002bc138099038818006001c00c65d07e03c01c00af05681800617007c038010007103701800a0030016804620050018004401c005,0x1d8d1d0d1c9c1c291be01bb11b331aa61a6a1a4519ee19a5193618d317f8175117141687164815ef156f151a14c113d9137612dc123511b8116210ff10650fda0f900eb80e210d700c880c0b0b710b3f0a7109da09b509830910089f082c075106de0695060805c9057d050a047d03e3034902ff02c3025d01d2013b00d5004a0000)) else (if page < 26 then (0x35897e0138098048021010007103700c005802801000475882000fe07103700f806e03000f8064023d58e060fe072038410808003881b806002900f80640239701740b604e007c033ac0cba55407082f0100071037013006002d01000472f84e826c11805d02d80fe03e01d80dc04001d00cfc83841780b00506b132f955010808003f81b80bc037010007ff81c005f00fdf807202c015e0ad04e8210100071037017806e03200f8064023da8cb80fe078039015e09e04c821010207103080b4040011ba009904001f80e206a033018407c03b01b80c004402000f80478818407c03b016808003e01d008f6b32e03f81e00e407002c015e09e04c824010808003f81c40c2030c680af04700d80513a09904001840bc05001f00c004001f008eb12e915501c00d404f027012008002f01500a003e00f804001c004cbe08003f81840a003e01d8080033ac4cbe16007f03c01c80e006a02bc13c09004202000c205001f0083ab1c0cd5e0e407002d810007f032015c07c03701900675819742c00e004f02000c205e0280078032011ed617e07f03c01c80e0057827812008404001fc0e206e02f00f8076037ed665f07f03c01c80e0057827812008403881b80c203b01b80c405a01fd6265f2fc83f81e00e407002bc15a09e04802101000710370178061ac42f00e406a02ec16e0af04e82100fe0710308150074029d6065d0b8058010007103701840bc03000c80472f83f81e00e407002bc13c09004202000fe07103700ec06001fe0616107f03901c00af054827812008403881b80c205e01b80c003fac42e00fe07803901c00af04f024010807103700c0053ac4d5e16007f03c01c80e0057827813009004201c40bc030010004358997c2c00fe07803901c00af04f024010807102f00c0041dac1fc0f0072038015e09e048021010207f038f3f07f03b81c80e006a027411c08404081c40c3ac0cba0fe07803901c00af054027813009004202000e206102f00c005a010eac7032e885c01fc0f0072038015e0a804f024010808003881b80a0030e7e0fe0578280102071030f803901c00de06a02c015e0ad0548264120084ed60fe07803901c00d405b02bc15a09e04e826412008403e01c40dc05e01f00dc065ac4cba0fe07002a013a09904802100fa071037018407c030016804758997c1a809d04c81fc0f207103080c005a029008eb10b003e01c008003081780a001d008f6a35819742e008003f81c40d2029008eb034385f013a09904001fc0fa07103701840bc03b01bd5404001fc0f207103701900bc05402800f8076030014fe83801a80b705782741320900420120074010cbc0f0072038015e09d04c82100e203a0188047b59ac0cba0fe07803901c00af056027813a09904802100f8071030817806c030010004401d9742e00fe07803901c00af04f024010808003881900a003001680a75819742fe08003881b80c205e01800835881fc0fa071030815807601f008f5635885e02e013a07f03c01c80e0057827812008403f81c40dc06101d80dc062029010807f2f85c01fc0f0072038015e09e048021010007103700c35819741fc0f0072038015e09e04802100fe07103080ec04001f00e803b5819742c00fe07803901c00af04f024010807f03881840bc02000e80475819742e016007002000e206e02800c005a02000f8046fd85f82f00d405f02ec17008003f81e40e206e03080c005202400feb10b0038010006102f014004001df003800bb2f17e41740b600f8074033c80e106a032818c0af04265c07f83b81c80e106a027813009004200ef2e03fc1c80e1057824011c03a00cdb01fc0f203e01d80e006e02000f805801d9701c80e106a02bc13c09004200b803a019,0x2a26297228e5283127e5273e2697265b25ce259f24d12410234222d321f821b9212f20541fe11f061e521db81cd01be81b0d1a4c19b218e418091755167a15b9151f1485139012a8124f11b810a90fce0f270ea70e270d730cbf0c280b8e0a65098a090a0897076e06ba05d204ea0436035b02e802c6026d0217018a0117008d0000) else (0x3589974ba455407f83e01c80e006a02f813009404282000f207103201840a805001480600235501fc0f0057824005dbb41fc0f807002040e3ac4cba0fe07c021410007101f00c35897e41fc0f007002bc15009f04282000e2019008eb132e83f81c20af04f821410007102800c0053970aa80af054027c10a07101700600235501e00af04800b8021ac41fc0e106a03301900af04f82000e206402a014007c030014d5407802bc120084017756381955010808003e81c40dc0300148080032011fe078035415009f04081c6000f90780354151ca0a804e02400e2031008eb12aa03f81080800388184052019008eb032e85c02c00fe07802000e206102a00c0032011ff07802bc13e090042020005c0190086b032e81c40c202d0148074033fc0af04f824010808003881b805c0190086b10b002000fe07d0308140040019ed60f9072035019208e03e6b0057827c12008400c0042aa03c015e09e04800bb5883f81e00af04282040e37441fc0af04f021410007100c804401dac422208003f81c40dc05e02800f8060029d620fe07c03500e206402a014007c030014c001fa0f907803841b20af042fc03c015e0a9042e5c07f83e01dc0de066032017c09e04001c40c202900f806402200ed600e10578214100071037017805c02900f806402200ed600fe04282000e2061014807c03201100765d04281c40a37e01fa0f905782000e2061014007c03a018008f0027813a099042f563819974aa80e504001f40e202d0100064023d58e0608003e81c40dc02900f806402200ed620ff07e83b81ca0be05401c403e019008803b2e833019008003c81c40dc064014807c03201100775638185c010007d03881b80a0029008eb10b003fc1ca08003e81840a001f008e3407282bc13209004700b8059ac4aa808003c81c405a02000c80475883fc1f80f807202bc13c09004201c405c01f00c80435883e015009e048021010007d038818405a01e00c00475883f01f00a804802100e206101800b403e0180087d03c81c40b002d014f6b35819741fe0fc07c039017c080038818406002d01480475819741f80f807002040e3ac0ba20ff07e03e01c80e005f02b0150080038807c033fe0f9078039015e0a8cb80dc06c0070031ac01fe0fc07c02f812008003881840bc02d0148080021dac1fc0e507082040e3ac0cba12c09403b81620af04702040e202d014807c032011ed60fe072038415e08404081c72f03901600af04e024010801f00c80435899742e00e507082000e2030d600e507082a0100071037007c032011ba20e406a82c005c02c0145fa2aa027813809004202000e206e01800b005002000f0064023ac42f008404001fc0fa07b03c806758955010808003f81c40dc03700f8064023ac4cba0e407083501600af04e82100fe07103701780a0030,0x200a1ee11e951e491dd61d2f1c951c151bc91afb1aaf1a0819b21975191f189f17f8177b1715168b161815bf1566151a14c1144113b4132712c3128711ac10f8106b10390f9f0f630ec90e3c0da20cfb0c7b0bfb0b950b220a6e09ba091308cb080a07b106fd06b4067505c1057504b4044e03ce036802e8028f01c1014e00c10000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1728 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<5927 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank) i else 0x200000000000000000000200000000000000000000000000000000004000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008100001100100000400000000110002102020012001100000000020001020000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<5928 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<5928 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<5928 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<5928 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<5928 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<5928 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<5928 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<5928 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<5928 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<5928 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<5928 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<5928 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<5928 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<5928 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<5928 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<5928 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<5928 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<5928 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<5928 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<5928 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<5928 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<5928 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<5928 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<5928 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<5928 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<5928 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<5928 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1728) : refAt i<5928 ∧ rawSeed i=rootMask (refAt i) := by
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
  · by_cases he13_20 : i<1280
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
      · by_cases he16_18 : i<1152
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
          · have h := seedPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
    · by_cases he20_23 : i<1472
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
      · by_cases he23_25 : i<1600
        · by_cases he23_24 : i<1536
          · have h := seedPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
          · have h := seedPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
        · by_cases he25_26 : i<1664
          · have h := seedPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
          · have h := seedPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<5928, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1728) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<5928, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1728
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2690106c0994041b04810106c098c041b02670106c09ac041b08990106c05cc041b01390106c08ec041b06950106c15f4041b027b0106c1cac041b0c8d0106c1ca4041b07750106c168c041b04e50106c32f4041b0c9f0106c1a94041b068d0106c25bc041b0b990106c247c041b0cd5015e405ce047601738349805ce191a017382be805ce04f601738394805ce0d2a017382e6805ce02e6020d80a680836009a020d835280836041a045182ab8114604ca045181348114604da0451842781146123e0451847781146057a045181b681146074e0451860f811461752045185e981146004e091281d3c15f4074f027b01d3c1ca4074f055701d3c0994074f026901d3c09b4074f085501d3c2204074f004d01d3c1a94074f084f01d3c2e64074f069501d3c1cac074f014d01d3c247c074f02bd01d3c12d4074f00e701d3c0394074f00e301d3c037c074f08ef01d3c0db4074f08bb01d3c212c074f03bb01d3c1a5c074f0c9b066d408360476020d8352808360902020d81318083604ce020d81358083604de020d834a808360afa020d813d808360e56020d8646808360e52020d813a808361132020d8138808360eee020d848f808361732020d84778083604da020d851f80836057a020d829b8083604d2020d810680e9e16ba03a7813280e9e0b4603a7866a80e9e01d203a781a480e9e02d603a7863980e9e0bc603a7865581792069302bd01a4c15f40693055b01a4c1564069301fb01a4c07fc069304650292405ce0b9a01738371805ce0d260173834a805ce0afa0173813d805ce0e5601738394805ce02e60349815c80d26076e034981dc80d260776034982ab80d2604ca0349813480d2604da0349842780d2610aa0349844080d2610960349845d80d26164e0349807280d26016a0349806580d2615d6034981b680d260d860349847780d260d4a034985ea80d2604060349834b80d2619860349864880d26006a0349863980d260bca0349829080d26199e02bc80b9c173402e7069300b9c120402e7026300b9c099c02e7026b00b9c09bc02e7069500b9c15f402e7027b00b9c1cac02e7072900b9c09d402e7084700b9c226402e7027100b9c09b402e7026900b9c099402e7017301a4c053c069306fb01a4c1b0c069302bd01a4c0a5c0693031901a4c05ac06930bd301a4c31cc069305a301a4c3354069305e301a4c03a406930cab02f240c6604f60319839480c6604fa031985e580c6601ca03ce80b9c09d402e7027100b9c09b402e7026900b9c099402e7048100b9c098c02e7026700b9c09ac02e7083d00b9c210c02e7089900b9c211c02e705cd00b9c1a4c02e7069500b9c15f402e7027b00b9c1cac02e7072900b9c202402e7029b00b9c126c02e7048900b9c05ac02e70bd300b9c31cc02e705a300b9c328402e7022100b9c028402e700e500b9c02bc02e700b100b9c02d402e700d500b9c2ed402e7033700b9c0c6402e703a700b9c1df402e7013500b9c119402e7014900b9c152c02e7029700b9c149402e707ff00b9c1afc02e7014500b9c05cc0693015301a4c1f9c0693009901a4c0d2408a304510255c0834095706f10255c0af4095708890255c24f40aa901738240805ce04c601738133805ce04d601738137805ce04e6017381c5805ce014201738110805ce02de0173813a805ce04e201738136805ce04d201738132805ce107a017380b9812ae178204ab82a0812ae124604ab811e825ca091304810244c09d4091302710244c09b4091302690244c098c091302670244c09ac091308990244c20240913049b0244c0a6c091302650244c20f4091308470244c1a4c091306950244c15f40913027b0244c1cac091307290244c09f409130bcb0244c0854091300970244c0394091300af0244c02c4091300b50244c1254091305f10244c0514091304650244c1ffc091305250244c0524091305eb0244c09e40913097f0244c168c091305fd0244c0af4091304890255c054c09570a1b0255c050409570c6502aa412260afa0489813a8122604e2048981368122604d20489824081226053604898349812260bd60489813c8122604c6048981338122604d60489841e81226108e048980b9812260b860489835b812260cfa0489810c81226194e05e4811dc354c047706d1011dc1b5c04770d6d011dc08ec091307cb0244c1f340913098f0244c1d3c0913076f0244c1ddc09130d710244c35f409130bad0244c1e34091302c90244c351c091304890255c05c4095702d50255c27340957060f0255c237c095704ab0281c18d40a0707170281c27840a0706af02b741226175a048983a7812260da2048984c7812260f1a04898638812261a8e04898646812260dfe0489842b8122604da04898134812260eee048983e6812260f960489809f812260f3e048980968122606c60489814c8122604ce048984988122604d6048985fc81226107e048984d781226027a0489801e81226141a0489815c8122608b6048981d7812260f42048980408122600fe0489803e81226011a04898064812260712048985868122609120503813e8140e163e0a5c8096c1d3c025b098f0096c1e34025b012d0281c1f440a0706ff0281c01440a0705030429c0ae410a703bb0429c0ebc10a703890429c010410a70bef0429c10ec10a700a7058b4140e00a2050380968140e0fa20503837f8140e0f8a050381548140e0e9e050384c78140e107e050384298140e04d6050381338140e04c6050384988140e17f20503801e8140e0cf2050380118140e00fa050380538140e0a060b87827982e1e052a0b8782a582e1e0f320b8685fcc1d5417f3098f05fcc11a417f307f505fc4140e18de050383e68140e0f96050383e28140e0c6605038281835ce0e8e0d7384828296a0f3f0bad03cfc1d3c0f3f06d103cfc263c0f3f078d03cfc31c40f3f06ff03cfc215c0f3f026d03cfc09a40f3f026503cfc1d540f3f07cd03cfc1f2c0f3f0c2d03cfc35cc0f3f047503cfc1e7c1aff083f06bfc24bc1aff09af06bfc35fc0531) (ReplayFast.packedGroup 3 0x20d810680fde08a203f7838c80fde181e03f7868780fde07ee0489834681226121a048984f581226168e07e68228c09d408a302710228c09b408a302690228c099408a304810228c098c08a302670228c09ac08a308430228c226408a308470228c09bc08a302730228c15f408a3027b0228c1ca408a3027d0228c2f2c08a300e50228c02bc08a300b10228c035408a305f10228c119408a305250228c0e2c08a304510244c1a940913068d0244c25bc091306ad0244c2e640913063105cb411460902045181318114604ce0451813581146107a045183d1811460afa045185a3811460fce045180a9811460bea0451851b811460bca0451813c811460e3a09708106c09d4041b02710106c09b4041b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x26301fbc099c07ef026b01fbc09bc07ef027301fbc1a5407ef057d01fbc09ec07ef072b01fbc1a5c07ef003906624083602e6020d811d808360d26020d82408083604c6020d81338083604d6020d834a808360afa020d813d808360e56020d8646808360e52020d83ba8083604ea020d844c80836107a020d81388083604da020d81348083604ca) (ReplayFast.packedGroup 0 0x1fbc155c07ef026501fbc09a407ef026d01fbc213c07ef013901fbc120407ef))))
def a0 : List (Nat × Nat) := [(150,0x2aa03fc1dc0e005f02141000710148078032011), (185,0x3f81e00af054027812008404000b8030010), (262,0x35803f81e00af054027812008404000c005c010), (285,0x55407802bc12002e), (396,0xed60fe07c01c40bc05001f00dc060029), (420,0x1748aaa0fe07c02d812008003701840bc03e01d80e0064010), (467,0xd6255507f03c01c00af04f024010808003880c4052010), (507,0xd625550b003f81e00e0057827812008403880c0032010), (1532,0xba00fc070021403c01c)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x349843280d260f7e0349824880a520547027b0151c018c0547027d0151c1bfc0547003b0151c185c05470ce10151c0cac05470319015140cae110a032b845381a6a0547027b0151c1bfc0547003b0151c2a8c054700630151c1cbc0547027d0151c2f2c054702150151c025c054700ad0151c029c054700b50151c032c054703350151c1ea4054703830151c161c054707d70151c208c054702a30195400e60eee0039813a800e604e200398136800e604d20039801a800e6191a0039801c80d2600a20349822780d2606c60349851f8099a00730cef001cc09f40073027b001cc1ddc00730275001cc09c40073026d001cc09a400730c8d001cc00d4007306ff001cc08ec0073003901a4c1e540693006501a4c0f3c0693051f01a4c0c64069300e301a4c03940693026b01a4c28fc0693029901a4c11e40693035301a4c138c192500398371800e604fa0039813a800e604e20039801a800e60eea0039811d800e6191a0039801c80d260e620349863080d2614620349817380d2602de034980b980d2604de0349813980d26069203a7823c80e9e13ee03a782d080e9e015e03a78632825ba06930cef01a4c1cbc069306ff01a4c00ec06930ce101a4c2e64194501738398805ce04d6017381af805ce127e035c801cc33bc0073072f001cc09f40073027b001cc1ddc00730275001cc09c40073026d001cc09a400730265001cc3234007306ff001cc1dd400730349001cc00e402e7047900b9c18f402e70bcb00b9c085402e7009700b9c00cc02e700ad00b9c039402e700a700b9c032c02e7078700b9c0c4402e7080100b9c217402e7098700b9c00a402e700b900b9c0e3c0fe10039813a800e604e20039801c805ce02e603a7851f8338a06930cef01a4c1cbc0693027d01a4c09ec0693027501a4c09c40693026d01a4c09a40693026501a4c3234069306ff01a4c1dd40693014f01a4c2e640693017301a4c11e40693063d01a4c12fc0693021501a4c025c0693003301a4c080c0693061d01a4c2f9c0693098501a4c1f9c179901738397805ce04fa0173813a805ce04e201738136805ce04d20173801d805ce0c2e0173801c805ce110a0173830e80d4a0073003b001cc1cbc0073027d001cc09d400730271001cc09b400730269001cc0994007306ff001cc2f2c007300ad001cc029c007300af001cc161c007303cd001cc17c4007304b9001cc11940073025f001cc0a4400730467001cc002412dd003583ba800d6047600358646800d60d2a003582be800d604f600358394800d60e56003580b9800d60d8e003584a8800d6057a00358032800d60692003582ab800d604ca00358134800d604da00358427800d61096003583bb800d613fa003581b6800d6040a0035801a800e6007203a782e680e9e041e03a7800b80e9e14a203a782ad80e9e0bca03a7838c8303a0073057d001cc09ec00730729001cc155c00730265001cc09a40073026d001cc215400730065001cc1cac00730881001cc12d4007300e7001cc212c0073084f001cc307400730ba9001cc2f4c007305e5001cc009c1225003581a4800d60aae00358132800d604d200358136800d6109e00358363800d60eea003583bb800d613fa003581b6800d60afa0035813d800d60e520035842a800d612a20035815e800d60d2a00358032800d60e5600358440800d6096a00358072800d601c60035845d800d610960035834b800d6193200358669800d619b600358352800d6006a0039801c80e9e189203a782f280e9e0b9a03a784a282c1a0693069501a4c15f40693027b01a4c1dd40693095101a4c0af40693006501a4c1b1c0693048101a4c098c0693026701a4c09ac0693072b01a4c1ca40693027501a4c22640693027101a4c1ddc0693026d01a4c27f40693026901a4c14dc0693029701a4c09940693034901d3c0fcc074f001701d3c343c074f051b01d3c31fc074f0c5f01d3c168c074f0cd501d3c05bc074f04e501d3c038c155d0349824080d2604c60349813380d2604ea0349813880d2604d60349844c80d260d8e034983ba80d260eee034984fe80d26052e034984a880d26057a034982be80d2604f60349839480d26069203a785d480e9e17a60b7681a4c09d40693027101a4c09b40693026901a4c09940693048101a4c098c0693026701a4c09ac0693089901a4c1b1c0693077501a4c1ddc069309fd01a4c0a5c0693095101a4c14dc0693069501a4c15f40693027b01a4c0af40693006501a4c09bc0693072b01a4c1ca4069305a301a4c3354069300e901a4c08340693016b01a4c317c069305e301a4c32ac0bc9020d815e808360afa020d813e808360422034880b9c08ec02e7069500b9c15f402e7027b00b9c1cac02e70c8d00b9c1ca402e7069300b9c05cc041b02130106c0834074f014d01d3c0134074f06a501d3c0fdc074f055701d3c0e9c08a302650228c09a408a3026d0228c213c08a3084b0228c247c08a30b990228c23bc08a302bd0228c0db408a300170228c081408a30a510228c156c08a305e50228c1c64181d03f7811d80fde0d2603f7864680fde041a03f7802680fde0d4a03f780a680fde02e603f7809c80fde090203f7813180fde04ce03f7813580fde0d2a03f782be80fde04f603f7839580fde0e5203f783ba80fde04ea03f7844c80fde04e203f7848f80fde173203f7847780fde04da03f7868780fde12de03f7815e80fde0a6e03f7813480fde002e03f7863f80fde0a3603f7813280fde0b4603f7866a80fde18e603f7827280fde01c603f780b782aba041b01730106c08ec041b06930106c3234041b057d0106c09ec041b07290106c1a54041b020d01fbc0ae407ef03bb01fbc155c07ef026501fbc09a407ef026d01fbc213c07ef085501fbc212c07ef08bb01fbc2c9c07ef00e501fbc02c407ef00b501fbc2bac07ef036d01fbc1afc07ef06c301fbc23bc07ef06a501fbc2d1c07ef036b01fbc209c07ef077301fbc17d407ef05e501fbc0fdc08a307a30228c1f1c08a309710228c2f9c1869) (ReplayFast.packedGroup 3 0x2a3805380a8e016a02a3813380a8e079a02a3812980a8e04d602a3839c82a5200730cef001cc00d40073072f001cc09f40073027b001cc09d400730271001cc09b400730269001cc08ec00730c8d001cc00e4054700630151c0a8c0693014d01a4c01440693044f01a4c247c0693036301a4c0a640693047901a4c2c740693026701a4c0a7c0693026101a4c1714069305c701a4c09ac0693021101a4c22a40693020501a4c320c069305b301a4c20f406930c9701a4c32d4052102a3813d80a8e00c602a3867780a8e04fa02a3837f80a8e05460349823c80d2617960349810a80d26012e0349807280d2601960349819a80d261196034984c680d260622034984c380d2601720349805b80d26071e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x970151c0854054700510151c09d4054702710151c1bfc054707750151c25bc054702970151c080c054706090151c1b0c054704950151c1f9c054701450151c19740547014903ff400e604fa00398646800e6006a0039837f800e6047600398397800e619de0039801c80a8e07da02a3826280a8e08ea02a3801d80a8e00a202a385e580a8e04c6) (ReplayFast.packedGroup 0 0x151c098c054702670151c09ac0547))))
def a1 : List (Nat × Nat) := [(26,0xfe07802bc13c090042020005c010), (28,0x76b35803f81f00f0072038015e0a804f024010808003700b803e018), (185,0xcb80d404e8264074036), (262,0xba455507f03e016c09004001b80c205e01f00ec064010), (337,0x3ab1c0cd605d1094039015e08404001e40e206e01d00b8052011), (405,0x155415009c02f012007c03b01800a003e011)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x38581c280e1e18e6038780b780e1e0efa0387855780e1e147e0387805a80e1e06a60387805080c02070b036301c2c099c070b026b01c2c11e4070b072f01c2c1bfc070b016b01c2c185c070b0a2301c2c2214070b007d01c2c02d4070b08cd01c2c1ae407990335801a80cd6006e0335839780cd604f60335813a80cd604e20335864680cd60dfe033583ba80cd604760335810980cd600020335821e80cd600460335806b80cd6008a0335805380cd60bee033581cf80cd609420335822b80cd609720335863980cd604be033583be80cd60142033584b78119a00730035001cc1dd40073023b001cc323400730039019ac057c066b0779019ac20c4066b077b019ac25dc066b0899019ac256c066b0811019ac27bc066b098b019ac09ac066b0267019ac098c066b0363019ac11ac066b04e3019ac11d4066b0051019ac1cbc066b0d2d019ac0cd4070b061d01c2c3174070b0617052b400e604ea00398138800e604da00398134800e604ca0039801a800e6047600398646800e60072038583a080e160e8e0385846380e1616fe038583a180e160e8a0385839480e1604d6038581ef80e1608fe0385813d80e1604ce0385802880e1600760385813180e160b7e038582c280e160b8a038582e380e160ace038583df80e1607ce0385815380e16078e038580ff80e1604020385804280e16070a038783f880e1e01320387840080e1e008a038681c2c1754070b04fb01c2c11bc070b06e301c2c09ec070b088701c2c15cc070b063b01c2c1fe4070b0c6101c2c3034070b0bf501c2c2744070b0ab502654021600a20085837f80216042a0085804b802160be2008584c280216015e0085804280e160fe20385828280e160e760252801cc09d400730271001cc09b400730269001cc099400730c8d001cc00d4007306ff001cc08ec007305d5001cc00e4070b03cf01c2c0f54070b005101c2c0e9c070b072f01c2c33bc070b03a501c2c09ac070b026701c2c098c070b059d01c2c159c070b04e301c2c0e1407e700a701f9c02d407e703cd01f9c200407e7025301f9c1ce40fe10385802880e160dfe038582ea80e1609420385818180e16070a03f380b280fce02c203f3804c80fce09ea03f383f880fce107203f3850480fe2074b0cef01d2c0144074b038901d2c1bfc074b026f01d2c09cc074b02a901d2c149c074b029501d2c00ec074b03a501f9c0fac07e700b501f9c275c07e7084901fc40fae04de03eb813980fae055203eb84e780fae060603eb804c80fae093a03eb804e81f9a07ab05cf01eac11ac07ab027301eac098c07ab026f01eac09ac04cd03cf81b180f3e053203cf813380f3e0ace03cf813580f3e04e6026e81d3c33bc074f072f01d3c1bfc074f05d501d3c0874074f068f01d3c13ec074f003b01d3c0e94074f026b01d3c099c074f026301d3c159c074f038501d3c029c074f00b501d3c0f34074f080101d3c094c074f073903f840e160dfe038583f680e1606060385804c80e160fe20385839d80e160d72038481d2c00ec074b072f01d2c1bfc074b02a301d2c029c074b00b501d2c0f34074b080101d2c094c074b073903f340a8e0dfe02a3865680c0a043b072f010ec0e24043b06ff010ec115c043b00ad010ec02bc043b00b5010ec17c4043b021d0151c09ac054702670151c098c0547059d0151c138c054704670151c161c0547025f025c4087604de021d8139808760552021d814a8087600760a78801cc09d400730271001cc09b400730269001cc099400730c8d001cc00d4007306ff001cc08ec0073027b001cc00e4043b016b010ec31cc043b016f010ec0874054703f10151c11ec0547046b0151c13dc054702630151c0144054702670151c09ac0547083d0151c063c054700b50151c1e24054703eb0151c1fdc0547071d0151c2fec05470b430151c120c054701350151c08841769021d80b7808760eee021d813a8087604e2021d81368087604d2021d810e80a8e00a202a3822780a8e06c602a3826280a8e04ce02a3813580a8e147e02a3841e80a8e0fca02a385fd81a6a043b0275010ec09c4043b026d010ec09a4043b02a3010ec1e2c043b0063010ec1df4043b00d1010ec0874074b00df01d2c0394074b05a501d2c098c074b029901d2c099c074b018f013540a8e0e5e02a383bb80a8e04ea02a3813880a8e04da02a3813480a8e0dfe02a3815180e9606c603a5814c80e9608f203a5813380e9609c603a5813580e96147e03a581a980e96014203a5830e80e960fda03a583f380e96014e03a5805a80e9607aa03a5837880bfa05470cef0151c1cbc0547016f0151c1bfc054702a301d2c0fb4074b03a501d3c09ac074f035f01d3c099c074f06c301d3c23bc074f026301d3c0d94074f05a101d3c3024074f020301d3c0884074f0bd101d3c02c4074f0c0701d3c1fe4074f0aa9032240e9607da03a5839780e9604ea03a5813880e9604da03a5837f80e9604de03a5841e80e96188a03a5847c80e96180a03a5813980e96014e03a5803280e96097e03a582d080e96174e03a5813180e96180e03a5813380e96053e03a5849e80a5a0547003b0151c0a8c074b026b01d2c0d7c074b026701d2c23bc074b0365019ac1bfc066b0221019ac0284066b0bb5019ac1fb4066b0135019ac0024066b00b5019ac194c066b015b012940a8e007602a380c780a8e014e02a3805a80a8e100202a383fd81f9a031f06ff00c7c0c0c031f03a500c7c02640fcd0039813d800e604ea00398138800e604da00398134800e604ca00398646800e6006a0039837f800e604760039813e800e60072018f823d8063e08d6018f827b8063e0e6a018f81318063e00a2018f85e58063e042a018f804b8063e04ce018f80578063e0196018f819a8063e04d6018f82f88063e0a96018f81378063e08c6018f81398063e04be018f825c8063e0716018f81518063e0692018f82418063e1216018f85cc8063e123e018f818c8063a0693026f01a4c09cc069306ff01a4c08640693060901a4c2d240fcd) (ReplayFast.packedGroup 3 0x385813580e1604ce0385813180e1606c6038582df80e1600a20385821e80e16167e038582a580e1600fa0385805380e1614ae038583db8109a066b0cef019ac00e4066b0035019ac00dc066b027b019ac09d4066b0271019ac09b4066b0269019ac3234066b06ff019ac08ec066b0777019ac0cd4070b014d01c2c0144070b044f01c2c247c070b036301c2c11e4070b0b9901c2c0a7c070b026701c2c005c070b02c101c2c28fc070b07d901c2c31cc070b00db012b40cd60eee0335867780cd600720335801a80cd6006e0335813d80cd602720335813a80cd604e20335813680cd604d20335864680cd60dfe0335811d80cd6066a038581b180e1605320385823c80e1604ce0385813580e16193e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x47b01c2c11ac070b04f701c2c0104070b073501c2c098c070b005101c2c0004070b0b3f01c2c099c070b026b01c2c335c070b07e701c2c01f4070b00b501c2c1d84070b06b9017940cd600720335864680cd6006a0335837f80cd604760335839780cd6006e0335867780cd6066a038580af80e160ef20385841880e160ef60385844c80e1613de) (ReplayFast.packedGroup 0 0x19ac00e4066b0c8d019ac00d4066b06ff019ac08ec066b027b019ac0cd4070b))))
def a2 : List (Nat × Nat) := [(28,0x35803f81e00e005782a013c090042020005c018), (66,0x35702000f20710308178052024011808002200e), (199,0xd6065d0b802000fa07103700c0052011), (270,0x1da8d60555070027812008003c81c40dc05e01800a403e011), (337,0x1da8d6065d0b802000fe07103700c0052011), (410,0x76b35803f81e00e005782a013c09004202000dc02e), (420,0x1ac0cba12807c02000e203b01c00b4052011), (466,0xed473f35819741fc0f9078038010007103700a403e011), (467,0x1da8d6055507f03e01c009e04802000e206e01800a403e011), (487,0x76a2fd1554150028), (490,0x76a2e9155413c01e), (501,0x74035819742e00fe07802000fc0710370140060029)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2750151c00e405470c8d0151c00d4054706ff0151c1dd40547023b0151c1cbc054702a30161c084c058700010161c00dc0587043b0161c342c058700230161c0114058700a70161c17dc0587039f0161c265c058703030161c12e4058700990161c024c0587025f0161c119c058702630161c099c0587026b0161c09bc0587083d0161c063c058707e70161c0a04058702730161c226c058709050161c355c072902a3801c80a8e191a02a3801a80a8e0dfe02a383ba80a8e047602a3815180b0e0ef202c3841880b0e0ef602c384bb80b0e113202c384c980b0e122e02c384c580b0e04d602c3813380b0e04c602c3823a80b0e175202c385e980b0e1a5a02c385b080b0e04f202c3813e80b0e17ce02c3807281932054702750151c09c40547026d0151c09a4054702650151c00e405470c8d0151c00d4054706ff0151c08ec054707770151c0a8c058700330161c0b0c070b088701c2c18ec070b038501c3c09ac070f026701c3c098c070f047501c3c2d04070f0beb01c3c2fb406c90385831d80e1604de0385813980e160b32038585f082faa058700350161c0a8c058700330161c00e4058707750161c08ec05870c8d0161c09ec058702530161c0394058700b10161c0b0c070b026b01c2c099c070b026301c2c11d4070b046901c2c2ea4070b0bd305ed40b0e006602c380a080b0e0eee02c3841e80b0e129202c3813c80b0e0efa02c3815380b0e08ea02c3823480b0e16820c0a8153c09d4054f02710153c1dd4054f02630153c25bc054f02670153c080c054f05eb0153c1424054f02970153c0524054f07e70153c1b0c054f07ff0153c0514081102a383bb80a8e006a02a3839780a8e007202a3864680a8e0dfe02a383ba80a8e047602a3816180a8e110e02a3815180a9e015a02a7807280a9e014e02a7817f80a9e100202a7815380e1604d60385813380e1604c6038582d480e160ace038583f880e160c3a038584ae80e16168a03648153c1cbc054f06ff0153c0bf4054f02750153c09c4054f026d0153c09bc054f07e70153c0a9c070b027301c2c1874070b000b01c2c11bc070b056701c2c132c070b0be101c2c242c145102a3837f80a8e08ae02a3818180a8e013202a3815180e1604d60385813380e1604c6038582b380e1608ea038583f880e161752038585e980e161412059e8151c1bfc054703030151c0264054708870151c09d4054705d50151c0a8c070b018f01c2c0a04070b046f01c2c21c4102502c3839780b0e191a02c3837f80b0e047602c3813d80b0e0e5602c3812980b0e015a02c3807280b0e014e02c3805780b0e0b0e02c3817f80b0e100202c3825c80b0e04be02c3815380b0e04d602c3813380b0e04c602c382d480b0e08ce02c385e980b0e0be2027c8153c1cbc054f06ff0153c1f9c054f061d0153c2174054f02a70161c11d40587095d0161c2f8417d502a7842180a9e0e5602a7813a80a9e04e202a7813680a9e04d202a7813180a9e053602a7848580a9e12de02a7835680a9e173202a785cb80a9e119602a7853e80a9e0c6208f28129c1bfc04a70b610129c2f2c04a703030129c11d404a7071b0129c1c6404a700990129c098c04a7084d0129c132404a702670129c355c04a7018f0135400e6006a0039811d800e6191a0039801c8094e0572025382b58094e075e025381c48094e04f60253812980a9e009e02a7802880a9e0d3e02a7827b80a9e053202a7801d80a9e04d202a7813680a9e109e02a7842580a9e173202a7855c80a9e155a02a780b7831ca04a703af0129c0ae404a703890129c09ec04a707350129c1ca404a7056b0129c094c054f04f70153c0a64054f003b0153c09a4054f026d0153c213c054f0c990153c02d41985025382b58094e04c6025381338094e04d6025381d78094e0572025381c48094e04f60253839a8094e0e52025381dc8094e0dfe0253812980a9e008202a7810980a9e000202a7859f80a9e054e02c3805480b0e014e02c3805780b0e016a02c381df80b0e087602c383eb80b0e05e602c384cb80b0e0c9202c3839e80b0e0e260a688153c0ae4054f03890153c09ec054f07290153c0eec054f033506634094e075e0253815c8094e07120253813d8094e0e6a025383948094e076e0253825c8094e04be025382b58094e04c6025381618094e0776025381dc8094e0dfe0253812980a9e07e202a7823180a9e0dc602a7813280a9e04d202a7813680a9e109e02a7842a80a9e109602a7859380a9e19a202a7805a80a9e090602a7866180a9e028202a7801f80a9e08ee02a7838e80a9e18c202a7865880a9e0f3602a7827c80a9e02de02a7811080a9e176a02a7809a82d0a04a7056b0129c098c04a702670129c09ac04a703af0129c0ae404a703890129c09ec04a707350129c1ca404a703bb0129c1bfc04a7072f0129c00ec04a702a70129c0cd404a700a70129c02d404a703cd0129c200404a7025301c2c1ce414ad033580af80cd607120335857180cd608ae0c5c8153c0ebc054f003b0153c1cbc054f02b90153c0e24054f027b0153c1cd4054f07290153c15ac054f03bb0153c1bfc054f0cbb0153c029c054f00b50153c0bfc054f0cc30153c2424054f0c8f0153c04c4054f026d0153c0564054f02690153c0994054f05d10153c1dfc0b2900398646800e6006a0039837f800e604760039801c80a9e066a02a783a080a9e118e02a785bf80a9e0e8602a783a280a9e0e5202a7802080a9e04d602a781ef80a9e04ce02a7802880a9e042602a7800080a9e087602a7813180a9e004602a7802280a9e0b7e02a782c280a9e0b8a02a782e380a9e0bee02a781cf80a9e132e02a6819ac00e4066b0275019ac09c4066b026d019ac09a4066b0265019ac3234066b0035019ac1bfc066b023b019ac1754066b033501c2c0f3c070b03d501c2c0144070b021301c2c0004070b072f01c2c00dc070b03a701c2c10f4070b03a501c2c008c070b004501c2c09ac070b05f701c2c0e7c070b026701c2c12e4070b026301c2c119c04bd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1f9812f807e6097201f980fd807e603f202a782fb80a9e064202a780a080a9e088a02a780ac80a9e129202a7860780a9e0dd602a7826680a9e0e3202a780ad80a9e09ba02a68161c11ac058702630161c099c0587026b0161c20f4058708990161c09d4058702710161c09b4058702690161c0994058703d50161c1bfc058703030161c2f2c0587018f0161c026405870d5702634094e08d6025381318094e04ce025381358094e11320253813a8094e04e2025381368094e04d2025381328094e07aa025383ba8094e191a025381f88094e04a602c3837180b0e175202c3837780b0e17a602c3805780b0e016202c3826680b0e04fa02c3815380b0e042a02c381a480b0e16ee02c385ad80a7a0547) (ReplayFast.packedGroup 2 0x7e604ea01f98138807e604da01f98134807e604ca01f9801c807e6006a01f983ba807e6047601f98646807e6054601f981ea807e608fe01f98235807e604c601f98133807e604d601f9844c807e6107a01f983d1807e6124201f98129807e6042601f98000807e6058601f98054807e6015e01f98058807e601aa01f981cf807e608c6))))
def a3 : List (Nat × Nat) := [(28,0x1fc0f007002bc15009e048021010002e), (252,0x6b007f03c015e0a804f024010808003700c005c029), (410,0x3ab1c0ccba17007283801000710370140060029)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb82b58002e0dfe000b83ba8002e00160047827b8011e06e60047814c8011e0e5e004783958011e04d2004781368011e109e004784258011e124200478023801a60ba20069801b801a600d2006f8072801be014e006f8575801be1016006f81b6801be110a006f8477801be0c3a03548034c15ac00d302990034c09a400d3026d0034c212c00d308550034c213c00d3015d0034c2b6c00d309e50034c2bd400d3069f0034c134c00d3076d0034c31f40d39004782b58011e0532004781348011e04da004784258011e0f46004784278011e04c6004781338011e04d60047815c8011e07120047813d8011e0e52004785d48011e0dde004785e98011e09a60047857c8011e04fa004780728011e184a004780a78011e1732004785f280d52001703b70005c12e40017025f0005c0ae4001703890005c09ec001703bb0005c0ee4001706ff0005c011c001704630005c0994001702690005c09b40017084f0005c2154001708810005c2c9c001709150005c0394001700af0005c032c001700690005c0fc4001702130005c0004001701670005c1a9c001706ed0005c11dc001701410005c07f4001700010005c084c001703bb0005c0ae4001703b90005c0edc001704b90005c097c001704630005c0994001702690005c09b4001708550005c1bfc00170b270005c029c001700e50005c02a4001708810005c24540017089f0005c213c001707290005c1f5c0017043b0005c0bcc0017073d0005c0a84001700090005c002c00df04830037c0bec00df02f70037c209c00df0b990037c01bc03f304b501964059e0772016781db8059e09720167812f8059e08c6016781328059e04d2016781368059e1096016784408059e10aa016784278059e0572016781c48059e04fa016786a58059e012e016785cc8059e062e016781018120a008f056b0023c098c008f02670023c09ac008f02b90023c0e24008f027b0023c1ca4008f06ff0023c1cbc008f072b0023c011c02cf015f00b3c213c02cf077900b3c1dec02cf075300b3c23fc02cf0d0d00b3c09b402cf00e500b3c029c02cf026900b3c10f402cf026500b3c174402cf06e300b3c2ea402cf06ef00b3c2f4c02cf027900b3c26fc02cf0bd900b3c279c02cf0be700b3c304402cf0b7502ca4011e0572004781c48011e04f6004783958011e0ad6004781318011e04ce004781358011e0e52004781db8011e0972004781dd8011e07720047837f8011e19f6004780238059e01ca016780538059e0196016780348059e0ba2016781328059e04d2016781368059e10aa016784408059e1096016785758059e06da016784778059e06ea016780638059e0282016780198059e0d4e016784a48059e182a03568063c1cbc018f06ff0063c3004018f07d70063c2004018f07e10063c187414d1006982b5801a604c600698133801a604d60069815c801a607120069813d801a60e520069837f801a61752006985e9801a604f20069813e801a617b20069810a801a6012e00698612801a616d60069832f801a6173200698111801a606ea05948023c0ae4008f03890023c09ec008f07290023c0eec008f0b610023c203c008f0b270023c1744008f026d0023c09a404c9002f801c800be006a002f811d800be191a002f813a800be04e2002f8136800be04d2002f80178011e029a004780288011e089e004781ef8011e09ee004781b18011e079e004783568011e0e52004781338011e172e004781358011e1132004783bb8011e11de0047851f8011e18fe0047834d8011e16f2004785288011e175204c48017c00e4005f0c8d0017c00d4005f06ff0017c08ec005f05d50017c00bc008f07410023c2dfc008f07430023c1d14008f07290023c09ac008f03df0023c11fc008f027b0023c099c008f09770023c221c008f02630023c16fc008f05850023c1714008f05c70023c159c008f07bf0023c20cc008f03770023c0f9c008f05630023c12e4008f03c70023c07fc008f025f0023c011c00d3046f0034c16a400d302130034c10f400d30045018a4011e16fe004781358011e04ce004781318011e0e520047813d8011e0e8e004783a08011e02ce004783718011e1752004783778011e17a6004784028011e09f60047810a8011e012e004782f88011e008e00698057801a6018e0069843a801a60892006981b2801a616e200698238801a61682006985a2801a60af204ee8017c09d4005f02710017c09b4005f02690017c00e4005f00350017c08ec005f0c8d0017c07e4005f03df0017c13dc005f03630017c0a64005f03cf0017c1cac005f072f0017c099c005f026b0017c2264005f083d0017c1e8c005f01fb0017c1314005f04e10017c00bc00d300a70034c202c00d308850034c054c00d3061d0034c257400d3069f0034c1c7400d30c0f0034c25c400d30b990034c1c6417ad002f81b1800be04ce002f8135800be107a002f844c800be04ea002f8138800be04da002f8134800be0532002f82e3800be0b8a002f827b800be0e5e002f837f800be0eea002f8180800be0606002f8129800be0e32002f8607800be0d36002f80fe800be0546002f8405800be0006002f8379800be0e9a002f8016800be0046002f8018800be00d2002f81c8800be05d2002f84ee800be0e0e002f8103800be005e022b84ec808ae045602f48151c0d8c054702670151c09ac054702710151c09b4054702690151c0f3c054708850151c0a0405470a0906ab4094e06c6025381338094e04d60253841e8094e0f460253844c8094e0eee0253813a8094e04e2025381368094e04d2025381e78094e05320253827b8094e04fa025384de8094e12060253838f8094e149a025384428094e0d36025383cb8094e0e76025384ae8094e03fa0253834f8094e005a025381a0828fa03f7026700fdc09ac03f7083d00fdc226403f7072b00fdc09d403f7027100fdc09b403f70ba900fdc2f4c03f7093500fdc2f5c03f7014f00fdc018c03f7006500fdc2ec403f70beb00fdc0a5c03f7029f00fdc1c8417d1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4782e28011e0b420047864f8011e19c2004781888011e061e004782348011e04620047811a8011e192e004782488011e0aa2004785228070a00730147001cc0a6c00730825001cc044c0f79002f840b800be029e002f85e3800be0f2e002f8050800be0fce002f830b8317a001700350005c08ec00170c8d0005c00e40017002f0005c0ae40017056b0005c0e240017027b0005c002c008f014d0023c013c008f00510023c1a7c008f04f70023c0dcc008f02990023c1cbc008f02690023c09b4008f084f0023c2154008f08810023c247c008f0b990023c23bc008f03710023c0db4008f0a610023c2c24008f00db0023c307c008f08ed0023c00dc0ba1000b815c8002e0712000b813d8002e0e52) (ReplayFast.packedGroup 2 0xbe04de002f8139800be1082002f837f800be0606002f80b0800be0602002f80b2800be101e002f813d800be19de002f8397800be102e002f80a7800be0d8e002f83ba800be0eee002f84fe800be04ea002f8138800be04da002f8134800be12a2002f80178011e0072004782df8011e0b0a))))
def a4 : List (Nat × Nat) := [(5,0xfe07802bc15009e048021010002e), (23,0xed66b032e95542e00fe07803901c00af054827813209004202000e206e018008003e011), (28,0x2fd17441d80e805f82bc15202c), (99,0xcba11004001c40dc06402a00c005a029011008003e011)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x47824b8011e0796004784538011e0062004780568011e0fce0047817f8011e0e660302801cc2ea400730bd305eb400be0eea002f8005800be12a2002f8363800be0d8a002f8646800be006a002f837f800be0476002f8017800e60ef2003983bd800e617660039844c800e61222003984ad800e613de003984c5800e604d600398098800e604ce003982c7800e61a5a00398131800e6029600398235800e609c600398670819fa005f02750017c09c4005f026d0017c09a4005f02650017c1dd4005f000b0017c2544005f06c70017c3234005f00350017c1bfc005f023b0017c1ddc005f08170017c27f4005f014f0017c00bc007303d5001cc11ec0073047f001cc11ac00730729001cc1cd400730263001cc099c0073029f001cc09ac00730297001cc33540073026f001cc038c007300e5001cc03a400730c9f001cc335c00730301001cc0c0c00730555001cc0fc400730165001cc058400730cab001cc00e4008f0c5f0023c1e5c008f052b03f3400be0016002f840b800be029e002f83ba800be12a2002f80a3800be006a002f811d800be191a002f8677800be005e0047809c8011e006e004780238017616fe005d83a1801760e8a005d83948017604d6005d813d8017604ce005d86718017604c6005d829680176041e005d82c2801760b8a005d82e3801760ace005d83ec801760f7e005d802a801760b7205628023c00dc008f01390023c33bc008f08170023c053c008f06c70023c1dd4008f07770023c27f4008f09510023c051c008f06ff0023c011c00bb005d0037c09ac00df0cf90037c0d7c00df02670037c338c00df02050037c098c00df052d0037c33b400df059d0037c159c00df07d90037c0d9400df09010037c02b400df07970037c000c0fe1005d81c4801760272005d813a8017604e2005d81368017604d2005d8137801761086005d85a980176148e005d813980176016a005d82b3801761886029a8023c00dc008f01390023c33bc008f08170023c053c008f06c70023c1dd4008f07770023c27f4008f01470023c09ec008f0047002ec09ac00bb035f002ec099c00bb0ce3002ec098c00bb052d002ec335400bb00db03ec4011e04f60047801b8011e19de0047840b8011e029e0047837f8011e108a0047841e8011e008e005d80568017601ca005d805380176073a005d81888017600d2030e8023c09bc008f02730023c20f4008f08450023c09ec008f00370023c04e4008f0cef0023c205c008f014f0023c1b1c008f07750023c1ddc008f09fd0023c2544008f06ff0023c310c008f0047002ec16fc00bb05a1002ec333400bb0c9f002ec020c00bb007d002ec0c4400bb006901874011e04f6004786778011e04ea004781388011e04da004781348011e0dfe004781318011e0536004781338011e053e004786498011e052e0047807183352005f0cef0017c00d4005f072f0017c002c005f08170017c053c005f06c70017c1dd4005f07770017c27f4005f02750017c09c4005f026d0017c09a4005f02650017c051c005f0c8d0017c1bfc005f023b0017c00bc008f08c70023c2dfc008f07430023c1d14008f07290023c00ec008f026b0023c0d7c008f027b0023c11bc008f02670023c338c008f02050023c3384008f02630023c18ec008f0ce90023c0f2c008f021b0023c0804008f005d02b8400be0016002f8363800be0eea002f83bb800be13fa002f840b800be04ea002f8138800be04da002f8134800be04ca002f801a800be0476002f8646800be005e00478023801be08ea006f82cc801be04c6006f8139801be04ce006f8137809aa008f0cef0023c1cbc008f014f0023c09d4008f02710023c09b4008f02690023c0994008f01470023c3234008f06ff0023c01bc008f00ad0023c0394008f00a70023c02d4008f0c010023c011c0227026b0089c099c02270ce30089c098c022705bf0089c1674022705490089c00ec02270ce10089c208c02270523031d4011e0712004786778011e04ea004781388011e04da004781348011e191a0047837f8011e04de004784228011e1086004780238044e04e6011381548044e0ace011382938044e052a011384b78044e0536011382198044e0076011386708044e1432011384248044e144e01b68037c1cbc00df014f0037c099400df06ff0037c203c00df03010037c0c0c00df01650037c058400df006f0089c09ac0227035f0089c099c022702630089c1674022705670089c00ec02270ce10089c18ec022705190089c009c022707f10089c1bcc04a9006f8137801be147a006f8139801be007205668017c33bc005f08170017c053c005f06c70017c1dd4005f07770017c27f4005f02750017c09c4005f026d0017c2544005f027b0017c00bc00df03ed0037c11d400df003b0037c098c00df02670037c0a7c00df026b0037c0a5c00df0c9f066a400be04f6002f8677800be102e002f80a7800be0d8e002f83ba800be0eee002f84fe800be028e002f8017801be015a006f8072801be014e006f805a801be073a006f8188801be061e006f80378044e04d6011381af8044e19aa0ce28037c33bc00df06ff0037c211400df083d0037c011c00df00690037c00ec00df08f90037c289c097d00698137801a604e600698397801a61802006982c3801a610d2006983c3801a605fe0069817e801a6045200698116801a603ea006980f8801a611e6006981ed80a92008f0cef0023c1cbc008f0bc70023c00ec008f03d70023c2424008f04550023c1bc40fcd002f813d800be19de002f840b800be029e002f8363800be0eea002f83bb800be13fa002f813a800be04e2002f8136800be04d2002f8132800be0d8a002f80a3800be0dfe002f80178011e04d6004786728011e06be004781338011e19c6004781318011e19aa004782d08011e01b60047841a8011e115a0047831e8011e0ff2004784a28011e18c20047865b8011e18460047825f8011e18ee0c028017c205c005f014f0017c00bc008f003b0023c23e4008f0bc70023c289c097d) (ReplayFast.packedGroup 3 0x275001cc09c400730775001cc254400730841001cc210c007300390023c011c022700370089c0174022702630089c17140227006f0089c02b4022700e50089c0c24022703070089c0c3c0227022d04ec401be107a006f83d1801be0dfe006f8180801be1886006f81b2801be0c3a006f8050801be0fce006f813c801be0006006f838f801be149a067e802ec00dc00bb072b002ec09b400bb0267002ec0a7c00bb0297002ec005c00bb020f002ec081400bb07d9002ec0f6400bb00db002ec030c00bb0631002ec232c11e50047813d8011e0e56004783978011e04ea004781388011e04da004781348011e04ca0047837f8011e08ea004781318011e04ce0047814f8011e052e0047863f8011e0d32))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xc8d001cc09ec0073072b001cc00e4008f026b0023c0d7c008f02670023c338c008f02630023c011c0227052d0089c11d4022706230089c33e40227027d0089c1c74022706ed06794011e102e004780a78011e0d8e004786468011e0272004785d48011e174a004785bd8011e16f2004785f680d920073027b001cc1cac0073072f001cc1d9c0073) (ReplayFast.packedGroup 1 0x1cc002c00730817001cc053c0073002f001cc1d9c00730775001cc2544007306c7001cc051c00730035001cc08ec0073))))
def a5 : List (Nat × Nat) := [(23,0x1ac01fc0f007002bc13c090042020006002e), (28,0xed66b007f03c01c80af04f024010808003700c005c01f), (46,0xcbc65d2fc82e816c08003f81c40dc06401f007c032011), (52,0x65d08f04401c00d403f81ec0ee07202f01500a003e018008003e011), (55,0x1dacd6065d2fc15542e00e1054826012008404001c40dc030010006402200e)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x11b801b80fb20227027b0089c33bc022700350089c1cbc022700550089c002c022708990089c205c0227014f0089c1b1c022707750089c1ddc022709fd0089c210c02270c330089c00bc022702750089c09c40227026d0089c09a4022702650089c254402270c8d0089c1bfc0227023b0089c044c0237011b00a5c0a7c0297005d00a5c3354029703ed00a5c036c02970aa300a5c0e0c02970a6f00a5c23cc0297028f00a5c0f6c08c9011b83978046e1132011b840b8046e029e011b83bb8046e04de011b81398046e1082011b837f8046e04c6011b860d8046e0b8a011b82d08046e08ea011b864b8046e08d2011b85478046e1446011b80418046e0706011b84ec81ea20227026f0089c09cc022708990089c013c022702750089c09c4022706c70089c051c022706ff0089c25bc022702970089c1684022704750089c099c02270ce30089c0b04022700170089c306c0227027d0089c1ea4022705d30089c020c155d005580058015611320055840b80156029e005583bb8015604de0055813980156107a005584228015618660055864680156006a0055801780156009e0055813a8015604e2005581368015604d200558132801560d8e005580a3801560eea0055811d8015600aa011381ea8044e08f60113823f8044e08d6011382418044e1116011384b78044e09660113865b8044e144e0113866a8044e128a0113813c8044e01c6011383c4811da00ab000b002ac226400ab0817002ac053c00ab026f002ac09cc00ab02a9002ac1ddc00ab083d002ac323400ab0035002ac00bc00ab004f002ac09d400ab0271002ac09b400ab0269002ac099400ab06c7002ac051c00ab0775002ac08ec00ab072f002ac0154022703890089c159c0227038d0089c0a540227038b0089c0a6c022704b30089c11940227003b0089c12e402270cb70089c297c0227094501484015619de0055844c80156001600558363801560eea005583bb8015613fa005581378015604e60055864680156006a0055801780156009e0055813a8015604e2005580a38015604760055813d8015600aa011386528044e12de0113814b8044e08d2011382d08044e09c6011386718044e192a0113804182e2200ab027b002ac00d400ab072f002ac226400ab0777002ac09bc00ab0273002ac20f400ab0841002ac323400ab002f002ac013c00ab0275002ac09c400ab026d002ac09a400ab0265002ac1dd400ab000b002ac254400ab06c7002ac051c00ab023b002ac011c00ab04b3002ac0a7c00ab05a1002ac138c00ab0c1b002ac325c00ab0cb7002ac251408d10047813d8011e19de0047840b8011e029e004786198011e0d8e0047866a8011e01b6004784568011e00720047801d8011e097e0047831e8011e128a0cb6801cc1cbc007303c5001cc0c1c007307cf001cc29fc00730a7d001cc04dc0073013b001cc23cc0073087d001cc0f6c007304650148400be0eea002f8005800be12a2002f8363800be0d8a002f80a3800be0476002f8646800be005e003983b3800e60072004781238011e0ef20047835d8011e0ef6004783a88011e12ee004785d98011e1132004784be8011e1316004784a18011e1752004781358011e06be004780a28011e04fa0047813c8011e19c6004786968011e01420618801cc002c0073002f001cc1d9c00730275001cc09c40073026d001cc09a400730265001cc1dd400730951001cc323400730035001cc1bfc0073023b001cc205c0073014f001cc00e4008f03d50023c11fc008f046b0023c1ca4008f02630023c099c008f029f0023c09ac008f02970023c2104008f08450023c210c008f0c7f0023c11dc008f0047002ac0fbc00ab0499002ac125c00ab020f002ac0154022700ab0089c02a4022700e50089c029c022704fd0089c0c8c022708cf0089c232c022708f30089c0ab4022703db0089c18c4022702a50089c1cfc022705970089c21740fcd005582358015604c6005581338015604d60055813a8015604e2005581368015604d2005581328015607aa00558180801560606005586218015602ca00558241801560142005583cb80156099a005582d7801560fce0055808d80156012a083a8023c2ea4008f0bd305bb400e600160039840b800e6029e00398017800e60ece003983ba800e612a2003980a3800e6006a0039811d800e6191a0039801c8011e0e8e004785bf8011e0e86004783a28011e0e52004781358011e06be0047813d8011e04ce004786718011e110e004781318011e0226004782c28011e0b8a004782e38011e0ace004782968011e08ea004782708011e0f7e004783ec8011e041e004782b18011e00aa05b8801cc00d40073072f001cc002c00730817001cc053c0073002f001cc1d9c00730775001cc2544007306c7001cc051c0073023b001cc17540073053d001cc3234007300390023c221c008f07a30023c011c0297026b00a5c0d7c0297026700a5c338c0297020500a5c098c029705bf00a5c1614029705c500a5c171c0297056700a5c15240297083300a5c044c0297052d00a5c11d4029704e100a5c33e40297071d00a5c1bb402970a4d00a5c33cc0297014b00b3c1cac02cf074900b3c1d2c02cf025d00b3c13ec02cf039b00b3c315c02cf044b00b3c1fc402cf00ad05044052e0e5e014b83ec8052e19da014b80188052e015a014b81b28052e0fb6014b83cb81fc2022702630089c1cbc022708170089c053c022706c70089c1bfc022701390089c2dec022703650089c2fb4022702190089c0024022700330089c1884022705110089c119c0227025f025c4011e029e0047813a8011e04e2004781368011e04d2004781328011e0dfe004781378011e1086004785008011e04e6004782b38011e04c6004781338011e053e0047814b8011e008e011382cc8044e006e0113802e8044e14a20113800b8044e090a011383ec8044e184201138056828f2008f0a010023c1cbc008f014f0023c1bfc008f0ba90023c2f4c008f0be10023c26f4008f00330023c02b40795) (ReplayFast.packedGroup 3 0x55864680156006a0055801780156009e0055813a8015604e2005581368015604d200558132801560eea005580058015612a20055837f801560476005581378015618660055844c80156108a0055813980156102e005580a78015600aa011380898052e07aa014b823d8052e08fe014b82358052e07de014b84458052e04c6014b84b78052e19ae014b814f8052e01c60cd48089c01540227000b0089c2264022708170089c053c0227026f0089c09cc022702a90089c09d4022702710089c09b4022702690089c0994022707750089c2544022700350089c08ec0227011b0089c044c0297038900a5c159c0297059900a5c291c0297029500a5c098c0297008300a5c0a7c0297001703d44046e0076))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa585ef8029606be00a583bb80296040a00a580898029608ea00a58270802960a5a00a5867c8029619da00a5854780296118e00a5839480296014a014b8273813ea02270cef0089c1ab4022706c70089c1bfc02270a270089c17a4022704b70089c19b40227010b0089c11a4022704ed0089c2de4022700270089c159c0227059d0089c186c06cd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x558363801560d8a005580a3801560dfe0055811d801560baa0055802a8029604d600a581338029619c600a5813180296183600a58235802960d5a00a584728029619de) (ReplayFast.packedGroup 0 0x156191a0055801a80156005e00558027801560eea005580058015612a2))))))
def a6 : List (Nat × Nat) := [(23,0xd600fe07802bc13c090042020006002e), (28,0x32e974823c0e406a026410805e01f00ec06e02000f8070022004), (35,0x1daccba5d22aa83f81e00e4070035015e0a904f026412008404001c4076037016007c022004), (42,0xd600fe078038015e09e048021010002e), (141,0xaaa0e004c008403e011)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x56b002ec098c00bb03b7002ec12e400bb025f002ec015400bb0bb3002ec205c00bb014f002ec1d9c00bb0267002ec09ac00bb02b9002ec0e2400bb027b002ec1dd400bb0951002ec1b1c00bb0147002ec1cbc00bb0a01002ec0174014b08550052c2204014b01030052c013c014b00a50085c2984021700db0085c042c022702690089c0db402270b090089c23b4022700370089c1a6402270b0b03514042e0ad6010b81328042e1842010b82e88042e092e010b800b80c22014b02630052c0dc4014b0c2100524040e028e010383638040e0eea010384a88040e0ece010385d98040e102e010380a78040e00ba010384258040e11020103842a8040e0ad6010381318040e04ce010381358040e0e52010381db8040e09720103837f8040e1a02010380528040e14c20103867e8040e01ca010382e88040e18860103856d80dd2014b03710052c0a7c014b02650052c0db4014b0b09019c401760e52005d82b58017604c6005d81368017604d2005d814f8017604ca005d82e8801761916005d867e801760b2a005d80278308200ab0767002ac0ae400ab0389002ac09ec00ab0729002ac0eec00ab0775002ac254400ab06c7002ac1bfc00ab0ba9002ac1bbc00ab0bd3002ac029400ab0279002ac2d9400ab027d002ac08e400ab07a3002ac015400bb0817002ec248400bb014f002ec304c00bb0855002ec220400bb0add002ec22d400bb0915002ec124c00bb00e5002ec0f7400bb004f01814015604ce00558135801560d8a005580af80156109e005583bc801560ef60055847f8015612fa0055813680156052e005584af80156140a005580a280156053e0055806e817e2008f023b0023c00bc008f03b70023c12e4008f025f0023c0ae4008f03890023c09ec008f03b90023c002c008f06c70023c3234008f00350023c1bfc008f07750023c0ebc008f0047002ac2ecc00ab0777002ac205c00ab09fd002ac053c00ab0055002ec0fc400bb0463002ec010400bb0265002ec09a400bb026d002ec337406d90055800580156008e005585d980156102e005580a780156005e005581d7801560572005581c48015604f60055811d801560ad60055836380156028e0055801a80156191a0055808d8015600aa005d8027801761a12005d802e8040e1572010385568040e02de0c5e802ec046c00bb0bb3002ec1b1c00bb0775002ec1ddc00bb09fd002ec0ebc00bb02b9002ec0e2400bb027b002ec1ca400bb056b002ec098c00bb0267002ec254400bb06ff002ec09b400bb0297002ec09a400bb029f002ec2a8c00bb0265002ec327400bb05d1002ec0b0418bd0055808d8015617660055840b80156029e0055815c8015607120055813d801560e52005582b58015604c6005583ba8015612a20055802a801761996005d81368017604d2005d814f8017604ca005d867e81742008f002f0023c0ebc008f0c8d0023c0ae4008f03890023c09ec008f07290023c08ec008f03b70023c12e4008f025f0023c0ee4008f07750023c002c008f09510023c1b1c008f00350023c1bfc008f0047002ec118c00bb0265002ec09a400bb0371002ec09b400bb084f002ec215400bb0881002ec212c00bb0817002ec053c00bb0a61002ec038c00bb00e5002ec336c00bb0c99002ec00fc00bb004f002ec11dc00bb0483002ec2514196d0047811d8011e005e004782b58011e0016004783638011e0d8a004780a38011e006a004786468011e00ba004780278011e008e010384278040e0d76010383598040e0e4a010381368040e0676010381348040e096e0103814d8040e021608248023c3234008f00350023c08ec008f000b0023c00bc008f005d0023c013c008f03af0023c00ec008f072f0023c15ac008f02630023c099c008f026b0023c0edc008f04b90023c097c008f02b90023c0e24008f027b0023c1b1c008f01470023c1bfc008f08170023c3424008f014f0023c040c008f0ad70023c2b64008f00470089c2154022708810089c336c022700e305304011e0d8e004783ba8011e0eee004784fe8011e04d6004781368011e052e004781348011e04ca00468081c205c0207014f0081c1ddc020707750081c2544020701470081c12cc020703dd0081c09b402070a27055c40176075e005d801d801760e5e005d815c801760712005d813d801760e6a005d82b58017604c6005d81338017604d6005d8394801760eea005d84a8801760d8e005d8362801760dfe005d802e8040e02be010384278040e11fe010384888040e04da010380988040e053e0103817f8040e00ca0103806b812d200bb03af002ec00ec00bb02b9002ec0e2400bb027b002ec1cd400bb0729002ec15ac00bb0263002ec1dd400bb0951002ec1bfc00bb0817002ec053c00bb0ce1002ec015400bb0ccb002ec09b400bb0269002ec0a7c00bb0265002ec332400bb0c8f02ca401560d8e005583ba801560eee005584fe801560572005581c48015604f6005581d7801560e6a005583948015604ce005584a88015606da0055814b80156053e005586648330a005f07750017c002c005f09510017c1b1c005f06c50017c051c005f00350017c08ec005f0c8d0017c00bc00ab004f002ac015400bb0767002ec153c00bb005d0081c09ac020702670081c098c02070c1b0081c11ac020706ad0081c08fc02070bdf0081c1ddc020700a50081c11d402070cf90081c2a3c0207066d0081c12dc020701030089c20b4022708db0089c1c44022707010089c1e8c185d00a585ee82dea00bb0767002ec013c00bb0275002ec09c400bb0775002ec254400bb0c33002ec226400bb0843002ec20f400bb0817002ec248400bb014f002ec029400bb0113002ec306c00bb06a3002ec132c00bb005d02414044e107a0113844c8044e0d8e011383628044e0d5a011385468044e047e011382978044e0216011386448044e09da01138478820da014b07a30052c1d9c014b07750052c2544014b06c70052c2ea4014b0bd30052c2dec014b06910052c306c014b047d0052c304c0995) (ReplayFast.packedGroup 3 0x4781818011e014e0538801ac15f4006b0d55001ac09ec006b072906ad400be0da2002f836a800be18d6002f8449800be0ea6094c8005c1dd40017023b0005c3234001700350005c1bfc0017000b0017c1b1c005f09510017c00bc008f02b90023c0edc008f03b90023c15ac008f03890023c12e4008f02630023c09ec008f025f0023c1ca4008f0047002ac1d9c00ab0055002ec2ecc00bb0817002ec053c00bb005d006cc0fc401b30463006cc099401b30269006cc0dc401b3026d006cc0db401b308d1006cc0364020700dd0081c037c020700e50081c02940207004f0081c120c02070b0b0081c11dc0207003d067a4029604ca00a581348029604da00a5842a80296188600a5856d80dd200bb))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x93b0001c268c000701410001c011c0007094b0001c2564000705a10001c086c0007043f0001c1f9c00070b3f0001c000c00ab0603002ac0d4c00ab007d029c4011e04ea004781388011e04da004781348011e089e0047837f8011e04ca0047814c8011e09360047814d8011e0432004783148011e0fce004785a38011e0cb60047804c8011e07d2) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x83d0001c24ac0007076f0001c09bc000702730001c09d4000702710001c09b4000702690001c113c000706ff0001c00bc000706d10001c04fc000707750001c1e540007) (ReplayFast.packedGroup 0 0x702670001c09ac0007))))))
def a7 : List (Nat × Nat) := [(1,0x35817e4aaa0e005b82bc1580a804f824010808003881b80bc011), (5,0x7f03c015e09e048021010002e), (23,0xaf04f8264120084), (26,0x1ac0aaa0fe057827c12008404001c405c010), (82,0x6b12e985c01c80a904c024010808003881b80a0030)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb83e68002e0476000b83e58002e1316000b84cc8002e0e9e000b83648002e0e46000b86468002e0272000b83718002e00160055837f8015600aa016781db8059e0772016782b58059e0972016781318059e04be016781338059e08c6016781358059e0e56016784978059e135e016780b3806de053201b786a3806de12d601b785e9806de0b6e01b7814f806de075e01b780a0806de0ca201b78530806de01c60c8e80b3c1f3402cf07cb00b3c262c02cf085700b3c09b402cf026900b3c099402cf03b900b3c0edc02cf04b900b3c097c02cf046300b3c1cac02cf072f00b3c15ac02cf026300b3c099c02cf026b00b3c1bfc02cf072900b3c014402cf0d4d00b3c35e402cf0bd300b3c34ec02cf03af00b3c165402cf050700b3c2b4c14b900558646801560476005580018015600160055837f801560dc60055809c801560d6a00558364801560eaa0055839180156131e005583e6801560f96005583e280156107e005581358015604ce005581318015608d60055802a8059e028e016783638059e13a6016786a38059e12d60167829f8059e17a6016782db8059e1306016784f78059e1852016780a08059e06ca0167860d8059e1a7a016784da828aa00ab07cd002ac1f2c00ab098b002ac20fc00ab026b002ac099c00ab0263002ac11ac00ab072b002ac1f1400ab0567002ac002c00ab06e3002ac1ca400ab0755002ac0d8c00ab0035002ac266c00ab0ba9002ac1bbc00ab0bd3002ac1e5400ab09d5002ac09e400ab027d002ac2dc400ab01590691400d600a20035841f800d604d600358133800d604c600358235800d60e5e0035837f800d602720035835a800d60d92003583aa800d6131e003583e6800d60f960035869d800d613de00358614800d60b62003582b9800d614b60035804c800d610020035805380c0a001708570005c09b4001702690005c099400170bcf0005c155c0017083f01354000e0476000386468000e0016000380178000e008e00038001800d60572003582b5800d6071200358131800d604f600358133800d604d60035801a801560dfe0055802a8059e02be016784278059e0ef2016783bd8059e0ea60167847f8059e04da016784958059e04d2016786b28059e04ca0167814c8059e0ba2016782ca8059e007a016780a58059e0d9a0167853a8059e1ade0167849d8059e052e0167803080a7a029708ff00a5c1dec0297077900a5c1ca4029703bb00a5c0ae4029703af00a5c0cd4029700b5031c401560da2005583bb8015600aa014b83668052e10c2014b84908235200ab0777002ac277c00ab0113002ac1ca400ab056b002ac0ebc00ab0735002ac042c00a9011380278044e00a2069e8085c0104021707350085c1bfc021702630085c099c0217026b0085c1ca4021703b90085c040c0217026d0085c09a4021702990085c0a6c021702130085c000402170b3f0085c27a4021700a90085c02bc021700b50085c0efc021700a70085c265c021706490085c1f7c021707d70085c1f8414d1010381dd8040e05720103842a8040e11720103805a8040e164e0103856d80d5200ab03af002ac1bfc00ab04c5002ac174400ab06a3002ac099400ab09e9002ac09a400ab00b5002ac09b400ab084b002ac24ac00ab0699002ac00fc191d00358001800d60572003581c4800d604f600358394800d6005e003586ad81732000700470001c00bc000706d10001c04fc000707750001c00d4000706ff0001c000c00ab06cd002ac218400ab0a75002ac29cc00ab08c3002ac24ec00ab0a93002ac164c00ab048f002ac322400ab0899002ac359400ab026b002ac099c00ab00d9002ac1abc171d004780178011e1766094c8001c1bfc0007002f0001c1b440007013f0001c000c008f07530023c2264008f092b0023c09ac008f0d650023c099c008f00d90023c1abc171d0003837f8000e04ea000381388000e04da000381348000e005e000383688000e027e000383bb8000e13be000382278000e01b2000381338000e04d60003841e8000e1256000380018011e08da004781ef8011e0996004782378011e1aba04848001c04fc000706d10001c00bc000706ff0001c1ddc000709df0001c09d4000702710001c09b4000702690001c113c000700d90001c099c0007026b0001c09bc000702730001c20f4000708450001c1ca4000700550001c1f4c000700030023c0a7c008f00470081c11d402070b3d0081c2684020705a10081c159c0207020f0081c07f402070c690081c327c0207027d0081c114c020707150081c1c6c020707e70081c0a04020703ad04b44011e04d6004781378011e04e6004784228011e0fa6004783948011e107a004784958011e0ede0047813a8011e04e2004781368011e04d2004782278011e0dfe004781328011e0da2004783ba8011e05320047824d8011e0536004780238040e0282010384948040e15260103846a8040e05a20103814b8040e02760103809b8040e040a0103810c8040e11ae0103828d8040e0c52010383f38040e050e010385a38040e17760598806cc098c01b305a9006cc11d401b3005d006cc1fd401b30469006cc21ac1341005d809e80176007a067e802ac1ca400ab0275002ac09c400ab026d002ac09a400ab0777002ac277c00ab044f002ac1bfc00ab002f002ac1b4400ab013f002ac1dd400ab0267002ac09ac00ab026f002ac211400ab083d002ac09cc00ab07d3002ac1dbc00ab092b002ac000c00ab029f002ac018400ab0297002ac24a400ab0141002ac011c00ab094b002ac256400ab05a1002ac159c00ab020f002ac07f400ab0453002ac1f9c00ab0281002ac0eb400ab0447002ac0c9c00ab0d57002ac1a7c00ab00b505e54011e04ea004781388011e04da004781348011e089e0047837f8011e05320047814d8011e008e0055800080156168e005583f3801560f2e0055800680156014e02f28023c1bfc008f02750023c09c4008f026d0023c09a4008f02650023c0fb4008f03e90023c2d34008f00090023c106c0fcd) (ReplayFast.packedGroup 3 0x1b786a7806de04be01b783978118a02cf000b00b3c323402cf023b00b3c000c02cf005500b3c1bfc02cf07cd00b3c1f2c02cf098b00b3c1ca402cf099900b3c1b2402cf072300b3c20fc02cf026b00b3c099c02cf026300b3c11ac02cf047500b3c138402cf072f00b3c1cac02cf016700dbc0d8c036f06c500dbc1b1c036f09d300dbc351c036f096b00dbc0584036f053f00dbc0d74036f098300dbc005c036f0c1b00dbc0c24036f00ad01814059e0f9a016783e58059e1316016783958059e0e5e016783948059e1a82016786a1827ba00ab0857002ac09b400ab0269002ac099400ab0481002ac155c00ab0263002ac20fc00ab026b01334002e0006000b842b8002e04da000b81348002e04ca))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x26700b3c098c02cf056700b3c1ca402cf07cd00b3c1f2c02cf020300b3c121c02cf0bb500b3c27ac02cf016500b3c09e402cf0a5b00b3c20ec02cf097f00b3c02ec02cf061f04f74002e0476000b80018002e00aa000b842b8002e04da000b81348002e04ca000b86468002e0016016780b3806de076e01b781dc806de0ad601b782e8806de0972) (ReplayFast.packedGroup 0 0x2cf083f00b3c04e402cf06b500b3c194c02cf07c500b3c09ac02cf))))
def a8 : List (Nat × Nat) := [(1,0x3f81e00af048021010002e), (5,0x3f81e00af04f024010002e), (26,0x35815541c009e04c82141000710370178052011), (35,0xaf054827c120084), (42,0x2aa824010a010), (46,0xbf055505602400a003000e8064022008), (108,0x2fc155417c0ac054026012008402800c003c011), (129,0xd6265f2e883901580a804001fc0e206102800c0040019), (133,0x35897441c80ac05402000fe07103080c0032011), (137,0xaaa0ac05401c4062011), (165,0x35899741ca0e004001fc0e205001800a4040019), (179,0x35815541b80be04c821410007f038814007803701800b405200c)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x12783b28322a009702630025c1cbc009706ff0025c1ddc009702750025c09c40097026d0025c1dd4009700510025c10f4009709b30025c01140097004b0093c0a7c024f091f0093c344c121500c383bb8030e04f600c384438030e0eea00c382ea8030e08da00c3865f8030e05ae0cb88060c05c4018300ef0060c03ac018300ed0060c0304018700c30093c345412ed00c380b88030e01de00c380758030e01da00c380608030e04ea00c381388030e04da00c381348030e04ca00c380338030e0eea00c386888030e110e00c381ea8030e181e00c3831d8030e023200c381318030e04ce00c380618049e04d60127814c8049e04de012784a88049e0eca012781398049e19160598808cc221c02330567008cc11d402330273008cc09bc190100c380288030e0e5e00c383bb8030e0dfe00c3813a8030e04e200c381368030e04d200c381328030e0eea00c381338030e04d600c381378030e04e600c382b38030e0b3200c380fe8030e087a00c384d98030e006200c380228030e009600c3814f8030e115a00c3848f8030e1a26096e8060c1dd4018304d10060c1a3c0183071f0060c28bc0183071b0060c2844018308c10060c1ddc01830c75016b4019e0afa006782d18019e1a2a0d108005c09d4001702710005c09b4001702690005c0994001707750005c000c001701710005c08ec001705d50005c3234001706e30005c00bc00170c610005c002c00cf00c10033c11fc00cf027b0033c121400cf09770033c221c00cf00330033c044400cf046d0033c03c400cf00c30033c0fe400cf0067008cc289c02330817008cc1d94023304cb008cc053c02330ce7014b404460dde011183d182b020187027b0061c099c018702630061c159c018702730061c09bc018707770061c11fc018701710061c1b8c01870c610061c1214018700330061c221c018707750061c175401870c8d0061c03c4018700f30061c33ac018703f90061c1724018707e90061c132c01870c6d0061c0944018709fd0061c1c3c01870bb90061c1c1405dd006781ef8019e00a20067813d8019e07120067813b8019e110e006784bb8019e0e5e0067837f8019e0dc60067813a8019e04e2006780b88019e0baa006781358019e04de006784228019e126a006785008019e04e6006782368019e0552006780788019e1af6006781fc8019e0e3e006786368019e04a2006783878019e0502006784068019e0f6a0067804c8019e1002006780028019e02b20067808c8019e177a006780188019e00ce00c381498030e052e00c381e28030e044e031e8060c00bc018305d50060c14f4018300eb0060c03b4018300c10061c09ac018702670061c098c018700c30088c2ea402230bd3013f4030e01de00c382d08030e0b3a00c3841883302018300ef0060c00bc018301710060c09bc018308990060c24d4018302730060c3304018302a90060c0e240529000b82be8002e04f6000b83438002e01de000b85e98168a0007023b0001c3234000700030005c215c001707cb0005c1f34001707230005c1b240017074f0005c26640017026d0005c262c001707770005c09a4001702650005c01540017000b0060c1b44018306d70060c049c018302b90060c0eec0183056b0060c098c018302670060c09ac0183092f0060c26bc018300c30060c1744018301670060c1b14018306c70060c274c018308970060c282c01830d470060c24b40183032f0060c05140183029f0060c14fc018304290060c044401830a610060c083c018300c100dbc0a5c036f00dd02214059e04c6016781338059e04d60167837f8059e10ae016781368059e04d20167814c8059e1aee01678028835d2018707cd0061c1f2c018702630061c099c0187026b0061c26bc018709150061c24bc018703bb0061c0ae4018706ff0061c1ca4018708570061c09b4018709990061c1d3c018706c90061c1d540187098f0061c1b8c018706d50061c2874018707630061c1e44018709250061c2d7c0187029f0061c04dc018701590061c0d640187004f0061c2984018709ad0061c030c02cf02ab02c04049e0dae012783688049e191a0127811d8049e00aa0127837f8049e0e52012783a78049e0eee012784cc8049e0f8a0127841f8049e04d6012781338049e04c6012782c28049e0ace012780938059e02ce01b780a3806de0d8a01b78363806de13a601b7844b806de1a8e01b78197806de0f8201b785c2806de0a7e01b780a4806de0b7a01b78088806de08d201b7822e806de04f201b78027806de06be01b7810f806de001201b7828e806de014201b782b68108a02cf083f00b3c09ac02cf026700b3c098c02cf012700b3c11d402cf06d700b3c1b4402cf013f00b3c323402cf072900b3c1d3c02cf077700b3c1ad402cf072300b3c1f2c02cf023b00b3c0d8c02cf05a900b3c059c036f06cd00dbc06dc038706af00e1c207c038708f700e1c1bd4038706e90163406de00aa01b78028806de107e01b78135806de04ce01b7837f806de06ca01b7802e806de040601b785a3806de133e01b7852d806de0432062880b3c015402cf005100b3c1f1402cf083f00b3c09ac02cf026700b3c098c02cf056700b3c31bc02cf06d700b3c1b4402cf013f00b3c1bfc02cf072900b3c1d3c02cf077700b3c1ad402cf072300b3c1f3402cf07cb00b3c27bc02cf07d300b3c010402cf0b3f00b3c296c02cf016700dbc1abc036f09db00dbc207c036f08f700dbc0d7c036f054300dbc0594036f03d100dbc2594036f07ed00dbc02d41521016780288059e04d6016781338059e0dfe016781b28059e00ba016782158059e0432099e8093c20fc024f026b0093c099c024f098f0093c1dbc024f06d70093c1b44024f0c8d0093c08ec024f00550093c1bfc024f06b50093c04e4024f06e30093c1b54024f0a1d0093c27fc024f07910093c2294024f0b810093c0d74024f035f0093c1574024f0c1b0093c0864024f06530093c0024024f01670093c0d8c024f06c70093c274c024f0d470093c049c0de9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x470033c35a400cf01710033c03bc00cf00eb0033c03b400cf00c100334030e125600c383688030e0eea00c383668030e14ea00c384618030e127600c385498030e0b2600c382478030e191200c3868a825da0183092b0060c1dd4018303ed0060c11e40183063d0060c13440183068f0060c01440183003d0060c07f4018302510060c1c6c01830a110060c1ddc018309df0060c31b4018304bf0060c2034018300090060c05640fa9004b813a8012e04e2004b81368012e04d2004b81328012e0eea004b80b88012e0182004b823f8012e04f6004b82378012e12ee004b82be8012e110e004b80618012e181e004b831d8012e0232004b86408012e03fa004b81318012e0096012781ef8049e12a2) (ReplayFast.packedGroup 2 0xb80018002e0476000b86468002e04ea000b81388002e04da000b81348002e04ca000b80058012e0096006780238019e1ad2006784958019e0186006780338030604f600c182378030607be00c182428030608da00c184bb803060afa00c1802880306000200c1837e803060eee00c184ef8030600ba00c182658030604ce00c186ae809aa00cf))))
def a9 : List (Nat × Nat) := [(1,0x1fc0f0057824010002e), (5,0x1ac01fc0f0057824010802e), (136,0x2000e40708350132084)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbb70006c09ac001b02670006c098c001b05bf0006c1614001b05c50006c171c001b04810006c28cc001b046b0006c11d4001b072f0006c002c001b015f0006c20c4001b0bb30006c342c001b05a90006c0d8c001b07430006c1d14001b00510006c084c001b043d0006c1544001b004501cf4002e04d6000b81338002e04c6000b82408002e175a000b82358002e0e5e000b823a8002e0eea000b836f8002e0dc2000b84048002e102e000b868d8002e190a000b80898002e06ca000b86438002e18b2000b813e8221a000300850000c000c000306df0000c08ec00030c8d0000c00040017013f0005c011c00170c7b0005c002c001b06ff0006c0034009707530025c226400970a4f0025c09ac009702670025c0364009706af05c5400360dfe000d80008003618f6000d802380036027e000d813a8003604e2000d81368003604d2000d8132800360eea000d836f800361012000d84c4800361a36000d806c8003604ce000d81358003604de000d841e8003604e6000d8527800360552000d80068012e097e004b82798012e0c7a004b814a8012e0a960bc28006c09bc001b02730006c210c001b06ff0006c09d4001b02710006c09b4001b02690006c0034009700410025c012c00f70b53003dc0a6c0acd004b80208012e107a004b836c8012e04f2004b813e8012e0096007b856482562001b026f0006c09cc001b02750006c09c4001b026d0006c09a4001b02650006c11d4001b004b02cc4002e0006000b86af83552000306df0000c1b840003000b0000c0004001b07790006c1dec001b07530006c2ecc001b08990006c27bc001b07850006c09ac001b02670006c098c001b03630006c11ac001b04750006c1cbc001b0d450006c1b6c142100018005800060dfe0001836f800061012000184c480006102e0001868d800060002000d81f68003608f6000d823c8003609a2000d825f800360d1e000d839780036087a000d8053821d2000301130000c1bfc000302750000c09c40003026d0000c09a4000302650000c01ec000300410000c0034000303d50000c0f3c0003072f0000c3474000302130000c0004013f043d004fc008c013f0045004fc17dc013f039f004fc12e4013f0467012f400360226000d837f8003604fa000d80068027e04d6009f81338027e01b2009f81b28027e0e5e0c588006c09f4001b02790006c0104001b06ff0006c09d4001b02710006c09b4001b02690006c012c001b046b0006c288c001b072f0006c1cb4001b007d0006c019c001b080b0006c0bf4001b03530006c00340fcd000b82408002e0016009f81318027e1312009f81338027e1132026a8042c000c010b06df0042c08ec010b0c8d0042c04e4010b06e30042c0214013f06dd004fc2edc013f0be3004fc2ea4013f06ef004fc1da4013f0111004fc2ebc013f06f5004fc25dc013f0995004fc0534013f06c7004fc09e4013f0009013e40216005e00858371802160272008583ba8021600060085836f802160dc20085811d80216191a0085863c8021600160085837f80216010a009f83bc8027e0d76009f83bd8027e0ea6009f83928027e12ee009f844c8027e13de009f813c8027e04d6009f81338027e1a5a009f81318027e009e009f80508027e1296009f82718027e0e5e009f804f8030606c600c183638030605c200c1819780306067600c1809880306029200c1825b80306094a00c1815d825d2013f072f004fc013c013f0ab7004fc295c013f0099004fc2004013f00a703fe40216005e0085863c8021600160085809c802160dbe0085840480216102e00858089802161a360085803d8021608f20085826880216097e008583478021610ea008581108021600120085810a80216012e00858057802160c2a0085830481f9a00f70113003dc09d400f70271003dc09b400f70269003dc099400f705d5003dc14f400f7007b0042c0f54010b03cf0042c1cbc010b003b0042c027c010b026b0042c099c010b02630042c0d94010b05850042c1714010b05c70042c159c010b02030042c02140183027f0060c2adc018307f10060c0264018308010060c029c0ff9008583df8021604ea008581388021604da008581348021604ca008581ea802160076008583978021607120085852480216043a00858042803060e8600c183a28158a013f0275004fc09c4013f026d004fc09a4013f026f004fc2114013f0843004fc2904013f0273004fc1f8c013f00a7004fc159c013f038d004fc031c0535007b813c801ee04fa007b8004801ee107a007a8004c08e4001306ff0004c09ac001302670004c0d94001303630004c0284001302210004c025c00130d230004c2f24001305ab0004c056400130009004fc056c1a31007b813e801ee04f2007b813a801ee04e2007b8136801ee04d2007b8025801ee1296007b8271801ee0e5e007b8396801ee00ce007b81a9801ee0142007b8439801ee0fce007b850d801ee016a06408033c1bfc00cf0ab30033c180400cf009f0033c02d40a09004b813a8012e04e2004b81368012e04d2004b814d8012e1a4202988005c09d4001702710005c09b4001702690005c0994001706df0005c1a54001704810005c15f4001705a30005c098c001702790005c1bf40017072d0005c099c0017026b0005c22640017083d0005c2024001708170005c1e34001706a50005c0a640017027d0005c013400170d170005c0284001702210005c025c00170d230005c08e40017007b02d54000e0476000386468000e0006000b80b88002e0016004b83e28012e0f96004b83e68012e131e004b83918012e0d92004b86a88012e106e004b84c58012e04d6004b80778012e01d6004b81338012e13de004b81318012e0f46004b82b38012e0d0e004b813c8012e0e36004b85e98012e0e3e004b86a48012e149a004b81288012e08ea004b84608012e101a004b83668012e0eca004b84b58012e19f2046a8005c000c00170c8d0005c002c009702b90025c0e240097027b0025c03bc009703af0025c34541a21) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xd81dd800360772000d83ba800360dbe000d8370800360272000d80178003618f2000d813c80036001a007b8025801ee048e007b8124801ee02be007b8427801ee1006007b8136801ee04d2007b8132801ee08c6007b8697801ee016a007b8571801ee1a62007b8027801ee0532007b825d80a6a009706fd0025c0ae4009703890025c0eec009706df0025c2024009708170025c346c009701130025c09f400970b1b0025c02d400970abf0025c00ec00970d270241400360dbe000d834a800360aae000d81328003604d2000d813680036109e000d840480036102e000d868d800360d4a000d834980036009a0d248000c000c000306df0000c08ec00030c8d0000c0214000300010006c2eb4001b) (ReplayFast.packedGroup 2 0xf70003003dc1b7c00f7023b003dc323400f70695003dc173400f70557003dc099400f70269003dc09b400f7084f003dc262400f70817003dc346c1a51000d81d7800360dfa000d82b58003604c6000d81338003604d6000d81db800360972000d812f800360572000d81c48003603da))))
def a10 : List (Nat × Nat) := [(0,0x1ac01e00af048021010002e), (1,0xfe07802bc12002e), (4,0xcb80ac05402000fa07903880c0030011), (5,0x1970aaa0ff07803901c20af04c0240108071), (6,0x1ac4aaa0ff078038015e0990480210100071), (37,0x1ac4aaa0ff078039015e09e048021010007d0388184030011), (51,0x6b032e82000fa07903881840bc030014808002200e), (61,0x6b107802bc13c098048021005c010)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x83f0006c09ac04cd000b80008002e02e2000b80018002e0dbe000b83708002e0476000b86468002e001a000b85d68002e00be000b8005801ee109e007b83bc801ee0ef6007b83a9801ee1766007b8136801ee04d2007b8132801ee008a007b8133801ee04d6007b844c801ee0572007b81db801ee0772007b803d803060ba200c181c480306097200c1812f8030608c600c184f9803061a6a00c182cd803060e3600c1840380306130200c1841780306191605948022c098c008b05a90022c0d8c008b04810022c28cc008b04750022c11ac008b04e10022c0144008b02130022c27cc008b043d0022c008c008b00450060c17dc0183039f0060c12e401830467012f4002e0dbe000b802f8002e1312000b840b8002e001600c1868d80306176e00c182cd80306071202b8802fc05c400bf0be3002fc2ea400bf0111002fc265400bf059b002fc0e2400bf02b904bb400360002000d80b8800360006000d811d80036191a000d80068017e00be00c183bc803060ef600c183a98030612ce00c184f78030601e600c1813e80306071200c1815c825da00bf0775002fc05c400bf06df002fc202400bf0989002fc205c00bf0d1b002fc166c00bf0659002fc309c00bf057d002fc221c00bf0d1f002fc053400bf06ff002fc251c00bf0b4b002fc09ac00bf035f002fc099c00bf035d002fc098c00bf00d9002fc017c01830aa102ce400360002000d8001800360476000d86468003618f2000d8006803060ef200c183bd8030613de00c180788030604f200c181c480306057209768006c0004001b01710006c1b8c001b0c610006c000c001b0c790006c00bc001b01390006c1dd4001b06df0006c08ec001b0c8d0006c205c001b0d1b0006c166c001b06590006c309c001b057d0006c221c001b0d1f0006c251c001b0b4b0006c09ac001b035f0006c1634001b02670006c1fa4001b02630006c1674001b04e30006c252c001b0ce702344000600060001837080006047600018646800060002000d842b80036131e000d83a7800361332000d8136800360f0a000d81348003604ca000d8006803060dba00c185d680306173e00c185ce80306133600c1804280306013e00c1841f80306076e00c181dc803060ad600c182e8803060b2a00c1825c8030604c600c186458030608c6025e804fc09ac013f08bd01af402160e3a008583768228a001b08570006c09b4001b02690006c0994001b098f0006c1b7c001b074f0006c1e34001b0d470006c0154001b06ff0006c1f34001b07cb0006c1f14001b09ef0006c0034010b004b0042c099c010b026b0042c20fc010b09af0042c0ae4010b056b0042c1744010b07a10042c0e24010b02990042c09f4010b009703124012e0dfe004b83c68012e04c6004b81b18012e08ea004b82b38012e17de004b813e8012e0472004b82b48012e012e004b828b8012e0e8e06248006c1f2c001b07cd0006c27bc001b08570006c09b4001b02690006c0994001b098f0006c1b7c001b074f0006c1e34001b0d470006c0154001b06ff0006c1ad4001b01390006c1b8c001b0c790006c31c4001b0a770006c34ec001b01410006c0b6c001b000d0025c044c009700470025c20fc0097092f0025c0ae4009703bb0025c15ac009705950025c0e24009707990025c0a6400970a0d0025c2fbc009700b502174011e04d6004783298011e04ce004781318011e06c6004781b28011e0cfe004782358011e136a004780028011e0e5a057a8006c1abc171900018001800060dbe0001837080006047600018646800060002000d81db800360772000d82b5800360972000d81318003604be000d81338003604d6000d80068011e0dba0047837b8011e175a004781698011e05aa004780b68011e02d2004780238012e00f6004b837f8012e009600858427802161766008581368021604d20085813280216053200858231802160ba200858028802160e5e0085868680216014e043c8025c1bfc009702b90025c0e240097056b0025c0eec009706df0025c2024009709890025c205c00970d1b0025c044c009702790025c09f400970b1b0025c032c009706070025c0d540097022105d54011e0dbe0047837b8011e0dc20047836e8011e05aa004780b48011e04c6004781338011e04d60047815c8011e0712004785258011e17c6004785d48011e1832004784098011e16e6004780888011e04f2004786868011e10de004783638011e132a004780658011e04da0047813e8011e0c0e0047813480a62001b023b0006c0004001b056b0006c098c001b02670006c09ac001b03b70006c12e4001b02b90006c07b4001b03bb0006c0ee4001b00030006c1b7c001b06e10006c3234001b03af0006c1bf4001b000d0023c012c008f013f0023c011c010b0085004fc027c018302470060c09240183084f0060c1de40183077b0060c1d4c018308ff0060c200c0183026d0060c0b2401830a4f0060c1e84018302690060c235401830d650060c0994018302990060c24e4018303350060c1744018300b503194027e008e009f837e8027e0572009f81c48027e0776009f836f8027e1012009f84c48027e1a36009f80898027e04f2009f813e8027e1636009f805a8027e157e009f80a08027e0082009f801f8027e0d32009f8435824aa010b004b0042c3234010b023b0042c000c010b00010042c0034010b0d5f02e64012e191a004b811d8012e0006004b80008012e001a004b81d78012e0ad6004b81318012e04ce004b81358012e076e004b825c8012e04be004b815c8012e0712004b80f68012e0776004b81dc8012e00f6004b802580216048e008581248021602be00858427802160ef2008583bd802161766008584018021604da008581348021604ca0085814c8021608c6008582e8802160e5e00858699802161a6e0c5c8025c1bf4009702b90025c0e24009703bb0025c1b7c009708090025c2624009708170025c346c009702790025c044c0097027d0025c012c010b00750042c2c6c010b00410042c02d41391) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xd80a6800361836000d8633800360ff2000d850b800360106000d8456800361712000d814b80036188e03788005c00ec001702750005c09c40017026d0005c0a74001702630005c0d6c0017026b0005c20f4001701390005c327c001706170005c17f4001707e70005c0a04001703790005c15cc0017061d0005c11a4001707f90005c195406c90003837e8000e04de000381398000e00a20003843f8000e00fa000380538000e13e2000381808000e06060003839d8000e013207e68000c32340003023b0000c000c000306e10000c1b7c000300010005c05c40017000b0006c1f14001b098f0006c1d3c001b07850006c1434001b050f0006c166c001b03890006c159c001b02b90006c098c001b) (ReplayFast.packedGroup 2 0xbf0263002fc1b8c00bf0c0d002fc2e1400bf09d7002fc11a400bf09b5047a4003604f6000d80008003604ea000d81388003604da000d814e8003604c6000d82408003606b6000d813580036107a000d809c800361296000d801d8003604de000d813980036108a000d850a800360dc6000d861980036191a000d813e800360016))))
def a11 : List (Nat × Nat) := [(0,0x7802bc12002e), (1,0x1ac0cba55407f02000e206e03080a4040011), (5,0x35802b813208404001fc0f207103701840bc030017007c02200e), (6,0x1dacd600fe07c03c01c00be0548264120084040018405c00e), (34,0xbf055507803301900a804f0260120071), (35,0x32e15541f80f806e03301900ac054027813809004602000c20500180080030011), (37,0xd5e5f82aa83fc1c80e006a02f815009804001c40c2011), (47,0xbf00fd07c835017c09904001840bc05001800a0040011), (66,0xe105d027813a085), (79,0x32e04001fe0ee06f02e816c09e04e026012003e)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2710075c09b401d7029d0075c20f401d708430075c211401d701390075c30ac01d706fd0075c327c01d70a850075c2a0c01d701e90075c074c01d708f50075c0c3c01d703110075c01ec01d7063701bc4031e04c600c782408031e04ea00c781388031e04d600c7841e8031e108600c784228031e027200c786158031e0dfa00c783718031e186600c781378031e04e600c781548031e073200c781b18031e00a200c780018031e028200c782718031e0cee00c784948031e127600c783d58031e0ede00c7838e8031e047a00c7814b8031e0a9e00c78063803ae065200eb8520803ae048600eb8072803ae015e00eb80a1803ae10da00eb82c8803ae0ce60c628063c08f4018f08410063c1f44018f083d0063c1b8c018f09b70063c1774018f0a550063c04bc018f067b0063c15dc018f02b50063c0d94018f01310063c080c083d000b80128002e029e000b80008002e04ea000b81388002e04da000b814e8002e04c6000b82408002e06b6000b81358002e04de000b81398002e108a000b850a8002e107a000b84218002e0272000b86158002e0afe000b81d18002e1866000b86468002e04f6000b80058031e018e00eb80a3803ae177e00eb813c803ae01d600ed80a6803b6183600ed8356803b6116600ed811f803b6074200ed8387803b6018200ed81d5803b606f200ed840c803b609e200ed8599803b601c600ed84a2803b60f1204688075c09d401d702710075c09b401d7029d0075c098c01d704810075c0d6c01d7026b0075c20f401d708430075c211401d701390075c30ac01d706fd0075c15fc01d703a30075c03ac01db046b0076c1fcc01db0b630076c1eac01db076f0076c2d5401db03790076c1c3c01db04f10076c1a0401db0677064f403ae027200eb8615803ae007600eb8670803ae15a200eb83c4811a2018f027b0063c09d4018f02710063c09b4018f029d0063c098c018f04810063c0d6c018f026b0063c09bc018f02730063c2114018f0a150063c20f4018f01390063c30ac018f06fd0063c0d8c018f00510063c000c018f01410063c138c018f06770063c1994018f09290063c24ec018f071d0063c2fd4018f0b430063c09e4018f02970063c0de4018f03650063c04d409bd000b813d8002e004a000b80a78002e0002000b81ad8002e04d6000b84208002e04ea000b81388002e04da000b814e8002e04c6000b82408002e0fa2000b81378002e04e6000b84228002e142a000b841e8002e1086000b86468002e0272000b86158002e0dfa000b86198002e04fa000b80368002e06c6000b80058031e029a00c7860d8031e018600c7803d8031e017a00c781bc8031e0daa00c785788031e119200c782348031e0cee00c780718285a0187027d0061c09ec01870c330061c09e4018702e70061c2a6c0187085b0061c038c018707890234402f6047e00bd8371802f600f600bd8176802f60a7600bd85b3802f601ea0332803dc08fc00f706e3003dc314400f70331003dc20b400f704b7003dc1c3c00f700ff045f4002e04fa000b813d8002e04ea000b81388002e04da000b814e8002e04c6000b82408002e06b6000b81358002e107a000b809c8002e0016007b85eb801ee08d6007b83f9801ee15e2007b85b1801ee0cee007b81bc801ee193e08c88036c09f400db027b0036c053c00db026d0036c014400db0ca90036c0c6400db088d01bc400960002002581ad8009604d6002584208009604ea002581388009604da0025814e8009604c600258240800960fa2002581378009604e60025842280096142a0025841e80096027200258615800960dc60025861980096191a002584a5800960076002580018009606c60025803d8009607120025803680096017a002580a68009618360025835680096047e00258354800960742002583fc800960e1e00258521800960106002580608009606f2002582ed8009609de0025814b80096004a00c3828080a0a018303630060c08fc018305bb0060c0cc4018305430060c1014096d00bd81c4802f604c600bd8240802f6027200bd8615802f6007600bd809f802f60dfa00bd8371802f6150600bd847a802f606ca00bd8356802f60d5200bd8398802f60ff200bd8563802f600fa0a428036c01ec00db03890036c000400db02750036c09c400db026d0036c0a7400db0c8d0036c0d6c00db026b0036c30cc00db01390036c30ac00db02630036c120400db083d0036c252c00db003b0036c000c00db03630036c04fc00db08410036c1f4400db026f0036c09cc00db08450036c285400db06e30036c0aa400db03990036c030400db014d0036c306c00db0c670036c20ac00db07310036c1fe400db02e70036c290c00db016f0036c020c00db00c30036c0de400db0b890036c297c00db04ef0036c2b0c00db09d10036c007c00db00250036c01b4017b00bd0063c0d14018f075f015a4030e047e00c383718030e0f2a00c386288030e0c4e00c384168030e0b5a02ca8060c0e2401830c330060c04e401830c2b0060c098c018304810060c00ec018300030060c04fc018306fd0060c1b8c01830a830060c23d401830c670060c1cc4018307f90060c2b1c0183007d0521401ee0002007b813a801ee04e2007b8136801ee053a007b8646801ee06b6007b8135801ee1866007b809c801ee1856007b8131801ee0902007b841e801ee1296007b801d801ee0006007b81b1801ee1082007b83e8801ee04de007b8139801ee108a007b850a801ee0dc6007b813d801ee001a007b803d80306029a00c1860d80306170a00c183568030604f200c18354803060ff200c185bc803060f1200c1814b80306010600c186238030617120378803dc09d400f70271003dc09b400f7029d003dc098c00f70481003dc04e400f70c2b003dc00ec00f7013f003dc0d6c00f7026b003dc20f400f70843003dc211400f706fd003dc15fc00f703a3003dc327c00f7005f003dc09e400f702af003dc148400f70297003dc0de400f7093d003dc11a400f70ac7003dc01f40f11) (ReplayFast.packedGroup 3 0x10075c0d6c01d702750075c09c401d7026d0075c0a7401d700250075c053c01d7000b0075c031c01d7026b0075c09bc01d702730075c149c01d703890075c098c01d704810075c211401d70a150075c20f401d708430075c04e401d70c2b0075c30cc01d702a90075c0e6401d700eb0076c290401db02e70076c039401db00d50076c164401db0a850076c2a2401db01410076c138c01db06770076c07ac01db0b510076c216c01db02390076c2fc401db033f00f0403ae04ea00eb8138803ae04da00eb814e803ae04c600eb8240803ae027200eb8615803ae01d600ed80a0803b609c600ed8578819da01d701470075c0d6c01d7026b0075c09bc01d702730075c149c01d703890075c09d401d7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5786158015e0dfa005781548015e0732005780b78015e00f60057805e8015e06f20057836a8015e0d96005785ac8015e0f020057814b8015e0a6a005782348015e0cee0057810d8015e1432005780408015e01c6005780438015e0112005780648015e140e005784e88015e0b96005785018015e072a0057802b80166046e00588075c323401d7) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x5781398015e0a4e005781c48015e029e0057813a8015e04e2005781368015e053a005781318015e09020057841e8015e1086005784228015e1082005786468015e0272) (ReplayFast.packedGroup 0 0x5780008015e06b6005781358015e04de))))))
def a12 : List (Nat × Nat) := [(5,0x3b59ac0aa80fe07803901c0099048021010002e), (18,0x35815501fc0f0072038017c099048021010002e), (43,0x76a35815501fc0fd078039017e0b005682a413209004202000bc02e), (54,0x76b32f15501fc0f805f82b810007103701900bc05402800b8052011), (61,0xfd072035016e0b005682a4132084), (94,0x7f03f41c80d405f82c015c0ad0548278132084), (96,0xbf00f9072033416e0b00568264108028), (97,0x76b32e97401fc0fc07c03c01c00b004c8210100064030817807c011), (99,0x76a35818d4bf055407f03e01e00e407002a013209004202000e203e), (117,0x6b02aa03f81f00f00720380132090042020006002e)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7181bd801c606da00718512801c6048200718185801c60c360071809b801c6104e0071808b801c600e200c7804a8031e02d202dc8051c31ac014700250051c002c014702b90051c0e240147027d0051c09ec01470c8d0051c04e401470c2b0051c1bf4014706e30051c00040147035b0051c09ac01470c330051c0dbc014702650051c0164014701410051c00ec014704e30051c155401470c670051c06e4014702630051c2f640147023d0051c0b8c014700970051c2f2c0147029d0051c19ec01470bf30051c02bc014700cb0051c09b40147070f0051c0dec014705ef0051c10040147089f0051c1e74014705650051c0d6401470101012d401660572005981c48016604fa0059809c8016618560059813d801660e6a0059837e8016606b6005981358016600ae0059813680166053a005981318016606c6005984a5801661796005983978016615e60059807280166152e005981b2801660bfa00598234801660ff2005985f980de200af0855002bc2204164100258005800960572002581c48009604fa0025813d80096191a0025809c8009618560025837e800960002002581ad8009604d600258619800960902002583e48009604c60025814e8009604da0025842a800961102002580128015e00ae005980a68016600b200a380a78028e156200a385c88028e028200a3806f8028e01c600a380728028e014600c7842d8031e17fa00c785fb8031e16b200c785ff8031e02fa00c781768031e009200c785538031e0bfe036a8051c05040147014f0051c1204014702630051c0a740147026d0051c2204014707c90051c1cd40147036f0051c0994014701770051c1554014704a30051c2d8c014706cb0051c122c014702bd0051c05fc01470205019240166027200598615801660016005980128016600ae005980a6801660002005982408016604c60059814e8016604da00598440801660f920059815c8016607120059813e8016604f60059839a80166191a0059837e801660dc6005981ad8016604d6005986198016606de005981328016618ce005980a08016612660059867880166155a005985528016600c6005981bd80166016a005980bf801660d7e00598623801660482005983728016602fa005982858016605ce0059802480166096e00598182801660bfe005983028016602c2005980c08016602520059807c8182a00af0147002bc000400af0481002bc098c00af029d002bc09b400af0881002bc215400af07c9002bc0ae400af0389002bc09f400af027b002bc1b8c00af035b002bc09ac00af0c33002bc0dbc00af0265002bc323400af0af5002bc2c8400af00e5002bc02c400af00d5002bc050400af0b91002bc053c00af0c67002bc224c00af08e1002bc05e400af0555002bc2bbc00af0063002bc062c00af0bff00bf400960002002582408009604c60025814e8009604da002584408009610aa002583e48009600160025815c8009607120025813e8009604f60025809c800961856002583718009606de0025813280096191a002580bd80096012e002580128015e029a005780268015e02fa005783568015e00ae005980a7801661562005985c88016602820059806f8016601ce00598355801660802005985fb801661106005980bb801661632005985b1801660d960059815e8016602fe0059810280c9200af0001002bc05ec00af0c8d002bc04e400af0c2b002bc009400af004d002bc05f400af014d002bc0ae400af0389002bc09f400af0097002bc120400af0263002bc0a7400af026d002bc227c00af0881002bc1f2400af027b002bc1cd400af06fd002bc1b8c00af035b002bc09ac00af0c33002bc0dbc00af0265002bc31ac00af0c67002bc05e400af0141002bc248c00af0731002bc250400af0cdf002bc018c00af0065002bc2a9400af017f002bc0dec00af0081002bc020c00af00b5002bc032400af0a25002bc128400af0401002bc0c2c00af0883002bc04dc00af0afb002bc15d400af0827002bc05a40bc1002580008009602f6002582408009604c60025814e8009604da002584408009610aa002583e4800960572002581c48009604fa0025813d80096191a0025837e800960dc6002581ad8009604d6002586198009606de00258132800961a960025857a800961642002580a78009601ca002580a08009618d6002586338009602f2002582aa8009605c6002582fe8009617e6037a8005c3234001701390005c30ac001706fd0005c15fc001700010005c0d6c0017026b0005c30cc0017026f0005c09cc001702750005c2104001708450005c20f4001702710005c28540017026d0005c0a74001702630005c1204001704670005c1f440017025f0005c00940017014f0005c002c00af0389002bc015c00b300590051c051c014700890051c11a4014706770051c021c0147014d0051c306c014706ad0051c22cc0147023f0051c0e840147070f0051c0304014704ed0051c0de4014708190051c291401470b330051c1dbc08d50089841e80226108200898371802260e620089811e802261372008982da802260e1e008985a78022616a202ec8043c2104010f04810043c1f44010f04690043c19dc010f0b830043c01f41431005981318016609020059813a8016604e20059813580166107a0059809c8016618560059837e8016604de005981b1801660006005980a08016609c60059833b801660cca00598494801660f56005983b7801660e3a005983408016617ea005985a180166052e005981438016606ca0059809a8016601460059810c8121a00af000b002bc0e2400af0025002bc053c00af0001002bc0d6c00af026b002bc210400af0275002bc09c400af026d002bc0a7400af0263002bc120400af07d1002bc09bc00af0273002bc211400af0a15002bc323400af0139002bc30ac00af06fd002bc031c00af00eb002bc053400af0c1b002bc015c00b302e7002cc216c00b30781002cc11a400b30677002cc1fcc00b30a19002cc297c00b3064b002cc223406f1) (ReplayFast.packedGroup 3 0x2630075c0d8c01d704e30075c0c6401d70b6301bc4031e057200c781c48031e04fa00c7842a8031e110200c7857a8031e01ca0b908051c0ae4014703890051c09f40147027b0051c1cd4014706fd0051c015c0147026d0051c0a74014703630051c2f2c014700e50051c02d40147064f0187401c6004a00718005801c60572007181c4801c604fa0071809c801c618560071813d801c60e6a00718646801c60dfa00718371801c60002007181ad801c604d600718619801c606de00718635801c60146007180a6801c600a200718227801c618ce007181b1801c60532007180dc801c60282007183fc801c6053a00718397801c609b600718136801c6010600718064801c6113e00718678801c61612))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x718000801c606b600718135801c61866007181b7801c6191a007180388028e029e00a38051803ae029a00eb8028803ae089e00eb81b1803ae053200eb8356803ae053a00eb8136803ae155a00eb80a0803ae0cee00eb85fb81aaa014702b90051c0e240147027b0051c1cd4014706fd0051c028c01d701410075c031c01d7026d0075c0a7401d7) (ReplayFast.packedGroup 1 0x1c6004a00718005801c60572007181c4801c604fa0071813d801c6027200718615801c60dc6))))
def a13 : List (Nat × Nat) := [(5,0x1ac0aa80fe07803901c0099048021010002e), (18,0x2aa03f81f00f00720380132090042020005c010), (43,0x1ac4cbe0790388184060020), (44,0xd6255407f03e01c00d405f02b815009904202000e206e01800b8040011), (56,0x55407f03e01e00e40700350150099048021010002e), (67,0x3811ac0cba5d02aa027012008003081780a0030), (68,0x6b032e95f8aa80fe07c839017e0ae0548274132084), (99,0xd6265f07f03e01a808003881b807c030)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xed8234803b6181a0bf4806ec19e401bb007d06474030e06c600c381b28030e159e00c38053827a2016f0735005bc0eec016f02b9005bc3234016f06fd005bc0004016f036f005bc0994016f0481005bc05ec016f0263005bc0a74016f026d005bc2154016f0881005bc2c9c016f00e5005bc02d4016f0071005bc028c016f014f005bc2344016f0a61005bc05fc016f06c101bd4028e028200a383718028e18d600a382aa8028e0e3a00a386068028e0d5200a385fd80b8a00e304810038c098c00e3029d0038c09b400e309d70038c2af4031500258005800960572002581c48009604f60025809c80096185600258371800960002002581ad8009604d60025861980096191a0025813e80096004a007180388028e028e00a38051802de029a00b78027802de016e00c384258030e0e1200c383888030e1a1200c381368030e13ea00c3814e8030e0fa200c3860d8030e047e00c382308030e026200c380618037609c600dd8591819da018707030061c1bf401870aab0061c01f4018700b50061c0c4c018701350061c2084018708f70061c2b54018701650061c17fc14b100b78646802de004a00b78051802de009e00b780a6802de00e200b78005802de057200b781c4802de04fa00b7809c802de185600b7813d802de0e6a00b78371802de000200b781ad802de04d600b781b7802de016e00c380a08030e007600c3801f8030e18ce00c380a78030e01d600c3814e8030e04da00c3842a8030e110200c385c88030e01ba00c380768030e053600c380d38030e037600c385ac8030a01db029d0076c09b401db089f0076c1b8c01db0c670076c053c01db023f0076c1e0401db0bfd0076c02f401db007b0076c1b2c01db037b0076c0db401db02110076c02ec01db05f90076c081401db01450076c0d3c01db02cd0076c03d404b500eb809c803ae04c600eb860d803ae08d600eb8234803ae14d600eb83b781a2a016f0c8d005bc0094016f00a3005bc013c016f014d005bc01c4016f000b005bc0ae4016f0389005bc09f4016f0139005bc30ac016f027b005bc1cd4016f06fd005bc1b8c016f0001005bc0d6c016f026b005bc02dc01d7026d0075c2ac401d70a990075c053c01d700810075c020c01d700e30075c319c01d706d50075c03ac01db02630076c306c01db07f90076c2cbc01db023f0076c20ac01db036d0076c0b9c01db0c470076c2d9c01db053b0076c03d4066500eb8371803ae04da00eb8558803ae029e00eb8633803ae0e6200eb836a803ae027200eb8615803ae057200eb81c4803ae04f600eb839a803ae06b600eb8135803ae186600eb81b7803ae01d600ed814d803b6034e00ed80dd803b6165e00ed8678803b606da00ed81bd803b60d7e00ed8120803b60dca00ed8285803b605ce00ed825b803b60c0a00ed80b6803b6025200ed818e803b60a8600ed80b480d2a01d706e30075c2ac401d7014f0075c319c01d706d50075c04e401d70c2b0075c0ae401d703890075c09ec01d707350075c0d6c01d7026b0075c30cc01d7023f0075c20ac01d702e70075c01ec01d7037b0075c33c401d700610075c06f401d70b670075c14ec01d700f50199402de014600b780a6802de00e200b78012802de001600b7815c802de071200b7813e802de027200b78615802de04f600b7839a802de191a00b7837e802de000200b781ad802de04d600b78619802de053a00b7805b803ae04c600eb860d803ae029e00eb8075803b601c600ed8657803b60ff200ed8234803b617ee07808075c0ae401d703890075c0d6c01d7026b0075c309401d708c90075c09e401d7007b01bc4028e004a00a3809c8028e185600a380058028e057200a381c48028e04f600a3839a8028e191a00a3837e8028e0dc600a380008028e06b600a381358028e186600a38051803ae109600eb8381803ae0e1a00eb8385803ae138200eb8136803ae016a00eb814e803ae195e00eb8131803ae0ff200eb8234803ae104200eb8435803ae01f604d68051c01c4014700250051c04e401470c2b0051c002c014702b90051c0e240147027b0051c1cd4014700010051c0d6c0147026b0051c3234014700a30075c09b401d7029d0075c098c01d700eb0076c00ec01db003f0076c138c01db06770076c252c01db0a6b0076c1dbc01db0b590076c1a2c01db014f0076c2e8c06c900eb814e803ae04c600eb815c803ae071200eb813e803ae027200eb8615803ae04f600eb839a803ae08b600eb8646803ae0dfa00eb81ad803ae04d600eb8619803ae016e00eb80a7803ae01d600ed8647803b6157e00ed8234803b604f200ed8670803b616b2046a8075c038c01d700b50075c0c3c01d7080f0075c0c0401d702350317402e6027200b9836a802e60ff200b9826d802e6010600b9803e829c2016f029d005bc098c016f0147005bc0ae4016f0389005bc09f4016f0139005bc30ac016f027b005bc1cd4016f0c8d005bc1bf4016f06e3005bc0d6c016f026b005bc30cc016f094b005bc2bcc016f08f5005bc0d94016f0c67005bc20ac016f07f9005bc0b9c016f04db005bc01ec016f00e3005bc17f406f100a380a38028e057200a381c48028e04fa00a3813d8028e0e6a00a381dd8028e0dc600a3809c8028e000200a381ad8028e04d600a386198028e06de00a381328028e191a00a3857a8028e00ae00a380638028e01ca00a380588028e01aa00a380a08028e007600a380a78028e18ce00a384a58028e112600a384708028e0d6200a382aa8028e15de00a3813c8028e17fe00a380de8028e00b600a3818e8028e017200a3805b8028e110600a384578028e055600a382c18028e0eba03468038c009400e3000b0038c0ae400e303890038c09f400e301390038c30ac00e3027b0038c1cd400e306e30038c000400e3035b0038c09ac00e30c330038c323400e300710051c212c014707090051c1c4401470a310051c09b4014709f50051c1ecc014701410051c1cc40147029d0051c1f44014700510051c185c014701ad0051c098c152d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x3f007ac028c01eb014f007ac03cc01eb0263007ac138c01eb0677007ac03b401eb0663007ac0d9401eb0cb3013c403ce077600f3815c803ce06de00f3814e803ce04da00f3842a803ce01e200f38072803ce164e00f3856d803ce053200f380768071201e3029d0078c09b401e308810078c215401e3014f0078c234401e30a610078c0db401e306c101bd403be077600ef815c803be027200ef8615803be0dfa00ef81b7803be01de00f1814e803c604da00f1842a803c6110200f1844f803c60fa200f1860b803c6164e00f184f2803c6053200f180e5803c6181a0b288077c04e401df0c2b0077c1bf401df02630077c0d8c01df00c30077c03b401df0acb0077c01f4191d00ed809c803b60ff2) (ReplayFast.packedGroup 2 0xf58240803d604c600f5814e803d604da00f5842a803d606de00f58071803d6016a00f58078803d613ca00f5856d803d6031600f5847082e12016f0025005bc04e4016f0c2b005bc002c016f02b9005bc0e24016f027b005bc1cd4016f0c8d005bc1bf4016f0001005bc0d6c016f026b005bc30cc016f036f005bc0994016f00b7007ac03bc01eb))))
def a14 : List (Nat × Nat) := [(18,0x15501fc0f807803901c0099048021010002e), (56,0x35885801f20ae04802000c205e02800b8040010), (81,0xba40f907803901c00d405f02b815009904802100c2021), (91,0x55407f03c01c80e006a02a0132090042020006002e), (92,0x6b12e803e014209904001840bc05001f00c0040011), (97,0x1ac4bf055405602a01000710370140040011), (110,0x6b12aa038010006102f0140060029010007402200e), (117,0xbf00d4054826412008403880c403c01c), (118,0x17401f20e4070035015a0a804c824010801c), (119,0x1ac4aa80f907203801a80ae054026412008404001c40dc05e01800b8040011), (120,0x6b12fc85f81c80bf05702000fe02e), (121,0x1ac4bf20f907203801a80bf05702a013209004202000fe07102800c005c01c), (122,0xd6216107c83901700ae04802000fe07101800b8050010)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x91821880246096e009182a1802460c0a0091826c8024602da009181b0802460af204ea8029c0a7400a7026d0029c212c00a706ad0029c08fc00a7089d0029c0e8400a7037b0029c1c3c00a700610029c014c012304ed0048c0db40123031d0048c043c012300cd0142401ae053a006b8136801ae1096006b844f801ae00a2006b80a6801ae0272006b8615801ae0e6a006b815c801ae0712006b837e801ae0dc6006b81b7801ae089e006b814c801ae0d5a006b8076801ae191e006b8040801ae01c6006b8078801ae1296006b85c2801ae19e2006b8575801ae04f2006b81bd801ae06da006b803c801ae0482006b8512801ae0872006b8209801ae000e006b80b6801ae0c0a0282800ec0534003b0139000ec30ac003b0735000ec3234003b06fd000ec0004003b036f000ec0994003b0481000ec1f24003b0263000ec0a74003b026d000ec227c003b00b7000ec0504003b0c77000ec062c003b00a3000ec03ec003b014f000ec03c4003b00db000ec037c003b00e1000ec038c003b00e5000ec01ac003b023d000ec2c94003b05b5000ec05f4003b070f000ec0604003b0049000ec2d44003b0859000ec0c14003b0179000ec04ec003b06f3000ec1d34003b0091000ec2504003b030d000ec0c6c003b08af000ec1c1c003b0963000ec1d64003b001d015a401ae029e006b80a0801ae0902006b8131801ae053a006b8136801ae0f92006b839a801ae06de006b8132801ae02ee006b82aa801ae0946006b85b1801ae0ede006b8365801ae16aa006b815e801ae02fe006b80c0801ae040a006b8035803fe064a0882807dc050401f706e3007dc224c01f706a9007dc1c740aa900a380008028e029a00a380a08028e18ee00a380c58028e090200a381318028e053a00a381368028e0f9200a3809c8028e185600a381b78028e04ca00a386468028e014600fb80bd803ee029e00fb8021803ee009a00fb80be803ee17f600fb80bb803ee0aaa00fb85b1803ee0d9600fb815e803ee162a017e805bc1204016f0263005bc0a74016f026d005bc0534016f0139005bc30ac016f0735005bc1bf4016f06e3005bc0dbc016f0265005bc01c4016f0081005bc038c016f00b5005bc034c016f00f1005bc2e14016f018b005bc02dc01f700fb007fc05f401ff00bf007fc05dc01ff0923007fc1c740d5100fb809c803ee185600fb839a803ee0dc600fb8356803ee113a00fb8354803ee057a00fb8678824ca017f0223005fc01e4017f0735005fc1bf4017f0049005fc0c14017f04a7005fc0ac4017f00cd005fc082c017f08af005fc1034017f00910413402de0dc600b780a6802de090200b78131802de027200b78615802de0dfa00b7839a802de00e200b78071802de01e200b785c2802de031600b7805a802de010200b7815c802de053a00b78136802de10aa00b78145802de113e00b783e4802de077600b780bd802de18d600b78021802de009a00b78250802de02f200b7820a802de02fa00b7804d802de19e200b78575802de030600b785fd802de050a00b781bd802de02fe00b780bb802de07fe00b78512802de00f200b7809a810e200b70025002dc002c00b702b9002dc0e2400b7027b002dc0eec00b70139002dc30ac00b706e3002dc15fc00b70001002dc0d6c00b7026b002dc323400b7005b005bc212c016f0703005bc1c34016f070b005bc1c24016f0711005bc1f24016f0a2f005bc09b4016f091d005bc09e4016f029d005bc284c016f0263005bc02d4016f0467005bc1e24016f02b7005bc1fe4016f0821005bc21ac016f00fb026b4016e004a005b80058016e0572005b81c48016e04f6005b809c8016e1856005b80008016e06b6005b81358016e1866005b86468016e016e005b807f8016e0232005b80a08016e00b600bf8131802fe09c600bf833b802fe0ede00bf85aa802fe16a2070e802dc04e400b70c2b002dc03fc00b7003f002dc00ec00b70141002dc0a7400b7026d002dc02fc00b7005b0271402fe053a00bf8136802fe10aa00bf80b5802fe057200bf81c4802fe077600bf8449802fe0ede00bf85aa802fe01e200bf8437802fe06d600bf8072802fe16a200bf8483802fe13ca00bf80d3802fe0f360780802dc227c00b70881002dc215400b70141002dc04e400b70c2b002dc1cd400b702b9002dc0e2400b706fd002dc1b8c00b7057f002dc0dbc00b70265002dc155400b70463002dc08f400b70c0d002dc2c9400b7025f002dc16d400b70279002dc0a6c00b7086f002dc22dc00b700a1002dc2d3c00b700e5002dc02c400b700d5002dc06f400b70661002dc0e0400b7005b005fc1064017f0963005fc0c74017f00bf04574046602d60119815c8046607120119813d80466027201198615804660dfa011981ad8046604d6011981378046604e6011980808046604da0119814e8046604c60119808b80466016a01198089804660602011981818046604f2011983cd8046602ca011980b0804660e3e011981288046605be0119841d804660f4e011981228154a022f02b9008bc0e24022f027b008bc1cd4022f06e3008bc04e4022f0c8f008bc2724022f09f1008bc1fe4022f0469008bc0564022f015b008bc08f4022f0793008bc2074022f070f008bc03f409ad0113803e8044e016a011383ee8044e06020113809a8044e02ca011380508044e0ee203648080c1cd4020306fd0080c227c020307d10080c305c02030b2d0080c01f40203008f054f403fe028e00ff809c803fe185600ff839a803fe0dfa00ff8371803fe090200ff8131803fe053a00ff8136803fe01ea00ff8038803fe028200ff807f8040616c601018449804060d06010180788040610de010181b58040601ca010185a8804060606010180bb804060de604a2807fc120401ff0263007fc0a7401ff026d007fc220401ff0855007fc04e401ff0c2b007fc1cd401ff057f007fc0e8c01ff036f007fc099401ff0179007fc155401ff0c0d007fc062c01ff09e5007fc039401ff0aeb007fc148401ff017f007fc24f406f5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xa381578028e0f0600a380488028e03aa00a385b38028e0f1e00a3809080cea012300650533401ae009e006b80a6801ae0572006b81c4801ae04f6006b809c801ae1856006b837e801ae053a006b8136801ae00d6009180488028e029e00a380788028e157200a380718283a0123029d0048c09b40123084b0048c2204012302890048c0ae4012308550048c0a2c012301390048c30ac012303890048c09ec012307350048c0eec012306fd0048c1b8c0123036f0048c2e14012302790048c2ae4012308d30048c038c012300530048c0a6c0123094b0048c04fc01230cf10048c2bac0123037b0048c02440147093d01b64024606de0091814d80246034e009185b7802460d7e00918120802460a16) (ReplayFast.packedGroup 2 0xa381b18028e047e00a381d08028e116600a383568028e04c600a3809c8028e185600a3815c8028e071200a3813d8028e0e6a00a383718028e06b600a381358028e04de00a381398028e022e00a383878028e010200a380418028e01c600a380608028e09da00a3840c8028e178a00a385998028e04f200a383b78028e128a00a382358028e08d2))))
def a15 : List (Nat × Nat) := [(14,0x1ac4aa80f907803901c0099048021010007f03700c405c010), (41,0x1d58e5a5f90bf03e41c80b005702b415209904202000fe07d037017807e02e), (45,0x15501fc0f00720380132090042020006002e), (53,0xd625f92aa03f81f20e407002b813209004202000e206e01880b8040011), (72,0x55408f01fc06e02000f8074022004), (81,0x35897e0aa80fe07c83901c00d405802b815a09904202000dc05001700a0040011), (95,0xcbe17c0b8047010007f03e81c40dc06101880b404001d), (125,0x5d206a02f816009904802100c2021), (128,0x358997caa808404001fc0e206e03080c0040011), (137,0x2fc15502c20a904001f40e206e02800c0040011), (139,0x1ac4d5e5d00b003f81c80e006a02a413208404001840a0020)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc9000dc006c017700bb0066c053c019b00cd0070c288401c301db0070c1dbc01c302bf0070c30bc01c3028d0070c048c186d00bb809e802ee053a00bb8131802ee08ea00bb81ad802ee04d600bb81c4802ee138e00bb803f802ee00ea00bb8362802ee04de00bb8139802ee0f5e00bb84d0802ee143e00bb819e802ee04b600bb819d802ee02c200bb8289802ee09ce00bb8098802ee003e00bb8166802ee020a0378800dc3234003706fd000dc000400370275000dc09c40037026d000dc0a7400370263000dc11d40037035b000dc09ac0037027b000dc0e24003709c7000dc02d400370083000dc01fc00370081000dc07a400370217000dc018400370c1b000dc053400370c33000dc000c00370363000dc09bc00370273000dc211400370a15000dc21040037057f000dc11a40037006b000dc07f4003700cd000dc183400370643000dc076c003707e7000dc13540037001b005dc310411e5001786468005e00020017813a8005e04e2001781368005e053a001781ad8005e04d60017800e8005e0016001781318005e08ea001780308005e1836001780a68005e1866001780018005e06c6001781378005e04e6001784228005e142a001784208005e0fa20017841e8005e10860017837e8005e013a0017800b802ee138e00bb8557802ee144600bb81c4802ee153a027c800bc09b4002f029d000bc098c002f035b000bc09ac002f0c33000bc3234002f0083000bc038c002f0017005dc053c0177030f005dc0c44017700cd005dc0de4017700bb0070c233c01c303bd0070c09f412c100cd80a7803360f2a00cd836980336111a00cd84e2811aa002f007d000bc020c002f013d000bc08fc002f06c5000bc09b4002f029d000bc098c002f07d1000bc3234002f06fd000bc0d6c002f09a1000bc20ac002f02e7000bc02dc002f0297000bc14ec002f0c47000bc100c002f0333000bc0de4002f0283000bc04c4002f00170066c0194019b03c10189402de00c609c4804ec0004013b0275004ec09c4013b026d004ec0a74013b0263004ec11d4013b035b004ec09ac013b026f004ec09cc013b0845004ec2854013b0c8d004ec11a4013b009d005bc180c016f032703f3402761892009d8362802760002009d813a8027604e2009d813680276053a009d81318027608ea009d81ad8027604d6009d81378027604e6009d842280276142a009d841e802761086009d861980276191a009d80418027601c6009d805a8027600d6009d80a78027613ba009d81888027608d6009d83b7802760d96009d836980276185e009d814b8027606f2009d85318027604ae09688035c312400d7023f0035c22cc00d706ad0035c1b1400d7083d0035c30cc00d70c670035c20ac00d702d70035c0b9c00d7076f0035c30bc00d701510035c1dcc00d70c4b0035c30dc00d707e70035c19d400d701610035c059410c500618420801860fa2006184228018614a60061803e80186014e0d60800ec3234003b06fd000ec002c003b0001000ec0d6c003b026b000ec30cc003b026f000ec09cc003b036f000ec0994003b0175000ec0634003b0481000ec061c003b07c9000ec0624003b0735000ec098c003b054b000ec0a74003b026d000ec09c4003b0855000ec2204003b0275000ec0ae4003b001d0030c050400c304e50030c24a400c3093b0030c05fc00c302bd0030c081400c300610035c18c400d70cd90035c038c00d700e70035c162c00d7034d041340076191a001d80008007606b6001d8135800761866001d800580076003a006b80a6801ae0902006b8131801ae053a006b8136801ae04e2006b813a801ae0572006b844f801ae1102006b842a801ae02ea006b80c4801ae042e006b803a801ae030e006b82a5801ae031a006b839a801ae0f92006b81d8801ae0dfa006b82bf801ae06de006b8132801ae1562006b8552801ae029e006b803f801ae01c6006b805a801ae0192006b8212801ae045e006b80b1801ae0852006b8012801ae02f6006b8362801ae18ce006b802d801ae027a006b838e801ae1272006b8372801ae0bfa006b8575801ae05ce006b81bd801ae02fe006b84d5801ae0a9a006b8120801ae11c60544802dc0b5c00b70529002dc1eac00b70393002dc0bec00b70437002dc04dc00b70131002dc096c00b70107002dc1d5c059d0025837e8009608420025825080096013a0826800ec1204003b0263000ec0a74003b026d000ec09c4003b0275000ec2204003b0855000ec0624003b07c9000ec0dbc003b0265000ec2c84003b00c7000ec1394003b048d000ec053c003b07af00bb4002e0002000b81ad8002e04d6000b86198002e191a000b809c8002e0dc6000b86158002e0016001d815c800760712001d813d80076004a001d802d80076029a001d800e801ae009e006b8035802de028200b7801d802de007e00b78051802de016e00cd813680336053a00cd813180336183600cd80758033609c600cd8591819da016f0141005bc0dbc016f0265005bc212c016f00b70066c1ab4019b08b30066c08fc019b089d0066c2c94019b03a10066c1554019b086f0066c1dbc019b04ed0066c2064166500b780d3802de037600b7838e802de047a00b784a2802de16aa00b782f681ee20147014d0051c31dc014700510051c0dbc0147044f0051c2fd40349006b8646801ae00b6006b8000801ae06b6006b8135801ae1866006b8005801ae0572006b81c4801ae04f6006b8012801ae003a006b8028801ae029a006b809c801ae1856006b837e801ae0dc6006b80358028e04c600a3860d8028e06c600a383568028e047e00a381d08028e014600b78388802de145e00b7846d802de016e00cd84e1803360d5200cd808a8033616ca00cd83658153a016f0711005bc212c016f023f005bc1ab4016f02b9005bc0e24016f06fd005bc04e4016f026b005bc30cc016f0731005bc1fe4016f07f3005bc19d4016f0aed005bc2de4016f0165005bc0b1c016f00b5005bc0a5c016f0305005bc092c016f0ba1005bc05841035) (ReplayFast.packedGroup 3 0xcd81bd80336038e00cd812d803360df200cd808480336048200cd83728033611c600cd81738033613560544805dc0d8c0177029d005dc09b40177036f005dc0a64017701a5005dc2c7c017701fd005dc1834104d001b823a8006e032a001b81318006e00a2001b814e8006e0202026c800bc0074002f0c8d000bc1bf4002f000b000bc0004002f035b000bc09ac002f0c33000bc09bc002f0273000bc09d4002f0841000bc2114002f08dd000bc20f4002f0003000bc09c4002f0a15000bc09b4002f029d000bc098c002f0363000bc11d4002f0061000bc0534002f0c1b000bc08fc002f0c49000bc005c0037027b000dc07a400370389000dc149c00370075000dc271c003701ef000dc020c0037))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xbb86b1802ee00ea00bb810b802ee1a5600bb81b1802ee053200bb84e4802ee038a00bb814e802ee010200bb803f802ee01c600bb803e802ee011a00bb8064802ee0d5a00bb8136802ee151600bb8078802ee159a00bb8458802ee084a00bb8425802ee029a00bb8117802ee085200bb805d80336027a00cd84d0803361a0600cd857580336067a) (ReplayFast.packedGroup 1 0x2ee057200bb81c4802ee04f600bb839a802ee04fa00bb81dd802ee191a00bb837e802ee06b600bb8135802ee186600bb81b7802ee0036))))
def a16 : List (Nat × Nat) := [(5,0xaa80fe07803901c0099048021010002e), (11,0x6b02aa03f81f00f00720380120084040018405c020), (13,0x1ac4aa80ae054026010808003f81c40dc0610170080030011), (14,0x2aa03f81f00f00720380120084040018405c010), (18,0x32f85c010007903881b80d606102f00a4040019), (45,0x5d22aa04601ce0e00548284138098048021010006102f01600a00380100064020004), (48,0x3581974aa80fe07802000e20610180080032011), (53,0xd6065d0b803f81f00f007002f81600ae05682a41380980480210100071), (78,0x1ac01fc0f807803801600ad054827013009004202000fe061017008002200e), (81,0x1f20e407002b81500a004c824010807101880b8038011), (91,0x55408f02100fe06101d807c032004), (93,0x35895501fc0f807803901c00ae054026010808003080b8040011)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4383e48010e0e6a004381318010e0a960043814e8010e04da004381388010e10aa004384408010e04ea0043815c8010e071200438021802ee028200bb8272802ee091a00bb83d5802ee0ede00bb8494802ee127600bb80bb802ee0abe00bb80bf802ee057a00bb80a7802ee01e200bb8102802ee01c600bb866c802ee089a00bb82c5802ee12c600bb80c1802ee031600bb83cd802ee126e0c748021c1204008702630021c0a740087026d0021c09c4008702750021c227c0087018d0021c1cd4008701750021c1bf40087071b0021c0dbc008702650021c01c4008700810021c020c008700e30021c02d4008700d30021c03c400870043005dc05ec017700f5005dc053401770b85005dc062c017700bb0062c05dc018b05290062c0f24018b00790062c02fc018b062b0062c04d4018b01f50062c05f4018b07710062c0a0c018b06ad0062c08fc018b01650062c0acc018b03810062c043402fd00bb8240802ee04c600bb814e802ee04da00bb8138802ee04ea00bb80c6802ee01e200bb844f802ee110200bb83e4802ee0e3a00bb83d7802ee02f200bb84a0802ee19e200bb8575802ee06f600bb80bf802ee048200bb8335802ee086200bb8185802ee0a8600bb809d802ee121e00bb80958249a008706fd0021c1204008702630021c0a740087026d0021c09c4008702750021c01c40087008b0021c02d4008702b90021c2154008701870021c152c008701750021c1c6c0087036f0021c099400870b270021c010c017704a1005dc053401770b85005dc062c017703b5005dc105401770827005dc196c01770073005dc1d6c063d001780058005e0afe001780008005e06b6001781358005e1866001781378005e04e6001781548005e191a0017800b802ee185a00bb80c2802ee075e00bb8279802ee052a00bb80f3802ee03c600bb813a802ee108200bb8422802ee108600bb841e802ee0a9600bb8138802ee142a00bb8136802ee053a00bb8131802ee017600c580a08031609c200c5822e803160f5600c5859e80316134a00c5849d80316029e00c580ee803160a6a00c580ec8031613f200c5828d8031619b200c5806f8031601ce00c580108031609aa00c581c780316082200c582128031604120350805dc0004017703af005dc09d401770271005dc09b40177029d005dc098c01770185005dc0d6c0177026b005dc2104017707d1005dc210c01770845005dc09bc01770273005dc0aa401770295005dc30b40177057f005dc32340177001d005dc07240177008d005dc306c01770c55005dc20ac01770781005dc053c017706cf005dc06fc01770015005dc036c017708c9005dc27e40177088d00ec400560f86001583ec800560f0e0015800a81702011b08410046c1f44011b06ff0046c085c011b026f0046c09cc011b0a530046c029c011b00c5051c400760dfe001d80288007613ee001d8053810ea002f000b000bc0004002f035b000bc09ac002f0c33000bc3234002f001d000bc005c011b01410046c00ec011b06710046c0104011b003f0046c064c011b02630046c0684011b019d0046c0644011b07ab0046c0a74011b07350046c09b4011b02710046c227c011b084b0046c09d4011b076f0046c24a4011b093b0046c1ebc011b02b90046c066c011b01990046c2994011b014f0046c0e24011b05590046c0814011b02110046c031c011b055b0046c0514011b01f30046c0534011b004f0046c0144011b01370046c096c011b01970046c0654011b02cf0046c03dc011b0c4906174005e003a001786468005e0dfa001780058005e0002001781ad8005e04d6001786198005e002e008d815c802360776008d81c48023604f6008d813e802360e6a008d805d802360d8a008d80708023600ea008d810b802361a56008d84e48023600fe008d8071802360192008d8545802361162008d821280236045e008d82148023601d6008d8136802361096008d8558802360202008d80a780236029a008d863380236011a00ff809e803fe0e3a00ff8372803fe05ce00ff807f8041604c6010581b2804160fea0105811f804161a060105857580416067a010581998041606da0105812d80416026201058623804160d120105820b8075a01ff06fd007fc34ac01ff0075007fc272401ff007f007fc032401ff02b9007fc0eec01ff0217007fc22c401ff0425007fc08bc01ff0429007fc03ac01ff026d007fc040401ff014d007fc058c01ff0a8b007fc038c01ff06c5007fc03fc020b023f0082c14c4020b03330082c04c4020b04590082c0b14020b01370082c1044020b053301bd403fe109600ff83d7803fe0e3a00ff8362803fe037600ff8681803fe15d600ff819e803fe06f600ff80e7803fe04b600ff8082803fe135600ff8120803fe11c605448046c1b14011b014d0046c319c011b0c8d0046c1bf4011b02b90046c0e24011b027d0046c01d4011b09c90046c023401ff00b5007fc01fc01ff0081007fc09ec01ff0735007fc000401ff035b007fc09ac01ff0c33007fc03fc020f082b0083c033405cd00ff81b7803fe053600ff80d3803fe163e00ff80fe803fe0c1a08268075c01d401d706c50075c051c01d707350075c0a7401d708f50075c0d9401d7023f0075c0ccc01d701310075c0b1401d705130075c104401d701610075c0df406f100e1800080386001600e1800e80386002e00e1805d803860d8a00e1815c80386071200e1813d803860e6a00e1813e80386191a00e1837e8038606b600e1813580386186600e181b78038604ca00e1823a8038604c600e1814e8038604da00e1844080386109600e1855880386020200e1855280386029e00e180a680386009e00e1807180386016a00e1863380386032e00e184158038605ce00e1806680386027a00e183fb8038619e200e185758038606f600e186238066a019b0c490066c08fc019b08b30066c1ab4019b084b0066c0b5c019b076f0066c30bc019b01510066c1dcc019b0c4b0066c30dc019b08270066c19d4019b01610066c059410c5) (ReplayFast.packedGroup 3 0x19813a8006610820019842280066107a00198138800660fa20019850a8006604da0019814e8006604c6001983388006608ea00198030800660006001980a6800661836001981b1800660d5a00198624800660ba60019855780066010600198069800660176001983b78006608d6001980628006601be0019814b80066078a0019805b80066003200e1813d8038603d600e181c48038611ce00e18205823ca01bf023f006fc184c01bf0837006fc0ea40f1d00c582358031608ea00c5816b8031613ba00c580a781aa2017708b3005dc313401770c4f005dc0494186d0043837e8010e02d6004381ad8010e04d6004381378010e04e6004381b78010e04ca004380ba8010e031a004382408010e030e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7d10045c1cd4011703bb0045c0ae4011706fd0045c1c6c01170c8f0045c0204011700e30045c01f40117008b0070c034c01c300f10070c2cc401c30b850070c054c01c307730070c067c01c308270070c2c3c01c30b3500cd40066191a001980008006606b6001981358006618660019800580066002e00198021800660e36001981378006604e6) (ReplayFast.packedGroup 1 0x45c013c011701970045c08fc0117014d0045c11d4011702630045c0a740117026d0045c227c0117))))
def a17 : List (Nat × Nat) := [(10,0x6af2e804781c009e03f81800bc05401f008804001f00c804401c004), (11,0xaa80fe07c03c01c80e0048021010002e), (12,0x1ac0aa80fe07803901c009004202000c202e), (14,0xcba0e004001c40c0029010006402200e), (33,0x15501fc0f9072038015c0980480210100071037018405c010), (69,0x35895501f20e407002b8152098048021010007f038818406202e0100074030011), (70,0x3819ac0cba55407002000f20710180080032011), (93,0xd6065d07e03e41e00de06802c015c0ad0548260120084), (98,0xcba5d008f03801780b80580278138098048017804000e), (102,0xcbe17007e83e01e00e005802b815a0a9050827013009004202000e206e), (111,0x35819741f20e405d82c015a0a904e8260120084), (117,0x18d82f011807382b815208003f81e40c205001700b0040019)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7382a5801ce030a0073837f801ce05520073814a801ce075e0073843c801ce188601d08021c0ebc008702750021c09c40087026d0021c0a740087035b0021c09ac0087083d0021c072400870b3b04fb4006600020019800380066075e0019813a8006604e20019813680066053a001980c28006606b600198135800661082001983e880066191a0019837f80066185a0019800b8006600160019861980066003a001980e4800660032004380a68010e18360043862a8010e0ba6004384158010e0f02004380f28010e0d9e0c52800cc0d6c0033026b000cc30b400330185000cc0ebc00330841000cc1f440033001d000cc07240033026f000cc09cc003304f3000cc152c003306ff000cc0aa400330295000cc294c003300a7000cc21e400330c4300e84001e002e000780058001e0002000781ad8001e04d6000786198001e06de000786468001e0dfa000780218001e00320007815c8001e0776000781c48001e04f600078003801ce02820073801d801ce0ce200738020801ce007e007380c9801ce04c6007380c8801ce0f560073814e801ce04da00738425801ce0ede007383d8801ce01e200738072801ce0026007380ca801ce0036007380a6801ce009e007380cb801ce047e0073859c801ce10de007381d48225200370855000dc310c00370adb014d4004e10aa0013802882c9a000f00190003c0ae4000f03890003c09ec000f07350003c0eec000f0c8d0003c0004000f035b0003c09ac000f0c330003c002c000f00170003c010c000f06fd0003c1c6c000f001b0003c358c000f00130003c00ac000f00810003c01fc000f00830003c038c000f007d0003c02d4000f00d30003c01cc000f014d0003c013c000f00790003c09c4000f08550003c227c000f084b0003c1f44000f00070045c098c011703650045c08fc0117008f0045c2ae4011702790045c053c0117008b0067c04f4019f00f50067c2684019f0d030067c2bac019f01d50067c16ec019f04290067c2254019f070f0067c0da4019f01250067c21ec019f04070067c1054019f04410067c0cec019f01450067c033c01ef0233007bc04c401ef04bd007bc096c01ef0343007bc04cc13b1008f838d8023e170a008f863b8023e029e008f83678023e15fa046a8003c3234000f00010003c1bf4000f002b0003c01f4000f00b50003c01cc000f014d0003c013c000f00790003c09c4000f00e30003c1cd4000f02b90003c0e24000f071b0003c0a74000f00f10003c2e14000f02790003c023c000f06ad0003c08fc000f0c490003c1aa4000f0007007bc03d401ef036d007bc096401ef03d1007bc0dec01ef0369007bc0ecc112900f5830982c3a000f023f0003c22cc000f06ad0003c0a74000f084b0003c1cd4000f06fd0003c0b5c000f076f0003c001c01eb00e1007ac0db401eb0259007ac0f4401eb037b007ac06bc01eb03b3007ac2c4c01eb04ed007ac09340a8500e18425803860ede00e184598038616ae0b108003c08fc000f08b30003c227c000f07d10003c0f24000f0b310003c001c01c308a101414023e0dfa008f80158023e01c6008f80788023e113e008f83e88023e1096008f84408023e0106008f803f8023e0102008f839a8023e06b6008f81358023e06de008f814d8023e0116008f809e8023e0e3a008f84d08023e1a06008f85758023e06f6008f80e78023e0482008f83358023e0862008f81858023e0a86008f809d8023e1352008f8127828b20117084b0045c11a401170b2b0045c07f4011703c90045c13fc0117046b0045c18ac011706470045c209c011707ab0045c1dbc0117013b0045c13a40117013704a9401e60dfa00798015801e601a600798071801e601020079839a801e60572007981c4801e606b600798136801e6053a00798131801e606ca00798459801e60116007980a7801e6061e00798188801e602da007980b4801e6011e0079813c801e600f200e1812b80386052e00e184d3803860d8200e1868180de2011f07270047c0944011f088f0047c04840b4d008b811f8022e0d5a008b81368022e053a008b81318022e0dfa008b80158022e01a6008b80718022e0102008b839a8022e0572008b81c48022e0e36008b81ad8022e170a008b83548022e04f2008b803c8022e0fea008b86818022e055e008b81bc8022e052e008b85d08311a00f3023f003cc1ab400f30735003cc1e0c00f303c9003cc01e4011701350045c001c011707710045c0acc011702830045c05940117010d0045c0e04052d0073837e801ce0202007383dd801ce0c7e00738621801ce04da0073814e80d92005707350015c0ae4005703890015c3564005709d7013c4004e0e6a0013837e8004e0e36001381b78004e0532001381b18004e053a001381368004e11020013844f8004e1096001380808004e1172001383e88004e029a001382278004e01020013803f8004e0106001380718004e011e001380698004e0d5a001380788004e170a001380e58004e0026002b809e800ae1342002b8681800ae016e002b81bd800ae038e002b8120800ae0cd6002b82c4800ae0616002b8141800ae0276002b8015801ce03ee00738493801ce110600738383801ce02da0073811280c720027036f0009c113c002706ad0009c0534002703630009c0a740027026d0009c212c002702990009c1bf40027035b0009c09ac002701a50009c0314002701fd0009c2cdc002703c90009c1eac0027076f0009c18ac002708270009c004c00e7013b0039c01cc011702e90045c04dc12a5001b815c8006e0712001b813d8006e0e6a001b80218006e0dfa001b823a8006e0036008b81318022e053a008b81368022e0202008b80a68022e009e008b80cb8022e011600e18070803d6029e00f58078803d6157200f580718283a01c306ad0070c11d401c302630070c0a7401c3026d0070c212c01c302b90070c0e2401c3027b0070c1c6c01c3036f0070c099401c30b850070c1aa401c30ab90070c1fdc01c30cf10070c018c01c3037b0070c311c0335) (ReplayFast.packedGroup 3 0xb838f8002e1292000b84138002e02fa000b83668002e0cd2000b83378002e02f2000b800f8002e02fe000b858280dea000f00010003c0d6c000f026b0003c30cc000f026f0003c09cc000f02a90003c3234000f000b0003c005c000f071b0003c001c00330c2d000cc0614003303af000cc0a54003301e7000cc09d400330845000cc210c0033083d000cc09c400330a15000cc09b40033029d000cc098c00330019001bc0504006f00370021c13840087045d0021c00f4008707ab0021c2cf4008709a50021c24ec0087071d0021c053c008701dd0021c0764008706310021c0394008700430039c01cc00f3014d003cc306c00f30c550355401ce06b600738135801ce04de00738139801ce09e6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb86468002e10aa000b845d8002e164e000b80728002e01e2000b806a8002e0196000b80588002e0152000b80558002e113e000b84408002e000e000b80ae8002e185a000b809c8002e06de000b81328002e18b6000b83e48002e181e000b82948002e02ee000b81ad8002e04d6000b86198002e0312000b80638002e15ee000b82fd8002e15c2) (ReplayFast.packedGroup 1 0x2e0002000b82408002e04c6000b814e8002e04da000b81388002e04ea000b80c68002e030e000b82a58002e0572))))
def a18 : List (Nat × Nat) := [(3,0x55407f03c01c80e0048021010002e), (5,0x55407f03e01e00e4048021010003001700a4040010), (9,0x756381997c2e00800388140052011), (13,0x1ac4cbe5fa2e885c01c80a904c024010808003881b80a0030), (21,0x6b10b003e410007f0308140040019), (71,0xcbe5d02aa04781fa0f90580178040019), (112,0x65f07c83901a00bb05802b815a0a904f8260120084), (122,0x197c1f20e405d82c015a0a904e8260120084)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2750011c303c004702b90011c0694004703890011c008c004f027d0013c1c6c004f0cf30013c1b9c004f06cd0013c053c004f00f10013c036c15bd002381b18008e053a002381368008e1096002386078008e034a0023844f8008e0fa2002381388008e04ea002384408008e10aa002381b78008e0532002380ae8008e185a0023809c8008e158a002380e58008e1292002383668008e0372002385748008e1a06002380a78008e06f60023837c81b92002f0c8d000bc002c002f06ff000bc001c002f015d000bc30b4002f0139000bc0004002f0c5b000bc0d6c002f026b000bc30cc002f036f000bc005c004701470011c1b14004700230013c0ae4004f03890013c09ec004f00290013c09f4004f002d0013c009c0063029d0018c09b4006308550018c212c00630acd0018c1a9c00630c0f0018c029c006306cd0018c006c006309e50018c310c00630d070018c11a4006302790018c2c24006302510018c28ec039d002d815c800b60712002d813e800b60776002d837f800b602ba002d8616800b6102a002d8053800b6101e002d8180800b60606002d84bc800b6120e002d80b2800b60142002d80b0800b614b2002d841d800b604f2002d84a7800b6023e037e8014c008c0053015d0014c30b4005301390014c34ac005300270014c0a740053026d0014c2b34005300a7057a4009e028e0027867f8009e06ca0027837681e02004706ff0011c057400470c2d0011c04e40047035b0011c09ac004702750011c2104004702710011c1f440047026d0011c294c0047029d0011c029c00470c430011c0c04004703650011c028400470a830011c1874004702790011c1c7c19ed001786468005e00160017837f8005e000e001780ae8005e185a001780008005e18b6001781ad8005e04d6001786198005e06de0017800b8008e0572002381dd8008e07120023813d8008e003e002386b38008e181e002384a78008e0d9a002380118009e053a002781368009e10aa002784408009e159a0027848a8009e005a002780188009e014e002780098009e13ca0027814c8009e034a002780e58009e165e002781288009e147601c68011c098c004703630011c33ec08d5001f815c8007e0712001f809c8007e04fa001f800c8007e053a001f81368007e159a001f805382bd2003306ff000cc0d8c003305a9000cc2f2c003300a703d64005e0dfe001780ae8005e185a001781ad8005e04d6001781378005e04e60017813a8005e1082001784218005e107a001781388005e0fa2001786078005e04da001785298005e053a001780118005e014e001781318005e06c60017822b8005e0606001780c78005e08d2001781098005e02c20017804c8005e0126001780fe8005e0fce001781408005e150e0017851a8005e072a001783d2809e2001700070005c057400170c2d0005c000400170c5b0005c0d6c0017026b0005c30cc00170c8d0005c0634001704810005c1f24001702630005c303c0017029d0005c05dc0017026d0005c09c4001708810005c09d4001709150005c002c002f0017000cc053400330019000fc0624003f094f000fc1b34003f0179000fc007c004f014f0013c03c4004f00db057e4007e0d8a001f84158007e0dca001f85c28007e02fa001f835f8007e0316001f80bf8007e004e08aa800cc000400330481000cc098c0033029d000cc09b400330271000cc09d400330881000cc24540033015d000cc316c003307c9000cc303c00330177000cc30b40033036f000cc099400330c8d000cc0064003f014f000fc03c4003f00db000fc039c003f00e9000fc2bf4003f0af7000fc0fd4003f06cd04a440066029a001983628006609020019813180066053a0019813680066117600198415800660dca001980be800660e3e001980248006615ce018a800bc002c002f0001000bc1204002f0263000bc0a74002f026d000bc09c4002f0275000bc0634002f0881000bc2454002f0c8d000bc22ec002f089f000bc001c002f015d000bc30b4002f0139000bc0dbc002f0265000bc316c002f07c9000bc303c002f0529000bc05dc002f035b000bc09ac002f0c33000bc006c002f00a9000bc02b4002f00e5000bc032c002f00d5000bc03c4002f0017000cc253c003306cd000cc05e400330941000cc33c400330aeb000cc0dec0033017f000cc090400330431000cc1afc0033066b000cc150c0033030b000cc04ec003309a9000cc093c1459001780008005e02ba0017862d8005e1056001780be8005e0d8a001782408005e04c60017814e8005e04da001781388005e04ea001780c68005e11020017848a8005e113e001783e48005e185a001781ad8005e04d6001786198005e191a001780c48005e018e0017810b8005e15ee001785728005e11d2001780bf8005e02f2001784a08005e19e2001781bd8005e0482001783428005e06160017817c8005e005204348005c0004001704810005c098c0017029d0005c09b4001702710005c09d40017018d0005c2204001709150005c1f24001700070005c057400170c2d0005c316c0017035b0005c09ac00170c330005c0dbc001702650005c32340017017b0005c002c002f014d000bc0134002f017d000bc1ab4002f0017000cc053c003300f1000cc036c00330afd000cc0fd4003306cd000cc24a40033093b000cc253c00330949061f4005e0902001781318005e053a001781368005e04e20017813a8005e11020017848a8005e0dea001783728005e0d9a0017837c8005e02f20017867880af2001700010005c1204001702630005c0a740017026d0005c09c4001702750005c0ae40017018d0005c2204001709150005c3234001708bb0005c2154001700070005c057400170c5b0005c1f2400170c0f0005c05dc001707a30005c2484001701870005c152c00170c2d0005c0d6c0017026b0005c30cc00170b270005c02ac001700a90005c03940017000b000bc253c002f06cd000bc05e4002f0b03000bc33c4002f0aeb000bc062c002f037b000bc184402fd) (ReplayFast.packedGroup 4 0x6300070018c0574006300010018c316c00630c2d0018c04e4006300170018c32340063035b0018c09ac00630c330018c002c006300230018c00a4006302b90018c0e240063027b0018c01440063014d0018c09f400630031001bc09b4006f029d001bc098c006f0c1b001bc1dac006f0781001bc009c006f014f001bc1b34006f06ed001bc0554006f0709001bc1c44006f0c39001bc11ac006f0915001bc2474006f0279001bc1cbc006f09dd001bc0a2c006f00db057f400c6000e003180ae800c600020031862d800c6185a0031809c800c6002e00318646800c606b600318135800c6186600318005800c6004600318014800c60572003181c4800c604fa0031813d800c60d8a00318027800c6029a003181b7800c610aa00318440800c6113e00318425800c60fa200318607800c6004e0031814d800c6034e00318562800c604f20031838f800c6129200318373800c60d9a003180a782ba20053014d0014c00040053035b0014c09ac00530c8d0014c09d40053083d0014c09c4005309210014c1e8c0053026d0014c0a7400530c1b0014c009c005305d3005d4009e181e002785c98009e1166002783d18009e1242002786178009e1876002786258009e172a0027861b8009e024605428011c01440047014d0011c057400470c2d0011c04e40047036f0011c113c004702990011c0d8c004701cd0011c1ab40047029d0011c09b4004702710011c22040047089f0011c212c0047))
def a19 : List (Nat × Nat) := [(5,0xaa80fe078039012008404000b8040010), (11,0xaa80fe078039012008404000c005c020), (12,0xed65f82aa03f81f00a804c024010807103700c0040011), (15,0x35895501fc0f805702a012008404001c40dc0300170080032011), (17,0x15502000fe072038415c0a804202000e206e01880b8040011), (19,0x2000fe07c03c01c80e106a02c015c0ad0548260120084), (20,0x35804001fc0f00720384152098048021006202e), (22,0x3589974aa8100072038417008404001e00e206e01800b4040011), (24,0xaa80fe07c03c01c8090042020005c020)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf83508003e04fa000f803a8003e1522000f803f8003e042e000f809c8003e191a000f813a8003e04e2000f81368003e053a000f81ad8003e04d6000f86198003e0016000f82678003e003e000f860d8003e029a000f81318003e08d2000f804e8003e03fa000f800780bea001b0c8d0006c0004001b02750006c09c4001b026d0006c0a74001b035b0006c09ac001b0c330006c001c001b03e30006c1304001b06a10006c09f4001b04ad0006c002c001b04cf0006c007c001b0c1b0006c1ab4001b014d0006c1b14001b02630006c0984001b04750006c0034004305610010c1fe40043085b0010c2fdc0d51000d80008003604ea000d81388003604da000d814e8003604c6000d823a80036000e000d86468003606b6000d8135800361866000d8256800360982000d800580036099e000d81f1800360d42000d813e80036003e000d860d800361166000d80a680036107a000d839a80036142e000d80418003601c6000d80108003606f2000d84aa8003600f6000d83978003616f2000d8446800320043083d0010c2e24004308c90010c053c1295001f813a8007e04e2001f81368007e053a001f81318007e0e6a001f82568007e0dfe001f83508007e06b6001f81358007e003e002181b280086004200318621800c608e60031805a800c600ea08888010c09d4004306170010c0a04004300f90010c21dc004301610010c1af4004303030010c1e4c004300b50010c285c08d1001f839a8007e0c2e001f83f38007e0dfe001f830e8007e10e6001f83cb8007e0e5e001f813c8007e016a001f854e811aa001702750005c09c40017026d0005c0a74001702630005c0984001706a10005c09f4001703e30005c1cd4001706ff0005c0d6c0017026b0005c09bc001702730005c014400170bcb0005c025c001706170005c029c001700b50005c1894001707e70005c285c001708890005c27c4001704750005c1584001701590005c1ce40017077f0005c04c405e5000780008001e06b6000781358001e1866000786468001e000e000b81238002e109e000b835d8002e0ea6000b83a88002e1132000b847f8002e04da000b815c8002e053a000b81c48002e04c6000b813d8002e0902000b848a8002e0016001f80ae8007e18b6001f86168007e0272001f800f800860282002182708008608ba002184948008612760021859e8008615020021814b8008612860021829a8008606f2002180a78008604f2002180688008604fa0021828d8008600420866800fc002c003f015d000fc30b4003f084f000fc09b4003f029d000fc098c003f0481000fc0d6c003f026b000fc2264003f02b9000fc0e24003f03bb000fc007c0063071b0018c2644006302790018c34e4006303650018c1ab400630bdf0018c01441ad5001f80058007e02ba001f86168007e0272001f84278007e04da001f814e8007e04c6001f82408007e06b6001f81358007e1132001f815c8007e0712001f83bc8007e04fa001f86958007e06ca001f800f800c60d62096c800fc098c003f0481000fc0d8c003f0051000f4002e109e000b81368002e053a000b81318002e06b6000b81358002e1132000b83a98002e075e000b8005800c6028200318338800c609c60031833b800c60dc6003184ce800c6047a003185b1800c617360031838e800c60a9e08d88005c0d6c0017026b0005c2264001703af0005c1de40017077b0005c27d40017084f0005c09b40017029d0005c098c001704810005c1f44001706ff0005c23fc001702b90005c0e240017027b0005c2454001707530005c002c0063016b0018c1c6c00630c5d0018c00c4007b0037001ec044c007b014d001ec008c18350037828a800de0ff601de8018c05bc006303af0018c098c006304810018c1bfc006303bb0018c0ae4006303630018c030c006300510018c358c006300dd0018c34c4006306ad0018c11d4006307f90018c11a4006300a70018c2d0c0063013503ee4002e06b6000b81358002e1132000b81d78002e11fe000b815c8002e0712000b813d8002e122a000b84278002e04da000b814e8002e04c6000b82408002e0ea6000b83bd8002e0ef2000b80af8002e04fa000b8005800c60d8a0031800b800c6029a0031860d8008e0d5a08fc800bc0d6c002f026b000bc27d4002f091b000bc185c002f00a7000bc02cc002f07ef00ef4002e04da000b814e8002e04c6000b82408002e0dfe000b815c8002e0712000b813d8002e122a000b81b18002e00a2000b80368002e00b200188003c0004000f036f0003c0994000f00070005c057400170c5b0005c30b4001701390005c002c002f0141000bc217c002f0c0f000bc2484002f07a3000bc253c002f0949000bc125c002f02eb000bc0b64002f07ab000bc24a4002f093b000bc0564002f055d000bc053c002f00170011c00f4004701b50011c06c4004701b30011c06ac004709cb00d44005e031a001780c48005e0316001780bf8005e139602bc8005c001c0017015d0005c30b4001701390005c000400170c5b0005c0d6c0017026b0005c30cc00170c8d0005c002c002f00170011c05340047004f0011c008c006306c50018c00a4006302b90018c0e240063027b0018c00c4006f00370021c098c00870c1b0021c1ab40087076b0021c22cc008707810021c053c008706cd0021c1bb40087046b0021c1cbc00870a010021c2774008700db0021c0c44008701690021c0e5c008708290021c1e8c0087070f0021c117c008704ed0021c151c166500378362800de02ba00378616800de02720037814e800de04da00378440800de113e00378425800de0d4e0037848a800de0fa200378607800de0f4600378366800de006e004383568010e0ed6004384598010e047e004380a78010e01e20043806d8010e01ae0043857e8010e0346004385988010e0ee6004382768010e1666004382a38117a006f029d001bc09b4006f015d001bc30b4006f01a7001bc06ec006f0d03001bc2c24006f037b001bc073c006f06bf001bc1b040dcd) (ReplayFast.packedGroup 3 0x2650006c01ec001b06d50006c0dec001b05fd02314002e0002000b80038002e0d42000b813e8002e07c6000b82608002e0e6a000b86468002e095a000b837f8002e06b6000b81358002e1866000b81378002e04e6000b813a8002e1086000b841e8002e04e2000b81368002e053a000b81318002e0016000d8267800360d8a000d800f80036029a000d8027800361836000d80068003e00ea000f85488003e00fe000f80718003e0192000f83168003e01d6000f812f8003e08ce000f800780086112a002183878008610f600218010800c605ce0031854d800c6029e082a8010c07fc0043023f0010c14ec00430c510010c07040043055901bc4003e0002000f80038003e095a000f81f18003e0982))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd814e8003604da000d8425800361562000d802b800361532000d80a780036029a000d80278003600a2000d807180036016a000d814d80036099e000d8415800360d8a000d81738003618ce000d80068003e08e6000f80668003e027a000f849c8003e0582000f80318003e06f6000f862380db2001b029d0006c09b4001b084b0006c0dbc001b) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xb82568002e0dfe000b83508002e06b6000b81358002e1866000b81b78002e04ca000b813e8002e0016000d81db800360772000d82b5800360972000d81318003604be) (ReplayFast.packedGroup 0 0xb80008002e000e000b81f18002e0982000b839a8002e191a))))))
def a20 : List (Nat × Nat) := [(3,0x15501fc0f0048021010002e), (5,0x1fc0f807803901c0090042020005c020), (11,0x15501980c8057021010007903881b80c205e01800b8040011), (17,0xe505c02c015a0a9), (27,0x6b10b003301900ae04001fc0fa06102f014005c020)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f0010c1ba4004307370010c00c400430b7d0010c11ac00430a010010c2a6c004300db0010400c6187a0c3a8010c1dac0043014d0010c09d4004302710010c09b40043029d0010c098c0043035b0010c09ac00430c8d0010c307c00430b7d0010c11ac00430b790010c2e240043088d01bc4007e107a001f849a8009a001702750005c09c40017026d0005c0a74001702630005c1714001705850005c16fc0017035b0005c09ac0017083d0005c1e8c001709210005c210c001708410005c1a840017027d0005c0f8c001704ad0005c09bc001702730005c002c003f03e5000fc26ec003f00ab000fc02b4003f00af000fc02c4003f00cb000fc0354003f000f000fc133c003f001f0010c28040043046b0010c1b34004309290010c24ec004302970010c22a406f1001f83508007e04fa001f81f28007e0472001f813a8007e04e2001f81368007e053a001f81318007e06b6001f81358007e107a001f81f18007e17ae001f80a78007e0ed6001f82618007e0142001f81108007e081e001f819b8007e0bb2001f814b8007e08ce001f84d08007e14f6001f812f8007e0b0e04b88007c08e4001f06ff0007c025c001f02150007c17c4001f05170007c195c001f06070007c0564001f05510007c17cc001f06eb0007c026c001f015b02584002e04ea000b81388002e04da000b814e8002e04c6000b81ad8002e04d6000b841e8002e0f46000b82568002e0dfe000b83508002e0e3e000b83748002e149a000b84a48002e126a000b82348002e0d9a000b82398002e03fa000b82358002e042e000b83978002e14da000b83f38002e10ba000b80538002e00de000b822b8133a000b0c8d0002c0004000b00070002c12b4000b06ff0002c0f8c000b06a10002c0d6c000b026b0002c30cc000b036f0002c0994000b04c10002c1cd4000b000b0002c1c6c000b00050007c0ae4001f03b70007c0ee4001f03bb0007c15ac001f04b90007c098c001f029d0007c09b4001f08550007c0a2c001f000f000fc0204003f00e3000fc02d4003f00f1000fc004c003f04cf000fc007c0043014d0010c013c00430b850010c0a6c004303e50010c2ae4004306ad0010c3124004300530010c1aa4004300210018c04f4006300f50018c24e400630aeb01b64008608e60021845980086047e00218356800860ad60021813180086053a002181368008610960021826080086095a002181b78008604ca002182ca8008605ae0021827f800860792002183b78008601c2002181f080086026a002184508127a003f0855000fc1c6c003f09e5000fc2b6c003f08e1000fc2e1404f1000f82b58003e04c6000f814e8003e04da000f84eb8003e157a03e48002c002c000b071b0002c0004000b00070002c0f8c000b04c10002c1cd4000b04ad0002c0d6c000b026b0002c30cc000b0c8d0002c09d4000b083d0002c09c4000b026d0002c0a74000b02630002c0014001f01390007c003c003f04cf000fc007c0043014d0010c306c00430c490010c1ab4004305d30010c0f9400430aaf0010c02ec004300830010c038c0043076f0010c11ac0043072f0010c0abc004300c50010c037c052d001f82568007e0982001f839a8007e001e001f82678007e0272001f813a8007e04e2001f81368007e053a001f837f8007e06b6001f81358007e003e002181b28008611ea002182e98008618860021805a82aba003f0275000fc09c4003f026d000fc0a74003f0263000fc1304003f0735000fc0d6c003f026b000fc007c004303e50010c2abc004300a10010c02d40fd9001f81308007e0dfe001f838f8007e0e4e001f81288007e13ae001f805a8007e136a001f81808007e0f2e001f82b08007e02ca001f81f08007e023a02e48007c09d4001f04c10007c1bfc001f035b0007c09ac001f00510007c2cfc001f000d0007c1f9c001f03e50007c2abc001f00b505044001600020005813a8001604e20005813680016053a000581318001606b60005813580016107a0005800580016000e000581f18001609820005839a80016095a000586198001604de0005813980016191a0005823a80016000a000f80a38003e001e001f80a68007e1836001f83568007e047e001f82e98007e1166001f81d08007e106e001f80608007e09da001f81bc8007e1032001f85998007e0ede001f84a28007e08d6001f82348007e1712001f8041828aa001f01470007c09d4001f02710007c09b4001f029d0007c098c001f04750007c0d6c001f026b0007c20f4001f071b0007c0f8c001f07350007c1bfc001f06a10007c327c001f000f000fc0f94003f001f0010c0d94004308f50010c08fc004303a10010c20dc004300c10010c0de4004302590010c0a5c00430b670010c1e3c00430121019d4007e04ea001f81388007e04da001f814e8007e04c6001f823a8007e04c2001f81f18007e0e6a001f837f8007e06b6001f81358007e04de001f81398007e0442001f80508007e0fda001f80558007e0162001f805a8007e0bb2001f84448007e13e2001f83008007e0ac2001f83fc8007e02b2001f80ad8007e07c2001f811e8007e1042001f807e8135a001f01470007c20f4001f0bbf002f4001600020005813a8001604e20005813680016053a000581318001606b60005813580016107a0005800580016000e000581f18001609820005839a80016191a00058256800160dfe000586198001604de0005813980016099e0005802880016000a000f80768003e001a000f81f28003e1456000f805a8063a001b09d70006c02d4001b04a10006c0c0c001b01650006c0584001b00990006c20e405010005800080016099e0005813a8001604e20005813680016053a000581ad8001604d60005841e8001602d60005826080016191a00058256800160dfe000583508001609860005817180016000a000d838e800360e62000d842d80036181a000d85a1800360f36000d809a8003604420bb48002c0144000b02630002c1bfc000b067f0002c11a4000b00050006c2d340fcd) (ReplayFast.packedGroup 3 0x3bb001ec0ae4007b0097001ec0854007b0b6b001ec195c007b0607001ec1124007b09b1001ec0ed4007b03d3001ec220c007b0827001ec01dc0961002182b58008604c60021814e8008604da00218425800860f46002181db8008609720021812f800860772002181b78008604ca0021838f8008616da0021852680086129200218239800860b2a002183668008603fa00218231800860c1a002183978008610ba08268005c0004001700070005c1a840017027d0005c0014001703e30005c12b40017035b0005c09ac00170c330005c3234001702750005c210c0017083d0005c09c40017026d0005c0a74001702630005c002c0043014d0010c014400430c1b0010c133c0043076b0010c053c0043))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4381318010e053a004381368010e1096004383508010e04fa0043837f8010e07c6004380638010e15ea004380a78010e0152004380538010e0196004380108010e07ca0043811c8010e007a004382678010e0ed6004382618010e17aa0043820e8010e1a0a0472801ec08e4007b0af5001ec032c007b00af001ec212c007b0881001ec2154007b) (ReplayFast.packedGroup 0 0x10e0ad6))))
def a21 : List (Nat × Nat) := [(2,0xfe07803901c0090042020005c020), (5,0xd600fe07c03c01c8090042020005c020), (6,0x68832e83f41f208003881b80c205e02800c0052020), (7,0x6af0bc04a01c20de068021010007f03e81e40e40710370190060029008802800c004), (15,0xd6065d08003f81f00f007203841600ae05682a4120084), (16,0xd6255508c04401fa0e407082b810807901800b8040011), (24,0x1fc0fc07c03c01c20d405802b815a0a90500260120084), (30,0x1ac4cbe08003f81f40f20710370140060029), (33,0x1ac4aaa0fe07c03901c20ae04202000e206e01800b8040011)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9150003c34fc000f092f0003c278c000f08510003c02d4000f05df047d400160002000581ad8001604d60005800380016000a000b84278002e1132000b81368002e0ad6000b814e8098a000b00050005c05040017000b0008c0044006707190019c217c129d0011800580046000a001180a0800460002001180038004607c60011835080046095a001181ad8004604d6001186198004606de001186468004604fa00118019800460ad60011813180046053a00118136800461096001184a48004607ca0011801d80046029a001180278004600a200118008800fe0536003f8267800fe0062003f83b5800fe183e003f80a782da2007706a1001dc09f40077056b001dc098c0077029d001dc09b40077084b001dc2524007703e5001dc08e4007706ff001dc0f8c00770af5001dc30c40077003d001dc032c007704cf001dc1dac007704c3001dc2f540077041d001dc341408e500338005800ce000a003380a0800ce000200338003800ce07c600338256800ce06b600338135800ce186600338646800ce04ea0033841e800ce04e200338490800ce129200338136800ce053a00338131800ce0076003380a6800ce00a20033860d800ce099e00338018800ce183e003385be800ce0066046a801dc09d400770271001dc09b40077029d001dc098c007705c5001dc1614007705bf001dc1a840077027d001dc0f9400770239001dc0d6c0077026b001dc20f4007707a3001dc210c00770841001dc12b40077026f001dc09cc007709bb001dc02bc007700cb001dc03540077000f001dc133c0077003b001fc11cc007f04e1001fc1174007f0c57001fc1eac007f09a5001fc1f9c007f03c3014b400ee0196003b813a800ee04e2003b8136800ee053a003b8131800ee0282003b81ad800ee04d6003b801d800fe08d2003f8462800fe13da003f8140800fe07fa003f81fd80de2007700d5001dc032c00770275001dc09c40077026d001dc0a7400770263001dc08e40077035b001dc09ac00770033001dc199c0077046b001dc1f9c007707ab001dc23ac007703fb01bc4002e000a000b80a08002e191a000b80008002e000e000b82568002e0dfe000b81f18002e06b6000b81358002e1866000b81b78002e04ca000b82608002e0076000b80208002e007e000b82398002e00160043802180126076e004981dc801260ad6004982ca80126097200498131801260e3a004984ce80126047a0049812f80126053a004982318012604da004982f6801261096004983dc80126128a004982af8012616aa00498051803ca008704730021c1cd40087035b0021c09ac0087026f0021c09d40087083d0021c09c40087026d0021c0a74008702630021c11a40087046b0021c268400870a6b0021c3034008709a50021c255c0087014f0021c0f94008702970021c0de4008702570021c03a41955000b83718002e07c6000b82608002e0e6a000b86468002e0dfe000b81ad8002e04d6000b86198002e06de000b81328002e0016004381db8010e0772004382b58010e0b2a0043825c8010e04c60043838e8010e133a0043812f8010e053a004382318010e04da004384258010e128a004382af8010e029e004380638010e029a004380278010e0d56004385fb80a6a001706a10005c09f4001703e30005c0d6c0017026b0005c09d40017083d0005c09c40017026d0005c0a74001702630005c11a40017046b0005c2684001709290005c1b4c0017014f0005c0a5c001703790005c2ddc001708c90005c2bc4001700e50005c133c00170b3b022b400160002000580038001607c6000582568001606b600058135800161866000581b78001604ca0005864680016000a000b80058010e0e36004385e98010e0e32004382398010e00860049815c80126076e004981dc801260776004982b5801260972004981318012604be0049814e8012604da00498425801260d4e00498490801260f4600498607801260d9a004982ca8012608c600498397801261612004981b6801260d7e004980248013607ca004d869b80136099e004d80268014e029a005380278014e0dca0053814d8014e0d820053845982c42009b06ff0026c22dc009b03ad0026c029c009b080b04134012606de00498132801260772004981db8012609720049812f801260ad60049813180126053a00498136801260d4e004983668012608c600498425801260f460049838c8012604a200498308801260bce004981bd8012612f6004980328012619fa0049817880126009e04c28021c0004008700070021c00140087000b0021c2f4c008704730021c1c64008703e30021c1a84008704ad0021c0d6c0087026b0021c30cc00870c8d0021c09d40087083d0021c09c4008709210021c253c00870c0f0021c09b4008706cd0021c0a74008702630021c11a40087046b0021c1cbc00870a010021c0124008700430026c0f94009b03ad0026c1f9c009b080b0026c029c009b018f0026c01bc099d0049800080126095a004986468012600a2004980148133a008704ad0021c1cbc008704730021c07f4008702750021c09c40087026d0021c0a74008702630021c0d6c0087026b0021c20f4008707a30021c1c64008706ff0021c1a84008700430024c01bc009309fb0024c02b400930b8901bc4010e095a004383978010e053a004382398010e099e004382d48010e0426004384d98010e0952004381bc8010e02b205d68005c0014001700010005c001c001703e30005c1a84001704ad0005c0d6c0017026b0005c30cc0017036f0005c32340017027d0005c002c0087056b0021c098c0087029d0021c09b40087084b0021c2484008700430024c05340093004f0024c01440093029b0024c133c0093076b0024c03c4009300e50024c039c009300e90024c0124009b03e50026c0134006300310029c1b341875004d80a6801361096004d8440801361602004d860f8013606d6004d855d80136012a004d80ab812ba009300010024c0a740093026d0024c212c00930b6d0024c1ba4004d) (ReplayFast.packedGroup 2 0x2300a70008c10b4002307eb047d4002e10ae000b81368002e053a000b81318002e0902000b83a78002e0d92000b83e68002e0f96000b80a68002e009e000b80288002e1836000b848c8002e0f66000b84c18002e0a9a08908003c0d6c000f026b0003c20fc000f02b90003c0e24000f027d0003c1f34000f07cb0003c26bc000f))
def a22 : List (Nat × Nat) := [(2,0x1fc0f0048021010002e), (3,0x3e015c08504001fc0e206e03080c005c020), (5,0x15c09004281c406202e), (8,0x15502e20ae04281c406002e010006402200e), (24,0xfe07e03e01e00e106a02c015c0ad0548260120084)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1728 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1728 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1728 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1728 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1728 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1728 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1728 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1728 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1728 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1728 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1728 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1728 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1728 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1728 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1728 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1728 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1728 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1728 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1728 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1728 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1728 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1728 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1728 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1728 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1728 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1728 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1728 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1728 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1728 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1728 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1728 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1728 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1728 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1728 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1728 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1728 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1728 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1728 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1728 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1728 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1728 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1728 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1728 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1728 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1728 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1728 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1728 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1728 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1728 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1728 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1728 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1728 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1728 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1728 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1728 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1728 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1728 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1728 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1728 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1728 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1728 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1728 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1728 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1728 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1728 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1728 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1728 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1728 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1728 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1728 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1728 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1728 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1728 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1728 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1728 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1728 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1728 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1728 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1728 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1728 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1728 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1728 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1728 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1728 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1728 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1728 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1728 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1728 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 45, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1728 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<5677) : outRef i%2≠0 → outRef i/2<1728 ∧ newAt (outRef i/2)=i := by
  by_cases he0_44 : i<2816
  · by_cases he0_22 : i<1408
    · by_cases he0_11 : i<704
      · by_cases he0_5 : i<320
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
            · by_cases he3_4 : i<256
              · have h := routePg3 ⟨i-192,by omega⟩
                rw [show 192+(i-192)=i by omega] at h
                exact h
              · have h := routePg4 ⟨i-256,by omega⟩
                rw [show 256+(i-256)=i by omega] at h
                exact h
        · by_cases he5_8 : i<512
          · by_cases he5_6 : i<384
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
          · by_cases he8_9 : i<576
            · have h := routePg8 ⟨i-512,by omega⟩
              rw [show 512+(i-512)=i by omega] at h
              exact h
            · by_cases he9_10 : i<640
              · have h := routePg9 ⟨i-576,by omega⟩
                rw [show 576+(i-576)=i by omega] at h
                exact h
              · have h := routePg10 ⟨i-640,by omega⟩
                rw [show 640+(i-640)=i by omega] at h
                exact h
      · by_cases he11_16 : i<1024
        · by_cases he11_13 : i<832
          · by_cases he11_12 : i<768
            · have h := routePg11 ⟨i-704,by omega⟩
              rw [show 704+(i-704)=i by omega] at h
              exact h
            · have h := routePg12 ⟨i-768,by omega⟩
              rw [show 768+(i-768)=i by omega] at h
              exact h
          · by_cases he13_14 : i<896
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
        · by_cases he16_19 : i<1216
          · by_cases he16_17 : i<1088
            · have h := routePg16 ⟨i-1024,by omega⟩
              rw [show 1024+(i-1024)=i by omega] at h
              exact h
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
            · by_cases he20_21 : i<1344
              · have h := routePg20 ⟨i-1280,by omega⟩
                rw [show 1280+(i-1280)=i by omega] at h
                exact h
              · have h := routePg21 ⟨i-1344,by omega⟩
                rw [show 1344+(i-1344)=i by omega] at h
                exact h
    · by_cases he22_33 : i<2112
      · by_cases he22_27 : i<1728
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
        · by_cases he27_30 : i<1920
          · by_cases he27_28 : i<1792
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
      · by_cases he33_38 : i<2432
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
            · by_cases he36_37 : i<2368
              · have h := routePg36 ⟨i-2304,by omega⟩
                rw [show 2304+(i-2304)=i by omega] at h
                exact h
              · have h := routePg37 ⟨i-2368,by omega⟩
                rw [show 2368+(i-2368)=i by omega] at h
                exact h
        · by_cases he38_41 : i<2624
          · by_cases he38_39 : i<2496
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
  · by_cases he44_66 : i<4224
    · by_cases he44_55 : i<3520
      · by_cases he44_49 : i<3136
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
            · by_cases he47_48 : i<3072
              · have h := routePg47 ⟨i-3008,by omega⟩
                rw [show 3008+(i-3008)=i by omega] at h
                exact h
              · have h := routePg48 ⟨i-3072,by omega⟩
                rw [show 3072+(i-3072)=i by omega] at h
                exact h
        · by_cases he49_52 : i<3328
          · by_cases he49_50 : i<3200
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
      · by_cases he55_60 : i<3840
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
        · by_cases he60_63 : i<4032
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
    · by_cases he66_77 : i<4928
      · by_cases he66_71 : i<4544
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
        · by_cases he71_74 : i<4736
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
          · by_cases he74_75 : i<4800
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
      · by_cases he77_83 : i<5312
        · by_cases he77_80 : i<5120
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
        · by_cases he83_86 : i<5504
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<5677 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<5677 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<5677 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<5677 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<5677 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<5677 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<5677 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<5677 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<5677 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<5677 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<5677 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<5677 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<5677 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<5677 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<5677 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<5677 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<5677 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<5677 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<5677 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<5677 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<5677 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<5677 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<5677 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<5677 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<5677 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<5677 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<5677 → wantedMask (newAt (1664+i.val))=get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1728) : newAt i<5677 → wantedMask (newAt i)=get4 s23 i := by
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
  · by_cases he13_20 : i<1280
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
      · by_cases he16_18 : i<1152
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
          · have h := newPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
    · by_cases he20_23 : i<1472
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
      · by_cases he23_25 : i<1600
        · by_cases he23_24 : i<1536
          · have h := newPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
          · have h := newPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
        · by_cases he25_26 : i<1664
          · have h := newPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
          · have h := newPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
