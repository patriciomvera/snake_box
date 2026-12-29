import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
  let v : Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then 0x9aa66900adc2b50709030070502706fc1be409065d312a6bd9aa268f25326a79a383340cccb700cc83312db43309a342af25501b406cc94806c81b1251494406c07860aa03eb0a484ea0a5428f13e44e9138418c0c183f403bc3e90f8c3e203ac2fe0bf42f90be029e0a740e1038017b else (if page < 2 then 0x4edd51a5920d7a52212d636512eb4b6d2e29bfa6f39b926cf9b08b80461cb7b565cb7f9bca6ce9b066ac9a4c913401892a258503625654b5258103540cd4821d3873a44051111d826f19b366c09aae69240aa6cc9afe6aa9a452260fecfd10fe517d0d1d17e45e83430d091779b2e6be else 0x66b193f650194166acda53688db8642199c36d8ca332a4c9d3288ca8329d9be9c90b1b2c258012c50b1365f8b162c559991e907981e5d7fa1e6c79a61547a01e798ef1e587999a604dd136d8f56069817605a66c60742c35e357b25ec578e5e327109c266ff9b966d09b0e6ae9a54df0)) else (if page < 5 then (if page < 4 then 0x9b2a6b59a767659d7271f9c567059bee6eb9b5e6c99ad269c56c55be56c15bd672275b9c7a6b366c5a7b530d4c553394c453354d09c0e6f99ba66d59b1e6b2652994b69cd2fd4c4d91c4c39a6b4c41a85491d23a69312446a0d14145351464515a494525a679c727029be26d49b1a6b1 else 0x5d697665d517635d9176c5d5d7655d9d7698e8e1d5907e1db8e6a47f877a416559957455ad5cd853145c51954d57f61fe67c11df98a7629673b61807e11f83836216a7bca07f7bdde73779213f8205cd77bf1dd07b9dd847069701687d7026889a2a9d9a75d9c827169c1a6fc9bb26d8) else (if page < 6 then 0x1eb451610183520b181cd04e250f944e5159452622946260c983a4989292607928e4a6993642a90ca429990264b8dda30a97021f496c25b286c611c95aa567803a00d958e011964e01296a25897b858d462bde8194c252f95add87761a52994a2522950d7a45e8d7ab5ea97a887f96db else 0x47590c743110b5428505a3ddcf6b3d84bc82e2ca2821608502114812188060c182c60417f85b516c45a115bc56e14956e3947977f6c39b0c6c21af96bd5ae06b71acb6a95a946a25a7e69bda5667a99d666d995161a980d59b13ee4c79249463914f4104fe23becdbc32a8b862c7c969))) else (if page < 10 then (if page < 8 then 0x5845523237cfda23794083f4c1213f3c1203f34f273c64f18235c10d04308ce1fac7de1f7430e0c282fc0bdc1c406d4194060417e05e812203d00e903748080cf832206f01ab04240d29e9a7a29e71ad06ab9a0661f184160e17c654f553954dd53051312a74a7d29b4a191f047a51e6 else (if page < 9 then 0x6941986693dad96b49acf6b398264631a86462da8240eda696998fdc6934fde6929a483dd8f713dc1a47670cb8266f599d259999a666179c660979a5e6597d215c84e671c84d668599b2131985660197c0335783033cc98580cc9648b557d2c04b0044c14862bd912c520c8e63f848da else 0x3a015074e00e8258cd38742b205e5b697f6997e3368cea339993233899222a78a9a63f98f253c98be63d98ca62e855a155980608c823e5ed823a54c81425ea975e5d370164c18d9e47891de463904a41180ca05389da3fe89c23f7717a269899dde6730dc4170a1c1b7071c0e6611987)) else (if page < 12 then (if page < 11 then 0x1f587d51f4401c00488b722ac8ac51e12b647e50d955dda1d65799976394c36291984d6b15a8101657f06badaf25b864ec5a118d091d157b000147d6c2db039e6e79a9e667979e5a7959e527939e4a7919e3c03c947cb477b3e5a295b9c8123f255e037c37a4e048fe3a19ae23fece49 else 0x792660971d025701f94a756327a75330faf06a0aa9531c19e0148fa5537d30663223ff574150e2d2565b68d27a05eb1b3a062403618b0c5b0541e3e93855b8254930718295ec52bda354548eff24a53173cfd5f34c6120948fe79d369d6b31eed3392d198132cfc8fd02207c13c2800e) else (if page < 13 then 0x12704b408041db0d74228218c2220df08880e101e77b65c6875264497479e219879c8074f81699156451672a13893664ba937e4be828426f669e15d7a85ec98a023e187043ca754dd57783622788ae3da8f7a3dc9149d217c4a4da93724de74ce2486c4258579122546cee34074b250c else 0x24e093623088c30ba80d52234e77066dceb8ee550c74f649044f823d25b2508767a40c6f85d9f294150b25915004df087f39f81990d003243ea889a0e1dea034a55085f759dc58e15f757b84a40010e833a3ce813e24fa70edc268541150d58b9630114445a11c849d4e453894e28450)))) else (if page < 21 then (if page < 17 then (if page < 15 then 0x1c3da2f655d966910848366a848456cc90c36a490311cc1d558c827b71e995867b91fa43692b75fc58e6613984f47ed0db639da1c5b8157951e92b8418106166dc250093c2470d30d642cc5956663a25357c08eb0e384b371dd4515dc8f9d5794c443fad9eb09ad5bc041c0fd0d6c2ec else (if page < 16 then 0x2df428d9e84f7f21749233eb15b2698d5e607b821557a8e9730ed5a409c488c40e50380585188188c9960e2968c2ba1a1b0e4c28b8949c5265940a568ec28a5f4d7d435c485a106da62098c7ea00b0ad53e00f6929b67a508847c352503a868c886201fd9523df80f72171ad49ea1953 else 0x81600bf6bfa30718685ea16049ac28dc8534ad10d889e63c33e047b42df14e21314354075c27f4464dd7080cf01322032031d446852b03562cc8c7a2aac47a2260632225c45844bc31f3ec0fae48acafc533c25103e6016122530b2cf910a2468327922dac2569cfff68cd37a8cecc45)) else (if page < 19 then (if page < 18 then 0x3154c6044102990270e3e1a702d123b02580eac6bb2d20208046cfad199814e0dcd2011c046fd073d15b5d64c69444c39f3c007c40c507212a2511506e86d31b759ec0c7915d2a203a60c553885b5d4c953dc86f56ad5ad21f62fc0454ca436b9def36a8aaa5be515423b56d96678ca5 else 0x6b544d108bceba448c20710ec887664880739d0da011c13ce8eec4491e8e5e168d9ae6954d0077b687a298e413a920dc785961505897624f92a84180e8d98b32341ac03e0a93128031d04f25df78f58d70f1d58b10f106339853023fa104268e930568e04861c2824e0ef4b4d0d5c0a2) else (if page < 20 then 0x1afd4a9531821d57a48790eb83aa88043bc241206652adac42288e841a2dd4168c24016eccd99054e42f1c8a4af98de51d0b504203f5d9614be84a53a34e016ae810624141e12ae062425bd1f734ed0cb29219556844d4f30e0f163c5ccaf32ba3ba6c8100488011fc2200662442d385 else 0x1dccad91dfc1f91cadf3a14b8c785dd61315d1c630342c94d6e88e156839b76264cba126b52a347b1b7b3df5b777211b7c9065d5b1f71b15529177301f162865a24f358994f207e914322584ab702e5d263a914a2ab86636550afb3348a8a096c2276bb5ff33f8c93167b472f92e523d))) else (if page < 25 then (if page < 23 then (if page < 22 then 0x5652cb0e9c3980e7439b35c81930c24b1e2224b27359a4fb933c19f52fa09378e86a76d9842f30e97604b907350a687541bc83182c60a6206952408001df20c5ca84445d4c248486bc680db7d7529a0268207b301d83c01a90eab4bc01475428d753aa22b94f9c3a2225111b2421e42 else 0x1970659197c21f759497005364ac80e198a6fd86b51ac5000750de4a08cda609e799f301a4517146c25602d4a7929dc48b1a180911194e5a2ac8425115c4d01b987564cfc278082c8280c6886407d0ff44544d8a524cea71af9a4339fc6dc062015c0548303935e4580c4cd6729a8c83) else (if page < 24 then 0x5851a794b686881548cd38bbc8fb3611fbc8b95d7611504ed8ee04397d2a11a56dd2c93ff4ae629e91201a30ab6376609c31060f676905bb22542145c997305d7421a63dd86d258d99028b8158519138c4cdc76e32b465656486df52fcafa3db94cb6b0dac169080ff089067c318c63a else 0x4c046c631c87332a64a7c8d299cf182634c8d2c3e41abcd688a062d081220498b3a04667f5aa7791485e0b4d9ef3a4c2971b28c890dc06cb1b34d6c35dc7ab1c7464a1b30f2522406501b3865121d487c21e86521978a6629ac6c3355d16690554703284ee35c595e246a0374061803d)) else (if page < 27 then (if page < 26 then 0x3a587af6dbdbf48e1055368c5fd43a68031887a3b38ec9eb76f165ab8a562da6aa237796ddacd6b31aaa98ae3378eb21f0973262a2d64108520410403e87888ae8e1029c14109eadec48188a6f15b0c488d360ab14ed1ac69e8d5d358ce7d419c43285662cf2c5dabf31cc5698924612 else 0x49041a600cc6474ad51a7451cc9436ea4fc001dac958d832103ed4ff055596c7f88efc84d5ee35d6cee4712d31c85f187a50a530352b5bae700408687b13c80d55c6c14288b98864469484522068f5a3e1b606c1191064241ac64b46b5ed699764376d9e5177d35bed8b49bc29334e98) else (if page < 28 then 0x6232369354dffa5cb9727634572b7ff14ae8ef148e4f58232745d3c270318e24f19ede92152d336ac57430f4d8b1500dbb47f42ce0b2831605e06553dd651905885b81d7d05800c031b69ca78e189505641b0c8a8b745a768699c0420105e4b201449e34e916801abd41dd2ac4694c95 else 0x27ae050e3c43249a2d4e0996b65a86d01ac19601e405386b855ae3df097e1889ab2469112b0905aa6453023a0964a670848e9547fcab36bf45b92d305a840a0fa33735a044e40d80664d6124af46c26beda1268407591930730102c74f19007507efcda8695437923c82d8357cb85)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then 0x90f035f8748d9201c51f00e15b691e3017344ee2d02488926a0b57850b48d972da804f4f38b9e8785553a0b430c0004c1f274c48a3784bb6115d09b6e1a43d0a503741f10cda557479e1ba465f14b808c00004ff18f4df033886ef1ae043531bc0b5330474407e52361be87c61f146f1 else (if page < 2 then 0x13d04e064c4267a0b426807513385f01333a0b45b342f0b5e614a82da0b682da0b59bfa0b538b27449b64c8a82d2d1e526a0b682da0b682d91b5937166d6873f7193a2c55154a0b682d11fe23ba0b682d26d682da0b682da0b682d1c21b6aa0b4c970a0123ba0b4bb70c3682d02806c3 else 0x961d3dc2301562a0b682d6a2682d95dc67111687887d78ca5456934ca0b682d8be282da0b406b2a5a82da0b5084a0b682da0b541747309bd32b832058cc66937b151b1c44093841519c7825baa2ef107f42c51b803f224c1ca17598e504f25d9578310ae491375dc41126848d5b88e37)) else (if page < 5 then (if page < 4 then 0xa0b682d209282da0b682d703682da0b49b7a0b682da0b682da0b682da0b682da0b5d5c2d84ccd571282da0b47c8536682da0b682da0b682d2a5282d08ae82da0b47c7a0b4b2fa0b51707f852eda0b5acfa0b46621e1a0064f65b13a0b656e7a4282d6a4a82da0b682da0b682d0abcc69 else 0xa0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b546da0b682da0b5ca7a0b4d8464ca82d70e9479715dc16532682d132a82da0b682d70715c61b9282d112d5c5a0b682da0b56c652f65545e1e82d5e11c216d0a1ad2df192e71c282da0b682d5d35202a0b682d337282d) else (if page < 6 then 0xa0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682d else 0xa0b682d199e82da0b4b14a0b682da0b682da0b682d684a82da0b4531a0b682d1db682da0b682da0b4ab0a0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682d))) else (if page < 10 then (if page < 8 then 0xa0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b43cea0b682da0b682da0b682da0b682da0b682da0b48b2a0b682d6da0664a0b682d40ca82da0b682da0b4fdda0b682da0b682da0b682da0b682da0b4ff2a0b682d0df10bf else (if page < 9 then 0xa0b682da0b682da0b682da0b682da0b682da0b46aaa0b682da0b4cbda0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b4551a0b682d1b9682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682d else 0xa0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b4a91)) else (if page < 12 then (if page < 11 then 0xa0b682da0b43c0a0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682d else 0xa0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682d) else (if page < 13 then 0xa0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682d else 0xa0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682d)))) else (if page < 21 then (if page < 17 then (if page < 15 then 0xa0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682d else (if page < 16 then 0xa0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682d else 0xa0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682d1a0e82da0b682da0b682da0b682da0b682da0b682da0b682da0b682d)) else (if page < 19 then (if page < 18 then 0xa0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682d else 0xa0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682d) else (if page < 20 then 0xa0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682d else 0xa0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682d))) else (if page < 25 then (if page < 23 then (if page < 22 then 0xa0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682d else 0xa0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682d) else (if page < 24 then 0xa0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682d else 0xa0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682d)) else (if page < 27 then (if page < 26 then 0xa0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682d else 0xa0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682d) else (if page < 28 then 0xa0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682d else 0xa0b4672a0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682da0b682d)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then (0x94846652111d20290128026901380940139c05e027003e701b80bc04fb80bc04e007ce037014809f7014809c00f780a404e007dc05e029013c201d00c80470808403e01d8f84763e1198f8446f807c0360178e84663a111b601f00d802fb00f806c0176c07601d00ddb00e806c017d807403600bec03e01d00dfc03a01b005c6422364032017004d701b807c02f5c03e017003ee01f00b801eb80dc032017ae01900b801f700c805c00f5c03e01900bee01f00c805fe01900b801f88144062011a20310088026880c402200da20110068026880c402200fa20110078026200f0068026780bc03e00f9e02f008803ef00f804401f7804401e007f804401e00b9a02d00e8036d00e803400b3405a011006cd00e804401b6807402200de804401a0059a01d006802ed00e80340176804401a00be804401a00b920190088026900c804401348044012005c8044012005c8044012007,0xa9c0a860a700a420a1509e709b9098c095e0931090408d708aa087c08660850083a080c07f607e007b207850757072906fc06cf06a3068d065f0631060305d605a8057a054d051f04f204c60498046a043c040e03e003b203860358032a02fd02d002a402760249021b01ed01c0019401660139010c00e000b200850058002c0000) else (if page < 2 then (0xc104081040638208102080e70410204101ffe037017807ff80fc076037fc076037017ff02080fc03ffc08203f017c101f80dc05f0407e03b017cec25f3b096cec2533b08fcec23b7607b01d806eec0f603b015dd80ec05601bbb03d80fc0777603f01d806e6e12d9b847e6e11d9b84666e1119b01d807c03801b80c804c0169b02d80ec03e01c00dc0640269b02d80ec03e01c00dc064016b703b80dc02f6e07701b809edc06e02700bdb81dc07e037b701f80dc02f6e03f01b809edc072037013db80fc072037e20310148047101680a40230406202d014f101880bc053880bc05a0119784b65e11f9784765e119978447f01780ac04f2d08fcb423b2d08ccb4223c40da031016ed01680ac01bb405a02b012e202d0158037f01d80bc057ac07602b005eb01d80bc057ac07602d015f602d015802ef01680ac017d80bc05a02b94847e5211d,0xa300a0109d209a309760948091b08ed08bf08910863084d08370821080b07f507c6079707680739070a06f406de06c806b2069c063805d405700541051204e304b404850456042703f803ca039d036f0341031402fe02e802d202bc02a602790263024d0237022101f301c50197016a013d010f00e100b300860059002c00160000) else (0x2040c205d02ce102e81640a3840be059028e102f81740a3840be05d02cff02f813c03f7c0ae04f00fff030817c03ffc0c205f027ff030817c0af840be05b00ffd02e815403bf40c205d00ee102e813403b840ba05500efd02e816c03b840ba05b00efd03081740b7590a2f90308164033840b204900cf90308164093e40b205500ce102c8154033e40c205902af902c815c033840b205700cf903081640afc40c2051008f10288124023840a2049008f10308144093c40a204d008e10288134023c40c2051026f1028813c023840a204f008f1030814409f4409e049008d102781340234f088d3819c06e02f014009e04a00753819c06e02f014009e0460076781bc0a204fbe051027812f6814409a04bba051026812e96109d605b027812ec8144092009d205902481173813c092047ae04f024811f140ca049022e28154092045a084ee82137a084be82129a0847e8211da0846682111a0020008203e01e00e0060020,0xb1e0aef0ac10a930a650a370a0909db09ad097f0951092308f508c70899086b083d080f07e107cb079d076f0741071306e506b70689065b062d05ff05d105a305750547051904eb04bd048f04610433040503ef038b032702f802ca029c026e0258022a01fc01ce01a001720143011400fe00e800d200bc00a60090007a00640000))) else (if page < 5 then (if page < 4 then (0xbf8476fe119bf8446fa171be8586fa141be84eefa12fbe84b6fa129be847efa11dbe8466fa111fe07b02d80eff81ec0d603bfa07b02d80efe81ec0d603bfe07d03d816ef2161bc8506f2119f20770348167c81dc0ea069ee06702b80dff81dc0ae037fe07703380dfc81dc0ae037f207703380dff81e40ee037b884bee212db884a6e211fb88476e2119e206d0348147881bc0d2051e206f03681a7881bc09e02ffe07103780bff81c40de04fe206f03380bff81c40de067e206f03580bff81c40de06bfa07103680b7881b40ca02dfa0710368197881b40d602dfa07103681af881a4092029f207103480a7c81a40ca029e206903280a7c81c40d2065f206903380a7c81c40d2067b08506c212fb084b6c211fb08476c2119,0x8c808b2089c08860870085a0844082e0818080207ec07d607c007aa079407660738070a06dc06ae06980682066c063e061005e205b405860558052a04fc04e604d004ba04a4048e0478044a041c03ee03c0039203640336030802da02ac027e0250022201f401c60198016a013c010e00e000b20084006e00580042002c00160000) else (0x2020c10508106020c10588107041620a1020e082e4162041c105e82c40830106082fc083820bf05081070417e0b1020e082fc172041c105f82f4083fe0c105f82bf0417e0af04fff830417e0b7c105f82dc13f820bf05b82bffc1820bf05de082fc17609fc105f82ec16f7c0bc05d82c815409a01d7d02f81780bb05902a8075f40be05e02ec16409a01d7d82ec15603bbb05982ac1377c0b805b82c814c09601b7b02f81700b7059025806d6e0a704b80df041620ad048f882c415e091b105782ac11f760ad055822f9c16e0af053f382dc1520a7b7054829c10fc20c105082778414209f048e0828413e091c1050827c133820a104f82767c136097047ef828413e097a104f826c11f4209d04d8236ec13e09b045dd827c13a09bd705b827c12fae09904b821f3c15e09f047e7827c11e08baf04f824411fd20c9054822724152089042c081e40c20418103c81c40c30207d0308106040fe071030c081fc0fa061bf85c6fe161bf8506fe13bbf84befe12dbf84a6fe11f,0xbbe0b8e0b5e0b2f0b000ad10aa10a720a430a1409e509b609870958092908fa08cb089c086d081707c1076b073c070d06b706610632060305d405a505760547051804e904ba048b045c042d03fe03cf03a003710342031302e402b502860257022801f901ca019b016c013d010e00df00b0009a0084006e00580042002c00160000)) else (if page < 6 then (0x2440231e00f8d006c5802e240130e00785002c041fa0e1060c041fa0f1060c041fa0f9060c041fe0f1060c041fe0f1070c041fe0fd060fe83d41da0dd8083f41da0ddff07d836c177fe0fb07582effc1f60eb06dfe83ec1d60bbff07e83ec177fe0fd07d83affc1ee0d705bff83dc1ce0b7f907b835c16ffe0f907b839ffc1e20ef075f6839419a0ade90728324153c20dd06c8347fc1be0cf04fff837c1b60cfff070837c19ffa0dd06d8277e41b20c904cfc83841b20c9f906c835c193e20d10648247841a20c9048f883841a20c9f10688334123e20e10688337841a20cf048f883841a20cff1068833c19bdc0de068033c1940c60477703781a00cf065031809ddc0de067832818c08e02768833418a08ded068833418bba0d10668317e41d20d9064ec832418a089d10648314113d20d10648317641a20c9062ec832418e0c5e706b832418fca0c504281175418a085022f2835418a045d5066831408baa0c90628116000c105f02f01700b00504001820be05e02e0160040,0xbd60bc10bac0b970b820b6d0b580b430b130ae30ab30a830a530a2309f409c4099509660937090808d908aa087b084c081d07ee07bf079007610732070306d406a506760647061805e905ba058b055c052d04fe04cf04a00471041b03c5036f0340031102e202b302840255022601f701c80199016a013b010c00dd00ae00570000) else (0x3801980ac0300130059f00e005401e00c0028f007002a00e006001470033015006002600a3e01800a803c0100051f80ac05401f0058028fc07c01f00f0023f807001e00c0023e00660180098023ce056027009c02c00e57027813802e00f0073c019c0980380138031f80f803e01e0027f00e003c0180027c00cc0300130027f00a803c00a0027fc0fc04801f80f8010e004801cc0c0010f007002400e00600087c03381200780270043e019809003c0130021f00ac04801e0058010e005602400c002c0087002a01200600140042b013c09001600780215009e04800a003c010e00480180026010cf062830409e045020f14189c5022404103fe07ffd03efd81efe40f3ee077f503af881c7bc0dfda06deb035f481a79c0cfca065df02fee8177640b3a2051cd026e48126fc07f62031af017d680b6ac05752029a7013d28096840433e01f9d00ecd806e640332e017,0xa7e0a3509ec09a3095a091108c8088c0850081407cb0782073906fd06c106850649060005c4057b053204e904a00457040e03c5037c034002f702e102cb02b502a0028b02760261024c02370222020d01f801e301ce01b901a4018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000)))) else (if page < 10 then (if page < 8 then (0x1d407bd4073c80579012e6015ec06e033ca02d012da025002e5014809690128016d0148096b011ce023940475403a015e805400b900a8017a01900aec0277009d40275803c017b007802f600d005f80340171c04e0079c02e0079c01e0079c012007b802400fe009003c501280162803400b14012005d00480163009c600b9802e3003cc00f3002f002f16381eec36cec2357fe03e00f8078039fe03e01e007c03c01c3f01c007c0398183e01e00ce03c01c009df80f006601f00e004ce006601cc0c004ce006603200c004c0247f033017407e02600eb801980ba0300130075fc0c805d01f809003acc06402e809804801d7f02d80fc07301b7e03c015c07c03800bbe01c00ae03c018005de00e005701c00c002ee006602b80c004c0177e03c015807c03800b3f01c00ac03e0180059e00e005601c00c002c,0x9c909b509a1098e097b096809480927090708e608c608a608930880086d084c082d080e07ef07dd07cb07b90799077a075b073d071c06fc06dc06bc069d067f065e063d061c05fe05eb05d805c605b305a1058f057f0567054f053704fb04b20476042d03e403a8035f031602cd0284023b01ff01b6016d012400db009200490000) else (if page < 9 then (0x7d03a8197c81d40abe40ea065fa07903afb039f7039f5039fb035812f781ac057ec0de06bda06b015ef03681af3811c04fdc0d2067de069033e50228097a81b40cba40ca025ea069032ed03481979808f5808f3808f38197d817c0b7740b601bbe05d02df702f815ec815c02fdc0b2057be05902bf502a8117a81740ab740aa045b2055022dd02c81579804ed804f9816eb804f9815ed815ea804f98156d8156b81568806402a013009004500251018806402a0130090045a203100c804c0240114009f407a01dfa04101ec101e8076080f405b0407a03bf203900cc101c8066080e4053e4072037e406e019e406e0298203901bf500af5012ca015,0x7db07ba0799077807570743072f071b06fa06d906b80697067606550634061305f205d105b0058f056e055a05460532051e04fd04dc04bb049a047904580437041603f503d403b30392037e036a03560342032e031a030602f202de02ca0273021c01c501a4018301620141012000ff00de00bd009c007c005c003b002700130000) else (0x16003081780b80580280082f007903b01d00e205801c5c00fa07503881b80ba0500185800f207103081780b00500105f810007f03d01d80bc03eb802000e206c03401400616803801a40cc06402400a37817c0a004f826812dc20c105f02f01700b002071409a049fd07c83d7ac1960abfb07582afbc1d60abfb07783afb41d60abef07683afdc1ce0a7ef073829fdc1de0e7f7074839fb41ca0c5ed0748397ac1cfd60e5e7072ef836c137ba0db04def83741b7ae0c704bef835c12fee0df06bec835c12fb20d7063ea831412bb60d7db06aeb8357901a80cc0640314109fa0c105ee082f415bfa0bd05de082f4177f20c105cfc82e416f820b905bfa02f01700b20520253d412bea0a5f5059d98296ec16e0b3ad0528217941520a5ad0548296ac13608ba7047821f1412a085c50468217141120858b042c38217a81940abf40ea055,0xa1909c2096b090708a3084c07f5079e075506ff06dc06ba0698067606540632061005ee05cc05aa0588056605440522050d04f804e304c1049f047d045b0439041703f503d303b1039c038703720329030702e502c302a1027f025d023b01f201dd01c801b3019e017c015a0138011600f400d200b0008e006c0057004200210000))) else (if page < 12 then (if page < 11 then (0x2d207202d01580a8012af81c80b405602a004a9607202d01580a8012a3808802400a003001212022009002800c004be81d007803801900900291903a00f007003201200523a07401e00e006402400a6362fc82d806d8d8bf20ae0175fa2e882b00597e8ba20a801465e31a82e8075c08dda0e00306da35783581a805602a6d836183580adac0d0e0ce0275a82bf82700396a0afe09800c6b03438330099d58e820f003875639683a80d55501140840050013441974190048ed20fc07c01f00f1dac1f0078e28338081c506703038a04e02071418004ee202eb8803ae202db88036ed60fe03f76b07e01f3581a27571a1f44197f4319772f18df2e18d71b17ef1a17e6fd174efc1746d315feaa02181080060027303901ac0d4066032018e0c59d01e807c03c01d80a8035dc0be05802bc14c08ee2839419bc507283273813c090047822810d1e02780f804001f00d005b8a0cd064e0804401e009002de01f00ec04001f00e805802800cb801e40e206e03401840a00308f017807c02000f806802d6004001840bc05c0280082020f106081f80f80789701b807c03001780a804d0007f03d01d80c205e02c014007c020,0xd7e0d340cea0ca00c560c0c0bb50b5e0b070ad50aa30a710a3f0a0d09db098f095d092b08f908c708950863083107f207c00781075c0739071606f306d006ba06a4068e06780653062e061605fe05e605ce05b6059e0586056e0556053e052604e70484042d03e403c1039e035502fe02db029f023001cc0175011e00d4007d0000) else (0xec06082b415208c8003f41f40ec06e7141920858c01d40b002000c8022aa007c02200f0025f810007f03d01840ae03e01bdf810007f03b01840b603e01df40381de010007903a01c40ce0378003e81d00d603b01800b40492e01f00dc06002f015004400ffc0f206102800dc03e019bc02000f2071033816006f1e01f00dc04001f00d004400fc80d406401b80a404e01200500125804d01e00c005a02a01271416e037e806ed03881bc0c802fe282c414204ee202cf8a0bb01dde010007d03c81d80d00389d02e80f403e01d80a8035c402080ffa01bb40d4066032702358f1018a045cc04e024011a08a0424b807c03701800bc05400e003d54005001800918030812407001900a00463806102a80ec03e01daa8085005001af01600ad0550290119c406082fef808003e81e80e206501df203501980c805a02a00dc04401f00bf5638181c40de064017f002400d406603201800217c04001f40e806c02e00f2fc08003f81e80e206701f00dfab1c0c0d40660324b00e206501e00c005a02afc07203781a80cc06402700b804536037819c07c03801b80c802dd58e2e0e503881bc05f2e03700f806002f011df010007d03d01c40ca03ceac71707503980e206f017cb00e206501d80bc05bd58e060e403881b40cc02ddd86afdd86c302f813c03f0006082f81780b80488103f81e40e407103701a00c805e02a014007c03b01800880250007d03d01d00e206e03601a00780308003f81e80ec06e01f00f007602a00d5280d405a0270130097e80dc03e01e00ec06002f01500980350007f03d01d80bc03e010007c034016aa8084027807c01e004e406a03301900b405602a00880254503901a80cc0640117202d01580a8022009002800c004,0x13d8139c135f133c12f212b3124f11eb11d3117c111910b5106010090fa50f360edf0ebc0e700e400e2a0e070db00d590d360cf70cdf0cbc0c730c0f0bdd0b860b3c0b0a0ac10a9e0a4709cb097f092908d2086e082f07d80769070506b9066f061805bf0575051c050404c5046e03b1033402b7026d01f10174012800b9006f0000)) else (if page < 13 then (0x12e01f00c005e02a013003a5c06e01f00c005e02a0074400a0030010004401c0088800c004001100700300111002800c004001100700323005801c00800320140044600b0038010006402c0148c00e004001900b00500111c01e008003a01a00a00323805c01e008003a01a00a4700b803c010007402800c8801400600200088030011dc0c105d82bc15a08ec505e02c015a0aa042f883241700ad0548222000f907b03d01920b8e105c026412c0940446e02f014009d04a0232020fe07e03e01e00e0ae04f024011e08a0437402e01600a905202228c066027012008e0068003e41ec0f406c02e3e41ec0f407403601717c04001f40f406c02e7d03781b80db065026bfc1f40f6077037817dfa0fa07a03b01b80bc8003fc1f40f607702fa000fd07d03d01d80bcf806c83581a80c804c4a00d003001480980117804001e40ec06802c7003741b40d406602737817c09f04d025811d7c0b005782a814c08eee05f02c015e0aa0534001e20ee07603a0161fc0e006f83681ac09e9601b006002d0150033a01b00d00648310111d00d8068032418c088d0058028012208e0467083781b80d80680282000e106f03601a00a08003c41d80e806802c2000f107703b01a00b08003c41dc0e806802c2000f907a03a01b00b8d805c028013209404470028413c09c04c0242000ff07b03b81bc0be8003fc1f40ee06f02fa000ff07d03d81bc0beb805802a414c0a40447402e01600a90530292a01300900448218109f80f007683a81c80ccec05e02c015a0a40467602f01600ad0550293301580900468228109e00ed07503901980acd80608274132088fd07d03e41b80c1,0x12e1128a123311dc1185112e10d7108010290fd20f7b0f240ecd0e840e3b0df20da80d5f0d160ccc0c830c3a0bf00ba60b5d0b130aca0a810a3809ee09a4095b091108c7087e083507ec07a30759071006c6067d063405eb05a20558050e04c4047a043003e7039e0354030a02c00277022e01e5019c0153010a00c10078003c0000) else (0x12d03b01780b0057023005a3207602f01600ae04600b4640e805c02c01540880148e81d00b805802a81100291d02500a803400e006002e3a0440120050018008002c700b803b010007c03a014b001fc0e206102c013c0411802c007c032011003f402e01600a9052021f880fd07883041700b0bc02000f207303400e39c1700b005482901110007f83f41e80cd05dde00fa07903081240531802c010403a0190046082840c001e00e0063f41f20e806c03077c13c09c04d822bf81ee0e606b02db901580a805282136817409c04d822a3c05e01f00dc04001f00d0066f008003c81d80e206501c5e010007903a015c070017bc02000f207402f815c0717004001c40d806802780c23006102b80dc04001900a58010006102e015c0a00208c00dc04001900a004400f2e03700f806002f013002e3805c01e008003a014005cb00e206c01d80bc05a0248e01ec0b603c01000740291c03e818404001d00a0033fc19e0be04f826812c08eaf01f80be05a02b013803d7804001e40ec07402c00e2b007803001640ac0540245f810007f03d01d80dc05ebf02000fe07a03b01b807d7c04001f40f407403600f2f808003e81e80e805c01e4b80dc03e01800bc04c00e84012005001800480180096004001840bc0580280082c008003081780b805801058010006102e01600a00209401a007003001480980492c03600f006002d01500925803c01800b40540240064a00d003801800a4048008bc02000f207403401600717804001e40ec07403400e2fc08003f81d80dc05e01f5f810007f03d01b80bc03e8f017804001f00d005801d1e02f00f804001f00b003a3c05e01f008003e01a0074b80dc03001780a804c00eb802000e206e03601a00617004001c40dc06802800c2e008003881b80d805001847807c02000f806802c00e,0x14cd1476141f13c81371131a12c3126c121511cb1182113810ee10a5105b10110fc70f7e0f420f060eca0e8e0e520dee0d970d400ce90c920c3b0be40b8d0b360adf0a880a3109da0984092d08d6087f082807d1077a072306cc0675061e05c70570051904c2046b041403bd0366030f02b80261020a01b3015c010500ae00570000))))) else (if page < 21 then (if page < 17 then (if page < 15 then (0x58010007f030815c092020008f6a35781c80d40660326b102d01580a9ac40fe06102f8153e41ec0e806a83241711e02d813c07c03b010007c01dc08d5e07903081680b31e030816c07c03b010007c01d7c04001f40e206b02e00ee3c06102d80f807602000f805b811abc1c005f02d015003f1e02f00f807602000f807402d1e03f818407c02000f806801de00c004001d00d005002200e0060022fc08003f81cc0bc03e9401c40ca03801800a4011ab838a085dd805a02b0153a003800d40660320182e982b005974c150028bf60ae01765f064012344833809da2419804cd5c0cc0265f805600b2fc02a0051ab819c04edb60e003065c06001032e02e80758d016c036c680ae0175d105602a0058028bf40ac05400b0051b641c00da030016b7604600c205a01b8080032008e046af08c01840b40370100064011c409404600b003001480800320089d01ac0b603e01e00ec017c40bf047810007f02b808003f1e030815c07c037010007c035c08d5e05a02b0153811b0c1aa05a02b7e03c01d40e405e02c015a0aa0525f010007d03d01e40b803c8c016006e02000e806402d1c01e008003a01a00c80325c07f03580f806002f015003b8a0cd042df02e01640ae054029c12c08601b7101820419401c40ce03701800a40497c04001f40d806102a80f23807d02a80ec04001f00eca00e206501c00c0052026f807001e00d406603201825003701800b40520260045f010007d03a01c40d603b9600f006002d015004400b1c01e008003a01a008801620049018008002200e0064b409402a00d003801800b,0x123311cf11831151111210c9106510190fb50f5e0efa0ea10e3d0dd90d5e0d140cbd0c980c660c1a0bf50bd00bab0b860b610b3c0b170af20acd0aa80a830a5e0a390a1409ef09b00971093208cc085907e80791072d06c9068a064b05db0584052d04d60472044f03df03bc0365030e02b70260020a01b3015c010500ae00570000) else (if page < 16 then (0x71010007d03280c005a01baa802900c8028013d5cd63ac4047ac4027c409b019c0ae038017805a5807d03880ec05e02d01275638185f010007d03881980b803beac70303e81c40da066be02000fa07a030815407940070030010006402c014008803801155022005001800bc04001d0088023b51d00d5e17c04001f40e206a0330170079c403f81f4041c403e8154070024010007c03b7c04001f40e205b02680eefd17442500ac05400dc0600260044001f40f407402e00ec04001f00e80531a02b8150037013e362e882b8150037013d5408e00ec05a02b0100074034006c680ae05600ec0575f8120010e006082a01420600140078031d007803801900c005a02a01200500198d43880b00398180081c404001fc0f406e02b8098033ac41c0060e2046406002d012008003a0190065540148044014009cd05e02c015a0aa05266832415a099042f0235781fc0c205f02a7203201680ac054026012008a01200275638181fc0e206f03255400c8044014009d6065d0e28130091ab838a04c0244d80ce05701f00e006e032013007eaa004eaa04400a004d018008003201100776a35781f40e206d0334a0070030014808c0111802c00e0040019009f4003901680ac054009002800c004b002000fe06102b8140040019e806ed011f6a02d01580a80238e01f40b603b0100074033cf8ddb1801c00800320130047803901800b405902b0150090012bf02000fe06e0358178076037a081b00b804101780b404001d00676a35781a80cc0648003081780b005001c008003201600a554017804401e004d5e0e003001680ac054ed46af011c400a0030010004401c005e046af009f0235781cfb51c0fb501c80d406603201680ac054,0x13a71350131112f912e112c91272121b11a8115c1105108910160f890f590ef50e9e0e2b0dae0d6f0d230cb00c710c4c0be90b6d0b210abd0a980a2709e8099f09630917089b084f081007d1079f072e071606a30657060d05c3055004ec04c704880431041903cf036002fc028b024c01cf01900144011f00c800a3007e00660000) else (0x32418a0c104e826412d5f03200b005002500273f07f03f00fc07cfd07283341920a9e820f004801c00219781800900200042e9027812001e0085d204f026003c018aaa0e004c0180031da80d4066032004eaa83f815c07e01755507f02a00fc028e806082b41520a6e203841820b0e06023bc02000f207403401800b405402400e0030012be04b017608003e81c4076030016806fab1c0c2f817803e81e40ec07101d80e2000fa07403881ac07c03b01800bc01d4007803001000740340140088038019c00c0052026012008002200e0060022f012804001e40ec06801800a40117809402dc10007903280dc060029ba04001e808203b01b80c00540208801c40c2030010004401c008fc07803b81bc0d406402b008a000fa07402d80f807602a00ecb807c03b01800bc04c011005d800fa07103081600a002000ec780ae04f01f008003e0190075f80fe07903881b80bc03e01bc400e2061018007c02200e0064001fc0f405701b808003e01ab002000fa06102f016004001dbf82000f207603080dc03e0198f017807c03b010007c03a00e8003e81d00b603b01000740290006102c013407801d00a00463806102d80ec04001d00a4780bc03b010007c02c00ebc02000fa07903380dc0532c01d80c005a024008802e5807d03580ec06002d0124b00e206b01d80c005a024be02000fa07403580ec05b7804001f40f205701b8066f008003f81e40e806801bc600c205501c00800320088c00e004001900b004400bc407c82478808003f81b80bc03001780a803e00ee806ed03f81bc0c802ff407103580f80760300168090035d00dda1c404001fc0e206402f00b4053c409b01fc0ce03e01c00a402d1c01d80b404001d00c802ff41e80eb06e0334177ac41e0070ed46af03d81980c805602a00ee5c07103580f8076030017809b5881a80cc064b802000e2068033818409e0308003f81f80f1074034019c0cc05802b81591f04001f40d805c01d808003e01d,0x1676162d15e315a41568152914ea14ab146c142d13ee13af13701334130412ec125411d6115610d9105d0fe20f710f000e900e2c0dca0d670d030c9f0c3b0bd70b730b100aac0a4809e40981091e08c70870081907c2076b071406bd0666060f05b80561053e04c0047404050385032102ca0281025c01f60192016000fc00710000))) else (if page < 19 then (if page < 18 then (0x1c08d5e5540e204bc0c202f00f80778817c08e02000fa061012808003b550100071032814007803801680a6aa014009e03b0180074032011004d5409700f806e02f01500a40220048003e81d00c205e02d8140076020e046af08c01840b4037014806402355025003801800a404c024008802b811abc23006102d00dc03a01900b7102f011804001e40c202000c8022c20bb04001f40c203b0100074019e807c03b01800b405401f00e8046000fa07a03a01b007c03b015006af016007c02000f806402c00e00471025811c01800b404001d002f1010007f03881ac05e02d01255403e81c409a03000e8064023550250030014809803200a0037102480dc05a0290100044019c404001fc0f406701800bc05b55022004f02480c005a020008d54088014009e02d014808002355023005801b808003200a0044b80e206701f00dc06002f0157f83c41d60de0680304142041be047010007d02d80ec04001dbb03f81e40e203b01b80bc0533b01800b405402000e8068019f00f007503501980c80540117c03c01d40c805a02b01500251c01e007c03a014008802e5007102480e0052024008eb10e205fc0c205400e8066e0080038819c0a002f014ca006e03001480900320079601b006002d01200740236004001840aa04900e8047f81c007e03501980c80609600f005e02d01200440172e03f819c06e03001780aac008003081540a001d00cc700b803b010007c03a00c8e00ec04001d00a00440177003e81c40dc06802800c3fc1e20c105e02dc160040bc02000fe07903a016006f7803c81d00e206102480e23005801b808003e01900a5f010007d03601840b603bbe02000fa074030816c0771802c015c06e02000c8053d81dc0e7067832416e0a9c005a02a0100074034005be02000fa06c02a80775783800fe05f02a007eec1600ad0520274117c08d5e06102f815003f18030815406e01f00cde00fa07903b01600832c03e819406002d0154600b004100e806402dfe0fd06082dc160040bc01fc0f2068030815ef808003e81e80aa01d,0x177517021691161e15ab153814c8145513e2136f12fe128d121e11ae113f10db107710110fab0f490ee50e7f0e190db30d4f0cec0c880c250bc10b5f0afd0aa60a4f09f6099f094808f1089a084407ed0796073f06e80691063a05e4058d053604df0488043103da0384033002e6029a0251020501bb0171012700dd0094004a0000) else (0xd62073cb812e05d02b815806e01f00c001d1803c818404001900b0022000c105e02e007e021b802000f20710370140060029bc03e01c008003e01900b005001c00888018409a030016808002200e8003081780b805001e008003a01a00a6ec0e281680ad1e02f00f804001f009d8010006102e016009e020e046af02f815009e01f8f018409e03e010007c03400ec680ae0540104063f20f107603401920c105847807c02000f804c01dab838a05102780475707141abcf80d406603276b076037018207c03c6b032e87141980c89b02d80ec03e01d80e006e026f7073830417c0af056823b58197438a05102780475707141cbac0cba1c5002ff83f41e80dc06082ef58197438a085c6c5f905b02b808203fbc02000fa0790340160071a20cd06282f01600ad05268832418a0b805802a41490007e83d01e20d1066831417910038814005202000c804401d1c02e008003a01a0066b032e87140ab40040018408203e01c00c003b1802c00e004001900a001fc01c00c005a02a010006402c011002c600f205501b808003e0199700f807603001780b404c00e9600ec05e02d0120044017ab838a005d6065d0e28356ec1600ad0550290119dc0e606f03581a00cf065032009d2c03600f006002d0148033a01c08d5e17e04001fc0dc06402f015007c03be806082e015a0a9037014007c030017808002200ebf45d1076030415402c01458010006102a814008a020e800e003881bc0c8060017ca00ca04501c00c0052026c680b605702a004fda8d5e07f03881bc0c9abc1fc071037819005fd58e060e607201980c9c08d5e1c408f01840b4054010007c01d0007d03d01d00c205802680f0040011bc046016e08003c816006e02000c8022000e206e036014007803001680900196e08003f81ac07803b01b80c005e01a9203c01800b4054024010004401c00ce406402d01580a802c0140094024004,0x15b815a0152d14d6148c142813ac134812cb1299124f11f811ac1148110910b31069102a10050fd30f870f480ee40e8e0e420e1d0deb0da20d700d240ccd0c770c210bbd0b590b0f0add0a790a2209a7095008ec08950870083e07f50785072e069405f00597054004e704900451040503b9036d02ed027001f2017500f8007c0000)) else (if page < 20 then (0x702357955023c11c03080f807601f00e8046fc07f03d01e40c205e01f00def007d03c81d80c205801bca006e02f0148090022008be02000fa07103281700797d05b82000f207402c00f006e03201000640290006102c01540a003c01000740191c030816c07602000e8033880c10580282000e206c03401400780300168090019c08d5e11e030815007c03b00f807402dc507b02e016e0b2053025a000fe07903a01b80d005e01f00df8183c00e11d03a00f007002300a6b10b003e010006102f01680a0020aa81c40bc04b023008003c818406002d0100064023820b805682a414c088e0607203501980c90007f03e41e80e807302e016dc80d4062830413a09a04c8258109c401f807eaa011403a011006801a000ff07d03b81bc0b79601b007802d01500900230007e83d01d60cb05e6b032e87141cbd80e807283701b00d506255408880f807803701780b40540110054400c2049018006402200eb802000e206502800c004bac41f006102d01640a9d58e0606f032013c05fd58e0614e06701b80c805e028013c05602700765d0e285801c008002f01540414003c818408203e01e00c0041ac42020c103f01c25803c01780b4054011002c780c205e01f00ec03e01d00b4400e2061018007402200c0045d004801b80a004f01f00dc05e0290100066e802400217481820a100f00700315541f80ac03e00b2aa838013c06000f55507002a00c0028ba009800c76a2d381680ac054aaa0fe07001f80c174013c01eba009c00e5d02d3808ae916a40456a413c02200f5d22d3827804401e8003e41e20e806c03401700b0bb04f826c10c084bf0128054026012007903880c004df20e106082f81780b00504001f40f406501d80c005e02d8003e81e40ae037010006402955038812f01800b403a019008cb80fe06b01d80dc06002f014dc010007103701940a0030,0x154b14be145a140313ac135512bd124d11f611c6114910c9107210020fdd0f930f200e790e300df10d8d0d1d0cfa0cae0c640c0d0bc30b910b3b0abb0a640a0d09c1097508db0875081107d2077b071706b30626060105b50576053704f804d3049404550430040b03e603c1038f035002ec02b0023d01e70184012100bb00570000) else (0x2e008003881b00d006101780478817808c02000f206803080800337004001c40d806803080c00234007c03701780a8052020008803801155038812c09400b4052026008eb03401600a004f026012e091c905b82a012002800f0070030010d6216007c02000c205e028008003b97c38a041e283ac1b60bc05d82c815409acbe1c50480106000fa074036013404001d00a0046e804701820a103e816c07601eba00c1050827806e01c00be783341600ad0500244109f80f9078030408203001055507e03800f8060e203b81600af0470212e8030414201c00c5d0060828403c01cba00c105080780315541c00ae03000baaa838015806001657827c11e084afc0239f048823c109d80bb05802b4118086cf04f823c1090007f83901a80cf05f02df2415208a044d7e2aa804a2810c084d6217e04001fc0dc06402f015007c037cbe0c1020d7027812008402780b802000f0026b10bf02000fe07d03701900bc05401f6b10e283e40c205f02a7e83e41a20c906283075885f81a808003f81e40dc06402f015007d7804001e40ca05802280e22005001780a40400110070022e008003881b80d8050014c001840bc05b02800ec04001d00a4b80ce04f01f00c005e0290077c83c41d20d40660314109b0838a0d4e283fc1f204ee806ed03881a80d2029e204780c205b00f80671a07102300c105802a40c205501f00b403a019008f101fc0c105801f80f005a02b0152f008003c81d00c205701b8067880fe06082c00fc061014807bb517403880c1058018405a02900f00678811904001f40c2030014809804001d004710100079034016005202000c8050011abc3880fe06082c00fc078e20304160091bf45d105602a004bc409b01a40ce03e01c005b5783800d406603201825c06e01f00bc054026008c001fa0f90758370179da8d5e07203881b40cc02d,0x152214be144d13e9136d130712a4123411c1119c11381106109610300fd70f810f2b0eec0ea20e630e240de50da60d670d380d200cf10ca80c790c220bf30bce0bac0b2c0b070a970a1709cb098208f5089e083a07e30773070f06b906940664061805ce052704b6045203ee036e02e30265020c01dc019d014600fa00a300590000)))) else (if page < 25 then (if page < 23 then (if page < 22 then (0x55408e00ec03a01a00c804400dc40bf04b810007f03380c005f0006102d814007801f00e8033901800b405402000e80680191f01800b405402000e8068019d406002d015008003a01a00671026c07902b80e004c01f9400dc060029012003c00f1c01d808003a014007802ef008003c81d80e806100cc700fa06101000740340148e01840aa03c0100074035c408e82000fe05b010007e000fd07c83bc1c80c9060c001fe0fd072035019e0bee2047804001f00e804400f7804001fc0f206102a80df880c105c02c013c09c04c4001fa0ec06e028013a08c8e01f40c202d00e8068023bc0bb05b828013e08e0424400c204d018007402200eba00d5062830417609f00e6d830417c0bb05902a80837e03f81f40c204f01d80beaa071006002f01680a402355038811e00f8064022009b801e40e206c03080a4023c409701ac05e02900f80478811e00f806402200bd5e0e003c81680b20198e017007601f00e80665006801780a4022007d5e0fc03881b40cc02dfd07083781920c1048e682ec1600ad052022e3803b00e806402200b8e01840b603b00e80678812e03881ac05e029bc01f40f206102b80df8812e038819c05e02de200bc05a01f00e8047a083c01c00700306082b415208f04274030415a0a904455507803800e0060d5e0e00398182020f90788047ab1c0caa812e038819007c03b01800bc01c004eac70304001f40f406a03300c005a0240064001f40e807103080b404001d00d0047b587101fc0fc01071007e02fba002d0128048014006bc02000f207603681940713a035816c07c03c01d80a803fdac3880f106082f0160020cd05e02c015a0aa054df805602a01200318003081780b8050010007403400ce2058410007d03a018407002000e8052f012804001e40ce03701800a6e8155427411e02d80f807803b010007c02d760b005782b414808c,0x155b14f51491142e13cd1369130712b01259120211ab115410fd10a6104f0ff80fa10f4a0ef30e9c0e450def0d980d3f0ce90c920c390be00b890b320ae80a9c0a520a0809bc0973092a08e00896084c080207b8076e072f06f306b7067806460616057c04ef04720433041003c4036d030902b00267022801b8013a00d600490000) else (0xe046af2aa071010007f030814004001d00c8046aa02000c205502800f006e02000e8064023c08d5e5d02aa07101820b003f81c40c20500148074032011ba0554088030414205001800b4022008e907382f816e09804a8240113978afe0a10200088038018aa81c40940460070030014808003200a0034001fa0fa06a8314179ca0c505e02e0164094cba1c507281579019e0be05b82c015e0848e017009a03b010007c03a011aa81c408e00e005a02b014808003e01d008cb819e05102780f806002f0137402c01520a60447602c015a0aa0465d008c02701300380100058011cf838a06a03376a3a09abf2e87141c006a0330182aa04780bc03b01b808003e00e00255504c02400300120085a82aa8240024010e046af0e202000fe07903081600ac02000c8023811abcaa811e030815006e02f010007c009c08d5e5540e2047023006101e00a403a019e046af2aa071023006101800b405201d00cdd008f030414209e02f00ec06e01f0074001e40d006102f014005202000c8046aa0140078038018007c03a01900880137017806e03001780a404001f00c803b5885800fe07d03081500a00490228082f011805b82000f205801b8094040019dc05001f00ec05e02d010007402200e8c82ec0dc03b01800bc04001f00b003b8817e09702000fe07102f00bc01d55038816102800c005e02000f8046aa047c0dc03e01e00bc05a02a008ff03b01c40dc06c030813c07c030ed46af09401c40d403801780a40114009e037018007c0320140088023b5071026c07f035019007002f009ee02800f806002f016808002200b8003c81d80e8058010006402c014e005a029013008003a0110070022f012804001e40ec07101800a404d0007903881940a003c01800b40557e04001fc0f206e03080dc03f7e04001fc0f205e02d80ec06fdac3880f106082f01700b00105540b0817807c03b00f8074023ac438817c0bc01f40f20710325800f2071030816c0b005001055408e81b00c204d018007402310038818406001d008803000f55038812e09400bc05201100355409601b0076030016803000d4007603000e806402200e005c001fe0fd07703901bc0d405f4001fe0fd07d83e41de0e405c5001e00c003e01d00a0044017c40bf047810007f02d808003ff40b603e01d80a804001d00cc001f40f405501c00c804801d,0x1ac41a2a199d18dc185c17f917a0171316c91680164e15f81594150714a31467142b13c51393136e132212af12631224118a10fd10700fe30f630ee60e660dea0d6a0cec0c700bf20b810b0e0a9b0a2c09b9094a08d7086807f8078a071906a9064505e1057b051504af044b03e50381031b02b5025301ef018b012900c500630000)) else (if page < 24 then (0x38803dcbe0b805802a414808a03c81c40d37e04001fc0f407903880f806e02fed4687078038019808003f80a4040019008dd2060828412001e00e00437687101fc0e006082c00fc02900f7101820af054ff03d01e40c203e01b808003e01a00b5f80fe07a03c818407c03700ff1015a0a9048f101600af054f101820b80580278138097044c7807c03b010007c03a0160076ae067027802200fe204001820be05e02e016110027813406002d010004401dc404e8264123b40d906482678181f40f606603200efa01bb438812e03c81dc0dc06401800bf8812e03700c005e02d0136b10bc04a01f00e003880e00600290130067811abcaa81c4097818407802900e80675785c01f008003881b809e04d01800a6e8155025c11c08c02ec16e09c04c01b807c03b01c00dc06002f0100064023740aa81c4094047023009c04c00f007003001580a4040019cbc6362fc82e816c08003d010406002a0107101cc0de06783341820be05802b41480988003c81840b805502800ec04001f00ef283241700b005682a4133ca0c905c02c015a0a90457101800ae03c010005c010f2071030816c0b005001d808003a01488014006002d0100074022008dda0f80780380102041e7e0fc07c03c0102041c105682a4083820ad05482000e205002780f806002f0100044011c50780380198090028813f4383c01c00ce066014409d74013c09801b805f81197438a05a02b70235797402c00c105082000c205e02b014003155023805b02280f004001d00c8050022006e705f02e016e0b204b00dbab1ac438808003e81e40e206e03681400610007d03a01c40d006102680f0061d58e0617004001f40f207102680c005e011e203f01f00e006082c0152078038818004001edd85540e2027013008003e81c406002d015008003a019008df810007f03b01c40d603e01ddd02aa07101820a103881b807c03001780a404c02000f00475785e01c008003c81c40d406403001680ac037bc02000fe07902a80dc033d001c0060011eb10bc03e010007403881a80c8037ed46ed07801c3b51abc1e0070d621c40b881f40f207103247007602000f80740220058c00e006e02000f8064028008e061c40bc01f40f206403080f803e019008f0235785e02c008003f81e40c205802b00dc04001dba05540e205841820a102c007002c011,0x1aa21a8c1a1919a8191b18c2184f181f17a3173f170f16df167b161715d81581151d14ed14be147213f2139b130e128e120e111910580fcb0f400ec30e6d0e170dc00d440ce00c940c480c190b750b1e0ac50a860a4709ad092008ca083d07cd074006a805e7058304c2042803d1039f032c02fa02c8026f021801b4012700800000) else (0xe8070235787102c208003f81e40c2058017f02357871010007f03c81840b603e018808003a011d621c4080830410007d03c81840b4056028008003bc407803341820b005782b40c2028008eaf0e204782020c1030816404001f00cf02357955038816103080a403a019e203c01b00cd06082c015e0add606870e203c01820b005782b40fa06102eeb034387101e00c105802bc15a0710308144021c407e83041600af056f101d80c105802bc15bac0d0e0fd05802b415401d0088037811abcba05540e2030414207d03c8184038011e046af0e205f023c08003e81d00d8061010007fb817c0bb05802bc15a0a6bf01c406082c015a0a9e203f01ca0c105802b4152095e203b01820b005682a412bc407e03d41da0e606082c015a0a9e203b41cc0e406082c015a0a404ad550e2030416007c0380183b51bb42020fc06081f00f00720387603041600ad052023376004f8811d078038010007f03c81980c0030014809002200ae204741e00e004001fc0f207003301900c1d043880fe07e03800f80600107100a203e01800bc054029010007403401400880278807f03c81c406002c014808c03a011e204e80fe05b0150077811abc3881780b004700fe079038818403a0110065d00e203c01820a103f81e406002d014808c03a011fe07802b015007e03c80e006002300e8046e807101fe0c105081e40c202300fce80fa05b01f00ec05401fba01c40be05802380c105082000fa071030815402374026e0c105080f007003001680a40460118e00f005a02000e80680320119600f006002d01180740232803c81c4070030014808f8807d03c818404602000e8053880c103081580a80230100074032011ed41c409603040fc075038008c03a011e203040fe06102a008c04001d00c8047f81840ae03e01b808c04001900a4001fc0c205702800dc04001900a70235782000fe06102d01500a00370100064029c406081f80f0071030815404602000e80640237403880c105081f80f2071030808c03a019008f6a0b002000fe06102d014004602000e80678807f030816c05402000e8066000c205e02d814007602d0100074023c404001fc0b602a010007f8813a02e816c07c02aff07583901ae0cf05f02ec16fc506b82f81700b7059029806dabc1c007d02e81580a801dba01c40600104043ac43880ff07883bc1c20cd03e81e80f2041be02000fa07a03c81340798d8ba21c407880b805955038812e094044006002f014808002200c8800c0040017008803000f5503880c905802b415209d045022000c004,0x1d101c831bdc1b351ab71a3719c4196018d3183917ef17a51732169815fe15a8155c14f814a1143013bf136612f312aa129211e0115510ef104a0fcc0f820edb0e340daa0d370ce00c390bac0b480af10a9a0a3609b8093808ba084b07db074106a9060f0582051e04a1044a0400039d033902e002a1021401bd017100e4008d0000))) else (if page < 27 then (if page < 26 then (0x1dac38810106081e0041c407c8384180011ee072030417c0af0568238109c80cf06082f815e0ad0427e83b41cc0adba01c400f0070021c0cba055503501980c9c405782b4123c407f03e40fa020d5e07203501980c802200500180090007c83841bc0d00668283fc1de0e4057f883bc1c80afd406782f814009f04d023b5019e0be050027c13a084e106f835019fd40e405b82a414fcc0e406683041760ad054f4108083040fc07203876839819a0adf1077839019fd5c0e5da8e82072ed473f07801c80e1fe0f10778393bc1d20e4055f7839019e0afdf06a033c13fb40d606a7503981c9c409d01b40d603e00d55409601b0076030016804400b7804001f40f206f03380e006f2801b80c00520260088016800f006002000e806802e011002f100e2031008f101f80f4073030415a0aa054f102e016009d02000e206b030816c0a003e01800838811d05802a40f207402c008003a019e200cfb41cff880b805802bc15a09f0477101ce0be05c02c01520a404b6b10e205e010007903401840a802000e8067880b004f024005c02800f0043ab1ac438817e0bc02000fe079038808003e01de203fc19a0b005782b7880ff07e03c01c80b005682a413c09c04cf1016009804800b805001800871018203101668832e82e01600ad05482280f2071034eb10e2040418208003e81e40d806803080f804001fd621c4080830410007d03c81c40c2050010007f5887102020c104001f40f207103081680ac0500105fa2e887101fa0c105800b00519743880fc07803041600a904001e40e006101780b003e0110077101cc0e506082c015a0a904e7101fa0c105802b4153da8b4e06102d0164033c0c3880c105801c3811abc38808003c81c40d006102f01600a002000edd20e203fc1bc0cd06082c015a0a904001c40c205c02c0074021fe0fa073837817c0b805b82c01560a90526af0e2030416007003501980c8010,0x15d9158d155014ed14971468142913dd13ad137012fd12a61277124811f2119c116d113110db108f1060103110190ff40fb50f860f570f280ef90ed70eb50e6b0e050da10d4a0cdb0cab0c470ba20b240b0e0af60a9f0a3b09ae094a08b0086607db0777074706c70620058604df047903ab034702fd02b1027201cb00fd00730000) else (0xe046af08083040fc07d036819805b2803400dc060029008801fb515540d4066032008801400600271023c0fd06082b414207003080b8030011e203c41820ad0176362e887101fa0c101700b35783e00e206a0348198053d58e0617c04001f40e206603080ec03bd58e061c40bf01fc0e2064030807ff41f20ec07403241832006a03301900440100050018009ac438808103c81c78817e04001fc0f207103580fa5803b01800b4052011005dd008e030414203b0100060022005bc02000f20760308154071550388110038818404001d008803800dac438817c0bc01f40f206102a4001fe0f107083641a00ce06603041600ae048e082ec16e0b0010f141fc0fc06d03041760b704d6702b813c090047ea83041640b1052010704082021d706282e0140099042e5d0e283f819c06f017c001c20d4068033c1920a004ee870e2833819806a033013afc83801a80c105d828013e08e042010406de00e003f81bc0c8060017eb10b882000fe07903881b80c203e01bf883901a80d106282441090007c83d81b00d4068833018a0b80425a8048013c05e0120078013841be0c104fe362e8871016009102080c62002f014808003201100700338a0fc07c03501780b805902178a051020003e3a07301e00e00480148003e41e20e106f0324141bb0aa81c508f017807c02000f806401dd58e061c407202e01600a904001fc0f2071034819005e02dd6217004001e40e206e032014006002dbf20fe05701c40de064d620fe03881bc0c91c030816c07602d00e8047b59a1c38811e0780304100079038018403e01d008f6b343974038811f07803040e006100f8060023dace046b0343974038811e06082840c202200f80600237e03880c101600a31a15503880f106081fc0c003b01b8074034019008f2033c17c0b005782100740360167f839017c0b005782a811dc407f83f41e30007e83e41be0d405e02e3781a80be05d828013e08e0427101fe0f9060f1018009f04c8246000f1072035019e0c506082a4109c407603901600ad054ea033c17c0a004f8264109fe0fa07b03901a80cf05f7102020fe07803800fa020,0x184817d5177e170b1680164315ea15911511149e145513e513a6134212eb1278122111a1113b10a3106710030fc70f7e0f5c0f130ec70e630e0a0d7d0d270ca70c510bd30b7a0b4b0af20a8e0a2a09fa09b0095908d908180798074c070d06b6060f057504c1048203db036b031502e5028e022b01fb01be014d010300ad00570000)) else (if page < 28 then (0x71410204e8003c41dc0e4068032418a0c1056dd008003fc1fa0ee072035018201e8003f41e20ee072032418a0c1048eed07f03f01c0081020eed07f03c01c0081020c001fc0fd07c83901a80cf066032418a0c10276ed07f03e01c0081020c001fe0f1070837819a0c506082475885f82f00fe078038010007903200f806ff20f107703401920c10586b10a081f40f206102080ec06fc502700c6e802d813809801f00e006e032013008002c008d0062830416009f04882230415c09002080c7901c20d4068833c18a084cba1c506a833809d7e018209002080c6000ff07e03a81c80be05d02c015e08ee283fc1fa0de06082ef8807101880bf5881840be05400ff1013c09004001f80fa07103701a406002f00f00438811d04001fc0c202b010007c03b7d03e81ac0c205b01f00ec03fc4060826012007d03c81c40d606102a80f80600180085d00e203040fa07903881ac0c201fe805d12bf155038812e09603040e006e01f00c005e02ddd85540e2030415e0300168088040019008802b7615503880c101800bc05a02000c804401c00aaa81c4038018006002f016808003a019008802f761740aa81c408f046018202000c8044010007aa81c409780c005202000e8064023da81e0070011f102f20c1ba003b016809403a01b0036af2e9071025c12c07002400e206001800bc05a010e806ed2aa071025c12c01800bc05a011bf45d10e203040f807801600a3811abc2e008003881980c805001800bc05a02200500180091002800c005e02d0100044017ac40f207103501a7589740aab1e01f00bc04001f0098046e887101e20c103800b00517e8ba21c407880b00517c04001f40f207103080f005a01de203f41820ad054df80e20304050010d621c408083c0182060e205f810007f03c81740b78d8ba21c406080b80517443880c104880b0051ac0d0e1c40b8030415a0a904f827011807103080c005f55022007103080c003a019008802800dda8d5e5d02aaeaf0e203c018209f0380180041bb43880c105801c00c1ac43880c105481c2e8871018207001700a2fd87101820700176362e8830416202e0165f00fa07a03c818407801d,0x18a31880180f179c172b16df169315fb15af153e14b1145b13f513d2133812e212a61250121111d21154110a10da109b0ff60f850f210e6f0dfc0d480cae0c140b7a0ae00a6d0a3b0a1809bf0918089808320771070d06ce06a9065205f905ad053c04ff04c00474041d03d1038502d10251021f01b9016d012e00e200a300570000) else (0xe204a41820be05e02ec16009003f8158081da823811807001800aa03c01c008003a019008802800ddac38812906082c38185f010007d03881980aa03b00ef102520c105801878185c010007f03c81c80e206a0320140061c08d5e1c40be05e010007d03c81840a9d00e045d10e205f81820b003e01e00d206102a71025802f016809003a011c6c5d10e204b01fc0c105801f80f8061012007803a011ed46af0e205f810007f03901a40c806102b8153b51bb42020c105e02dc16007e03c01c0080011ba40c1050824003c0180086af0e2030416007e03e01e2f808003e81e40c205b01dd54011f6a2bf830414204000e0063b51554120010aaa1c408083fc1820780386362e887101d80c105800b8059c403880c4053abcba21c408c030416007c030807c032008dda1c406082c00f807803901c3a01bb40fe07103781a4053c408c02000fe06102d808003a0190046af0e204601820b003e8184032008bf45d106082000fa06102d80f807602f014008003a019d605d10e203fc1820b003e81c40c205c02d80bc05001900880235787101820b005481e00e407001071025e0c105481e40e206b03080c005e02de205e023008003c818404a02000cf6b08083040fc07ce20380182090035818005a010e204e80fe06b016806b88101070030412007803000a4021c0c38817804001e40e407103500a404fc40bc04a010007903881600600290127030e204a018207d03901c40d403001480835787102e20e004001f40f207203881835887100fa07903881b80ca030eac7030e205840fe07103701840a003000ff0235781f40c205d02b6701f407bac40fa079038818409a03c01800bfa007101c00c103000bc05202000e8047b5871019e0cd06081f80f9d041fc0e003f0183a087101e20e006082b40fc060e203c01c00c1038018005c02c008eae2aa07102380f106080f803a01a00c8047880c1038013005c02c0140046e8071018209803080a404c02000e806402e0110077101820310148046e8027013006102d80ec0700290100058023c0c1e008003e81e80f207203701980c803c0148047880af0548246c008003081700b005000fe5d0e283301900658e00f004001d00980323005502280e004001900b554094046006e0300148098040019005702357858010006102e014008a02000fdd004f02700b601b,0x1ab81a2d1979193a18c7188a17fd177d16e3168c15d8153e14a4144b13f2139b1383132a12f8129f12391209117c111610bd103f0fcc0f180e4a0dd70d4c0cdb0c9c0c380bee0b7d0afd0a7f09f20972090c087f08330811079e071e06c50686062005af052204be041703da034d02a60276021f01e00196013f00bf003f0000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1855 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<10158 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank) i else 0x100000000000000000000000000000000000000200000000000000000000000002580100000001000080000000004000010000000000000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<10159 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<10159 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<10159 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<10159 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<10159 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<10159 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<10159 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<10159 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<10159 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<10159 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<10159 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<10159 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<10159 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<10159 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<10159 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<10159 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<10159 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<10159 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<10159 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<10159 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<10159 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<10159 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<10159 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<10159 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<10159 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<10159 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<10159 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val)<10159 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 63, refAt (1792+i.val)<10159 ∧ rawSeed (1792+i.val)=rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1855) : refAt i<10159 ∧ rawSeed i=rootMask (refAt i) := by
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
    · by_cases he21_25 : i<1600
      · by_cases he21_23 : i<1472
        · by_cases he21_22 : i<1408
          · have h := seedPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
          · have h := seedPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
        · by_cases he23_24 : i<1536
          · have h := seedPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
          · have h := seedPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
      · by_cases he25_27 : i<1728
        · by_cases he25_26 : i<1664
          · have h := seedPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
          · have h := seedPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
        · by_cases he27_28 : i<1792
          · have h := seedPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
          · have h := seedPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<10159, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1855) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<10159, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1855
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4ab0040c1c5c0103053f0040c1294010304ef0040c27bc010309a70040c08dc0103086f0040c0f740103053d0040c102c010307c90040c14dc010305330040c14bc01030be30040c0d0c01030d590040c36e401030cb10040c2ffc010305410040c0bac01030d0d0040c0b9c01030aa50040c297c010300810073c039c03db042b00f6c05a403db048100f6c290c03db052300f6c07b40407005d0101c02a4040701e90101c278c040705710101c1c24040705b10101c2204040709f70101c2664040703310101c068c040700db0101c037c04070e570101c3274040708d10101c1c3404070153059f407b6090201ed80b4807b6085601ed82dd807b60a8601ed8255807b60e2e01ed829f807b6094a01ed8277807b60f9201ed829b807b60a6601ed8297807b60a5601ed8293807b607ba01ed829e807b6081601ed85f1807b6068601ed86ac807b6141a01ed8658807b617fe01ed82a0807b60cda01ed8360807b601c201ed8440807b6160201ed80f3807b607ca01ed84cb807b616a601ed8362807b61cf601ed867f807b602a609f48073c16ec01cf05430073c12ac01cf07170073c14fc01cf04a50073c13bc01cf0be30073c0b9c01cf0a5f0073c0bac01cf0aa50073c21bc01cf03dd0073c01fc01cf03430073c356401cf0a0d0073c36e401cf0bff0073c14f401cf078d0073c1d7401cf05350073c159401cf05310073c218c01cf07830073c14b401cf0cff0073c14a401cf04790073c149401cf05ef0073c26b401cf09990073c32e401cf05230073c290c01cf03db0073c10dc01cf0cd50073c1fbc01cf0a690073c1d3401cf00e700f6c30d403db074b00f6c318403db0ca300f6c1f6c131900e784318039e0a4a00e784cc8039e0a4600e785218039e141a00e784d68039e1b7200e782dd8039e0a8600e782558039e0a7e00e782528039e17c600e786ac8039e0f0600e7867f8039e068600e7829e8039e08f200e782f78039e081600e786588039e17fe00e782a08039e00ba00e780f48039e0ae200e783cd8039e0e1200e780038039e19e600e781f98346a010303dd0040c01fc010305bb0040c150c010304ab0040c14fc010304a50040c2f8c010303430040c3564010307170040c13bc01030bff0040c15040103053d0040c1e7c010301df0040c0584010308370040c07a4010305b90040c193c010307230040c1dbc010304030040c068c01030b9f0040c1c3401030c9d0040c1c5406f9007f82dd801fe0a86007f8255801fe0a7e007f8252801fe17c6007f86ac801fe13de007f838b801fe09de007f8506801fe17fe007f82a0801fe0a7a007f8040801fe00fe00e7873a8039e1cf200e783c18039e0aca00e782cc8039e0a6a00e782988039e0a5a00e782948039e0a4a00e784d68039e040600e785c98039e01ce01ed80f681c4614ae0711820581c4607ba0711855b81c460d8a0711873d81c460eba0711853381c4600aa0711857f81c46133e071181738297a03db00e700f6c2e4c03db020300f6c283403db05bb00f6c150c03db04ab00f6c1c5c03db053f00f6c129403db04ef00f6c39d403db0e7900f6c1e0c03db056500f6c166403db053500f6c14c403db052d00f6c14a403db052500f6c26b403db01ed0388c020c0e2300810388c2f8c0e230d590388c2ffc0e2305410388c27540e230b890388c2b840e23004f0388c1c440f4305c503d0c17dc0f4308c303d0c002c0f43068b03d0c0f8c0f4308ad03d0c112c0eb9071183c181c460aca071182cc81c460a6a0711829881c460a5a0711829481c460a4a0711862881c460686071184cf81c4614860711817381c460a460711852f81c4613320711838881e86119a07a08073c2e4c01cf02030073c283401cf05bb0073c150c01cf04ab0073c1c5c01cf053f0073c129401cf04ef0073c39d401cf0e790073c1e0c01cf05650073c166401cf05350073c14c401cf052d0073c14a401cf05250073c26b401cf0c510073c039c126300830498c01fc12630d590498c27bc12630bff0498c15041263053d0498c296412630a5b0498c2754126300390498c207c1263099f0498c290c12630a830498c3434126305230498c1d74126309990498c24c406e1081f829e8207e0816081f801c8207e103e0ac585628358e0b320d63829a8358e0a620d6382968358e0a520d6382928358e15960d6386df8171217270a0d05c9c16ec1727054305c9c12ac1727071705c9c14fc172704a505c9c13bc17270e7505c9c39e41727078305c9c15941727059905c9c14d41727053105c9c14b41727052905c9c1494172709ad05c9c31441727008305c9c01fc17270d5905c9c27bc1727053d05c9c10bc17270cd305c9c2e4c1ac7099906b1c148c1ac70a4306b1c358c1cff0a59073fc296c1cff0047073fc2b2c1cff040b073fc2b141cff081f073fc36fc0b890d6382dd8358e0a860d6382558358e0e2e0d63829f8358e094a0d6382778358e1cea0d63873c8358e0f060d6382b28358e18a20d6382cc8358e0a6a0d6382988358e0a5a0d6382948358e0a4a0d6382178358e19a60d6385c98358e13320d6382918358e14860d6385068358e135a0d6380418358e00fe0d6380408358e1ab20d6384f78358e0a820d63829e8358e1cfa0d63852b8358e1ac60e7f84ea839fe008e0e7f82fb82f9a1cfb0307073ec15041cfb053d073ec0c0c1cfb040b073ec01041cfb0ab7073ec1ee416bd020385068080e0b76020382a18080e09560203838b8080e0a7e020382528080e09de0203873a8080e1cf2020383c18080e0aca020382cc8080e0a6a020382988080e0a5a020382948080e0a4a020384d68080e18a202038101839f601060e7d803f839f601020e7d85f1839f606860e7d86ac839f613de0e7d82a0839f60a7a0e7d873e839fe085e0e7f8396839fe19a60e7f852b839fe14b20e7f85c9839fe08160e7f81ee839fe00820e7f855b839fe13320e7f8362839fe103e0e7f8291839fe148605c4873ec28341cfb05bb073ec150c1cfb04ab073ec1c5c1cf9) (ReplayFast.packedGroup 4 0xf6c14f403db040b00f6c0f7403db01ed0327c11cc0c9f04030327c07fc0c9f00e30327c027c0c9f053f0327c150c0c9f0d590327c1f940c9f0c570327c15040c9f00f70327c01fc0c9f05bb0327c12ac0c9f04a50327c2f8c0c9f03430327c1c5c0c9f04ef0327c28340c9f0db90327c2ffc0c9f0b950327c359c0c9f047b0327c080c0c9f05af0327c037c0c9f01e30327c1e340c9f05350327c14c40c9f052d0327c14a40c9f05250327c26b40c9f0cb90327c2a140c9f0d1b0327c00540d35020385038080e13b60203829a8080e0aca020382988080e18a2020383ae8080e0a5a020385218080e188a020382948080e0a46020381f48080e0a4a099880f6c07fc03db05bb00f6c150c03db04ab00f6c14fc03db04a500f6c2f8c03db071700f6c13bc03db0d5900f6c1f9403db0a5f00f6c0bb403db0c5700f6c14f403db054100f6c03dc03db034300f6c36e403db0bff00f6c278c03db00e700f6c14d403db053100f6c14b403db052900f6c149403db099900f6c148c03db0a4300f6c10dc03db0c5100f6c0d9403db056500f6c071403db05ef00f6c359c03db06d104ed4039e0a7a00e782a08039e01ee00e782dd8039e0a8600e782558039e0a7e00e782528039e17c600e781a18039e1ab200e7838b8039e09de00e786dc8039e0b3200e782b28039e0f0600e7867f8039e038a00e782f78039e1ace00e783688281a010305bb0040c150c0103))
def a0 : List (Nat × Nat) := [(63,0xe204a41820b0), (64,0x5550e203fc1820b0030015803c01d), (115,0xd5e1c40bf030416007f03a01c40c0038), (246,0x155438811d06082c00fe079030015803a019), (257,0x5550e204e81c007f03901a80cc06403001580a801d), (1039,0xdd85540e204782300c1010007c032011), (1854,0xba05540e204702300570100074032011)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x367872880d9e028e036781b380ed60e5203b583df828aa06cf05bb01b3c150c06cf04ab01b3c14fc06cf04a501b3c2f8c06cf0d5901b3c33fc06cf078301b3c149406cf052901b3c14b406cf053101b3c14d406cf078501b3c166406cf0e5101b3c051c06cf05cd01b3c14dc06cf053301b3c14bc06cf052b01b3c0d0c06cf0bff01b3c14f406cf042701b3c054406cf09f301b3c23cc06cf001506d840d860a7a036182a080d8601ee0361820580d860a7e036182a180d861ab2036183c580d8618520361829a80d8610420361829880d86000e0361829680d860a520361868d80d86143a074880f6c0dc403db0a0d00f6c16ec03db054300f6c12ac03db053f00f6c129403db0be300f6c356403db0cff00f6c396c03db008100f6c07b406c303cd01b0c343406c302e701b0c396406c3014701b0c0d8406cf052301b3c0d9c076b099901dac30841859036782dd80d9e0a860367825580d9e0a7e0367825280d9e17c6036786ac80d9e19fe036783c180d9e0b9a0367829b80d9e0a660367829780d9e0a56036781ee80d9e0a7a0367820580d9e0686036782a080d9e0a4a0367829480d9e0a5a0367829880d9e0a6a0367873180d9e1c960367800380d9e1b2e0367854b80d9e1c92036784d080d9e115e0367824082a1a06c30a0d01b0c16ec06c3054301b0c12ac06c3053f01b0c129406c30be301b0c356406c30cff01b0c396c06c303dd01b0c14f406c306c501b0c1e0c06c3040b01b0c0d0c06c30bff01b0c150406c30a4f01b0c290c06c303b501b0c0ebc06c303db01b0c1e1c06c3036701b0c1e6c06c3053501b0c059c06c30aeb01b0c001c06c3053101b0c02a406c301e901b0c0d840857052d0215c27dc0857076f0215c2fcc085705290215c35ec0857073d0215c2abc1a3503cd80f680f3606e203cd850680f360b7603cd82a180f36095603cd829f80f36094a03cd85f180f361ab203cd867f80f361cb603cd804080f36142e03cd850780f3610d203cd829a80f3617e603cd829880f3610d603cd829680f36152e03cd829480f360a4a03cd868d80f36143a03cd861680f36143603cd84cc80f36086a03cd82918290a03db037100f6c020403db054100f6c017403db009d00f6c2ad403db03cd00f6c07b408570a1b0215c148c0857042b052140f360a8203cd802e80f36156a03cd80c080f36141a03cd82dd80f360a8603cd825580f360a7e03cd825280f3617c603cd86ac80f3619fe03cd872d80f3607ba03cd81a180f361a1a03cd817380f361cb203cd80a380f36115e03cd83ae80f36134203cd83ce80f360a4603cd865780f36148603cd82a780f3607b60aea81b8c283406e305bb01b8c150c06e304ab01b8c14fc06e304a501b8c2f8c06e30d5901b8c33fc06e30e5b01b8c0f7406e3008101b8c0d0c06e3053d01b8c10c406e3014b01b8c1b2406e30a4301b8c027406e3018101b8c148c06e3016d01b8c07b406e30d0d01b8c0b9c06e30e5901b8c051c06e3084701b8c398c06e3037301b8c14d406e3099901b8c14c406e3052501b8c14b40a5101ed8506807b60b7601ed82a1807b6095601ed829f807b6094a01ed85f1807b61ab201ed867f807b61cb601ed8040807b6142e01ed8507807b60a6a01ed8298807b60a5a01ed8294807b610d201ed8292807b61a3601ed85f9807b6133201ed8435807b607ca0e6c80b6c150402db053d00b6c0f7402db06c900b6c017402db0ab700b6c07f402db018100b6c034402db014b00b6c010402db043100b6c102c02db0cb100b6c2ffc02db054300b6c03dc02db05f500b6c1dfc02db016d00f6c073403db0c2500f6c309c03db00cd00f6c038403db069300f6c1bf403db013700f6c1c1403db05a700f6c0f3403db0579032a402060b76008182a18020609560081829f80206094a008185f1802061ab2008184f7802060e2e0081827780206134e0081811b8020610de00818040807b603da037181b280dc61a1a0371817680dc619de0a5e80f6c14f403db004100f6c0f7403db05bb00f6c150c03db04ab00f6c14fc03db04a500f6c2f8c03db034300f6c356403db071700f6c13bc03db0a0d00f6c36e403db054100f6c072403db014d00f6c261c03db072100f6c2ca403db063f00f6c297c03db0c5700f6c027403db01fd00f6c100c03db047b00f6c065c03db018d00f6c221403db09a500f6c267c03db0bf300f6c367c03db00f700f6c359c03db0a5500f6c294c03db0e6d02d9402060b76008182a18020609560081838b802060a7e008182528020609de008183e4802060a6e00818299802060a5e00818295802060a4e0081829e8020613de008184d380206046e00818437802060816008185f1802060686008186ac80206141a008186dc8020617fe008182a080206010201ed84cf807b601ee01ed83f2807b614be01ed862b807b605da01ed81b2807b6038a01ed85ca807b603da0371836880dc606e2064f82948193e0a5a064f83e68193e0a62064f866a8193e0a6a064f82cc8193e0f1a064f82b28193e086a064f80f18193e00aa064f84318193e0f76064f838f8193e132e064f82c78193e16a6064f81898193e186a064f86348294a06e305bb01b8c150c06e304ab01b8c14fc06e304a501b8c2f8c06e3071701b8c13bc06e30d5901b8c1f9406e30a5f01b8c0bb406e3036501b8c07b406e30db901b8c0d0c06e3053d01b8c2e5406e301c501b8c315c06e3007f01b8c283406e30bff01b8c149406e309ad01b8c32e406e303710327c15940c9f08630327c26640c9f05230327c290c0c9f03db0327c30d40c9f0d1b0327c065c0c9f0007042a40dc619720371829280dc617fe037182a080dc618a2037183ae80dc614860371802a80dc60a460371861a80dc61332037186238346a06cb05bb01b2c150c06cb04ab01b2c14fc06cb04a501b2c2f8c06cb0d5901b2c1c5c06cb04ef01b2c33fc06cb037101b2c0d940c9f07830327c290c0c9f05650327c148c0c9f05990327c26640c9f05350327c14940c9f05310327c14b40a51) (ReplayFast.packedGroup 3 0x5430069c356401a707e50069c283401a705bb0069c12ac01a704a50069c2f8c01a70cff0069c396c01a7053d0069c102c01a70bff0069c150401a703610069c0d9c01a70d8f0069c266401a705350069c148c01a705310069c290c01a7052d0069c0f6c01a704370069c314401a7079b0069c14a401a70e510069c001c01a70d1b0069c1d2401a70c610069c32e401a700150069c30d401a70bf30069c1f5401a708c90069c027c01a700d301dac1cf4076b05ab01dac38ec16590367829f80d9e0a86036786ac80d9e0fca036782dd80d9e09560367825280d9e17c60367867f80d9e0f06036781ee80d9e0686036782a080d9e0a4a0367829480d9e0a5a0367829880d9e0a6a036782cc80d9e0f0a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x361818180d8615ba0361820580d8600fe036185ff80d860a520361829280d8613320361829180d861486036181ec80d860762036181d780d8607b60361821b80d8618a20361861a80d861ca20361864e80d860e960361868d80d86028e0361800380d860ec20361849e80d8610260361817e80d861af60361865680d861566073c8069c14fc01a7) (ReplayFast.packedGroup 1 0x361850680d860b76036182a180d8609560361829f80d86094a036185f180d861ab20361867f80d861cb6036182a080d86156e036183f280d860a7a0361807b80d86060e))))
def a1 : List (Nat × Nat) := [(64,0x15543880c1058018003c01d), (105,0x155438811806082c00fe078030815803a019), (182,0x1c404001fc0c20570100074032011), (246,0x5550e2030416007e03c007803a019), (432,0x18d0aaa1c409b04b823811006082c00fe078030808803a019), (434,0x15543880f806082c00f0060), (440,0x5550e2030416007802b807803a019)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd610015c27ec00570aed0015c148c005704730015c11ec00570cd50015c00ac03db0a8f00f6c38fc03db053900f6c07b406c309ad01b0c2d4c06c3052501b0c14a406c3052d01b0c14c406c3053501b0c0f3406c3099701b0c149c06c3036101b8c361406e30c8901b8c21dc06e30c7f01b840f3607d203cd843180f361836072881b0c065c06c3032d01b0c16ec06c3054301b0c12ac06c3053f01b0c129406c30be301b0c0d0c06c3052701b0c1d5c06c3052b01b0c2fcc06c30d9f01b0c195c06c3052f01b0c1d5406c3075901b0c125406c3053301b0c34ac06c305cd029b407b619aa01ed8521807b60a4601ed80ac807b607ba01ed82dd807b60a8601ed8255807b60a7e01ed8252807b617c601ed81a1807b61ab201ed86dc807b60a8201ed829e807b6000e01ed8001807b6185a01ed84cc807b603da036182f380d86028e036185df80d860b02036182c280d86156e036180ff8359a03db052500f6c14a403db052d00f6c14c403db053500f6c056403db05bb00f6c150c03db04ab00f6c14fc03db04a500f6c2f8c03db034300f6c356403db0a0d00f6c36e403db0c8900f6c155c03db0d8700f6c31fc06e1002b817b800ae0b76002b82a1800ae0956002b829f800ae094a002b85f1800ae0686002b86ac800ae141a002b82a0800ae0f06002b872d800ae1342002b82e6800ae000e002b8616800ae156a002b80af800ae0a6e002b84cc800ae0152002b80c1800ae0d42002b8299800ae028e002b8015807b6006601ed8297807b61b0e01ed8497807b60a5601ed82b5807b6154e05688068c034c01a303dd0068c14f401a3040b0068c020401a3007f0068c16ec01a305430068c12ac01a3053f0068c129401a30be30068c0d0c01a30d590068c283401a30db90068c07b401a303610068c14a401a3052d0068c14c401a305350068c166401a3079d0068c0ed401a30e3f0068c0ebc01a307830068c396c01a30d8f0068c2e3c01a305cd0068c0344079b0cb901e6c14dc079b0a9701e6c0304079b00bd01e6c14cc079b0b2501e6c14bc1b2d03b580f380ed600ba03b5865880ed617fe03b5823c80ed611fa05728068c1e0c01a305cd0068c14dc01a305330068c14bc01a3052b0068c0d8401a305290068c14b401a305310068c14d401a307870068c290c01a305230068c1e1401a30b5b0068c363c01a305990068c1e7401a300810068c034c01a301ed0068c150401a3005d0068c2ad401a301810068c0344076b009d01dac0564076b053d01dac102c076b05bb01dac150c076b04ab01dac14fc076b04a501dac2f8c076b034301dac36e4076b0cb101dac0ebc076b0cd101dac179c076b0cb901dac051c076b08af01dac2684076b004101dac0724076b0a1901dac18fc076b00cd01dac1b44076b040301dac0cb4076b019701dac0c3c076b05cf01dac39ac076b056901dac20a4076b02e701dac219c135103af82a180ebe095603af829f80ebe094a03af838b80ebe0dd603af8453821ea06c3008101b0c034c06c301ed01b0c027406c3005d01b0c0f7406c3053d01b0c102c06c305bb01b0c150c06c304ab01b0c14fc06c304a501b0c2f8c06c30d5901b0c27bc06c30a0d01b0c32c406c30bff01b0c149406c309ad01b0c0d84075f0a4301d7c148c075f099901d7c0f94075f0c2f01d7c307c075f057301d7c38fc18550361850680d860a4a036184d680d8602b2036181ee80d860b76036182a180d8609560361829f80d86094a036185f180d860686036186ac80d860e2e0361827780d8617fe036181ed80d86086e0361862880d8615d60361861a80d860f3a0361871f80d861a360361800380d8617ea0361850880d8605d6036180cb8334203db01fd00f6c060403db015900f6c16ec03db054300f6c12ac03db053f00f6c129403db0be300f6c0d0c03db0d5900f6c283403db0db900f6c150403db053d00f6c03dc03db07e500f6c2b7c03db01c500f6c0d9c03db037100f6c14d403db053100f6c14b403db052900f6c149403db09ad00f6c30a403db01ed01b0c0d840a71037182e680dc60a6e0371829980dc60a5e0371829580dc60a4e0371829e80dc60a820371807b80dc602b2037181ee80dc61706037183c380dc602da0371861380dc6132e0b5281b3c36e406cf053d01b3c16ec06cf054301b3c12ac06cf053f01b3c129406cf0be301b3c0d0c06cf08a501b3c11ec06cf047301b3c150406cf00f701b3c322406cf05e701b3c359c13b50361806880d8600ba0361829e80d8608160361829f80d860a86036186ac80d861962036185ff80d860a520361829280d8613320361829180d861486036181ec80d8607b60361806680d86186a036183a580d8618c20361863681f6a03db054100f6c017403db0ab500f6c14f403db0db900f6c16ec03db054300f6c12ac03db053f00f6c129403db0be300f6c0d0c03db0adf00f6c356403db016d00f6c1d7403db0c2900f6c2adc03db015900f6c229403db047b00f6c071403db063f00f6c03dc03db01fd00f6c060403db00d100f6c029c03db040b00f6c2ffc03db078300f6c268403db0b8300f6c148c03db053500f6c290c03db053100f6c0f6403db03b100f6c0ebc03db03db00f6c14b403db0a0900f6c30d403db052900f6c35ec03db0c9d00f6c1d2c03db0d1b00f6c2e6c03db098300f6c35dc171d00d381ee8034e0a7a00d382058034e010200d3803f8034e0b7600d382a18034e095600d3829f8034e094a00d385f18034e068600d386ac8034e141a00d385ff8034e0a8200d3867f8034e1cb600d381b88034e03da00d383f28034e01a60361802e80d8600960361805380d8601a2036180c080d86156a036181b380d860a6a0361829880d860a5a0361829480d8606c203b5861480ed6183a03b580b180ed60cd603b5800a80ed6005e03b5801880ed60f560d1a81b3c16ec06cf054301b3c12ac06cf053f01b3c129406cf0be301b3c356406cf0cff01b3c1e0c06cf034301b3c166406cf078501b3c1ca406cf0e5101b3c051c115d) (ReplayFast.packedGroup 3 0x5bb0069c150c01a704ab0069c14fc01a704a50069c2f8c01a703430069c36e401a708a50069c18fc01a703670069c100c01a701970069c081401a70d970069c39b4192500d1852b803460a4a00d18294803460a5a00d18298803460a6a00d182e6803460f0e00d1829b80346148600d18299803460a4600d18297803460a5600d1829380346132e00d184c980346046e055a8015c0204005705bb0015c150c005704ab0015c14fc005704a50015c2f8c005703430015c356400570a0d0015c36e40057053d0015c102c005703dd0015c034c005701590015c03440057089b0015c29f4005708ed0015c1c84005709350015c1ea40057032d0015c0bdc005700bf0015c030c005700c70015c290c0057))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3430069c36e401a7053d0069c071401a7040d0069c1b4401a705410069c03dc01a70d590069c2ffc01a703d70069c0f6c01a704370069c1fdc01a70cd50069c14dc01a707bb0069c14cc01a7052f0069c034c03db01ed01b0c39cc06c3097701b0c24141b2d01ed80dd807b6041e01ed8336807b602ee06928069c14f401a701c50069c322401a7) (ReplayFast.packedGroup 1 0x69c322401a701470069c32e401a705bb0069c150c01a704ab0069c14fc01a704a50069c2f8c01a7))))
def a2 : List (Nat × Nat) := [(21,0x15543880c1058007803a019), (104,0x1c08aaa0c1050808803c018), (105,0x7032fd17443880fd06082c00fe0790308074026011), (435,0x38187102fc0c105801fc0f2058), (471,0x1cfc3880f106082c00fc07c), (474,0x38811904001f40f206101c008003a014)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4a50165c13bc05970be30165c356405970d010165c10c4059704790165c1494059705290165c14b4059705310165c14d4059705990165c15940597053d0165c36e405970ab10165c38ac059705cd0165c14dc059705330165c14bc0597052b0165c0e9c0597040d0165c01fc059703430165c150405970e150165c1b8c0597006b0165c2b34059705510165c32f40597056b0165c15e4059702fb0165c005c0597000b0165c1564059708f10165c17140597030d0165c100405970abf0165c2ae4059707c30165c182c05970a870165c20dc059701970165c154c059702550165c3364059702cb01b4c1dcc06d3072701b4c1f0406d302d301b4c340c06d3096b01b4415e60a7a05798035815e6197a057983c7815e6152e057985ff815e60a86057982a0815e6090205798730815e61ce2057986c0815e60ee6057981f1815e613e60579806f815e601c20579862481d92090301e50240c07c418090431823c810c60b76043182a1810c609560431838b810c60a7e04318252810c609de04318292810c60a5204318296810c60a620431829a810c60b32043182b2810c60a7a043186dc810c6156204318715810c61ab2043183f2810c60b9a0431829b810c60a6604318297810c60a56043185f1810c60686043185ff810c60a82043186cb810c60ada0431870a810c6105e04318215810c60ad60431872b810c6194604318198810c60ab2043182d8810c6027a0431800b810c6162a043180fb810c60d42043184f881dca085703430215c005408570d7f0215c248c085701ef02d8402060b9a0081829b802060a6600818297802060a4a00818294802060a5a00818298802060a6a008183c28020619aa008182dd802060a8600818255802060e2e0081829f80206094a00818277802060b32008182b2802061ab2008185478020600fe008185f1802060686008186dc802060a820081829e802061c7e0081829c8020615be008183df802060102042b86cb810ae1aea042b870a810ae150a042b800a810ae07d6042b8429810ae079a042b82e7810ae0aae042b80a3810ae1c6a042b860c81dca079b053d01e6c1504079b00f701e6c2ffc079b01e101e6c022c079b09fd01e6c08140d35008182dd802060a8600818255802060e2e0081829f80206094a00818277802060a4a00818294802060a5a00818298802060a6a008182cc802060aca0081829e802061b72008185f18020606860081856f802060f7e008180e2802060a820081807b802060b9a0081829b802060a6600818297802060a56008183c28020619aa008186ac80206010203cd82ab80f36079a042b840c810ae08f6042b8452810ae1046042b83b9810ae032a042b82f9810ae18fa042b8649810ae040a042b8103836ca079b053d01e6c0714079b054101e6c03dc079b052501e6c14a4079b052d01e6c14c4079b053501e6c1664079b007f01e6c16ec079b054301e6c12ac079b053f01e6c1294079b0be301e6c0d0c079b0db901e6c1a4c079b020501e6c081c079b03cd0215c327408570c930215c260c085708530215c2a140b9d03cd80578371a010305bb0040c150c010304ab0040c1c5c0103053f0040c1294010304ef0040c1494010305290040c14b4010305310040c14d4010305990040c15940103053d0040c36e401030be30040c0d0c01030adf0040c1efc010301c50040c1504010300f70040c1734010305370040c14cc0103052f0040c14ac010308cb0040c06bc01030c930040c1a4c010300150040c07fc0103020d0621400ae0b76002b82a1800ae0956002b829f800ae094a002b85f1800ae1ab2002b84f7800ae0056008180698020601020cfe8069c295c01a705250069c14a401a7052d0069c14c401a705350069c1e0c01a7078b0068402060a7a008182068020613de008180158020614ae00818292802060a5200818296802060a620081829a802060b32008180408034e00fe00d382dd8034e0a8600d382558034e0a7e00d382528034e17c600d381a18034e1ab200d385068034e1b7200d385ff8034e151e00d3806980f3608ae03cd83fc80f360f4603cd866a80f360a6e03cd82ab80f360a6603cd829780f360a5603cd829380f361cca03cd865c80f36186203cd86cb80f36152e03cd81b880f361c7e03cd829c80f36035e03cd864980f360b4603cd8056830ca06e3086301b8c0fa406e3054101b8c14f406e30ab101b8c11e406e30c2f01b8c212c06e303e303944034e005600d380408034e0b7600d382a18034e095600d3829f8034e094a00d385f18034e068600d386ac8034e13de00d386dc8034e0a8200d3829e8034e01a200d386448034e01a60371823c80dc60bde037181b880f3607ae03cd81ed80f36086e03cd857580f3619aa03cd80f4835c206e30db901b8c16ec06e3054301b8c12ac06e3053f01b8c129406e30be301b8c0d0c06e3053d01b8c27bc06e3002b01b8c034406e30c8901b8c11e406e305ef01b8c020406e30a0d01b8c150406e30a4301b8c07b406e3052701b8c14ac06e3052f01b8c14cc06e3053701b8c1fec06e30d7101b8c1fbc06e301f901b8c0d8406e30cb901b8c051c06e30a7b01b8c2b2406e3068301b8c064406e3075701b8c16d406e30bf303aa40d8616a6036185aa80d86046e09948069c27bc01a7002b0069c034401a70c890069c14fc01a705430069c356401a704ab0069c2a3c01a7053d0069c103401a7033b0069c020401a705bb0069c129401a70be30069c0d0c01a707170069c13bc01a70a0d0069c36e401a705410069c38fc01a705390069c0d0401a700f70069c2b7c01a701c50069c1b4401a700d301b0c149c06c3052b01b0c14bc06c3053301b0c14dc06c307f701b0c1de406c30ded01b0c083406c30a7101b0c051c06c30b5301b0c2d5406c3023704ca4034e13de00d380158034e01a200d3852b8034e010200d385068034e1cca00d380f68034e148600d383fb8034e01a60361829b80d860a5603618299814ba03db099700f6c148c03db055b00f6c08dc1325) (ReplayFast.packedGroup 3 0x41f82bc8107e03d2041f87308107e1ce2041f86c08107e0ee6041f86b08107e07c6041f845b8107e0df2041f80ee8107e106a041f80e38107e0ae2041f82e58107e0782041f82308107e0b06041e82bcc2ffc0af3054102bcc27c40af3066b02bcc0f8c0e510369854b80da60a6e0369829980da60a5e0369829580da60a4a0369829480da60a5a0369829880da60b76036982a180da609560369829f80da6094a036985f180da60686036985ff80da60a7a0369817d80da6002e0369800980da6002a0369800580da60ab2036983c780da60ad6036982e280da6151a036982ff80da600e60369818980da606620369833f80da603e205b08165c16ec059705430165c12ac059707170165c14fc0597))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x53d0040c1734010305650040c14dc010305330040c14bc0103052b0040c149c01030e650040c07b4010300810165c2ac405970e2b0165c11e405970d010165c10c4059702cb0230c15a408c3041f0230c005408c30c9d01b44107e08f2041f829e8107e1562041f87158107e0f0a041f82068107e1962041f85ff8107e0a86041f82a08107e11d6) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x5990040c14fc010305430040c3564010304ab0040c2a3c0103002b0040c397c010305bb0040c129401030be30040c0d0c010307170040c13bc01030a0d0040c36e40103) (ReplayFast.packedGroup 0 0x40c27bc01030a570040c1494010305290040c14b4010305310040c14d40103))))))
def a3 : List (Nat × Nat) := [(21,0xaaa1c406082c003c01d), (64,0x76b38107101820b003c807803a018), (105,0xed4555060828403c018), (246,0x1748afe0c1050808803c018), (432,0x555060828412002200f0060024010), (436,0x1ac0ba25540e203041600a903e81d00b8030017807402200d), (440,0x1abc38817804001f40f206101f008c04001d), (486,0x38807f03c81ac0c205e01800b404800c), (527,0x70235787102f008003e81e40c2022010007402200c), (533,0x1c08d5e10106081f80fa074033017007803001680a403a011), (576,0xaa81c40be84a006002f014808002200c), (700,0xe046af0e204700c205c02b008003a00c)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x13584f7804d6027e01358732804d60a4e01358295804d60a5e01358299804d60a6e013583e4804d612fe013583fd804d6010201358644804d61baa013581d5804d61ab201358547804d60a7a01358206804d600fe013585f1804d60686013586dc804d60a820135809a805060276014180a08066e0ea2019b83a78066e0ea6019b80b08066e1c7e019b823c8066e02ce019b82f78066e0fe2019b83f78066e03f2019b80f78066e033603a7819980e9e036a03a780d380e9e0b4a03a782da80e9e0d2a03a782ce80e9e067203a783ac80e9e059603a7871981d5a059705430165c14fc05970899066e4066e0b76019b82a18066e0956019b838b8066e0a7e019b82528066e09de019b85068066e13de019b87328066e0a4e019b82958066e0a5e019b82998066e0a6e019b83e48066e0a7a019b86dc8066e1562019b823c8066e1baa019b854b8066e0676019b85f18066e0686019b82a08066e1c5e019b83438066e1722019b86e88066e011a019b811b8066e1096019b86e581dea02c3052700b0c14ac02c3052f00b0c16ec02c3054300b0c12ac02c3071700b0c14fc02c304a500b0c13bc02c3053300b0c14dc02c307c900b0c322402c3014100b0c1d4c02c3013b00b0c1d3c02c307fb00b0c375402c30a9700b0c14f402c3040d00b0c0cec02c30be300b0c0d0c02c30db900b0c150402c3034100b0c071402c308cb00b0c06bc02c3065b00b0c1b4402c3075700b0c350c02c3087900b0c37b402c30d9f00b0c081c02c3075900b0c2abc02c30d2b00b0c166c0d0d013f8040804fe1912013f86ea804fe152e013f84f7804fe14ae013f8292804fe0a52013f8296804fe0a62013f829f804fe0a86013f86ac804fe0956013f8547804fe0a7a013f8206804fe0056013f82dd804fe094a013f85f1804fe0686013f838b804fe09de013f86dc804fe0a82013f80b0804fe1c7e013f829c804fe038a013f8465804fe035e013f8368804fe0336013f8165804fe0f92013f83e6804fe0a6e013f866a804fe0a66013f8297804fe0a56013f8649804fe002a013f8042804fe06d2013f809f80e9e028a03a782ac80e9e0aa203a7843c80e9e1a5603a7841180e9e080603a7857a80e9e1cda03a7807080e9e040a0bfa81b4c150406d3008501b4c2a5c06d30bff01b4c14f406d30b3d01b4c2cac06d3078f01b4c271c06d3050f03f440b2e0b7602cb82a180b2e095602cb829f80b2e094a02cb85f180b2e068602cb86dc80b2e0a7a02cb820680b2e038a02cb836880b2e035e02cb82a080b2e119602cb86ea80b2e152e02cb86ac80b2e0e2e02cb827780b2e17fe02cb80a380b2e058602cb829b80b2e0a6602cb829780b2e0a5602cb864980b2e002a02cb859e80b2e010a02cb859580b2e0f1e02cb84e380b2e0a1e09b08161c2b7c058703410161c0cec058707790161c37b40587020d05384066e081a019b80e28066e0da2019b81a08066e14ae019b819d8066e0fa2019b82b48066e028e019b856f8066e0a56019b82978066e0a66019b829b8066e0ef2019b86f68066e041a0a7080b0c322402c30dd500b0c27bc02c30a5700b0c149402c3052900b0c00ac02c3007f00b0c16ec02c3054300b0c12ac02c3053f00b0c129402c30be300b0c0d0c02c30d5900b0c1c5c02c304ef00b0c36e402c3054100b0c14f402c3047900b0c340402c305ef00b0c0584033702c300cdc1f340337019b0165c1f4405970e330165c12040e11019b82dd8066e0a86019b82558066e0e2e019b829f8066e094a019b82778066e0a4a019b82948066e0a5a019b82988066e0a6a019b86448066e17c6019b81a18066e0f9a019b87188066e08f2019b86ea8066e152e019b829e8066e081a019b86588066e17fe019b82a08066e02d2019b80cd80b2e034e02cb842d80b2e0e1202cb834380b2e0f1e02cb80f880b2e065a02cb81f080b2e101202cb82ba80b2e061e02cb81868184205870dd50161c2ffc058705410161c059c0587019f0161c2f6c05870d810161c07a4058701e50161c24ec0587066b0161c2c4c058700510161c0f840b89019f80cf80b0e032202c384fb80b0e03f20a7e80b4c36e402d305bb00b4c150c02d304ab00b4c14fc02d304a500b4c2f8c02d3034300b4c14f402d30c8900b4c11e402d305ef00b4c375402d303ab00b4c149402d3052900b4c14b402d3053100b4c14d402d303a700b4c103402d3071700b4c13bc02d3054100b4c1f2402d307cd00b4c281c02d3053700b4c335402d30e3100b4c0ca402d306d100b4c067c02d3019100b4c14cc02d30ba100b4c1a1c02d3033900b4c072402d304f500b4c1b2c02d3052f00b4c156402d3033300b4c051402d3055f00b4c14ac02d3055100b4c226402d30cdd00b4c167c02d3056b00b4c0b7c02d30c1300b4c262402d3064b00b4c158402d301df00b4c0b0c0e6d016186dc805860b76016182a18058609560161829f80586094a016185f18058606860161829e8058619120161823c805860bde016186ea80586152e016184f78058614ae01618292805860a5201618296805860a620161829a80586081a0161819d8058600560161803f805860e2e01618277805860a8201618009805860016016183c7805860b8a0161842d80586059601618218805860fa2016183e480586140e016181b4805860da2016180b48058602c2046180e481e320863007f0218c0cec086305250218c14a40863052d0218c14c4086305350218c322408630db90218c16ec086305430218c12ac0863053f0218c129408630be30218c0d0c0863053d0218c11e4086305ef0218c004c0863000b0218c1714086305410218c2a5c08630dd50218c1e3c0863085b0218c0b2c086302f50218c0054086302fb0218c051c086301670218c10c408c303690230c1fec08c30dab0230c35c408c307ef0230c07e414fd0431823c810c617fe043182a1810c60ad20431839d810c60a5604318525810c60a5e04318198810c60a66043182d8810c60a6e043180fc810c61b5604f48165c35cc157d) (ReplayFast.packedGroup 3 0x13f8206804fe0a82013f807b804fe038a013f836880b0a026b0081009ac3224026b053f009ac150c026b0d59009ac12ac026b0a8f009ac14f4026b040d009ac16ec026b04a5009ac2f8c026b0343009ac27bc026b0717009ac13bc026b0a0d009ac36e4026b0541009ac2a5c026b0dd5009ac04fc026b0e65009ac149c026b052b009ac14bc026b0533009ac14dc026b07c9009ac04d40283014100d5c066c03570e3f00d5c0714035706d101614066e0ff6019b87178066e174a019b85c581a0a028307fb00a0c0d0c028301af00a0c06ac028301a700a0c38fc02830d7100a0c1fbc02830dab00a0c07e409e9013582dd804d60a8601358255804d60e2e0135829f804d6094a01358277804d6141a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x53d01d3c03dc074f0adf01d3c208c074f088301d3c359c074f077b01d3c1014074f01ff0419406ae0a7e01ab82a1806ae1ab201ab8255806ae151e01ab82dd806ae094a01ab85f1806ae068601ab838b806ae09de01ab86dc806ae027e01ab80cd838fa028309ef00a0c283402830cb900a0c395402830ca700a0c08dc193d013f83e4804fe0a7a) (ReplayFast.packedGroup 0 0x1d3c1504074f))))
def a4 : List (Nat × Nat) := [(154,0x76b0e20304160079017807803a018), (159,0x35887102f00f007002000fe079038814004001d), (160,0xe2030416007101880b803c018), (176,0xe065d30e203c01820b003f81e40a202f), (180,0x7032e887101fe0c105802a40fa079035018005e011), (205,0x6b10e202000fa07903881b80a0030), (207,0x10007d03c81c40ca06102e00f005e011), (213,0x1dacd621c406082c00f2071037014006001d), (353,0xd62178078038010007f03c81900c205001f00dc04001d), (357,0x3880f6077039019e0cd064830415a0a9), (436,0x15503880c1037014006002f016808003a011), (467,0x35887102f008003f81e40e206b034018404001d)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x94501d3c14a4074f0ac301d3c14b4074f0535029840e260b76038982a180e2609560389829f80e26094a038985f180e261ab20389838b80e2609de0389850680e2606b60389866d83892023b053f008ec150c023b0d59008ec12ac023b0a8f008ec01fc023b05bb008ec1c5c023b04a5008ec13bc023b053d008ec047407130e1501c4c001c0713038901d3c0314074f01ab01d3c1904074f070b01d3c065c1c390389808e80e26000e0389870a80e2607ba0389829f80e260a86038986ac80e2609560389854780e260a7a0389820680e2600fe038982dd80e26094a038985f180e2606860389838b80e2609de038986dc80e260a820389842a80e26032e0389864480e26032a0389871f80e26104a0389823c80e26106e0389857680e260d6a038982b280e2602a6075c80cac01fc032b0db900cac001c032b05bb00cac150c032b04ab00cac14fc032b04a500cac2f8c032b034300cac3854032b085500cac065c032b0c8900cac14f4032b085300cac2a14032b03dd00cac397c032b0d5900cac1c5c032b04ef00cac1504032b019501c4c05640713056501c4c0e24074f0e1d01d3c3134074f08ab06e2406560a7a019582a08065601ee0195803f806561b7201958003806560b76019582a18065609560195829f80656094a019585f18065606860195870a8065610aa019580cb8065607ba01958206806561ab20195838b8065609de019585ff8065612120195835a8065600ba0195802580656013a019580fe80656080601958455806561176019582e28065615fe019580098065611c601958070806560cd601958334806561c3a019580bc827f2023b03dd008ec14f4023b040d008ec16ec023b0543008ec12ac023b053f008ec1294023b0be3008ec0d0c023b0d59008ec1c5c023b04ef008ec2834023b0db9008ec1504023b09ad008ec1494023b0529008ec14b4023b0531008ec14d4023b0599008ec0474032b056500cac31d4032b015900cac04d4032b019700cac0654074f018f01d3c3204074f01ab01d3c3584074f09fb01d3c38fc074f00f701d3c1efc074f01e101d3c2e0c074f04f701d3c07f40d9101ab80ac806ae07ba01ab829e806ae081a01ab82dd806ae0a8601ab8255806ae0a7e01ab8252806ae17c601ab81a1806ae1ab201ab8063806ae038a01ab8390806ae076a0e3e809ac1034026b0343009ac18fc026b0945009ac07141c7d011d8292804760a52011d8296804760a62011d829a8047607ba011d829e80476081a011d803f804760b76011d82a1804760956011d829f80476094a011d85f1804760686011d86ac804760e2e011d8277804761b72011d82a0804761912011d872a80476032e011d808e804d6018a013580e2804d60d3e0135871f804d608060135841b804d615860944808ec36e4023b05bb008ec150c023b04ab008ec1c5c023b053f008ec1294023b04ef008ec3564023b0be3008ec0d0c023b007f008ec3224023b011d009ac14dc026b0533009ac14bc026b053d009ac3954026b0a85009ac1034026b0197009ac1ba4026b0853009ac276c026b0541009ac1754026b0695009ac2c94026b0855009ac38fc026b0539009ac100c026b00bd009ac1ff4026b01e1009ac35d4026b0051040b40476032e011d872a804760a7a011d8206804760676011d829f804760f92011d85ea804761952011d8062835820103053f0040c150c01030d590040c12ac01030a8f0040c14f40103040d0040c00ac0103007f0040c16ec010304a50040c2f8c010303430040c27bc01030a0d0040c36e4010305410040c295c01030081008ec3224023b0135008ec0504023b01ab008ec06a4023b0e3f008ec14ec023b033f008ec11e4023b0cbf008ec0e9c023b0197008ec214c023b06e9008ec1a54023b0945008ec276c023b0bdb008ec0314023b00c1008ec0c8c023b032f008ec11bc023b0469008ec1c24023b069f008ec1904023b08e7008ec07e4023b03eb008ec0bdc023b0051008ec13d4023b07c5008ec0c84023b011d0230c399408c305270230c1d6408c3052b0230c1d5408c30c6b0230c14bc08c30ca30230c183408c307530230c134c08c304d5031740e9e191203a780a080e9e13de03a7852b80e9e0b7603a782a180e9e095603a7829f80e9e094a03a785f180e9e068603a786ac80e9e0e2e03a7827780e9e1b7203a782a080e9e0a7a03a786cb80e9e0a5e03a7829980e9e0a6e03a783fd80e9e0f9203a783f780e9e156203a786b880e9e03d203a780fc80e9e086203a780a380e9e14f603a7863d80e9e13e203a7869180e9e002e03a781d381d3a086309ef0218c283408630ca70218c08dc193d03a786cb80e9e0a5e03a7829f80e9e094a03a782a180e9e074e043183aa810c617e60431865181cea074f056901d3c15ac074f049301d3c2ae417f901a9829e806a6081a01a986dc806a6068201a980e2806a6034a01a980d480e9e0da203a7869280e9e13b603a7829b80e9e0dd203a7829980e9e032e03a782978365a0357008100d5c32240357013500d5c0504035709ef00d5c295c0357053f00d5c150c03570d5900d5c12ac03570a8f00d5c14f40357040d00d5c01fc035705bb00d5c129403570be300d5c0d0c03570a0d00d5c36e40357054100d5c06ac074f053701d3c14cc074f052f01d3c14ac074f0d9701d3c149c074f0a8501d3c065c074f085301d3c3994074f06e901d3c276c074f03a70218c38fc086305390218c03dc086308230218c359c08630d750218c100c08630205041440e9e17fe03a782a080e9e17b60e1080d5c020403570c8900d5c04d40357014100d5c01fc035705bb00d5c150c035704ab00d5c14fc035704a500d5c2f8c0357034300d5c3564035709ef00d5c1c5c035704ef00d5c283403570db900d5c2ffc0357054100d5c14f4035707fb00d5c1f24035701ab01d3c051c074f0e6501d3c149c074f075501d3c2fcc074f075701d3c2a14074f019701d3c214c074f080701d3c0e9c08630e3f0218c11e4086307ef0218c2f6c0b21) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x47b0240c063c09030e3f0240c3354090305570240c11a4090309ad0240c1494090305290240c14b4090305310240c14d4090305990240c31d409030c810240c206409030b830240c07840f9504698003827e208c3053f0230c150c08c30d590230c16ec08c304ab0230c1c5c08c304a50230c13bc08c30a0d0230c0d6c08c30aab071240e9e1caa0b2481c4c14f40713006b01c4c0c44071303dd01c4c0c0c0713053f01c4c150c07130d5901c4c12ac07130a8f01c4c10340713007f01c4c16ec071304a501c4c2f8c0713034301c4c1c5c071304ef01c4c283407130db901c4c15040713047501c4c0714071301ab01c4c38fc0713047901c4c20dc0713038901d3c3954074f019701d3c2634074f) (ReplayFast.packedGroup 2 0x23b053f008ec150c023b0d59008ec12ac023b0a8f008ec01fc023b05bb008ec1294023b0be3008ec0d0c023b0a0d008ec36e4023b0541008ec14f4023b011d01c4c01ac071303890240c0e9c09030c890240c1184090301590240c2bb4090301350240c27ec090304030240c11cc0903))))
def a5 : List (Nat × Nat) := [(64,0x3b587101820b003c807803a018), (142,0x76b2aa07101820b003c80a403a019), (154,0x3b585e02020c103c81a00b0037), (202,0x5540e203c01820b003f81e40ec02e0148074032011), (212,0xe065d10e2030410007f03c81c40de02e), (213,0x76b0e2030416007903b818403a019), (467,0x1c40bc04a010007903b01c4052026), (536,0xe2030416002e0140078030010), (560,0x1c4078030416007003000bc05201d), (564,0x4a006e02f0148090032011)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe7807380536029a0317820180c5e08e60317823c80c5e08f60317823e80c5e1c7e0317829c80c5e038a0317818b80d761972035d80d780d7606ba038183e480e060a6e0381829980e060a5e0381829580e0606f60381829480e060a5a0381829880e060a6a038181c080e261926038981c48134e015204d380538134e040e04d383628134e17f604d3807082bfa071301af01c4c32e407130a9701c4c1504071303890269c2e6c09a70afd050340e26152e0389818180e260a86038982a080e260a7e0389829e80e2603fe038980fe82f3a07030cb901c0c2614070308e101c0c2abc140d037b854b80dee0606037b818380dee0a86037b82a080dee0a7e037b829e80dee0a4a037b868d80dee002a037b84c280dee1cda037b83e380dee013e0bce81aec06bc06bb0cb901aec14fc06bb054301aec356406bb04d301aec051c06bb053501aec0da406bb053101aec346c06bb052d029440c5e029a0317823c80c5e0a72031782dd80c5e0a860317825580c5e0a7e0317825280c5e17c60317871f80c5e08e60317866a80c5e08fa0317823d80c5e08060317808e80c5e01ce031786ac80c5e151e0317829e80c5e081a031781a180c5e1b720317864480c5e0aae0317818b80d7602b2035d80b680d76026a035d81ae80dee0a6a037b829880dee0a5a037b829480dee1a36037b805780d6a06bb053d01aec31fc1705035b81ee80d6e0f62035b82a080d6e0a7a035b800a80d6e010a035b84c280d6e0f8e035b860d80d6e1162035b82e180d6e0afe04f2818bc2a5c062f03dd018bc14fc062f0543018bc3564062f05bb018bc12ac062f0717018bc1294062f04ef018bc1504062f053d018bc3514062f037b018bc367c062f0381018bc0054062f00af018bc0214062f0985018bc3704062f07c7018bc2814062f07b9018bc030c0ce1014d808e8053601ce014d854b80536060e014d829f80536094a014d81818053615ba014d81ee805360a86014d86ac805360956014d8547805360a7a014d8206805360f62014d86588053617fe014d82a08053606a2014d80a680c5e1b1a0317829a80c5e0a620317829680c5e0a520317829280c5e1a360317800a80c5e015e0317804280c5e130a031786e080c5e0f9e031782f582a52029b035100a6c0474029b00e700a6c2a5c029b053d00a6c1034029b05bb00a6c150c029b04ab00a6c14fc029b04a500a6c2f8c029b034300a6c3564029b071700a6c13bc029b0db900a6c2ffc029b054100a6c32e4029b05ef00a6c0534062f00c5018bc031c062f01c9018bc0714062f0e3f018bc054c062f0535018bc14c4062f052d018bc14a4062f0d1b018bc0214062f0985018bc24bc062f093303c74054e07ba015382a08054e106e015386588054e17fe0153829f8054e0a7a015382cc8054e1586015383c68054e0aca015384fa839da029b0db900a6c16ec029b054300a6c12ac029b053f00a6c1294029b0be300a6c0d0c029b053d00a6c17bc029b011d00a6c039c029b0cb900a6c0d44029b03dd00a6c1034029b071700a6c13bc029b0bff00a6c1504029b06b500a6c1b44029b014d00a9c054c062f031701adc38fc06b701af01adc0d4c06b70d1b01adc14a406b7052d01adc14c406b7053501adc2b0c06b70a0701adc015412090353854b80d4e07ba0353865880d4e17fe035382a080d4e002a0353804280d4e130a035383e780d4e0cfa035381f881e3a062f0cb9018bc16ec062f0543018bc12ac062f053f018bc1294062f0be3018bc0d0c062f0d59018bc1c5c062f04ef018bc2ffc062f0541018bc20dc062f075d018bc1e34062f0565018bc14d4062f0bdb018bc14c4062f052d018bc14a4062f0d1b018bc0054062f0085018bc068c062f0631018bc07bc0d5900e7829f8039e0a8600e786ac8039e095600e785478039e0b7600e7838b8039e094a00e782778039e141a00e7818b8039e06a200e7807380d6a06a305bb01a8c150c06a304ab01a8c14fc06a304a501a8c2f8c06a3034301a8c36e406a301ab05764039e1b7200e782dd8039e0a8600e782558039e0a7e00e782528039e17c600e781a18039e0a7a00e7818b8039e0bde00e786ce8039e0a5200e782968039e0a6200e7829a8039e0b3200e781ee8039e1ab200e785478039e0e2e00e782778039e141a00e786588039e17fe00e782a08039e06ba00e782b28039e19aa00e7807380d461c7e0351841280d46106e035183f780d460f1a0351856180d4613ea08948073c16ec01cf05430073c12ac01cf07170073c14fc01cf04a50073c13bc01cf07c90073c14dc01cf05330073c14bc01cf052b0073c149c01cf0dd50073c367401cf05290073c14b401cf05310073c14d401cf0a0d0073c26b401cf053d0073c103401cf033b0073c2f8c01cf03410073c039c06a3065b01a8c081406a3020701a8c36d41925031786ce80c5e0a520317829680c5e0a620317829a80c5e062e0351829f80d460a86035186ac80d4609560351854780d460b760351825280d4617c6035181a180d460e2e0351827780d46141a035186dc80d460a820351829e80d4608e60351823c80d4608f60351823e80d461c7e0351829c80d460682035181c480d461baa0351869380d4609a6035181a880d4e1b3e035381a9813561c7a04d58503813560bce04d5846c8135603c60ac28269c375409a70a970269c16ec09a705430269c12ac09a7053f0269c129409a70be30269c0d0c09a70d590269c36e409a705410269c14f409a701590269c179c09a704810269c276c09a703670269c023409a701fd0269c081c09a705030269c030c0e41048180ac81206038a048181ee812060f7e048183498120603fa04818106812060d920b8281c4c166407130a9701c4c0f74071305bb01c4c150c071304ab01c4c14fc071304a501c4c2f8c0713034301c4c35640713071701c4c13bc07130a0d01c4c36e40713054101c4c14f40713035b01c4c32240713087701c4c0564071307bf01c4c31fc0713081901c4c2e0c0713092101c4c07f40d91) (ReplayFast.packedGroup 3 0x4d380fe8134e040a04d384558134e0d8a04d38471817120713053d01c4c1034071301c501c4c1b440713054101c4c03dc07130b9b01c4c0d7407130a0701c4c179c071305af01c4c078c15850381829480e060e7a038185f981d2206bb053d01aec071406bb054101aec03dc06bb0b9b01aec103406bb06d101aec2e5406bb0e5f01aec1ec406bb015901aec2bb406bb016d01aec17cc06bb05e701aec11cc0b090317829e80c5e0f920317845f837b2029b0d1b00a6c14ac029b056d00a6c2fcc029b0c6d039c4039e023a00e781ee8039e0a7a00e782068039e060e00e782dd8039e0a8600e782558039e0a7e00e782528039e17c600e781a18039e1ab200e7838b8039e09de00e782a08039e152e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x389829680e260a620389829a80e2607ba0389829e80e26081a0389819d80e260b76038982a180e2609560389829f80e26094a038985f180e260686038986ac80e260e2e0389827780e261b72038982a080e2606820389807b80e26038a038985ca80e260cb60389836880e26062e0389829b80e260a660389829780e26029a038981c48134e03fe) (ReplayFast.packedGroup 0 0x389865c80e260702))))
def a6 : List (Nat × Nat) := [(115,0x76b2aa07101820b003c80bc03a019), (166,0x31b07101fa0c105800b8058028), (169,0xd5e1c407002000fa07903a01c40cc06002b008003a019), (395,0x6b10e205e01fc0f007002000f206402a00f803a019), (424,0x76b0e2030416007903a018403a019), (425,0x155038807403700e006002f0168074032011), (429,0x2aa07100fe07203801a40c806102b015007003001780b40500240100074032011), (430,0x5540e205f82f008003f81e40e20610100074032011), (445,0xbf05540e203040dc03801800bc0500240100074032011), (448,0x6340e2030405c028), (452,0x5540e203c01820b003f81e40e202e0140074032011), (576,0xe046af0bc02000fe07903701840a803e01b808003a019)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x38501c6c2a5c071b015901c6c0f74071b07b101c6c14fc071b054301c6c3564071b04ab01c6c1c5c071b054101c6c229c071b0a1701c6c1d24071b0d1b01c6c0054071b00af01c6c0214071b098501c6c17ac071b038d01cec0ebc073b079d01cec0e74083f0403020fc11f4083f0af5020fc1f1c083f0055020fc1b240eb9039d800a80e7607ba039d829e80e76081a039d865880e7617fe039d82a080e761966039d83e780e7611560a9481c6c0564071b03dd01c6c11e4071b0cb3035d40e2602b2038981ee80e260f060389829e80e26081a038982dd80e260a860389825580e260a7e0389825280e2617c6038981a180e261ab2038986dc80e260a82038982cc80e26171a038983ce80e26075e0389823c80e26106e038981da80e2613f603898063823ba070b002b01c2c14f4070b040d01c2c0204070b00e701c2c06ac070b078301c2c1734070b053701c2c14cc070b052f01c2c16ec070b054301c2c12ac070b053f01c2c1294070b0be301c2c2834070b038501c4c26b40713052501c4c365c0713052901c4c285c0713052d01c4c0bac0713053101c4c2e340a690385801580e160a7a0385820680e1601020385807380e160356038580ac80e1607ba038582dd80e160a860385825580e160a7e0385825280e1617c6038581a180e161ab2038586dc80e1617fe0385841a80e1607120385870c80e16000e0385850b80e1611da0385817580e1605ce038581da80e16070a038d81c680e761946039c81c4c00ac0713053d01c4c10340713008101c4c039c071301ab01c4c397c0713001501c4c0e0c0713053501c4c14c40713052d01c4c14a40713038101c4c14941429038383c180e0e0b76038382a180e0e09560383829f80e0e094a038385f180e0e0686038386ac80e0e1b72038382cc80e0e171a0383820f80e0e075e079c80d5c0f740357007f00d5c14fc0357054300d5c3564035705bb00d5c12ac0357071700d5c1294035704ef00d5c28340357053d00d5c362c0357059900d5c14d40357053100d5c14b40357052900d5c1494035709ad00d5c06ac0707038101c1c38540707000701c1c0d6c0707001501c1c0fac0707070b01c1c1f1c070700c3033840d6e1c3a035b86bb81d2a03570a0d00d5c362c0357059900d5c14d40357053100d5c14b40357052900d5c1494035709ad00d5c14fc0357054300d5c3564035705bb00d5c12ac0357071700d5c1294035704ef00d5c065403570d1b00d5c1d2c0357046100d5c387c1c4901958506806561b16019582cc806560a6a01958298806560a5a01958294806560a4a019584d6806560a7e019582a1806561ab2019582dd8065609560195838b80656094a019582778065617fe019582a0806560a7a0195805780656010a019586e0806561b86019583c78065600420195844b80656136a019584998065600aa0195804f80656013a01958020806561cf6075c8073c020401cf053d0073c103401cf002b0073c16ec01cf05430073c12ac01cf053f0073c129401cf0be30073c0d0c01cf0d590073c283401cf0db90073c2ffc01cf05410073c0d0401cf07e50073c2e5401cf00e700cac14d4032b053100cac14b4032b052900cac1494032b09ad00cac06ac032b0d8b00cac065406b7031701adc346c06b700af01adc021406b70dc101adc370c06b7078f01adc225c06b7093301adc015406b7004103ae40c5e0a7e031782a180c5e1ab2031782dd80c5e09560317838b80c5e094a0317827780c5e08c20317871280c5e0dd60c4a80cac2834032b052900cac1494032b09ad00cac14f4032b01c500cac14fc032b054300cac3564032b07e500cac397c032b05bb00cac12ac032b071700cac1294032b04ef00cac1504032b073d00cac0e04032b0195018bc3854062f06eb018bc3464062f0d77018bc0144062f0dc501c1406ae141a01ab8040806ae01ce01ab829a806ae0a6201ab8296806ae0a5201ab8292806ae135a01ab86dc806ae0b7601ab82a1806ae095601ab829f806ae094a01ab85f1806ae068601ab829e806ae172a01ab80e2806ae081a01ab8015806ae02b201ab8576806ae0c7e01ab8201806ae08e601ab823d806ae062e01ab81c0806ae03560194818bc14fc062f0543018bc3564062f05bb018bc12ac062f04a5018bc2f8c062f0343018bc2834062f0525018bc26b4062f016d018bc01fc062f053d018bc11a4062f0d1b018bc02bc06b501ab8294806ae0a4a01ab86bb806ae070201ab850a81d2a023b03dd008ec1504023b01ff008ec07f4023b08ab008ec1ee411d900e786dc8039e0b7600e782a18039e095600e7829f8039e094a00e785f18039e068600e7829e8039e172a00e780e28039e0a8200e7807b8039e07ba00e783c18039e1ab200e782cc8039e1b1600e780ac8039e15da00e783df8039e090200e7831f8039e08f600e782318039e0f2600e780f08039e08de00e7827b8039e183600e780fe8039e0d9207288040c14f40103040d0040c00ac010303070040c16ec010305430040c12ac0103053f0040c129401030be30040c0d0c01030d590040c283401030db90040c150401030a8f0040c020401cf03030073c2b7401cf011d0073c039c0357038100d5c14b40357053100d5c14d40357031700d5c363403570c8900d5c361c0357015900d5c06ac07130d6101c4c26b4071309fb01c4c38fc0713016d01c4c2e0c0713072901c4c060c15690317808e80c5e01ce031781c080c5e0a5a0317829880c5e0a6a0317829f80c5e0a86031786ac80c5e09560317854780c5e0a7a0317820680c5e0b760317825280c5e17c6031781a180c5e0e2e0317827780c5e141a031786dc80c5e0a82031781a880c5e1c7e031781a080c5e01ee031780e280c5e172a031781c480c5e0da2031784d680c5e062e04d386cb8134e0a6e04d38299814ba06a305bb01a8c150c06a304ab01a8c14fc06a304a501a8c2f8c06a3034301a8c356406a3071701a8c13bc06a30db901a8c14f406a3082501a8c11e406a303510269c17bc02a5) (ReplayFast.packedGroup 3 0x39d01e0c2bb407830a1901e0c1a5c0783047501e0c071c078300c701e0c33440783072101e0c0174078300a701e0c06040783057301e0c2ad40783045d01e0c1d740783095b01e0c2df40783016301e0c1bec0783008d01e0c04dc0783066b01e0c1a8c078303c1020fc0054083f06b7020fc23dc10f9039d850680e760a4a039d84d680e7607ba039d803f80e760a7e039d82a180e761ab2039d82a080e760a7a039d820180e7608fa039d823480e761a36039d800a80e76015e039d804280e7615ea039d83e380e7600aa039d836481d72071b0a0d01c6c0204071b00e701c6c00ac071b053d01c6c1034071b01ab01c6c0e24071b053501c6c14c4071b052d01c6c14a4071b052501c6c26b4071b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3dd0073c020401cf053d0073c103401cf002b0073c16ec01cf05430073c12ac01cf053f0073c129401cf0be30073c0d0c01cf0d590073c283401cf0db90073c32c401cf0bff0073c150401cf00e701c2c06ac070b015901c2c0e1407130a9701c4c0e24071b053501c6c14c4071b052d01c6c14a4071b052501c6c26b4071b038d01cec2e3c073b) (ReplayFast.packedGroup 0 0x1cf))))
def a7 : List (Nat × Nat) := [(64,0x1dac3880c105801e403c01d), (115,0xe20304160079038007803a019), (142,0x155038817f0bc02000f20610100074032011), (202,0x3b515503880c105801c00c003801780b403a019), (213,0x1da8aa81c406082c00fc07003000e003a019), (395,0x7101fc0c105801f00e006001780a403a011), (424,0xed66af0e2030416007d03c81c403a019), (429,0x5f80e2038018207003000b8058011), (449,0x76a35787101820b003f01e40e0061011007402200c)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x565008ec051c023b021b008ec15ac023b0493008ec324c023b05d9008ec21c4023b011d010ec0cdc043b04a3010ec3174043b0c5f010ec3164043b0241010ec1b9c043b0b7704334086e1972021b82dd8086e0a86021b82558086e0a7e021b82528086e17c6021b81a18086e1ab2021b85ff8086e0a82021b80428086e06d2021b859181772023b021b008ec1734023b0537008ec1494023b0529008ec14b4023b0db9008ec14f4023b040d008ec16ec023b0543008ec12ac023b0717008ec14fc023b04a5008ec13bc023b0531008ec14d4023b0599008ec1594023b08a3008ec1544023b0be3008ec0d0c023b05ef008ec051c023b0cb9008ec14cc023b052f008ec365c023b0a97008ec14ac023b0569008ec0cec023b0d59008ec1504023b011d010ec1b44043b0191010ec0314043b0697010ec1dcc043b021d0126c0f84049b078f0126c09340593005b0164c027c059300a90164c2b540593059d0164c19fc059305590164c15ac059303130546409360a6e024d8299809360a5e024d86cb809360f1e024d865c80936152e024d8295809360ad2024d8292809360a52024d8296809360a62024d8183809360a7e024d82a1809361ab2024d8255809360a82024d829e8093613e2024d86918093605f6024d8005809360ad6024d82de809361b26024d82e2809360626024d80e18171a043b0cb1010ec2ffc043b0541010ec15c41065021b82e68086e0a6e021b82928086e0a52021b82968086e1b72021b829e8086e081a021b82dd8086e0a86021b82558086e0e2e021b829f8086e094a021b82778086e0a62021b829a8086e0b32021b82b28086e1146021b82a88086e17c6021b81a18086e0bde021b80a38086e1972021b819d8086e1ab2021b82a08086e061a021b82008086e023a021b80c88086e1386021b834b8086e0376021b841981dca023b0cb9008ec0cd4023b0537008ec14cc023b052f008ec365c023b0a97008ec14ac023b0569008ec1494023b0529008ec14b4023b0531008ec14d4023b0599008ec16ec023b0543008ec12ac023b053f008ec1294023b0be3008ec0d0c023b0d59008ec1c5c023b04ef008ec14f4023b05cf008ec1774023b032f008ec0da4023b0c93008ec15ac023b065b008ec0474043702f7010dc087404370a45010dc086c049b0bb50126c1844049b022b0126c2aa4049b024d0164c1ae40abd011d82528047613ba011d832b8047605920cde8073c020401cf07830073c14f401cf040d0073c00ac01cf03070073c01fc01cf05bb0073c150c01cf04ab0073c14fc01cf04a50073c2f8c01cf03430073c356401cf07170073c13bc01cf0a0d0073c36e401cf0cb10073c2ffc01cf05410073c0c0c01cf03dd0073c039c023b011d01a9c159406a7059901a9c14d406a7053101a9c14b406a7052901a9c149406a709ad01a9c32e406a7035d01a9c17bc06a7037501a9c0e0406a70d1b01a9c005406a7008501a9c0d4c070b0b9d01c2c1f3c070b01af01c2c069c070b03f301c2c22d4070b075b01c2c0b9c070b03a1066940dd60a4a037584d680dd619720375818180dd60a7e0375829e80dd606220375800380dd6032e037584c680dd6018a085481aec283406bb05bb01aec150c06bb04ab01aec1c5c06bb053f01aec129406bb04ef01aec1e0c06bb056501aec166406bb053501aec14c406bb052d01aec14a406bb052501aec26b406bb0cb901aec14f406bb040d01aec01fc06bb040301aec11cc06bb047b01aec334c06bb035d01bac001c06eb0197034c40d76141a035d829480d760a4a035d84d680d761972035d829f80d760a86035d86ac80d760b76035d825580d760e2e035d825280d7609de035d81c080d761232037a808ec039c023b0307008ec14fc023b04a5008ec0c0c023b0add008ec0f74023b0081008ec1e0c023b05cd008ec14dc023b0533008ec14bc023b002b008ec01fc023b05bb008ec150c023b04ab008ec2f8c023b0343008ec3564023b0db9008ec1504023b0159008ec0e14023b0403008ec11cc023b0479008ec11ec023b047d008ec334c023b039d008ec0e34023b0cb9008ec047406bb014701aec0d7406eb0bbf01bac0eb406eb005d01bac012c06eb08ab01bac1ee406eb0bbd01bac1fa406eb084f01bac053406eb0d1b01bac15b406eb02fd01bac2fcc06eb0cad01ba40eb602b203ad81ee80eb60f6203ad82a080eb60a7a03ad836480eb611da03ad82be80eb60f7203ad847c80eb6156e03ad835b80eb6030606a481cec39541c69038d82dd80e360a86038d825580e360a7e038d825280e3617c6038d81a180e360a7a038d86dc80e3602b2038d82f380e36141a038d84d680e360a4a038d829480e360a5a038d829880e360a6a038d83c980e360b32038d83e980e360a46038d81ee80e360f06038d82e680e360a6e038d829980e360a5e038d829580e361ab2038d85ff80e360a82038d86cb80e360ad2038d854b80e361baa038d82ee80e36011a038d81c480e360d92038d839080e361342038d840580e360186038d802a8162a0713052501c4c14a40713052d01c4c14c40713053501c4c1664071305dd01c4c375407130a9701c4c36e40713054101c4c0274071300a701c4c20a40713080901c4c2f640713056b01c4c0c3c0713063f01c4c0cb410cd038582dd80e160a860385825580e160a7e0385825280e1617c6038581a180e160a7a038586dc80e1602b2038582f380e1607ba038583c180e160b9a0385829b80e160a660385829780e16081a038586ac80e16141a0385865880e1617fe038582a080e1615da0385850c80e160d2e0385823a80e16018a0385806380e160182038580cb80e1603220385839080e1600ba0385802580e16014e038582b980e16070a038984d680e261b3a038986cb80e260a52038986ea80e2610120389829680e260efa0389829a814c2070b054101c2c2ad4070b03dd01c2c1ec4070b0bff01c2c14f4070b0cb901c2c051c070b08ab01c2c3644070b0b7d01c2c1ee4070b03ad01c2c2ef41201) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x11d80738047614ae011d8292804760a52011d8296804760a62011d829a804760b32011d82b28047616b6011d82e6804760a6e011d8299804760a5e011d8295804760a4e011d8015804761cbe011d80f680476141a011d8732804760a7a011d82068047617c6011d81a1804761ab2011d86dc804761b2e011d808e8086e171a021b86d18086e002a021b80578086e0706021b80e28086e15be021b83df8086e0436021d840c8087608f6021d85498087607e6021d8452808761172021d80a4808760ee6021d804f8087602be0578810dc2a5c04370693010dc08140437020706e34047613de011d80738047614ae011d8040804760f06011d82e6804760a6e011d8299804760a5e011d8295804760ad2011d86cb804760b76011d82a1804760956011d838b804760a7e011d82528047609de011d8292804760a52011d8296804760a62011d829a804760b32011d82b28047616b6011d8506804760a4e011d8732804760676011d801580476060e011d85f180476066a011d80a3804760436011d8649804760ad6011d832d80476023a021d811b808761942021d82668323a023b09ef008ec039c023b0a57008ec0204023b0783008ec1734023b0537008ec14cc023b052f008ec14ac023b0569008ec00ac023b0a0d008ec149c023b0e65008ec1494023b0529008ec14b4023b0531008ec14d4023b0599008ec2d6c023b0d97008ec16ec023b0543008ec12ac023b0717008ec14fc023b04a5008ec13bc023b) (ReplayFast.packedGroup 1 0x11d82dd804760a86011d8255804760e2e011d829f80476094a011d8277804760102011d83c18047613de))))
def a8 : List (Nat × Nat) := [(115,0x7101820b003c807803a019), (142,0x7101820b003c80a003c01d), (442,0xbf01c40bc04a012008003c81c4052019), (452,0x1d00bf45d10e204641820a904001e40e206b032016005e024), (462,0x1c40bc04a01000790388160052024), (470,0xaa81c40bc046010007e03c81c80c205a02a014006002000f0074032011)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd59005ec0204017b0cff005ec1e0c017b002b005ec01fc017b09ef005ec1c5c017b04ef005ec02f402730565009cc166402730535009cc14c40273052d009cc14a402730525009cc295c0273099d009cc0f7402730007009cc36f4027300d9009cc039c0273013900dac1d1c036b01b500e6c0474039b074b00e6c0054039b03eb00e6c1c2c039b07c700e6c030c0ce101b58294806d60a4a01b5870a806d6062201b5803f806d60a7e01b582a1806d61ab201b584f7806d60a7a01b5839e806d60fb601b5854b806d6173201b58588806d6036a0abe808ec088c195900e782948039e0fd200e785de8039e0cf600e7839e8039e0e9600e7817e832b2017b0e15005ec16ec017b0543005ec12ac017b053f005ec1294017b0be3005ec3564017b0081005ec33fc017b002b005ec01fc017b09ef005ec051c017b00bd0073c14d401cf05310073c14b401cf05290073c149401cf0a570073c267401cf00070073c285401cf074b0073c036401cf07e90073c19ec01cf073d0073c0bf4195900d981ee803660a7a00d98204803660a8200d9802d80366009600d98455803660d8a0b72805ec051c017b0e15005ec14f4017b0409005ec16ec017b0543005ec12ac017b053f005ec1294017b0be3005ec3564017b0081005ec33fc017b0783005ec00ac017b007f005ec0d0c017b09ef005ec2ffc017b0541005ec2d6c017b0785005ec02f401b300e7006cc1c5401b3011d006cc19a401b30761006cc1a6401b3005b006cc012c01b301fb006cc079401b300d900e6c1df4039b0b4d00e6c1014039b03e300e6c1c24039b0e6f052b4047600fe011d829e804761c2a011d8073804760e2a011d805e804760b76011d82a1804760956011d829f80476094a011d85f1804761ab2011d80408047619fe011d85ad804760b32011d80a3804760812011d8188804760f06011d82e6804760a6e011d8299804760a5e011d8295804760056011d81a18047613de011d85ff804760a82011d8003804760f8a011d852b8047600a2011d8292804760a52011d8296804760a62011d808e8073613e201cd857480736127601cd83948073602ce01cd87318073601ee01cd83df80736039a021b810d808de0ad602378047808de065202378387808de061e02378035808de0fb202378631808de1cae02378199808de199602378198808de1666055e8047c14f4011f05410047c03dc011f07830047c1e14011f0bff0047c1df4011f09130047c023c046f01e102c74086e0a7a021b82048086e17fe021b847d82052023b0525008ec3854023b052b008ec01fc023b05bb008ec150c023b04ab008ec14fc023b04a5008ec2f8c023b0343008ec3564023b0541008ec016c023b009f008ec02a4023b01bb008ec19dc023b0d65008ec3014023b02fd008ec15ac023b056d008ec395c023b0667008ec0cc4023b033305164039e017a00e780a38039e1c2a00e782dd8039e0a8600e782558039e0a7e00e782528039e17c600e786ac8039e010200e7867f8039e0f0600e782e68039e0a6e00e782998039e0a5e00e780158039e068600e784f78039e0a8200e782008039e07de00e781f68039e07d600e780738047614ae011d806c804761362011d833b8047600f6011d83e2804760f1e011d8455804761cae011d80dd8047606620a7a806cc16ec01b30543006cc12ac01b3053f006cc129401b30be3006cc356401b30cff006cc1e0c01b30343006cc2ffc01b30541006cc016c01b301fb006cc1aec01b3066f006cc19ac01b30e63006cc0364023b00e1008ec058c023b0913008ec1efc0d2100e7870a8039e0b7600e782a18039e095600e7829f8039e094a00e785f18039e1ab200e780408039e19fe00e783c18039e005600e781a18039e000e00e785bf8039e0cd200e787318039e00b606ba805ec051c017b0e15005ec14f4017b0409005ec16ec017b0543005ec12ac017b053f005ec1294017b0be3005ec3564017b0081005ec33fc017b0783005ec1734017b0537005ec14cc017b052f005ec00ac017b007f005ec0d0c017b09ef005ec0bec017b0013005ec0054017b000b005ec1f14017b05c5005ec01bc017b08f1005ec0c34017b00bd0073c295c01cf0b7b0073c381401cf0a130731402f60a5600bd82a1802f60a7a00bd8292802f60ad600bd82de802f6150200bd8189802f60ada00bd854b802f60f1e0a788040c00ac0103007f0040c16ec010305430040c12ac0103053f0040c129401030be30040c0d0c01030d590040c27bc010307170040c13bc01030a0d0040c36e40103053d0040c103401030081005ec1e0c017b05cd005ec14dc017b0533005ec14bc017b052b005ec149c017b00e7005ec295c017b0e65005ec1494017b0529005ec14b4017b0531005ec14d4017b0599005ec1e14017b0565005ec0474017b0e15005ec2a14017b0853005ec1df4017b021b005ec2e34017b0197005ec35f4017b0237005ec1a64017b00bd0126c002c0f890237829e808de081a023785ff808de0a820237829f808de080202378201808de07da0237834a808de0d2e023782e2808de0182023783b9808de11560237807181cba017b0197005ec14f4017b040d005ec2ffc017b0541005ec14fc017b0e35005ec1a64017b069f005ec1dcc017b07c5005ec02f4046f09f1011bc038c0e5d021d83c1808760f0a021d800a8087607d6021d8500827b204370081010dc1e0c043709ef010dc039c04370a57010dc149404370529010dc14b404370531010dc14d404370785010dc36e4043705bb010dc150c043704ab010dc14fc043704a5010dc2f8c04370343010dc14f404370a0d010dc173404370537010dc14cc0437052f010dc14ac04370527010dc39940437011d010dc38540437007f010dc2a1404370853010dc1df404370311010dc1c5c043704ef010dc166404370565010dc1504043708a7010dc285c043700f7010dc071404370adf010dc1efc043701e1010dc13dc04370207010dc260c04370d77010dc301c04370a0b010dc00540799) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x22382a18088e09560223829f8088e094a022385f18088e0686022386ac8088e1c360223868c8088e00ba0e4c810dc10a40437042f010dc10cc0eb901cd82dd807360a8601cd8255807360a7e01cd82528073617c601cd86ac8073619fe01cd838b807361cce01cd85c7807360fca01cd837580736154201cd81d283942036b05bb00dac150c036b04ab00dac14fc036b04a500dac2f8c036b0d5900dac33fc036b078300dac1c5c036b059900dac1e14036b0e6700dac1f941ca101398003804e607ba0139829e804e608120139829f804e6002a013981f5804e60e16013983e3804e601860670805ec3854017b053d005ec1024017b05bb005ec150c017b04ab005ec14fc017b04a5005ec2f8c017b) (ReplayFast.packedGroup 2 0x46f053f011bc150c046f0d59011bc01fc046f0e15011bc04e4046f0dbd011bc001c046f03dd011bc16ec046f04ab011bc1294046f0be3011bc0d0c046f0717011bc13bc046f053d011bc1b14046f0e4d011bc2c4406b50223829e8088e0a820223807b8088e00aa0223829a8088e0a62022382968088e0b76))))
def a9 : List (Nat × Nat) := [(64,0x3880c105801e403c01d), (71,0x1da8d5e1c404001fc0ec071033019003400b), (94,0xe20304160071014807803a011), (108,0xaa81c409404440600290100074032011), (115,0x6342aa07102200b8058027c0a00300100074022008), (142,0x71019e0b805802bc15a09f), (156,0x1c409400c005a0290100074032011), (218,0x1abc3880c105801e00e0011), (230,0x1bb43880c105801e00e0011), (269,0xdd8073), (270,0x76a35782000e2068033014007803001680a403a011), (273,0x35715503880f106082c00fe05b00e8064022008), (283,0x5f82aa07102300c105801fc0e005b0148074032011)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x783005fc1734017f0537005fc14cc017f052f005fc14a4017f052d005fc14c4017f0535005fc2ffc017f0bd3005fc023c017f056d005fc14f4017f0409005fc3954017f0761005fc31d4017f0785005fc0f74017f0311005fc14ac017f07b1005fc1504017f0833005fc2d34017f0c8b005fc0274017f06f1005fc157c017f011d005fc15ac017f0a0b005fc1f7c017f08e3005fc20a4017f081102f14023e0a7a008f82048023e15660b30803cc02f400f30081003cc16ec00f30543003cc12ac00f30717003cc14fc00f304a5003cc13bc00f30a0d003cc2f8c00f30013003cc38e400f309ad003cc149400f30529003cc14b400f30531003cc14d400f3003d003cc0cd400f30bff003cc00ac00f309ef003cc356400f30cff003cc1e0c00f305cd003cc14dc00f30533003cc14bc00f3052b003cc149c00f30e65003cc2f4c00f303dd003cc0d0c00f30541003cc14f400f307fd003cc014400f300790047c0174011f01fd0047c20cc011f06c10047c2bbc011f08110047c2ba4011f0c230047c05e4011f056b0047c31bc011f0b3902b6401e60a8200798506801e613de007982dd801e60a8600798255801e60a7e00798252801e617c6007986ac801e601020079867f801e60f06007982e6801e60a6e00798299801e60a5e00798295801e60a4e00798009801e61cca00798015801e60ffa00798028801e60a7a0079805e801e601ee0079838b801e609de0079871c801e6135a00798292801e60a5200798296801e60a620079829a801e6007a0079872a801e617fe007985e9801e616b6007982cc801e608120079803f801e60686007985a5801e6169a007982b5801e601c6007980dd801e603fe0079803c8023e0e2a008f803d8023e0d3e008f83878023e1442008f8047802fe0e5e00bf8063823ba00f7053d003dc150400f700f7003dc14fc00f700c3003dc031400f705f30477401e60a7a007982a0801e601ee0079872a801e6066a00798506801e6135a00798292801e60a5200798296801e60a620079829a801e60f06007982e6801e60a6e00798299801e60a5e007982dd801e60a8600798255801e60a7e00798252801e617c6007981a1801e607de0079803d801e600f200bf8489802fe0d8600bf8342802fe18de056c805ec0204017b05bb005ec150c017b04ab005ec1c5c017b053f005ec1294017b04ef005ec2834017b0be3005ec004c017b0e39005ec26b4017b0525005ec14a4017b052d005ec14c4017b0535005ec00f4017b0e55005ec3564017b0cff005ec2d6c017b0599005ec27bc017b0783005ec1734017b0537005ec14cc017b052f005ec14ac017b0527005ec3994017b03dd005ec0c0c017b0873005ec00ac017b007f005ec0d0c017b0bff005ec1504017b053d005ec285c017b0e63005ec3434017b0167005ec02f4017f07fd005fc1b04017f005d005fc06ec017f01e9005fc2d2c017f076f005fc27dc017f0355005fc2884017f05cf005fc0cac017f0715005fc2014017f030d005fc100c017f0359005fc2e8c017f02c5005fc2f2406ad00bd80b3802f61caa00bd82cc802f60a7a00bd8204802f600fe00bd82dd802f60a8600bd8255802f60a7e00bd8252802f617c600bd81a1802f61ab200bd82a0802f61c9600bd802e802f603ce00bd847e802f60ede00bd851081a62007b05bb001ec150c007b04ab001ec14fc007b04a5001ec2f8c007b0d59001ec33fc007b0783001ec1e14007b0599001ec1c5c007b0b8d001ec3944007b08a7001ec1f94142d001380408004e017a001380da8004e0a6a001382988004e0a5a001382948004e0a4a001380408004e017a001380e68004e036a0013829e8004e0812001382dd8004e0a86001382558004e0a7e001382528004e17c6001386ac8004e19fe001380158004e13de0013852b8004e133a001380038004e007a001381118004e0eba00138009802fe035600bf805f81cd20027053f0009c150c00270d590009c01fc00270e150009c04e4002705350009c14c40027052d0009c14a40027074b0009c1294002700d90009c001c002700e70009c36f4002703dd0009c2ffc002705410009c14f4002700f70009c08dc002701370009c1cd4002701630009c1d1c0027005d0009c19ac0027066d0009c0474002700130126c0374049b08f7039e408de0a7e023782a1808de1ab2023783f2808de0682023782dd808de09560237838b808de094a02378277808de062e035a8111c14fc044705430111c35640447007f0111c3854044709ef0111c295c044701390111c001c044703dd0111c0204044700bd0111c06d4044705350111c14c40447052d0111c14a40447053d0111c1024044705bb0111c12ac044704a50111c2f8c044703430111c1c5c044704ef0111c0104044706710111c02fc044703410111c1f940447016d0111c0c5c06b500bf829f802fe0a8600bf86ac802fe00fe00bf870a802fe13de00bf852b802fe027200bf8040802fe017a00bf80da802fe0a6a00bf8298802fe0a5a00bf8294802fe0e9600bf8252802fe005600bf806c802fe133a00bf8003802fe01ce00bf829e802fe081200bf8188802fe0b7600bf8255802fe17c600bf867f802fe068600bf80d5802fe142e00bf809b802fe05d600bf8686802fe05ce00bf81cf802fe074600bf808e802fe0fb60a12801ec27bc007b0a57001ec0c0c007b0081001ec02f4007b01b5001ec3854007b053d001ec1024007b05bb001ec150c007b04ab001ec14fc007b04a5001ec2f8c007b0d59001ec33fc007b002b001ec0c1c007b007f001ec1504007b0223001ec06ac007b0a17001ec384c007b0d0d001ec0b9c007b00bf001ec030c007b003d011bc385c046f02370126c2374049b03d50581408de0a0a03a28111c14fc044705430111c35640447007f0111c3854044701390111c001c044703dd0111c14d4044705310111c14b4044705290111c16ec044704ab0111c1c5c044704a50111c13bc044705410111c088c046f02370126c0174049b08330126c118406b5) (ReplayFast.packedGroup 3 0x533001ec14bc007b0d97001ec3754007b052b001ec1504007b053d001ec1f94007b01af001ec36c4007b0085001ec306c007b0733001ec0174007b009d001ec029c007b0811001ec238c007b0bd7001ec01cc0b89001382dd8004e0a86001382558004e0a7e001382528004e17c6001386ac8004e01020013867f8004e0f06001382e68004e0a6e001382998004e0a5e001382958004e0a4e001380158004e00fe001381a18004e13de0013838b8004e09de001385068004e0a7a00138009800f6135a003d83e9800f61c72003d8732800f610e6003d8292800f60a46003d8294800f60a5a003d8298800f60a6a003d801e801e6017a0079803c802fe017e00d9802e803661c9a0732805fc1494017f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3d81a1800f6141a003d82a0800f6135a003d83e9800f61b2e003d82b4800f60a46003d854b800f61baa003d801e801e61cc600798507801e61c92007980b3801e61c9600798645801e600ba0079804e801e60302007980f3801e6108e0079841e801e615d60079842f801e6027600798193801e60ad60079864281562007b05cd001ec14dc007b) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x3d8277800f617c6003d86ac800f60102003d867f800f60f06003d82cc800f60aca003d8009800f60b9a003d829b800f60a66003d8297800f60a56003d8293800f60056) (ReplayFast.packedGroup 0 0xf607ba003d82dd800f60a86003d8255800f60e2e003d829f800f6094a))))))
def a10 : List (Nat × Nat) := [(9,0x3880c105800a403c01d), (30,0x1abcd0e1c406082c00e201e00e8064020008), (61,0x1c08d5e1c40bf046010007f030809c03a019), (71,0x76a357871025c12803880bc052008), (283,0x17e03880c105801fc0e006001600a403a011)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd590009c27bc002704a50009c32c400270bff0009c15040027053d0009c00ac002700810009c004c007b003d0028c14d400a305310028c14b400a305290028c0e0400a305250028c1d2400a30d1b0028c367400a30a570028c005400a300af0028c021400a309850028c102c00a303dd0028c017400a307cf0028c014400e700130039c00f400e705350039c14c400e7052d0039c14a400e70d1b0039c0e0400e70d9d0039c14fc00e704a50039c150c00e70d590039c00ac00e705250039c1d2400e700af0039c27bc00e70a570039c261400e703dd0039c017400e70e6d0039c027c00e700150039c1f1c00e7053d0039c102c00e70a970039c16ec00e704ab0039c2f8c00e700810039c33fc00e705410039c073400e701950039c287400e706c90039c2ad40eb9005d8057801760a82005d8042801760a7a005d854b801760bd6005d800a801760f62005d85ff80176061a005d81f880176152a005d86db801760f1e005d8424801760eca005d81878017605ee06128028c02bc00a305410028c021400a3053d0028c2a5c00a309850028c17ac00a303dd0028c005400a307b10028c2ffc00a304030028c11cc00a30af50028c1f1c00a30e6d0028c015400a30051002ec027c00bb009b002ec1ee400bb066b002ec39f400bb0d91002ec1fa400bb05f9002ec10fc00bb014503cc400f60026003d82dd800f60a86003d8255800f60a7e003d8252800f617c6003d86ac800f60102003d867f800f60f06003d82e6800f60a6e003d8299800f60a5e003d8295800f60a4e003d8015800f613de003d838b800f609de003d8506800f60b32003d82b2800f600ba003d801e801ce14ae00738732801ce1b2e0073865c801ce028e00738039802f60fca00bd80d7802f606d20db08039c16ec00e705430039c12ac00e707170039c14fc00e704a50039c13bc00e70be30039c356400e700810039c33fc00e707830039c166400e705650039c004c00e7005d0039c283400e709ef0039c173400e705370039c14cc00e7052f0039c14ac00e705270039c00f400e70e650039c051c00e70cb90039c295c00e705690039c365c00e703350039c2d6c00e7002b0039c0c1c00e703430039c398c00e70a0f0039c0cfc00e70073005ec01ec017b056b005ec0da4017b0ad9005ec1ffc0bb9007b84f7801ee0a86007b8255801ee0a7e007b8252801ee0b76007b82a0801ee0926007b803c801ee099a007b8268801ee0dce007b8655801ee0e4a007b85f4801ee04aa007b81188320a00f30c8f003cc341c00f30cc5003cc138400f30c5b065b401ce0b76007382a1801ce09560073838b801ce0a7e00738252801ce09de007385f1801ce1ab200738040801ce19fe007383c1801ce0b32007382b2801ce02ce00738009801ce00ba00738506801ce13de007382e6801ce0a6e00738299801ce0a5e00738295801ce0a4e0073801e801ce1cca007380a3801ce19720073852b801ce0ad2007386cb801ce16b600738015801ce0686007385ff801ce00b60073804f801ce0152007380dd801ce03d2007383f4801ce1b66007384fb801ce05ee007382b5801ce0bba00738553801ce065a08a8802ec16ec00bb0543002ec12ac00bb053f002ec129400bb0be3002ec356400bb0cff002ec1e0c00bb0785002ec173400bb0537002ec14cc00bb052f002ec14ac00bb0a0d002ec391400bb01b5002ec15a41359003d81ee800f60b76003d82a1800f60956003d838b800f60a7e003d8252800f609de003d85f1800f61ab2003d8040800f619fe003d83c1800f60b32003d82b2800f60026003d82e6800f60a6e003d8299800f60a5e003d8295800f60056003d81a1800f617fe003d82a0800f60a7a003d819a800f6007a005d8039801761972005d80a3801760006005d83dc8017616fa005d85bf80176156e005d8028801760016005d8586801761cc6005d802e801e60f1e007981ea801e611be00798364801e6070200798394801e60a5a0079841b801e60a620079857a801e60ab20079868d801e60ada007985f9801e618f207388039c00f400e705bb0039c150c00e704ab0039c1c5c00e7053f0039c129400e704ef0039c2f8c00e70d590039c020400e70cff0039c1e0c00e705990039c159400e700130039c173400e705370039c14cc00e7052f0039c14ac00e7002b0039c0d0c00e70a0d0039c150400e7053d0039c26b400e707d30039c365c00e705230039c375400e700790039c398c00e70db10039c06bc00e700850039c306c00e70c8b0039c01ec00e708110039c02f400e7009d0039c029c00e708e30039c2f5c00e7007302e2402f607ba00bd829e802f6081600bd85ff802f60d9200bd849a802f60e5200bd82e2802f602c600bd81dd819aa00f7005d003dc02a400f701ff003dc01ec17ad00798009801e60b76007982a1801e609560079829f801e6094a007985f1801e61ab200798040801e619fe007983c1801e60b9a0079829b801e60a6600798297801e6141a007984d6801e61b2e007986ea801e6152e007983e9801e60a460079801e801e607ba0079838b801e609de007982cc801e60aca007985ad801e60a5600798015801e60686007985ff801e60a820079829e801e602ce00798724801e619160079803c802f600ba00bd8054802f603d200bd8364802f60ede00bd84fb802f60e5200bd82e7802f6110200bd806f8234200f30167003cc2a5c00f303dd003cc14f400f3040b003cc2ffc00f30543003cc150400f306bb003cc2bac00f306c1003cc0eec00f300dd003cc171400f303c3003cc24d400f300a702e3400f60026003d803c800f61b3a003d801e802f60a5200bd8298814b200f303dd003cc16ec00f30543003cc12ac00f30717003cc14fc00f304a5003cc13bc00f30be3003cc356400f30081003cc33fc00f30783003cc166400f30565003cc00ac00f30343003cc2ffc00f30541003cc14f400f30147003cc2df400f30b7f003cc398c00f30167003cc392c00f3005d003cc060400f30833003cc1b1c0e51) (ReplayFast.packedGroup 4 0xf60a82003d8009800f6009e003d84ea800f6002a003d85ff800f60a7e003d82a1800f61ab2003d8337800f601c6003d829e800f600ca003d82f2800f6013e003d8587800f61986003d8015800f60a5a003d8298800f60a6a003d80ff800f600b6003d872f800f6155a003d82dd800f60956003d838b800f6094a003d8277800f6060e003d84f7800f6141a003d8184800f60c36003d8181800f600fe003d85f1800f60686003d8658800f61a62003d834d800f6105a003d82b8800f601be003d82e2800f608be003d801e801c600a2007186e7801c600ba00718644801c6136e007180da801c61b0e0071868e80e0a00bb0841002ec143c1361005182cc801460b76005182a18014609560051829f80146094a005185f18014606860051838b8014609de0051829e801461b16005182b280146140e005180d1801460f06005182d7838fa007b0541001ec027c007b082d001ec016c007b0e5f001ec0054007b053d001ec29dc007b07c5001ec01c4007b0bbd001ec1bd4007b0583001ec281c007b013d001ec050c007b05cb001ec11040841002b804f800ae00ca002b800a800ae0026002b8556800ae13aa002b803f800ae0a7e002b82a1800ae1ab2002b82dd800ae17fe002b82a0800ae0a7a002b81c0800ae0e7a002b805a800ae07d6002b853b800ae0d36002b8187800ae0186002b8189800ae17ce002b817e818e20027053f0009c150c0027))
def a11 : List (Nat × Nat) := [(9,0x1c406082c003c01d), (21,0x6342aa071023a0c105800b403a011), (30,0x15503880c105800e006002d0120074028011), (40,0x35787102fc0c105801e80da06a032018007c02d), (46,0x2200c1038818406001f00e8044018005), (60,0xe203f01cc0c105802b415209c), (61,0x1c407f83f01e00c105802b415209c)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8186cb802060a6e00818299814ba00e7005d0039c004c00e70aad0039c00ac00e7003d0039c005400e705bb0039c150c00e704ab0039c1c5c00e7053f0039c129400e704ef0039c0c1c00e709ef0039c283400e703090039c186c00e703030039c150400e7004f0039c275400e70be30039c0d0c00e70d590039c33fc00e700730040c23a4010303e90040c022401030081004ac38fc012b0479054d40206028e008182a080206009e008184ea8020617fe0081829e80206038a008180b88020617de008185f8802060a02008180fd8020607b200818021802061976008180aa802061362008182bb81a9a00e705410039c16ec00e705430039c12ac00e7053f0039c129400e70be30039c004c00e709d50039c2ab400e7002b0039c00f400e700710039c356400e70cff0039c005400e703430039c2ffc00e701470039c2bec00e7004f0039c36e400e7053d0039c11dc00e700df0039c335400e70af70039c2bd400e70b230039c1cac00e70a9b0039c17bc00e705ad0039c1ca400e70adf071f401c6011600718474801c603c2007180ee838fa00bb0015002ec16ec00bb0543002ec12ac00bb053f002ec129400bb0be3002ec0d0c00bb0013002ec2ffc00bb0147002ec2bec00bb0aad002ec00ac00bb003d002ec150400bb004f002ec275400bb007f002ec356400bb0db9002ec14f400bb0409002ec0fac00bb0715002ec017400e30cff0038c38d400e301970038c214c00e307730038c1ba400e309ed0038c067413b5005d81f5801760b32005d800a8017617fe005d82a0801760f06005d85ad80176043a005d83c2801761442005d850080176102e005d82368241a00b70599002dc004c00b70aad002dc00ac00b7003d002dc005400b7007f002dc16ec00b70543002dc12ac00b7053f002dc129400b70be3002dc0d0c00b70db9002dc14f400b70c89002dc06d400b705cd002dc1e1400b70537002dc335400b70533002dc14bc00b70051002dc365c00b703eb002dc2a1400b70853002dc016c00bb078b002ec0e0c00bb0793002ec05c40799005b80098016e155a005b80158016e007a005b800a8016e0a82005b80278016e0b76005b82a18016e0956005b829f8016e094a005b85f18016e0686005b86ac8016e151e005b82ab8016e1a42005b82e78016e01160af68028c322400a307870028c290c00a305230028c1e1400a30cd50028c166400a3053f0028c150c00a30d590028c12ac00a30d8f0028c266400a30a8f0028c155c0f45003d82dd800f60a86003d8255800f60e2e003d829f800f6094a003d8277800f6060e003d84f7800f6141a003d8009800f60612003d830d800f60606003d85f1800f60686003d86ac800f61972003d870a800f61b0e003d81c0800f60a5a003d8298800f60a6a003d82cc800f61b1e003d80da800f61b16003d8547800f61a3e0d208015c0054005700130015c2ab4005705bb0015c150c005704ab0015c14fc005704a50015c2f8c005703430015c36e4005705410015c14f400570e5f0015c00ac007b03fb001ec1014007b03e3001ec00f400a30cb90028c385400a30c890028c0e0400a3052d0028c14c400a305350028c01c400a305990028c06d400a30d8b0028c348c00a307290028c1dcc00a301c9035a400f60026003d8015800f607c2003d82fb800f607c6003d8200800f607f6003d800a800f6155a003d82a0800f6009e003d84ea800f60a7e003d82a1800f61ab2003d8658800f60a7a003d801e8014600b6005180308014601420051806a8014604020051857b801460cf20051845c8014601be005183eb8014616ce00518045801460086005181e380146070200518066801460a5a00518298801460a6a005182cc8014600e60051802e801461a46005186c580146034200508039c11d400e70cd50039c100400e703fb0039c150400e700130039c013c00e709d50039c16ec00e705430039c12ac00e7053f0039c129400e70be30039c0d0c00e70d590039c32c400e7053d0039c072400e7083f0039c1ecc00e70e630039c2a741afd005d82dd801760a86005d8255801760e2e005d829f80176094a005d8277801760e52005d83c68017616260c88802dc005400b70541002dc013c00b7003d002dc24ec00b705f7002dc1ec400b709d5002dc2ffc00b7053d002dc179400b70681002dc1a2c00b707d7002dc171400b70047002dc112c00b708e9002dc1a6c00b70477002dc026c00b70701002dc15ec00b70677002dc11c400b70127002dc048c0b19003d84ea800f60a82003d829e800f600ca003d804f800f60bca003d84168171200570e5f0015c0054005700130015c2ab4005705410015c013c005709d50015c14fc005705430015c356400570bff0015c14f40057066f0015c016c005700650015c027c005700e30015c07fc005705e50015c00ac007b052d001ec14c4007b0535001ec01c4007b0b0f001ec00f400bb0cc3002ec0fe400bb040d002ec2be400bb082d002ec06d400bb00df002ec171400bb01a1002ec017400a10071829a801c60b3200718032801c60b76007182a1801c609560071838b801c60a7e00718252801c609de00718183801c613de00718506801c6002600718184801c60c3600718181801c60a8200718027801c613aa007185f1801c60686007186ac801c61b720071829e801c619720071870a801c61912007180da801c61b16007186c3801c60b9a00718395801c61a3a007181c1801c615be0071857381ca2007b053f001ec150c007b0d59001ec14f4007b0013001ec2754007b0541001ec013c007b0015001ec2ffc007b066f001ec0194007b05e5001ec038c007b009f001ec016c007b05bb001ec12ac007b0717001ec1294007b04ef001ec0c1c007b09ef001ec2834007b0309001ec186c007b0303001ec2c3c007b0cc3001ec00f400e303eb0038c0fc400e300950038c17dc00e305c50038c23a400e3068b0038c216400e307650038c1bdc00e307030038c113c00e301250038c049c00e306a70038c04840b19) (ReplayFast.packedGroup 3 0x73821b801ce18a20073866a801ce0aae05ce802ec14f400bb0409002ec0c4400bb0315002ec30f400bb0c41061f4016e0056005b80098016e155a005b80398016e00b6005d8298801760a5a005d8294801760702005d82928017600ba00508039c166400e700130039c2ab400e7002b0039c00f400e709d50039c01fc00e705bb0039c150c00e704ab0039c14fc00e704a50039c2f8c00e703430039c356400e707170039c13bc00e70db90039c150400e7053d0039c295400e70d8b0039c159400e70aa30039c2fcc00e707830039c269400e70cff0039c01c400e703eb0039c1c5400e7085304ed4016e0056005b80098016e155a005b802d801ce00ba00738039802060f06008186c7802060b9a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5d8298801760a5a005d8294801760a4a005d800980176155a005d81c0801760056005d801e8017613aa005d803f801760b76005d82a1801760956005d829f80176094a005d85f1801760686005d86ac8017613de005d86dc801760a82005d829e80176151e005d867f8017600e2005d85428017610a6005d802e801ce133200738291801ce1486) (ReplayFast.packedGroup 0 0x5d802d801760a6a))))
def a12 : List (Nat × Nat) := [(21,0x15503880c105800b403a011), (30,0x2aa87101820b001880b803a011), (40,0x1abcba05550e20304160070), (45,0x1abc3880c105800b403a011), (46,0x76b0e2030416007003080b403a011), (56,0x1dac2020c103580f8076030016807c03a011)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9d50038c013c00e3005b0038c36e400e3053d0038c103400e306e90038c283400e3002b0038c26b400e305250038c14a400e3052d0038c14c400e305350038c356400e300df0038c017400e303310038c068c00e301a10038c01c40113077d0044c276c01130e3f0044c04d401130c1703b9401c61b72007182dd801c60a8600718255801c60a7e00718252801c617c6007181a1801c60a7a00718206801c60dd20071866a801c6007a00718506801c60056007183e9801c60a46007184d6801c60a8200718009801c6009e007186ac801c617fe007182f7801c60bce00718202801c6066e0071823e801c6029200718038802260152008980dd8022603fe0089855780226100a008986cb802260a5e00898299802260a6e008983a7802260ea2008982e680226194a0089871181e0a00e3033d0038c1af400e3066d0038c268400e303250038c19240a71005d82a0801760b76005d82a1801760956005d829f80176094a005d85f1801760686005d80098017613aa005d80278017600b6005d8506801760056005d84d6801760a4a005d8294801760a5a005d8298801760a6a005d86ac801761b72005d85ff801760a7a005d834e80176013e005d8050801760382005d80748017603de005d827a801761b42005d80378017600ba007182f7801c60bce00718202801c602fa066c8037c14f400df040d0037c275400df05410037c14fc00df047b0037c1b4400df06970037c031c00df017b04d9401761b72005d81a1801760a7a005d8206801760dd2005d83be8017613b6005d871f80176026a005d862281dca00b7019d002dc20a400b70817002dc070400b7046d0343400f60a7a003d8206800f6141a003d8015800f6135a003d8292800f60a52003d8296800f60a62003d829a800f60a82003d8009800f6009e003d84ea800f600fe003d82dd800f60a86003d8255800f60a7e003d8252800f617c6003d81a1800f61ab2003d86dc800f607d6003d838a800f61c6a003d80cb800f61862003d8429800f6029e003d834c800f60d3e003d8062800f600de003d82ea800f6007a005b81dd8016e001e005b82e28016e1ad6005b872d8016e102e005b80f0838fa007b0197001ec14f4007b040d001ec14fc007b00c5001ec1a54007b0405001ec030c007b06e9001ec1504007b004f001ec2754007b0af5001ec1434007b008b001ec38dc111d002b8009800ae00fe002b82dd800ae0a86002b8255800ae0a7e002b8252800ae17c6002b81a1800ae1ab2002b85ff800ae155a002b800a800ae0056003d801e8016e00b6005d829a801760a62005d8296801760a52005d81c0801760a4a005d81f58017600ba00718044801c6028e00718040801c619fe007180cb801c600e2009580d1827b2010300150040c2ffc010301470040c2bec010303eb0040c14f4010307150040c1024010305410040c013c010309d50040c0204012b0193004ac01cc012b0a43004ac148c012b0999004ac0fa4012b0455004ac115c012b0c33004ac2bdc012b0cd3004ac027c012b072b004ac2884012b0ae903ae4020607d60081834f8020613da008181f380206033a008180d080206133200818436802060a460a428038c005400e305bb0038c150c00e304ab0038c14fc00e304a50038c2f8c00e303430038c004c00e300890038c2ffc00e3005d0038c051c00e30afb0038c2ab400e3005b0038c14d400e305310038c14b400e303810038c0fac00e3007f0038c14f400e3002b0038c00f400e307150038c102400e309d50038c356400e30db90038c150400e30e350038c065c00e30c310038c214c00e300810038c053c00e301490038c1ba400e30071004ac38fc012b0585004ac16dc012b0171004ac0f5c0a190089800980226155a0089802d802260a6a00898298802260a5a008981c08022607d60089803f802260a7a0089801580226007a0089802e802260e2a0089819a8022608120089800a802260a8200898027802260b76008982a18022609560089829f80226094a008985f1802260686008986ac802260e2e00898277802261b72008985ff80226012a0089852f80226110a0089817680226133e008981b280226038a008980cb802260d2a008982028022615ea008983378022601120c4e804ac0054012b053d004ac004c012b0aad004ac016c012b0535004ac14c4012b052d004ac0e04012b053f004ac150c012b0d59004ac0174012b08db004ac0cd4012b03eb004ac1024012b002b004ac00f4012b05bb004ac12ac012b0717004ac1294012b04ef004ac0c1c012b09ef004ac2834012b0309004ac186c012b0303004ac2f8c012b0343004ac36e4012b0bff004ac1504012b0d01004ac068c012b07e3004ac3434012b0923004ac0d94012b009f004ac07bc012b0197004ac11e4012b0e09004ac233410c1005d8015801760a7e005d82a1801761ab2005d82dd801760956005d838b80176094a005d82778017600ba009585528025618ae00958453802560fca099e802ec016c00bb0535002ec14c400bb052d002ec14a400bb0525002ec004c00bb0aad002ec00ac00bb003d002ec150400bb004f002ec16ec00bb0543002ec12ac00bb053f002ec129400bb0be3002ec2ffc00bb005d004ac0204012b01cd004ac3144012b0a43004ac148c012b0999004ac36ec012b0c33004ac1bac012b0aa1004ac027c012b0ad901b9402060026008185568020600b60081829a802060a6200818296802060702008181f5802060a7a00818204802060a52008182928020600560081801e80206002a008182a080206009e0081803f802060b76008182a18020609560081829f80206094a008185f1802060686008186ac8020613de008186dc8020617fe008185428020610a60081803980206148600818291802061332008181f38020608aa0081822b8020618660081861b8020615e60081866980206013e008182e78020615d20081869181d7200e70cb10039c2ffc00e705410039c0f5c00e70e090039c21b400e705710039c022c15e9) (ReplayFast.packedGroup 3 0x5410044c004c0113004f0044c2754011305bb0044c150c011304ab0044c14fc011304a50044c2f8c011303430044c356401130db90044c2ffc0113053d0044c0224012b051d004ac0214012b0d97004ac14bc012b0533004ac14dc012b05cd004ac1dec012b0783004ac38fc012b0823004ac373c012b0405041940226141a008984d6802260a4a00898294802260a5a00898298802260a6a008980098022613aa008982dd802260a8600898255802260a7e008982528022617c6008982a0802260a7a00898072802260412008985f7802261c7e008983c1802261cb6008984f580226008605c48038c150400e305bb0038c150c00e304ab0038c14fc00e304a50038c2f8c00e303430038c004c00e3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1b80158006e135a001b82928006e0a52001b82968006e0a62001b829a8006e1ab2001b85ff8006e0fca001b81b88006e02ce001b80d18006e08f2001b86d08006e1002001b802e8006e0bde001b82c88006e03f2001b80428006e0d96001b827a8006e00de05a88007c0524001f014f0007c006c001f000f0044c28340113002b0044c26b40113) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1b82dd8006e0a86001b82558006e0a7e001b82528006e17c6001b81a18006e0026001b84ea8006e009e001b802d8006e1b72001b829e8006e081a001b83748006e141a) (ReplayFast.packedGroup 0 0x6e0a82))))))
def a13 : List (Nat × Nat) := [(7,0x1c406082c00f807a03c81a00c205901680a003a00d), (13,0x1c406082c00fa07a03c81c40d006101800b404801d), (21,0x3880c105800b403a011), (30,0x3880c105801e40e206101800b405201d), (45,0x10007103581a007c03b01800b404801a), (56,0x1c406082c00f607903881a00c204c01800b404801d), (57,0x76a0e201980c803801800b404802000e806802600c), (64,0x1da8ba05550e204a010007103080c005a029010007c03a011)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1a182a0806860a7a01a1836282bfa033b023b00cec0ad40c510195840e8065619fa09ac802ac0f6c00ab005503cc4064e04920193810f818aa02f70bff00bdc2f7c02f70d0b00bdc266c02f70e010336405e60a7a017982a6805e60a760179865f805e61a26053880b1c166402c7079d00b1c32bc02c7053900b1c153c02c70a8503c94051606320d3880a1c022c0287008d00a1c1d540ad5013b8174804ee08f2013b829b804ee1812013b8356804ee0e9e013b8198804ee181606228093c2f7c024f0d0b01b5404960a8201258294804960faa0125870781d220247038b0091c383c06f9012182a0804860a7a0121807b804861b32012181048305201d30bc10074c383c06ed00e782958039e0a4a00e782b48039e17d6056c8071c14cc01c707530071c14dc01c705cd0071c1e0c01c7054d0071c129c01c706510071c1ddc01c702b906634036608b600d9846380366077208c4800bc005c01b301650544403560d0600d5810781a4a017f04ad005fc1924017f02db005fc3314017f09c9005fc12ec16dd00bd8254802f6094e00bd82a2814fa016b04b1005ac12b4016b054502a1402a6096a00a9825b818ca012701890049c070c012701470049c142c012701d3027c402260a660089829b802260b9a008983c1802260a76008981d5802261b72008982dd802260a86008982a0802260666008980d3802260362008982da802260b4a008986d5802260ea20089823d802260112009381608024e058a009383e48024e1146009383a98024e012a009380ef8024a012b053b004ac38fc012b0539004ac0b640c8d009384ce8024e1b2a0093829b8024e1ad2009382e68024e193a009385ff8024e0a82009382dc8024e0fde009387138024e03f20093853d8024e0e9e009381a78024e0596034c8044c14cc011305370044c35a4011305cd0044c16d40113047b0044c36e4011301a70044c36ac011306970044c06c4011307510044c0ccc011307830044c14ec011303ab0044c3274011303350044c16ec011305430044c15040113053f0044c01c4011306190044c192c011301df0044c16e4011307ef0044c366c011302df0044c07e4011304f50044c228c011301470044c05640113059f0044c1d4c01130cf50044c226401130d950539401c61c7e0071829c801c60a760071816c8185200cf00670038c141c00e3018504d940196193a0065829e80196081a0065819a80196060e006582a18019609560065829f80196094a006582dd801960a8200658506801961ab2006585f18019600fe00658009801961c7e006583c1801960b9a0065829b801960a6600658297801960a560065803880196028e006580bd80196135a006584d9801960ad600658032802260de600898200802260d3e008982b48022619260089803d80d7a00e307830038c327400e3014f0038c085c00e30db90038c150400e300710044c346c011305290044c14b4011305310044c14d40113088f0044c27ac011301850283401c60a8200718027801c6042e0071829e801c6081a00718374801c60292007180a7801c617fe0071829f801c610a60071834f801c6080200718336801c612e200718071801c60376007180b5801c609ea0071866181e020037053d000dc103400370335000dc150400370013000dc013c003709d5000dc01fc003705bb000dc150c003704ab000dc14fc003704a5000dc2f8c00370343000dc356400370717000dc13bc00370db9000dc340400370167000dc11e40037001b0038c327400e300710044c065c011305d50044c0ce4011300c50044c031c0113069f0044c100401130aeb0044c1f74011300650044c06ec0113033d0044c26cc011303270044c05ec0113064b0044c0ccc115100718009801c6003a0071829b801c60a6600718297801c60a560071800d801c6193a007186dc801c60b76007182a1801c609560071829f801c6094a007185f1801c606860071829e801c608f2007182f7801c602ce0071819a801c60e2e00718277801c61ab200718680801c6067e007180aa801c6081a00718183801c613de00718506801c606120071830d801c60a8200718027801c613aa007185ff801c61a3600718294801c60a5a00718298801c60aa20071829a801c6007a007184d6801c61b92007180a3801c600ba007183b9801c600de007180c8801c619e6007185ed801c60fba007186c0801c607c2007180f5801c603ca007182fb801c60bca0d5e8037c1ba400df0cd50037c1fbc00df07f10037c07e414f5005d80b5823d2007b0569001ec15ac007b0bc50650400761b72001d82dd800760a86001d8255800760a7e001d82528007617c6001d81a1800760a7a001d823c800760bde001d80a480076029e001d84ea800761ab2001d82a0800760b9a001d83fd800761aba001d83bd800760fde001d86e6800761b560c98800dc059c0037014f000dc0cec00370541000dc004c0037004f000dc2754003705bb000dc150c003704ab000dc14fc003704a5000dc2f8c00370343000dc356400370a0d000dc2ffc0037002b000dc3684003709ad000dc07a4003701ef000dc07cc0037093b000dc2bac00370401000dc1fcc0037000f000dc395400370093000dc365c00370c3b000dc14bc003709c1000dc14dc0a65000f82dd8003e0a86000f82558003e0a7e000f82528003e17c6000f81a18003e17fe000f86d08003e03de000f82a08003e1ab2000f80098003e009e000f80f48003e15d6000f82008003e0fe6000f80b38003e1276000f85068003e0056000f84d68003e08f2000f801e8003e0bda000f80078006e1b2e001b86d58006e0a5e001b829b814ca001f001d0007c00f4001f053d0007c1034001f0a0d0007c00ac001f09ad0007c1494001f05290007c14b4001f05310007c14d4001f05410007c004c001f004f0007c2754001f05bb0007c150c001f04ab0007c14fc001f04a50007c2f8c001f03430007c36e4001f005b0007c01c4001f001b0007c003c00bb05e7002ec1a5c00bb0135002ec11ec0f25) (ReplayFast.packedGroup 3 0x1ab85d8806ae12360a3680bfc13ac02ff04a900bfc1b7402ff04d70329405f602fa017f80bf813d2016703030059c042c016701050059c041c016707170059c30340167053d0059c101c01670bff0059c14a4016701ab0059c04940167074b0059c02cc179901b18294806c6060601b18088806c6021601b18082806c6020e01b1838b806c6181a01b1829e806c6080e01b182e8806c617fe01b1821a806c6182a01b181f4806c6133201b18291806c6148601b180d5806c6024a01b183a5806c601660bcc80d5c14a40357030300d5c042c0357010500d5c041c0357071700d5c30340357053d00d5c101c03570bff00d5c2fb403570cf100d5c1d240357096505e64068607ba01a1808280686020e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x16f819a805be0962016f8105805be0316016f80b7806ae034a01ab8358806ae0d2601ab819e806ae12f201ab8300806ae064a06a280d2c0d04034b051700d2c1444034b034700d2c0bb4034b01ad00d2c069403570df306a4405be0682016f828b805be0a22016f81a3805be068a016f8176805be02de01ab82a3806ae1be601ab86a8806ae0abe) (ReplayFast.packedGroup 0 0x16f8109805be0576016f8191805be0952016f8176805be09d6016f8330805be0672))))
def a14 : List (Nat × Nat) := [(7,0x3880c105801f40f207103080c005a01d), (11,0x8003081780a004d0100074034011), (13,0x1c406082c00fa07903881840b201d), (14,0xd621c406082c00fa07903881840b201f), (30,0xbf45d10e203fc1f80f006482e016009e04e0264058028), (42,0xf007203001640ac05402400ec03a01b), (46,0x8003e81d00c205b02800ec04001f), (50,0x1c406082c00fc07c03c81c40d006603081700b203e016009803a016), (51,0x10006102f01700a003e01d807c03a016), (55,0xe0617804001f40f207103401980c205c01d80e0060011), (56,0x3b583d81bc0c105f02ec0fc07c), (68,0x75632f87101ec0c103f01e40e206f033016c07002f01600a003c01c), (73,0x25e07903b81c40dc06102f00c0040011), (74,0x3b583d81dc0c105f02ec0fc07c), (84,0xfe070037c1aa09e), (89,0xc685d02aa071028209c0488104056019), (90,0x3f417a04e), (94,0x3e417204e), (95,0x3f41e80ec07403981b80d806a82ec1700b2), (106,0x10007f03b01c40dc06c02f014007c030), (108,0x7c03c01d40d406903301680ac054), (113,0x32f83d81e80e806d02dc0f0048), (115,0xc6c5d10e202c005c028), (116,0x1c407c030012207802000b8050010), (144,0x71010007f03c81740b602a), (145,0xe203e01c009103c018005c028), (146,0xc681c40560244056028), (147,0xe2030015c09904880b803c01c), (157,0xd121c40be03fc1e20e106802c010007d03d01e408203c), (161,0xba20ae05601ac07602b), (162,0xc6c5d10e20244082031), (177,0x35785e02500fc07c02000f806a03200dc060029), (183,0x6870e285041fa0f906c83501920c103f81c40cc061), (188,0xed61c40bc03e01e208003f01bc0ce038), (189,0xba01c408e030013209102e016c040014), (190,0xb801c40d806803081740b2030), (191,0x2000fd07c839c1b00c1), (201,0x3c41a00af050027c12208c), (202,0x5d00e203e41c20c0), (206,0x3841bc0dc06c032413e091), (208,0x2aa071028202000e8068032011), (210,0x1a1c38a0fd07c83501920c103f81c40de066), (216,0xc685d00e2050413809102e816c082019)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xfb86ff803ee0a9600fb8158803ee14d600fb8297803ee0a9200fb86a8803ee053e00fb814e803ee050e00fb8190803ee063600fb80c5803ee041600fb807d803f60ade00fd8133803f61a9a00fd829d803f6168200fd83bc803f614660958807dc082c01f701d7007dc0d1401f70347007dc144401f7052d007dc0aa401f70751007dc154401f70113007dc045401f70531007dc157c01f705cd007dc1e0c01f702af007dc1f2401f70dff007dc152401f7054b007dc09b401f70275007dc0ac401f70a6b007dc0c6c01f70407007dc033c01f70261007dc288c01f70567007dc153401f70de9007dc055401f70539007dc1a5c01f70337049f4033e0b9a00cf83c18033e1a9a00cf829d8033e0ef20a3e8013c24ac004f0be50013c21cc004f0027051d4032609d6093e8030c09c400c302730030c09bc00c307170030c1d7c00c3095d0030c253c00c30dff0030c0d1c00c300fb0030c03f400c30d510030c14d400c305310030c14b400c305290030c149400c303430030c12cc00c30a270030c093400c303210030c0adc00c302b30030c0a5c00c302930030c28d400c309ad0030c187c00c30d3f0030c127c00c304a10030c0ce400c309410030c187400c307490030c268c00c300070030c0184019302650064c09a40193025f0064c1cfc0193073d0064c2454019307410064c009401930a2f0064c033c12a90061829a801860a6200618296801860a52006182928018613460061819c801860e2e006184ae80186144a006181a280186068e006186ff8018606920061807d8018601fa0061807f801861aa2006184ce8018617ca0061833d8018600c200c9806780326108a00c9812a803260e7e00c985d780326165e00c981fb8032204ab0267012ac0b4404ab0df7012ac0ea40ac1024d838b80936068e024d84ae809360ebe024d851380936129e024d82598093604e2024d81398093604de024d851280936068a024d86ff809360692024d807d8093601fe024d86a8809360a6a024d8298809360a5a024d8294809360a4a024d81a1809361bd6024d84b1809361322024d819980936199e024d86738093615ca024d826f809360646024d814c809360576024d815c80936057a024d86fb809360e7a024d840180936198a024d84d1809360752024d83318093609b2024d826d809360ac2024d83a4809360cc2024d824e80936049a025584ce809560b2e02558013809560076025585a18095611ca0255839f80956000e025584f48095614ea09ac8126c0d1c049b05350126c14c4049b052d0126c14a4049b05250126c0994049b0de30126c1cfc049b09ad0126c257c135d024b86978092e0966024b8157833aa04930d410124c37bc04930d5b03134088e01fe022386a88088e14c20bb88088c0d0c02230b0b0088c333c022302230088c2eec02230cc50088c0b3c02230b09030a403960ebe00e5849580396022200e580728092603f6024983458092614860586811dc35040477021d011dc33340c4902398258808e6068e0239816c808e61bae023985b8808e604620239824e808e6129602398372808e6098e063c8118c095c046302590118c12440db5022981a1808a606360229807d8165201f30529007cc1cf401f3073f007cc149401f30baf007cc267401f3099b007cc268c01f300f90114c009c045303dd04ba403d60a5a00f583a0803d60a5200f5839e803d6122a00f5839f803d60a4a00f581fa803d6175e00f5807a83792044b04cf0112c0b5c044b0b0b0112c191c044b05fd0112c131c044b04c106634088e0686022382718088e09be022383228088e09d6022385dd8088e059a0df0810fc0d0c043f0df5010fc2eec043f0d110585408761a820622810bc0784042f008d02e94072e0d2601cb83cb8072e039609da8109c098c16d5020982ef808260a8a020982af808261a2e0209813e8291a03f703db00fdc0f6403f7051300fdc37fc03f70de7008040766044a087e80c1c0bdc0307000700c1c268c03070bdd03014060604be018184cd8060615a6018181148339200a709490029c24a419c5001180b2800460a0e001180ec800460302001180c18004607ba001182098004602b2001183c880046126a001182e2800460d82001180088014e07fe005385448014e0d9e0053802981ca2037f050700dfc246c037f07a500dfc057c0e5100b1805882f4203330c5500ccc0bbc171d00b784a4802de063e00b783db802de033200b780f9802de135a00b7805b806fe118201bf80df81a1203e7024b00f9c08e414c501ad80cb806b6035a09e680e9c126403a7025d012b406ee08160b8680d5c0b8c035702e500d5c12ac0357034500d5c0d1c0357028500d5c145c0357051100d5c12a403570ae500d5c198403570d1100d5c37e403570dd700d5c2aec0357060500d5c18f4035704d100d5c138403570a6d00d5c12e403570499036c405be020e016f8176805be0962016f828b805be198a016f8501805be064a016f8275805be139a016f8296805be0a52016f8292805be068e016f851a805be15ca016f82fd805be0952016f8688805be0646016f8148805be0536016f815c805be057a016f86b6805be13b2016f8663805be1346016f8198805be19ee016f8270805be0992016f815f805be0e96016f84cd805be02de01ab84ce806ae158201ab83a0806ae09320a6c80b7c041402df026500b7c05bc035702a700d5c18ec0357054b00d5c0c04110d016f8294805be0a4a016f8526805be14a2016f8524805be135a016f839e805be0a96016f8034805be002a07948065c0d040197029b0065c35b4019702bd0065c0d1c019702990065c0ae4019704a90065c0bb4019704eb0065c1984019703390065c17ec019705170065c1444019703350065c043c019706d90065c13440197032b0065c1374019706050065c27740197016f0065c14c40197052d0065c1d04019705290065c1cfc019705250065c0fd40197040b0065c03dc019700c90065c032c03570baf00d5c24540357026900d5c294419f5) (ReplayFast.packedGroup 3 0xfd82a4803f61bc200fd8136803f604e200fd8139803f604ea00fd86a8803f6068e00fd8150803f6053e00fd814e803f6064200fd818d803f601fa00ff82b7803fe080e00ff8080803fe126e00ff8714803fe082e00ff829c803fe127e00ff856d803fe093e00ff84a180db201fb0345007ec0d1c01fb0113007ec045401fb05cd007ec1e0c01fb0549007ec152c01fb0d51007ec14b401fb031b007ec097401fb0267007ec159c01fb0d4d007ec14ec01fb0415007ec1de401fb09b9007ec256401fb0a39007ec0834168100fb81a2803ee068e00fb8288803ee0a5200fb8296803ee055200fb83a8803ee0aa200fb8089803ee022a00fb8298803ee0abe00fb82e6803ee0f0600fb8157803ee0f92))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5cd007dc1f2401f70551007dc1e0c01f70113007dc03f401f7018b007dc03ec01ff032d007fc046c01ff0635007fc1a9401ff0ccf007fc1de40a7500fd8154803f60a5200fd8296803f60a6200fd82af803f60b9a00fd83c1803f60a2200fd83a8803f60aa200fd8157803f60f9200fd86ff803f60a9600fd8158803f614d600fd8297803f60ada) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x271007dc09d401f70d51007dc0abc01f70529007dc14b401f70531007dc0d1c01f7029f007dc146401f70511007dc0d1401f70321007dc37fc01f7055f007dc1d4401f7) (ReplayFast.packedGroup 0 0x7dc0aa401f7054b007dc0ac401f70a6b007dc14bc01f7056d007dc152401f7))))))
def a15 : List (Nat × Nat) := [(8,0xe046af2aa02000f206102f01500a004d0100074032004), (19,0xd5c5d20e2833815c09e048021009e00f), (41,0x358197438a0cf05f028013e09d), (48,0x35703e41e20cc06082fc102041), (88,0xd5e17007c02000e206e027813405e029), (91,0x3581974ba01c506783341820ad04f82000e206e02800e0052024), (100,0x8003f41f20f1068833418a0bc), (101,0x7142820fd07c83b81b20d406483041740b603f81c40c2019), (103,0x6b132e87142fc0fe06702000c806102a00f806e02f), (114,0x6ae2bf071427605e027810407c03c01c008003e01a), (122,0x19701740b605702a013c09c04c00e0040008), (124,0x18d016c0ae04f027013005e02780e0040008), (125,0x2fc87141e20d106682fc15c04e), (136,0x37683fc1fa0e407003781a80be05e02e0102041), (183,0x197038a14107f03f41f20e606c83501920c1), (192,0x5d006783141820bb050027c11c01c), (193,0x2e803681920c104e80a4022009), (204,0x3b51bb42020c103e01e00e4070), (213,0xe283f41f20ed06e83241820bb0560270134091), (214,0x10007f03c81d00e205e02780f806e029), (221,0x46006e02000f8064028008), (223,0x3811abc2c008003f81840bc050022808003a019), (229,0x1c0c2fc08003f81c80dc06402f00f8076037), (233,0x3e81820bc05d82dc13403a), (236,0x35c1920c50608274132087), (249,0x33c19a0c1056827c122084), (253,0x38a14008f010407c03c01c008003e013), (260,0xd606870e283fc1c80d405f02dc15e084027010407402c), (265,0x39019e0c105b82c015e084), (267,0x9d02e80fe06b01f00ec05e01a), (270,0x2000f107703b01c80d406282c0122084), (271,0x37683f41e00ee07203801a80be05e02e0102041), (273,0xe7e0fc0780304102041), (274,0x8003fc1fa0ee07603ac1a80be), (276,0x1820bc05c024410203f), (280,0xfa06f82f81780bb059027813803a), (284,0x7142000ff07e83801820be05d827813803a), (285,0x2000f107603901a80c505802ac122084), (292,0x4001fe0f107203841bc0d406703141820b00570280122084), (293,0x2000f907883901c20de06a0314140084)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4d81398013604fe004d86ff801361126004d8026805ae02d601d782258075e089e01d783e48075e0aca01d784e58075e0abe01d784948075e0be201d783c18075e1c4201d785718075e144601d7829c8075e0a9a01d7820d81c8a009b05450026c151c009b01070026c04f4009b099b0026c08f4009b01090026c0c2c009b09610026c0edc009b09990026c148c009b0a430026c0164009b05310026c14d4009b01030026c379c009b004d00ebc1a0403af003b00ebc1dec03af010f03c6404f60832013d81ee8230a021f09c50087c1edc021f013d03d7401360616004d81a2801360206004d86f380136023e004d82a3801360822004d80eb80136020a004d86ff801360a8a004d802f80136009a010f81e88043e1336010f83818043e0cee010f811e8043e0ed6010f84498043e0f06010f829d8043e1446010f82a68043e1586010f85188043e0ce6010f82028043e0d6a010f83668043e08ea010f83c68043e027a07bc802cc14c400b30535002cc062c00b30109002cc040c00b30de7002cc37fc00b30545002cc0c2c00b3068b002cc1a3400b3003b002cc043c00b3004d002cc016404c703d10131c266c04c707030131c19dc04c7023d0131c26ec04c7077b0131c1e3404c7013d03db4043e0616010f80848043e0d1a010f801b8043e0d16010f84b08043e0a62010f829a8043e068a010f80818043e1bce010f808f8043e0316010f81848043e1bfe010f82a28043e0b8a010f85218043e1b52010f82918043e1272010f84cc8043e08a6010f822a8043e08ae010f84318043e021e026382268098e1c020263811e8098e16b2026387018098e138a0263809e81eda04c3076301c74043e0212010f84b68043e0206010f81a28043e023e010f83468043e0076010f801b8043e175a010f84318160202030ce90080c185c020306190080c0cf4020301010087c18dc021f03130087c139c021f08510087c3314021f02d3039f4040606720101820a80406061e0101826e80406198a0101816e80406198e0101816a804060e7e010182038040612aa010180878040204b30485012cc121c0a2902558674809561a2a025586fd809560c2e025582738376204a705450129c0d1c04a703450129c0a2c04a702890129c084c1bb901d580f38075603aa025386c08094e11160253819e8094e067206148127c292419c900a384cb8028e0a4600a382ad8028e03da00a386828264a00fb03eb003ec001c00fb0d37003ec215c00fb009b003ec028c0d35006d8036801f600420856800cc0fac0033094d000cc1e3c00330087000cc1f14003305c5000cc01b400330857000cc23c400330b27000cc006400fb007d0127c26ac049f09c503db4021e001a008784598021e010e024f84818093e0136024f84b981eda044f04990113c089c049f024f0129c1c6404a704c10129c121404a7048f06874093615ae024d869d8351a01df03470077c0d1401df028b0077c0a2401df06d706a9403b6066600ed8077803b601da024d8537809360a5e024d829480936128e024d8296809360ace024d86a6809360932024d812380936198e024d81708093604ae024d82658185a048f02d50123c1864048f04c301274090e04e20243813c8090e14de024381a38090e068a0243818a8090e06320243833e8090e0d52024381898090e010a024381878090e0ace0243824c8090e15a2024386088090e198e024381458090e05120243836b8354a010704170041c0284010700830121c103c048703eb0121c22cc048705c50121c01b411e1023385f0808ce11ae07b48099c257c11a900458182801160e2e004582cc801160ebe00458495801160612004581a3801161aa200458346801161a5a00458180801161346004584eb8011613360045870080116009a004584b780116008a05c4803bc19f400ef06a9003bc021c00ef007702e2402ae0f3a00ab85ae802ae0b2e00ab8514802ae0156068a8098c2d14026301310099c04cc0721021982eb8095a041704d10105c13a4041704e50105c1c5c041705fb0105c09f40417027b0105c0d1c041703450105c0a2c04170ce10105c0854041702ad0105c0aac041702710105c09dc041702790105c139c041704e10105c12340417048b0105c379c0417071b0105c3544041704cf0105c0b1c0417065d0105c17f404170a610105c34d40417020b010cc0a8c043304bd028f4082e068e020b81a28082e0516020b86708082e0bf6020b82438082e090a020b81238082e0cb2020b8105808660c860219825c80866097e021982788086604a606d4810ac0a94042b0627010ac12f41249020b86708082e091a020b82448082e0cbe020b830e8082e1a9e020b81198082e198e020b84928082e058e064c8078c150c01e300ed0078c03c4041703970105c13b40725015582a1805560a5a015582b3805561c16015584ab80556082a015582e6805560ff6015586d480556101a0155808080556021a0a9e8097c13140a3d012d838b804b61bce012d86ff804b6068e012d8245804b6068a012d8145804b6051a012d851e804b60a5e012d86a8804b6092e012d8257804b6062a012d8292804b61b06012d8294804b60ada012d8332804b618a6012d8540804b61996012d8270804b60ace012d8662804b60aaa012d8096804be0a36012f84a9804be0486012f85e5804be03c2012f819e804be1a06053a8096c14a4025b0a3d0096c159c025b07170096c379c025b0dff0096c14bc025b0d510096c09ac025b02630096c14ec025b01e105e5404ae09160606808fc0efc023f03bd033c4046e026e06a4808cc0a0c0233098b008cc0bc40233054d008cc222c0a710117814f8045e05420b60808ac1e0c022b012d008ac04ac022b0117008ac0464022b0729008ac047c0f250113810a8044e04320958807fc0d1401ff0347007fc044c01ff0531007fc14d401ff012d007fc04ac01ff0117007fc046401ff078d007fc047c16b100fd84df803f6014a00fd8097803f60d5200fd84de819f2004b0025007ec0d2c1a79) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xdd3002fc25ec00bf068d002fc153400bf00f3002fc288c0a75005981a28016612720059821d801661b520059837781712009b00590026c0c9c009b05470026c1044009b018b0026c0424009b01050026c041c009b05450026c09cc009b027f0026c176c009b0dff0026c0c2c009b03450026c04f4009b099b0026c08f4009b004d002fc109400bf0427002fc24e400bf043b002fc10f400bf0b6d002fc381c00bf0bad002fc1f2400bf0e0d002fc017c02d7078300b5c1d9c02d7032100b5c051c02d7053b00b5c203402d708cf00b5c333c02d7062100b5c331402d704d7030c401360a8a004d82a380136020e004d809e801361336004d811e8013600b2004d8298801360a6a004d82cc8013603ea) (ReplayFast.packedGroup 2 0x3ce076200f381d9803ce148600f384cc8148a00bf030b002fc0d1400bf0103002fc379c00bf011f002fc151c00bf0411002fc0c0c00bf0109002fc041400bf0545002fc173400bf0da9002fc1e0c00bf05c5002fc1ee400bf0037002fc2d7c00bf023d002fc1f2400bf))))
def a16 : List (Nat × Nat) := [(12,0x6b032e9748aa81c506082840c203c01c00c005e02d014808003c011), (18,0x2d4038012006002780bc01e004), (34,0x6ec2e8155023c0e406a03040bc04101f007c03600e), (38,0x32e974038a141050813807c01f00c804401c00b), (44,0xcba5d00e284600aa01f00c8044014004), (47,0x358974038a141050815009c01f00c804401c00a), (54,0x7003001780a40480200088030010007), (59,0xaa812e037019c07c03001780b401c004), (62,0x1f80f007003001780b405202000c804401c00c), (65,0x55408f810406002f01680a4022004), (67,0x6b032e87140c203c01800bc05a024010004401c00b), (81,0xba457f06a033c1820be042008803c018), (85,0x73e36187140d404f01f00c005e029010007c03400e), (118,0x5f90e284001a80ce05f02f01700ae037810407e02f), (119,0xe283541820b205882b0150041), (120,0x3f81980c805d010407e02f), (121,0x1740aaa007), (126,0x3ab1c0c2220ce03201780a004f01f00c005e00e), (127,0x32e871429c0e006701b80c005e028013c09200e), (128,0x31a04001fe0e406f035017c0ba05802bc10004101f00ec060020), (135,0x1ac0cba5540e284400c2030010006402200e), (137,0x1dac1d80dc06082040c2041), (138,0x3b51abc29c0ce03701900bc054028013c09200e), (139,0x1a20cd06282c015a0aa), (140,0x3b585e01c20c105f02f01700b005001d80b0041), (141,0xb002000c205e02c013c040011), (143,0x44008a030010004401c005), (149,0x1980c5056024011a08a), (150,0x76b3ab1cb4ba20cf06082b411c085027010405c02a), (151,0x7303901a80cc064031c18a097), (152,0xaa80cc06402e809e03c01d00e006001f00e8064022004), (153,0x6ae2aa071422004f01680a4040011), (158,0x47008201f00e806402200b), (170,0x32f18d4ba00f0066032017408002080f8070030017808001c004), (234,0x8c84001fe0de05f01f40f206102c010407801d), (261,0x1d60e106c833c1820b1055821409c041), (266,0x4001dc0e607083781a00cf065032014004e), (268,0x7141f40be05e02ec16409a), (275,0x6b835017c0bb05c02dc15c0a8053828013e036), (281,0xd5c5540e2844009e030016808002200e), (289,0xc6a1c5097030416e0b105401b808203e01b00bc05a00e), (291,0x10007f83b81ae0be05c02dc164036), (294,0x17e41a80c105d82dc14009f0470210082036), (295,0x35019e0be050027c134084), (297,0x197438a0d505b82c015e04e), (298,0x5d008003fc1c80de06a030417c0ba05802bc11c01e), (300,0xce04f024011e085), (304,0xbf03f816c080039817807c036)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1770284406de0a8201b782dd806de0a7e01b78252806de0a8601b78255806de0e2e01b78140806de068601b780f7806de08f201b78384806de1b7201b7829e806de0bde01b7819f806de13aa01b78206806de1ab201b784f7806de141a01b78432806de17fe01b782d0806de0d5a01b7858c806de140e01b7855e806de0a6e01b78730806de03ae01b786c0806de193a01b78299806de10c601b784ed806de0a5e01b7823a806de0dd201b78295806de15da01b78196806de032e01b780d9806de036e01db85ba8076e14b601db82b48076e01ce01db83e98076e0ad601db80118247a031f053f00c7c150c031f0d5900c7c16ec031f04a500c7c12ac031f071700c7c0a04031f0cff00c7c07bc031f034300c7c27bc031f086500c7c36e4031f0bff00c7c1504031f053d00c7c004c031f018f00edc11e403b705ef00edc1c2403b701db00f1c168403c70b1900f1c281c03c7053700f1c398403c701d700f1c14cc03c709db00f1c14bc03c7047500f1c14ac03c70aed00f1c149c135501db80c78076e0a8201db82dd8076e0a7e01db82528076e0a8601db82558076e0e2e01db81408076e068601db80f78076e1ab201db867f8076e08f201db83848076e1b7201db829e8076e0bde01db80098076e13de01db84328076e03be01db80ed8078e140e01e3836f8078e032201e38561804d203b7047700edc335403b7054100edc063c03b701df00edc16ec03b7053f00edc129403b7054300edc12ac03b7071700edc0a0403b7034300edc07bc03b70d5900edc33fc03b7047900edc1c2403b70db900edc14f403b705ef00edc070403b7009d00edc075c03b707ef00edc276c03b707f100edc064403b70a7d00edc04d403b7017d00edc3754028101d7829e8075e156201d7823c8075e081a01d780f78075e030e01d780b98075e0ee601d787158075e0d2e01d780db81a82031f09ef00c7c004c031f0a5900c7c14f4031f053f00c7c150c031f0d5900c7c16ec031f04a500c7c12ac031f071700c7c0a04031f0cff00c7c1034031f0b1d00c7c061c031f020500c7c1664031f034300c7c2834031f086500c7c36e4031f054100c7c14e4031f0e3f00c7c2214031f00f700c7c0714031f06d100c7c37b4031f053700c7c14cc031f052f00c7c14ac031f052700c7c2fdc031f09ab00c7c2e54031f018f00ebc078c03af0ac300ebc0d9c03af056500ebc1ca403af014703d24063e1b72018f829e8063e081a018f80e28063e0da2018f82a08063e01ee018f86b38063e0d5e018f85fd8063e0b5e018f827b8063e0352018f83df8281a0317054100c5c150c031700df00c5c0c4c0317053d00c5c103403170db900c5c2ffc0317033f00c5c11e40317072300c5c1684031706ad00c5c17bc0317070900c5c2c640317033100c5c2af403170a0700c5c14dc03170ab100c5c14cc03170e2b00c5c14bc031709db00c5c14ac031706e900c5c065c1239017584ea805d60a7a01758206805d61ace017580e2805d617de017582d7805d60da20a0680b9c2ffc02e7071307384059e045e0d5480adc0a5402b7029705b1404de0b3201378447815920253022d02e44043613a2010d830c8043605be010d816983312021701750085c25a40217053b03c14041e09320107812e8041e0bbe010782558041e0bae010783458041e0d1a010781828041e0602010786ab8041e04ae010785d38041e05be0cc4800ac02bc002b0be1000ac0054020f06770083c1c0c020f013701cc40416009e010583ba804161072010584b38041602e6078c8081c14dc020705330081c1d0c02070951043a40246159e009181088024602ce009181068141a00d304b10034c33dc0c11003f83a5800fe015e097c801dc12bc007705d7001dc263c0077025f001dc0914007705bd001dc126c04b5003781de800de078a05c4801ac0c04006b0105001ac040c006b0107001ac1444006b0363001ac0dbc006b07c9001ac0c74006b07b7001ac14b4006b0529001ac1494006b0999001ac148c006b0a43001ac1ed4006b05fb001ac0d14006b03dd001ac01a4006b0c03001ac19ac006b0ba9001ac10f4006b078d001ac0104006b003b001ac111c006b073f001ac2674006b04a5001ac0994006b0035001bc002c006f06e10699400d6077a00358003800d60f7200358290800d606f20035855b800d6047e003581ca800d6093202508005c0c84001701f50005c0414001701030005c0c74001707b50005c1664001705650005c1e0c001705f10005c1f24001707b70005c14b4001705290005c14440017039b0005c0d14001703470005c0a14001705170005c0bfc001703dd0005c002c006b0679001ac0c64006b0de7001ac00d4006f0ddb001bc2ecc006f054b001bc335c006f0deb001bc1534006f0413001bc19d4006f043b001bc111c006f0ac3001bc00c4006f0dfd001bc34241515003181a1800c605de0031866d800c60a720031820e800c608f2003180ed800c6181e06aa8005c0c84001703010005c04340017010b0005c0414001705110005c0d8c0017036f0005c1f240017031d0005c1edc0017052d0005c14a4001705250005c2664001705230005c290c001707b50005c1664001705650005c0e6c00170cd50005c0d14001703470005c0a14001705170005c1d14001702ff0005c0f74001703030005c0efc001700310005c274c0017000b001bc0054006f02f5001bc00dc007f06c5001fc00fc012303cb0048c154c0123037f0048c26740123073f0048c0994012300910094c104402530bb70094c1b84025307490094c183c025303230094c10ec025309170094c1904025305630094c108c0253032d0094c056c0253062d0094c1acc0253028f0094c063c121d009183e480246063a009183db80246068a009181a380246050a0091828b802460a22009182a5802460a8e009180948024619f200918110802461992009181c3802460c76009185b2802460d1200918115802460122074080b2c059409fd016b81ec805ae07b6068e8084c377c1a95) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xd6700dbc1b44036f047700dbc2e5c036f0cd500dbc35bc036f0adf039440386031e00e1829e803860a7e00e182a1803861ab200e182dd80386094a00e18255803860e2e00e181408038619fe00e182068038603de00e182cc80386068600e18432803861b7200e182a08038608f200e182f7803860e1200e180db8038608ee00e180708072603be01c9866a8072603ae01c982b280726140e01c983f88072610ba01c980c880726039201db809a8076e0872078c80ebc335403af054100ebc0d0c03af01ef00ebc33fc03af047900ebc1c2403af0db900ebc14f403af05ef00ebc275403af040d00ebc028403af053f00ebc075c03b709db00edc1fc403b7085d00edc064403b700c700edc04d403b7) (ReplayFast.packedGroup 2 0x1c3053d0070c14fc01c305430070c356401c305bb0070c129401c304ab0070c1c5c01c302810070c33fc01c3040d0070c081401c300a10070c0d0c01c308650070c36e401c3018f0070c275401c300e100bac38fc02eb072d00bac2c1402eb01c500bac05d4036f))))
def a17 : List (Nat × Nat) := [(5,0xe285041c00c906082100c0051026008003a01900b804401c008), (10,0x4401c00cc064013c05e02d010007402200e), (24,0x1dace826af0be04041e20e006081e40e407002d81580a801d), (26,0x7142820e006483040c005102600f006001d00c805c02200c), (27,0x554022805c014009), (29,0x38a0c105d82c015a09f046022c10c084), (31,0x1970bf012e05d02b815806e01f00bc02200e), (52,0x3f41cc0c105802b41540a4), (72,0xfe07d03081780a004f01d80bc04001d), (112,0x1dacd5e1c40968304160071), (129,0x1ac038a0c0048014409e040), (130,0x1abc23c0e002a013c07c03b010007c03a00e), (131,0x38a11e07e03901b40c105d82e016e05e01f008003e00e), (132,0x2000e4070835019e0c9062828013a084), (133,0xd5e0fe02f815009e01f), (134,0x8003fc1dc0e406f02f81760b7), (148,0x33014209b0480234114084), (155,0xe046af070017c0a801f), (173,0x1a20c906282c01520a6), (178,0xb001840bc058028013404001d), (179,0x19c0ae050826c12008f), (181,0x23c05e010007c02600e), (185,0xe046af0e205f02f008003e81e40d8061), (197,0x1abcba21c40be038018208003e81e40e202b), (235,0xed66af0e204b42020c103e81c80e206102d008003e01a)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5783528015e18ca005780a382fda0093053f0024c14f4009300410024c0304009300c70024c36e4009305bb0024c1294009305430024c12ac009307170024c0a04009303430024c07bc009300e10024c2d6c009307830024c1664009308650024c15940093018f0024c3564009307e50024c05d4009305cd0024c14dc009305330024c14bc0093052b0024c149c0093078b0024c0704009300a10024c027c009309ef0024c283400930bff0024c1504009300dd0024c1114009304050024c11fc009307290024c38ac009308330024c227c0093076d0024c1dbc009307e70024c068c00930bf70024c2134009304650024c32740093014704544010602ea00418070801060f06004182e6801060a6e00418299801060a5e00418295801060a4e004182cc8010610ca004182b28010616b6004180f78010601ae0041804e801060b760041829f80106094a004182a18010609560041838b801060502004181a1801061ab2004184f780106141a004186588010617fe004182a0801060a7a004180208012601ba004981fe80126080a0049802b8012600260049852c8012617ee00498023801261c960049836480126000e00498024801d61c5600758073801d60ede007583f3801d6152e0075803a8033200af0041002bc037400af0405002bc05d400af0599002bc219400af00e1002bc1e0c00af0565002bc061c00af00a1002bc027c00af05bb002bc14fc00af04a5002bc150c00af04ab002bc1c5c00af0281002bc0d0c00af0d59002bc27bc00af0a0d002bc150400af0137002bc31dc00af005700e3c1ca4038f0e2b00e3c20cc038f050700e3c3974038f014703e94015e0a7e005782a18015e1ab2005782dd8015e094a005782558015e0e2e005781408015e0142005780208015e0b32005784328015e01c2005783c18015e0aca0057863b8015e026e005784ea8015e01ba005781fe8015e02ea005782e68015e0a6e005782998015e0a5e005783c38015e01ae005780c38015e0382005781a18015e13de005785068015e1962005782a08015e0a7a005782168015e088e005783958015e121a005783b48015e019a0057802b8071e05fa01c7872e8071e14b601c781e48071e0fa601c785218071e0a4a01c7865c8071e028e01c780118071e0b7e01c782838071e0ada01c7827d8071e06660a5c806ec05d401bb00e1006ec1e0c01bb05cd006ec14dc01bb0533006ec14bc01bb052b006ec149c01bb0599006ec219401bb0565006ec07bc01bb00ad006ec028401bb05bb006ec14fc01bb04a5006ec150c01bb04ab006ec1c5c01bb0281006ec0d0c01bb0d59006ec27bc01bb0541006ec14f401bb089d006ec1ca401bb0447006ec110c01bb014b006ec011c01bb09d5006ec319401bb072b006ec1da401bb0331006ec068c01bb07ad006ec0374038f0a5b00e3c3274038f08d1072b4011e13de00478009826aa008301750020c0384008307830020c1734008305370020c14cc0083052f0020c14ac008305270020c1664008308650020c1594008301ef0020c035c008301c10020c0274008305bb0020c14fc008304a50020c150c008304ab0020c1c5c008302810020c0d0c00830d590020c27bc00830a0d0020c32c4008305410020c14f4008301b70020c0fec008304050020c2274008307290020c011c008300130020c296400830bf70020c26ac00830cb90020c23cc00830e4b0020c0104038f056900e3c039c038f02f700e3c2a5c038f07f500e3c0334038f07ad00e3c0c3c038f0a7b00e3c0cb416c5004783c18011e0a82004782cc8011e0aca004780f78011e113a004783948011e01ae004780508011e19620047829e8011e13aa0047809b8011e18ca004780238071e0f5a01c780668071e08ce06fe80dbc05d4036f059900dbc2194036f00e100dbc1e0c036f056500dbc061c036f009d00dbc16ec036f053f00dbc1294036f054300dbc12ac036f071700dbc0a04036f034300dbc3564036f09ef00dbc2834036f053d00dbc06dc038f013700e3c2284038f083d00e3c1a94038f0e5d00e3c051c0fa501b780ba806de01c201b783c1806de0b9a01b7829b806de0a6601b78297806de0a5601b78293806de0b3201b78432806de0aca01b780c3806de013a01b782dd806de0a7e01b78252806de0a8601b78255806de0e2e01b78140806de068601b786ac806de13de01b78506806de0a7a01b78009806de17ee01b784d5806de028e01b7844d806de1c5606a080bac166402eb086500bac038402eb078300bac159402eb0b5b00bac07bc02eb05bb00bac14fc02eb04a500bac150c02eb04ab00bac1c5c02eb028100bac0d0c02eb0d5900bac36e402eb0b8d00bac0bac02eb017500dbc1f94036f018f0507405d601c2017585c6805d60f06017582e6805d60a6e01758299805d60a5e01758295805d60a4e017582cc805d610ca017582b2805d60f0a01758102805d6013a017583ce805d60b760175829f805d6094a017582a1805d609560175838b805d60502017581a1805d61ab2017584f7805d61b72017582a0805d60a7a01758728805d6075e0175807b805d6038a0175856f805d602ea01b782f9806de0e5201b78009806de135601b783b9806de113601b7820282bb201c301ef0070c081401c3009d0070c166401c305bb0070c14fc01c304a50070c150c01c304ab0070c1c5c01c302810070c0d0c01c30d590070c27bc01c30db90070c150401c3053d0070c33fc01c30b1d0070c0384036f09e500dbc2034036f0d8b00dbc1e14036f053700dbc3354036f053300dbc155c036f052f00dbc14ac036f052700dbc063c036f0e3f00dbc03dc036f01c500dbc2b7c036f017500dbc17cc036f072900dbc004c036f09ab00dbc1dcc036f089b00dbc101415d9018f829e8063e081a018f82cc8063e17fe018f82a08063e08f2018f80b98063e1ce2018f83f68063e029e018f86b08063e03ba018f834b8063e038e018f822c8173a02eb020500bac028402eb053d00bac1cb402eb0b0500bac2b7c0e51) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x9f0020c16ec0083053f0020c1294008305430020c12ac008307170020c0a04008303430020c27bc00830a0d0020c2ffc008305410020c14f4008300410024c1fb4009307130024c037c009300db0024c0cc4009301a30024c1eb400930c9d0024c234400930e570024c30e41359004180ba8010601c2004183c1801060b9a0041829b801060a6600418297801060a5600418293801060b3200418432801060aca004180f780106030e00418050801060b760041829f80106094a004182a18010609560041838b801060502004181a1801061ab2004184f780106141a004182a0801060a7a00418020801260092005780db8015e080a0057844e8015e0e52005780e78015e0892005783d68015e107a) (ReplayFast.packedGroup 2 0xaf0599002bc219400af00e1002bc1e0c00af0565002bc028400af009d002bc027c00af09ef002bc150400af053d002bc363c00af0049002bc27fc00250049852c80126111a0a5a8020c05d4008300e10020c1e0c008305cd0020c14dc008305330020c14bc008305990020c2194008305650020c07bc008300ad0020c061c0083))))
def a18 : List (Nat × Nat) := [(32,0xd5e1c4096830416007d), (35,0xba41c406082c003c018), (36,0x2e804601820a1030815406e01c), (43,0x6af2e8071025a0c1058015407c011), (112,0xed66af0e204b41820b0), (186,0xd5e1c40968304160070), (199,0xe8070235787102f817804001f40f2061)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x53f002bc129400af0543002bc12ac00af0717002bc0a0400af0343002bc356400af007f002bc36e400af0541002bc1cc400af08d3002bc19d400af0909002bc392c00af00e7002bc100400af092d06d84010e0a66004382978010e0a56004382928010e0a52004382968010e0012004380038010e0aa2004382b48010e01ce004383dc8010e05f2004380218015e0ad6005786d68015e014a0db28021c2f0c1a0d004184cb801060a46004182ae80106046a0992801cc1664007305bb001cc14fc007304a5001cc150c007304ab001cc1c5c00730281001cc0d0c00730d59001cc27bc0073007f001cc219400730db9001cc14f40073009d001cc038400730783001cc173400730785001cc159400730537001cc14cc0073052f001cc14ac00730527001cc05d4007300390020c32e4008301470020c0104008700130021c011c00870a590021c0334008700ad0021c390400870a7d0021c0564008705e70021c23b40087039d0021c0cb400870a010021c0bdc008705690021c2a9c0ad5004182cc8010610ca00418070801060f06004182b28010602ea0041801c80106028e0041865c8010600ae004183c2801060f0e004185ad80106030e0041804d8010601420041804f801060b760041829f80106094a004182a18010609560041838b801060502004181a1801061ab2004184f7801060a7a0041809b801060a0e004183528010618ee0041800f8010614b60041872e80106019a00418521801060132004185a78010600460788800fc2754003f0541000fc14f4003f004f000fc20e4003f0b89000fc2b84003f015f000fc1cac003f001f03d3400e600ae00398070800e60f06003982e6800e60a6e00398299800e60a5e00398295800e60a4e003982cc800e610ca003982b2800e601420039804f800e60a7e003982a1800e61ab2003984f7800e6141a0039838b800e60a820039829e800e60fa60039872d800e60176003984ea800e6026e0039801c801061cba00418027801061072004183b4801060e5600418021801060e52004184198010613e2004181f080106079e05c4801cc015c00730865001cc038400730783001cc173400730537001cc14cc0073052f001cc14ac00730527001cc02ec00730137001cc275400730a0d001cc396c007309ad001cc010400730599001cc1594007300a1001cc0274007305bb001cc14fc007304a5001cc150c007304ab001cc1c5c00730281001cc35640073053d001cc102c007300390060c394c01830c770060c1b4c018306730060c0f7c0183068d0060c0f0c018303d302e24015e01c2005783c18015e0b9a0057829b8015e0a66005782978015e0a56005782938015e0b32005784328015e0aca0057804e8015e013e005784f78015e141a0057838b8015e0a820057829e8015e00ae00c183e980306017600c18446803060b820e5c805dc27bc01770a0d005dc004c17ed00b983c1802e60b9a00b9829b802e60a6600b98297802e60a8200b9829f802e60a7a00b98206802e608fa00b980a7802e61ac200b982f7802e60d2e00b98062802e6032e00b980c8802e601ce00b983c9802e61baa08088056c0264015b00410056c05d4015b00e10056c02b401730205005cc16ec0173053f005cc129401730543005cc12ac01730717005cc0a0401730343005cc01fc017300b90731402660662009980ba8026601c2009983c1802660b9a0099829b802660a6600998297802660f0a0099803f802660a7a0099872b8026601ce0099804c802ee140200bb81f581c5201730783005cc173401730537005cc14cc0173052f005cc14ac01730785005cc2d6c01730599005cc14f401730dd5005cc2bf401730a01005cc36c401730409005cc01ac01730ab3005cc1c3c0b9d0057805c8015e0082005780ba8015e01c2005783c18015e0b9a0057829b8015e0a66005782978015e0a56005782cc8015e10ca005782b28015e0f0a005780568015e0382005782dd8015e0a7e005782528015e0a86005782558015e0e2e005781408015e0686005786dc8015e0a820057829e8015e1972005780a38015e00ae00bb8060802ee019a00bb8198802ee140200bb872b802ee01ae00bb84c0802ee0f2600bb8559802ee101200bb86d8802ee017600db80628358201af00b9006bc015c01af0175006bc32e401af0599006bc219401af00e1006bc1e0c01af0565006bc051c01af00cd006bc0cc401af05cd006bc14dc01af0533006bc14bc01af00c1006bc1e1401af0a01006bc395c01af0041006bc2d6c01af05bb006bc14fc01af04a5006bc150c01af04ab006bc1c5c01af0281006bc0d0c01af0db9006bc14f401af01b3006bc177401af01af006bc120c01af0e63006bc103401af014f034b40336008200cd80ba8033601c200cd83c1803360b9a00cd829b803360a6600cd82978033616b600cd80e0803360b3200cd82dd803360a7e00cd8252803360a8600cd8255803360e2e00cd814080336068600cd827a803360d0600cd80668035e1cc600d780cb8035e032200d782ee8039a019b01af0066c393c01cd00c182cc8030610ca00c18070803060f0600c182b28030602ea00c180a380306197200c1805c80306038200c182dd803060a7e00c18252803060a8600c18255803060e2e00c1814080306068600c1806680306066200c1827a8030608c60682805cc010401730599005cc2194017300e1005cc1e0c01730565005cc16ec0173053f005cc129401730543005cc12ac01730717005cc0a0401730343005cc36e401730541005cc14f4017300f7005cc0304017300b9006bc35841cc500cd82cc8033610ca00cd8070803360f0600cd82b28033602ea00cd80a380336197200cd82e6803360a6e00cd8299803360a5e00cd805680336038200cd803f803360a7a00cd802b8033600ea00cd85578033601ce00cd81f581c5200eb052b003ac16ec00eb053f003ac129400eb0543003ac12ac00eb0717003ac0a0400eb0343003ac14f400eb0e57003ac22f400eb08d1003ac0c4c1239) (ReplayFast.packedGroup 3 0x97829e8025e000e009783988025e0096009780538025e0372009783348025e0cf60097817e8025e079e009780108025e0ada0097804b802660ad600998603802660cce009985c68026606660a2c804bc0fac012f0cc1004bc2bc40b89004382998010e0a5e0043801c8010e0b320043829f8010e0a86004386ac8010e094a0043803f8010e17fe0043829e8010e0662004380218025e00ae009780258025e014e009783348025e0cf60097817d8025e079e0097804c8025e00420097872b8025e07d60097804b8026e0e0e009b857881712004300210588402660a560099801c802660b32009982b48026601ce009982ff802661b66056a802bc14f400af040b002bc14ac00af0039002bc16ec00af))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x493002bc16ec00af053f002bc129400af0543002bc12ac00af0717002bc0a0400af0343002bc356400af0057004cc012c013301b9004cc19a40133067b004cc29fc013302fb004cc1e3c0133032d004cc249c013302f3004cc1bb40133024505204025e0f06009782e68025e0a6e009782998025e0a5e009782958025e0a4a009782a18025e0a82) (ReplayFast.packedGroup 0 0xaf))))
def a19 : List (Nat × Nat) := [(15,0xe801c408f04700e406102f01740a802000f8074024011), (16,0x2aa071025c12801780a402200f), (28,0x6af0e204b41820b0), (32,0x1748afe0c1050808803c01c), (33,0x1d00d5e6882e895503880c105801b40c205802800c0032011), (43,0x1abcc6c5d12aa07101820b005682a40e206c03081600a00300178064022008), (58,0xc6c5d10e205c025c0ec06082c00e206702800f806002c), (75,0x76a3579744aa81c409604a018208003601600a00300148080032011), (92,0x76a357974438817809702c010007903881840aa03e), (93,0xba41c406082c003c010)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x57850c8015e1c7e0057858c8015e192a005780fb82c5a005f04730017c11d40d69002981a1800a6105200298200800a6080600298452800a613ea00298413838fa0007053f0001c150c00070d590001c16ec000704a50001c12ac000707170001c0a04000700010001c33fc00070db90001c14f4000701590001c04d40007032d0001c2c74000709ef0001c004c00070a590001c010c000705250001c14a40007052d0001c14c4000700390001c1664000703430001c2ffc000705410001c1734000707870001c1e14000705370001c3354000705330001c14bc0007052b0001c039c000705270001c15a400070a970001c000c005309090014c3904005302f70014c2a9c005306570014c2d8c0053056b0014c127c005304950014c0c3c005302410014c0214005309df0014c1784005309cf0014c1a6c00530cc50014c290c005305590014c00a4005f002f002bc010400af067f002bc114c00af07a3002bc062400af0557002bc1a8400af0abd002bc0c94101d000384f78000e00260003852c8000e0b9a0003829b8000e0a66000382978000e01ce0003854b8000e0a56000382938000e0f0a0003866a8000e0f0e0003829f8000e0a86000386ac8000e0b76000382528000e09560003838b8000e0502000380008000e19fe000386dc8000e0a7a0003809a8000e163a000380218000e0072000382cc8000e0a82000380538000e0006005785218015e0082005781f28015e0f46005782d18015e0aae005780d98015e0d7e00088001c06e4000700a70001c012c000709ef0001c004c00070a590001c1734000705370001c14cc0007052f0001c039c00070a970001c1e1400070cd50001c14fc000705430001c3564000705bb0001c1294000704ab0001c1c5c000702810001c000400070cff0001c36e40007053d0001c04d400070b1d0001c010c000700390001c0d0c00070bff0001c150400070e5f0001c000c00af0557002bc051c00af05e7002bc064400af0009002bc021400af09b5002bc36b400af05eb06d7400260a6600098297800260a56000982b4800260a7e000982a1800261ab2000982528002609560009858e800260b760009838b8002605020009867f800260a4a00098294800260a5a000982b5800261926000982498002619360009854c800261122007a8001c079c000700a70001c27bc000700130001c2964000705cd0001c14dc000705330001c14bc000700e70001c14ac0007053f0001c150c00070d590001c16ec000704a50001c12ac000707170001c0a04000700010001c33fc000700430001c00e4000705990001c0d0c00070db90001c063c00070db30001c324c0a71000184f78000600260001852c8000600860001801c800060b32000182dd800060a7e00018252800060a8600018255800060e2e00018140800060686000186ac800061b72000183c1800060f16000185ad800060b9a000183c3800060a6e00018299800060a5e00018295800060a4e0001802380006008200018521800060002000380a38000e171a000380da8000e000600098073800261b4a000986d980026014e09de8001c1e0c000705cd0001c14dc000705330001c14bc0007052b0001c149c000700470001c27bc000700130001c2964000707870001c1e2c000700410001c290c000700010001c051c000701b50001c0564000705bb0001c14fc000704a50001c150c000704ab0001c1c5c000702810001c2e34000702eb0001c1e14000700430001c1664000703430001c35640007007f0001c219400070db90001c14f4000700070001c214c00070bf50001c1cc400070b510001c2b7c000701fd0001c39a411050001829e800060816000183c1800060b9a0001829b800060a6600018297800060a56000185ad80006008600018292800060a5200018296800060a620001801c800060b32000182dd800060a7e00018252800060a8600018255800060e2e00018140800060686000186ac8000600fe000182a0800060012000181918000602a2000180ab800060296000180ac800060aa20001839480006036a0001819a800060002000381888000e000e000380018015e0ada0057802b801e618e6007982b5801e614160079834c801e610520a20802bc001c00af01b5002bc0cd400af0783002bc173400af05bb002bc14fc00af04a5002bc150c00af04ab002bc1c5c00af0281002bc0d0c00af0d59002bc219400af0541002bc2fe400af0559002bc398c00af07e1002bc079c1c950003854b8000e011e000385988000e0386000380c48000e01d60cb48000c06d4000303350000c1734000305370000c14cc0003052f0000c14ac000300430000c00e4000305990000c16ec0003053f0000c1294000305430000c12ac000307170000c0a0400030d590000c2194000305690000c039c000300570000c15ac00030c930000c36c4000304930000c340400030e2b0000c01ec00030e470000c2244000302f70000c000c0003000106004015e17fe005782a08015e010a005784da8015e1b66005783c78015e014a0057833d8015e1b5a07b88021c32e400870c9d0021c02bc00870e1506c3400260f06000982e6800260a6e00098299800260a5e000985ad800260072000982cc800260b760009829f80026094a000982a18002609560009838b800260502000981a1800261ab20009803f8002617fe000982a0800260a7a0009802180026012e00098073800260012005780428015e0c62005783838015e1b66005784e78015e001a005782e28015e014e0057820081b12001307830004c1734001305370004c14cc0013052f0004c01fc0013053f0004c150c00130d590004c16ec001304a50004c12ac001307170004c0a04001303430004c00e400130b5b0004c010c001300970004c039c0013052b0004c15a4001305250004c14a40013052d0004c368c0013056b0004c324c00130b8d0004c124c001300570004c0bdc001300030004c002400f30001003cc1ee400f306e7003cc154400f302f9003cc300400f1) (ReplayFast.packedGroup 3 0x2981a1800a61b72002982a0800a60a7a0029809a800a61b56002980d3800a603360029871f800a6038a0029856f800a603c2002983bc814020007053d0001c14fc000705430001c3564000705bb0001c1294000704ab0001c1c5c000702810001c000400070cff0001c1034000709ef0001c004c00070a590001c010c000700390001c0d0c00070db90001c32c400070bff0001c1504000701590001c04d4000700030014c3224005301470014c179c005301910014c00bc005309db0014c00a400af0009002bc14dc00af0057003cc11e400f3047d003cc074400f30e3f003cc1de400f300f7003cc07840a010057867f8015e1b720057829e8015e02b20057809a8015e0322005781a18015e114a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x527002bc14ac00af052f002bc14cc00af0537002bc362400af0beb002bc1d5400af0a97002bc14f400af053f002bc150c00af0d59002bc16ec00af04a5002bc12ac00af0717002bc0a0400af0cff002bc103400af0343002bc36e400af0539002bc38fc00af0c8d002bc071400af01af002bc350c00af0759002bc1b441a510029854b800a619fe) (ReplayFast.packedGroup 0 0xaf))))
def a20 : List (Nat × Nat) := [(0,0x3b51abc3880c1058018403c011), (1,0x6af0e203041600610140078032011), (4,0xed66882e887101820b003881a4058028), (20,0x3b59ac438810106081c40c205802800c005e020), (23,0x2f008003c81cc0b0038), (33,0x5d10e20304062011), (43,0xed65d30e203041600a903e01840a0030)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe7003cc064400f30023003cc021400f309b5003cc36b400f305eb003cc369c00f30b85003cc213c00f305770353401460346005186dc801460a7a0051823c801460bde005185ff801460a82005183568014603160051844482f6a0087053f0021c150c00870d590021c16ec008704a50021c12ac008707170021c0a04008703430021c325c008705370021c1504008704790021c017400870db90021c14f400870ab10021c38ac008707730021c04d4008706a10021c065c008700090021c0614008701f70021c068c18c90007829f8001e0a86000786ac8001e094a000782558001e163a000780008001e0072000782cc8001e0b760007838b8001e0502000781a18001e13de0007803f8001e1b720007829e8001e13ca000784068001e0f0e000783c28001e0a6e0007866a8001e0a66000782ab8001e0f46000780038010e031e004385588010e03d2004380f38010e03d6004380f88010e005a004380198010e0a4a004382948010e0a5a004382988010e1a42004380288010e008600798521801e616ea00798446801e6143e07288028c279400a30db90028c16ec00a3053f0028c129400a305430028c12ac00a307170028c0a0400a303430028c1e1400a30cd50028c155c00a3018f0028c07a400a301eb0028c00cc00a305250028c14a400a3052d0028c00b400a308650028c356400a30d010028c0cfc00a3080d0028c14dc00a305330028c14bc00a3052b0028c000400a3007f0028c15ac00a30051003cc361c00f30569003cc008c192100518294801460a5a0051829880146031e005180f88014608f20051829b801460a66005182978014613aa005182cc8014617fe005182a0801460a7e0051829e80146150a00518429801460b9e005180ee801461b9a00518563801460ee6005182b6801461216005186518156200870db90021c15040087053f0021c14f400870db30021c361c00870a850021c214c008703eb0021c20ac0b9d00338000800ce13aa003384f7800ce0a8200338028800ce13fe0c668016c27bc005b0c9d0016c010c005b002b0016c014418cd000780008001e13aa000781848001e0b760007829f8001e094a000782a18001e09560007838b8001e0502000786ac8001e13de0007829e8001e1c7e000780b88001e000e002d864e800b60086002d8015800b614b6002d8532800b602b2002d82f4800b60066002d801682392000f00010003c16ec000f053f0003c1294000f05430003c12ac000f07170003c0a04000f0e3f0003c05c4000f05390003c3564000f0b1d0003c2034000f05370003c14cc000f052f0003c14ac000f09e50003c1e14000f0cd50003c155c000f09d50003c1664000f03430003c36e4000f05410003c14f4000f0007003cc01e4011b04510046c0234012f0097004cc00a401330d87004cc324c01330023004cc206401330085040d4025e038a009781a18025e1642009782f98025e08c6009783b9804d2011b01c50046c0d0c011b01590046c20ec011b01350046c118c16410079829e801e6038a00798000801e613aa007982cc801e60b760079829f801e6094a007982a1801e609560079838b801e60502007981a1801e61b720079803c8023615da008d841d8023608f6008d85908023617de008d82368173a00f30001003cc05c400f309d5003cc166400f305bb003cc14fc00f304a5003cc150c00f304ab003cc1c5c00f30281003cc0d0c00f30d59003cc36e400f30541003cc14f400f300790046c173c011b047b0046c2294011b07730046c2c7c011b02010046c00a4011b07710046c008c1b0d00798000801e613aa007982a0801e60a7a007980f0801e617de00798103801e60052007986c3801e600460079804681c72005302010014c07fc005300010014c2754005309ef0014c1504005300510014c27fc14b5000780008001e02e20007829e8001e038a000782978001e0a56000782cc8001e0f46000783c38001e13aa0007801c8001e0b760007829f8001e094a000782a18001e09560007838b8001e0502000781a18001e1ab2000784f78001e00fe000786dc8001e0a82000785428001e10a6000782e78001e03c2000785f78001e03fe000781008001e040e0007841d8001e1306000786bc8001e0006000780158001e13fe000782b5801420007052f0001c1c5c00070bff0001c15040007053d0001c296c00070b750001c35d400070a430001c022c000707070001c17dc16ad000182cc800060b760001829f80006094a000182a18000609560001838b800060502000181a1800061ab2000184f78000600fe000186dc800060a820001829e8000600260001852c800060086000180008000e19fe0003858e8000e0006000785428001e10a6000780148001e13ca000784068001e0f0a0007829b8001e19aa000782998001e0aae000782978001e0b9e000782958001e0a4e000780238001e02b200078003801e60e62007980f3801e603fa007980c7801e61c7e0079807b801e6038a0079856f801e60f7e007980f0813da0053053f0014c01fc005305bb0014c1294005305430014c12ac005307170014c0a04005303430014c356400530cff0014c36e4005309ef0014c004c00530a590014c010c0053053d0014c214c00530a850014c10340053033b0014c1504005301470014c30c4005301970014c1ba4005301350014c3354005301590014c053c005300470014c149c0053052b0014c14bc005305330014c14dc005305cd0014c1fdc005309c10014c00a400f30e3f003cc03dc00f30779003cc1eec0b25002980ae801ba0007053f0001c150c00070d590001c16ec000704a50001c12ac000707170001c0a04000700010001c33fc0007033b0001c27bc000700130001c2964000700430001c0d0c00070bff0001c000c005300470014c149c005307570014c14ac00530beb0014c14bc005307550014c14cc005305370014c1734005307fb0014c3624005301470014c00a400f3014f003cc270400f30057003cc066c00f3015d003cc067c0b69) (ReplayFast.packedGroup 4 0xa300070028c051c00a3053f0028c150c00a30d590028c129400a304ab0028c2c7400a3053d0028c103400a300010028c16ec00a307170028c0a0400a303430028c27bc00a308650028c36e400a305410028c340400a304790028c2ac400a305ef0028c017400a30051003cc372400f30c3d003cc266400f30523003cc01e4011b01350046c00bc011b01910046c276c011b07870046c38ac011b07290046c290c011b0bc70633401e613de0079800d801e602b20a5a8028c14fc00a305430028c356400a305bb0028c129400a304ab0028c1c5c00a302810028c0d0c00a300070028c000400a301470028c325c00a305370028c14cc00a3052f0028c14ac00a30db90028c14f400a304790028c17bc00a30cb90028c2c7400a3040d0028c150400a305250028c14a400a3052d0028c14c400a300430028c014400f3056b003cc002400f306e9003cc04d400f30695003cc01bc00f30cd5003cc031c00f30c71003cc05dc00f307ef003cc15b400f30a7b003cc008c00f301bd041840026032e00088028c218c00a3053f0028c150c00a30d590028c16ec00a304a50028c12ac00a307170028c0a0400a303430028c000400a301470028c325c00a305370028c14cc00a3052f0028c14f400a3040d0028c36e400a304790028c228c00a30cb90028c275400a300390028c219400a30bff0028c150400a301a30028c014400f301eb003cc079400f301f9003cc07c400f30ac9003cc29ec00f3))
def a21 : List (Nat × Nat) := [(0,0x1abc3880c1058018403c011), (1,0xcbc1c409604781fa0c105081ac0bc030017008804001f00e0060024011), (3,0x76b35787101820b003c81c00c2011), (4,0xed66882e887101820b003c81c40d202c), (20,0x1c08d5e5d00e205fc1820b00380184030011), (22,0x1c08d5e1c406082c00fa0790380184062011), (25,0x702357974038811e08e030416007d03c81c00c2011), (33,0x76b3811abcba21c406082c00fa07903881840a001f), (40,0x76b35787101820b003e81e40c2011)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := ReplayFast.packedGroup 6 0x4b858a82da20047053d0011c296c00470a650011c056400470b81035040036028e000d865c80036000a000d83c1800360b9a000d829b800360a66000d8297800360002000d84ea800360072000d82dd800360a7e000d8252800360a86000d8255800360e2e000d8140800360686000d86ac8003613de000d86dc800360a82000d8015800360126000d80068008e01ce002386c78008e14b6002384ef8008e0096002380318008e15960b788006c1e0c001b07850006c2d6c001b05990006c008c001b00850006c1774001b067d0006c070c001b06850006c1a0c001b018d05004000e028e0003865c8000e000a000383c18000e0b9a0003829b8000e0a66000382978000e0a56000383c28000e0a7a000382068000e0002000384ea8000e0072000382dd8000e0a7e000382528000e0a86000382558000e0e2e000381408000e0686000386ac8000e13de0003803f8000e10ca000386dc8000e17fe000382a08000e009e000380158000e00d6000380498000e0006000d809b8003608fa000d86b0800360bde000d8063800361402000d83c9800360116000d8414800360c62000d8383800360802000d8006802660132009b80738026e0172009b8721815a201330d8f004cc296c013305f7004cc1ee40fd50093829e8024e081a009382dd8024e0a7e009382528024e0a86009382558024e0e2e009381408024e0686009384f78024e1b72009382a08024e0b3a009380c88024e08f6009380738024e0d2e009380ac8296a000700030049c14f40127053f0049c150401270db90049c01fc012705bb0049c1294012705430049c12ac012707170049c0a04012703430049c00e4012700050049c32e40127004f0049c01ac0127002b0049c2214012707830049c1734012705370049c14cc0127052f0049c1e1c0127078b0049c0004012709d50049c3564012709ef0049c2ffc012707930049c179c012701590049c296c01270b750049c039c01270a430049c008c012700850049c26d4012709110049c2cd416ad0003829e8000e0a7e000382a08000e1b720003803f8000e0b76000382528000e0a86000382558000e0e2e000381408000e06860003801c8000e000a0003865c8000e009e000380358000e0056000380a38000e0f06000382e68000e0a6e000382998000e0f0e000383c58000e081a000380008000e13aa000386ac8000e13de000384148000e0802000382018000e01260003827e8000e0d4a000380638000e018a000380c28000e0312000383c88000e101200028049c15040127008b0049c00ac012700050049c1e0c012705cd0049c14dc012705330049c14bc012707870049c2d6c0127078b0049c0004012709d50049c00e4012705990049c27bc012707170049c2ffc012701590049c1dcc01270a5b0049c2dd401270a910049c039c01270a430049c03ac1b65006b8542801ae10a6006b81f5801ae105207928027c051c009f00050027c1e0c009f05cd0027c14dc009f05330027c14bc009f053d0027c1034009f00010027c2754009f05bb0027c14fc009f04a50027c150c009f04ab0027c1c5c009f02810027c0d0c009f0d590027c27bc009f08650027c36e4009f05410027c013c00d70d750035c053400d70d8f0035c065c00d700510035c04dc00d70b470035c296c00d70b1b0035c321c00d7014905d54014608fa005180a781a5a009f053f0027c1c5c009f08850027c32e4009f00050027c1e0c009f05cd0027c14dc009f05330027c14bc009f052b0027c2d6c009f053d0027c1034009f00010027c1664009f05bb0027c1294009f05430027c12ac009f02810027c0d0c009f0d590027c27bc009f08650027c36e4009f05410027c008c009f004f0028c04dc00a3047d0028c358400a3014f0028c031c00a306970028c065c00a301910028c324c00a309110028c363c00a30bd90028c2cec00a308ff00244013e0a7e004f838b8013e110a004f865c8013e000a004f83c18013e0b9a004f829b8013e0a66004f82978013e0a56004f85ad8013e0002004f82cc8013e0b76004f82528013e0a86004f82558013e0502004f81a18013e1ab2004f84f78013e00fe004f86dc8013e0a7a004f80038013e1926004f84298013e00d6004f84888013e074e004f804982f62000f01470003c32e4000f07830003c363c000f0b370003c13e4000f01590003c052417550005829e80016081a00058000800160072000582dd800160a7e00058252800160a8600058255800160e2e00058140800160686000586ac8001600fe00058432800161b72000582a080016163a00058003800161972000580a38001600a20005829c800161c7e0005844280016038a000580b8800160da2000580278001600f20005829b800160a660005829780016011a0005804b8001601ce000585428001607d6000586b2800161862000580cb800161afa0005842a8001610520005837480016000a0cec804bc32e4012f0541004bc008c012f01af004bc02141035008d8295802360a86008d82a0802360a7a008d86ba8023611960c92803cc14f400f3040d003cc071400f306d1003cc05c400f3033b003cc275400f305cd003cc1fec00f3097f003cc37b400f30d25003cc38b400f3020f003cc035400f309e1003cc39cc00f3046b060b4013e000e004f86dc8013e0a7a004f82068013e0b76004f829f8013e094a004f82a18013e0956004f838b8013e0502004f81a18013e00a2004f871f8013e038a004f83688013e028e004f80008013e0bd2004f80b88013e0a72004f865c8013e1ab2004f858e8013e13aa004f84f78013e00fe004f84328013e17fe004f82a08013e14b6004f8027801e6005600798161801e60a6e00798299801e60a5e0079803c80236029a008d8542802361862008d80cb80236074e008d86be802360dd2008d84118023610aa008d806180236080a008d8002802360b12008d85838023603c20cec803cc0c2400f30023003cc06bc00f30b49003cc08041085
def a22 : List (Nat × Nat) := [(1,0x6af0e203f41820b003c81c40c2011), (2,0x3b59abc3880c105801e40c2011), (3,0x1da8d5e5d00e2030414208003c81c40c205e017808003e011), (6,0xd5e1c406082c00f207103080b4050011), (17,0xba05540e2030414209e04001e40c205c0280080038011), (37,0x15500d806102e0134076030010007c03a011), (40,0x5e010007903401840aa038), (53,0xed46af0bc04b02500b704001e40e203b01b80c005a029), (60,0x1ac438817807f03c01c008003f81e40e206102800c004001f), (70,0xc6c5d10e203f41820b003f81e40e202c), (75,0x1c404001fc0e205e01780b403e011)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1856 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1856 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1856 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1856 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1856 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1856 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1856 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1856 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1856 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1856 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1856 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1856 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1856 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1856 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1856 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1856 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1856 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1856 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1856 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1856 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1856 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1856 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1856 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1856 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1856 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1856 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1856 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1856 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1856 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1856 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1856 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1856 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1856 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1856 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1856 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1856 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1856 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1856 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1856 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1856 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1856 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1856 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1856 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1856 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1856 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1856 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1856 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1856 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1856 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1856 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1856 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1856 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1856 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1856 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1856 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1856 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1856 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1856 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1856 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1856 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1856 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1856 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1856 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1856 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1856 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1856 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1856 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1856 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1856 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1856 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1856 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1856 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1856 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1856 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1856 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1856 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1856 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1856 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1856 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1856 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1856 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1856 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1856 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1856 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1856 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1856 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1856 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1856 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1856 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1856 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1856 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1856 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1856 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1856 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1856 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1856 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1856 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1856 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1856 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1856 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1856 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1856 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1856 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1856 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1856 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1856 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1856 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1856 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1856 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1856 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1856 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1856 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1856 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1856 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1856 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1856 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1856 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1856 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1856 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1856 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1856 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1856 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1856 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1856 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1856 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1856 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1856 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1856 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1856 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1856 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1856 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1856 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1856 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1856 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1856 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1856 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1856 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<1856 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<1856 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<1856 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<1856 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<1856 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 64, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<1856 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg143 : ∀ i : Fin 64, outRef (9152+i.val)%2≠0 → outRef (9152+i.val)/2<1856 ∧ newAt (outRef (9152+i.val)/2)=(9152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg144 : ∀ i : Fin 64, outRef (9216+i.val)%2≠0 → outRef (9216+i.val)/2<1856 ∧ newAt (outRef (9216+i.val)/2)=(9216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg145 : ∀ i : Fin 64, outRef (9280+i.val)%2≠0 → outRef (9280+i.val)/2<1856 ∧ newAt (outRef (9280+i.val)/2)=(9280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg146 : ∀ i : Fin 64, outRef (9344+i.val)%2≠0 → outRef (9344+i.val)/2<1856 ∧ newAt (outRef (9344+i.val)/2)=(9344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg147 : ∀ i : Fin 64, outRef (9408+i.val)%2≠0 → outRef (9408+i.val)/2<1856 ∧ newAt (outRef (9408+i.val)/2)=(9408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg148 : ∀ i : Fin 64, outRef (9472+i.val)%2≠0 → outRef (9472+i.val)/2<1856 ∧ newAt (outRef (9472+i.val)/2)=(9472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg149 : ∀ i : Fin 64, outRef (9536+i.val)%2≠0 → outRef (9536+i.val)/2<1856 ∧ newAt (outRef (9536+i.val)/2)=(9536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg150 : ∀ i : Fin 64, outRef (9600+i.val)%2≠0 → outRef (9600+i.val)/2<1856 ∧ newAt (outRef (9600+i.val)/2)=(9600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg151 : ∀ i : Fin 64, outRef (9664+i.val)%2≠0 → outRef (9664+i.val)/2<1856 ∧ newAt (outRef (9664+i.val)/2)=(9664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg152 : ∀ i : Fin 64, outRef (9728+i.val)%2≠0 → outRef (9728+i.val)/2<1856 ∧ newAt (outRef (9728+i.val)/2)=(9728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg153 : ∀ i : Fin 64, outRef (9792+i.val)%2≠0 → outRef (9792+i.val)/2<1856 ∧ newAt (outRef (9792+i.val)/2)=(9792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg154 : ∀ i : Fin 64, outRef (9856+i.val)%2≠0 → outRef (9856+i.val)/2<1856 ∧ newAt (outRef (9856+i.val)/2)=(9856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg155 : ∀ i : Fin 64, outRef (9920+i.val)%2≠0 → outRef (9920+i.val)/2<1856 ∧ newAt (outRef (9920+i.val)/2)=(9920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg156 : ∀ i : Fin 64, outRef (9984+i.val)%2≠0 → outRef (9984+i.val)/2<1856 ∧ newAt (outRef (9984+i.val)/2)=(9984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg157 : ∀ i : Fin 64, outRef (10048+i.val)%2≠0 → outRef (10048+i.val)/2<1856 ∧ newAt (outRef (10048+i.val)/2)=(10048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg158 : ∀ i : Fin 64, outRef (10112+i.val)%2≠0 → outRef (10112+i.val)/2<1856 ∧ newAt (outRef (10112+i.val)/2)=(10112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg159 : ∀ i : Fin 64, outRef (10176+i.val)%2≠0 → outRef (10176+i.val)/2<1856 ∧ newAt (outRef (10176+i.val)/2)=(10176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg160 : ∀ i : Fin 45, outRef (10240+i.val)%2≠0 → outRef (10240+i.val)/2<1856 ∧ newAt (outRef (10240+i.val)/2)=(10240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<10285) : outRef i%2≠0 → outRef i/2<1856 ∧ newAt (outRef i/2)=i := by
  by_cases he0_80 : i<5120
  · by_cases he0_40 : i<2560
    · by_cases he0_20 : i<1280
      · by_cases he0_10 : i<640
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
          · by_cases he5_7 : i<448
            · by_cases he5_6 : i<384
              · have h := routePg5 ⟨i-320,by omega⟩
                rw [show 320+(i-320)=i by omega] at h
                exact h
              · have h := routePg6 ⟨i-384,by omega⟩
                rw [show 384+(i-384)=i by omega] at h
                exact h
            · by_cases he7_8 : i<512
              · have h := routePg7 ⟨i-448,by omega⟩
                rw [show 448+(i-448)=i by omega] at h
                exact h
              · by_cases he8_9 : i<576
                · have h := routePg8 ⟨i-512,by omega⟩
                  rw [show 512+(i-512)=i by omega] at h
                  exact h
                · have h := routePg9 ⟨i-576,by omega⟩
                  rw [show 576+(i-576)=i by omega] at h
                  exact h
        · by_cases he10_15 : i<960
          · by_cases he10_12 : i<768
            · by_cases he10_11 : i<704
              · have h := routePg10 ⟨i-640,by omega⟩
                rw [show 640+(i-640)=i by omega] at h
                exact h
              · have h := routePg11 ⟨i-704,by omega⟩
                rw [show 704+(i-704)=i by omega] at h
                exact h
            · by_cases he12_13 : i<832
              · have h := routePg12 ⟨i-768,by omega⟩
                rw [show 768+(i-768)=i by omega] at h
                exact h
              · by_cases he13_14 : i<896
                · have h := routePg13 ⟨i-832,by omega⟩
                  rw [show 832+(i-832)=i by omega] at h
                  exact h
                · have h := routePg14 ⟨i-896,by omega⟩
                  rw [show 896+(i-896)=i by omega] at h
                  exact h
          · by_cases he15_17 : i<1088
            · by_cases he15_16 : i<1024
              · have h := routePg15 ⟨i-960,by omega⟩
                rw [show 960+(i-960)=i by omega] at h
                exact h
              · have h := routePg16 ⟨i-1024,by omega⟩
                rw [show 1024+(i-1024)=i by omega] at h
                exact h
            · by_cases he17_18 : i<1152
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
      · by_cases he20_30 : i<1920
        · by_cases he20_25 : i<1600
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
              · by_cases he23_24 : i<1536
                · have h := routePg23 ⟨i-1472,by omega⟩
                  rw [show 1472+(i-1472)=i by omega] at h
                  exact h
                · have h := routePg24 ⟨i-1536,by omega⟩
                  rw [show 1536+(i-1536)=i by omega] at h
                  exact h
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
              · by_cases he28_29 : i<1856
                · have h := routePg28 ⟨i-1792,by omega⟩
                  rw [show 1792+(i-1792)=i by omega] at h
                  exact h
                · have h := routePg29 ⟨i-1856,by omega⟩
                  rw [show 1856+(i-1856)=i by omega] at h
                  exact h
        · by_cases he30_35 : i<2240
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
              · by_cases he38_39 : i<2496
                · have h := routePg38 ⟨i-2432,by omega⟩
                  rw [show 2432+(i-2432)=i by omega] at h
                  exact h
                · have h := routePg39 ⟨i-2496,by omega⟩
                  rw [show 2496+(i-2496)=i by omega] at h
                  exact h
    · by_cases he40_60 : i<3840
      · by_cases he40_50 : i<3200
        · by_cases he40_45 : i<2880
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
        · by_cases he50_55 : i<3520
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
      · by_cases he60_70 : i<4480
        · by_cases he60_65 : i<4160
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
              · by_cases he63_64 : i<4096
                · have h := routePg63 ⟨i-4032,by omega⟩
                  rw [show 4032+(i-4032)=i by omega] at h
                  exact h
                · have h := routePg64 ⟨i-4096,by omega⟩
                  rw [show 4096+(i-4096)=i by omega] at h
                  exact h
          · by_cases he65_67 : i<4288
            · by_cases he65_66 : i<4224
              · have h := routePg65 ⟨i-4160,by omega⟩
                rw [show 4160+(i-4160)=i by omega] at h
                exact h
              · have h := routePg66 ⟨i-4224,by omega⟩
                rw [show 4224+(i-4224)=i by omega] at h
                exact h
            · by_cases he67_68 : i<4352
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
        · by_cases he70_75 : i<4800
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
  · by_cases he80_120 : i<7680
    · by_cases he80_100 : i<6400
      · by_cases he80_90 : i<5760
        · by_cases he80_85 : i<5440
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
              · by_cases he88_89 : i<5696
                · have h := routePg88 ⟨i-5632,by omega⟩
                  rw [show 5632+(i-5632)=i by omega] at h
                  exact h
                · have h := routePg89 ⟨i-5696,by omega⟩
                  rw [show 5696+(i-5696)=i by omega] at h
                  exact h
        · by_cases he90_95 : i<6080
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
      · by_cases he100_110 : i<7040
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
        · by_cases he110_115 : i<7360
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
    · by_cases he120_140 : i<8960
      · by_cases he120_130 : i<8320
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
        · by_cases he130_135 : i<8640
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
          · by_cases he135_137 : i<8768
            · by_cases he135_136 : i<8704
              · have h := routePg135 ⟨i-8640,by omega⟩
                rw [show 8640+(i-8640)=i by omega] at h
                exact h
              · have h := routePg136 ⟨i-8704,by omega⟩
                rw [show 8704+(i-8704)=i by omega] at h
                exact h
            · by_cases he137_138 : i<8832
              · have h := routePg137 ⟨i-8768,by omega⟩
                rw [show 8768+(i-8768)=i by omega] at h
                exact h
              · by_cases he138_139 : i<8896
                · have h := routePg138 ⟨i-8832,by omega⟩
                  rw [show 8832+(i-8832)=i by omega] at h
                  exact h
                · have h := routePg139 ⟨i-8896,by omega⟩
                  rw [show 8896+(i-8896)=i by omega] at h
                  exact h
      · by_cases he140_150 : i<9600
        · by_cases he140_145 : i<9280
          · by_cases he140_142 : i<9088
            · by_cases he140_141 : i<9024
              · have h := routePg140 ⟨i-8960,by omega⟩
                rw [show 8960+(i-8960)=i by omega] at h
                exact h
              · have h := routePg141 ⟨i-9024,by omega⟩
                rw [show 9024+(i-9024)=i by omega] at h
                exact h
            · by_cases he142_143 : i<9152
              · have h := routePg142 ⟨i-9088,by omega⟩
                rw [show 9088+(i-9088)=i by omega] at h
                exact h
              · by_cases he143_144 : i<9216
                · have h := routePg143 ⟨i-9152,by omega⟩
                  rw [show 9152+(i-9152)=i by omega] at h
                  exact h
                · have h := routePg144 ⟨i-9216,by omega⟩
                  rw [show 9216+(i-9216)=i by omega] at h
                  exact h
          · by_cases he145_147 : i<9408
            · by_cases he145_146 : i<9344
              · have h := routePg145 ⟨i-9280,by omega⟩
                rw [show 9280+(i-9280)=i by omega] at h
                exact h
              · have h := routePg146 ⟨i-9344,by omega⟩
                rw [show 9344+(i-9344)=i by omega] at h
                exact h
            · by_cases he147_148 : i<9472
              · have h := routePg147 ⟨i-9408,by omega⟩
                rw [show 9408+(i-9408)=i by omega] at h
                exact h
              · by_cases he148_149 : i<9536
                · have h := routePg148 ⟨i-9472,by omega⟩
                  rw [show 9472+(i-9472)=i by omega] at h
                  exact h
                · have h := routePg149 ⟨i-9536,by omega⟩
                  rw [show 9536+(i-9536)=i by omega] at h
                  exact h
        · by_cases he150_155 : i<9920
          · by_cases he150_152 : i<9728
            · by_cases he150_151 : i<9664
              · have h := routePg150 ⟨i-9600,by omega⟩
                rw [show 9600+(i-9600)=i by omega] at h
                exact h
              · have h := routePg151 ⟨i-9664,by omega⟩
                rw [show 9664+(i-9664)=i by omega] at h
                exact h
            · by_cases he152_153 : i<9792
              · have h := routePg152 ⟨i-9728,by omega⟩
                rw [show 9728+(i-9728)=i by omega] at h
                exact h
              · by_cases he153_154 : i<9856
                · have h := routePg153 ⟨i-9792,by omega⟩
                  rw [show 9792+(i-9792)=i by omega] at h
                  exact h
                · have h := routePg154 ⟨i-9856,by omega⟩
                  rw [show 9856+(i-9856)=i by omega] at h
                  exact h
          · by_cases he155_158 : i<10112
            · by_cases he155_156 : i<9984
              · have h := routePg155 ⟨i-9920,by omega⟩
                rw [show 9920+(i-9920)=i by omega] at h
                exact h
              · by_cases he156_157 : i<10048
                · have h := routePg156 ⟨i-9984,by omega⟩
                  rw [show 9984+(i-9984)=i by omega] at h
                  exact h
                · have h := routePg157 ⟨i-10048,by omega⟩
                  rw [show 10048+(i-10048)=i by omega] at h
                  exact h
            · by_cases he158_159 : i<10176
              · have h := routePg158 ⟨i-10112,by omega⟩
                rw [show 10112+(i-10112)=i by omega] at h
                exact h
              · by_cases he159_160 : i<10240
                · have h := routePg159 ⟨i-10176,by omega⟩
                  rw [show 10176+(i-10176)=i by omega] at h
                  exact h
                · have h := routePg160 ⟨i-10240,by omega⟩
                  rw [show 10240+(i-10240)=i by omega] at h
                  exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<10285 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<10285 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<10285 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<10285 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<10285 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<10285 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<10285 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<10285 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<10285 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<10285 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<10285 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<10285 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<10285 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<10285 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<10285 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<10285 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<10285 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<10285 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<10285 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<10285 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<10285 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<10285 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<10285 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<10285 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<10285 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<10285 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<10285 → wantedMask (newAt (1664+i.val))=get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val)<10285 → wantedMask (newAt (1728+i.val))=get4 s23 (1728+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val)<10285 → wantedMask (newAt (1792+i.val))=get4 s23 (1792+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1856) : newAt i<10285 → wantedMask (newAt i)=get4 s23 i := by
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
    · by_cases he21_25 : i<1600
      · by_cases he21_23 : i<1472
        · by_cases he21_22 : i<1408
          · have h := newPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
          · have h := newPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
        · by_cases he23_24 : i<1536
          · have h := newPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
          · have h := newPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
      · by_cases he25_27 : i<1728
        · by_cases he25_26 : i<1664
          · have h := newPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
          · have h := newPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
        · by_cases he27_28 : i<1792
          · have h := newPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
          · have h := newPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
