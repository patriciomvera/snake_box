import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x50dd41e1bc0a0e1be1436507540116c05b914ac9de1424a67146d42e509541c5000966506d3ff08f0a2007b4a2107b0a1d07a4a1c4ff812d25a812c2590963114448e12e067f10c8771505140c4ff479708e070407701db1c041d94fec11f17145c408d423308c81b906701a0067819d else (if page < 2 then 0x514943d5024d693144c48515145150f14083778beb2f80bea353cbec3540dd9514144650ed43350a942150454073770a9c2a9cd052a989fe27f4a073350a01513543a50a5420505d4105018d681edccfd1ed8cfa356c6e01b4cccc1b68d4a332d439507d404214caef2138af42140aec else 0x3358c972dbcb162aa4a2a282097125208fe1ee870f1b945d709041aa04d13f64f213294cad32a4ef13024c213b14ec929b49b527246c91ba45b8c18306cbad2ec5121487d2794870fa744251863e68ffd3ff0fe03e38da2368cda83690e0938294585159453510d43e50b54235029455)) else (if page < 4 then 0xf9c3e20f843e00f7c3de0f743dc0f0c3c10f003bf0ef83b60ed43b40ecc3b20ec43b00eb43ab0ea83a40e8c3a20e843a00e7c39d0e6c3990e3c38e0e3438b0e283860e143830dd03710dc036c0dac3670d943613988e5c3954e4038f8e283894de9377cdda35a8d663570d5134f0d06 else (if page < 5 then 0x20188041ffc7fc1fec7f61fd07f31fc87f11fc07ef1fb47eb1fa87e81f9c7d91f607ca1f247bf1ef874a1d247441cec7321c7471c1c6c7161c5463918a8625188c610183860a18245fd17f05fb17e85f817cc5d915a8565158c3fc0fec3f90fd43f40fc43f00fbc3ee0fb43eb0fa83e8 else 0x1ea0c2d1ea4a931b449f81adcbc11b2c9f3251c946168c9452de4943244090b242855f06f81ba042c108521d48438a8df0363cd8b3614d8433c0cef339ccc13300cba32a0c0d3024c052e64b962e18b832944a4e2914a3e26c49ad26b09a2268099925e8911204880e203480c2024808))) else (if page < 9 then (if page < 7 then 0x29789bd30a0da034947641900dd6370cdc2357cd5e34c8cf4381cde13780034330ce3438f0e5a394d48351fd47951e147751d147351c947151c146f51b946d51ac01807ec2c523188c023053f549f537d48ed3e444913af44012d948791063ffcf91388cde3375c70d337c70c352c7ab else (if page < 8 then 0x4c70f7d3b5939c2fe03072308d072fd422d0500c7b31f82a20a842ff2cdcd0b2ce4b3c0c6c14d07f930b4a591bf05ad3ce4cf908c3f09317359d3ca44b4d5408a908339d12894f154812fa4be20f6c6f418acdbb51f12e81d946410001031316c9023214aa251e8900484c00b0024bbb else 0x51f491915e0936375014525b01901000d9e0648485129124045680fc004491a52010081474053064cdb92460577387948236d84e507f4d570b8cd7e297c9be2ef0c293310cf533d8a6026fcc2a2ef4cc52620d7f46b0d2334a031a24a86cd2ee01fc284c1b32a60fa43f153233e8c9fb)) else (if page < 11 then (if page < 10 then 0x27b09734024dbd1a74b3d0a94324282c13d0804b1e0e6050d0870b382fc8501404900e26d4fa13924dfa0e503a70de0601180875e1c9c5ee37d8a41246c9310c143062aa033b0ac489b00901d205381cc2f501f80b5433403d42e80a9ca953a8cc223a990290524bd2380c95436e8316 else 0x23bc8fa051102c36448171ff4637294cfd53de0559399096e1e0c7b127fc9490c044e638148c50a3d2df0acca520160269349c0d71f74cec100480a1c98642348863c364ccf22070766241c9081eec9553f10ead38813140d2016c27ad1a715a0a2616ccc1a096021b28ac34240c0bb9) else (if page < 12 then 0x12ec5302d843d940445d207e8be83810e022cac304074147b0d8004401243370c542ca02640a933ec2bc0ac832d2bec25c09c825d09ac513095033d2ba41ff080821d2ea86e333f011546ecbde38ed2a137c8df320548101d68d873308d8901700430b10b6d14ed2470868567278c3a9 else 0x2008be406ac185457c24a30ac55d32fc63a1d74d9c38ccd9d363463e1d885bc39f05b516f4a00387cb1c1b60e0630587820a6413538843ff3518d944a1829e2d38fba09f8a102a84ddb51a5468001495a01683300ff88ed00412184b6116b48d8e1a38653984f540d649cd4854864579)))) else (if page < 19 then (if page < 16 then (if page < 14 then 0x366c7633a9469f01043382f706fc0c9ca6d0a5c32e09785c109b0b2a44e46f50a4c1262f6c88c3dfd29e3bfc1e424a0c1711706f72168ccf1478bb315d4c460e4c0600135027119807f008546a51b0e01494478618fce000ddc33203c01f5317c8cc3874dff02d8fa243f50f90638112 else (if page < 15 then 0x4d60240494929447a91e80f109b725e05eb0fc83a60edc3f836309b418d836a14305b60718e893ea428c02447a1453ce8b0b0112b00e80a0382d0fe09c02cb0a1ceb93a208ec2d80c4f13051031ec10f835604a2069ce611438db32f64ee61f984ba033cc7c139c0fb2b88054307c923 else 0x40f11dd17c8cde07c0d3803ac0ec34dcdc63714d4c3588b0e2c3c1c1043ccfe08fd3564820d734d9d13e0d5486a405d34446b931a41e8c8303a4d3533413833328cf93cd939f44393684e953824e843513444b104b9cccd06a12b647d91664fe52f84c813f84668fe349a52ea4c7936e)) else (if page < 17 then 0x1a8cb4c111851c055c5ef1768cb902187f8113c4842cb8cb70828114098850f10ec50b34b82f434acd1d057c1f44454dcf4ad02b934013373bf91790584e9f104d3b534b111038d48b42fb8a6a4505266495534a1b9c288315139b4f611e23f00b641a6d1f14404ae02b7cada4d993c6 else (if page < 18 then 0x3f18e664f9d14834a88dc2694d4435004d04d24ed748989c90b5c6731730c3648749c746608e43514aee4408277450d13647d0dce4ea47670c948cd3468d3f37340f14ea042d3af018b4dc852f1a2c27611653aa35040f348348404960d2d34c4cb849208bf40a924c492444101a8bbf else 0x3f9c366372c0ef1bc45ad0aec5b42604be3392cd8645fc8ff13b82d327a015b03005161460dd02c8c819374c98c350d24f02fc2910b85111262d4754bc0d180cbc6fa2bc8bcf48b443c417831c4934c3840b87742210ea002c0dd23e806ed19e12914f0d34b03c939d4bf00ea0308adb))) else (if page < 22 then (if page < 20 then 0x2c50d8138ac31e23106a902746e921b88861db008d0304b5544e91c10ca4dfd11f800429dcb8a4bc518041c119c3914e412e243593a788380634d80371ce423944d9203a0c3a39649724ed819a097d0223508d474ce888e0d91326485d14544f11463c252fe4e65330019d2ee4ecd024 else (if page < 21 then 0x3acc4c609e42710a2843f23684d5065c0ac01f84b32a188e012c05e6145c6ea0ad4cb30ba4ee3112c63d099878c192c86f1374a7e32d47950c209e71ddd3a64d4917b2358a791e44048243c3362a408d72ccc0c331b8523151cc322ed886b03b8b30231cd782c4cd9929bcb4b0c848d1 else 0x1a300a82d94af94a54e96469803d27a48902d084b11dacaea39fce923a544af131402d1ea8b5311f4a8c2a2d1a51a8078d2a344422a20a7101f40e50a504c7242450a12b8251133467502884881da84b23b947b8397803b23500ad23380721aac48912ac4d80a246a8127c49e135028b)) else (if page < 24 then (if page < 23 then 0x3c08c80422d26a3c10295452c74d148051f0348705450115e4210a364580a7c218913b022085439489ef2148aff186c619486c3d00f4c52529fc35729886153ae862911c430947a52b809f007847b44941254e6811ec4803c688213b88fc9110ceea09ccee12998ede025c09a0a09292 else 0x1a88e4d0958382092c4be1b409f138405f012a886d11a04ad00e06ca10b009c2c6449a3ad476d1298789194843019e867c01cc82f47bc87924bceb4135882d2e70b080ee4a37149052a298ca9e365434642340aa3c602c1144445a14c45282cfc434111d1e13c58eae10bc6342b9c61a) else (if page < 25 then 0xf8e0d234827811fc6a70b7c4630e2406e12084830f54b5e47983d428e40b92b988c82d98eaf11cc6312b50e2c3a3ce132340b4748b8e12369c6322600e4c26142e542144e211ac4ac21f0eaa09844e0224cb343bcce17322cb4012e407412fc9ed206c5122e2c3d82784e11099ce0e else 0x522053312f04c33c00b8736bc4c40a04dae421853414dc3f33aa0a470f583d70eb031d0c7c2be0afc33c3ba02450cf83d20d38f010d3c24336851a802044a8011432826ec4a914b04f0209cebb2b8452e2c60af50f8cad60910339)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x4e6939a1f3c7ae4e6939a4e690784e68e0f4e684870c9880d4e682784e6939a4e684664e688263f24a530bd43270bfd39a243c5a911787251ec847b1f5445f4e689de00043dc0ca43bc10ac48b21d880c117047c202082b0ad043713982be1384d0b133044510d4e0413743bd3474e19 else (if page < 2 then 0x4e6939a4e6939a4e6939a4e6939a2b6006e4e6939a1f4139a4e6939a4e683834e6939a4e6939a4e6939a4e6939a29b041c09f139a27d03040e08b5e4e688284e6939a4e6939a4e68ce04e6939a4e68db24e683114e6939a087d39a0b10d754e6939a4e68a660ed83864e6939a4e6939a else 0x4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a363539a4e6939a4e6939a4e6939a4e6939a4e68a804e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a08f849409984ab1254aad33d139a21a139a)) else (if page < 4 then 0x4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a278539a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e68d914e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a else (if page < 5 then 0x4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a else 0x4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a))) else (if page < 9 then (if page < 7 then 0x4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a else (if page < 8 then 0x4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a else 0x4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a)) else (if page < 11 then (if page < 10 then 0x4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a else 0x4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a) else (if page < 12 then 0x4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a else 0x4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a)))) else (if page < 19 then (if page < 16 then (if page < 14 then 0x4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a else (if page < 15 then 0x4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a else 0x4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a)) else (if page < 17 then 0x4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a else (if page < 18 then 0x4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a else 0x4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a))) else (if page < 22 then (if page < 20 then 0x4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a else (if page < 21 then 0x4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a else 0x4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a)) else (if page < 24 then (if page < 23 then 0x4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a else 0x4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a) else (if page < 25 then 0x4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a else 0x4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a4e6939a)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then (0x4ec25f3b08fce817403e01e00ec06402a00d4e817407a01f00f00760320154e817407a01f00f007603200d4dc25f3708fcdc2233605b00f8070037019009802d3605b01d807c03801b80c802dc406202f008f101880bc053880bc052011e203101780b7101780b40232f096cbc2532f08fcbc223880bc05602796847e5a111da02d0158037f01d80bc057ac05e02b005eb01d80bc057d80bc05600bd602f01680aef01680ac017d80bc05a02b948447380bc04e007ce037017809f7017809c00f9c05e029013ee02f014809f08084032011c202100e80470808403e011c202100f8066100f80640238404201f00ec7c23b1f08cc7c223840ba02100edd00e806c01b6c07601f00df601f00d802ed807403600bec03e01d00dfc03a01b005c64223b807c02e007ae01f00c805f700f806402f3405a011006cd00e804401b6807402200d9a011006802e100c804401324052011004c900c804401348064022009,0xafb0ae50acf0a6b0a0709a3098d0977096108fd0899086b083d081007e207b5079f07890773075d0730071a070406d606a9067b064d062005f205c5059805820554052604f904cb049e04700442041403e603b9038b0375035f0349031b02ed02bf029202640237020b01f501c8019a016d013f011100e400b60089005b002d0000) else (if page < 2 then (0x17d0b0df425f7d088fd03d81b40bbfc0f606b01dfd03d816c077790b8de42c379097de42230207903b81a7f81dc0ce037f207702b80dfc81dc0ce037f2077033815ff81e40ee037fe07903b815ff81e40ee067b88586e213bb884bee212db884a6e211fb88466e21118103881b40d3c40da04d016fd03881b405bf40e206d026f103681ac05be40d2049014f10348124053e40e2069014f903881a4093c40d2067014d8429f61097d842536108fd8423b6108cd842230207d0308177e81840ba01dfa06102e8137081740b601dc205d02d8136040f206102cf90308164033840b204900cf90308164093840b205700cf903081640af840b2057024d3c25f4f08fd34223fc07e02f00fff01f80dc05ff80dc05e01ffe03f01d80bff01d80bc03ff80ec06e02f,0x929091308fd08e708b9088b085d08470831081b080507d607a8077a074c071e06f006c20694067e06680652063c0626061005fa05e405b505870559052b04fd04cf04a1047304450417040103eb03d503bf03a90393037d034e032002f202c4029602670239020b01dd01af01810153013d0127011100e300b50088005a002d0000) else (0xc9024df80fec40635e02fad016d580aea40534e027a5012d080867403b3601b9900ccb805e3401b1200987003c041fe0fb07bc041fa0f506efd83ac1b60bbff07d836c177fa0fb06d82ee020f907a8367fc1ee0d705bff83dc1ce0b7f907b839c1affe0f907b835ff41da0cd056fc83a41920a9f9074839c153fa0dd0668277f41ba0db04efc8364192099be05e02ec1640aa04d00ebe817c0bc05d82c813403abe05c02dc1640a604b00dbd817c0b805b82c812c036bf05b829c12f620ad0558297ac1760ad055d882a414e0a5e705b829c10fba0a104e82576c17609d04ddb826412e087cd04e82341175a09d046822f24152099044d482641120878103c81c40c30207d0388186040fa079030c081fc0e20618103f81e40e30207f03e81c6fe179bf85c6fe161bf84defe12fbf84a6fe11fbf8446fa171,0x9c409af099a09850970095b09460931091c090708f208dd08c808b3089e08890874085f082f07ff07d007a107720742071306e406b506860657062805f905ca059b056c051604c0046a041403e503b603870358032902fa02cb029c026d023e020f01e001b101820153012400f500c600b0009a0084006e00580042002c00160000))) else (if page < 4 then (0x7803201200700240043f817409003f00e8021f80ba04801f0074010f805d02400f003a0087802e812007001d00438017409003000e8021980ba0480130074010c805d024009003a0087f02b012007e01600438015809003000b0021980ac0480130058010c8056024009002c0085d02b012003a0160043f815009003f00a00215009003980a0021e00a804801c0050010e005402400c00280086602a012004c01400432015009002400a0021740a804800e8050010ac05402400580280087f02400fc0230087802400e00230087e027812007c00f0043e013c09003c00780213c0900398078021e009e04801c003c010e004f02400c001e00866027812004c00f0042e813c09001d00780215809e04800b003c010a804f024005001e0087c027012007800e00427012007300e0043c013809003800700219009c0480120038010ba04e024007401c00856027012002c00e0042a013809001400700213c09c0480078038010fe04c02400fc01800878026012007000c0042e813009001d00600215809804800b0030010a804c02400500180084f026012001e00c00427013009000e0060021fc09003f004c02101040ff81fff40fbf607bf903cfb81dfd40ebda06de9034f3819f740bbb605bd902ceb815f540ab9a04d,0xeb30e6a0e210dd80d8f0d460cfd0cb40c6b0c220bd90b900b470afe0ab50a790a3009e7099e0955090c08c30887084b080207b9077d073406eb06a20659061005c7057e054204f904b00467041e03d5038c034302fa02b10268021f01d6018d0151013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000) else (if page < 5 then (0x3e01c009e03c018003de00e004f01c00c001ef006602780e004c00f7e032013c07c024007bc019009e038012003dfc0ba04f01f807401ef805d02780f003a00f5d02780e603a00f7802e813c07001d007b8017409e03000e803d900ba04f012007401efe05b02780fc03600f7c02d813c07801b007bc016c09e03800d803dc00b604f018006c01ec805b027809003600f5d02d813c03a01b007be015809e03c00b003de00ac04f01c005801ef005402780e002800f7002a013c060014007bc013c070011807ae813c03a011807be017409c03c00e8039e00ba04e01c007401cf005b02700e003600e7802b01380700160073c015009c03800a0039f809e04e01f003c01cf804f02700f001e00e4f02700e601e00e5d027813803a00f0072d813c09c01b0078039fc0f804c01f80f0018fe05d02600fc03a00c7802e813007001d0063f816c09803f00d8031fc0ac04c01f8058018f005602600e002c00c7f02a013007e0140063c015009803800a0031fc09e04c01f803c018fc04f02600f801e00c7c027813007800f0063c013c09803800780319009e04c012003c018a804f026005001e00c4f027013001e00e006320150048014004fc013c07000f004ee813c03a00f004ff81f809003f01f0021fc0f804801f80f0010fe04801f80e6010f807802400f00700087802400e60700087f038012007e0300043f01c009003e0180021f00e004801e00c0010e004801cc0c0010f007002400e00600087f033012007e0260043c01980900380130021fc0c804801f8090010,0x11be1175112c10e3109a105110080fbf0f830f3a0ef10ea80e5f0e160dcd0d840d3b0cf20ca90c600c170bce0b920b560b0d0ac40a7b0a3209e909a00957091b08d20889084007f707ae0765071c06d3068a064105f805af0566051d04d4048b0442040603ca038e034502fc02c00277023b01f201a90160012400db009200490000) else (0x1e80b403bf407a03bf407601df407602df203900cf901c80a790148067c80e406fc80dc033c80dc053d404be8097900af2025ec06e033b4052025cc0475808e7011ec0272c01a00bd80340173802400f7004801fb51d5fa01cb7f81f80f803f01f00f1f80f807801f00f0070fe07e03800fc07c0307f03e01c007e03c0183f81e00e003f01c00c1f80f007001f00e0060fe07e03300fc07c0267f03e019807e03c0133f81c00cc03f0180099fc0fc06401f80f8048fe07c03200fc0780247803801900700300123301900730260123c017407303800ebf81c00ba03f0180075e00e005d01c00c003afe07002d80fc06001b78038016c07003000dbf81740b603f00e806de00ba05b01c0074036fe07002b00fc06001678038015807003000b3c01740ac03800e8059e00b605601c006c02cfe07002a00fc06001478038015007003000a3c01980a80380130051e00ba05401c0074028c805d02a009003a0147802d815007001b00a3c01580a803800b0051e00b603800d8047f80f804f01f00f001efc07802780f807000f7c03c013c078038007bc013c073038007bf81c009e03f018003df80e004f01f00c001e,0xd6d0d4d0d2c0d0c0cec0ccb0caa0c8a0c690c490c290c150c020bef0bdc0bbc0b9c0b890b760b630b510b300b110af10ad20aba0aa20a590a1009c7097e093508ec08a3085a081107c8077f073606fa06be0675062c05e3059a0551050804bf0476042d03e4039b0352030902c00277022e01e501a90160011700ce009200490000)))) else (if page < 9 then (if page < 7 then (0x5fa2e882b00597e8ba20a801465e31a82e8075c08dda0e00306da35783581a805602a5a82bf82700396a0afe09800c72c38b83980cdcb0e060e403271637683900c9c08db20da02d6ec36183680b5b60d5e0d402a6b03438330099d58e820f003875639683a80d5d00e2e0ea0355540450210014004d1065d0640123b483f01f007c03c76b07c01e3b583f80fddac1f807ce7c717e046dbd60689d5c687d1065fd0c65dcbc637cb8635c6c5fbc685f9bf45d3bf05d1ba05a9b4c57faa8086042001800910038813405e02000880380190006102f01600a003e010007c03400eb002000c205e02e01400416003081780b80580280082c007903881840bc0580280083f41f20f5eb06582afb41d60cbef073829fac1cfb20d704bed835fd01780b80590290129760b7059d682a414b3a09904ae5823411716087fa07903afb03681afb81a40cfec0b601bf605b025dd02d806fb81640aff407a01d,0xacf0a9d0a6b0a390a0709bb09890957092508f308c1088f085d082b07f907c707950763072406f206b3068e06690644062c061405fc05e405cc05b4059c0584056c0554053c0524050c04f404b5045103d4037d032602c202a0027e025c023a0225020301ee01a501830161013f011d010800e700c600a500840063004200210000) else (if page < 8 then (0x1fc0fb0750368175ac0b604f025c10da809c04c0254109f80f807a83901a97804001e40ec07402c00e25c06e01f00c005e02600758010006102f01600a0020b002000c205e02e01600a17804001e40e806802c00e29806c02e014009a04a0064400a00300088038018008bf02000fe076037017807d7e04001fc0f406e02f00fa3c05e01f007c0340160074780bc02000f806802c00e9701b806002f015009801d7003881b80d806802800c2e008003881b80d80680285c010007103701a00a0030b802000e206e03601400612e03700f806002f015003a20050018008002200e0044400a0030010004401c00c8003e41ec0f406482e2000fd07a037019a0adfe05f82e816c0ae04f4600b002000c80580110107f03f01f00f00704001fa0f40760370179e00b105702b0150090e805c02a414c0a40444001f20f607a03a01717c04001f40f406c02e4001fe0fa07b03b81bdc00d906b0350190098bc02000f207603401625806c01800b405400ce005082781380980486602b012008d0450213c01da0ea07203301590007e83e81d80dce80703bc02000f2074038819c06f7804001e40e206702c00ded81200360084e817407a01f00ec05401acc06402e813003a00c74037681a80cc064e046b1ff077039c1bc0da05f02e816f69813801cb4c09800c5540050018009780b005682a814808cbe02000fa0740360170079f80f807b03501980c805a0115f810007f03981b807dd58e060e403881b40cc02ddd86aff007203501a40cc06402400a0045ce0c705c02c01520a4e406a03301900440120050018009c80b405602a008802400a00300131b17e416c036,0x12d51299125d122111e5118e113710e0108910320fdb0f840f2d0ed60e7f0e280dd10d7a0d230ccc0c750c1e0bc70b700b260adc0a930a4909ff09b5096c092308d9088f084507fc07b20768071f06d6068d0650063805e1058a055b050404bb047c0464040103dc03b70385033c02e50283023901e001c80159011000a100320000) else (0x3ab9ac758808f58804e5807d03880ec05e02d01275638181f40e206d0335001c00c004001900b005002200e0046362e882b8150037013d540138034014009afc0900086b10700182aa00a402200a004c001f40e206e02680c004001d008d540880140092030016808003e0118003e41e80f007203601900b80547c83241600a90520266aa013402200d00374003901680ac054009002800c004e806ed011f3e376dd82b414009d04a022ef812c04001f40c204d01780b4023d58e0655409701b80c803e01800bc05200e0025540248044014009ed46af03501980c9da8d5e023e046af009f0235781cfb51c0fb51abc0e406a0330192c008003081780ae0490100046000c205e02e01400600200088038019c08d5e07903081680b31e030816c07c03b010007c01dd001c006a03301900c174c15802cba60a80145fb05b00db1b82e807597c190048d120cc0266ae0660132fc02b00597e0150028cb80ba01d63405b00db4303200917e81580a801600a38b03901c00640304001fa0f406d82ec13bc08d5e05a02b0153811abc1ae05a02a4b80fe06b01f00c005e02a0074a00e206701b80c0052024bc01fc0f207102480dc033ec0e705f02dc1640a901b440092030010004401c00c8881e80dc06c03581280551102500a803400e006002ef808003e81d00c204d016f402e01600a9052021f9c1700b005482901110007e83e81f20cd05ddb82c01520a404c821ef007d03c8184092029,0x10be10a6108e1076101f0fd30f570f0b0ecc0ea70e820e430dd30d600cef0ca60c670bf40bcf0bb70b6e0afd0a630a2409e509c0099b0976095e091208ae083107e507810735071006eb06c606a1067c06570632060d05e805c3059e0579053a04fb04b10472043303cf0378032102cb0274021d01c6016f012600dd0093004a0000))) else (if page < 11 then (if page < 10 then (0x76a35785c010007d03881b80a0030014e3405b02b8150027db06682f014009d04a022fab1c0c1cc0e40330193811abc2c008003081780a004d0100067ab1c0c2e00e403e81e40e206e02800c37017807c030017809804001f00b003a000fa071037014007c03b01780b401d0007f038819c0bc03701800bc055a0060029013008002200e0060023700f807603001780b404800e0067d03a01c40dc06102680f0061580a804f024004a01e0084a00e204901b80bc0520118e017007602000f80740197003e81c40dc06802800c2f007903a01c40c204901c4001c40dc0490148098023d60cd05802b414808bbb05802b414809d045dfa2d383c01500700145b82a414009d04c821f9f83f81f807e03e73f07f03c00fc070ba409c048007002174813c09000f0042e9026012001800855504f026003c018ba409e04c00780315fc1f809c03e0072e9027813801e00e5d204e0260038018e7e0fc07801f00e169c16c0ac01b00b381808f881b80d806802800f006002d0150092000e206e034013407c030017809801d0007103701b00a003e01800bc04c00eeac72d0be03fc1f60bb04001f40e802d8003f81c40ce05e02800f806002f0075b01780b003e01b809804001f00c803a000f207403401840bc05802800e0041c80d406401b80bc04e0120050012e807803b01900bc04001f00b002e2007103080c004001100700225c03e01d80c005e026008802efc07f03c81c40dc05e01f00de2007103080c003e01100700323c05e01f00ec04001f00e803a5c07103580f8076030017803b901a80cc02d01280480140069701b806e03001780a403e00e8f017807602000f805801d7c04001f40e806b01d80b7601900b8054028013209404802136c17c0bc05d82c815403adc06602f01580a004e8250120084dc05e028013a0990466e02800f806002f013008002200e0045f810007f038819c0bc03e01beb107801c25c07103580f8076030017809b5881a80cc0649701c40dc03e01b80bc05200e,0x16db165b161c15c6157a14fa147a13fe1381131112a2123311d1117b112410cd1076101f0fc90f800f370eeb0ea20e630e240de50da60d670d280ce90caa0c6b0c2c0bed0bae0b960b1a0a9d0a2009a0092308a6082907ba074a06e60682061e05ba055604f20490042c03d5037e030e02b8024801ff0183011f00fa009600640000) else (0x5d004f02400c2021ba009e04c02400439701740b605702b015000c0046d833414009f04e8232aa83f01c007c03055507e02780f801eaaa0c804f012003d748aaa0f004c01c00315541c00ac03000b32415208a044e682b411a086afc5550094502181097804001e40ce058013fd03c81c40c205e026808003b6004001840bc0580280076e008003881b80d8050014dfa2e882b01500259701c407c02f015009801d6003e81840bc0580248080023c0c1e0070d6216007c02000c205e02d014004110028013406002d010004401d0007f03e41e80e807302e016d1e02f00dc05e02000f806401dc00bf05882b00c002ceac7032aa04b80dc06401f00dc06002f00700122006102480c00320110076b107c01840b405902a4b007802f01680a8022005aaa0ac04f00b003d5541e00cc0380132e802400215541c009e030007aaa827813801e00e5d004c0063b5169c0b405602a55507f02600fc018aaa0fe07001f80c15541fc0cc03f0132e8027803d74013801cba05a70115d22d4808ae9169c13c02200f5f809402a013009003c81c4060026f807803901900b805802a4148088e806402e01600ad0548260120084d620738003f41f20f606c02e32e04b81740ae05601b807c0300074600f2061010006402c008b802000f207103701400600298003f41e80cd05682763c05e01f008003e013be02000fa07403881ac07802b9b02d80ec03e01b809802df40be05d82a813403a8801c40a002900f806402200e8e017004001d00d00332e02e815c0ac015eb109701ec0ee06e03200f806002f0075d82c015a0aa0520233e41ce0be05b82c8152036,0x12ab126c122d11c7117e113f110010c11075103610070fd80fb30f910f470ee50e8e0e370df80da10d3d0d180ca50c410bdd0b790b300a960a3f09f3099c095d091e08f908ba087b0856081707d80799075a0735071006eb06c60687061405a40534051c04d2045f040803a4035a031002ac0255020c01a8015e011f009f00560000)) else (if page < 12 then (0x9700f806002f011807c0237004001fc0e206502800bc0238d8ba20ae05401c40639781740b604800cc021960bc05802b414808bba009e04c00dc02f4007c03001780a804c0200088038019ac42f00f804001d00e206a03200dfb51bb41e0070ed46af07801c2e007903881b80c20490185b01d80dc03e01c00dc064030017809801d840bc05c02c014007802000e8050017da8e826afb5055504800480210007203881b80c805002680f806e02f016804801c004e8011e03901780a803e01b808003e01d0070013b51abc10007f03881900bc05001d80c005e00ee806ed04001c40c805002680f806e02f014803b1a02e815806e01f00ec064030017806801d55022206e02f00f806002f010007c032004e046af2aa04780c205401b80bc04001f00275638185f01c808003e81980c805b026ee030817806e03001780a403e0190076e02f00dc06002f014808003e01900775638184b80e206401d80dc06002f00774035785f80fe07d03201840a803e017ee02800f806e02f01480800320110076e02800f807602f016808003a011007790280124060029010006402200ec205e02680f807601f00e804401d0007903a01c40dc05802800a4023a00a0030014809003e019008803a000f6071035814007c030017803a6c0b603f819c07003701900bfe01e008003e01d0098038019b807c03b01780b405200e0064001840b605001e007c03a00cbe05b82c815209904380daf008003c81d80e806100cdf010007d035816c09b2803400bc052011003c001fe0fd07a036c13b7803e81e40c205701bf3f07f03e00fc078ff07e83e41d60adaaa0f807801e00e1cfc1f00f003c01c3a083e013c07800f55507802780e001eaaa0f004e01c00395541e00e00380182aa83f819007e0246af07001cc0c1d58e0655409701c40c803e01d80c005e00e0024b80e406e03200f806e03001780b402400e0024780bc037010007c03400ec680ae05402400638d015c0a80188047341780b005682a81530006102f01700a002000e80680196c05e01f00e006e026010007c0277809402000f206701b80c005374813c0980480184042010,0x1864180d17a9175d171116c81689160d159a1568153614df145513d913b4137512c4122a119010f610690fdc0f4f0ecf0e530dd70d570cd70c5b0bdf0b700b010a910a2209b2094e08ed088b082807d2077b073106e7069d0653061405d80599055a051b04dc049d045e041f03ed035302bb0264022501e6019d012d00bd00590000) else (0x2aa833013c04c00f76b0bc03f81f008003a016006f7e015009804800265e0b603b00f806e03001480980110007c83d01920a904cd001800a404c02000c805402200eba055509d02e80f403e01e00eef016007c038010007c032013ba055507803200e0048ba457f07c02600f0018ba455507c02700f001cd5e5d02aa83800c1740aaa0fc07c01f00f1da8ba05550700182e815541f00e003c0183b51abcba455504c0063589748aaa09c00e5f808c02a013809804800e002d980cb04e024011a084c6c5d109b02d815003e01c00c805e016cb813605d02d815c0a801c005af007903b01c40c2058014f5635781cfc81d00e206e0308124070030d6216004001fc0c205602a014009a019ed473f07801c2f81780bb05902b413a08b01d5800c205e02c014009a02000ec780bc02000f804c01d740aaa007dd8073ed45550480043811abc0fa06102e815ba083f81c007e0304001fa0f407803901b80cc05e02b2f017007602f010007c03a0140076362e884a016c0ae05602a00d0030f807003501900b8050026412808880030817809a03000e804401d9702740ba04f027007c03c01900abb503300e206d03300b75881e40e206a034eb12e81557b51abcba05559003501980c8022008002800c004ed60fe07c02d80dc06102f00ec06e026e806ed2aa04b80dc06401f00ec06002f0070013b518d425c0ba03700f806e030017803b589748aaa0900085d204f0270120061010f801c80e005a02b015002400a0030013981c80cd05d82c015a0a4ba05b02cffc1fa0f907703901bc0d406682fc133d40e405b82a414fd5c0e5da8e82072da06b0353a81cc0e49400dc060029013004400bf20ea07482a7b41cfff41cc0e405d82c015a0a4dd8013,0x13d61397133112f21281123711c81162110010b41068101c0fdd0f910f520f060eba0e7b0e150dcc0d4c0ce60c8f0c6a0c080b880b560af30a8f0a450a200a0809d6098a094b08da086b07f80788072506b206660627060205d0056004e0044603c60387033b02be0268024601c9018d01750150012e010c00b50086006e00180000))))) else (if page < 19 then (if page < 16 then (if page < 14 then (0x1cf81c80e003076a2e9155413801cfd06d83301780ac05002741280900426b132e85801980c804001fc0c20540280080033c80dc06803200f806e02f01680a402400e00276a35782000fe07103201780a003b01800bc01dc08d5e17804001e40e806102d015006f978ba213a05d02d815c0ac01f00f00356c079037019c07c03701900c005e00eeac7030b802000e2066032014005e02dcb85f809702e815806e01f00bc02200ed6212e078019007603701800bc01da00b005001800a4040019008803b2e02e816c08003f81e40dc05e00b5001800b404602000e804401d0007903b01c40dc06102480c35819741fa0d4066027c13a0999d02e807803b01b80bc05a01a8003881b809a02d010004401d3605b00f806e032014806400ff40f206102f01700ae05001bf903881b80c205e02480c0041920b605802b815a0a904c821bb583fc1fa0fa07c83b81bc0adf906482ec1600ad05482741092c01800bc05a02400e802e5007903880dc05e0290127d02f81780bb059022c0756004001840bc04900c8046740ba03f81ac07602f00d4d816c07902b80ec06e01fb801e40e206e03601840932c03581340760300168047fc1ae0be05b82c8132036d5e0f007002040fe013be01f40f206102d80eeaa827012001c0086b132f17e4aa812e08003fc1dc0e406f01b80c803e01800bc01c004aa811e02f00f8056027010007c01c004d6065d06a033017809f04e8264119748afe12e04f027007c030017807002355023c05e01d80dc04001f0088012400d406401b80bc04e0220080028009cf8aabcf8b4fd04d5e0f00386b032e83f41f20e405802b41536004001f40c2058028008003bac4ba455504c0063b515541e0070aaa0980480060021abc25c0f007001980c806001f00ec06002f0075d02aa8016e81554017dac2f80fc07c02000f405c01e6b10b003e010007d03081780a0020ba0555039eaf2e815541e0070eac7032aa04b80dc06401f00c005e02900f8013681a80c9050026410fb80cd056828013a094f906482a414009904a6362e884a015c0ac05400dc0600088801c40c20300138080022007,0x1839180717c8174b16b1161b1581150114811404138413041291122211af114d10ea108410200fbd0f590ef70e950e320dcc0d690d120cbb0c650c0e0bb70b600b090ab20a5c0a1009c6098708ac082c07b9073906c606490631061905e70581051d04de04ac046d03d303ae0389032302b0028b024c01b20169012000d700640000) else (if page < 15 then (0xe9064831f6813401b620ad054de82b6000bc05c02c01417c0bc05c02c01415541580900160042aa83e01500780145fa07002c40e006001600a2aa827013001c00c55507002400c0010aaa09e04800780215541500900140042aa83c012007000855507c03800f0060aaa0f005401c00515541e00980380062c413009001600a00300108003881b809203701780a40233605b01e40ce03e01b80bc02d7405c01f00f0076032017808003a011005ef02b415209f04e826411c084e706482c0152087e204d01d80c005e02d010004401d55017c0b705902a410803600f806402e0049601c409a03b01800bc05a01df906482d81520a004f8267e41bc0d4066827c13a0990470213881b809203e01800bc05202600c803a000f907a03c01c80e006b03501900b80540262e804440dc05e01f00c005e029010007c02200e002554056828013a09404200ec03e01b00273f07f03e010207d038fe833415a0a004e8252aa04400a0030014808003a0110075d01b80d605b01f00ec06002f00d003b8814009203701780a40400110077603301780b005682901380900426f03501920ad050027c13a0990470212e80260120061010e3405702400e2031be02000fa07903881ac077d58e0612e038819007603701800bc03e011f405d82dc15a0a904a5f010007d03a01c409a01dda06482a414009904a6b107c01840b4059ba00ba04e024007602f016808003e011ba40980480124052009ed60fe07e03e01032803c812406e02f0148047b583f81f0081030e34057027807e037d406482dc15a0a004e82641093e03f00fc07403600f6801f00e006002f014808c03e011fa06102800c004001d008803800b7e04202000fe07d03c81b80bc03eb002000f206102f0124040011aa801d008803400d97c2e00c804001f40e206101800bfb51abcaa808003881900a004d01f00c005e02d0070013fc1b60be05d82c813a03aeac7032aa04b025007103300f007603801800b4052024,0x168416621641161f160a15cd15911552151314ba147b143c13fd13be137f1340130112c2126c120911a5111b10b8107c100d0f800f1c0ec60e560dda0d420c9b0c1b0bcf0b860b130a960a2709b7093a08fb08bc086507d8078f073806ef06b0063005e405a5054e050f04d0046d042303b4034502d40270023101be010a00b40000) else (0x1d80ad05482337c1a809fb104f026005802800f00635816c0973409600bea055aa005ca005ca055da065d2065c205f02be102f816f7819c05fbc0d602fbc01e00bbc01e007da05d026dd0268037641920c7bf05e8287f81840bfb20d1064d082741337807c01f840be01fcd065822ff417b7a09df905cf703781a00ca063023afc07f03b01c40c203e92005ba055ca049d5066d5024d5026f203501980c80426c83575412baa0c9f506aee834419bba0d5bc02200fe2061028f103780bee416fa40b2049b2049004c0017c0bc05c02c2000be05e02e0141720998083fc1fbfe0bf05bff82fc1770107f83e68413e09de90648226e41537e0bb05bde82efa41b20c9,0x80907da07b8076207410720070c06f806e406d006bc06a80687066606450624060405e405c305a20580055e053d051b04f904d904b804960481046c0457040e03c403b0039c03880373035f034b030f02fa02e502d002bb02990284026402430222020d01ec01cb018e0151013c011900f700d500b20090006e0059003700220000))) else (if page < 17 then (0xe046af0b002000fa06102800800337004001c40dc06501844009203001780800320118003e81c407c03b01780b40238407c03000f8058022008ba00a100e0062e9028403c01c00c6ae0260122aa0538220084037017809a0300100044009e009e038013009001ed5c55408800c0040019008d54088012406002000e8047b51abc2e008003e81c4092030d6065d0260122aa04400a003001000440191002480c0040011003c40092030010006402200e9701fc06e02f0148046f016009203e01b807c0320119701b807c03701780a4023abc1c007f02f8153811abc22208003701840a804d010003b811abc0c205f02a7803801aa090028f101f00bc0540200088022bf03601700a004c8250017fe0e705f02e016e0b204b6ae032ff83f416e0b08f015c07c02000f806401d9409b0007e83e81e80cd05e6a02f813e09d0426a82f014009d04d55408802100a003001000440113e08f0424780c203e00f8058023fa0f907403635881840be054c904e826412ddac20207c03c58010006102f0170092020b701bff03e81c407602f016ec032415209d04cfb03b81ce0c905b82a7981c80cd05d82b4153fe0f9072035017dfc06002f015008003e01a880124060029010004401d7603bff06f8353fc1de0e48002b41520a0d804e82641117c0bc05c02040636004001840bc0490100066000be05e02dc141e80bb05b82901297004001c40d806101800bee008003881a00c2030017dc0100071034012406002fcd064fe83e81f20dc,0x113c10c9107f10280fc50f700f3e0eff0eda0e4d0e040dab0d520cec0cba0c610c170bc00b760b140abd0a7e09fe09bf0983092e08d5087f0867083807e107cd07830747070b06a506830639060a05d805a905770520050b04c30487043e03f503b90364030d02f802d602b402840255021901c20185014900f2009b0044002f0000) else (if page < 18 then (0xad0548298111b40d404f82741320860427e83e41ec0e8fd06d82ec13a099d5e0fe030817c0a9ac0cba16004001840bc0580105550540130090028cbe05a02b65f02aeb032e95502200300148080023fe0fa07b03901a80bee406a027413409904b0213241700b005682a414dac0cba06e01d80dc05e02d014eb108f01580a803e010007c03a00ed6065d03e81e40c205e028007403374014209e01b807002f74013c09c04801840b805801f00eeb01500a5dc04d01d80dc05e02d014ea82ec14009f04ec001780b801f80877601680ad3a03e81ac076037017fa02c815a0a904a44009a030010007402200e8002c013a099cd04e8268133fe0fd05b82832f81972f8356e8035417609f00e7103280f807602f016803b8119742c008003e81840bc0500106b032e81c40a3ac0cba055d6065d032eb032e80175819741abc40bc03e01b80a404001f00c8047541780ac0500274120084ce058028012406002f0148023f41f20ec074032781839010007f03901c40c805e02800f805e011ba0090037014007c03701780a4040019d6065d0b80440100071037014005e02000e804401d0006102f012406002f00c8047570357570157570017241700b005482981492e03880dc05e02900fc0017c0ad054eec030817c0a9bb00fe05f02a65f0260123b015a0aa054d8010006102a8140041b809d04c8233a01cc0b605702b4153de0e405b02b815a0ab054d5408802100a00300168080032011aa802f0078013fc1f20e406f035016e036,0x1144111510bf1090105410150faf0f700f4b0f330ecd0e840e2e0de50d7f0d0c0c990c4d0bda0bb80b630b270aea0ac50a7b0a3f09e809b80989095a0942092a08eb0896082307f107cc07a70782075d06ee0698063605fa056004e0043903d603be03a6038e034502fb02cb029902670242021301c9019a015100fb008800560000) else (0x1b00a004c825011a08aba40a10480070030010cba0cc06401975803301900059d00f807803b01900a8035abc23c0e006a015007c02f00f806802dbb0aa811e02f00f804001f00c803b2e04d81740b805b02b814c08801f00e0058016bf00a604400b0051dac2f010103c81a00b0037ed610103f01f3c01c00cc06401c00c1fc0fc06d02ec16e09abb05b82c00436004001840bc05801000475784781c005401f00ec04001f00e803b5785c01f008003881b809a030014e101f00dc06001f00c8044011ac4aa812e037019007c03701800bc0092e03700dc06002f01500465c06e01f00c005e02a008e5d07801c00d4066cba0fe07e03c01c006001f00c2e803fc1a809d042007b9f01a80cd7e016202c01470232e81680ad920c705c02c015a0a9aa812e03901b80c803e01b80c005e02d00244009a030016808002200ed6211e02a00ec06e02000f803b6013a09904b5fa2e882c4058028e2c6b032eff83ac1c80d705d82dfc01c00900380147e81b80d603b01b80c005e00e8003f81f40dc05e01d80dc0357e04001fc0f205e01b80befc08003f81c40ae03e01bfc839c17c0b7059029bc817809203e01b807c032011ee06b83401940b8050026412808e9701fc07c03001780a801dd80ea05d02b815a0a9bf02000fe07102d80f8077aa0bc05002741193a03580ec06e01f00efd03881840bc04d01800bc0415a0a9047821358955023c08402a00f806e02000f80132f81a80cd9209f04e826410f7407f03e81c407602d00f806a000fe07901b80bc04001f00cff83ac17c0bb05902b7f41f20eb06e4001fe0fd072035017d97c00bb081a9fe0f907203781a80b79a005ed46af2aa04b80e406401f00ec06002f0025c0100079038812406002f,0x13dd13941348131612e4128d120d119a110010c1106810360fed0fa40f750f1e0e9e0e2b0dc90d490cf20c9b0c5c0bf60baa0b850b530b210ad80a4b09f4098e095f092008fb08b20876081407b1075a070306ba065805e80591054804f104b5046b040903da035a033502f90296023301ea01bb01710159014100f800e400570000)))) else (if page < 22 then (if page < 20 then (0xcba0f003780bfc01c007003501980c1cfc2020fe03f01f00f1974aa812e03700f806e03001780b401dac42c008003081600a0020cba16007802000e00610100066aa047810806101f00ec03e0190024780c203e017808003e01acba0e002f807f57974023c0e006a027813005401f00dc05e020d5e11e070015007602f010007c03bd00dda63409702b80dc06401f00ec060012002740376955025c06e03200f807603001780135819742e00fc07c02000e206e0186b032e83e416e0a90500274133780b7058028013f8d8bf212e06a02f817606e01f00d806002f00755507803540e17402c205001800b404001d008d4026012005801c009003401400600276a35785c01000710370140092030016e5c07b02580740368003f41f20e706b82ec16ff40bb05b826ae8035017609f04e823b781780bb04f8277b583b81a80be05d81f80f9dac1a80be05d82700fc07ccb80fa07b0210074036f804801e005e00f9d04c823c1090007f03b00c005e02600fca00ca03801800a4011c00cc06401940c1e00cc06401c00cbdac1dc0d405e02ec13a07e03e76b07f83b81c80de06a02f80f9fc0e006603200fc060cba17e07f02000dc05e01f00dc00b7e04001fc0d605e01f00eeaa83f81980c803f63406b82f81700b205702a004ffa0f907503629c06e02f012809200e004eb032e8440060029010006402200efc07003501980bc050027412808cd6065d03901a80cc05a02b6b103e81840ba0568003f41e80e606e02f2e8044013c09c0480134060020ba40dc04802300380180084001fe0e406a02eff41cc0b005682a8149980c805d82dc13a099d405d82dc14009d04cea02ec16e09d04cea02dc14009f0424001fe0e406a02dffc1fa0f907703ac1ae0d4ff07e83781776a012002f009003c009fe0e7072036c1a80bb05bfe83e41ce0d8db050027412808c,0x1534150214b9146d13ed1394132e12bb1264123211981125108b0ffe0f8b0f250ee90e4f0e1d0db70d3b0cbb0c7c0c250bf60baa0b6e0b150abc0a700a340a0509af0965092908ed0887082107d80765070e06cf0669063a05e30570050004a70468041e03b8035f032202d902900247020b01cf0192013c010d00c1006b003c0000) else (if page < 21 then (0xf906682ec1500a004e8264120084bf05d0054026012006101f00dc06001f008e5f2aa044010006102f00c004001d008803b2e97401f00e004001e40c205e01800a404001d008803b5819741000790308178098030014808002200eaa807102800f805e02d0150080032011cba16007002000c205501076a32e955010007102800c005a020008d5408f017807c02000f803801a009aa811e02f00ec06e02000f8012bf04780bc03e01d80dc04001f00880123c05701f00dc04001f008eb10b802000f207102800c005bc08d6065d0b002000f206101065d2bf04780c203e01d80dc04001f008dd004782100380189701c406e03001780a802397423c0e001f00bc04001f00d6b108f015007c03b010007c03200eaaa0d502601231b17e425c0d405d81b807c03001780a403e00efd06a032413e09d04c8213811ac0cba55404001840a003001000640237401fa09d0460220031ac0cba55408800c0040019008803b5885802020ff07002000a002000edd00ec06e01f00e80678103800be01fed465d31b17401fc0ae04f026007c0300100047b519742e008003881900a0030016eb006a8130091ac42c00ff07002ec10007101000765c07101f00c005e0260076af0b803e0100078038819009a030014d80100061026807c03bfa0f906aeb032e84001fe0fd05f5f02f01760b7055026b2e97402c00f807002781300800308140041da8d5e65d0b802000e206e028013006002dd6065d0b002000f2071030817804001de046af2aa04780a803e010007c03200e0024b807c030017808f9f04b807c03b01800bc01dabc2e00fe066032010007e03880c005bac42c00fd07c82000c20500105c010007d03881b809a030eac7032aa04b80c803e01d80c005e004d5e17e072038010007f03e81900c005401f6b109701980c803e01d80c005e011f00700144023abccba17e072038010007f03c81900c005401f00efd81760b705300db2e83c01c007002f807f2e8330190005b801e40e206b02680c35785801fc08003081700a0020d860fe078038013c07002fff03c00de02faaa0e006603200c1ac0cba17004001e40e202f016e5f0b802000fa07103200c32e955025c0e003701900c003e01800bc05a00eb003f41f208003081780a0020,0x19c0195018c31836178216e81668160f158f151c14b6143613df137913131293125411fd1197112410f2105810020f750f290eb60e430dfa0dc80d2e0cbb0c890c160bbf0b3f0af50ad30a870a3e09b1092408a4081707da07810701069b064405c4053704c4049503ee03b20366033402ea0284022b01fc01bd015700fe00640000) else (0x10007103701840bc05002480c005202000cf403811974aa80e003701900bc05001d80c005e02000f8013e41e00de06482b815a0a904e8238108031cbe17e04001fc07602fed60ff07e83e41c80de06a032415bf20ee072037819a0bc05802b415208e0427f83f41f20e406a02a413bac4cbe5d004f021010007103701840bc054018008002200e002756381997c2e008003881900a0030014eb132f81e40e20640308150060020eac7030b8039010007d03c81c40a0030d6216008f02000c205001d80dc04001f008eb107c02000e206101f00ec05e02000f807758997c0fe07d03880ec070037017e5f07c03c01dc0e406f03401780b705802b41520980480238109dc0e406f03401920b705802b415208e04277039c1bc0d006482f01600ad0548238109ac4cbe5d006a027007c030010007c023c0c1c808003f81c80e206402f014005e01f008d5409401a006002f014805c014004cbe17c0bc02000fa07903880ec03bac4cbe17004001e40e206e0186b12e803f01c008002800c005a02000e804758974013009003f81c40c2030016eb10b801e40e206101800b7fc1fa0f907703781a80a904eeb132e85801aa08003081780a002000ceb132f85801a8080030815004001dd6265f0b8039010007103200c005b55022005001800b4040019008dd02aa044013c09804802100a0030016c001fc0e206c035817807c03b01800b6aa05840c205e02800f806e030010007c022004cba0fe04001b80bc03e01c00dc06002901300172f955025e0840370178060020008803b5899742220e004000f806e01f008db01d807c03801b80c005e026011f5638184b80c803e01b80bc052011d6065d2aa05841c006101f00c004001f008eb032e81f40f203001000740320110076b032e95500dc03e01b80c005e0290100047811ac0cba0e003e81e403a019cba55408f038007c037017808003e01d0026b032e9740aa811004f02701200300100074023ac4cba55408f03800ac03e01b80bc04001f00eeb108f0150076037010007c023f00e006a03341760a90500274132084d620d7030817403bac41f00e4070035017c081eac7032aa01900c205001d80c005e02000f804401c004d6216007c02000fa061028008358997caa80f804202000f206102a014007c037010007c009ac4cbe16004001f40c205e0280082aa02100fe06e02f014005e02d010007c0320110026b132f85f02f011807f83901a80be04001f40f206101000672f95502200300100074023c08d6065d2aa02000c203e01b80c004001f008e5d2e805841c009e01f00c005e020008eb032e82000fa0790308140098030014808002200ed6065d0b003f01c00800308178040019e0465d2bf01b80bc03e01800bc05202000f8047811974aa806e02f00f806002f014808003e011d6065d2aa044005e02d0100047811974aa808003c81b80c2030014808002200e,0x20d9204f1f8e1f041eb81e451dbb1d651c971c171ba41b241a971a0a199718c9183f17b51735169b162815b5154f14c2144f13f61393131312a0122d11c7114710ca10300f960f160ea30e330dc00d330cb30c260bc00b330a9909ff0999091c08dd088407d0076a06a90636058f04ce047503db035b02b40234019a0100009a0000))) else (if page < 24 then (if page < 23 then (0x1fa0f9072035016e0a904e8212fc0fd07c83901a80b7056827410807f038817807dac0cba0fd07c83c017e0bb05002741210007c83d01ae0c9054fe83e41c80d405d82b413a084cbe5540b881b80bc030010004401dfa0f906a02741339701a80ae050027413208401f8072e00fc07002000e206e030014006002d008dc01f00e004001c40dc06002800c005a0118801400600110070017761b0c1fa09d04c80ec03e01bfd07c03901c00d405d82a413a099ed66b032e84001fa0f906a02fc15c0a904cfe03e41c80e006a02b415009d04c8242fc03f01f20e4070035016009d04c821010007102800f806002f01676b35819741fe0fd07c83b81bc0d405f82b41337007002000f207103701980c005001800b72e035015c09e04e826407e01ff807002f816e0ad0500274133dacafc55407e03e014009904a02000e205001800bc05201100265e2fc83fc1a809d04c80fc05e01fed60ff072035017c07ced617007f03e00e206e02800c0053fc0e005d018007e02f00fff03801aa09e03000fc05ffc0d504f026007e02f00c7f02d813c09801f80bc031aa0bb05b8293f813c09001f80dc05e010fe05d027812003f01780425c0d405d82e016e06e01f00c005e011d5e17007e02000e206e033014006002dcba55407f02000dc03e01b80c005e029013003f2f95501e00e404001b807c03001780b7f813c09801f80dc05e0188003f41d60b005682a41380900427f035014009f04c01f8074018aa8071037014007c03b01800bc03e01d008df804402000e206e02800f806002f01600a001dfe0bc05c02c0141fa0f905f02e0161ac0cba55408800c004001d008803bab1c0caa806e032014007c03001780a404001d0088013fc1fa0b80580282aa02e80dc05001f00ec06e02f014807402355017407101f00ec06e02f0148074023a80bb05b02c015c0ad054826410c084bf055408802e016c0b002800c005e02c01000740235502e207101f00bc04001d008ff83e41c80d406682c015a0a90426b12fd95502000ff01800bc04001ffd054827c13a0990427f83901920bb05b82b4152088c6855405701c407c03b0168080032011f906f03241520a004f8264109c407c03b01780b404001d008803b5019a0a9050027c13a09904265d0b803e0100071032014009203001780b7501920ad054828013c09d04c8213811974aa806e02c01500a004901f00c0052024010007c032004e046af2aa04dc0f203e01b808003e01900270232e955022206e02f014007c02000f804401dfe0eb05f02ec16e0ad,0x1ced1c8a1be51b651b1b1ab81a451a091996190b1880183617d0176016d31656157b14e1145613f0138d12bf124c1200118d113710e1108b103510060fb00f5a0edc0e5c0dc20d420cec0c7b0c180b8b0af10ab50a790a060952091608890809078c06e5067f060f059c055304f00470040d039e033b02ae023e017000e300490000) else (0x6b10b002000fe07d0308140040019ed60f9072035019208e03e6b104001fc0e203e014807c0320110076b12e9033019009e04802000fe071037018407c0190087102c00a403e01900b004401dac410007903881b80c203e01d80a403e011cb813607f83f41dc0de05f0278070019eac70332f83fc1c80be04001f40f207103080c0053ac0cba0fc07c0380102071cb80dc06c0070031ac4aa80d405d02d813805e01f00e806c030010007c023fc0e002f807f8818407c03b016808003e01d008ce826410006102f014007c030010007c023ac4ba4554070035013c09c04802000bc05402800f803e0100070013ab1c0cd5e0e407002d810007f032015c07c03701900675819742c00e004f02000c205e0280078032011e0465d2aa038010005401f008003e01900270308881fc0e206101f00ec06e030d6216007c038010006102f014003a011d6065d07e83301580a904e8264120084d6255407002000c205001f00ec04001f00eeb032e85c02c00e004001c40dc05001800b404001f008eb10b0038010006102f014004001dcbc5f905d02d803e01d00cf6a36195501e007001d80dc06002000f8064023c08cba5d02aa04e826c11805b027813009003c81ac0c203e01d80dc04001f00cf6b3811abcba055407f83b81c80d405f027813009003081500a0037010007c033dace587173811974aa80ff07703901c00d405b82100c201f00c8044009c08d5e16003e81e40c2050010007ff41f20b005076b35819741fe0be030817805a02901068832e84a01c00d4064028013209403c80c0052024fd06a032416e0ac05002741320900426b02aa044015005001800b4040011d5e16007f83c01c80d405f01e40e0061028008003ff80f807802d810207003080daaa04041e00ae04201c40c002fbf00e406a0280050010fe07c038015809e04001c40c003001780b32e04b81a80b705601b807c03001780472e15501740b605702b015003001780472f95501e008003700f806002f016df010007d03c81c40b802daa810107802b815a08403055407803801600ad054827812008404001fc0fa07003000bc01de00e006882c015a0a90486af2aa04781c007f030015005e02000f80135017c0bb05b82c015a0a904278038014009f04202000fe07d03801b80c0030017806401de00e0050027c10808003f81f40e006e03000bc052011aa817105682a40dc05001800bc032011f007002b81500a004f82100fe079038018005e011b803f81f00e005402000e206e030014006002f008dc015a0a904c024010808003881b80a0030ba011107002000fe06e030017806002f014807c032011aa817105682a40dc05001800bc040019008ff82b41520a0e806f03401920b605802b815a0a90427c03c01bc0d406803201600ad0548260120084d6065d2aa03f80dc03e01800bc04001f00c8046aa01800317e015809001880bff817409e04c00fc05e018,0x211720a4204b1fcb1f171eb51e281da81d011ca81c691bb51b861b171a8d19b218fe186417d7176416e4166415d7152314b0145713bd12bb11b910d1105e102f0faf0f080e8b0e180d710d0e0ca80c5c0bd20b520ad20a5f0a0809af08e1088b07fe079b06dd062c05ac0508046303d803240297026801eb015400ba009500560000)) else (if page < 25 then (0xaa817105f02ec1700b7043021010007f037017809203a01b004401c004dda0fe07203801a80c904702040e36008003f41f20f007203341900ad03081780a0020d5c16004001a40c205e02800c004001d008803bb517e022008003881b80c203e01800bc04001d008de027e11804001e40c205a02b0150040019ba011107f03e010007e03881840bc05002600c005e02000f803b5819741c807f03881b80c203e0178080038011b803901380980480210100071037014006001c0085fa2e884b8162072037019007c03701800bc02401100270232e838010007103700bc04001d008eb032e858410007103700bc04001d008e3507f03c01c80e006a027c12008404001c40c00300086b032e97441e00e407003781a809c04c0240108071018dd82dc1600a0cba17007f03c01a80be05d82dc12008404001f80e205001800431b17441c80d405d82d815c09c04c824010807101880b2aa02b415209904200dc05e0270026340800280120031017e5d0b003c010007003081780a0020c685f807c03c01c00de06a032013009004200c75819741f20f007203781a00b005682a41300900425540b0817807602f00f8074023e00e00380180031e002eed610007203801a809d04702100f80788003f41f20e4070035013a08e0426b107f0380102071cba5d00b003f41c009e04c02000c205e02800835797401e00e004c8180061ae0be05d82e016e0a6dda0fe07e0380102071e7e0fe07e02040e2061e004c01800317e8ba20f807803b81c80e006f03501600980480210058028ed60ff07203501a00b005702b415209c04802100f97e8ba20ff05000b0051ac42f817808f02000fa07903881840bc05402800ec04001f0077c83c01c80e006a02c415c0a804e8264121ac0cba5f82aa04402000300100047581974bf00f807802e010007d03081780a0030010007c03a011d6065d2e80380132080030814007c03b018008003e011d1065d07e83e410007103701840bc05001800a4041ac0cba0fc07c83c01bc0d005802b815a0a904c02401099741c0080038818005202000c804401d7e0aa816105482000fa0710370140060020008eb132f81e40e20610180083811ac0cba5d02aa027012008003081780a0030fd072035016e0b005682a4132084bf055507803301900a804f0260120071cb810007f83b81bc0ba05b027813809804800fb58974c2e00e4054826012008404001c40dc050018555070026004201f008e5d2e904781c80d404c82100bc03e01d80dc04001f00e0044009da8e7e6b032e83f81f20f007002000e206e014807c023d00d6065d0b803f81e008003f01c40dc05001800a7b51748aaa09e00f6b032e85c010007d03881b8060029008e5c06a027413203a01b5d22aa83f81f00b604802000dc06102f00f807603200876b07f03e00e205e02800f806e030014eed07f03e01c0081038eb107f03c01c008003880f8052019008803bf81e00d5054027c102071,0x2180209820251f801ee61e3f1db41ce61c4c1ba71af31a7319f3193f188b185c178e16da1667161b15a8150e1467140113c513b0133012bf128011e6118d114410f810ac107d0fbc0f150ec90dfb0d710cfe0c300b7c0ad50a2109a1090708ae081407a40724068a05e3059704c90415036e032f02af026301af012f00e300560000) else (0xaa80be05d82c80fe07d03881b80a003001780b40220060027f03901c00d406482a413c09d04c024010807f03881b80c202f008f203801a80b604f02600fe071037018407c02f014007c023c80e006a02dc1580a904f027413008403f81c40dc06101f00bc03e011e406482dc15a0a904e82131b17e41fc0e406a032417c0bb05b82b815209e04e826010803a01b7f03c01c80e006a02a013c09004201fc0c3c00d405d82dc0fe071037018407c02f00f8046fd03f81c00cc054027813008403f81c40c201e008803bf81e00e4070035013c09904802100fe061fe07803901c00d406682f815009d04c8242e8027813a09904802000c205e02800f8060011cbc0fe07803801a80c905b82a013c09d04c824010808003081780a0030008ff03c01c80e006a027812008403f81840219a0c805d02c015c0ad05482741300900425d107f03901c00d405d82dc1600a9042020007c02cfe07803901c00d404f026412008403880c4021e00e006402a013a09904801c40620108083c01c80e006a032417e0a804e826412008401600a00217e8ba20cd05e02a413009004202000fe071037014007c03001780b001dabc1f808003f81c40bc05001f00ec06002f016803b5783e00fe071037018407c03b01800bc05a02000c803b1b17e41fc0e407003501760b7054827410808003f81b80c205001f00c005e02000c803b2f82000fe07103701780a003e01800bc01dc00d406682ec15209d04c8213c01c00d4066832015009d04c824010807f03881b80c203e01b80c002000ecba0f806682b414009d04a01fc0e206e030816007c030017803bf81a809e04e826412003f01780432013c090017804001ffa0e406a02ec16e0a904e82133013c090017804001f740a804801fc0e206e03080f806e030017804001dfc0f007203801a809004201c00c30007e83e41a80c905b82772e15502000d404f027413209003701840bc050017807c022004e0465c06a02dc15009804801b80c205e02800f806002f010007c0238d8ba20b605602a00fe072037019009202f00900380098d8ba20b605401d80dc03e01b80c806002f0075f807803901bc0d406402d815a0980480238108028aa811003701780a003e01800bc04001f008e34072032416e09d048021006202f008f802781300700308084023974aa80f0070035010007003701840bc05001f008003ffc0f0072038013809004265d0b80354100071037018406002fdd85d02aa82000fe07101f00ec06e02f008e5d09782000fe07103080f807603701876b07c83901a808e04202000fe071030817009a03b017d5505d0240074010cbe10104001fc0e206e02800ec06002fc6a0ba04802000fe07103701780a003e01d00c005e01000775638182000fe07103701900bc05001f00c005e00e,0x1fb81ef71e1f1d611c7c1c261b4b1ac11a2a197618ec186217c816d3164915bf1518148114041345125d11b611020fe60f590ef60e040d360cc60c7d0c1a0bd10b2d0abd0a66099808bd0809076f06c8063b05bb056504b1045b03e8035b02db022701e8016800a70000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1652 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<5256 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank) i else 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004804000000000000a0024000000100000001a00000020050
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<5257 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<5257 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<5257 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<5257 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<5257 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<5257 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<5257 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<5257 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<5257 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<5257 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<5257 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<5257 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<5257 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<5257 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<5257 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<5257 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<5257 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<5257 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<5257 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<5257 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<5257 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<5257 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<5257 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<5257 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<5257 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 52, refAt (1600+i.val)<5257 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1652) : refAt i<5257 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<5257, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1652) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<5257, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1652
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x95700c9c28fc03270bdb00c9c210c032707f100c9c1fbc0327004b00c9c1a04032709d904314056e189e015b85058056e0f46015b808b8056e0faa015b80358056e0f4a015b865c8056e068a015b82138056e0702015b81a18056e0856015b8601831c2020f08030083c045c020f07a30083c05e4020f053f0083c0e9c020f033b0083c0cfc020f03430083c0d1c020f034b0083c041c02b7006900adc17ec02b701e300adc069c02b701dd00adc076402b7034500adc184402b7084300adc1ed402b702e300adc0d2402b70af900adc0d3402b7010d00adc0e7c02b70be103274041e022e010783d18041e1952010780838056e068a015b821a8056e0692015b84628056e1216015b857c8056e069a015b84418056e021e015b81cf8056e08fe015b857781d9a020f0ca90083c14fc020f033b0083c0cfc020f03430083c05fc020f07d50083c045c020f07a30083c05e4020f03410083c11cc020f033d0083c0df4020f0b3d0083c321c020f061f0083c1904020f08650083c301c020f0c890083c029417f900ed8648803b6044a00ed841f803b602fa00ed83c5803b6131e00ed83e3803b60ffa00ed84e6803b6107200ed83ea803b6194e00ed808b803b60f4600ed8627803b6141600ed818a803b601da010780b98041e0eaa0107858b8041e161a010782478041e0f66010780c58041e02fe010784188041e104e010783a58041e02ca010780c38041e0792010781f88041e1196010780868041e01b60107805a8041e02f6010781c78041e0f82010781f38041e10fa010784048041e100e010785158041e061a010781858041e0906010781c48041e13ca06e48076c324401db03150076c1e5401db02250076c1e2c01db098f0076c1f1c01db07fd0076c273401db06170076c20fc01db017d0076c20e401db07d50076c329c01db01170076c1e8c01db0c4f0076c282c01db01790076c041c01db07b30076c124c01db01810076c1d2401db01870076c18d401db01610076c08ac01db07a50076c01ac01db026b0076c03b402b7034300adc10a402b7033f00adc13f402b7042b00adc137402b704b500adc189402b7087100adc1fb40bb900ed808b803b6189e00ed83ea803b600d600ed83d1803b60f4a00ed8258803b6062a00ed83ca803b60f8e00ed8505803b602f200ed81a3803b6196600ed81a5803b6078a00ed846d803b6119600ed818d803b6079200ed80c9803b602b600ed8445803b602c600ed81f5803b6020600ed8066803b601da027981c7809e607ce0279843e809e60cfa027982de8111a04d70c4f0135c1e8c04d701170135c1f5404d70cb90135c0d1404d703150135c1e5404d706170135c1f1c04d701790135c109c04d703810135c0d0c04d7037b0135c10ac04d703470135c32cc04d7034b0135c0f1404d708db0135c10b404d708cb0135c0c6c04d705b70135c32fc04d7015b0135c058c1115026181a28098606820261803580986022e0261819d8098606fa0261819f8098607020261842e8098606860261864580dea045707d50115c045c04570c4f0115c0e9c04570cc50115c32d4045709c50115c128c045700e10115c0444045706e10115c195403b5010786488041e062a010783ca8041e044a010783c58041e131e010783e38041e0ffa010784e68041e0c2e0107841f8041e02fa0107841c8041e0faa010786538041e022e010783d18041e189e010785058041e02f2010784018041e0e660107852a8041e122e010784d28041e078a0107846d8041e091e0107847e8041e02c6010784658041e0636010780c58041e0312010781e48041e02a6010784098041e02c2010782bd8041e020e022b83d2808ae00d6022b8258808ae07d6022b8081808ae00b6022b8055808ae019a022b81c7808ae0f82022b81f3808ae07e2022b843e808ae0606022b8282808ae0b7a09a28083c313c020f01790083c0894020f07fd0083c20e4020f0c910083c1e2c020f07330083c263c020f0a550083c0c54020f07c70083c200c020f09a50083c058c020f09cd0083c0f14020f08cb0083c0f24020f06170083c1e54020f08db0083c0c6c020f01530083c204c020f01610083c15ec020f03470083c0d2c020f083f0083c05f4020f07d50083c329c020f01170083c1e8c020f0a0b0083c14fc020f03a70083c041c045700690115c01941985010780bc8041e020e022b81a2808ae190a04348083c0d04020f06830083c0dfc020f01070115c034c04570489059f408960faa0225865380896022e022583d1808961922022583e380896189e0225850580896199a022583d28089600d60225866a8089619b6022580b98089619ca022583d980896044a022b865c808ae068a022b81a0808ae067a022b81158098619c60261829780986098e0261819d8098619820261801b8098611460261819f809860702026182b9809860686026184428098600b609f88115c1e8c045701170115c1f540457006b0115c1e9404570ce50115c089404570cb90115c0d14045703410115c0cf4045707b30115c1f1c0457022b0130c14bc04c304c70130c0cec04c30cc10130c00dc04c308a30130c32ec04c305730130c09ac04c30045053a408ae0f66022b80bc808ae19b2022b8670808ae0ef60cca8112c01ac044b07d50112c045c044b00890112c022c044b02250115c2d24045708a30130408960116022582978089606760225819f80896068602258042808960f66022580c08089600d6022583ea80896022e022583d180896044a022b801b808ae1146022b8219808ae04d6022b82b9808ae10ca022b81a2808ae195a022b81a0808ae04f2022b85ff808ae0156022b806d808ae158a022b85c980dfa044b008b0112c0214044b00890112c05f4044b07870112c05cc044b006b0112c1e94044b07d50112c045c044b07a30112c131c044b02250115c2e04045704c90115c0cf4045707bf0115c32b4045703190115c0d040457022b0383c0d140e0f070703fdc2dd40ff70c7f03fdc25940ff7015f03fdc339c0ff5) (ReplayFast.packedGroup 3 0x19381a18064e0faa0193808b8064e0f46019380bc8064e0682019382398064e067a019381be8064e09960193859e8064e05e6019386438064e0c3e0193855e8064e1916019382428064e116e019384328064e14560193838f8064e0136019384568189a020f00ed0083c3244020f02250083c20fc020f017d0083c1e2c020f098f0083c1f1c020f07fd0083c2734020f08390083c1f54020f0ca70083c045c020f07a30083c05ac020f0c4f0083c282c020f017f0083c041c032707a500c9c01ac032704b100c9c32e40327026100c9c1cc40327053900c9c056c032708a700c9c10ac0327033f00c9c0d0c0327037b00c9c31c403270c8b00c9c0e7c0327047b00c9c18ac03270ad100c9c28740327))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1dd81a48077615f201dd81a680776022201dd81cf8077615ca01dd820a80776089201dd8417831320327011700c9c1e8c03270ca900c9c064c03bb034500eec10d403bb034900eec231403bb090b00eec2be403bb034d00eec220c03bb010f00eec0e7c03bb047f00eec2bbc0ecd019386548064e0fbe019383f08064e0a7e0193819d8064e067e) (ReplayFast.packedGroup 1 0x19383d98064e03020193808b8064e02f20193829f8064e074e019380c98076e00d201db82fd8076e034e01db80ec8076e03b601dd81a28077605de))))
def a0 : List (Nat × Nat) := [(118,0x1fc0f007203801a809904802100fe061), (131,0x3f81e00e407003501920a804802100fe061), (173,0x3f81e00e407002d815007f038818407c0360100070032011), (201,0x7f03901c00d406402e816c0a804e826012008e04201fc0e206e03080f805e010), (274,0x1fc0f007203801a809e04802100fe061), (304,0x1978ba20ba05b02a00fe07103080f805e011)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x10781a68041e0692010781a28041e06820107819e8041e194e010786278041e02f20107829f8041e099a010781028041e1686010785a28041e1962010782c08041e0676010785f48041e0106010781d38041e035e0107819f8041e19ba010781a18041e0bf6010781a38041e123e010781a58041e0432010781c58041e020e010b80cf8042e194a0c048083c14fc020f033b0083c0cfc020f03430083c0d1c020f034b0083c0d54020f04490083c1e8c020f04f70083c036c18c100ed8653803b60f4600ed8648803b60f8e00ed80b5803b6189e00ed8505803b602f200ed808b803b60faa00ed8112803b60ffa00ed83c5803b6107e00ed841c803b6139a00ed84c7803b602fa00ed80768041e020e010b8085804360f66010d810f804360222010d83d28043600d6010d80868056e02b601e382588078e197201e381a28078e068201e380ee8078e085a01e381bf8078e067e01e383988078e068601e386388078e191601e381cf8078e0c5601e384ab8078e147e01e385ed8078e10c601e3841d8078e0096047080eec01ac03bb07a500eec20a403bb004500eec22fc03bb00c300eec255c03bb010900eec0e3c03bb092500eec24c403bb04a300eec234c03bb03a100eec183c0353082f0626404460f66011183c38044602e60111808b804460a7e011181d38044617660111819f8044603ba011180bd8044600ca011183bb8044603ce011180f48044606fe011180d48044606820111817780446068a011181a48044615f2011181a680446022201e381cf8078e15ca01e3820a8078e105e044880eec0d0c03bb053f00eec1f5403bb011700eec1e8c03bb01dd00f1c322c03c70a2b00f1c078c03e307e100f8c1f7c03e301f10115c07a4045707730115c1efc1105021f83bd8332a03e3004500f8c0be403e304ef00f8c030c03e301f1010fc0e7c043f047b010fc11fc043f051f010fc120c043f038d010fc126c043f07eb025c407c6116e01f1845a8189a018700c305604078e197201e384948078e068a01e380228078e06820cc080eec320c03bb01f100eec321c03bb07bf04414042e020e010b80b98042e01da010b86488042e044a010b841f8042e02fa010b83c58042e131e010b83e38042e0ffa010b84e68042e1072010b86538042e022e010b83d18042e02d6010b86278042e1416010b80bc8042e021601dd83d28077600d601dd80868077602b601dd80ee8078e068601e3819f8078e067601e383988078e0a7201e380f18087e085a021f84a68087e1662021f85d18087e0f120b8a80f1c01ac03c707a500f1c200c03c707d500f1c045c03c707a300f1c20a403c706db00f1c22fc03c7042f00f1c1bd403c70bfd065e40776189e01dd83d180776022e01dd83ea8077600d601dd83d280776197201dd81a280776068201dd86458077612ae01dd851f80776009601dd80228077602e201dd801e8077603b601dd83988077618e201dd8315807760dd201dd83f880e5a03b7078700edc05cc03b7093f00edc239c06fd015b83d18056e022e015b83ea8056e00d6015b83d28056e1972015b82148056e06f6015b819f8056e0676015b83988056e0a72015b86388056e073e015b828f8056e0c56015b85688056e1152015b82168056e171e05fc8086c1e8c021b01170086c1f54021b006b0086c1e94021b0cb90086c0d14021b04270086c0e04021b03430086c0cec021b07310086c14e4021b0c710086c0e7c021b051f0086c18ac021b0ad10086c22a4021b042d0086c2e3c0bf9010b80bf8042e020e010b83c38042e02e6010b80768042e1922010b81128042e107e010b80be8042e0f16010b84c78042e0f8e010b83fe8042e139a010b841c8042e0faa010b86538042e022e010b83d18042e189e010b85058042e02f2010b829f8042e074e010b85d98042e067e010b81a18042e068e010b81a58042e0216010d80bd8043600ca010d83bb8043602b6010d8171804360326010d81a080436068a010d81a480436118a010d8477804361122010d857c80436069a010d80868076e073e01db82248076e03b601dd80d48077615f601dd84738077602e2062480edc11fc03b7039f00edc2f840c9d019380bd8064e0f0e019380b98064e1922019386278064e02f2019381bf8064e062e0193857d8064e11ce019381e48064e1876019381918064e110e099680adc05ec02b7053f00adc1e1c02b7017300adc324402b70c4f00adc05e402b7043500adc079c02b7034100adc0c5c02b70afb00adc239c02b703c900adc30ec02b7032300adc221c132d010b81a18042e074e010b84018042e022e010b83d18042e02b6010b80c98042e021601db81a08076e068a01db81a48076e121601db857c8076e069a01db84418076e021e01db860c8187a021703a70085c045c02170c8b0085c28ac021702e30085c14fc021707d50085c1e8c0217033d0085c132c021702ef0085c14a4021701db0085c1fc4021708b50085c26cc0217039f0085c11fc0217010b00eec043c03bb05bb00eec2e4c03bb06ed01bf4076e074e01db81718076e0faa01db84418076e130e01db83208076e181201db816c8076e126a0bfc80c9c07cc03270c8700c9c24141105015b81a18056e0a7e015b83c38056e02e6015b83ea8056e022e015b83d18056e1972015b86418056e068a015b86458056e0682015b84948056e147e015b80228056e02e2015b81bf8056e127e08e68083c03b4020f0c910083c0894020f083f0083c05f4020f078b0083c263c020f07c70083c1ff4020f09cd0083c20e4020f07d50083c329c020f01170083c1e8c020f016b0083c313c020f0a0b0083c041c02b707b300adc060402b7019300adc1e9402b7006b00adc12c402b70cb900adc098402b7073100adc14e402b708a300adc056c03b708a700edc0a4c03b7021f00edc10ac03b708f300edc0cfc03b7034300edc31c403b70c8b00edc0e7c03b70ad100edc287403b7095700edc28fc03b70bdb00edc1fc403b707ef00edc012c03b7068100edc276410c5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x15b81a18056e067e015b819d8056e0cf6015b82158056e0a5e015b829c8056e094e015b85f48056e0156015b80668056e07e6015b81978056e1012015b84038056e0a2e015b80c38056e0fba015b80c78056e057a015b82178056e106a015b843f80afa0223006b0088c1e940223039f0088c1e8c022303470088c2194022308b90088c0d2c022308550088c0ccc0223077d0088c1f6c022308090088c036c141d010d801b804360066022c8085c3244021707c70085c313c021701790085c1e54021703150085c1f44021707750085c1e5c021703c50085c30cc021704590085c0f24021705670085c23e40d11010784018041e1922010780be8041e107e010780768041e06aa010782248041e073e) (ReplayFast.packedGroup 2 0x286067e00a18215802860f4600a18484802860c1a00a181b480286135a00a180508032e09da00cb806580fb203c70c4f00f1c05e403c705a700f1c134c03c707c500f1c2ddc03c703c505964056e021a015b80358056e0f4a015b81aa8056e0892015b83d18056e0222))))
def a1 : List (Nat × Nat) := [(80,0x6ec31a05301b40d405f02e01640ae05402040e206102681280600200088038018008), (97,0x8003f81c40d605e01f00ec06002d), (118,0xfe07803901c00d404802100fe061), (131,0x3f81e00e40700350192090042018407e010), (133,0x7f03c01c80e006a032417c0bb0540264120084), (134,0x3f813c09803f0184042011), (136,0x1c08cba0fe04001c40dc06102400bc040011), (173,0x3f81c00cc054027813009004001f80e206e030812005e011), (201,0xbf45d108083f81e00e407003781a80c905b02a4130090047021006202c), (212,0x76b07203801a809d04702100f8078), (237,0xbf45d106482a414c02c), (238,0x1c80e006a027411c08404001fc0e206e033017807c03b01b80bc05a011), (241,0xe7e0fe07803901a80be05d82a013a09004201f80f8078), (271,0x19a0c805d02b815a0a904e8260120084)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x449000bc0e7c002f0ca7000bc1f1c002f0c4f000bc05e4002f01e9000bc1e1c002f0cb7000bc07c4002f019f000bc046c002f011d000bc2044002f08d5000bc0894002f014d000bc0d44002f045b000bc1aa4002f06a7000bc24f4002f038b000bc0e64002f0343000bc2274002f0871000bc21ac002f0003000bc026c002f033f000bc1c5c002f001700aac0cec02ab042700aac0f2c02ab052f00aac0c640e9d014d808e80536033e014d83e380536187e014d82d3805360286014d8202805360652014d84878053602aa014d84cf805360c0e014d830680536029a08fa8112c05f4044b083f0112c2d14044b02190112c085c044b0b7f01d3407c6192201f18004807c60f6601f180f4807c6196e01f180c0807c602fa01f1841f807c601da01f181aa807c6089201f18653807c60f4601f18627807c6141601f180bc807c603e20225803580896021a02258112808ae0686022b819f808ae0e2e022b8213808ae0676022b8656808ae0a5e022b829c808ae17d2022b8451808ae0b2e022b8438808ae0572022b8612821fa044b010d0112c01ac044b01810112c05f4044b03550112c1124044b039f0112c1e8c044b03470112c2194044b08b90112c0d2c044b08f70112c228c044b06d50112c2d24044b05350112c2ce4044b023d0112c0c64044b0a710112c1404044b0823011a407c602fa01f181aa807c6089201f181cf807c6069a01f181a4807c6068a01f181a0807c6067a01f183d1807c6189e01f1829f807c6099a01f18100807c6168a01f182c0807c6035e01f1819d807c617d201f181d3807c6067e01f18407807c6068601f1806d807c618c201f180bd807c600ca01f185cf807ba03d3000900f4c1ecc03d3018100f4c324403d3017d00f4c20fc03d300ed00f4c0d5403d3044900f4c0e7c03d30ca700f4c1e8c03d30c4f00f4c05e403d30cd300f4c004c03d3011b00f4c047403d301e300f4c0d4403d3045b00f4c1aa403d306a700f4c24f403d3038b00f4c0cdc03d3039900f4c0d0c03d3089d00f4c21c403d3046f00f4c00dc03d3033f00f4c1cbc03d3088300f4c026c03d3042b00f4c02fc0dcd001381aa8004e0892001383d18004e189e001385058004e02f200138009807a60f4a01e98035807a6021a01e98083807a6068601e9819f807a6067601e9833d807a6085601e98297807a60a7201e98253807a617d201e9857f807a6015601e98639807a610e201e98500807a610fe02b88083c0434020f0c4f0083c01ac020f03550083c1124020f039f0083c282c020f03470083c2194020f08b90083c24f4020f034b0083c23dc020f03510083c228c020f06d50083c08b4020f02310083c304c0479001381aa8004e0892001381cf8004e069a001381a48004e068a001381a08004e067a001383d18004e0a7e001382668004e0402001382c08004e03ca001380d78004e0bf6001385f482bfa00130c910004c05f40013083f0004c03b4001303550004c11240013039f0004c0d34001303490004c329c00130c4f0004c282c0013017f0004c041c0013006b0004c0024002700cb0009c02340027013d0009c0d1c002708650009c22e40027093d0009c0d2c002708f70009c0d440027001300f4c337c03d301e900f8c044403e3091f00f8c067c03e3011d0085407a60f3e01e980be807a6107e01e981aa807a6089201e981cf807a60f8e01e980b6807a611aa01e98086807a6177a01e984f180f22002703550009c11240027039f0009c313c0027017d0009c20fc0027013d0009c24f4002703510009c0d1c0027034b0009c22e4002708f70009c05fc002708650009c0d34002703490009c032c0027008d0009c01ac002708030009c282c0027001300f4c043403d3015b00f4c247c03d3019f00f4c04740215013d81a1804f60852013d819f804f60106013d819d814ba021705a70085c329409a500cb80bc8032e0e2e00cb804080dea011b02690046c020c054d001380bf8004e02fa0013841f8004e06aa001382248004e0f8e001380b58004e189e001385058004e02f2001383ca8004e0fa2001383ba8004e0f2e001385b88004e078a001380cf8004e02220013838a8004e0066001381348004e010202748004c313c00130ca70004c041c0013006b0004c1e940013017f0004c32440013017d0004c20fc001300ed0004c0d54001304490004c0e7c001307c70004c282c001301790004c206c001300090009c004c011b010d0046c02340197019f0065c046c0197011d0065c225c019700a10065c0d440197045b0065c1aa4019706a70065c24f40197038b0065c0e64019703430065c22740197089f0065c21c40197086b0065c0cfc019707170065c2254019700270065c01540197033b0065c10b4019704270065c14bc019700c90065c003c019703190065c1d3c019703b70065c0f8c019701750065c05a4027900a182d38028609a600a1819480286083e00a185bc81832011b017d0046c20fc011b010d0046c01ac011b07a50046c200c011b017f0046c0d54011b04490046c1e8c011b01790046c0444011b03430046c0cfc011b07170046c0cec011b04270046c14e4011b0cdf0046c32b4011b042d0046c1b6c011b042f0046c14c4011b02bf0046c309410fd001383c38004e0f8e0013818a8004e0fa2001383928004e0d0a001383cb8004e11f203c88004c206c00130c4f0004c329c001301070004c01ac001307a50004c200c0013017f0004c32440013017d0004c20fc001300ed0004c0d54001304490004c0e7c001307c70004c282c001301790004c042c0013010d0004c056c0013019f0004c046c0013011d0004c078c001303510004c116c001306a90004c1a9c0013093d0004c0e2c001303990004c0d0c0013089d0004c21c40013086b0004c0cfc001307170004c02340013033b0004c19ec0013042b0004c109c0013052f0004c1e7c001303190004c1e64001303c50004c192c0013035d0004c0024002707f70009c0284002701890009c234c002700130065c025c17ed) (ReplayFast.packedGroup 3 0x1783d98005e03020017800b8026e1686009b80658026e027a009b80358026e011a009b81a38026e10ca009b845c8026e127a009b83cf8026e0696009b847b8026e06a2009b81c58026e0136010780838055617020155845180556187e015585bf83012020f079f0083c1f1c020f07d10083c1354020f09e30083c1e5c020f05670083c0f24020f01250083c050c1115009b81a38026e0696009b81c58026e06aa009b82248026e073e009b849e8026e06a2009b80c08026e0f8e009b86278026e02f2009b86698026e020e009b80cf8026e187e009b86028026e0f32009b80a18026e0652009b81e780f12002f0009000bc1ecc002f0181000bc3244002f017d000bc20fc002f00ed000bc0d54002f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x34d000bc0d24002f0345000bc0d04002f033d000bc313c002f0a0b000bc05e4002f053f000bc1334002f0cab000bc0854002f01e5000bc0cec002f05fb000bc183c002f0a57000bc0cfc002f00d7000bc30440685000980768002606aa0009822480026073e000981a680026069200098653800261922000986278002602fa0009841f800260012) (ReplayFast.packedGroup 0 0xbc0d54002f0449000bc0e7c002f))))
def a2 : List (Nat × Nat) := [(4,0xfe07803901c00d404802100c203f), (9,0xfe07803801900a804f026012008003f01c40c204c), (11,0x1fc0f006a03301760a804f024010007e038814007c010), (70,0x7f02e816c09e03f00fc06c02f), (80,0x1cfc2000fe06a03241760a904e81f80f8078), (101,0xcbc0ba04f00fc06e02f), (133,0xe7e10007f03501920b704e81f80f8078), (158,0x65c05d027807e02f), (166,0x1cfc1fc0d406682ec15209d04081f80e2061)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x731000bc17240a71001381aa8004e0892001383d18004e189e001385058004e0026001783d28005e00d60017800b8026e0686009b819f8026e0676009b82bf8026e0a5e009b85f48026e01360107853e8041e19420426804dc313c01370179004dc1f4401370831004dc232c01370165004dc0f14013704f3004dc1c5409f9001783d28005e06aa001782248005e073e001781a68005e0692001781a28005e0682001780bc8005e127a001781a88005e09a6001782d38005e0216001785b98005e021a001785238005e0676001781be8005e0702001785578005e0b9205348009c200c002703550009c11240027039f0009c0d34002703490009c0d14002703410009c0cf4002701790009c14fc002704cd0009c32ac002701e50009c0864002702170009c0cec002705fb0009c2fa400270b730009c3294002703810009c1744035d000580048001601da000581aa80016194e000583d1800161922000583e380016189e000585058001602f20005800b800160f66000580c080016000a001383fe8004e0f16001384e68004e131e001380098026e0f4a009b80358026e0136010781a18041e08520107819f8041e084e0107827e8041e0856010781718041e147e010783ad8041e05da010782f48041e01ae010784388041e032a010784038041e0a2e0107827f8041e031e0107815b8041e11f602b8804dc01ac013707a5004dc1e2c0137098f004dc060401370355004dc11240137039f004dc0d1c01370865004dc22e40137034b004dc214c013708a3004dc026c020f02370083c1d6c0461009b81aa8026e0892009b81cf8026e1172009b81a38026e0696009b84298026e127a009b81a88026e0302009b84328026e1072009b83c58026e0ffa009b83d18026e0f2a009b818a8026e0926009b83a48026e030e009b831a8026e0b4e009b80b08026e0bd6009b80668026e01b6009b81f58026e07e2009b80b18026e0316088a8009c0d54002704490009c0e7c0027034d0009c0d24002703450009c0d040027033d0009c05e40027053f0009c0754002701a10009c0804002701e50009c0e9c002705fb0009c14a4002707bf0009c02fc002704730009c261c002708050009c035c147d0005864880016194e000580768001600120005800b800160f66000580c08001606aa0005822480016073e000583d180016189e00058505800160026000583ca80016062a000583e8800160926000580c38001601360005803580016020e000580028054e06860153819f8054e0676015382978054e17d20cd08002c313c000b006b0002c1e94000b03550002c1124000b039f0002c0d34000b03490002c0d14000b03410002c1e8c000b0a0b0002c0d1c000b08b70002c2194000b08b90002c0d2c000b08f70002c1794000b0cd10002c0cec000b037d0002c0cfc000b000500a9c22b402a70c1100a9c0dec02a7045100a9c035c0939010780358041e0f4a010783e88041e062a010783ca8041e0302010783d18041e02f2010784c88041e14fe0107831a8041e02c2010780838054e06860153819f8054e09fa0153819d8054e0afe048a8083c01ac020f034d0083c0d24020f03450083c0d04020f07a30083c0d1c020f08650083c22e4020f034b0083c23dc020f0cd10083c0cec020f037d0083c1d6c0701009b86488026e194e009b80768026e0012009b800b8026e0f66009b80c08026e0026009b84648026e02d2009b81aa8026e0892009b81cf8026e069a009b81a48026e068a009b81a08026e067a009b86278026e1416009b829f8026e099a009b86578026e0402009b83208026e03ca009b86638026e0676009b85f48026e0f7e009b805f8026e100a009b80688026e01a6009b806b8026e07ca009b852b8026e07ae009b856c8026e009601fc800bc1e8c002f0c4f000bc282c002f0179000bc200c002f0017004dc041c013707a5004dc01ac0137009b00a9c1e2c02a7098f00a9c054c02ab034300aac0cfc02ab042700aac13f402ab033b00aac10ac02ab02ed00aac28fc02ab007500aac195c02ab016500aac20c402ab053900aac1cc4114d0153800b8054e0136015383c58054e131e0153830b8054e189e015383d18054e1006015380838054e0f4a015380bf8054e06aa015382248054e073e015385058054e068e0153845b8054e10ca015380888054e06960153801b8054e0716015382f28054e02a60155811b805560bb6023080a9c0d5402a7044900a9c0e7c02a7093d00a9c0d4402a7017f00a9c219402a7083900a9c1e2c02a707fd00a9c313c02a7006b00a9c1e9402a7080300a9c1f1c02a70a0b00a9c05e402a7079500a9c0c5402a706df00a9c1ccc02a706b100a9c134c02a703c500a9c236c02a7016300a9c288c02a708cb00a9c0c6c02a700cd00a9c0f2402a7015300aac0fac02ab016104094026e189e009b83d18026e1006009b800b8026e020e009b80358026e02fe009b85058026e02b6009b804d8055606860155819f805560676015582978055617d20cd0804dc313c01370a0b004dc200c0137017f004dc1e8c01370017004dc041c0137015b004dc01ac01370355004dc11240137039f004dc0d3401370349004dc0d1c013708b9004dc026c02ab034b00aac23dc199d010781aa8041e0892010781cf8041e069a010781a48041e068a010786278041e1416010780bc8041e0a7e0107810a8041e040a010783208041e03ca010780fe8041e0676010782fd8041e0c1e010784218041e120a0107819f8041e0686010781a38041e1822010781a58041e01ae0902800bc1f1c002f00170083c1ff41399001784018005e02fe001783d18005e189e001785058005e002e010780358041e02b6010784c88041e0136010781a18041e067e0107819d8041e0a5e010785f483342013707a5004dc0d5401370449004dc0e7c0137034d004dc0d2401370345004dc0d04013707a3004dc0d1c013708b7004dc219401370111004dc0d2c0137057f004dc00cc0137038b004dc17940137037d004dc176c04d1) (ReplayFast.packedGroup 3 0x1786278005e1416001780bc8005e0a7e001782668005e0402001783208005e03ca0017810c8005e042e0017819d8005e0bf6001783df8005e0f6e001783e28005e0652001785b98005e067e0017828a8005e08ca001782c08005e035e001781a18005e0aba001780c382c1a00270ca70009c00140027011d0009c046c0027019f0009c0024002700ed0009c1e8c00270c910009c1f1c00270c4f0009c282c0027017f0009c004c002f07fd000bc1e2c002f0839000bc2734002f098f000bc31f4002f038b000bc1804002f034b000bc2274002f0871000bc0d1c002f0343000bc10a4002f033f000bc109c002f033b000bc10ac002f0339000bc14fc002f08d9000bc261c002f042d000bc1ccc002f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5e5004dc134c013705a7004dc050c013707c5004dc0ca401370b73004dc20040137090f004dc0f1c01370515004dc043401370a47004dc1d1401370199004dc0d7c01370191004dc0dfc0137037d004dc106c013707f9004dc01240137040f040e4005e06aa001782248005e073e001781a68005e0692001781a28005e06820017819e8005e0f46) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x355004dc11240137039f004dc0d3401370349004dc0d1401370341004dc1f1c01370a0b004dc05e401370347004dc2194013708b9004dc24f40137034b004dc0d440137) (ReplayFast.packedGroup 0 0x4dc313c013707a5004dc06040137))))))
def a3 : List (Nat × Nat) := [(2,0x1fc0f007203801a80a80480210100061), (9,0x1fc0f007203801a80c90540240108061), (11,0x2000fe07803901a80cd06402a013c09d04801f80f8078038818407c010), (77,0x19742000fe07803901c00d4066832015009e04e81f80f807803080f8060011)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x170083c1e94020f006b0083c041c0243010d0090c0484026b0343009ac0cfc026b033b009ac14bc026b0539009ac2fa4026b08a3009ac165c026b0871009ac3264026b0027009ac02ac026b0845009ac27c4026b088d009ac0cbc026b0305020e40486021a012183d28048606aa0121822480486073e012181a38048610ca0121845c8048606960121842980486114601218116804860a6a0121858183262020f006b0083c1e8c020f0cb70083c041c024303430090c0cfc0243033b0090c14bc02430be906684041e0fa2010780358041e0f4a010783c38041e02e6010781aa8041e0892010781cf8041e069a010781a48041e068a010781a08041e0f46010783e38041e02f2010781a38041e116e0107845c8041e0696010784298041e19a20107819d8041e067e01078083804860702012181e6804860c42012183ba8048601ae01218522824fa020f03550083c1124020f039f0083c22e4020f03470083c0d2c020f08530083c24f4020f03510083c0604020f08650083c1f44020f07a30083c1354020f09e30083c159c020f05a70083c0494020f00990083c17ac020f088b0083c036c020f018b01f84005e0026001780048005e01da001781aa8005e0892001781cf8005e069a001781a48005e068a001781a08005e067a0017829f8005e099a001781008005e0c820017819d8005e0f7e001783db8005e067e001781a18005e002e010782c08041e17ba01ae800bc14fc002f033b000bc0cfc002f0343000bc0d1c002f034b000bc11bc002f0337000bc1a9c002f00ed000bc004c002f0201000bc1eec002f07bf000bc0d54002f0641000bc0854002f07b3000bc0014002f0009000bc329c002f0c91000bc313c002f09c3000bc32dc002f0cc7000bc07f4002f0903000bc035c002f0901000bc219c002f09fb004d4004e000a001380b98004e0012001380768004e06aa001382248004e194e001383d18004e1922001383e38004e189e001385058004e02f2001380bf8004e1006001380098005e0ffa001783c58005e139a001784c78005e020e001783d28005e00d60017800b804860242013581a1804d608520135819f804d6067601358398804d60a720135809a80556085a0155859880556129a015585d1805560f120b8a809ac1b6c026b053105894048600d6012183d28048606aa0121822480486073e01218167804860f46012181a380486116e0121843280486116a012180888048606960121801b804860716012182f2804860ca6012182268048604760121811b804860a6a01218311804860bc20121806b8048617260234800bc1e2c002f098f000bc1f1c002f07fd000bc2734002f0617000bc20e4002f0803000bc1e1c002f0315000bc209c002f0725000bc1ccc002f0a55000bc2c44002f048f000bc061c002f0981000bc0fe4002f018b000bc058c002f031b000bc005c0243016f0090c0d0c024304290090c13ac0243033f02164041e0026010786488041e0f16010784c78041e1072010783fe8041e1006010780028041e02e6010780048041e01da010781aa8041e0892010781cf8041e069a010781a48041e068a010781a08041e194e010783d18041e189e010785058041e02f20107829f8041e042a010780d08041e040a010783208041e074e010784218041e120a010784418041e0bc2010780f78041e03b60107849f8041e0eaa010785d18041e102a010780b88041e1716010780c98041e031e04b68009c200c0027017f0009c0014002701730009c0024002700ed0009c0d54002704490009c329c002707a30009c324400270c4f0009c282c002700130083c1e94020f006b0083c041c0243010d0090c0444024303430090c0cfc0243033b0090c14bc024305390090c2fa402430121009ac109c026b095d009ac0044026b054f009ac0584026b04f3009ac0344026b0b31009ac00fc026b062f04044048606860121819f80486067601218035804860f4a012184018048619be012185d780486085a0121802d804860db60121829882b0a020f08030083c1e1c020f01730083c1e8c020f07c70083c313c020f0a0b0083c0c54020f07d10083c20c4020f08270083c0484020f07250083c2c24020f06850083c0c7c020f01870083c1e04020f06fb0083c2604020f048f0083c0f24020f01630083c0ecc020f018b0083c1e5c020f03110083c0ff4020f09910083c04d4020f03c30083c05bc020f00170083c0d0c020f04290083c0cfc020f04eb05984005e073e001783d18005e068e0017845c8005e13ca001781a58005e10a60017806d80fc2002708030009c0024002700ed0009c0d54002704490009c0e7c0027034d0009c0d24002703450009c0d040027033d0009c14fc002704cd0009c0814002706410009c0cec002709050009c1ed40027033f0009c0d0c00270013000bc1604002f0bdd00d74004e0a7e0013819d8004e067e001381a18004e068e001381a58004e1006001380768004e040a001384828004e1086001381aa8004e0c82001386278004e1956001380028004e0012001386538004e0f46001386488004e0fa2001385848004e198e00138382807ba000b00090002c03b4000b03550002c1124000b039f0002c329c000b07a30002c3244000b07c70002c313c000b01790002c00140027019f0009c046c0027011d0009c004c002f07b3000bc0604002f0107000bc005c02ab07fd00aac1e2c02ab083900aac273402ab098f00aac026c02ab07a500aac01ac02ab015300aac0d4402ab045b00aac1aa402ab06a700aac24f402ab038b00aac0e6402ab034300aac2eb402ab087100aac00dc02ab033f00aac109c02ab0737064d4054e09a6015386258169a01370219004dc312c042d001780838005e06aa001782248005e0f46001786278005e14160017800b8026e00d6009b804d8054e06860153819f8054e0676015382bf8054e0a5e015385f48054e14fa015386508109a020f0c4f0083c05e4020f03150083c1f44020f08cb0083c0f14020f0c330083c1cf40595) (ReplayFast.packedGroup 3 0x1218090804d6068601358214804d60a360135819f804d600b60135819d804d6085a01358398804d60a7201358589804d610f605968090c01ac024307a50090c0d54024304490090c0e7c024307a30090c0d1c024308b70090c2194024308b90090c22d40243034b0090c0e2c024305e50090c214c024308a30090c2cd4024305350090c08d4024306230090c035c1489010781aa8041e042a010780d08041e0402010783208041e1766010781d38041e03de010783df8041e0f76010784418041e067e010780328041e0b22010781a18041e01ae0a44800bc004c002f07b3000bc0604002f0005000bc0024002f00ed000bc0d54002f0449000bc329c002f07a3000bc3244002f0c4f000bc282c002f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1386278004e1416001380bc8004e0026001783d98005e03020017800b8041e0ffa010783c58041e161a010784e68041e131e0107810f8041e020e012183d28048600d6) (ReplayFast.packedGroup 0 0x1380028004e02e6001380048004e01da001386538004e0f46001386488004e0f8e))))
def a4 : List (Nat × Nat) := [(2,0xfe07803901c00d40540240108061), (9,0xfe07803901c00d40480210100061), (77,0x10007f03901c00d404e824011c08403f01f00f0010), (169,0x39f84001fc0e4070035013a08e04201f80f8078)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1785058005e02f20017829f8005e040e001783b58005e0412001780e48005e03be0017819d8005e0bf6001780898005e022a001783088005e0f9e001785f48005e01160017819f8005e041a001781058005e0686001783e28005e068e0017845b8005e11720017845a8005e0696001781c58005e06f20017822a8005e00ba001780848005e1742001780b68005e0f2e001783bb8005e16f6001781e28005e16fa03cc8004c001400130c910004c1f1c00130c4f0004c282c001301790004c0024002f07fd000bc1e2c002f083f000bc2734002f098f000bc05f4002f00170050c1e9401430a1b0050c02840193006b0064c026c019303430064c10a40193033f0064c13f4019304270064c0b8c0193042b0064c12d401930a3f0064c0bb4019301090064c035c019300750064c16ec019305e90064c0e3c019309250064c24c4019303db0064c2e54019301950064c1844019308d30064c063c019303790064c23ec019304490064c11dc06a500a1841c802860f1600a1837f80286189e00a180bc802860c9a00a1814c80286172e00a185cd806a2002f0005000bc11b4002f034d000bc0d24002f0345000bc313c002f0179000bc14fc002f0207000bc0cec002f05fb000bc319c067d0009800280026121200098648800260f8e00098627800261416000980048005e0f4a0017850d8005e0026001780358005e002e00a1804d80286068600a1819f80286067600a18215802860a5e00a185f480286096200a1806480286187a00a185c280286188a00a1805080366141200d98347803660d2e00d98322803660d2a00d981a580366109200d9821280366119200d9866980366115200d9805f803660eb600d9826e8036602d200d981bc80366100a00d9821380366181600d9816d803660c0200d9806c803b60f0a00ed836280e120193006b0064c1e9401930b9102854028602fe00a185f480286189e00a1850d80286013600a181a180286067e00a1819d8028600d600a183d280286141600a180b380286138600a1862280286170a00a184248028610e200a18347802860cca00a184548028606f200a18300802860ad200a1819b802860a5600a1816d802860bfe00a1825a8028601ae00a180628028617fa0b50804dc11b401370347004dc22dc013708b9004dc0d2c01370857004dc0e2c01370595004dc22a406f1001786278005e0f4a001780bc8005e0112001780458005e04c6001782978005e0a7a0017812b8005e0f3e0017819d8005e170a001785da8005e067e0017846a8005e184e03428009c286c00270c4f0009c1e9400270a0b0009c155c0027027d0009c166400270c510009c0a6400270a0d0009c0de40027008b0009c00bc002700670009c32640027002704b94002608da000981a6800260692000981a280026189e000985058002602f20009829f80026040e000981048002603920009819d800260bf600098308800260f9e000985f48002601160009819f800260686000981a38002611760009845b800260696000986408002606f2038a8002c3244000b07c70002c313c000b0a0b0002c05e4000b0ca70002c03b4000b03550002c1124000b039f0002c0024000b00050009c1e1c00270013000bc067c002f011b000bc0474002f0017004dc1ff40137078b004dc20e4013709cd004dc205401370777004dc026c014301530050c05ec014307a50050c0d440143045b0050c1a9c0143093d0050c0e2c014303430050c141c0143051b0050c0cfc0143005b0050c01840143042d0050c003c0143042f0050c21c401430b0d0050c15240731000f80648003e001e03b6800bc329c002f0013000bc0474002f011b000bc067c002f0005000bc0024002f00ed000bc0d54002f0449000bc0e7c002f0c91000bc313c002f0a0b000bc005c014307b30050c0604014300a10083c1e94020f006b0083c041c0217010d0085c042c024303510090c116c024306a90090c1a9c0243093d0090c0e2c024303990090c0d0c0243089d0090c227c024308710090c15240243033f0090c2254024305d70090c0cec0a5d010b808e8042e187e010b82d38042e029a010b80a18042e1002010b84878042e1356010b81ff8042e063a03ba8083c0604020f07870083c0d54020f04490083c0e7c020f07c70083c05e4020f09c30083c1f44020f0cb70083c054c020f08150083c1e5c020f03510083c116c020f06a90083c0f34020f093d0083c0e2c020f04d50083c2ebc020f03430083c2274020f08710083c0cd4020f005b0083c0cfc020f08610083c0cec0afd00a181aa80286089200a181cf80286069a00a181a480286068a00a181a080286067a00a1829f8028608de00a1826680286195e00a180ea802860c8200a1804d80286043200a1810b80286067600a185f4802860a5200a184e180286123a00a185bf80286067e00a181c08028606e600a182c08028603de00a181a1802860a9e00a180328028600ba09f8800bc329c002f0013000bc0474002f011b000bc067c002f0005000bc1e1c002f0009000bc03b4002f07a3000bc3244002f0c4f000bc282c002f0803000bc005c0143006b0050c041c0143010d0050c0284021703430085c0cfc0217033b0085c14bc021705390085c2fa4021701210085c30fc021701530085c169c0217010b009ac0ca4026b0147009ac1544026b08ab009ac2474026b032101d8404860f4a0121822d804860d52012184b980486004e0c988050c01ac014307a50050c05fc014303550050c11240143039f0050c0d34014303490050c0d14014303410050c05e4014308650050c24f401430a470050c0d440143033b0050c054c014300a10090c0cfc0243091d0090c0dec0243075101bf4041e1006010783e38041e062a010783e88041e0e4a010785848041e0d0a0107837d80b2a002f0803000bc329c002f0013000bc0474002f011b000bc067c002f0005000bc03b4002f0c91000bc1f1c002f009b000bc0864002f0217000bc2474002f0329000bc2de4002f063b000bc05040c19) (ReplayFast.packedGroup 3 0x3290083c2dcc020f07c50083c0d24020f03450083c1f1c020f0c4f0083c282c020f07b30083c1d14020f035b0083c050c020f08410083c1454020f031d0083c243c020f099f0083c327c020f09d301ff403b6065200ed83e2803b6194a00ed81e8803b6070200ed80ca8032201b30c3d006cc0d1c01b3034b006cc11b401b3052f006cc19a401b3057d05c340326068200c980bc8032606fa00c9823980326156a00c98000819e2014307c70050c313c014301790050c05f4014300890050c02140143008b0050c098c0143026d0050c0a040143027f0050c1e7c01430b770050c0f140f31001780048005e033e001780028005e08da001781a68005e0692001781a28005e1922001783e38005e189e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xed80cf803b6121200ed800b803b6002600ed8089803b6022a00ed8050803b6189e00ed8035803b60f4a00ed8236803b6069a00ed81a4803b6068a00ed8505803b6068e00ed845b803b6116a00ed84a9803b6069600ed81c5803b60d7600ed82ca803b6180a00ed81bc803b60c2200ed85b9803b6187a00ed806c803b6020e00ed807680cea020f) (ReplayFast.packedGroup 0 0x3b6192200ed8002803b60012))))
def a5 : List (Nat × Nat) := [(2,0x7f03c01c80e006a0240108061), (4,0x1fc0f007203801a80a8048021010007f), (7,0x4b00e204d01800b4054011), (9,0xd860fe078038015009e03f81c00c0011), (11,0x3f81e00e4070035015009e04802100fe010), (77,0x19741c80e004001fc0e206002800f805e011), (80,0x4001e00e4070035015009e04e824010807f03e01e00c003f), (100,0xeac70331b174416c0a803b019007c03701800bc032011), (108,0x65d2e803f81c009e04c02400dc06001f00c005e011), (118,0x19741fc0f007203801a80a804f024010807f)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa1862780286000200a1800480286002600a183d280286192200a183c580286000a00a185058028602f200a182ab802860b3200a181bc80286071600a181a580286068e00a181a180286067e00a1805080316170600c585d38316a014305570050c0de40143038b0050c227c014308930050c1f1c014307fd0050c2734014302ad0050c1e2c0143098f0050c0aa4014302e30050c1bfc0143064d0050c31440143083f0050c05f4014308390050c313c01430b9d0050c06a4014306ef0050c24cc014309fd0050c04240143004d020c4004e1922001383c58004e0f0e001380b98004e000a001383e38004e189e001380bc8004e040e001383b58004e1766001385da8004e067e001383bb8004e02f60c668004c0004001300050004c32440013016b0004c313c00130a0b0004c0024002707a50009c286c002700130050c01ac014300a10062c026c018b03430062c0cfc018b033b0062c14bc018b0be90062c0374018b00df0062c042c018b002f0062c03a4018b08490062c2274018b089f0062c03b4018b068f0062c1914018b06950062c22a4018b03790062c1804018b05690062c0cdc018b052b0062c0b6c018b02dd0062c12d4018b048b0062c17cc018b00c50063c031c021f000304ec4042e0336010b81a18042e067e010b819d8042e02e6010b80b58042e187a010b85c28042e10ea010b818a8042e0cc6010b83428042e0f66010b84648042e196e010b80b48042e0852010b848a8042e129a0b60806fc01ac01bf07a5006fc12c401bf0197006fc1c3401bf0109006fc043c01bf0957006fc0f6401bf0b5d006fc05d401bf0191006fc223c176100dd862780376000a00dd800480376002600dd850d80376141600dd864880376000200dd805080376013600dd81a180376067e00dd819d803760a5e00dd85f48037600d600dd83d28037601ba00df80838037e187a00df82be8037e01d200df84248037e113a00df80768037e0d1e00df83328037e0cc600df82bb8037e115200df80d48037e16fe00df81bc8037e123a00df82138037e0c0200df82168037e0a9e00df802e8164201bb0c4f006ec286c01bb009b006ec0d0c01bb033f006ec0cec01bb006b006ec065c01bb00dd006fc00bc01bf0913006fc109c01bf00e9006fc212401bf089d006fc03b401bf0577006fc32b401bf0429006fc037c0217068f0085c22a406f100df83008037e0ad200df819b8037e0a5600df816d8037e05ba00df84e08037e103e00df806f8042e004208d28076c00bc01db05d7064c403a6005e00e9804d803a6068600e9819f803a6067600e98035803a6071600e982ca803a60cd200e981bc803a6193200e9856d803a60fe205d6806ec313c01bb0a1b006ec026c01bb0343006ec0cfc01bb033b006ec01ac01bb07a5006ec242401bb0c3d006ec2e1401bb0c45006ec1a3c01bb0577006ec212401bb0611006ec2d9c01bb0c81006ec10a401bb0379006ec2da401bb0601006ec323401bb0569006ec109c01bb0337006ec14ac01bb02df006ec176401bb077b060f40286189e00a1803580286143600a183d2802860f0e00a180b98028608da00a181a680286069200a181a280286068200a183e38028602f200a180be80286011200a1804280286011600a181318028604da00a18297802860a7a00a1865680286067600a185c280286176a00a1819f8028611aa00a183cc80286068600a1849f80286149e00a1806682dba002700090009c286c00270c4f0009c1e94002700010009c05cc002700050009c11b40027034d0009c0d24002703450009c0d04002706ff0009c242400270c910009c282c002705570009c09f4002705990009c31440027064d0009c2834002703790009c022c0027002f0009c0e2c002709730009c0d2c0027089d0009c0414002703470009c2a54002703e90009c0f9c002702a10009c1dbc002701950009c06640027091d0009c2e94002701a90009c24cc002700dd0009c271c002709b104fe400260002000983c380026000a00098236800261922000983e380026189e000985058002602f20009829f80026040e000983b5800260412000980e4800260676000985da800260c22000983e78002617d20009804580026067e000981a180026068e0009845d80026116e0009845c80026116a000981a5800260716000981bc800260892000986408002602f600098032800260eee000980f68002602da0009848e8002617420009808280026143e000980d48002609460009850c80026074e00098664807d2000300050000c3244000307c70000c313c00030a0b0000c05e4000300090000c004c000307fd0000c1e2c0003083f0000c20e4000309cd0000c263c0003017d0000c005c000307a50000c286c000300010050c01ac014301130050c0454014301a90050c1124014303790050c0e2c0143034b0050c0d1c014303430050c10a40143033f0050c13f4014304270050c0b8c0143033b0050c10ac01430a3f0050c041c014306650050c016c0143005f0050c01d401430c3d0050c19ec014303eb0050c1394014306d90050c118410e100018627800060f4a0001841f8000602fa000183c580006131e000183e3800060ffa000184e68000610720001837f8000602f200018628800060c9a0001814c80006172e000181568000605520001800080286035200a1803380286007200a1842c802860cf200a1849b8028601d209fc800bc067c002f0207000bc044c002f0115000bc0834002f0c4b01054004e0012001380cf8004e000a001384848004e1922001386278004e14160013800b8004e0f4a0013850d8004e002600a1803580286022600a1808a80286014200ed80768042e0686010b819f8042e0676010b82158042e0a5e010b85f48042e020e010b861e8042e0cf6010b82be8042e05e6010b82858042e0b9e010b82458042e0086010b802d8042e0e86010b82138042e0076010b84df8042e113a010b83cf8042e0d32010b85a0810a2020f01670083c270c020f0b850083c06a40cc9) (ReplayFast.packedGroup 3 0x83f006ec05f401bb0013006ec028401bb098f006ec286c01bb009b006ec0d0c01bb0427006ec037c01bb00c5006ec06a401bb0167006e4037e189e00df850d8037e013600df81a18037e067e00df819d8037e085200df80358037e02f200df82248037e0cca00df81bc8037e176a00df81c58037e102a00df844f8037e085a00df82838037e112600df82778077201bb0c4f006ec286c01bb009b006ec10a401bb0343006ec109c01bb02e3006ec0cfc01bb006b006ec1e9401bb0787006ec05cc01bb0179006ec065c01bb00e1006ec0bc401bb05e9006ec05c401bb00c7006ec1dec01bb08e7064d4031e068600c7819f8031e085a00c7828d8031e01ae0b6c8062c30f4018b0b850062c2c5c0aed))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1384c78004e02fa001380098026e0f4a009b850d8026e0142009b80358026e013600dd81a180376085200dd819f8037601ba00df84148037e085a00df85988037e129a00df83aa8037e174600df864d8037e0f120b8a806ec313c01bb0a0b006ec324401bb0005006ec000401bb0009006ec1e2c01bb0839006ec1f1c01bb07fd006ec273401bb) (ReplayFast.packedGroup 1 0x980008002602e600098002800261922000983e380026189e000985058002602f2000980048004e0ffa001383c58004e107e0013841c8004e139a))))
def a6 : List (Nat × Nat) := [(0,0xfe07803901c00d4054024010807f), (4,0xfe07803901c00d4048021010007f), (11,0x7803901c00d404e824011c08404081fc0c0010), (98,0x7002a413e09d04201f00c0018), (99,0x19701f00e005d02b815808003881b80c005001f00c002200e), (118,0x15500dc05e02800f806002f00f8064022004), (131,0xba00e4070035013a09904201f00f0060)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1782998005e170a001780b38005e041e001780358005e0f4a001780bc8005e05360017833d8005e09fa0017842c8005e0e8e0017802d8005e00ea001784388005e07d60017836c81182001300050004c0004001303550004c1124001303790004c0e2c0013034b0004c0d1c001303430004c0cfc0013033b0004c2274001305330004c2e14001301670004c313c001302c30004c083c0013006b0004c286c001307a50004c05e400130bb50004c1bfc00130c910004c1f1c00130a0b0004c0a0c0013057d0004c2fa4001300ed0004c21ac0013017d0004c2d3c001307170004c009c001300cd0004c0aac0013079f0004c0c64001307990004c0024002f0173000bc32b4002f074f000bc2534002f02c7000bc2dbc002f03e3000bc1cfc002f0169000bc1404002f09d1000bc259c002f01590305400261922000983e380026000a00098000800260586000986278002602f20009829980026176a0009850580026041e0009850d800260506000985f48002606aa000982248002606f2000981c580026113a000985c28002600d6000980768002602fa000981a580026068e000981a1800260e2e00098155800260f3e000983cc80026169e0009818c80026067e0009819d8002602ce000982be8002610d6000980668002600860009804180026109200098210800260c7a00098166800260dfe0009814d80026078a00098325800260ace000980048005e058a001780f18005e09c20017805c8005e06e200178096824ba0013034b0004c0d1c001303430004c0cfc001308490004c059c0013006b0004c1e94001305c50004c1494001308710004c00ec00130a11021e40006000a00018648800060f8e00018627800061416000180bc800060002000983c3800260012001780cf8005e005e001783fe8005e0f160017841f8005e1072001784e68005e131e0017840a8005e0eee001780be8005e002e009b80bd8026e0a9a009b83d28026e013600a1808980286022a00a1806280286035200a182248028606f200a181c5802860c8600a181a580286109200a1830780286068e00a181a180286085200a1828d802860a0e00a182138028605c600a1817c8028600ea00a1803f8028605de00a182dd8028600f200a1807b810f201370c4f004dc3144013702ad004dc0aa4013702e3004dc0be401370045004dc0bbc01370957004dc01d40137007f004dc16ec01370079004dc03dc13f9002f8004800be033e002f8000800be000a002f8648800be189e002f80178026e0226009b808a8026e013600a183d280286143600a1803580286014200d9806e8036601be00d9829e803660ec600d982bb8036617d200d986258036616e600d9848e80366187a00d9860b803660ade00d9806c80386068600e1819f80386084e00e1819d803860a9e00e1833480386004e00e182a98038610be0870806cc30f401b30be9006cc313c01b307a5006cc11b401b3034d006cc0d2401b30345006cc282c01b30347006cc22dc01b308b5006cc036401c3034b0070c0cec01c306bb0070c165401c303810070c164401c3005d02a74037e01ba00df86278037e192200df80028037e000200df80048037e005e00df80898037e022a00df80508037e013600df80358037e143600df83d28037e141600df85c28037e02ce00df806f80386068600e1819f80386084e00e1819d803860a5e00e182be8038617d200e182a780386004e0c98806fc001401bf0b85006fc059c01bf00dd006fc313c01bf0c91006fc000401bf0009006fc00bc01bf0113006fc045401bf00a1006fc026c01bf006b006fc286c01bf07a5006fc067c01bf0787006fc11b401bf034d006fc0d2401bf0345006fc0d0401bf07c7006fc282c01bf0179006fc0d1c01bf08b7006fc22e401bf08b5006fc036401bf0953006fc0d2c01bf0857006fc03b401bf038b006fc165401bf027f006fc098c01bf0379006fc184401bf0c4b006fc152c01bf091d006fc016c01bf037f006fc221401bf016d006fc1e5c01bf0b7b01e640376001200dd801780376022a00dd808980376000200dd800280376192200dd806e8037e0ec600df85bf815da01bb0c4f006ec324401bb0005006ec000401bb0009006ec00bc01bb0113006ec045401bb00a1006ec026c01bb006b006ec286c01bb0a0b006ec2e1401bb0167006ec037401bf0343006fc0cfc01bf033b006fc14bc01bf057d006fc2fa401bf00ed006fc326401bf089d006fc040c01bf005b006fc0e2c01bf0baf006fc310401bf0b7d060240376170a00dd850d8037608da00dd862780376141600dd81a380376117200dd845a8037612a600dd81a58037610ae00dd80768037616fe027e8050c02240143008b0050c098c014302810050c2dfc04fd009b80048026e005e009b808a8026e0226009b80cf8026e0002009b83c38026e000a009b82368026e1922009b83e38026e189e009b85058026e02f2009b829f8026e0ed6009b80e48026e002e009b81068026e0416009b819d8026e0f9e009b80458026e123a009b85bf8026e067e009b80f68026e0686009b80328026e068e009b845b8026e1172009b845a8026e1406009b81a58026e00ba009b85d08026e02da009b83cb8026e16f603cc8017c0024005f00010017c1e1c005f00050017c1bfc005f09090017c3244005f07c70017c313c005f0a0b0017c05e4005f05570017c24e4005f027d0017c1664005f02070017c3144005f064d0017c2834005f03790017c1f3c005f008b0017c059c005f002f004dc25cc0137038b004dc009c0137034b004dc227401370c99004dc0d1c01370a95004dc05ec01370811004dc0d0c013702a1004dc0c5c01370013004dc0f34013702a9004dc136401370567004dc026c014304090050c066c0143071d0050c1b3c014301450050c18640f65009b818b8026e09b2009b848e8026e0dfe009b83268026e18a2009b83c38026e0582009b80d48026e0c06009b84968026e080e009b82b680ad2002701790009c325c002707850009c087c0f65) (ReplayFast.packedGroup 3 0x582fd8320200030c910000c313c00030a0b0000c05e4000309090000c0014000300010003c0b0c000f03550003c14cc000f020f0003c1124000f0b850003c2ed4000f07a50003c286c000f006b0003c0de4000f038b0003c0d2c000f03470003c0d0c000f033f0003c0cec000f00090003c1e2c000f083f0003c20e4000f09cf0003c263c000f017d0003c0abc000f02ab0003c0b8c000f00170003c2054000f02a30003c146c000f05070003c1764000f0b130003c0be4000f005b0003c0184000f007f0003c01e4000f000f0003c001c005f03eb0017c0c24005f02bb0017c058c005f057901b44005e0556001781aa8005e0892001781bc8005e0716001781a58005e068e001781a18005e067e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8b30003c25e4000f03430003c2fb4000f033f0003c1634000f033b0003c14bc000f008b0076400161186000581a28001606820005819e8001610a2000583dc800160f5a00058627800161416000580bc800160a7e0005826680016195e0005819d8001601160005819f800160686000584598001612f6000581cf8001608fe00058243800161892) (ReplayFast.packedGroup 1 0xf07b90003c1eb4000f07b10003c1e9c000f0c4f0003c05e4000f04870003c2774000f))))
def a7 : List (Nat × Nat) := [(0,0x3f81e00e40700350120084), (2,0x1fc0f0070035415009e04801fc0bc010), (3,0x78035415009e04801fc0e006e02f0140038011), (9,0xc680e406a02fc16e0ad054827413009004200c405e011)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5819d80016067e000581a180016068e000581a5800161172000581b3800160f9e0005849e800160d4a000582ab8001613fe000585aa800160e06000581b9800160b02000583068001606d6000584fa8001602a20005849d80016015a0005805b8001601fe0005809b8001606be000580b2800160b5e000583fc800160a32000584d48219200030c4f0000c05e400030a0b0000c32440003016b0000c1f1c000300010002c060c000b08a10002c1eb4000b07b90002c2144000b038b0002c0014005f046d0017c1654005f09690017c26f4005f0a090017c26d4005f03790017c22cc005f0bb50017c215c005f03430017c0cfc005f072f0017c0cec005f053f0017c001c005f078b0017c2304005f08af0017c2054005f04290017c3004005f008504544001e08da000784598001e06860007819f8001e0676000780c18001e1142000783dc8001e0f5a000784da8001e10ae000785048001e170a000784bc8001e169a00078076814ba000b00010002c2284000b038b0002c116c000b08510002c1ee4000b07ad0002c1ec4000b07a70002c060c000b0c910002c1f1c000b016b0002c313c000b0a0b0002c05e4000b08f70002c0014000f03550003c1344000f09af0003c1124000f039f0003c22cc000f09790003c0d0c000f0bed0003c220c000f033f0003c1cbc000f01670003c0cec000f053f0003c1cc4000f00070017c1e2c005f08c10017c22bc005f09230017c20f4005f04290017c058c005f01230017c05a4005f03d30017c0d74005f005b0017c02ac005f004b0017c2564005f09570017c1034005f04270017c05f4005f07f70017c2034005f0a430017c067c0d8d000780008001e000a000781aa8001e0892000781cf8001e1166000781a18001e067e0007819d8001e0a7e000783d88001e0f4e000786488001e02d6000785f68001e02ce000784508001e07160007822d8001e09a2000786278001e02f2000783978001e0f5a000783dc8001e135e000784bc8001e1106000782f28001e059a000780c18001e11ee000784288001e0f56000783e38001e1416000782978001e01da0007838b8001e027a000782138001e168e000780b78001e000e002f818b800be085a002f8561800be019a002f8513800be033e002f831d830fa000f033b0003c14bc000f053f0003c059c000f045b0003c10ac000f05bf0003c1fac000f00bf0003c02e4000f00bd0003c0db4000f015b0003c0dc4000f05a70003c260c187d00058000800160306000584508001611ee00058428800160f72000583d6800160f5e000583d8800160f4e00058648800160f8e000580b580016189e0005850580016000a000783c58001e115e0007846b8001e1246000780b18001e0246000784bf8001e000e002f83d2800be005e003b808b800ee00d6003b801d80226010a0089800b802260686008985f680226067e0089801b802261146008982218022607a60089821280226019a008980448022e1726042a8044c313c011307a50044c282c01130c030044c0d94011307dd02af400ee00d6003b83dc800ee0f5a003b8214800ee0746003b8459800ee191e003b801b800ee01b60aca8017c313c005f07a50017c2284005f038b0017c1eac005f07b90017c1eb4005f07af0017c1ec4005f07a70017c05e4005f05570017c121c005f06a50017c26ec005f044d0017c22cc005f09790017c0d0c005f0bed0017c10a4005f00370017c0214005f002f001dc05ec0077058b001dc2784007706170467400be13d2002f802d80f4a000f08c30003c0d14000f03410003c0cf4000f08510003c1eac000f07b90003c1eb4000f07af0003c313c000f0a0b0003c05e4000f053f0003c0cec000f033f0003c0d0c000f037b0003c22cc000f097b0003c284c000f00850003c0e7c000f047f0003c121c000f0c490003c187c000f08830003c3204000f017b0003c17ec000f09e10003c185c119d00058000800160306000584508001611ee00058428800160f72000583d6800160f62000583d3800161922000580b580016189e0005850580016000a00078003800be0f4a002f8017800ee022e003b8035800ee00760089800b802260686008985f680226067e008980b380226006e0089845180226067600898297802260112008b80768022e14b2008b83478022e1086008b836d8022e1152008b82168022e09ee008b806d82e4a011309050044c1fc4011309790044c0acc011308a901cf400ee022e003b8461800ee068a003b83d5800ee0f72003b83d6800ee0f5e003b80c1800ee0f8e003b8044800ee010a003b8045800ee0a5e003b819d800ee067e003b81c0800ee0686003b81bd800ee1166003b8647800ee0e52003b84ca800ee01b6003b8457800ee1696003b80b681be2005f0c4f0017c1e94005f01830017c2284005f08f70017c0e2c005f045b0017c1ee4005f07ad0017c1ec4005f07a70017c155c005f04870017c2774005f064d0017c1a94005f09bb0017c22cc005f09790017c0d0c005f0bed0017c0cfc005f00370017c0cec005f052f0017c022c005f0a2d0017c02c4005f01050017c172c005f04bf0017c28e4005f07190017c1684005f009d04b14001e1186000781a28001e06820007819e8001e0f72000783d68001e0f5e000783d88001e0f4e000783e38001e02d6000786278001e14160007829f8001e099a0007819d8001e01160007819f8001e0686000784598001e090e000786248001e17f2000784be8001e0996000784cd8001e115e00078091825fa000b00010002c060c000b08a10002c23dc000b08c30002c0d14000b03410002c2144000b07b90002c1eb4000b07af0002c1ec4000b07a70002c3244000b016b0002c313c000b0a0b0002c0014000f07a50003c001c005f01170017c01ac005f00090017c335c005f008b0017c005c005f03430017c2fb4005f033f0017c10ac005f0c1d0017c2fec005f097900764005e0f72001783d68005e1166001784bd8005e073e0017828f822a2001307950004c1f440925) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x8170002c313c000b017d0002c020c000b00870002c2084000b09b70002c07dc000b03a70002c084c000b019b0002c1e0c000b03190002c0464000b030f0002c0014005f061d0017c06ec005f0a650017c2ab4005f03010017c029c005f00f10017c03fc005f01ad0017c1a4c005f06bd0017c0664005f03770017c23ac005f06c90017c0254005f01950017c0d74005f05e70017c0b9c07ed0005840c8001608de0005819b800160d4e0005832680016102e000580be80016136e000584108001604260005808c8001603960005862780016010e000581d3800160f3e000580418001603ee0005818c8001603a60005824380016069a000581a480016068a000581a080016067a00058294800160a7e) (ReplayFast.packedGroup 2 0xb04870002c0d34000b03490002c0d14000b03410002c0cf4000b053f0002c0cec000b033f0002c0d0c000b01cb0002c2854000b08b50002c22e4000b05570002c0d3c000b07650002c11bc000b03370002c1a9c000b064d0002c24e4000b03470002c0d2c000b00010002c2064000b))))
def a8 : List (Nat × Nat) := [(0,0x1fc0f00720380120084), (2,0x3c01c80e006a0278120084038018407e010), (3,0x1fc0e006a82780dc06002800c005e011), (4,0x6c032015009d04c8250120084), (11,0x19741c80d504001fc0e205e02800f805e011)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x850045c0dec011701b70045c07e4011703490045c2314011708ef0045c00b401170aed01a640216074e008583cf80216189e008583e780216000a0085829f8021606760085819f802160686008584ff802160002008583c180216005e008581da80216165e008580428022e005a008b80188068a010b08210042c0e9c010b098d0042c1e4c010b03f90042c0fec010b080b0042c0c64010b07830042c1e7c010b07a30042c14fc010b033b0042c0cfc010b03430042c0214011708db0045c04bc01170a170045c310c011701390045c05740117060d0045c05940117013b0045c0624011701690045c0f8c011700b10045c03440117055504f2402161042008584c6802160f26008581fc8021607f600858405802160632008583c1802160f3e008583d1802160a7e0085819d80216067e008581a180216122200858099802160c160085824880216146a00858425802160c1a008580b48021602ca008581f18021601620085806880216065e0085863780216154209e48017c0c64005f07830017c2634005f07930017c1e7c005f08210017c1e8c005f0c4f0017c27fc005f01790017c1af4005f060d0017c0624005f01570017c1244005f09850017c1b24005f01750017c182c005f05670017c2444005f01270017c16cc005f01390017c0f14005f01710017c2594005f03e10017c035c005f00b50017c155413c90005829f8001606760005819f800160686000581a3800160696000586278001613fe000582378001600020005840c80016102e000582ab80016090e0005849c800160396000583b28001603a6000581a68001611720005845a80016142a000581a480016068a000581a080016067a0005829480016000a002f8017802160f8e008580428022e02f6008b80448022e1926008b80cf8022e131a008b84cc8022e1196008b81d38022e0bf2008b81bd8022e06e6008b82ea8022e05de008b80088022e00e6008b803e8022e00da008b80378022e032a008b802c8022e007a008b81de8022e072e008b80cc8022e003e03a48044c05b4011305810044c1e54165d0085800080216000a0085801780216090e008581a6802160692008581a28021606820085819e802160a7e0085819d80216067e008581a18021603960085850a80216189e008583e780216116a0085845c80216116e008583b280216068e008581a5802160d4a0085849c802160aae008581c58021613fe0085804280226033e008984c6802261332008981d38022606f60089857e802260c46008980b6802260b020089803f802261196008980448022e02e6008b861b8022e05f2008b836e8022e02d2008b800f8022e0042008b84748022e06ba008b820d8022e062203fc8044c0c54011305570044c313c0113053f0044c0cec0113033f0044c0d0c011309ff0044c24e401130a150044c1d94011304870044c22d4011308b70044c0d1c0113034b0044c1a940113034d0044c0d240113037b0044c2bf40113016d0044c17e4011303a70044c0d14011307cf0044c05e401130c330044c0f1401130c9d0044c084c011307410044c039c011300e50044c252c0113073904aa4021600020085800280216005e0085824380216069a008581a480216068a008581a080216067a0085829f8021606760085819f802160686008580e580216142a00858627802160f9e0085845a8021611720085845b802160eca008581a380216069600858352802161272008582ab802160716008584ff8021602f2008586498021602da008582c080216010a008981bd802260c460089803f8022601fa008980448022e02e6008b85c68022e186e008b817c8022e0116009583788025602d20095800f802560042009584748025606ba0095820d80256062203fc8045c121c0117034d0045c0d24011703450045c0d040117053f0045c05cc01170c370045c0c54011707c70045c0cec0117033f0045c0d0c011703470045c0d2c011708b90045c0d9c0117046f0045c0cdc011706a70045c1934011705570045c2064011708170045c20ac011707910045c2204011704d50045c26dc011702130045c159c011706b90045c0c3c0117040b0045c0dac011704fb0101402260a7e0089819d80226067e008981a180226090e0089845b80226189e008983e780226068e008981a5802260d4a008983b280226116a008981c58022613fe008983118022601de0089802f8022600ba00898000802260f8e008983ca80226165e0089818a80226069a008981a480226068a008981a0802261172008980bc8022606fa0089861980226078a00898109802260e820089817a8022612ea008980b2802261062008984a08022603fe008985df80226030e008980608022605d603ee8042c313c010b053f0042c0cec010b033f0042c0d0c010b09ff0042c24e4010b0a150042c1d94010b0c930042c05b4010b07c70042c121c010b034d0042c0d24010b03450042c0d04010b08b50042c22dc010b02110042c11bc010b03370042c1a9c010b064d0042c0004010b08170042c0674010b09990042c26e4010b09910042c1e34010b03a70042c084c010b030f0042c00ec010b0c370042c0784010b09470042c32dc010b00fd0042c102c0405003b8187800ee189e003b83e7800ee090e003b845c800ee0aae003b81a3800ee0696003b84ff800ee0932003b802f800ee01de003b807e800ee0b06003b8379800ee0802003b84aa800ee0b5e08648017c121c005f034d0017c0d24005f03450017c0d04005f033d0017c14fc005f033b0017c0cfc005f03430017c072c005f0a150017c22d4005f08b90017c22dc005f07650017c0d1c005f034b0017c1a94005f09390017c155c005f0c4f0017c27fc005f08190017c205c005f061d0017c06ec005f0c930017c067c005f098d0017c2664005f03a70017c17e4005f037b0017c1754005f02fb0017c006c005f0afd0017c01cc005f007d0017c25dc005f00770017c0164005f004b0017c0664005f03970017c0ef4005f00150017c06540a1d) (ReplayFast.packedGroup 4 0xa1800280286189e00a1804580286000200a1829f80286067600a1819f80286068600a180be80286012a00a180128028600ca00a180348028602f600a18410802860f4600a184ff80286103200a1840b80286010600a1804380286074e00a1842380286013600a181bd80286036e00a1821a8028603f200a180fd8028603b200a180f380286069200a1801680286068200a18053802860ac600a1818b80286187600a1819780286086200a1844880286080600a1806d802860ad600a1836080286032207fe804dc0e9c01370783004dc0c6401370c63004dc0ed4013706bd004dc183401370157004dc2614013706c9004dc182c01370567004dc2444013705b300eb402561042009580cf80256153e0095851b82fba0117053f0045c0cec0117033f0045c0d0c011709ef0045c1f9c011707e90045c1334011708f10045c0cf40117034501a0400960002002580be80096104200258002800960f4600258627800960a7e0025819d80096067e002581a18009613fe0025840c80096102e002580458009603620025826680096039e0025819e800960682002581a2800960692002581a680096073e002586118009615aa0025822480096004a0095806d802560202009584db8025607e200958187802560e4e0095804c82242011700010045c05f4011708210045c00140117053f0045c0cec0117033f0045c313c011700830045c021c0117))
def a9 : List (Nat × Nat) := [(2,0x1e00e4070035013c09004201c00c2010), (18,0x1e00e4070035013c09c048021010006102f00fc060010), (23,0x19741fe0f0072035017c0bb05b826412008404001c40c205e01d00d806000e), (29,0x19741e008003e81e40e006101b80c005201f), (66,0x1e00e4070035017c0bb04f027012008404001840bc03a01b00c003e010), (68,0x5d207f82f016009e0480184042010), (69,0x1c009e04801840be010), (74,0x32e83fc1c80e006a02f8102071), (77,0x7f83901c00d405f02ec16009e04e024010803a01b00b0050010), (80,0x7803901c00d404f027012008403080fc03e010)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb5004dc03c4013700ff004dc30e40137009b005ec0714017b0ad7005ec073c017b0af5005ec118c0f65009b80d88026e0602009b83b48026e099a009b819e8026e0682009b81a28026e1216009b84418026e0692009b81a68026e118a009b80e08026e0386009b85c68026e076a009b840d8026e1332009b83c78026e013600bd83c6802f618ba00bd80e7802f60ab600bd8187802f60a2205f0805dc000401770005005dc313c01770085005dc01a401770065005dc03640177017b005dc00940177008b005dc1e8c017707cf005dc02f4017700c1005dc0314017500d980b6803660c3a00d9821c80366171a043a8062c0e7c018b04490062c313c018b07cf0062c1e8c018b053f0062c0cec018b033f0062c0d0c018b03470062c0d2c018b00010062c2064018b01790062c031401b3033d006cc10e401b3043b006cc0d0401b30ba3006cc0d1401b30c39006cc23bc01b30a97006cc02c401b300f1006cc03fc01b309eb006cc250c01b30c35006cc0e9c01b3088100df40306000a00c183d180306011600c1801280306189e00c183e780306017a00c1805d80306010a00c180328030602f600c1829f80306067600c1819f80306068600c1823780306066e00c180008030602f200c181a680306117200c181a480306068a00c181a0803060bf600c1819e8030606fe00c185d1803060c3a00c1826780306093e00c1800d80306016200c1819880306147600c181978030610ca00c1805380306014600c180498030618720536805ec0014017b0c4f005ec0214017b0065005ec01a4017b017b005ec022c017b053f005ec0cec017b033f005ec0d0c017b09ff005ec0004017b019d005ec206c017b0783005ec2664017b078f005ec026c017b078d005ec20ac017b00bd0060c0e7c018304490060c2724018300c1006cc05b401b3002d006cc00c401b30775006cc1e54034500c181cf80306089200c181ab8030605e200c181878030608fe00c18415803060f9e00c183d18030602f200c1834880306016200c1806d8030601e200c1807f803060a9e00c182d480306075600c1826f80306134200c1823b8030607ba00c181c9803060fd600c181808030609f200c180d180306036600c180da80306037200c183a982c82017b0c4f005ec0194017b033b005ec0cfc017b0343005ec0004017b0819005ec05e4017b034d005ec3194017b0349005ec0d1418bd0085801280216011600858002802160f4600858627802160a7e0085819d80216067e008581a18021613fe0085800080216010a00bd80d8802f6099a00bd80e6802f60ed200bd819e802f60c2200bd81a0802f6068a00bd81a4802f6118a00bd8485802f6175600bd81a6802f6110600bd821d802f6073e00bd805e80306038a00c182c98030601ae00c1805a80306100e00c185028030615aa00c182b080306031e00c180e880306039e00c180c3820d2017b04cd005ec0cf4017b0341005ec0d14017b0349005ec0d34017b039f005ec1124017b01cd005ec1844017b019d005ec2664017b078f005ec02e4017b09c9005ec1e34017b016d005ec0d5c017b0b8d005ec2fc403810085801280216011600858002802160f4600858627802160a7e0085819d80216067e008581a18021613fe00858000802160f9e00858042802f6017600bd805e8030602da00c1830e80306005a00c1819e803060d6e00c180de80306068200c1830880306068a00c181a480306118a00c1848580306175600c181a680306087600c181cf80306171a00c182c980306087200c1806b82bba017b07cf005ec1e8c017b00bd0060c0e7c0183047f0060c02fc018300c1006cc1e3401b300c5006cc0cf401b30341006cc2c6401b30345006cc1adc01b308c5006cc23bc01b30ac9006cc02d40b9900c58267803160c3e0bd48060c0e7c018304490060c0d5c01830ae70060c308c018304cf0060c0d1401830341019e402fe073e00bf8224802fe08fe00bf83d1802fe103200bf840b802fe074e00bf83c8802fe110200bf84db802fe06ae00bf8575802fe01b60690805ec1f3c017b07a3005ec14fc017b033b005ec0cfc017b0343005ec0d34017b0349005ec0d14017b0341005ec0cf4017b04cf005ec006c017b049f005ec0cc4017b00b1005ec0344017b0a3b005ec201c017b079d0432402ee0a7e00bb819d802ee067e00bb821a802ee06f600bb8643802ee068200bb81a4802ee11de00bb8485802ee067a00bb85f180d32010b00250042c022c010b00050042c313c010b053f0042c0cec010b033f0042c0d0c010b09ff0042c11bc010b00010042c2064010b081b0042c2664010b078f0042c2624010b0085005dc1e34017700bb005ec1874017b002d005ec0cf4017b06b7005ec1314017b01bf005ec0d04017b030f005ec0bc4017b0651005ec0d14017b0891005ec0d24017b08c5005ec242c017b0a23005ec0d34017b00d704ad402ee133200bb83c6802ee103200bb84c4802ee0f9e00bb829f802ee067600bb819f802ee068600bb805c802ee069a00bb845a802ee13ca00bb81a4802ee01a200bb806b802ee068a00bb8289802ee145600bb81eb802ee147e00bb81a0802ee0d6600bb819e802ee0a5205e2805cc26640173078d005cc1e3c017307a3005cc206401730817005cc0e7c0173047f005cc1124017309b7005cc0d5c01730691005cc036c09e900a1819d80286067e00a181a18028602f200a181a68028613ca00a181a48028601ae00a181a28028608e60a3e8012c022c004b00050012c1e8c004b053f0012c0cec004b033f0012c0d0c004b00010012c313c004b017d0012c2084004b00950012c00940143017b0050c01a4014300650050c0284017301b1005cc1334017301cf005cc0704017301c3005cc0cf401730b8d005cc225c01730341005cc05b401730793005cc0d14017301d1005cc0d24017300a7005cc158c0173034d005cc0cbc01730891005cc0e7c017300f1005cc03fc01730099005cc02ec01730449005cc2b5c0173096d005cc026c0389) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x3410025c0cf40097061d0025c133c009709eb0025c0bec0097001b0025c01740097007d0025c25dc00970a2b0025c28fc0097049d0025c012c0177003f005dc00f40c4d009b829f8026e0676009b819f8026e0686009b81bd8026e036e009b86438026e0692009b84628026e1216009b80168026e069a009b84ad8026e00ba0aaa8042c0094010b008b0042c0014010b07a30042c0004010b08190042c205c010b0c4f0042c05e4010b0085004dc05ec01370069004dc0194013700d9004dc02ec013701b1004dc1334013701c1004dc070c0137033d004dc0c5c0137091d004dc2e8c01370779004dc2e3401370341004dc0ed401370345004dc0d240137034d004dc0e7c01370bd1004dc11240137) (ReplayFast.packedGroup 2 0x2ee073e00bb8224802ee05c600bb8627802ee0f9e00bb80bc802ee093e00bb817d802ee003600bb802e802ee00fa00bb803b802ee0dd200bb80cc802ee118a00bb836881bc2009702e30025c1f3c0097053f0025c0cec0097033f0025c0d0c009703470025c0d2c0097034d0025c22dc009708b90025c22d4009703490025c0d140097))))
def a10 : List (Nat × Nat) := [(18,0x3c01c80e006a0278138090042018407e010), (37,0xd600e004f027012007103080f807603701800bc03e010), (66,0x3c01c80e006a027813809004202000c2010), (77,0xe005d027012006e03080f807403701800bc03e010), (80,0x6b02e883f01f00a804001c40dc03e01b80c005e00e), (92,0x35883fc1c80d405d82000e206e0308178060020), (93,0xd625d107f83f41f20f007703781740b602f00f8076037018008003e01d), (95,0x6b107f83901a809004001c40c205e01b00c0040010), (108,0x7f827813809003080b0050021)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3a70070c038401cb037f0072c30dc01cb0b8d0072c01ec01cb00a10072c1cf406c900e1829f80386067600e1819f80386068600e1845a80386116e00e181a380386069600e1802280386009600e181eb8038606ae00e1806b803860c8200e18382828c201bf034d006fc0d2401bf0345006fc0d0401bf033b006fc0cfc01bf0343006fc1e4401bf08c7006fc2d6401bf09e5006fc0dfc01bf00d7006fc011407ad00bd8627802f6010600bd83e7802f6069a00bd81a4802f6068a00bd81a0802f6067a00bd829f802f6067600bd819f802f6068600bd845a802f6116e00bd83d1802f613fe00bd81a3802f6000200bd840c802f6013600bd805e8037e120e00df81d38037e018200df81bf8037e018a00df81a98037e123e00df81b28037e01ba00df81be8037e127e0b1a806ec1f3c01bb0173006ec174401bb0b630265403160f1a00c5840c80316065200c5857b803160a2a07b28060c0d34018303490060c0d14018303410060c0cec0183033f0060c0d0c018308e50060c13c40183037d0060c2bcc06a500bd8627802f60a7e00bd819d802f6067e00bd81a1802f613fe00bd83d1802f6116e00bd845a802f6013600bd8000802f6033a00bd81ab802f60daa00bd8042802f610ca00bd81d3802f6123e00bd84b5826320137053f004dc0cec0137033f004dc0d0c01370347004dc0d2c01370449004dc179401370641057e40216189e00858041802160f9e008581a6802160692008581a28021606820085819d80216067e008581a180216068e008581a58021613fe008580008021610320085840b802160daa008584328021600960085803d80216186e0085849f802160fa20c3a803dc1f3c00f70499003dc035c12bd004b80228012e140e004b806b80f5a008f00250023c022c008f00050023c1e8c008f0c4f0023c14fc008f033b0023c0cfc008f03430023c27fc008f00010023c2064008f09990023c1e3c008f09890023c067c008f078d0023c011c0097039f0025c11fc009700b90025c11240097016d0025c0d4c009703570025c0c3c00970aeb0025c04040097004b003dc133400f7033d003dc0d0400f70345003dc231400f70bf1003dc0dbc00f701c1003dc2e3400f701c3003dc102c00f704b3003dc224400f708eb003dc06540dc1004b823f8012e1032004b84c48012e073e004b82248012e06a6004b83d18012e1332004b80cf8012e0f1a004b81ab8012e15d6004b80808012e01e6004b806b8012e061e004b86278012e0a7e004b819d8012e067e004b81a18012e13fe004b805c8012e02da004b83e78012e0062004b8025801ee010e007b844c801ee0b52007b81d5801ee1342007b823b801ee1752007b81df801ee186e007b82de801ee0682007b848c80d12009709990025c1e34009704490025c0d5c009708190025c2624009703530025c067c0097078f0025c206c0097053f0025c0cec0097033f0025c0d0c009703a70025c1e7c009703190025c00bc009707030025c132c0097060d0025c0cf40097093b0025c310c009703410025c184c009703450025c2fc408710047840c8011e1312004783c78011e0a7e0047819d8011e067e004781a18011e069a0047845b8011e116a004784f28011e06920047806b8011e01b6004781a28011e06820047819e8011e099a004783e78011e005a004785aa8011e0fa2004785158011e07ae0047851f8011e13be0047852b8011e186e004780238012e009206aa8016c0d34005b03490016c0d14005b03410016c0cf4005b008b0016c14fc005b033b0016c0cfc005b03430016c132c005b0581054440096011600258002800960a7e0025819d80096067e002581a18009600020025862780096004a002d8042800b6033e002d808d800b6023a002d804a800b61332002d80168012e02f6004b80348012e00ca004b806c8012e0096007b804d801ee0892007b81cf801ee00f600bd80e8802f6039e00bd80e0802f60d4601c2804dc206401370817004dc0d4c01370357004dc0ca401370bc3004dc0ed401370615004dc1ecc01370677004dc2bdc03ad007b8627801ee0f9e007b8000801ee033e007b84c6801ee074e007b8171801ee00ca007b8034801ee02f6007b84cc801ee0a7e007b819d801ee067e007b81a1801ee012a007b81a3801ee0696007b80bc801ee069a007b849e801ee0692007b81a2801ee0682007b82fd801ee067a007b861b801ee06fe007b85d1801ee099e007b83eb801ee1872007b817d801ee0036007b824f801ee0bca007b803e801ee1242007b803d8026e06be009b80ba8026e0642009b859b8026e0b12009b84448026e17de009b80a381eca009701fb0025c07e4009701d90025c079c00970bc30025c0c5c00970b1b0025c0ed40097046303d9400b60002002d8042800b6033e002d84c6800b6074e002d84cc800b6000a002d808e800b60236002d8012800b6189e002d829f800b60676002d819f800b60686002d84ff800b61032002d840b800b6005a004b80d88012e099a004b80e68012e0ed2004b80e88012e039e004b80e28012e05f6004b819e8012e0c22004b81948012e05c6004b81a08012e068a004b81a48012e118a004b84858012e069a004b84ad8012e073e004b80308012e00fe004b82248012e06de004b80258026e0876009b83688026e0b4a009b80cc8026e06c2009b8026801e2009707c90025c0714009702fb0025c1d34009700450025c071c009700790025c06641081002d8000800b6010a002d80cf800b6131a002d81d3800b61332002d829f800b60676002d819f800b60686002d8002800b6012a002d808e800b60236002d8012800b60116002d8627800b613fe002d840c800b6102e002d80bc800b60136002d8025800b6073e002d8224800b606a6002d81ab800b60f92002d8194800b60f8a002d805e800b602da002d801680306006200c183bb80306034600c1830a803060f6600c1833b8030615ee03c4805ec0e9c017b053f005ec313c017b00bb005ec133c017b06b7005ec2c640679) (ReplayFast.packedGroup 4 0xe1802380386069a00e181a480386000200e1805e80386033e00e184c6803860bf200e181d380386000a00e1808e80386189e00e1829f80386067600e1819f8038606f600e181a280386068200e1819e80386099a00e18041803860f9e00e181a180386116a00e1845b80386004a00e183e380386011600e183d18038613fe00e185f78038606ae00e1831080386013600e1803a8038600fe00e180b6803860b0200e1804480386062a00e1806f8038606fe00e1861b80386171a00e1839e8038605da00e1832c803860f6600e180b2820c201bf033b006fc0cfc01bf034d006fc0d2401bf037b006fc0d0c01bf0c4f006fc05e401bf0177006fc0be401bf03c5006fc1bc401bf0bd7006fc05a4119100bd8627802f60a7e00bd819d802f6067e00bd8023802f6069a00bd81a4802f606f600bd81a2802f6068200bd819e802f6099a00bd8041802f60f9e00bd8012802f60f8e00bd8045802f6000a00bd83d1802f6068600bd81a3802f6069600bd84ff802f6000200bd840c802f602f200bd805e8037e02da00df82c08037e011200df818a8037e01be00e1848380386186600e181d38038602e600e1834280386186e00e181ad80386008a00e180608038607ae00e1806b8275a01bf0315006fc020c01bf07cf006fc0d3401bf0349006fc0d1401bf0341006fc14fc01bf033b006fc0cfc01bf0343006fc0d1c01bf034b006fc037c01c3))
def a11 : List (Nat × Nat) := [(18,0x1e00e4070035013c09c04802100c2010), (22,0xd6016007e038013c09804802000c2010), (35,0x3c01c80e006a02ec13c0900420184060010), (37,0x358197410007903881b807c03b01800bc05a00e), (61,0x1abc1f008003881b809a03701800bc05201f), (66,0x35817441f00f007203801a809d048021010007903881840bc03b01b80c004001f), (77,0xed40e004801b80c805e02800ec06002f010007c020004), (94,0x35803c01c80e006a02781200840400184060010), (96,0xed66b02e883fc1f20e406a0274100071037014007c03b01b80bc05a00e), (98,0x76b07f83f41f20e406a02b413a084), (110,0xba40fc07c83901c00d4056827412006e030817806e03001780a403e010), (111,0xd605d109d03f41e00ba05b02c413a099048021007c02d), (112,0x35803e01e00e4070035013c0900420184060010)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x318224800c6006200bd8266802f60ed200bd80e2802f6067a00bd81a0802f6068a00bd8462802f6121600bd805e80376033e00dd808d80376023a00dd804a80376131a00dd80e880376039e00dd80be80376074e00dd85b980376159a00dd806280376144200dd80d280376038200dd827380376038600dd802f8037600c200dd817780376082e00dd817c81c02017b04cd005ec0cf4017b0341005ec0d14017b090b005ec2314017b0769005ec0e7c017b0449005ec11fc017b0c4f005ec14fc017b033b005ec0cfc017b0343005ec27fc017b0051005ec2084017b017d005ec2884017b0bab005ec035c017b01c3005ec2814017b00c500e84014612160051844180146118a005181cf8014608920051823f8014606ae0051856a8014601ae00518079801460202005182c98014602fa00518028802f616a600bd81f0802f60e5a00bd835c802f6123200bd8391815920063009b0018c0e7c006304490018c11fc006300470018c00940063008b0018c001400630c4f0018c14fc0063033b0018c0cfc006303430018c27fc006300010018c205c006307cf0018c00c4017b019f005ec046c017b011d005ec0254017b098d005ec0d4c017b0357005ec05f4017b03a7005ec0ca4017b00e5005ec16ac017b0341005ec1834017b0345005ec10d4017b0185005ec262c017b08c5005ec23c4017b036f005ec0084017b073901b0400c6189e003183e7800c60136003181cf800c608920031823f800c6008e00318012800c60f8e00318045800c6000a003183d1800c600020031840c800c6017a003183e2800c6120e003181d3800c601ba003180b6800c6006200e98597803a601d200ef8077803de068200f781a2803de118a00f78374803de01ae00f78502803de15de00f78563803de06a600f785b981d7201df07c70077c1f1401df016d0077c2cbc01df08190077c241c01df03a70077c208401df017d0077c313c01df07cf0077c022c01df07a30077c14fc01df033b0077c0cfc01df03430077c27fc01df08170077c05e401df033d0077c039401df05810077c0d4c01df0c330077c13c401df0b8d01bf403a60f8e00e983e2803a6165e00e98410803a602fa00e98627803a60a7e00e9819d803a6067e00e981a1803a613fe00e980bc803a6086a00e981bd803a6190e00e980d5803a6068200e985d5803a6186600e980b9830da01bb0001006ec206401bb0907006ec0e9c01bb0821006ec05f401bb0c4f006ec1f3c01bb053f006ec0cec01bb033f006ec0d0c01bb09ff006ec03a401bb00dd0077c0cf401df03410077c0d1401df08c50077c23bc01df06e90077c0174128500dd840c80376120e00dd81d380376104200dd80be803760f1a00dd83e780376073e00dd82248037602d600dd83d1803760a7e00dd840b803760c3e00dd858c8037601ca00dd81a98037609e200dd81bf8037601ba00ef81be803be186e00ef83e8803be12fa00ef85c9803be01a2054e8074c1f3c01d3047f0074c0e7c01d3053f0074c0cec01d3033f0074c0dec01d30c870074c231401d308ef0074c242c01d3054b0074c0174123500bd8627802f60f9e00bd804d802f6073e00bd8224802f608fe00bd8023802f6004a00bd8045802f6000a00bd829f802f6067600bd819f802f6068600bd84ff802f6000200bd81ab802f6017a00e98041803a601d200ef80b6803be006200ef8077803de067a00f781a0803de068a00f78462803de121600f7856a803de01ae00f782e6803de07ae00f782c9803de074e00f78022803de0ee600f7834d803de0f220b588077c001401df008b0077c009401df009b0077c313c01df00010077c011c01df039f0077c112401df03570077c02f401df00830077c03a401df016d0077c1f3c01df047f0077c1f1c01df07a30077c14fc01df033b0077c0cfc01df03430077c27fc01df061f0077c160401df00890077c03bc01ef03a7007bc039c01ef00e1007bc30dc01ef0341007bc0d1401ef08c5007bc2b5401ef00d70374403be062a00ef8224803be06ae00ef83e3803be0f4600ef8627803be0a7e00ef819d803be067e00ef81a1803be13fe00ef8000803be02f200ef83c8803be16b200ef85a9803be078a00ef8278803be05fa00ef8187803be15d600ef826a803be06fe00ef8274803be020200ef82b3803be068200ef80f5803be0d7200ef827d803be068a00ef8478803be030a060c8074c0e7c01d304490074c0d5c01d30c4f0074c1f3c01d307a30074c14fc01d3033b0074c0cfc01d303430074c27fc01d300010074c206401d308170074c02fc01d30c230074c0d1401d303410074c0cf401d3061f0074c038401d300e70074c30dc01d3093f0074c1f44187500e783e78039e093200e7806b8145a01c30acf0070c035c13f100bd823f802f6073e00bd8627802f60a7e00bd819d802f6067e00bd81a1802f613fe00bd821a802f606f600bd8643802f6068200bd8462802f6121600bd856a802f6184600bd819e802f601ae00bd8080802f602da00bd82c0802f6017a00e185d5803860d160c36805ec10d4017b0341005ec14fc017b033b005ec0cfc017b037b005ec1124017b017d005ec021c017b0b53005ec2fc4017b03a7005ec0c3c017b01d9005ec30dc017b04d5005ec102c017b0ba9005ec159c017b01f3005ec062c017b012504454026e008e009b80128026e0f8e009b80458026e000a009b83d18026e189e009b829f8026e0676009b819f8026e0686009b84ff8026e0002009b840b8026e02f2009b81a68026e116e009b845a8026e0692009b81a28026e06f6009b81a08026e067a009b82668026e0f9e009b80418026e017a009b80cf8026e0236009b84c68026e074e009b80708026e01ca009b81a98026e0c42009b804d8039e00fe00e780b68039e0b0200e780448039e062a00e786198039e02e600e785c68039e0d0a00e7861b8039e0f6600e7817c8039e119200e780b481bc201cb07cf0072c0cf401cb053f0072c206401cb0b730072c2b3401cb04cb0072c174406f9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x78d00234037602da00dd804480376165e00dd83c3810e2017b02f1005ec0c3c017b0349005ec0d34017b047f005ec0e7c017b08c5005ec03c4017b00ff005ec16a4017b03ab005ec137c017b08f1005ec174c1121009b81a48026e069a009b81cf8026e0892009b81ab8026e033a009b840b8026e0f8e009b84dc8026e0f1e009b83cf8026e0632009b84b28026e1322009b83818026e0d22009b83068026e015a009b80788026e01fe009b849d8026e1886009b85498026e0c2601a68023c0004008f08190023c205c008f0c370023c1f44187500318012800c6000a0031829f800c606760031819f800c6068600318000800c610320031840b800c6189e00318023800c60136003181cf800c608fe) (ReplayFast.packedGroup 2 0x26e0a7e009b80728026e0692009b81a68026e073e009b82248026e0f8e009b83d18026e0002009b840b8026e033a009b80238026e06ae009b81a08026e086a009b804d803a6137200e981d3803a6017a06908072c0cec01cb033f0072c000401cb03450072c0dec01cb03410072c266401cb))))
def a12 : List (Nat × Nat) := [(24,0x1e00e4070035013c0900420184060010), (35,0x5fa2e883e01e00e4070035016009d0480210058028), (40,0xd6265f2aa03fc1f00e406a02000e206e03080ec06002f), (77,0x1f00f007203801a80b004e824010808003881840bc03a01600a0040010), (94,0x65f0b0839010007d03c81c40c2037), (110,0xff05e02c013c09003080a0042010), (112,0x6b132e95500f2071037018407c03701800bc05a00e), (114,0x65e2e883c01c80e006a02c013a09004200e8058028), (115,0x10007903881b80a003701800bc05201f)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x10b85148042e065e010b83268042e014e0c388082c313c020b00830082c286c020b07a50082c27fc020b0c590082c324c020b00b10082c127c0b3500f78627803de0f4a00f7807b804160a5a0105831980416020a010b80558042e13b6010b81ea8042e07a6010b80b08042e02c6010b80848042e0686010b82148042e067e010b82168042e0856010b84a68042e062e010b83c38042e080e010b82818042e0262060a8084c121c021305570084c0d1c02130c210084c1a3406950105840c8041618b20105819780416085201058053804160f1e010584c4804160592010585dc804160e160870807bc121c01ef034d007bc0d2401ef0345007bc0d0401ef0c4f007bc1e9401ef033b007bc0df401ef033f007bc1e1c01ef0343007bc0dec01ef0c59007bc02ac01ef03d5007bc0f4c01ef0161007bc058c01ef009b007bc0dfc01ef093f007bc0c5c01ef0407007bc140c01ef013103054026e090e009b86278026e0016009b82cd82a0a006304870018c0d34006303490018c0d14006303410018c0cf40063061d0018c155c006300ad0018c286c00630c4f0018c1e9400630031004dc026c01ef019f007bc263401ef00e9007bc130c01ef059d007bc0a1c01ef0265007bc1cec01ef009f007bc010c01ef00ab007bc192401ef071b0436403a6143600e98627803a60f4a00e98041803a601d200f7819d803de0a5a00f7824f803de0b8600f78013803de0e7600f7840e803de0d1a08708074c313c01d300830074c121c01d3034d0074c0d2401d303450074c1e9401d3033f0074c0e0401d303430074c0d1c01d309ff0074c22e401d30aaf0074c0d2c01d304990074c166c01d3005d04b04026e1036009b86278026e0f4a009b804d803a606ae00e98034803a6068600e9809e803a6067e00e9819d803a60a5a00e98297803a6003600e9824f803a60b8600e98198803a6004e00e9804c803a60e7600e98346821c2015b0a490056c1f9c015b07e90056c14bc015b094b0056c0cec015b0343019f400c6090e003181a6800c60692003181a2800c606820031819e800c60c3a00318627800c60f4a00318018802b6033e00ad84c6802b6133200ad8127802b6085200ad8137802b6056200ad8152802b613fe00ad845c802b6116a00ad8308802b6010e00ad824c802b606c600ad802e8177a006304870018c0d34006303490018c0d14006303410018c0cf40063061d0018c026c006303570018c00c4015b00690056c14bc015b03430056c0cfc0675009b86278026e0f4a009b834e8026e0bda009b82f78026e0c9a009b83538026e0736009b83198026e0e76009b84388026e0156009b82228026e105a009b80518234a006304870018c0d34006303490018c0d14006303410018c0cf40063061d0018c00c401370173004dc313c013707a5004dc205c0137019d004dc05e401370357004dc0bd401370069004dc0d0c01370429004dc0cfc0137078f004dc272c0137033b004dc10b40137052d004dc18cc0137070f004dc029c0137032f004dc02b4013700ab004dc026c01d307170074c2afc01d3081d0074c1a3410e1009b83c78026e067e009b82138026e0f3e009b818c8026e1602009b83058026e1096009b84c28026e02ca009b83068026e0d7a065c8034c121c00d305570034c313c00d307a50034c27fc00d30a810034c29dc00d3063302cd400c6090e003182ab800c6189e003183d2800c60062006981ab801a600ca0069819f801a6067600698296801a613b600698319801a605fe00698005801a612c600698385801a60b6a00698220821c200cb034d0032c0d2400cb03430032c0dec00cb078f05e0400c605c2003180b9800c6090e00318627800c60f4a0031834e800c60bda00318326800c617760031844e800c60d4e00318021800c600aa00318055800c6073600318366800c618f2003182d680e5a004b034d0012c0d24004b03450012c0cfc004b03810012c0d0c004b079105e04001600020005840c80016102e000586278001602f20005800280096011600258012800c60f8e003180188019602f6006580348019600ca009b806e8026e013600e980e0803a6038600e9848e803a6174600e985c6803a60fa200e98074803de163600f7857d81eca01d304cd0074c0cf401d303410074c0d1401d303490074c0d3401d3039f0074c231401d301a50074c247401d301cd0074c184401d307a30074c073c01d30b890074c2b8c01d3011d0074c027401d30adf0074c0e9c01d309f70074c13e401d300f101d44026e013600e98627803a600ca00e98034803a602f600e983d1803a60a7e00e98000803a6103200e9840b803a60f9e00e98074803de0f1a00f78483803de119600f781d3803de01de00f781cf803de089200f7807b80416068a01058477804161286010580588041602060105808d8041606a60105856680416018a01d68081c0e7c020704490081c2a5c02070a2501a9403de189e00f78032803de02f600f7840c803de02f200f781a0803de0bf600f781bf803de123a00f7858d803de15f607b28077c313c01df00650077c05ec01df033b0077c0cfc01df03430077c05e401df034d0077c0d2401df03450077c0d0401df05fb0077c0dfc01df0ba3062a403a6189e00e98041803a60f9e00e983d1803a60a7e00e98000803a6103200e9840b803a6033a00e98023803a6068200e981a2803a6069200e98477803a6121600e981a6803a6073e00e98224803a606ae00e9808e803a601d200ef84db803be12d600ef83c8803be119600ef81d3803be128600ef854c803be016200ef834d803be013a032a8074c0e7c01d304490074c0d5c01d3011d0074c1e8c01d306910074c02c401d300f10074c03fc1869009b86278026e00ca009b80348026e02f6009b829f8026e0002009b80728026e0692009b81a68026e073e009b82248026e01d2009b81ab8026e023a009a8074c05ec01d308190074c313c01d301790074c1e3401d309990074c076401d301e70074c247401d30b1b0074c2bec0f65) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x93f0087c2e8c1871010b82438042e069a010b81a48042e0aae010b86278042e0f4a010b81378042e054a010b82148042e06f6010b80438042e068e010b84ff8042e067e010b81a58042e0676010b83468042e16060c30807bc000401ef0005007bc00c401ef0487007bc0d3401ef0349007bc0d1401ef0341007bc0cf401ef061d007bc155c01ef00ad007bc313c01ef07a5007bc03dc021704c30085c1674021702870085c18cc0217086d0085c21a4021700ab0385403de143600f78627803de0f4a00f78000803de02f200f7807b8042e1036010b80418042e020a010b81a18042e067e010b819d8042e0856010b82968042e0e42010b824f8042e085a010b84a68042e00ba010b80588042e1746) (ReplayFast.packedGroup 2 0x87c313c021f00830087c121c021f034d0087c0d24021f03450087c0d04021f05570087c286c021f07a50087c0004021f01790087c0d1c021f09ff0087c22dc021f08b50087c24f4021f034b0087c0d44021f05ed0087c1a94021f05a10087c2bf4021f01190087c166c021f068d0087c1d84021f05c70087c0dfc021f))))
def a13 : List (Nat × Nat) := [(2,0xf007203801a809e04802100c2010), (18,0xed66b02fc83fc0c205e01b00b4052020), (24,0x1fe0f807803901c00d404f027012007003080c0052011), (50,0xed66b031a83fc0c205e01d00b4052020), (52,0x32e83c013808003c81c00c205e01800a4040011), (77,0x65d08803c0138070016808002200d), (86,0x70207002780c205f), (116,0xf007002d81380700308178076030014808003e011), (119,0x35817441f20f007203801bc09804802100e2031), (123,0xf807803901c00d404f027012008404001c00c2030), (129,0x6b132f85801f208003081780a0020), (130,0x65d07803801a809c04001c00c205e01d808003e011), (132,0x1974ba00f004e024010007003081780a0030), (133,0x8003c01740b604f01c00bc05001d00c0040011), (135,0x19741f00f007203801a809c04802101020700308178076030014008003e011)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xab6804bc0d0c012f0427004bc313c012f0083004bc155c012f07a5004bc025c016f0027005bc1ab4016f043f005bc29a4016f089d005bc1fcc0839009781a18025e067e009786278025e084e009780218025e0856009783c38025e0676009780418025e0f4a009780bc8025e16d6009781ea8025e07a60097864c8025e14da009780b08025e02c6009783f28025e0fc6009780398025e129e009783268025e0b420097808c8025e013e009781788025e06a6009785288025e095e009780088025e110a009780b8825c2008700390021c025c008700270021c010c016f060903564025e0072009780418025e0f4a009785b58025e07aa009785368025e08d60097802e8129200e30c4f0038c020c00e304870038c0d3400e303490038c0d1400e303410038c0cf400e305570038c286c00e307a50038c0d1c00e309ff0038c22dc00e308b50038c24f400e3034b0038c0d4400e306a50038c168400e30afd0038c1a3400e3033b0038c0e0400e302e30038c1bbc00e309550038c013400e309570038c017400e3054f0038c30540ae1002180188008602d6002182ab80086015a0021824380086069a002181a480086068a002181a080086067a002180028008614360021800080086102e0021862780086016e00218038800860042009784a88025e0b3a0097819d8025e067e009781a18025e18b2009785298025e0156009784398025e15060c368010c05ac00430a1b0010c313c004307a50010c020c00430be50010c03dc004303430010c0cfc0043033b0010c14e4004300970010c1a34004305a30010c1a3c004306970010c1914004306950010c227c004302f70010c0274004303f30010c0cc4004306710010c02c400430021008bc21140c35009781a18025e189e009780418025e0f4a009784848025e0226009784b18025e012e0117804e8045e0f26011781ab8045e131a011785e68109a022700b10089c02ac02270b6b04f9403de189e00f78041803de090e00f782ab803de143600f783d2803de18b200f78559803de016200f783af803de087e00f784228252a00e305570038c313c00e307a50038c01c401ef0951007bc167401ef0287007bc0cec01ef033f007bc0d0c01ef09ff0540401c602e6007180b5801c6189e007183d2801c6103200718041801c601ee007185f2801c606860071819f801c606760071853e801c60cf60071829c801c6084e007181ea801c605e6007183c8801c600e2011380558044e17e60096805bc00c4016f0557005bc02b4016f0487005bc0014016f0a1b005bc0004016f0819005bc313c016f0113005bc045c016f0951005bc1674016f0259005bc09bc016f033b005bc2624016f033f005bc0a24016f0343005bc22f4016f09ff005bc22d4016f0a53005bc02ac016f00b70090c21bc024302270090c32dc04f5011780898045e02d6011786278045e0f4a0117840c8045e102e011780bc8045e022e012181a18048608520121819f804860f1e012184c48048606760121821580486012e0121819c8048601620121805580486016a012183238048607aa012181e98048602c2012180908048e0d1a012382b48048e066e012382958048e0bfe012385ad8048e0e2e012381b98048e051a012384518048e0cde012384388048e162a012384a2810b2024303430090c0cfc0243042b0090c0cec02430a6f0090c2d6c024307170090c2b0c024304270090c10b40243094d05cf4045e0f8e011782438045e069a011781a48045e068a011781a08045e067a011782ab8045e189e011783d28045e033a011781a38045e13fe0117849e8045e18b2011781a58045e06a2011780588045e01560117805a8045e016e011780788045e0716011782f68045e0d4a011782268045e0b42011781ea8045e07a6011781668045e08ba011782948045e022a011783468045e0ec2011782b48045e06760117819f8045e06f6011783c78045e1372011781878045e022e012185f280486106e012184ef8048600220372808bc0d24022f0345008bc021c022f0b55008bc0e04022f0373008bc228c022f009d008bc0bdc022f05b1008bc0d6c022f04ad008bc0654022f030b008bc209406e10115845a8045610de011584328045608a60115816b826a2022705570089c313c022707a50089c044c022b0951008ac1674022b0287008ac0cec022b033f008ac0d0c022b09ff05404044e02e6011380b58044e189e011383d28044e1032011380bc8044e01ee011381a18044e08520113819f8044e13120113804b8044e0156011381ea8044e0cf6011385ad82f92012f0557004bc313c012f0963004bc0cbc012f0187004bc062c012f0bed004bc228c012f009d004bc025c022702c90089c02940227063f04384043e0686010f819f8043e0162010f80558043e07aa010f81e98043e0cf6010f85ad829ba01ef0487007bc0d3401ef0349007bc0d1401ef0341007bc0cf401ef0c4f007bc1e9401ef0347007bc316401ef034b007bc02ac01ef08ed007bc269c01ef068d007bc15c401ef033b007bc2d5417c9003182ab800c6015a00318243800c6069a003181a4800c6068a003181a0800c6067a00318002800c6143600318627800c60f4a00318000800c60c3a0031807b800c6033e003184c6800c6133200318085800c60062010f82978043e0986010f82ce8043e050a010f81328043e0676010f83088043e0102010f819f8043e06c6010f81a18043e068e010f84ff8043e116e010f845a8043e1656010f81a58043e00b6010f84f380e2a006300050018c286c006305570018c02b4006304870018c0d34006303490018c0d14006303410018c0cf40063061d0018c03dc0063019f0018c00040063098d0018c26640063010b0018c00c4021f0c4f0087c1e94021f08190087c205c021f01790087c020c021f010f0089c0d0c02270c1b0089c0cfc022707950089c0cec0227042b0089c14b4022707210089c127c0227042d0089c2534022700270089c2e8c02270b1f0089c1a74022705a30089c04641871) (ReplayFast.packedGroup 3 0x5786278015e0f4a005780418015e00e2005781a18015e067e005782138015e06760057804b8015e0d3a005783468015e0b46005783478015e0d2e005783228015e0d2a0057844f8015e02320057804f8015e05e2005783088015e06a6005781b18015e0072005783b08015e0f0e0057802b802de004e00b78323802de087e00b785348117a00af0849002bc0d0c00af033f002bc0cec00af0427002bc020c00af07a5002bc05e400af03d5002bc0f4c00af0161002bc058c00af0a51002bc216c00af04af002bc153c00af0011002bc19c400af0871002bc05c400af04ab002bc015c016f0073005bc1afc12e100398178800e6007200b782c2802de0ad200b7819b802de0a5600b78388802de01d6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xc4f0010c1e94004300010010c008400af019f002bc263400af0999002bc042c00af00570038c254400e3059d0038c0a1400e302650038c0cec00e306110038c020400e3033f0038c0d8c00e303430038c0d1c00e309ff0038c22dc00e308b50038c0d2c00e3038b0038c279c00e3005b0038c024400e303d50038c045407a5005780b58015e1436) (ReplayFast.packedGroup 0 0x4300310010c155c004300ad0010c121c004300050010c286c0043))))
def a14 : List (Nat × Nat) := [(16,0x7c03c01c80e006a02781200840380184060020), (24,0x7c03c01c80e006a027813809004201c00c2030), (28,0xba055505b02040f205e01f00dc06002f014808003e011), (33,0x15500bc05001d80dc06002f014808003e011), (135,0x32e15502c20d405702a013c09d04801780a0030010007c02200e), (137,0x2aa058410806102800f807603000f806402200e), (138,0xd6065d2aa05382200840370178060020008803801a009)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x310020c0a7c0083024f0020c0a54008303170020c247400830ba30020c0c04008300a70020c238400830ae10020c0e4c008302390020c1ecc008301910020c100c0083056b03ff400c60002003183c8800c61056003183c1800c6063200318631800c6076a0031835e800c60c1a003180ab800c6130a00318364800c60c16003182b3800c61222003182d980a3a004305570010c02b4004304870010c001400430a1b0010c313c004307a50010c0004004308190010c05e4004300210018c065c006307c50018c1e34006308210018c241c006309990018c05f4006300310020c14bc0083059d0020c0a14008302650020c09bc0083033b0020c18440083033f0020c0d8c008303430020c0d1c008309ff0020c22dc008308b50020c0d2c0083038b0020c17b4008309e70020c016c0083007f0020c024400830041003cc1f1c00f30061003cc05b400f30c95003cc2cbc00f30315003cc270c00f30c33003cc1dec00f30685003cc06a400f3025b003cc1ecc00f302fd003cc1b7400f3016904644018607aa0061808a80f4a0083052f0020c0cec0083033f0020c0d0c0083034d0020c0d24008303450020c0d040083033d0020c187400830b2b0261400c6000200318010800c61042003180be800c60f1a003184cc800c6103200318483800c60f8a003182ab800c6015a00318002800c6143600318627800c60f4a0031840b800c602f200318019800c6021600318018801060082006181a180186067e006182138018606760061817180186009e006185798018600be006182fa801860a720061824b8018610ee006181778018600ba006180398018600fa006180b08018600da006185148018600de006180ca80186097e006180b880186077a0061817e8018612e2006180cc80186008a0078802fc05cc00bf0315002fc1f4400bf08cb002fc1a1400bf094d002fc1ecc00bf02f9002fc232400bf0169002fc163c00bf007d036e4013e0676004f86278013e02f2004f853e8013e186608ca8020c05ac008300330020c20840083017d0020c2064008309070020c121c0083034d0020c0d24008303450020c0d040083033d0020c155c00830a1b0020c313c008307a50020c0d1c008309ff0020c22dc008308b50020c24f40083034b0020c0d44008306a50020c2bf40083068d0020c0cec008303810020c0104009f07610027c2bcc009f04bf0027c24dc009f09550027c00fc009f03f50027c13cc009f005d0027c0044009f0c1502b840106090e0041845a80106189e004184ff801060066004181a6801060692004181a28010606820041819e801060f4a0041824c801060ba20041802e80106182a05708018c001400630a1b0018c155c006300ad0018c0004006308190018c0084006309070018c1e34006309990018c00cc0063010b0018c20840063017d0018c205c00630c4f0018c03a4006300310020c0d0c00830c1b0020c0cfc0083033b0020c10ac008307210020c10b40083094d0020c0c5c00830b1b0020c118c0f650031840c800c6120e00318019800c601d200318410800c602fa00318243800c6069a003181a4800c6068a003181a0800c60aae0031850d800c6189e003183d2800c6068e003184ff800c6116e0031845a800c6069600318352800c615fa003182cd800c60d1a003183b0800c60b86003182e3800c60a82003181bf800c6127e0b1a8010c121c0043034d0010c0d24004303450010c0d04004300050010c286c004300010010c00c4004307c70010c00840083016d0020c15fc008300330020c32540083033b0020c0a1c008307950020c0cfc00830b2f0020c0d0c0083004f0020c09bc0083005f0020c0df400830c370020c01840083098d0020c067c00810061813780186189e006180228018606760061819f801860686006184ff80186090e006183d28018604ca006180408018605c6006184ac801860dde0061803f8018612aa0061806f80186126e02888020c09bc00830c4f0020c0114008304870020c22e4008303470020c0d2c008303670020c17b4008302850020c1844008303630020c0b340083093d0020c22d4008309ff0020c0c540083059d0020c1e94008308190020c205c008307910020c1354008309b70020c159c008303350020c0c3c008300610020c0f8400830041004bc025c014b09550052c03ec0929006183e3801860aae006186278018600c200a5807e8029608ae00a5835c8029604f600a5827d80daa012f0791004bc1e94012f02d3004bc0104012f03eb004bc0dc4012f0163004bc26040739005f82438017e0676005f819f8017e0686005f845a8017e116e005f86278017e13fe005f83e38017e0f2a005f85978017e050e005f81428017e043a005f81a68017e0692005f81a28017e0682005f80bc8017e02e6005f817a8017e078a005f80388017e04ca005f80408017e05c6005f86368017e00be0097803a8025e0e360097832c8025e04ee009780b2820c200e3079105ac4013e0042004f82bf8013e0676004f819f8013e0686004f81a38013e0696004f82f68013e02da004f80008013e0062004f83e38013e000a004f864a8013e0f2a004f85978013e0066004f81438013e0aae004f80568013e090e004f81a68013e0692004f81a28013e1436004f86278013e0f4a004f840b8013e033a004f80bc8013e1332004f84c98013e1372004f80cf8013e04ca004f802b8013e04b2004f82398013a00af0819002bc262400af09c3002bc0c5400af07c7002bc205c00af0b8d002bc2a8c00af07b3002bc269400af0827002bc1f4c00af07d9002bc0ecc00af031303e14013e090e004f845a8013e069a004f81a48013e068a004f81a08013e067a004f812a8013e0a4e004f819b8013e062a004f83ca8013e0b3a004f86278013e02f2004f80b98013e078a004f822c8013e06ba004f84268013e030e004f80278015e07e2005780c58015e014a00578343809ea009f0c4f0027c27fc009f00b30027c02d4009f00f10027c0f84009f05830027c013c12a9) (ReplayFast.packedGroup 3 0x9782438025e116a0097845c8025e189e009780438025e0baa009782ef8166a00330347000cc0d2c00330487000cc22d400330033000cc0d3400330349000cc0d1400330c4f000cc05e40033024d000cc0e040033029d000cc029c0033033b000cc2c840033068d000cc057c00330311000cc0d7400330709000cc00640b0d007981a3801e6069600798243801e6116a0079845c801e60aae00798627801e60ec2007982ea80a42008303470020c0d2c008305ed0020c0014008300330020c313c008300210020c019c008300630020c05ec008305570020c02b4008304870020c286c008300010020c2064008308170020c1e440083098d0020c26dc00830bb90020c067c0083030f0020c03fc0083))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5ed000cc001400330033000cc313c00330021000cc019c00330063000cc05ec00330557000cc02b400330a1b000cc1e9400330001000cc205c0033019d000cc1e0c00330999000cc1e3c003309cb000cc067c00330bb9000cc02c400330079000cc025c00330787000cc0064014b03b505974025e0aae009781a38025e0696009782258025e0d4a) (ReplayFast.packedGroup 0 0x330347000cc0d2c0033))))
def a15 : List (Nat × Nat) := [(12,0x19741e00e407003501760b604f027012008403c81c00c201f), (16,0x1e00e4070035013c09004201c00c2030), (24,0x3c01c80e006a02ec16e0b004f027012008403800e8058028), (32,0x19741e00e4070035016e09e04e0240108079038018407401f), (39,0x2fc04001f20f007203801a80a804e82400c203e01b80c003e011), (43,0x7f83e01c80e006a02ec1520a004e8264120084), (47,0x5f808003e41c80d405d02a413a0990420178076037017808003e00e), (48,0x6b032e955029c11004201b80bc050018008002200e), (56,0x7f83e01c00b7056828013a099), (60,0xcba11e07802d815007003080a004001f), (75,0x197423c0f004e01c00c205e01b808003e00e)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x11840d8004601060011801580046003e001183c380046165e001183e88004600b2001181718004600520011857980046097e0011817e8004600da001181198004606fe00118177800460022003d82a7800f60d1a003d8254800f600e6003d81cb800f6007a006e8036c313c00db01790036c2e8c185100298002800a61436002982ab800a6015a00298010800a602f600298627800a600c600298033800a600660029800a800a60f8e0029800c800a6010600298015800a600020029840b800a6003e002983c3800a6165e002983e8800a600b2002980b5800a6090e0029849e800a606a2002981a3800a606960029845a800a61172002981a6800a60692002981a2800a6068200298023800a60b4200298346800a610ea0029846f800a613da00298582800a60eb200298014801b600fa006d85e58255200b30787002cc0d1c00b3034b002cc313c00b309ff002cc121c00b3034d002cc0d2400b30345002cc000400b30819002cc205c00b30381002cc0a7400b3033b002cc0c5c00b3091d002cc2e8c00b3068d002cc326c00b30c55002cc324c00b30adf002cc252400b30bb7002cc182c00b30997002cc0c9c0f85001f86278007e0106001f840d8007e090e001f845a8007e13fe001f80bd8007e0aae001f80568007e069a001f81a48007e068a001f81a08007e1032001f81be8007e0ec2001f81488007e00f2001f86498007e05c6001f80398007e00fa001f80cf8007e1196001f81178007e0bea001f81778007e00de001f80368007e00b2001f801e8007e032a001f81cb8007e077a001f800f8024e033203a48015c1f1c005703470015c0d2c00570c4f0015c27fc0057017b0015c121c0057034d0015c0d24005703450015c0d04005700010015c20640057082b0015c1e7c005707910015c2204005708110015c011c0057068d064940066002a001983e38006602d6001981a38006606960019835280066059a001982f680066090e0019849e8006606a20019845a80066000a0019801980066189e001980108006600ce001980318006602f6001982ab80066015a001981a68006606920019850d800660f4a001980008006610320019807280066008200198346800660b420019800c800ae0056009383c38024e165e009383e88024e10ea0093804e8024e0126009f814f8027e06f6009f81528027e062e009f848e8027e067e009f80438027e1936009f82578027e02e2089a8049c121c0127093d0049c0d44012700210049c05ec01270c4f0049c0014012700630049c019c012700410049c1684012700150049c0d34012703490049c03940127016b0049c0004012707c70049c286c012700330049c155c012708b50049c0d1c0127034b0049c17b4012706a50049c0b340127068d0049c00640127002b0049c1e1c01270b2f0049c21d40127009d0049c0bdc012707d10049c22e4012700ad0049c2064012708170049c0674012701790049c26640127078f0049c26e40127019f0049c2f240127030f0049c12b40127029d0049c063c01270ba30049c2e2c0a41002b81a3800ae0696002b814a800ae00f2002b83c7800ae01620bb8800cc205c0033079f000cc2f1c00330875059740056090e0015849e8005606a2001581a380056000a0015801980056189e001580108005600ce001580318005602f6001582ab80056015a001581a6800560692001581a2800560682001580008005610320015840b800560032001582d0800560f1a0015841080056120e001584cc800560082001580828005601260015804f80056002a002b81da800ae186e002b8296800ae14960538800ac313c002b07a5000ac00cc002b0347000ac027c002b0097000ac01f4002b0073000ac00ac002b0821000ac05f4002b0819000ac241c002b078d000ac0d2c002b05ed000ac121c002b093d000ac0d44002b0179000ac2d94002b04bf000ac2344002b00a9000ac2554002b003f000ac0054016703170059c2c6c0167046303d94005605c60015824380056069a001581a480056068a001581a080056189e001583d2800560496001581bf800560c7200158271800560d1a00158173800560e120015800a801ba013f0821004fc05f4013f0819004fc241c013f0487004fc313c013f07a5004fc0934013f029d004fc170c013f0b1b01b24024e02fa009381a38024e0696009382f68024e090e0093849e8024e06a2009380198024e069a009381a48024e068a009381a08024e0aae009386278024e0f4a0093840c8024e08560093826b8024e0492009383b08024e0522009381478024e00f2009385e78024e07320093817d8024e0036009382e18024e18a6009381718024e00fa009385af8024e00ee009384328024e097e0093807a8024e0ab2009380498252a008300010020c1e34008309990020c121c008308190020c0a7c008302950020c0c5c00830ba30020c2c6c00830c550020c118c0f65001981a3800660696001982f680066000a0019801980066189e001980108006600ce001980318006602f6001982ab80066015a0019824380066069a001981a480066068a001981a0800660f4a001980008006600320041804180106020a004180cf8010602320041804f80106131a004181a980106008200b38052802ce053a00b38125802ce06fe00b3804b802ce11ba00b38039802ce014600b383618252a014b00010052c313c014b01790052c2e8c1871004186278010601060041840d8010600660041824380106069a004181a480106068a004181a0801060f4a004181248010606fa0041814880106051e0041803c8010605f60041800d801060b860041846e8010605c60041803e8010600ee0041814b801060316004180cc80106029203ae800cc0d1c0033034b000cc17b400330005000cc00cc00330c4f000cc008400330067000cc018c0033017b000cc155c003300ad000cc286c003307a5000cc000400330179000cc0104003300190052c0a7c014b02950052c0a94014b0ba30052c025c014b0c390052c02c41789) (ReplayFast.packedGroup 3 0x1983bc800660f0e001982018006615c2001982b3800660f66001982fb8006609b6001983e180066070e060a800ac0004002b0b8d000ac0ed4002b0ba3000ac2474002b0317000ac1de4002b0787000ac2064002b0817000ac313c002b0179000ac10a4002b0999000ac00c4002b0b21000ac1e34002b011f000ac1024002b0407000ac148c002b077f000ac182c002b0823000ac1f0c002b0325039a40046000a0011801980046189e001180108004600ce001180318004602f6001182ab80046015a0011824380046069a001181a480046068a001181a0800461436001183d28004600020011840c80046102e001181a380046116a0011849e800460696001181a880046002a001183e3800460032))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb8d000ac2e8c002b091d000ac0c5c002b0779000ac1e1c002b0343000ac0cfc002b033b000ac2064002b0817000ac313c002b052d000ac0ed4002b0015000fc206c003f0083000fc0bec003f049f000fc01f4003f0019000fc109c003f02e3000fc18c4003f0175000fc1624003f0395000fc1ecc003f065b000fc25240f850019848e80066062e) (ReplayFast.packedGroup 0 0xac0004002b))))
def a16 : List (Nat × Nat) := [(8,0x19741e00e4070035013c09004201c00c201f), (10,0x19701e00e407003501600ad054827813809004201c00bc02c014008003e00e), (12,0x3b81c80de06a034016e0b005682a4132084), (32,0x65d07c83c01c80e006a02c012008403800e8058028), (54,0x6b032e83f01f20f007003781600ad0548260120084), (82,0x3b583c01c80e006a02c015a0a904e024010807c)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x10006c2064001b08170006c0674001b082b0006c1e44001b098d0006c2204001b00950006c0074001b03450006c0d04001b033d0006c0084001b000d000cc020c00330029000cc00f4003300190015c30ec00570a8d051940066189e0019800080066033a001980028006614360019800880066131a001983c880066012a001980358006600660019840c8006610560019844080066003a001981a28006606820019819e80066001a0019801e8006600520019801080066102e001980158006606fe001981be80066174600188015c020c005700330015c01ac0057052d0015c2b9c1859000d8010800360022000d862780036000a000d8035800360066000d8000800361032000d8415800361102000d800e800360f9a000d840b80036001a002b8015800c606f60031819f800c608560031801880106085a004185d180106171a0041800c80ed2005700010015c0044005707910015c02540057082b0015c313c005700050015c01ac005707a50015c318c0057002f01da4008600220021862780086000a0021803580086006600218000800861032002184158008611020021800e80086068a002181a080086067a002183c880086012a002184c6800861436002180ce800860056002180b98008600420041804180106007a0041849f801060a5a004185468010615ce00418616828ca007b0083001ec00cc007b006b001ec1e84007b07a5001ec2f9c007b04f1001ec25ac007b06fd05384008600220021862780086000a0021803580086006600218000800861032002184158008611020021800e80086068a002181a080086067a002184c6800860f26002183c880086012a002181a3800860696002183e6800860f420021850d800860f4a00218010800f60db6003d8018800f6067e003d81bd800f60172003d8017800f613ca003d8432800f6019a003d836a800f608ce003d8451800f606ae06608018c2634006307930018c1e44006300950018c20640063082b0018c22040063079f0018c1f34006300330018c313c0063006b0018c1e8400630a1b0018c205c0063033b0018c14b400630c6b0018c2b4c006304490018c30bc136d002b8008800ae189e002b8002800ae00d6002b8019800ae0002002b840c800ae1056002b8440800ae003a002b81a2800ae0682002b83c8800ae012a002b83e6800ae0f42002b850d800ae02f2002b81e2800ae02ee002b8010800ae0106002b8014800ae127e002b8296800ae151a002b8599800ae15ce002b851781dc2005300830014c01ac005300330014c20640053082b0014c22040053001d0014c0d14005303410014c0cf40053098d0014c1e4c005307910014c0254005307cd0014c1e84005307a50014c205c005300290015c1124005709b70015c0d5c0057091f0015c2fd414ed00298035800a60f42002981cf800a6150e00298635800a613ca0029806b81aba004300110010c313c004300050010c01ac004300330010c0004004308190010c20ac004308810010c0074004303450010c0d04004307910010c0254004307cd0010c1e84004307a50010c205c0043000d0010c24fc0043094d0010c14b40043033f0010c31ac0043037b0010c1124004300b90010c00bc004309b70010c0d5c00430ab1029c400360022000d862780036000a000d8035800360066000d8000800361032000d8415800361102000d800e80036068a000d81a080036067a000d84c6800360f26000d83c880036012a000d83e6800360f42000d850d800360f4a000d800f800360676000d819f8003606f6000d805c80036005e000d84f280036019a000d8285800360942000d840e800360982000d800682192003f07cd000fc00cc003f006b000fc1e84003f07a5000fc14b4003f0c6b000fc29e4003f03570224400760692001d81a680076073e001d86118007606ae04488008c0014002300010008c206400230c4f0008c121c0023034d0008c0d24002303450008c0d04002300210008c05ec002300630008c019c00230011000ec14bc003b025b000ec0964003b033b000ec30dc003b0ba3000ec0cfc003b0343000ec0074003f07d1000fc3154008d001d8008800760a5e001d819d80076067e001d81a180076068e001d81a5800760bda001d824380076116a001d862780076000a001d80108007600c6001d80008007600ce001d81a6800760692001d81a2800760682001d861b8007602da001d812c800760f0e001d80bd8007604b6001d85d180076123a001d818b800760ef2001d82ce80076067a001d840c80076102e001d80bc800760986001d81da80076014a001d800c800760602001d80538007604ca001d800e8007e1036001f81718007e0102001f83ab8007e072e001f81ae8007e02be001f82fb8007e0da6001f83e18007e0f66001f81c38007e09b6060a800ec0044003b0001000ec205c003b0819000ec0084003b017b000ec313c003b0005000ec019c003b0259000ec018c003b025b000ec2e8c003b0487000ec0d34003b0349000ec0d14003b0341000ec14bc003b0c37000ec0ed4003b0019000ec0994003b033d000ec130c003b033b000ec0cfc003b0343000ec0d1c003b034b000ec17b4003b00a5000ec029c003b08b5000ec05b4003b059d000ec155c003b00ad000ec286c003b0179000ec09bc003b0041000ec2664003b0b21000ec0a1c003b019f000ec057c003b06d7000ec3164003b0709000ec0e5c003b094b000ec02bc003b001d028440046189e00118002800460042001180338004600c6001180bd800460aae00118056800460f4a001180008004610320011840b8004602f200118019800460022001f81a18007e067e001f82c58007e1706001f83c38007e0ef2001f848e8007e1746001f85c68007e002a001f83e88007e003e0029864d800a615be002984a4800a60c16002983e1800a6064a002981938223a003f0001000fc313c003f0179000fc162c003f033f000fc2e0c003f0b8d000fc1f44003f0819000fc20ac003f0881000fc325c18ad) (ReplayFast.packedGroup 3 0xbd90010c28bc0043035702244007e0066001f836d8007e003a001f81a28007e0682001f819e8007e0f9a001f840c8007e1312001f805c8007e13ca001f84328007e019a001f836a8007e08ce001f82088007e0016066a800cc01ac00330033000cc007400330347000cc0d2c003307cd000cc1e8400330019000fc067c003f011d000fc0254003f0999000fc0d5c003f017d000fc0dec003f0449000fc0cfc003f0a85000fc0cec0c51001980b98006600d60019801980066003a001981a2800660f9a001983d0800660f4a0019840c80066003e0019819d80066067e001981c08006606f6001980438006613120019805c80282001b00050006c00cc001b0c4f0006c0044001b006b0006c286c001b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1f83e68007e0f42001f83d28007e1032001f80108007e06f6001f84c48007e0172001f800f8008e13ca0023849f8008e129a002380688008e019a0023806d8008e0a5a002381c08008e0b1e002382508008e0046032e8010c1f34004300330010c01ac004307a10010c0cfc004304270010c0cec004300870010c14b400430a8d0010c31ac0043) (ReplayFast.packedGroup 0 0x19800c8007e00d6001f80198007e003a001f81a28007e0682))))
def a17 : List (Nat × Nat) := [(6,0x32e83c01c80e006a02dc13c09c04802100c201f), (8,0xf007203801a809e04802100e0061), (12,0xcba0ff07c03901c00d405b02c413c09c04001c40c205001d00bc03e011), (14,0xcbe0f80388184060020), (16,0xcba63407c038016c09e04e02000e206102800bc03e011)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x52d000dc2a340037042d000dc170c00370b33000dc00ac00370865000dc0d9400370629000dc046c0037017f000dc31ec06a5000381a68000e0692000381a28000e0682000383e68000e0066000380ce8000e00460003808d8000e0036000382968000e0006003d81bf800f6007a003f81be800fe127e003f861b800fe062e003f858d800fe076a003f823181eca007b034d001ec0d24007b0345001ec0d04007b033d001ec22d4007b0083001ec22c4007b0899001ec1304007b005d060a4000e069a000381a48000e068a000381a08000e067a0003845a8000e0106000380358000e0f4a000380228000e0ea20003852f8000e109e000384328000e00ba0003802d8000e08ce00038001800f6182a076c800dc0b8c003708b7000dc020c0037081b000dc1f3400370033000dc01ac003707a1000dc1e94003702fb000dc006c007b05c3001ec127c007b0865001ec009c007b005d001ec01f4007b008f001ec129c007b049d001ec28fc007b05ff001ec01dc007b09a9001ec00fc007b030701c84008e069a002381a48008e068a002381a08008e067a0023845a8008e0106002383e68008e0066002380358008e0056002382968008e0046003d8404800f60322003d801e8010606fe00418020801660ef2005981be80166127e0059818b80166163607348020c0d34008303490020c0d14008303410020c0cf4008307cd0020c00cc0083006b0020c1e8400830aaf0020c30ac00830c0d0020c0d4c0df9003d8035800f60f42003d8022800f617a6003d805a8297a005700330015c1e8400570c690015400860106002181a3800860696002183e680086006600218035800860f42002183d2800860042003d819d800f60a5a003d824f800f61666003d8013800f601a2003d8315800f60c52003d8452800f6023a03568010c01ac004300330010c0074004303450010c020c004303470010c0d2c004307a10010c0cfc004303810010c01040043003d0010c14b400430b330010c008400b30629002cc047406ad004180358010600660041800e80106068a004181a080106067a00418041801060f9a004183d080106073e004182248010606ae0041808e80106157200418573801060cbe0c98801ec01ac007b0033001ec0074007b0345001ec0d04007b033d001ec020c007b081b001ec0d1c007b034b001ec1f34007b07a1001ec1e94007b08b7001ec22d4007b003d0020c0474008303570020c1124008305e50020c188400830afd0020c01740083049f0335400f6116a003d8035800f60066003d800e800f6068a003d81a0800f6067a003d840d800f60f9a003d83d0800f602f2003d8010800f60046003d8404800f613ca003d80c8800f60f26003d8014800f606fe003d8018800f606fa003d849f800f6166e09268018c0d1c0063034b0018c01ac006307a10018c1e94006307370018c257c10c90029845b800a600d6002983d2800a60ea20029858582192004700830011c0344004700d70011c1abc14d5002183e6800860066002183d08008618d2002185178008618d6002181ab81122003307cd000cc00cc0033006b000cc1e8400330021000cc1e3400330821000cc26640033017d000cc00a40033033b000cc14b4003300190011c18ac00470c990011c2fac004700270011c29a4154d0019801480066067600198296800660042001984108006602fa001983c6800661332001983e2800660032002383e68008e0066002381a68008e116a002381a48008e06f6002382138008e004600318216800c60ef2003183bb800c6076a00318018800f60856003d818b800f61636003d823181eca006308b50018c01ac006307a10018c1e94006307370018c1d0c0063099d0432400ae0f9a002b8019800ae0f42002b8635800ae065e002b8500800ae0892002b805380d4a005300210014c1e34005309990014c10d4005303410014c0cf4005308210014c05f4005300190014c00cc0053006b0014c1e84005307a50014c2064005308170014c0cfc005303810014c0dec005303490014c23140053090b0014c0d340053039f0014c11ec0053051f0014c2b74005304490014c00a40057011b0015c0d4c005703290015c2f0c005703b50015c1854005707b30015c19dc0057013f0015c2bdc0057037d0015c20d40057037f0015c063c0ded002981a4800a6069a00298477800a60f9a00298019800a60f4a0029855c800a602060029864c800a601620029832f800a614d208e28010c0d1c0043034b0010c1f34004300330010c01ac004307a10010c1e940043001d0010c007c0043037b0010c0cfc004304270010c00840053033b0014c021c0053011d0014c14b4005303570014c1124005306290014c0e7c00530b0305544007e0f9a001f80198007e1032001f84cc8007e1312001f80cf8007e0172001f84f28007e019a001f806d8007e0942001f82538007e065e001f847a8007e0fb6001f83cd82192003307cd000cc00cc0033006b000cc1e8400330019000fc1e34003f0821000fc2664003f017d000fc007c0053033b0014c14b4005300290015c18ac00570c990015c2fac005700270015c29a4154d0029819d800a60a5a002983e6800a6006600298035800a60f42002983d2800a6069a0029845a800a60692002981bd800a6084e00298011800a6129a0029839b800a60e86002984ce82192004700330011c01ac004707a50011c1b8c0047000b0011c0bfc0047052b0011c1284004705b90011c0cdc004700270011c15a41555001f821a8007e0682001f819e8007e0f4a001f819f8007e0702001f81bd8007e0692001f84628007e11de001f84858007e069a001f823d8007e0a3e001f856e8007e18da001f802e8007e1576001f85348007e11c6065e800cc0d1c0033034b000cc1f3400330033000cc01ac003307a1000cc1e940033001d000cc0064003f019f000fc0474003f0095000fc2664003f0357000fc0944003f017d000fc0dec003f0449000fc0cfc003f039f000fc0cec003f0629000fc2c0c1551) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x569001ec02ec007b0337001ec12f4007b0af7001ec31ec0f65002b8627800ae0106002b83e6800ae0066002b850d800ae0f4a002b800d800ae0046002b855c800ae1932002b832f800ae067a002b81a0800ae068a002b8462800ae0206002b805a81ba20047047f0011c0e7c004700330011c1e94004704370011c0e040047033d0011c0d140047065f0011c23140047090b054e4006e0f9a001b824f8006e01620bd08001c000400070c4f0001c001400070a1b0001c00440007000d0001c0064000700210001c1e34000700830001c206c000703470001c0d2c000707cd0001c00cc0007006b0001c1e84000707a50001c0d34000703490001c0d1400070003000dc0e040037033b000dc1c840037) (ReplayFast.packedGroup 2 0xfe08fa003f8041800fe0f9a003f8019800fe0a52003f832f800fe06ea003f864c800fe004e0a62801ec0e7c007b0449001ec11ec007b078d001ec313c007b0083001ec206c007b07cd001ec00cc007b006b001ec1e84007b07a5001ec2064007b0817001ec2c3c007b049f001ec2ccc007b00b1001ec18ac007b))))
def a18 : List (Nat × Nat) := [(1,0x35819741e00e4070035013c09c04802100c201f), (12,0x65d07f83901c00d405b027813809004201c40c205001d00bc03e011), (13,0x1ac41c0080030814007c03b010007c03a00e), (15,0xcba0ff07c03901a80bb03881b80c2050018007c02200e), (16,0x32e83fc1f00e005b027813809004201c40c205001d80bc03e011), (17,0x6b12fc82d813806102800ec06c030017807c038011), (20,0x35819742e00f804001c40a003b01780b4040011), (21,0x1ac4cba5f907c83c01c00b604e02000dc06101d80c003e011), (24,0x35819742e00f804001c40a003701780a4040011), (30,0x35883fc1fa0f907803901a80b604201c40c205001d807c03a011), (31,0xd6265d2e902700dc06102800ec06e030017807c038011)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb230039c2c7400e7037d0039c24fc00e708090039c0c5c00e70b1b0039c06440e690067823d8019e0a5e0067819d8019e086e006781c08019e067a006781a28019e0a4e006784778019e15920067819b8019e1066006780558019e0ad20a7a8031c00fc00c7047f0031c11ec00c70c4f0031c001400c700030031c14bc00c7033b0031c0cfc00c703430031c004400c707a10031c31ac00c704490031c12ec00c703ad0031c000400c70a1b0031c008400c7002f0031c206c00c7006b0031c1e9400c7001d0031c167c00c703450031c0d0400c703810031c0cf400c700cb0031c149c00c70b0f0031c0cdc00c705690031c2c8c00c70b1d0031c2bac0079003f8627800fe000a003f8001800fe0a5e003f819d800fe067e003f81a1800fe0022003f83d0800fe18d6003f8224800fe075a003f8000800fe1436003f8010800fe005e003f840d800fe068e003f8035800fe0f4a003f81a6800fe0692003f81a2800fe0682003f81c0800fe0196003f8587800fe06fe003f801f8018e0b3e0063802c8018e08d2006384328018e06ca006383ad8018e06fa0063849f82c6a00b30001002cc208400b3034d002cc0d2400b30345002cc0d0400b3052f002cc0dfc00b3033d002cc0cec00b3033f002cc0d0c00b30a1b002cc313c00b307a5002cc206400b30817002cc0d4c00b3003d002cc2d7c00b305c9026340106065e0041850080106014e0352801fc313c007f0001001fc0014007f0a1b001fc0044007f0003001fc0084007f002f001fc1e94007f034d001fc0d24007f081b001fc14bc007f033b001fc0d14007f0381001fc032c007f0b0f001fc0d04007f033f001fc0d0c007f07a1001fc31ac007f0449001fc01ac007f000d001fc00f4007f0481001fc035c0a2d003d81bf800f606fa003d849f80292005f052f0017c0cec005f033f0017c0d0c005f006b0017c1e84005f07a50017c00ac005f019f0017c0254005f09990017c05f4005f021b0017c094c005f02710017c10d4005f037b0017c097c005f06110017c0d04005f03490017c2314005f08ef0017c242c005f033d0017c0d34005f08330017c149c005f039f0017c0cdc005f05690017c2aec0a95002b8297800ae0676002b819f800ae0686002b8035800ae0f42002b8635800ae0976002b8015800be0f1a002f84cc800be0436002f821a800be06f6002f81a0800be0692002f8477800be067a002f81a6800be1066002f8293800be17a2002f819b800be0156002f82b482a420057052f0015c0cec0057033f0015c0d0c005707a10015c31ac005704490015c0eb40057006b0015c205c0057019d0015c00740057059f0015c0dec0057078f0015c272c0057000d0015c11fc00570a410015c036c09e900218001800860a5e0021819d80086067e002181a180086189e0021800280086002200218035800860f420021850d8008600020021840c800861056002183c88008611020021804a800860042002b8011800ae0c3a002b801a800ae067a002b829d800ae0682002b81a2800ae0692002b802880d320047052f0011c0cec0047033f0011c0d0c004707910011c0254004708190011c20ac004708810011c26340047006b0011c1e84004708170011c0074004703450011c0d040047033d0011c130c00470c6b0011c0eb4004704490011c167c004709b70011c00340047047f0011c2934004700db027a40086000200218001800860a5e0021819d80086067e002181a1800860022002183c880086012a0021841580086189e002180028008600d60021850d800860f4a002180108008e0c3a0023801a8008e006e0023819e8008e0482002381108008e0682002380178008e068a002383f38008e0fd208f08010c14bc0043033b0010c0cfc004303430010c1e44004300950010c20640043082b0010c22040043006b0010c1e84004308170010c06740043001d0010c0d140043037b0010c0d040043033d0010c130c00430c6b0010c0eb4004304490010c167c004309cb0010c00340043047f0010c2904004300db027a4003600d6000d83d08003608d2000d86348003610ca000d804c81a8200070c4f0001c0014000700110001c01ac00070a1b0001c1e94000700010001c00cc000707cd0001c000c001b03430006c0cfc001b033b0006c14b4001b00190006c109c001b00870006c002c001b04290006c1c84001b049f0006c009c001b005d0006c129c001b0a3f0006c2264001b01610006c05c412dd000b80438002e0f9a000b80198002e00d6000b83d08002e0f4a000b840c8002e102e000b80ce8002e1332000b83c78002e1312000b80cf8002e0f1a000b80068002e0942000b82538002e18ee000b80058008602c2002181ab8008601ce0b30800cc0d0c0033033f000cc0cec003307cd000cc00cc0033006b000cc1e84003307a5000cc206400330817000cc1e440033098d000cc067c003300190010c10a40043013d0010c0bec0043049f0010c2ccc004300270010c01f4004300b10010c034400430c770010c19cc0043032f0010c2024004300f904db40066131a001983c980066033e0019840c80066105600198440800660f22001983e680066006600198035800660f4a0019840b80066033a0019818c80066001a0019825080066094e0019800580066085a00198580800660c16001984c280066029e001983068006608260019835e819ea001b006b0006c1e94001b00ab0006c0334001b032f0006c0fcc001b08070006c028c001b00a70006c31e4001b09cb0006c0e2c001b04490006c116c001b04410006c0d640c09000386278000e000a000380088000e00d6000383d08000e1436000380008000e001a0003800c8000e0106000380108000e000600238011800ae0676002b8296800ae0c560b328011c0e7c004704490011c00cc00470c4f0011c01ac004707a10011c286c004707a50011c00ac0047011b0011c0d4c0047003d0011c008c007f003f0020c0cf4008303410020c0d14008308c50020c23bc008306e90020c01741549) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x59819d80166189e005981a6801660692005981a2801660702005980318016600b203568031c0d3400c703490031c0d1400c703410031c0cf400c7052f0031c0cec00c7033f0031c0d0c00c707a50031c303c00c706210031c016c1655003f8627800fe0002003f8002800fe1436003f8008800fe0006003f8010800fe005e003f8297800fe0676003f819f800fe0686003f8035800fe0f42003f83d2800fe18d6003f825d800fe007e0063823d8018e00c600678033801ce00e6007781a0801de068a00778462801de11de00778564801de016a06e88039c1e9400e708210039c05f400e70b0f0039c206c00e7052f0039c01ac00e7033d0039c0dfc00e705270039c1de400e703370039c15a400e7) (ReplayFast.packedGroup 2 0x3d81a9800f6189e003d83d2800f6161e003d840d800f60a5e003d83d0800f61436003d8000800f61032003d81bf800f6007a0067857b8019e0e6e006782b982c9200c704490031c14bc00c7033b0031c286c00c70c4f0031c10dc00c703810031c0cf400c7003d0031c0d1400c705270031c231400c7090b0031c0cdc00c705690594401660a5e))))
def a19 : List (Nat × Nat) := [(1,0x1e00e4070035013c09c04802100c201f), (5,0x5f807f83901a80bb03881840a0037017807c03a011), (6,0x358197410007d03c81c40c2050017808003a011), (12,0xcb80ff072035016e09e04801c40c2050017807c03a011), (16,0x1e00e4070035016e09e04e0240108061), (17,0x1fe0e4070035016e09e04e01c40c2050017808003c011), (21,0x3fc1c80e006a0278100071030814007402f010007803a011), (23,0x7f83901c00d405b0278108071030814007402f010007803a011), (30,0x3b597e81f20f007203801a809e04e024010807c03880f8076037010007803a011), (31,0x7803901c00d404f0270120084040018404001d), (32,0x76b0b003e410006102f014004001d), (44,0x6b007803901c00d405d02d813c09c04802100f807803700f806002c010007803a011), (49,0x1d58e060f007203801a80b604f027012008403e01b807c03601800b004402000f0074024011)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6e88031c18ac00c7033b0031c0cfc00c707cd0031c10d400c7037b0031c0d0400c701030031c0cf400c700b10031c153c0d3d0059823f80166073e005983e680166006600598035801660f42005983d280166086e0059819e8016600b2006380318019e0676006781c08019e068a006784628019e11de006784858019e02060067854e8019e01620067852d81a7a00c707cd0031c00cc00c707a50031c18ac00c70a8d0031c14e400c70c990031c223400c70027052d40166084e0059821a8016606f6005981c08016611de005984858016606760af0801fc0e7c007f0449001fc1f34007f0033001fc01ac007f07a1001fc1e94007f001d001fc0d5c007f0345001fc0d04007f033d001fc00fc00b30087002cc2f9400b30ab9002cc326400b3069f002cc153c00b3009d002cc02c413ed003f81a2800fe0f9a003f8019800fe0702003f8213800fe0676003f81bd800fe0106003f85f2800fe151a0a32800fc0d1c003f002f000fc1f34003f0005000fc00cc003f0003000fc313c003f0011000fc01ac003f07a1000fc286c003f07a5000fc0004003f0179000fc0d34003f0349000fc0d14003f0341000fc007c007f078d001fc2084007f0999001fc05f4007f0be5001fc0084007f033b001fc0cfc007f0381001fc0dec007f003f002cc112400b300c1002cc0dfc00b300c5002cc0d4c00b3091f002cc219400b30365002cc05fc00b3075b002cc087c06f9003f819d800fe067e003f8019800fe00d6003f83e6800fe1042003f80be800fe17ca003f83c6800fe1332003f81a6800fe0692003f81a2800fe0682003f819e800fe068e003f81a5800fe0f42003f83d2800fe151e003f801f801660c42005983308016600ba054e801fc1e34007f0999001fc0d34007f0349001fc0cec007f033f001fc0dec007f0033001fc01ac007f07cd001fc2084007f017d001fc2f94007f0345001fc0d04007f07a1001fc1e94007f00c1001fc0dfc007f00c5001fc0d4c007f091f001fc22f4007f0865001fc036c007f075b001fc2e4c06f9002183e680086006600218546800860a720021801e82a22003f034d000fc0d24003f0345000fc0d04003f033d000fc0d1c003f034b000fc00bc003f07cd000fc0014003f0033000fc000c003f0c4f000fc0044003f006b000fc1e84003f0a1b000fc1e94003f0001000fc007c00430021001fc1e4c007f0a37001fc05f4007f0be5001fc00f4007f033b001fc0cfc007f0381001fc0dec007f0085001fc0d5c007f0449001fc1884007f0a8f001fc0174007f054f0330400f60f9a003d8019800f6151a0c468017c0014005f00330017c313c005f00110017c01ac005f07a10017c286c005f07a50017c0004005f08190017c205c005f082b0017c1e44005f098d0017c2204005f019f0017c1e4c005f002f001ec0084007b039f001ec11fc007b0449001ec26dc007b0357001ec2a6c007b00db027a400be0002002f84c6800be033e002f840c800be1056002f8440800be0f9a002f8002800be0066002f8001800be189e002f8008800be00d6002f83d0800be1436002f83d2800be033a002f81a1800be067e002f819d800be005e003d8041800f617ca003d829c800f61146003d801e800fe006a003f8215800fe1942003f8285800fe0892003f8066800fe0a2e0356801ec0cfc007b033b001ec067c007b006b001ec1e84007b07a5001ec05e4007b0751001ec13c4007b0b13001ec21c4007b096b0314400d602e600358000800d6103200358415800d6110200358216800d6129a0035866f800d617460b888017c0d0c005f033f0017c0cec005f07910017c1e7c005f082b0017c10a4005f0c0b0017c0c64005f05390017c1c0c005f060d0017c0544005f093b0017c310c005f09d50017c05c4005f06130017c0594005f042b0017c19ec005f02f30017c19d408e9002183e6800860066002184f280086019a0021806d8008609420021825380086065e002181f9800860fb6002183cd82192000700110001c001400070a1b0001c0004000708190001c205c00070c4f0001c05e4000700030010c14bc0043033b0010c0cfc004303430010c0084005f002f001ac05b4006b061d001ac00d4007b0037001ec0cf4007b023f001ec0884007b0341001ec1e54007b0345001ec0d24007b034d001ec0e7c007b0449001ec00f4007f019f001fc046c007f011d001fc0254007f0247001fc0914007f0329001fc2c9c007f0615001fc1ecc007f0677001fc2bdc0789003d830e800f6067a003d81a0800f6068a003d81a4800f6069a003d81cf800f6118a003d801a800f60486003d8308800f60a76003d8627800f600d6003d83d0800f60f4a003d801e800fe0482003f8040800fe0dd2003f859d800fe01ae003f857780362007b061d001ec0cf4007b0341001ec0d14007b0349001ec0d34007b039f001ec1124007b03ad001ec2314007b0035001ec090c007b0611001ec01ac007b0817001ec0674007b0999001ec1e3c007b09cb001ec1e34007b0a05001ec167c007b00d7001ec03cc007b0bf1001ec0c3c007b0a5f001ec0364007b004902f8400be0042002f8001800be189e002f8002800be0022002f8035800be0f42002f83d2800be0002002f8017800f60986003d811f800f60a76003d8121800f6067a003d8308800f60682003d81a2800f60692003d8462800f611de003d8485800f6003a003d81a6800f61066003d8410800f6073e003d855d800f602fa054a8017c0084005f00030017c14bc005f033b0017c0cfc005f03430017c313c005f00050017c0044005f006b0017c1e84005f0a1b0017c1e94005f00010017c00bc007b081b001ec00fc007b019f001ec046c007b011d001ec0254007b017d001ec2c3c007b0059001ec0e7c007b047b001ec11f4007b047f001ec0eb4007b0449001ec167c007b0353001ec018c007b003d0033c0d0400cf03450033c231400cf08ef0033c1ba400cf08330033c016c00cf00b50033c2aec00cf08cd0033c19fc00cf05430033c200c18f5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1f80018007e189e001f80088007e00d6001f83d08007e1436001f83d28007e003e003f81a1800fe067e003f8213800fe0676003f8043800fe17ca003f853e800fe0bea003f80b9800fe09e6003f841b800fe10ee003f80b8800fe004e003f802e800fe01a2003f80b0800fe0942003f852f800fe1012003f8029825ba003f002f000fc1f34003f0005000fc00cc003f0003000fc313c003f0011000fc01ac003f07a1000fc286c003f07a5000fc0004003f001f001fc0e7c007f047f001fc02e4007f003f002cc208400b3017d002cc2f9400b300590031c2ae400c70c990031c018c00e700670039c2a9400e70ae90039c1fbc00e700b503954019e189e006783d08019e00ba006780688019e10fa) (ReplayFast.packedGroup 2 0x5381a68014e0692005381a28014e116a005380b58014e00d6005383d08014e0f4a005382138014e0702005381bd8014e06760053801f8014e06a6005380d48014e06ae005385308014e15e6005382158014e0e86050a801fc22d4007f08b7001fc0d1c007f034b001fc1124007f05e5001fc18a415f9001f80178007e0f9a001f80028007e0066))))
def a20 : List (Nat × Nat) := [(1,0xf007203801a809e04e0240108061), (15,0x1e00e4070035013c09004202000c201f), (16,0xd6065d2e8038013c09804001840a003e01800bc03e011), (23,0x1e00e4070035016e09e04802100c201f), (26,0x2fc03c01c80e006a02dc15209d04c024010802c), (30,0xcba5d007e838013c09804001840a003e01800bc03e011), (31,0x76a3581974ba00e003701780a003b01800bc04001f), (41,0x6b032e83fc1c80e006a02e816c09d04201f00f007102f014007c036017808003e011), (51,0x6b108f83c010007101d80dc06000e)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x27840c8009e004e002f83c6800be1042002f8483800be1332002f80be800be005e003181cf800c608f60031823e800c60892003180188017606a6005d802a80176068a005d81bd801760682005d81c08017610f2005d819e8017606fe005d82938017600a6005d819b80176098e005d82b4801760b92005d81be8017617320b92802ac231400ab0103002ac036c1409003183c6800c60f8a00318194800c61402003182d5800c601b600318306800c6100e003180a5800c6031e03c08017c0004005f00270017c2084005f017d0017c2064005f09070017c007c005f052f0017c0cec005f033f0017c0d0c005f00030017c313c005f00050017c0044005f006b0017c1e84005f0a1b0017c1e94005f034d0017c0d24005f03450017c0d04005f03810017c0cf4005f002f0018c00c400ab037f002ac014c00ab04c7002ac2f7c00ab05c9002ac036c00ab0b9301be4014e0f1a005386278014e02f2005383e88014e1196005385c6830ca0063052f0018c0cec006308190018c241c0063034d0018c0d24006303450018c0e040063078d0018c26640063033f0018c0dec006308210018c05f4006303430018c01ac006307a10018c1e94006304f10018c0304006305750538400be0692002f81a2800be0682002f819d800be067e002f81a1800be15e6002f861580df2004f001f0013c14bc004f033b0013c0cfc004f03430013c000c004f0c4f0013c0014004f00110013c01ac004f07a10013c286c004f07a50013c0004004f001d0013c0d14004f03410013c0cf4004f00270017c00bc006307930018c26340063090d0018c0e040063017d0018c00c400a7039f0029c11ec00a7047d0029c0eb400a705270029c167c00a703370029c15a400a700e10029c013c008f093f00234013e0f42004f82408013e01ae05168018c14bc0063033b0018c313c0063006b0018c0074006303450018c0e040063033f0018c0dec006303410018c0cf4006303430018c286c006307a50018c00c4009f00330027c131c009f0bdf0027c228c009f00ab0027c036c009f08650027c0f4c009f077d0404400ce0f2600338627800ce00d6003383e8800ce11960033861b800ce008a0033806f800ce00fe0a5e8018c1e84006307a50018c1204006300d70018400be005e003381cf800ce08fe003381d6800ce0892003382cf800ce06a60033854d800ce01b604f48017c0074005f03450017c0d04005f033d0017c14bc005f033b0017c0cfc005f03430017c2794005f00cd0017c036c005f04a70017c0fcc005f0a890017c0584005f01870017c204c098d0027800e8009e068a002781a08009e067a002782978009e06760027819f8009e06860027840c8009e13120027805c8009e13ca002780668009e01b6002782538009e07e6002785448009e02c2002780c38009e102604c6800fc000c003f0c4f000fc0014003f0011000fc01ac003f07a1000fc286c003f07a5000fc0004003f0033000fc1f34003f002f000fc007c004f019f0013c046c004f011d0013c2664004f00530013c0d0c004f04290013c04f4004f033f0013c109c004f033b0013c0174004f09c30013c0154004f01a90013c009c009f06670027c017c009d005d81a180176067e005d819d80176027a005d83e6801760066005d83d28017614fa005d82fa8017609e6005d841b8017610ee005d80b88017600ba006380b08018e11fe06ea8013c0d0c004f033f0013c0cec004f07cd0013c00cc004f006b0013c1e84004f07a50013c059c004f08cb0013c0154004f06970013c1a3c004f06290013c2124004f00630013c009c00ef005b003bc1d0c00ef0647003bc16441299006380198018e0942006382538018e02c6006380b08294200ab08cb002ac0d0c00ab033f002ac1f3400ab0033002ac010c00ab0c99002ac328c00ab094d002ac015400c702f90031c01140a89005983d28016606b200598333801660c0a0059864c8016600b60a288029c00bc00a700010029c007c00a7019f0029c266400a706170029c004400a7011d0029c046c00a707cd0029c001400a700330029c000c00a707c70029c313c00a7006b0029c1e8400a70a1b0029c1e9400a701790029c025400a7017d0029c014c00b3039f002cc11ec00b3047d002cc147c00b30449002cc0d4c00b30357002cc0ca400b300c5002cc2bcc00b307c5002cc16ac00b303c5002cc236c00b3060d002cc2c9c00b3031b002cc061400b3014b002cc04ac00b3051d002cc0f0400b303c7002cc061c00b3018f002cc064400b303df002cc034400b300cd002cc036c00b30837002cc297400b30b6b002cc128400b304a7002cc0cb400b302d1002cc0b5400b30305002cc1ef40705005380008014e003e005380088014e012a005380be8014e068e005381a58014e033e005384cc8014e023a0053808d8014e005e005383e68014e000a005380198014e0006005380b58014e189e005380358014e0f420053850d8014e069a0053845b8014e11720053845a8014e0692005381a28014e06820053819e8014e00a6005980318016600b20077819f801de06f60077803b801f606a6007d80d4801f600e6007d85b9801f6018a007d8579801f614c2007d84f6801f6114e007d802e801f60846007d80228297a00ef0347003bc0d2c00ef07a5003bc112400ef05e5003bc113c00ef0621003bc113400ef0afd003bc14a400ef005d003bc15a400ef0c15003bc153c06e5007381a6801ce0692007381a2801ce0682007381a9801ce018a00738579801ce06fe0073847280df200b307cd002cc00cc00b30a1b002cc313c00b307a5002cc206400b30817002cc016400e7004f0039c2b3406a5006381a68018e0692006381a28018e06820063819e8018e116a0063845b8018e068e006381a58018e0f4a006381ab8018e0892006382f28018e089a0063802c8018e067e006381bd8018e0c420063857e8018e00ba006382b48018e182a006382a7819b200b30449002cc0d1c00b3034b002cc0cec00b30629002cc2c0c1861) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x353002ec0c3c00bb033b002ec0cfc00bb0343002ec1e8400bb09e5002ec03cc00bb00d5002ec0d1400bb0341002ec0bf400bb04e9002ec219400bb0a8b002ec137c00bb0047002ec0b9408f100318415800c611e2003181a2800c606820031819e800c60a5e0031819d800c6067e003181bd800c60e26003184c8800c618ea04c68017c0d14005f03410017c0cec005f033f0017c0d0c005f0c4f0017c1e84005f00010017c2064005f08170017c066c005f07930017c2624005f09b70017c2634005f037b0017c05f4005f03810017c012c005f004f00234009e003e002782978009e06760027819f8009e0006002786278009e000a002780088009e00d6002783d08009e1436002783d28009e0002) (ReplayFast.packedGroup 2 0x318478800c60a5e0031819d800c6067e003181bd800c60f3e0031801882d0200bb001f002ec009c00bb00ad002ec0eb400bb059f002ec112400bb0c4f002ec001400bb07a5002ec286c00bb0011002ec01ac00bb0003002ec14bc00bb07e7002ec1fa400bb08f1002ec00bc00bb))))
def a21 : List (Nat × Nat) := [(15,0xf007203801a809e04802100c201f), (19,0x3c01c80e006a027812008404001840bc020), (23,0x1dacd6065e2e883f41f00f007203801a809d0480210100079038814006000e), (24,0x17809704601a80b704f027410007e03c81b80c205a02b0150074030017808003c011), (25,0xd605fa2e883fc1fa0f005d02d813a09904802100e203e01d80dc050011), (35,0x2fd17441f00f007203801a809d0480210058028), (39,0x100079038814007c03701800bc05200e), (41,0x1fe0f907803901c00d40568274132090), (42,0x1ac4cbe0f904001f40e206102f0140060020), (44,0x17401f80f803e01e00dc05e02800f8076030017808003e011), (46,0x6b007c03c01c80e006a02781200840400184076020), (57,0x1dacd6065d2e883fc1f20e406a027410807c03700ec06e02f)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x345002dc0e0400b700cb002dc013c00b700e1002340126189e0049800080126000a0049850d8012600220049800180126003e0049829780126004e004980b680126006e0049801880126073e0049823f80126075a004982cf80126067a004982638012608fa0049829380126066e0049823d801260ad20049802b801260f8e004983ca80126165e004980198012608920049828f8012606760049819f8012600d6004983d08012610320049840b8012606f60049812f80126118a004984858012615aa0049806b8012601e60049852f8012618da004980be80126136e004981878012617e2004982f88012600920046802bc0c5400af0449002bc1f1c00af006b002bc1e8400af07a5002bc206400af0817002bc067400af0989002bc015c00b709b9002dc0df400b704f5002dc2d5c00b700cd05b5400ce003e00338002800ce002200338001800ce004e0033801b800ce0062003381cf800ce075a003382cf800ce08920033823f800ce02da00338627800ce00d6003383d0800ce143600338000800ce10320033840b800ce0f22003384db800ce09ea00338079800ce0202003380198016e008a005b81a08016e068a005b821a8016e11de005b835c8016e0e5a005b82a38016e11e2005b83168016e1232005b807180ee2008b07c70022c1e7c008b0b2f0022c14bc008b0c4f0022c05e4008b033d0022c131c008b03150022c01c4008b03c50022c0dfc008b04d50022c2ea4008b05670022c062c008b088b0022c0494091d0033840c800ce08920033840b800ce0f22003384db800ce0f3e0033840d800ce13220033818c800ce098e00338381800ce067a00338306800ce06820033849d800ce1886003381a2800ce0c26003385f88088a0063016d0018c14bc0063033b0018c0cfc006303430018c313c0063006b0018c1e8400630a1b0018c1e94006300010018c205c0063034d0018c0d24006303450018c0d040063033d0018c131c006300310019c0e04006700450019c016c0067037b0019c0174006700470019c00cc00bf04f1002fc012c0515005d845b80176068e005d81a58017600d6005d83d0801760f4a005d83ad801760902005d80278017610ca005d806b828f200b707a1002dc206400b70989002dc015c01410045819d80116069a004581a480116068a0045800080116102e004580b6801160062004581c0801160f8e004583ca80116165e0045818a8011606820045819f801160686004586278011600d6004583d08011602f2004580be8011611aa00458065801160102004583c98011600ae004584f28011606fa004581e28011601ae004583ad8011608b20045852f8011606b6004582b38011602ea004583448011602ae0045809481432006307c70018c1e5400630b2f0018c270c006303150018c0d34006303490018c0d14006303410018c0cec0063033f0018c0d0c006303470018c313c0063006b0018c1e84006301790018c231c006300710018c2644006309e50018c0f140063037f0018c0dec006300d50018c1354006300450018c003c006305670018c0d94006307cb0018c13ec006301250018c18340063048d0018c1ea412550027800f8009e0a5e0027819d8009e067e002781a18009e0006002786278009e000a002780088009e00d6002783d08009e1436002783d28009e000200278013800c6033e0031808d800c6023a0031804a800c6131a003184cc800c602fa003180188016e009a005b82248016e073e005b80568016a009b07c50026c2664009b098d0026c185c009b07c70026c313c009b07a10026c205c009b01790026c0d4c009b03290026c2bcc009b00c50026c16ac009b03c50026c236c009b060d0026c2c9c009b031b0026c052c009b098b0026c04ac009b03c10026c182c009b03c70026c063c009b018d0026c0644009b03df0026c034c009b00d70026c18dc009b03d70026c0d14009b04350026c01341231005b82978016e0676005b819f8016e0686005b83d28016e069a005b81a48016e068a005b81bd8016e0682005b81c08016e00e6005b819e8016e0c42005b86078016e00b6005d8048801820063052f0018c0cec0063033f0018c0d0c0063006b0018c1e84006307a50018c00740063059f0018c0d5c006302670018c0d14006303ad0018c1884006303410018c0e7c006300ad0018c016c006300910018c0cf400630c0f00304009e003e002782978009e06760027819f8009e0686002780018009e189e002780028009e0022002780358009e0f42002783d28009e00020027840c8009e102e00278013800c60fce003183f4800c6015a00318478800c6097600318224800c6068a003181a0800c6067a00318293800c6066e00318018801760f1a005d841080176120e005d84cc8017602fa005d81c08017606f6005d802e8017e08f6005f84198017e0ad2005f83f78017e0fe6005f85398017e016a06b4802ec000400bb0821002ec05f400bb033d002ec14bc00bb033b002ec0cfc00bb0343002ec313c00bb07a1002ec286c00bb07a5002ec206400bb00c1002ec0dfc00bb0053002ec131c00bb05c9002ec0df400bb093f002ec2e8c18a900318013800c60fce003183f4800c611e2003181a2800c6068200318056800c6075a0031800f800c60a5e0031819d800c6067e003181a1800c6000600318627800c6000a00318008800c600d6003183d0800c61436003182cf800c60062005d8419801760e46005d83fa8017614e6005d82e08017601b6005d85338011a0063001f0018c009c006300ad0018c0eb40063059f0018c1f9c006307e90018c23c4006303450018c0d04006304490018c14bc0063033b0018c0cfc006303430018c000c00630c4f0018c0014006300110018c01ac006307a10018c286c006307a50018c00040063019d0018c22e40063002f0018c2794006303530018c033c006300d30018c035c006300f30018c0c3c0063005d0018c00c400bf0381002fc0bc400bf04df002fc219400bf06db002fc13a400bf0047002fc0ba40d95) (ReplayFast.packedGroup 3 0x3383d2800ce00020033840b800ce033a00338018800ce073e0033823f800ce075a00338224800ce0b3e00338019801260092005781a08015e086e005781a28015e05e2005784628015e15aa0057806b8015e01e6005780808015e0dd20057821a8015e1372005781878015e0b52005781d58015e09be005784788015e0ba608908024c00cc0093001f0024c0014009300110024c000c009300270024c00dc009300310024c0e7c009303ad0024c167c0093047f0024c11f40093047b0024c05b40093052f0024c0cec0093033f0024c0d0c00930c4f0024c01ac009307a10024c286c009307a50024c00040093033d0024c131c009305270024c0cdc009305690024c015c00930049002dc014400b7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3ad001bc1884006f0315001bc232c006f02e3001bc0e7c006f0075001bc01fc006f034d001bc037c006f0349001bc0974006f0345001bc2e34006f073d001bc0d04006f037d001bc11cc006f07b3001bc0bb4006f006f001bc0594106100338002800ce004e0033801b800ce003e00338001800ce0f8e00338627800ce002200338035800ce0f42) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x10019c05e400670033001bc067c006f011b001bc0474006f0095001bc2634006f0999001bc167c006f0357001bc0d64006f0267001bc08a4006f0273001bc05f4006f) (ReplayFast.packedGroup 0 0x6700110019c01ac006707a10019c1e940067))))))
def a22 : List (Nat × Nat) := [(19,0xf007203801a809e04802100c2020), (24,0x35803e01e00e4070035013c09d04802101000710108078030011), (25,0x1da4cba6352e883e01e00e4070035014009e04e82401080610178078030011), (34,0xbf417c07f83e01e00e005b828013c09d048021010007d03c81c403c018), (38,0x76b2e884001fe0f907803901a809d04802100f807102800f806000e)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1652 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1652 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1652 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1652 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1652 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1652 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1652 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1652 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1652 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1652 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1652 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1652 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1652 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1652 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1652 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1652 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1652 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1652 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1652 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1652 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1652 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1652 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1652 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1652 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1652 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1652 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1652 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1652 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1652 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1652 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1652 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1652 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1652 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1652 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1652 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1652 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1652 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1652 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1652 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1652 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1652 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1652 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1652 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1652 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1652 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1652 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1652 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1652 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1652 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1652 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1652 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1652 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1652 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1652 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1652 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1652 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1652 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1652 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1652 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1652 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1652 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1652 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1652 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1652 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1652 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1652 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1652 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1652 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1652 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1652 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1652 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1652 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1652 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1652 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1652 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1652 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1652 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1652 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 26, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1652 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<5018) : outRef i%2≠0 → outRef i/2<1652 ∧ newAt (outRef i/2)=i := by
  by_cases he0_39 : i<2496
  · by_cases he0_19 : i<1216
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
      · by_cases he9_14 : i<896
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
            · by_cases he12_13 : i<832
              · have h := routePg12 ⟨i-768,by omega⟩
                rw [show 768+(i-768)=i by omega] at h
                exact h
              · have h := routePg13 ⟨i-832,by omega⟩
                rw [show 832+(i-832)=i by omega] at h
                exact h
        · by_cases he14_16 : i<1024
          · by_cases he14_15 : i<960
            · have h := routePg14 ⟨i-896,by omega⟩
              rw [show 896+(i-896)=i by omega] at h
              exact h
            · have h := routePg15 ⟨i-960,by omega⟩
              rw [show 960+(i-960)=i by omega] at h
              exact h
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
    · by_cases he19_29 : i<1856
      · by_cases he19_24 : i<1536
        · by_cases he19_21 : i<1344
          · by_cases he19_20 : i<1280
            · have h := routePg19 ⟨i-1216,by omega⟩
              rw [show 1216+(i-1216)=i by omega] at h
              exact h
            · have h := routePg20 ⟨i-1280,by omega⟩
              rw [show 1280+(i-1280)=i by omega] at h
              exact h
          · by_cases he21_22 : i<1408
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
            · by_cases he27_28 : i<1792
              · have h := routePg27 ⟨i-1728,by omega⟩
                rw [show 1728+(i-1728)=i by omega] at h
                exact h
              · have h := routePg28 ⟨i-1792,by omega⟩
                rw [show 1792+(i-1792)=i by omega] at h
                exact h
      · by_cases he29_34 : i<2176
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
            · by_cases he37_38 : i<2432
              · have h := routePg37 ⟨i-2368,by omega⟩
                rw [show 2368+(i-2368)=i by omega] at h
                exact h
              · have h := routePg38 ⟨i-2432,by omega⟩
                rw [show 2432+(i-2432)=i by omega] at h
                exact h
  · by_cases he39_59 : i<3776
    · by_cases he39_49 : i<3136
      · by_cases he39_44 : i<2816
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
      · by_cases he49_54 : i<3456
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
            · by_cases he57_58 : i<3712
              · have h := routePg57 ⟨i-3648,by omega⟩
                rw [show 3648+(i-3648)=i by omega] at h
                exact h
              · have h := routePg58 ⟨i-3712,by omega⟩
                rw [show 3712+(i-3712)=i by omega] at h
                exact h
    · by_cases he59_69 : i<4416
      · by_cases he59_64 : i<4096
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
      · by_cases he69_74 : i<4736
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
            · by_cases he77_78 : i<4992
              · have h := routePg77 ⟨i-4928,by omega⟩
                rw [show 4928+(i-4928)=i by omega] at h
                exact h
              · have h := routePg78 ⟨i-4992,by omega⟩
                rw [show 4992+(i-4992)=i by omega] at h
                exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<5018 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<5018 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<5018 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<5018 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<5018 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<5018 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<5018 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<5018 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<5018 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<5018 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<5018 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<5018 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<5018 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<5018 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<5018 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<5018 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<5018 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<5018 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<5018 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<5018 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<5018 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<5018 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<5018 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<5018 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<5018 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 52, newAt (1600+i.val)<5018 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1652) : newAt i<5018 → wantedMask (newAt i)=get4 s23 i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
