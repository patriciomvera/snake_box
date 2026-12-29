import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
  let v : Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then 0x6acfa8195468828a461c1ab0a5418b8bfc19e24d8344c4c0130c4bd93c24d730b03cb0f34b2b0c54b260c4cb239358a930a40293241c19f23ec19d23dc3c309dc4b30eec274131817e0bc82ef12d84b012bc17905e02ea0ba43c50ef83bf03900e30b802dc0b6c2820a040d805a4168 else (if page < 2 then 0x6164c546250ad32b04acc2b2d8562b365801d5874a1d257061d357611d487505f417275c8d6964f3e5479460b3643f8b315360b3543f654693d48c52450fb924313f9244cfb84f251761c5253a94ae51694264f4936e52a945650893ce4da43d432743c50ee945250793c8fb306b4fab else 0x7025aba6d19b4263b58ee63c25b2953e53562ee5b1969655e953a54494d24fd92ed4f153c14fd540a5ae969257e95765569536543947e51193f24e462254095021414609d82a499126349e57fa49d127646a51a546d11a8645d1b142e57176451931607e4b7356cd4a3558d593158c4f)) else (if page < 4 then 0x2b5c91c226875f13903e20cd02aa06e412c8d5e3588d7a3598d864638b9e2f5923a2818a1e21085d20628fe60148f89f8b8eae3ad8e8e3a6828550d541ded9506615f85061f586d6192703db846e09f627fc1f2e80e1f4a7f69ef47eedfb27bd9b6c7ba1d867611d037409ac76b09c0b else (if page < 5 then 0x15c056d15ac56a15a0566158c560155c5561518545150853f14e453714d853214a0521147c51e14685131448511142c5091420506141050013d04f313b04ea67319ca66e99b666919a0663d96d657194664e592063e58bf62ad88c61813344a151b644150c63f08f683a08d5f315cb3b else 0x410103f40ed03740a8ff53fd0ff03fbcfd73f58fd53f50fc93bd8ec33af0ea13228c7b31e0b832e08b7a2dc0b422cfcb3e27c49eb27749d52634982260497d25ec97125c0958255c94e252c93a24a892720087c51f107c01ef45dc176c5d0163458c16285871614584160c57a15e4576))) else (if page < 9 then (if page < 7 then 0x615168f4f34aad428c8983d9c88c3d6c1183d5c1173d54eb03a80e9f2224104220c103220479e1e4078f0bc42ed0b882da060416e059c10503a40e603840de03543200c101a8065c171045810003880cb97ba5e4634d8d2634177d5ba920c482d20547ed1f747a515f45791534115044 else (if page < 8 then 0x7b4e47d929a48691da47590d1f03906e41a8b2e26a7b25ebd834dae27addae17ad1abc617991a6675996664d992653994a3ef4fc05b3d93364c16ab3d95918644cf023bf59343bf1919644972f2ce5898624c91a61cd87061b96a8225d85a615d8552028801627080061dd8711ffd85d else 0x500130048866217885b488116e414d8eb5f20be927f192f62458505d6598965240585bf19ac66ce2c800022684f159c967065ec978e5e297865df977a5dd97725db976a5d9975c03b2bf88af22f122d48b00d727a50414b58e13410d20848295ee247cf8031a89493fd8e0f25f12db)) else (if page < 10 then 0x65152c0628f2f57a408114ea25911d58ff97a16b927f4945756017600d4c0d72e814173259a98cbdaf653e1f6549b45cf4b2472b54ad3f364010ca236d7f049f573f3b28e8954c8ae45ded96555c917972cd93b97940055c7c00c90b00103a5ce963a4ce91003877700900230084018 else (if page < 11 then 0x11cc04a3840e1a3838f310e5424c092039d512156910a843211252e44b752de10a046b12081eb071833f0844816082c35a20ec36107456006f01bb474b821772a64657699bc6627e30d8e71bae094c3a8825232c74d5d2975159d08301bbd735245062e407a08d13eb533436e97bcf39 else 0x8a14fb093d4fc03f80f550f033d03400cf3d148f121e415c03342cd0b38e0445fd55c6ee616f7eb41888864ebd53e5bcd6f41c648b5dd40579988e05523516edca06307c8144b48832382c1860c18f34469c36458155e7335020c09a800304cccd35de96d2513153654b435b5e11748)))) else (if page < 18 then (if page < 15 then (if page < 13 then 0x8286526be435f63f46ce7f6007b60bde9e3c241903e040ef203d99897c088b63e983461001d0620045953cc8b511281c07d0c638294132c60d583e630d91145bd05448856fd5f2575a45c10555f292225bf983b3f70fdd08d830b3430a4860cd86560f552f227436b8f443e859fd524 else (if page < 14 then 0x3ce8f3849a992b462dcb65f6c23803c5e8c558d8ad0c262dc66180e03e0d8fe354cb3397a4f0a20408d43814f3664b41fe54c20ba54a4e215395dc43ee95000545b6043fc5e70ca894a0d9d11b56f18e90dc02701ca86a41cc1af260fd9061a0c26f46bd535203879d2a28f0b28965ed else 0x6bc1c7d2f6504a3538a61433160946a8c522b81bc80455b7666f1980177c52e1520518257895f27b4b532518c7e7b4521e65f90527e21f878035e7f8888f0c002c0371114b32112c3760709092198917b07b54d20c08c244fc43381144d21125013811705f4212443057c02de42980fc)) else (if page < 16 then 0x1089afa640607a66a22d66f5d07858043800660ad28f9607803c00ab292486c11bdab40bfd2b537d1d4d0fd926b49e190311692c03049ed40acc89e07100ee34983440de411246101bb23410d317f8c180decc0406986911a6830006fca3c0e0c2f84b71607503460120894ec53b810c else (if page < 17 then 0x768c1c381bc561160635a28099883845bd181e647063ed5ff35019bb20846dd90b42b674bc5a02298e093d795337a480fd0c201cc2500c9017a0923339904627f899f60c8cfa2face9d3a78c5c316d9de6591907832e0581b5883348fd9c518852d94a51eaa66662ab08615fc10547ba else 0x38c61236ec605d22ea14b1c98731152ce8071e63e15341e948bfc5fb6775a7101580844144ffa33d516d251cb5625809f2260d20d4585a3476f1d3367c9a3068d62726fa9c341e399d3163d5f33130a652ac99ae79b846e222819b258883e630a3081191b7b46ad3ed0818e7d2cf4e1d))) else (if page < 21 then (if page < 19 then 0x343c14a48cc3750de0d1a0bb0ad520f0ad82b7c18b2c11f080428668688440a2218ce7492827e0c348b820c46b10b9c1073dd02fa7b54ad018f8a19468819146b5d3f7201b7e0be4a38460867a460d8d633cdad433b4be16354c7d636a01a01cc4801c7c6db7114e33495869204e616b else (if page < 20 then 0x7c45f692684b502c9c03f7519d320aac2ac2459ffc76752df4b805344a687207f65e3f534d98766140f70834964249013e4b0997c19c44f9123021c9799d3152f406613984e513a523202b448b1be88dd12350851b684f81a9863045d07dc17dcd324f68e305318e0c023814c050e270 else 0x3bed5ef1b646a94374c4d02ec88054806a01854c761a8417319447252a2ca4d194d54f07d8fcd2af92302aa194149004f7638600e146cfe43f81fd569f21561d09f3117e5f3717e0b667b393f010b22189279dcf7e35f2d7fa07244a1117e8ba94f73e08a95282c8b918ac0361c3e2d8)) else (if page < 23 then (if page < 22 then 0x3760da14d5e5f337eded72b6612984fc5357c7d120015d95765099583418d0b3828fe322888ac1aa9fcc84e213a660c5dd82d46751bb06ed293e1ae2891ebe84e5ebc2d617106ba1adf6a24148052c81142ecc377884d1434a5d3e33e0ada347cf063ab0f07182868b1ab4842183d9b0 else 0x46386e22584e7a64219091b4057e4605e641a54e26181634838bde590abc2b004c8fe70dcce786889a858d81cb17fd9a756770e223881f287d65f466a0851c91b0e24533dfe67f75f9700c1a7769e63f285159916641971819205e904e47138c8b0f03fd9ad03edf8a062473a2d52124) else (if page < 24 then 0x1e703e9185869d2888a4363519813fc870d431cf0d24fc2fc446868086e4c415b786d525758f1013894800c9f392e4921f01685867f7e1ba310042b63cc5734b21f4c14bcd197e259820195bc1001d98d55c430303cc14679f55e42a319c472d4e830309a1881685e674dc8697c24d5d else 0x25f62a38a522cf0ad60ac4629)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then 0x97f25fc14a014c852c56b1c6dbc497f0fcf97f25fc3f9458915e9048063a5fc3f0a5fc97f0fd797f053f97f25fc97f01541508a4e690a5fc1b5dbbd0ad461203e98eb1c7daef05365fc3fe523a97f18ec97f25fc057825502b00a405a90a60ae8927187cb370c18ef80ae03021b5a366 else (if page < 2 then 0x383dda297f25fc97f1839625830822a65fc117d17117cc6ab97f1f4c97f046f30ce5fc97f25fc1a765fc97f25fc97f25fc3f60f5697f25fc97f25fc97f25fc97f25fc9770a3963a25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc1c8e5fc else 0x97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc48c25fc97f25fc97f25fc97f25fc97f0fd197f076e97f25fc97f25fc97f25fc97f25fc97f25fc341a34f97f19404a5403097f06ac)) else (if page < 4 then 0x97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc2d2e5fc97f25fc97f25fc97f25fc97f25fc97f25fc38acad197f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc else (if page < 5 then 0x97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc else 0x97f25fc97f25fc97f25fc97f25fc97f25fc04e25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f02c797f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc))) else (if page < 9 then (if page < 7 then 0x97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc else (if page < 8 then 0x97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc else 0x97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc)) else (if page < 10 then 0x97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc else (if page < 11 then 0x97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc else 0x97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc)))) else (if page < 18 then (if page < 15 then (if page < 13 then 0x97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc else (if page < 14 then 0x97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc else 0x97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc)) else (if page < 16 then 0x97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc else (if page < 17 then 0x97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc else 0x97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc))) else (if page < 21 then (if page < 19 then 0x97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc else (if page < 20 then 0x97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc else 0x97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc)) else (if page < 23 then (if page < 22 then 0x97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc else 0x97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc) else (if page < 24 then 0x97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc97f25fc else 0x25fc976e5fc97f25fc97f25fc97f25fc)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then (0x1b80a404e007dc05e029013e101080640238404201d008e1010807403308074032011c202100f80470808403e0198403e019008e1010807c03b0807c03a0118f84470817c04201fbe01f00b803ef807c03600f8403e017007c742331d088e102e808403b7403a015006dd00e806c01b6c07601f00df601f00d802ed80ec03a01bec03a01b005f601f00e806e32111c20590108066c806402a009b201900b8026b80dc03e017dc03e017003d701b806402fb806402e007dc03e01900bd1010804401b4402200d004d1010804401f4402200f006c401e00d004cf017807c01f7807c01e0079e02f007802ef00f803c0173c05e011007cf00f804401f7807c02200fbc02200f003fc02200f003de011007802fe011007802f1016804401b0807402200db403a011006da0110068017a0110068016d00e80340176804401a00be804401a00b920190088026900c80440139008802400b48044012007c8044012007,0xaf90acc0a9f0a710a430a1509e809ba098c095f0931090408ee08c00892086408370821080b07dd07af07810753072606f806cb069e0688065a062c05fe05d005a305750548051b04ed04bf049104630437040903dc03ae03810353032502f802cb029f02720246021901ec01bf019201660139010c00e000b200850059002c0000) else (if page < 2 then (0x7d03081740ab840ba05b00efd03081740b7e40c205900ce102c8124033e40b205500ce102c8154033e40c205902ae102c815c033510a5f10308144023c40a2049008e10288124023c40c2051024f10288134023c40c2051026f1028813c023840a204f008f1030814409fbc0a204f025ed0288134097a40a2049022ff01f80ec06f3b097cec23f7607b01d806eec0f603b015dd80ec05601bbb03d80fc0777603f01d806eec07e03b015cdc25f3708ccd80ec03e01c00dc06402600b5b81dc06e017b703b80dc04f6e037013805edc0ee03f01bdb80fc06e017b701f80dc04f6e03f01c80df880c405e02dc405e02d008cbc25b2f094cbc23f2f08ecbc2332f088cb42532d08fcb423b2d08ccb4223ac07602f015f602f015802f580ec05a02bec05e02d015ca423f2908eca42339c06e02f013ee02f013801f380dc052027,0x9f709c9099b096d093f091108e308b5088708590843081507e707b9078b075d072f070106d306a506770649061b05ed05d705c1059205630534050504d604a70491047b041703e803b9038a035b032c02fd02ce02a00273025d02470231021b020501ef01d901c301ad019701810153012600f800cb00b5009f0089005b002e0000) else (0x6482a4132089a904c822410b52099044821e64122089043c081e40e20618103e81c40c30207f0388186fe179bf84befe129fe07b037817efa179be8586fa13bbe84befa12dbe84a6fa119bd8427f81ec0b603bfa07b02d80efe81ec0d603bfe07d03d80eef2171bc8586f2149bc84eef2137bc84bef212dbc847ef211dbc8466f2111f207703a8167f81dc0ae037f207702b80dff81e40ee037e206d0348147881bc0da051fe06f02780bf881bc09e02ffe07103780bff81c40de04fe206f03380bf881bc0d602ffa06d03280b7881b409a02dfa07103680b7881b40ca02dfa0710368197881b40d602df206902480a7c81c40d2049f20710348197c81c40d2067c205f02e8146be109fe06102f807f0817c09e01fc205f02b807f0817c0b601ffa06102e8077081740aa01d,0x95f0930090108d208a3087408450816080007ea07d407a60790077a0764074e07380722070c06f606c8069a066c063e0628061205fc05e605d005ba05a4058e05780562054c051e04f004c2049404660438040a03dc03ae03800352032402f602c8029a026c023e021001e201b401860158012a011400e600b8008a005c002e0000))) else (if page < 4 then (0x4c80665c02f2a01591008c7803e3401b1600b89004c3801e1400b0107c83841830107e83841830107e83e41830107f83841830107f83f41830107f83dc1bffa0fb06d82effc1fa0fb05dc041f20f7074ff83dc1ae0b7f907b839c16ffe0ef06782bfe41d20c9054ff837c19e09fff070837c19ffa0dd0668277f41c20dd066ec8354192099e106c8354193c20d906b8327841a20cd064f0834419e0c98083041620a1fb05d82ac077760ab04d80efd817c0b805b82c814c096b7053825c06fe20c105882a7041620ad054f883041620afc105882bc15bd60bb05682aec41520a7044db82bc14e087b7054829c10fc20c10508267841820a104ee0828413a099e1060828413f820a104f82670414209f04eef828413e097db05d827c1377609f04e826f5c16e09f04bdb826412e087b704f826412fbe0cf04f823f3c15e09f047ee833413a08dcd056827411b9a09d04682167412208d042ec8324132089,0xaeb0ad60ac10aac0a970a820a6d0a580a430a2e0a1909e909b909890959092908f908ca089b086b083c080d07de07af07800751072206f306c4069506660637060805d805a9057a052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (if page < 5 then (0x5702b012002e0160043f015009003e00a00215009003980a0021e00a804801c0050010ce054024009c0280086402a01200480140042b815009001700a0021580a804800b0050010f004801c0046010e00480180046010fc04f02400f801e0087c027812007800f0043c013c09003800780219809e048013003c010ae04f024005c01e00856027812002c00f0042a013c09001400780213c0900118078021e009c04801c0038010ae04e024005c01c00856027012002c00e0042a013809001400700213c09c04800780380109804801cc030010f004c02400e001800870026012006000c0042b813009001700600215809804800b0030010a804c02400500180084c02400460180084f026012001e00c00427013009000e0060021e0090038004c021c0090030004c0213c09000f004c0213009000c004c02101040ff81ffec0f7f2079f703bfa81d7c40e3de06fed036f481a79c0cfca065e1030ef817f740bbb2059d502ad880c6bc05f5a02dab015d480a69c04f4a025a1010cf807e7403b3601b,0xc0f0bc60b7d0b410af80aaf0a660a1d09d40998095c091308ca0881083807ef07a6075d072106d8068f064605fd05b40578052f04e6049d0454040b03cf0386033d030102c50289024d02370222020d01f801e301ce01b901a4018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000) else (0x38015007303000a3c01c00a80380180051f80ce05401f009c028e006702a00c004e01478032015007002400a3f015c0a803e00b8051f00ae05401e005c028e005702a00c002e0146702b815004e01700a3e01580a803c00b0051580a803980b0051e00ac05401c0058028e005602a00c002c0145702b015002e01600a3c01c0070030008f3815c04e017008ff815807e016008eb015002c014008fc015809e03800b003dfc0a804f01f805001ef805402780f002800f7e02b013807c0160073e015809c03c00b0039900ac04e012005801cf005402700e002800e57027813802e00f0072b013c09c01600780395009e04e00a003c01cfe07802600fc07000c7e038013007c0300063c019c0980380138031c00cc04c0180098018f005602600e002c00c7f02a013007e0140063f015009803e00a0031e00a804c01c0050018e005402600c002800c5702a013002e0140062b015009801600a0031e009e04c01c003c018e004f02600c001e00c57027813002e00f0062a013c09801400780313809803980700315c09c04c00b8038018a804e026005001c00c7803800e0060009fc02a00f0028009f802a00e0028009e402a0090028009d602a0058028009ff03c012007e0380043f01e009003e01c0021e00e004801c00c0010fe05702400fc02e0087e02b812007c0170042b812007301700438015c09003000b80219c0ae048013805c010cc057024009802e0086402b81200480170042b01200730160043c015809003800b00219c0ac0480138058010,0x118a114e110510bc1073102a0fe10f980f4f0f060ebd0e810e380def0da60d6a0d2e0cf20cb60c6d0c240bdb0b920b490b000ab70a6e0a2509dc0993094a090108b8086f082607dd0794074b070206b90670062705de05950559051004c7048b044f041303d7039b0352030902c00277022e01f201a90160011700ce009200490000)))) else (if page < 9 then (if page < 7 then (0x2b8156880c40320150098048022f901c80df901b8067901b80a7a8057a8096500ae50168096d0128017280a404b4809400b680a404b5808e7011ca023aa01d00af402a005aa01900ae402a005e806402bb009dc0275009d600f005ec01e00bac01a00bf006802e7007801e7004801fc0120078a015002ca00d002d401a0058a009002ca009002e802400b1802e600b8c00f3003d801e3002cc00b6005e005e2c703d846affe07803800fc0700307e03c01c007c0380183e01e00e003c01c00c1e00e006701c00c004ef007003200e00600247f038015c07e03000bbf01c00ae03e018005de00e005701c00c002ef006702b80e004e01770033815c06002700bbc01900ae038012005dfc0e005601f80c002cfc07002b00f806001670033815806002700b3f81c00a803f0180051f80e005401f00c0028,0x9b2099e09470926090608e608d208be08ab088a086a08490829080907f607e307d007af0790076f07500731071f070d06fb06db06bc069c067e065e063e062005ff05df05c0059f057f0561054e053c05290517050604f304e104d004c004a80490044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000) else (if page < 8 then (0x37817c0a004f826812dfa0f5072fe83e41ebee0ef073f683a41cbce0e5f706f835f641ae097dd06c83575c1ab820bd05de082e416fea095a504ad682a414b3a095042ea826412b32095042ce826412b4a089042f903a8157c81d40cbf40f2075f6073ee073ea073f606f035ef03681af3811c04fbc0ce027de067023f7034819f781a40cfd40ca045da065012f50368197681a40cbcc0479c047ac0cf94047cc0cb9c0cbec0b604bbe05b00dfb02f816ef81740b77c0ae017ee05f02bf702c815ef81640afd40aa045ba05500af502e8157a81640ab740b2055e6013b6013e605bae013e6057b6057aa013e6055,0x76a072106ff06dd06bb0699068406620640061e060905e705c505b0059b057905570535051304f104cf04ae048d046c045804440430040f03ee03cd03ac038b036a03490328030702e602c502b1029d028902750261024d022c020b01ea01c901a80187016601450124010300e200c100a0008c007800640050003c002800140000) else (0x87808802400a00300121a022009002800c00484808802400a0030012f207401e00e006402400a4a40e803c01c00c80480148c81d007803801900900298d8bf20ae0175fa2e882b00597e8ba20a801470237683800c1ac0d0e0ce0275a82bf82700396a0afe09800c72c38b83980cdc08db20da02d6d835783500a9ac0d0e0cc0267563a083c00e1d58e5a0ea0355540450210014004d1065d0640123b483f01f007c03c76b07c01e3880bae200eb880b6e200dbb583f80fddac1f807ce286edd60689d5c687d1065fd0c65dcbc637cb8635c6c5fbc685f9bf45d3bf05d1b4c57faa808604200180093a03d00f807803b015006a3c04f01f008003e01a00b4780bc05b01f00ec04001f00b5c0100071036018409e030017dc0100071034018409e030017e0804401e009002c041fe0c104c01e00c001880830415007c03c01800517003c81c40dc06803081400616004001840bc05c0280082020c105401f80f80600144041820ae03e01e00c002e80830415c07e03e018005d00070830417c0bc05c027c0814209e030010003c01c00c4b80dc03e01800bc054026c105882780e002c014007b0416209e04c00b005001e00c7e03041620ad03e00b80516003c81c40c205e02c0140041820a8050827c0c002800c5c010007103601a00a0030,0xef80eae0e640e1a0dc30d6c0d150ce30cb10c7f0c4d0c1b0be90bb70b850b530b210aef0abd0a8b0a4c0a1a09db09b609a0098a0974095e0939091408fc08e408cc08b4089c0884086c0854083c0824080c07f407b5075e070706a3063f05db059f054804f1048d043603df0388033102cd0277022001ca0167011100ad00570000))) else (if page < 10 then (0x4b807c03701800bc054011003df010007d03981700791e01f00dc04001f00d004400f2c02680f006002d01500930417c0b8058027c13a040aa802f00f803c009820b1054827805c01e0087101672e01f00dc06002f01500a401dd00dda06a0330193811ac7880c5022da604c0062d4027013001c00c7702f815e0aa053023a5c03e01b80c005e02a007001eaa002800c0048e01840aa03b00f8077701780a004e826811955010a00a0035e02c015a0aa0520233b5840418207c03c7101820bfdc05e028013a09a042df010007d03d01c40ca03bfd06a82f01700b20520267ab1c0c0e206f03200bf8012006a03301900c0010b802000e206e03401340617004001c40d006502680c00237c04001f40e806c02e00f2fc08003f81e80e206701f00dfab1c0c0d40660324b00e206501e00c005a02a9b01bc0ce03e01c00dc064016eac70303881bc0c804feac71707281c40de02fae01f00c005d02d01500992e03700f806002f011fe03e01ec0d406603201680457c04001f40f407103280f38813608f015c070026010007c0355e03f01800be05d02b013bab1c5c1ca07f03881befc08003f81cc0dc03e9601c40ca03b01780b70413a09a04c8233ab1c0c1c807903881a80d3bb0d5f30058022009004001a00a00300129406a02d013809804be4071036819805a022009002800c004fe07c03dc1cc0d6e406a033019004401200500180095f03901a80cc0640115740e406a03301900454b03901a80cc0640115140e406a0330190045c80b405602a008802400a00300121207202d01580a8012b7808802400a0030012da022009002800c004af808802400a00300124e022009002800c004,0x133312cf1285122111ca1174113510df10c910651026100e0feb0fc60f870f3e0eda0ea80e5e0e150de30d9a0d5b0d380cef0c980c420bf60ba00b490ae50a8e0a2a09eb0994093008e40898084107f70795073e06cd0676062a05e00596055a050104e9047a043003b40378030902bf0275022b01e10172012800de0094004a0000) else (if page < 11 then (0x12e03700f806002f013003a1804c016007001a00a00258010006102f01600a0020b002000c205e02e01600416004001840b805802800825806c01e00c005a02a0124b007803001680a804800c9401a007003001480900112801c00c005202601200225806c01e00c005a0240065e010007903a01a00b0038bf02000fe076037017807d1e02f00f803e01a00b003a3c05e01f008003e0160074780bc03e010007c03400eb802000e206e03601a00617004001c40dc06802800c2e008003881b80d805001847807c02000f806802c00e9700f806002f015009801d2e03700f806002f015003a20050018008002200e004440060020008803801800888014006002000880380191802c00e004001900a00223005801c008003201600a46007002000c80580280088e00f004001d00d00500191c02e00f004001d00d00523805c01e008003a0140064400a00300100044018008e106082f815a0a90206c030416e09f04c8222dc14009d04c8258111c20be04f826812c08e8c016004001900b0022f014009d04d02501190107f03f01f00f00707802c415c0ac0540243a01700a905302901117c04001f40f406c02e4001fa0fa07a03b0179f00e006c83581a80c8b8050026412c0940444a00d003001480980112c03600c005a02a0067083781b80d80680282000ff07d03d81bc0bede05f028013e0960475f028013e09a04b023b7817c0a004f826811d900a8048022410c084ec05e02c015a0aa0526c030413a09904476030415a0a90464001fa0fa07603735883540fe06102fd5400f804401e0048c01840ae03701000640117e04001fc0f406102b80f806f7e04001fc0ec06102d80f80771c01d807c03a019006740381c001f40e806b01d80c005a024,0x13ed1396133f12e81291123a11e3118c113510de108710300fd90f820f2b0ed40e7d0e260dcf0d780d210cca0c730c1c0bc50b6e0b170ac00a690a1209bb0964091b08d20889084007f607ad0763071a06d10687063d05f405ab0561051704ce0484043b03f203a90360031702db029f0262022301e4018d012900c5007b00630000) else (0x11802c00dc04001f00c8022f808003e81e40d806b01dca006e03001680a404c008be02000fa07403881ac0772c01e00c005a02a00880163803c0100074034011002de010007903b01d009203888012406002000880380192d022009002800c0040016520440120050018008002ca40e806c0340194088024bc81d80bc05802b811802d7903a01700b0055022005232046013005801c008003c6408802400a00300100058e812805401a00700300171f02500a803400e006002ec007f03881840b004f0105c00fe07d038814005e02dbf01fc0ec071030813c07db00c1050026412c0888003e41e80d806482a7e81c20db06783341351802c007c032011003f101fa0f106082e01612c03600f006002d011df00fe07d0388194077ce0b805802a4148088e706482dc1520a40445d828013a094048822ffc1fa0ee06f0304177bc0c105b827c13208e80030417609f04c8102f407e03e01ec0d405a93019805c028013801bf41f20e806c03070413a09904b02223c05e01f00dc04001f00d0066c008003881840bc04d01000763004901c008003201600a5c010007103601a009e0308c01840ae03701000640296004001840b80570280082300370100064028011003c700b803c010007402800b9601c40d803b01780b40497c03e81e80e807103080b63807d030808003a01400670830417c0b805782b408100070830417c0bb04c8102bc07e02f81680ac04e00f4600b003800c8058028008a401a00b005002481100110802400a002000900300121c04e00f004001e00a0035780c005f02d015809c01eaf01f80c005f02d015809d5003801800a204e0260122f008003c81d80e805801c5f010007d03d01d00d803cbe02000fa07a03a01700791c02e00f003a01a00a0032dc07e03801bc0d40660275b00f807003681a80c804c,0x14d91482142b13d4137d132612cf1278122111ca1173111c10c5106e10170fc00f690f120ebb0e640e0d0dc40d7a0d310ce70c9d0c530c090bc00b770b2e0ae50a9c0a520a0809be0982094608e2087e082707d00779072206cb0674061d05c6056f051904c2046b041403bd0366030f02b80261020a01b3015c010500ae00570000))))) else (if page < 18 then (if page < 15 then (if page < 13 then (0x23003801000640260088c01540920380100064023760ad050027c13a0858e018409a03c010007402800ced46af03501980c96004001f40c20580268080023aa0cd05d828013e09daa802f008803c009abc1c006002d01580a99a0bb050027c13a094ed46af011c4009e049018008002200797013c07c03b01800bc05a026880140060020008803800bc08d5e013e046af039f6a381d8010006102f0154040015ed46af03901a80cc064d6205a02b01535881fc0c205f02a44009e0300100044018008e046af03c81840b40598f01840b603e01d808003e00ebe02000fa07103581700771e02f00f807602000f807402d1e03f818407c02000f806801de00c004001d00d005002200e0060023881000608274133c408f016c05e01f00c80478811e03f816c04001f00cf101820b804080c77601680ac054d620d702d0153a003800d406603201838a03900c974c15802cba60a80145fb05700bb2f8320091a2419c04ed120cc0265f805600b2fc02a0051ab819c04ec680ae01768606401235883581a805602a5d105602a0058028bf40ac05400b0051c08d5e118030816806e02000c80238803001780a404001f00c802f8817e08f02000fe057010007e3005802a80dc04001f00cf0235781680ac054e046c306a81680adc08d5e0d702d0152f808003e81e80f205c01e4600b003701000740320168e00f004001d00d00640190007e83841bc0d806783363c03e01b807c034019008803b880c1020df010007d03601840aa03c,0x113610ec1095104c0fe80fa90f450efc0ebd0e710e280e030dac0d480cf10ccc0ca70c8f0c380bec0bba0b7b0b240ad80a740a1d09b9095508da089d084607ef07b20780074e070206dd06b80693066e0649062405ff05da05b50590056b0546050704c80489041603b2034e02f702b80279023a01e3018c013500de007a00570000) else (if page < 14 then (0x4b00fa06b01d80c005a0249601c40d603b01800b4049d001c007f03781900c002fe7c715035019ae008003e81c40d004f01800b7701780a004e8264119ac40c205f02a013e3006102a80e004001900446007002000c8058022005e203e4123c08d5e1c40bf02000fe06e02f015007dd58e061c40bf02000fe071032017a3803b016808003a019005fe83d01d60dc06682ef5883c00e12c01e00c005a02a00480165c07103580f8076030017809b5881a80cc064d6207f02f815003fc404001f40ca030016806fab9ac758808f58804f88136097019c07003001780a802d6004001c40c205c02d813c0412c03e81c407602f0168093ab1c0c0fa071036819aaa04400a0030017808003a0110045f00fa07a03a01b00c203cf907382dc1600a905276a3a01abc2f808003e81c40d406602e00f38807f03e8082f808003e81c40b604d01df1019e09f04d02641238d8ba20ae05400dc04fd58e0617c03f81f40e206f01dd5408e00ec05a02b0100074034006d805b8280132091043e3405702b007602bafc09000863406082c407602b005f003041500a103000a003c018e803c01c00c806002d015009002800cc680c105880b80598d43880b00398180081ac41c0060e2046406002d012008003a0190065540148044014009b802000e206e0338124060011aa8110028012406002d010007c0237004001fc0e206c02780c00239a0c9056826410bc08d5e07f030817c0a9d58e0607f03881bc0c955022004f02480c004001d008d5400c8044014009e806ed03e81b40cc02dbe02000fa07303600f2aa004e3005801c0080032013b002000fe06102b8140040019e806ed011c700fa05b01d808003a019e7c6ed,0x1363130c12b5125c122a11c6117d113e10e71090106d0fed0f7a0f230eda0eb50e5e0dfa0dc80d890d320d1a0d020cea0c790c150bbe0b720aff0aa80a5f09d209a2094b090108b5084f07dc07930754072f06e30680060405c50579055404e304a4044003cd0369032d02e10295022f01f001a4015a014200f80094006f00180000) else (0x7a02f01640a904c8216ec1600ad05202741176a0aaa0e004e01800397e8b4e0f005401c0051c08d5e06102f815003f18030815406e01f00ccb00fa06501800b4055fe0fd06082dc160040be02000fa07a03280b6f808003e81e80aa01d8e01f40aa02000e806be41920a905302901112c01800b405401d002db82a414009d04c821f9f83f81f807e03e73f07f03c00fc070e820f004801c002174813809000e0042e9027812001e0085d204c0240030010aaa09e04c007803174813c09800f0062aa838013006000c5d204f027003c01cba409c04c007003169c15009e014007be41aa0a004c825aaa83f815c07e01773f07e03c00f8070aaa0fe05401f8051c407e8384182099e203e41c20c104cf102000e10608277881000608247880e106082c381808e5807203881a80cc03c01800b4054022009002800c0048c0420070028010007403201600800180092e08f02dc0dc03701800bc04001f00d003af812c05d82000fa07101d80c005a01bf403e01e00ec06002f015009803400ef403e01d80c005a02a010007403400ce0060029013009004001100700300117809402dc10007903280dc06002996047006002d015008003a01a008df025808003e81e80e203b01780b62007103080c00400110070022fc08003f81d80dc06b01f00ee5c03e01d80c005e026008802ec007d03881840b00500100076fc07f03c81c40dc05e01f00de2007103080c003e01100700323c05e01f00ec04001f00e803b880e004001c40c0030017807e5c07103580f8076030017803b901a80cc02d01280480140069701b806e03001780a403e00e80030816009a03c00e80500231c030816c07602000e80523c05e01d808003e0160077c83841820be05e027c0811e01f008003e016006802ef008003e81e40ce037014ca00700300148098022005,0x14eb14a21459140d13c11375132b12e11298124e120411ba1171112710de109f106010210fe20fa30f640f250ee60ea70e680e290dea0dae0d6f0d300cf10cb40c770c3a0c0a0bda0bc20b100a8509fa097c0900088408090798072706b6065205ee058a052604c2045e03fa0396033202d0026c020901b2015b010500ae00570000))) else (if page < 16 then (0x47807c02000f804c01d9a0bb050027c13a085e7c06a0330193881000608283b583b01b80c103e01e3fc1fa0f406e0304177d00b805802b415208896014409a04501e00c005a02980030417c0ad05481023805c010007403400c8c016007002000c805000fac40f205a02c8066000fd07d03b01c20cde203fc1c20c10507803801800b405402000c8058022005aa81c408f00bc05602000f80123007902a80dc04001f00cdb82000f206501e00dc06403001480525c03e01d80c005e02d013003adc14009f04c822010b2c01d80bc05a024008802ee008003881940a004501858010006102f015408a020d906b82f814009f0474400e204901800800320110076af07f01c40de064017f1507f03f00f807103780bfab1c0c1cc0e40330193811abc38811e03081680a802000f803bab1c0c2e008003e81c40dc05002480c38817c08e02000fa061012808003bb60bc05d82c81620af050027c12d55025003801800a404c024008802b811abc23006102d00dc03a01900b6801800a404c0200088038018008e0060029013008003a01100700178019a0be05c02700c0040017807f700f807603001780b404800e0064b023803001680a804001d00d00338812c08e00c005a02000e8016f812c04001f40d603b01800b6aa04600b00370100064014008e202000f207403380f80520169701c40ce03e01b80c005e02ae201d805e029010007c02c011be047010007d02d80ec04001d9780c005a02a010007403400c9d01fc0fa03b01780b403e01d9400dc060029012006400f2c03600c005a02400e8046c0080030815409201d008cb007802f016809002200b8800bc05a020008802c0116004001840aa05000e80663805c01d808003e01d00647007602000e805002200bb801f40e206e0340140061fe0f106082f016e0b00205e010007f03c81d00b00378f018409e03e00f80580231802c00dc04001f00c8052f808003e81b00c205b01ddf010007d03a01840b603bc005a02a0100074034005,0x16d316891640160e15de159215491500149c1452140813b11372132812eb1270120a11b3113610d2108910320fdb0f840f3b0ed70e8b0e320de60d660ce60c750c050b920b1f0ab00a4209d2096308f2088e082a07c4076006fc0698063405d0056c051504be0467041003b90362030b02b4025d020701b00159010200ab00540000) else (if page < 17 then (0xe2030415c0ac0540280121a007003001480900400110070030011c406082c0141620a8038010005c02800865e05882a41200400170043f41f20f607403063804d01d808003a01a00cf0307801c35885801f008003081780b40500106082e015a0a90530223880f106082835887101fe0fd070f0303901a80cc064fd070830417c0b805001038803f00ff3f080838418207e03e460092037010007c0320149601b007802d0150090023fc0f807b83a41ad55022203e01e00dc05e02d0150044015c406f027c1340960475d208e027813809003081540760108c01600aa038010006402d6004001840bc0550280082e008003881940a0030012f5638185f010007d03d01d00e206601e6c030416e09f04c82525803c01780b4054011002c7807602f010007c02c00b8801c40c203000e8044018008ba00dc0608230038018aaa0ac04f00b003d740120010ba40c10508078038018aaa0e004f018003d5541c00a803000a2e8026003155415c0980170063b5169c0b405602a5d004f007ae80270039740b4e022ba45a90115a904f008803d748b4e09e011007aec13e09b043021358033815c07f03881bff819c0ae03881bc0c9b20d505e02e01640a4e106a830413f7401380980108046000fa07902b80dc04001900a76b0bf03f81f008003e81c4076037017eb10e203f81f00f003ed540e204bc06002d00e80640237004001c40dc06502800c2000f207603881b80ca05001c00c3d01820b805902b4152094d620738003f41f20f606c02e23007903080800320160047f83f41820b705001022006102680c005a020008803a3c05e01f008003e013,0x12ac125511d911a9115310fa10be106710420fcf0f860f560f170ed80e820e5f0e130dbc0d650d290ca90c5f0bec0b950b3e0ae70a670a1e09c70970090c08c00881085c081007d10792076d072e06ef06ca06a50680065b062905ea05ae0562051904d004a1046203ff037f033302cd0276020601b00198014e00f700ae004a0000) else (0x76b0e203c41820bc0580083341780b005682a8153820b704f8264128088e203fc1c20c104fdd02aa84e823c05b01f00f007602000f805b880f105682a6e008003881b00d00610178046e008003881b00d00610180046e90278130090030808402174013c09804800877019a0bc050027c13a08b8003f41d60db066eb10bf05f01e008003f81f40cc03e01dec03241520a004c8253f41f40e506e0334179740aa81c408f04601820a102c00f8038016008f101f40bc050027c12c0860426e02ec16e0a90500274132084ba009801b808802e00a0027802b812007000f803c0095541f80a803e00a2aa82b815002e01455507e02780f801eaaa0fe05601f80597401820a100e0062e8030414201e00e5d0060828403c018ba455507802600e0018aaa0a804c00a00315541c00ae03000baaa838015806001657827c11e084d4067830417c09f04b0247dc1c00d405f028013e0960476f02f814009f04b02241093e09104782133c13e08f0424001fe0fd07a833c17c0b7c90548228113ca0cd06482e015209d04557e2aa804a2810c084aaa0ae04800b8021820be05c02bc15a0a002058010006102f01600a001de204780c205b00f8066f008003c81d00c205701b80675787101fc0c105801f80f1c406082c01232e03880f805e02a013003ae9027813809800f00578808003c81d00e206701f005800fc407f03f01c009803000800311c02680ec04001f00e80535783800d40660320182000fd07c83ac1b80bc9700f806002f011803b7817c0a004f826810fda8d5e07203881b40cc02dbf01fc0f4079030817807c0379400dc05e029012004401174813c09c04c024004397038804001700a003c01cd621c403e81e00c0020,0x139b134212f912b0127311e611b6115210ee1095105610000fc30f430efa0eb10e170db30d500cf70ca10c620c230be40ba50b660b270ae80a9c0a5d0a1e09df09b0095a08f708a10872084307ec07bd07670742072006e1068b063405ea0586052d04fd04a6045a03e90385032e02e20298024e020501ac014800f100a5004c0000)))) else (if page < 21 then (if page < 19 then (0x7102fc11e04001fc0b602000fd5408e00ec03a01a00c804400dc40bf04b810007f03380c005fc80c005a02a010007403400cea03001680a804001d00d00338813603c815c07002600fc7007602000e805001e00bbc02000f207603a01840331c03e818404001d00d0053880ee067830415e0ad00cc700c205501e008003a01ae2047804001f00e804400f3a03f81ac07803b017806b880c105c02c013c09c04c4600c204901b807c0320058e01f40c202d00e8068023bc0bb05b828013e08e0424400c204d018007402200e9600c005a02a00e806c02be009e03801a80cc06400f5f80fe07d030813c07602faa81c408f007c032011004f1023c02f010007c03200b8f01fc0c203b00f807402d1802f815c06e02000c80538812e03580bc05201f008f1023c02000f806401c00bc0052026010006402c0058003c81d80ca030014809b8811e00f806402200bff06d82ec14009f04b6af07001e40b405900cc600ae04900f80640231c02e00ec03e01d00cdf00fa079030813405b2803400bc052011003eaf07e01c40da066016ed830416e09f04c823b341760b00568290117c407b02e015209f043c7007601d00c80440171c030816c07601d00cf1025c07103380bc05bc401780b403e01d008f100fe07d03880bc05bd041e00e00380183a083e013c07800f5b827c132091042d5507802780e001eaaa0f004e01c00395541e00e00380182aa82a013c02800f6af07001cc0c10007083781b00d004ef56381955025c07103200f807603001780380092e03f813c07c03001780a801d7e0aa81c405602a007c03001780465007902480c0052024008e082ec13a099046022fb587101fc0fc01071007e02fc6812c05702b0076030012007402374005a025009002800dc407e83c41820a9,0x145713f3138d132912c81266120f11b81161110a10b3105c10050fae0f570f000ea90e530dfc0da50d4f0cf80c9f0c480bf10b9a0b430aec0a980a4209f809af0963091908cf0885083b07ef07a6075d071306c9067f063505eb05a10562052304e704a80469042a03eb03b9036f02d5027101fe01a7015e011f00fc0089003d0000) else (if page < 20 then (0x7101cc0de06783341820be05802b4148098e203981ca0c105802b4152099e203f01e00c105602000f207001880bc0317401a80cf05f028010801e00e5d005f028012c08e01d807403774823009e04e0260070037011008003c00a0040013fc1a80c1050027c13408ec105d827c13a0960475d0097044007c0300178080032012008803801800aba012e088026009e03e01b80c005e026010005c02200c0055d004f026006e017e204041fa0cd06082b413bc407e83341820ae0500274132090eac7030b802000fe07903881b00a0030eac6b10e202000fa07903881b80da0500187101820b104f00b005001e0084001f40e8071034018409a03c01875638185c010007d03c81c409a0300178047880cc060828013e09de20304152091bf02000fe07603881ac07c03bed46ed07801c3b51abc1e00708e00ec04001f00e804400b1801c00dc04001f00c8050011ac0afe0bc050027413408d0260088031978afe0a10200088038018aa81c40940460070030014808003200a0035c00f20710370184092030d621c403f01f00e155038811c01c00b4056029010007c03a011ba409c04c024002a010bf04b81760b704001fc0dc03e01d80dc06002f0075d008c02701300380100058011da8e826afc105d828013e09d04b023af808003e81e40be05b01e00eeaa04780bc03b01b808003e00e00255504e024003801200855504c02400300120085a82aa8240024010d621c40bf04b816e08003f81c40c8030017f02357955023c06102a00dc05e02000f8013ab1c0c25c07103200f807603701800bc01d55025c12803280f807603701800bc0520118003c81d00d206702c00f806e03200b75638184b80e206401d80dc06002f0077102fc12e04001fc0dc05e01800bc05355022208501d80dc05a0290120046e903041700b0050827c08001500871025c11e03b80c005e02000f80465011801b80c005202600f8064023d00dda1c404001fc0fa03001780b7b5071026c07f035019007002f009ca0230030014809804001900b0046fc08003f81e40dc06101b807efc08003f81e40bc05b01d80dfb587101e20c105e02e0160020bf02000fe07102d813c07c03bb001e40e206102d81600a0020aa81c408f016c03e0190088012aa071025c12801780a4022006aa812c03600ec06002d006001b5884001fe0ee07203781760b7,0x1acb1a4019dc195118eb188517de1788173f169815d71598154114d0145013c3135f12ef1262121811e811841152112010c910650fe50f8c0eff0ea80e690ddc0d900ceb0c850c600c0a0ba60b330ae70a9b0a5c09cf094208b5082807ab072b06ad063a05c7055604e5047203ff038e032a02c6026001fc0198013200cc00660000) else (0x3578710182081030808ff41c20c105f02e013e0409701c409e03e017808c0231e02d813c07c03b010007c023c409d01740b603e0156af07001f40ba05602a00771a1740aa81c408f038418209d0138012e8071025e0e1060827802e015be02000fa07a03c8134079c406082780a204d00f0046aa07100a204d01800bc05a02000e80640235541820b104f01c005001ee2038018209e038018003c0118800c0040017008803000fac423005a02480dc040019008dc010007f03881940a002f008eb10b002000fe06102f01680a002000ceb10e204600f8055010007c0336004001f40e206102a8080032011e200f63003801b807c03201400880231a071005c02c01465f0e205801b009d04001fc0f807803081580a805002400675887102f208003f81c40a0030017ff03d01e40e807103080f806e02f00ce5f05c02c01520a404501e40e2069bf02000fe07a03c81c407c037017dd00e2046013a06102c0064028010d621c407c81f00c1c408003f41f20e80608276e9030414209000f00700217e8ba20c105880b00517e83880c105882bc058028e204041fa0c1056828013e09de806082ec15a0a904e8213880c105782a6e00fd07c83701b00c105f02f01760b804001c40c2040008f101fa0c105e02a413a099f806e03001780a805202000f806802c011e203f41820bc0568274133f00c005e02a013008003e01a00b0047801820b104e018005802800e6c030413a09904b76b08083040fe07c03a01b80d005e01f00de3c03e01d808003e01d00b003b8810006082f81780b80586b10e203f81f80f807871013a099048ed0364192099e203341920a004e82675819a0bb056828013bac41f008003e81d80e206803080dc05e011e205f810007f03e81d80e202fd5e17007e02000e2068033014005e02d8003fc1fa0e506e02ef8181f40f606603200ef8812e03700c005e02d0135d00e20184042019d5c11c07282f015c09c01e00ec05602000d00663c0bb01f00ec05e02b013808003e016afc5540e204a023c11801f00c005202000f80640235f838811e01f008003e01900700180092e037013c07c03001780a8023fe0fd07a03b01820bb,0x18b21866181017b91755170b16b2163215cc1575151e1491143813d4137d131712b3123311cd115c114610e210a30fe20f6f0ef30e800e0f0d9c0d5d0d060cad0c610c080ba40b4e0b1e0a5f0a080980092908ae084b080f0782071e06c7067b064b061c05d2058904fc0498041803ce0382032b02ec025201d4012d00ad00490000))) else (if page < 23 then (if page < 22 then (0x6b10e205f82f816004001e80e206a03481900c205b02800f8041c40b8058027408003881ac0c205b02800f8060020e200cfb41cfec008003c81840aa0500268083880e705f02e01600a9052025b5883e010007903401840b405401f00dc03e01d00d7101f20b005682ac153c407c83b01600ad054f1016009e04800b805001e0087101fe0fc07803901600ad0548278138099e2030406202caa81c409704780e202f010007c014004d6068706082b415209d03e81c40dba20cba0b805802b415208a03c81c40d3d58e066890e203041600ad05481f40e206dd621c40bc82000fa074036018407c02000feb10e2040418208003e81e40e2061028008003fac438810106082000fa07903881840b40560280082fd17443880fd06082c0058028e202000fa07903901840aa02c0140080032016e203041600a905201f40f206102b80f8032016e0465d0e202e01600ad05482000fa07903b01840b4056010007c023c407303941820b005682a4139c407c03981c80d406082c015a0a9e203f41820b005682a78187101820b00387101fa0c105801f80e0010ff07d039c1bc0be05c02dc1600ab0548292000fa074036013407602000f8074023a1c3880f006082c015e0ad04001840ba0500140047880f006683041600af0568184050011d5e1c408f040418206102c808003e019e203b01820b005782b75784701c007d03c816407602000e8067880fc07283041600ad0548257880fc07a83b41cc0c105802b4153c407683981c80c105802b4148095ba01c4066030403c01cd621c408083040fa07903601840bc049bc05b829414009d04c8217880fc07c03d41820a9053029014009904a0217880ff067828013e084d606872e815503880ff05000bc02200f00355408e819407603801800b40520110036ec009f4007001e40d406903000a78813a03f816c05401de20304142091ba01c407f8304142079030808c03f5543880f007002b8100060018007ffc19e0c105b827c13208eba01c407f830414009d00f4780c205701f00dc03e01d00d4e80fa05b01f00ec05401fe203fc1820af011f101fe0c105882bc050023e203fc1fa0c1011c7007802d0100074034019008cb0078030016808c03a0119700f806002f011807c023c403e81e40c20230100074029c406081840ac054011808003a019008f6b0e203040fc078,0x1ac319f51950193a192218be185a17b31769171f16bb163016001580150d148d1400137312d9123211cc1134109c0fc10f5d0eec0ea20e630e0c0d820d050c5e0be00b600b160a960a3209c1095009040884082e0796074c06bf063f062705ce0584055404e1046e041803bf035b030402c70270023301cf0178012100bd003f0000) else (0x35885c010007903881b80c805001800b65807102680f006002d0120046e803781b00c105f02dc03c018ba01c404801840437e41fc0ae03881bc0c9ac41fc0710378193880c103c81c40de06a03481900c202e010804781830416e0ae05002400e206f036810005c02d0086af0e204b81820a003881bc0da06401780b7880c105782463806102d80ec05a01d008f6b0e203341820a004e8264118020ed67403811ac0d0e5d00e20478182079030813403e018008f101fe0fd0678334183abcba05550e203c41820ad0107101820ad048e342e8071023c0c105680a404001f00d0038015bb0ba01c408f030415a029010007c03400e0056ec0e2047818205f01c009804001f00e806802200e005001afc071018202c0146ec0e2017c0ac03e01c00c005a02a012008003a01a0065d204f0270120061010ef035017c0bb050027c11c084d406782f81760a004f8213880ff07c8307841ac0c104e8250119cc0cd06082b415209dd406782f814009f04c8213581700a004f826c13209604302138810107f03c01c007d01076b0e2040418207801071013e09d04cf101c209f04cf101c209d04cea033c17c0b7050027c10974038801e00e0043880fd07c8387880fe07c81f4041c0c2fc17c03f81f40e205e01f00ef880e104f8277880cf06082b413e09df906d0364133abc0e406a033019004400a00300135019e0be050027c13a084d4067830417c09f04e8213841be0d4067f3039019a0c105d82b4153d5c0e5da8e82072ed473f07801c80e1fe0df06a027f7c1a80cf04fed03581a9d40e607276b0e203f41f60f906c0304041c409d01b40d603e00d55409601b0076030016804400bac438808103f01e25003701800a404c011002f102000e106082678807601c009804001f00d004400fc403880c40237403880ff060827403c01ce203f01e80e606082b41540a9,0x154a14ca1466140013c113751336129e11f7116a113a10e310700faf0f650eff0ecf0e350d9b0cda0c9b0be70b9b0b380ae20ab20a690a2009ca095a090308b708870857082707d107920762072506b20682063806090596054004ea04bb0465044d042803e903ba038b0369034702e10297023101f2019b015e00ed00bd00640000)) else (if page < 24 then (0x6af0e205e4182061010007c032013d5e5d00e205e41820a1030807c038019008803ae807102f2030016808003a019008dd00e205e418203001780b404601e008eb12aa07102f206101800b404001d00cf02357955038817903080bc04001f00ceed0e203041600700306b10e20304152070ba21c406081c005c028e204b01920b8054829811006f03580b4054011e205e4182029e7c023ba01c407e03801820b10540230038018bc82e014009901f00ec06002000f807402200bc6c5d106082c405c02ce046af2aa07102f206100f8074023c407f83341820af056df00fa07a03c818407801dd6065d0e2028013a0990260122e807101c20900108046e8030416e0940440078031abcba05550e20304102071030eaf2e807102f20c105082000fe06102800740300110050012e807101fa0c10578070031da8aaa06a033019004400a0030013880fd06082bc13a099b50555057027005c01ce203c41820ad01755408f00f807602000f805802200b0027101820ae05002400c002e0087101820af04f8277880fd06082bc15bd58e0617c04001f40e206603080ec03b1e03080f803e01a00b003bb58710102071030f101580a004e826412004c02400b00217004001c40d00650308134061c4064830415e09f04cdd20e2030415e09f0480070021c08d5e1c40bc82000fa079030815007002600ff101fe0e10608267a09abc3880c105681c2bf071023c02f015808003e00e0027101fe0cf060827c1320889003501980c8022008002800c004d621c404081e40e3c40bf02000fe07903881ac07d2c01d80c005a029008802ee804701820a101d8080030011002d540e204400e2061010007402200e0037101e20c1048eb10e203c01c20c10488103b587102c00ff06081c40c205e0280080033c408003e418207de203fc1820b1054028013a0990466082ec16e0b0010f56381955025c0ae042019009e03e01d80c005e004d406482f81760b8050027c1320960470213841be0c104feb12e91554120010e106082dc13e0960474740e603c01c0090029c4080038018209e04e0263880f007002b815809c04801c00c001f,0x185717e4174a16d7165715d71557150b14cc148013e813b813a013201288123c11c9117f112810c21076101d0fb70ef60e9d0e2a0de00d940d570cd70c730c360bf90b790b220ae30a650a0109b7095108b7087a082e07bb076406f406b5065105fa0587050704d7047e03f103b403430307026001d601a70168011f00d5007e0000) else (0xd5e5f92e8071025c12c08f03c01c20c105f02e01500910388100060028010007c03374038817907003041500600100067579740afc5540e205e41c00c104f02400c002000f8067b597403880c1056808003c01ce205e418207000cdd02aa05e41c20bc01f00dc06002000f806402200ad5e1c40bc83040c2023010007c032011,0x40002f1027e01ca0164012700800000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1543 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<9718 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank) i else 0x80000000000000000000000000000000000000000000020000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000005000400000000001000200000002410001000002000000020000000000010001010182000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<9719 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<9719 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<9719 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<9719 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<9719 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<9719 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<9719 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<9719 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<9719 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<9719 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<9719 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<9719 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<9719 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<9719 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<9719 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<9719 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<9719 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<9719 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<9719 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<9719 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<9719 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<9719 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<9719 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<9719 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 7, refAt (1536+i.val)<9719 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1543) : refAt i<9719 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_12 : i<768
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
      · by_cases he9_10 : i<640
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
  · by_cases he12_18 : i<1152
    · by_cases he12_15 : i<960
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
    · by_cases he18_21 : i<1344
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<9719, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1543) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<9719, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1543
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2a1810c80a8601f202a1810d80a8611ae02a1851b80a82053b029d017dc031405f70c0b017dc301405f700eb017dc2c1405f701c1017dc2fac05f70629017dc10d405f70439017dc10f405f70441017dc08ac05f7014f017dc04f405f7013f017dc050405f70a59017dc112c05f70bc3017dc20bc05f70357017dc2fec05f705ad017dc16a405f702eb017dc2f5405f70795017dc2a0c05f7082d017dc10bc05f708af017dc0d5405f7029b017dc151c05f701af056140bae0d2202eb826f80bae00220844814ec3014053b0b05014ec0704053b00c5014ec302c053b0beb014ec18a4053b0435014ec10e4053b043d014ec1104053b044b014ec0de4053b01ff014ec04f4053b013f014ec20c4053b09eb014ec2ffc053b0c01014ec1bbc053b082d014ec10bc053b08af014ec1a44053b050d0391400060002029d841780a7603f2029d806280a761816029d85f580a760c52029d821a80a760872029d821e80a760882029d860280a760456029d80ff80a760286029d809f80a7608a2029d81f580a76089a029d81f480a7609a6029d830180a760896029d829980a7610fe029d851280a7609ee029d846680a76157e029d84f580a7610c6029d85fe80a7611c2029d8011823520003082f0000c0bac0003029d0000c241c000102eb806280bae181602eb860280bae01d602eb85f580bae0c5202eb821a80bae087202eb821e80bae088202eb811580bae029e02eb80a180bae08a202eb81f580bae089a02eb81f480bae09a602eb85e180bae035e02eb841880bae144a02eb811b80bae157e02eb8561815da053b01c1014ec0314053b0c0b014ec2fac053b0629014ec112c053b0379014ec050c053b013f014ec2354053b0473014ec1a44053b043b014ec1bc4053b050b014ec10fc053b0443014ec13ac053b0659014ec197c053b08a5060340006105e0001806280006180a000181158000617d60001800080a760046029d801380a761062029d846680a761566029d858180a76165e029d83fc80a7613d2029d85a280bea000300c50000c302c00030c050000c03ac00030b050000c070400030beb0000c18a4000304350000c10e40003043d0000c1104000301470000c04f4000301430000c1c8c0003088f0000c199400030001014ec1a44053b082d014ec303c053b042f014ec2814180d01c180628070617d601c1831480706086a01c1821c80706087a01c1822080706093e01c1822280706180a01c1811580706028e01c180a180706028201c182268070607d201c18269807060c0601c1822780706064e01c1819980706066a01c1841680706085e01c18457807060382029d80fc80a76160a029d84a280a76125e029d841880a76105e029d846680a7609ee029d85e180a761606029d83fc80a760a66029d85a280a76147a029d820380a760f96029d848380a760ce2029d80488155a038300c500e0c302c03830beb00e0c18a40383043500e0c10e40383043d00e0c110403830c0500e0c112c0383037900e0c051c0383014500e0c050c0383013f00e0c050403830a5900e0c20fc03830b6100e0c1cf40383089f00e0c2db40383021500e0c0704053b0b39014ec218c053b003b014ec254c053b094b014ec1c14053b0abf014ec0b94053b034f014ec15cc053b037102a640706066601c1819380706065a01c182258070606f201c1852c80706089e01c1822680706125a01c181ab80706009e01c18373807060b5a01c184b98070612d601c183048070605d601c1817280706091201c181a580706120e01c1844e80706016e07348062c3014018b022b0062c2fac018b01410062c1144018b03eb0062c1134018b03e90062c134c018b06030062c113c018b01c10062c29f4018b07070062c2cc4018b08f90062c288c018b082f0062c110c018b043f0062c10ec018b04370062c0314053b092f014ec1b9c053b083f014ec2d840c3900c580e08031611f200c5860280316045600c583018031608a200c581f58031609a600c5838380316089a00c581f48031614fa00c5851180316088600c5821f80316087600c5821b8031617d600c5831480316086a00c5821c80316087a00c5822080316121200c58607803160cd600c5859880316105e00c5840e80316033e00c5839d80316042a00c582258031606f200c580ff80316028e00c580a280316027e00c580a080316089e00c5806280a76107e029d85b080a7616da029d830e80a7608e6029d83d880a76120e029d804680a7611b6029d826f80a76137a029d81a181382018b04430062c10fc018b043b0062c10dc018b082f0062c0d5c018b02150062c10d4018b04390062c10f4018b044b0062c0de4018b01ff0062c2fac018b01470062c04f4018b013f0062c0504018b04d30062c1144018b044f0062c1134018b0bfb0062c16a4018b06910062c28fc018b04df0062c1364018b097d0062c26f4018b04730062c0044018b0b510062c0314053b00b7014ec27b408d501c1839d80706042a01c185f5807060c5201c1821a80706087201c1821e80706088201c182258070606f201c180ff80706028601c1809f80706028201c182288070607d601c1822780706106201c184f58070610c601c1860680706107e01c184a280706180601c1860780706151e01c1841680706085e01c184578070606a201c181aa807060da601c1833f807060d1201c183ff80706100201c1842f80706085201c1810c80706006201c1810e80706053a01c18235807060a0a01c180e082456105e0915848a82cde03d20b3780f282422151f08630547c1cec151f02150547c2fac151f01490547c051c151f0afb0547c112c151f03630547c2a1c151f00bd0547c2354151f0a8f059bc2424166f0745059bc2cdc1823013502294303e0cbe0c0f83358303e0cc60c0f84168303e085e08ae8606c1cec181b02150606c2fac181b06290606c10d4181b04390606c10f4181b04410606c3014181b022b0606c051c181b01450606c050c181b044d0606c0fa4181b04d30606c180c1819) (ReplayFast.packedGroup 3 0x441014ec3014053b044b014ec0de4053b0147014ec0514053b013f014ec113c053b0c0f014ec2354053b0453014ec241c053b00f9014ec1a24053b08af014ec10bc053b082d014ec0d84053b03af014ec12cc053b02dd014ec2dbc0b49000180e080006018a000186058000617d60001831480006086a0001821c80006087a0001822080006180a000182258000606f2000180a78000602a20001809e80006027e000180a08000608a2000181f580006089a000181f48000609a6000183018000614b2000185828000601d60001814e80006000202a181ab80a860b5a02a182d480a8605d602a185ea80a860f2a02a1854180a86105a02a1821780a86115e02a181aa80a860d1202a182a380a8612de))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x13f017dc050405f70a59017dc113c05f707ad017dc292405f70787017dc153405f70337017dc20bc05f70831017dc07f405f70609017dc22e413ed02a1819880a86065604de814ec0004053b083f014ec227c053b0215014ec2db4053b0b61014ec2a7c053b06ed014ec0314053b0c0b014ec2fac053b0629014ec10d4053b0439014ec10f4053b) (ReplayFast.packedGroup 0 0x5f704df017dc0d6405f704d9017dc20fc05f7044b017dc0de405f7))))
def a0 : List (Nat × Nat) := [(0,0x2e807102f20c10540080032011), (98,0x2e807102f20e106082a0040019), (224,0x2e807102f20c1054008003200b), (334,0x2e8155438817906082a0040019), (336,0x155004600a), (373,0xaa8110038818406001d00c8044014006), (381,0x5d02aa07102f20be05001840b002000c8040014006), (1543,0x3b51abcba0555)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x29d843180a760896029d81bc80a76027e029d837780a76160a029d809e80a76089e029d860180a76130e029d828680a760e46029d838480a760736066e80edc20bc03b7045100edc20c403b708cd00edc19b4156501a782258069e06f201a780008069e13b201a7841f8069e027e01a783778069e018a01a784178069e000a01a780a18069e089a01a781f48069e09a601a782288069e0b5201a782d88069e0a9601a7822b8069e03e201a780e98069e12aa01a784188069e119a01a785598069e160601a780ca8069e0ffa01a783368069e085a01a781f28069e111a01a780d38076e126201db82e38076e0ed201db81f98125a03a70c0f00e9c060c03a701c100e9c1cfc038701e500e1c07a4121101c1807c80706093e01c184a08070608da01c181c6807060e7201c1845780706105a042e80c1c2d0c0307045300c1c2e54030701d300c1c2914088d00c5800280316180a00c580008031613b200c5841f80316160a00c5851c80316089600c581bc8031617d600c580a480316028e00c5809f80316028200c5857d8031614b200c582278031606ae00c584978031617f600c582d48031616b200c5821a80316087200c5821e80316088200c580628060e0dde0183826f8060e181e018380c180706115e01c1821780706105a01c181b08070606c601c1836a8070608f201c1822180706087e01c1821d8070608e601c1848380706096601c1805e80706025601c1809d82a0203070beb00c1c0004030709d900c1c20fc03070c0500c1c2c1403070bfb00c1c2d640307043500c1c10e40307043d00c1c11040307013f00c1c112c0307035700c1c16a40307044f00c1c05040307092f00c1c0de4030700c500c1c1bbc030704df00c1c303c0307020300c1c07fc030709bd00c1c16c40307000500c1c086403070a3900c1c05440307014300c1c1144030703eb00c1c1134030703e900c1c134c0307060300c1c29640307038300c1c0d540307038900c1c0e34030706d300c1c18240307087300c1c151c0307044300c1c00c40307045f00c1c086c0307043f00c1c115c0307043b00c1c11cc0307090700c1c289c0307083100c1c060c0383094100e0c19bc03830a7500e0c114c03830bd500e0c28dc088d018380cf8060e1716018380e18148a018b0beb0062c0004018b09d90062c20fc018b0c050062c2c14018b0bfb0062c2d64018b04350062c10e4018b043d0062c1104018b044f0062c0504018b092f0062c0d5c018b00050062c07fc018b013d0062c134c018b0a590062c112c018b01fd0062c00fc018b00450062c27ac018b00c500c1c236c030705f500c1c00440307020100c1c01440307084500c1c15140307055300c1c0e44030701f700c1c14ec0cdd00c580ff80316089600c584f580316007e00c585f580316000200c584ec80316107e00c5860280316160a00c585fd8031616b200c5821a80316087200c5821e80316088200c5824f803160d0200c581ab80316000a00c581bc80316029600c580a08031608a200c581f580316089a00c581f48031609a600c583018031615f600c5852c80316089e00c581b08031606ca00c5839c8031608f200c581c980316150600c583098031608da00c5834180316154200c5843081042000b0c050002c0004000b09d90002c20fc000b0b050002c28e4000b044b0002c0de4000b01ff0002c2fac000b01470002c04fc000b01410002c2bec000b0a590002c113c000b044d0002c0314000b03570002c24bc000b0bfb0002c182c000b054f0002c1a44000b0b590002c02cc000b000500c1c10d4030708db00c1c10e40307036100c1c0ebc030706d500c1c10f40307047900c1c110c0307044100c1c10fc03070c0f00c1c10ec0307047300c1c12cc0307012b00c1c1f3403070a8100c1c2a34030703d3022340316027e00c582258031606f200c5834480316180a00c580008031613b200c5841f80316160a00c5851c80316089a00c581f48031609a600c5822880316105e00c580628060e1062018384668060e1566018385818060e1662018380ca8060e0ff2018383398060e0ffa018383368060e1652018381f28060e03f6018382d48060e0a9a018382a78060e03fa018380598060e03e2018380028060e1372018381ff8060e03ee018380c180706085a01c180d380706126201c182988070607e601c180ed8216a0307014700c1c053c030708af00c1c10bc0307082d00c1c223c030702e100c1c1d24030705dd046240316027e00c582258031606f200c5834480316180a00c580008031613b200c5841f80316160a00c5851c8031617d600c580a580316028e00c580a280316028600c5852c80316089e00c5843180316007600c584a2803160bfe00c583c3803160c2a00c583488031606e200c580fd80316115e00c5847b80316085e00c584168031606ca00c5839c803160daa00c5854380316088600c5831280316087e00c5821c80316087600c5821e8031608e600c582208031616b200c5824f80316180200c58307803160ae600c582368031603ea0b4c8000c112c000303790000c050c0003013f0000c1144000303eb0000c0704000300010062c20fc018b0a9f0062c0a74018b02ed0062c0c94018b003d0062c0314030707ad00c1c15340307060b00c1c0d0c030701fb00c1c2ce40307082f00c1c17140307086300c1c11640307055b00c1c060c05f70201029b40316089600c5817680316007a00c5800080316107e00c5839e80316018a02fb860580bee17d602fb831480bee086a02fb821c80bee087a02fb822080bee028602fb809f80bee028202fb822780bee01f202fb855f80bee168602fb859c80bee0cbe02fb849681ef205db029d0176c000405db083f0176c227c05db02150176c1cf405db0b610176c2a7c05db06ed0176c070405db00c50176c302c05db0beb0176c18a405db04350176c10e405db043d0176c110405db01450176c050c05db01410176c134c05db04df0176c0bec05db00f90176c2afc05db02ed0198c1ec41671) (ReplayFast.packedGroup 3 0x82f00d3c2c14034f04d300d3c1144034f083100d3c2334034f0ab300d3c2c0c034f067300d3c1ff4034f07cd00d3c2ca4034f0a03023540116105e004585828011603fe004582698011608a2004582258011603fa0045801d80116008a01a784f58069e13e201a784668069e032a01a780fb8069e07fe01a782aa8069e031a01a7806f811aa008f00c50023c20bc008f00050023c0004008f09d90023c20fc008f0c050023c052c008f01430023c04fc008f04510023c0fac008f0a590023c113c008f01a70023c0d44008f01fb0023c0d6c008f00470170c076c05c308630170c0a7405c308f70170c074c05c308af0170c115c05c3042f0170c24fc05c3082d0170c1ce40c25029d80a180a76128a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x45841f80116160a0045851c801160896004581bc8011617d6004580a380116028a0045809e8011602860045809f80116089e0045822180116008a004783778011e008e01a7821c8069e086a01a783128069e16b201a784838069e094a01a780468069e09fe01a780d380b86150e02e1801180b86105a02e1821782812034f090700d3c1104034f) (ReplayFast.packedGroup 0 0x45822080116018a0045800280116180a004580008011613b2))))
def a1 : List (Nat × Nat) := [(0,0x174038817906082a0040019), (2,0x17403881790608160040019), (34,0x3581a1cba01c40bc8304040019), (98,0x1740388179060808003a019), (193,0x3b587101920c105482740f0020), (224,0x1abcba055507001e40b2019), (225,0xed61c40808384182020), (233,0x1abcba05550e203241820a904e8164040019), (237,0xba01c4060825003c01c), (334,0x1abcba05540e205e417807102c815004001f00c8058022008)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5801d8001610c6000580008001617d6000580a180016027e0005822780016000a0025851c8009608de0025821b8009608760025821f80096088600258012801160ba2004582d48011609f60045800f8011606b60045802a801160e12004581cd81962004b0beb0012c0004004b00050012c28e4004b046f0012c10dc004b043b0012c10fc004b04430012c13ac004b065f0012c202c004b06d50012c1b4c004b044b0012c0de4004b003b0012c04fc004b06ef0012c050c004b09450012c3014004b014f0012c137c004b08af0012c0094008b00450023c1a94008f00eb0023c011c00c70bbb0031c2e5c00c70a5f02244011617d6004580028011614720045831a8011600020045823780116086e0045821d80116087e00458221801160daa004584158011609d60045832f801160282004582268011607d200458269801160c0600458227801160386004582cf801160e7e0045830f8011608d20045800a81412004b0beb0012c0004004b00050012c28e4004b046f0012c10dc004b043b0012c10fc004b04430012c1b4c004b01430012c2514004b044b0012c0de4004b003b0012c04fc004b06ef0012c137c004b08af0012c1b54004b04830012c18d4004b082b0012c13ac004b065f0012c218c004b01410012c113c004b03850012c2294004b06430012c29e4004b04270012c12ac004b06a50012c24f4004b01c30012c1cfc08d100058002800960896002581bc8009600760025809f800960dde002580a180096128a002584318009600020025821880096028200258227800960c66002582398009608660025821d80096087e002582218009609d600258369800960daa0025832f8009610560025806280096003e0025828680096004a0045824180116008a006381c28018e114a006383218018e084e006382558018e0d4a0063849e8018e03860063839f82f2a008b044b0022c0de4008b003b0022c04fc008b06ef0022c050c008b09450022c0004008b04310022c0014008b04730022c10ec008b043f0022c110c008b06d50022c1b4c008b00c50022c007c008b04810022c1434008b06330022c10cc008b082b0022c13ac008b065f0022c2fac008b046f0022c218c008b01490022c113c008b0a630022c18c4008b00450031c193400c70bcb0031c060c00c707e90031c1f7c00c706590031c25d400c701370031c17a400c703c702dd40116018a0045800f8011600020045821880116000a004582398011608760045821f80116088600458275801160cbe00458405801160daa00458369801160c66004582258011606f20045801d80116027e00458377801160286004584a28011617d6004580a08011614b20045803180116008e004580228069e151601a783528069e1482073a8062c0004018b04310062c0014018b04730062c10ec018b043f0062c110c018b04eb0062c197c018b080b0062c1b54018b06d30062c112c018b03790062c00ec018b013f0062c1bbc018b01430062c2514018b08630062c113c018b0a270062c1814018b07090062c0154018b00450062c1744018b05a90062c0e6c018b035b032c401160c6600458219801161056004582258011609be0045802380116179600458462801160386073e8002c112c000b03790002c00ec000b013f0002c1bbc000b01430002c2514000b0c050002c2c14000b08630002c0004000b04310002c10d4000b04390002c10f4000b04410002c2fac000b01490002c051c000b044d0002c0fa4000b0afb0002c1144000b044f0002c2a1c000b099b0002c1914000b00230002c2b9c000b00bd0002c289c000b06050002c1ffc000b07090002c1c4c000b020b0002c020c000b00850002c2824000b00cd0002c22bc000b04830002c155c000b012b0002c04b4000b00050022c0114018b03ad0062c011c018b058f0062c0e6c018b05ff0062c07c4018b00c500d3c21b4034f063500d3c1d14034f083900d3c20ac034f01e500d3c1cfc08d100c584618031611a200c5831b8031603ca00c58415803160e7e04688023c1dd4008f0107024540116025a004580958011604520045810e80116160a0045843180116028e004585438011608fa0045824180116089e00458011801160e26004580b480116027a0045852c8011608a20045824a80116179e004583e680116070e00458540801160b86004582c780116088e004585dd801160e3200458537815f2000b012d0002c04ac000b02290002c0874000b04830002c05a4000b01450002c2964000b04510002c113c000b04a50002c1cdc000b0bcf0002c1f34000b03870002c0f34000b05c30002c163c000b05a3022340006180a000185f580006028e000180a28000602860001852c80006089e000182258000600020005851c8001613b20005841f80016160a0005802280016087a0005821c80016086a000583128001616b20005848380016011a000582fb8001609fe000580028011e150e004780118011e105a0047821782812000b0c050002c0004000b09d90002c20fc000b0b050002c0514000b0a590002c2fac000b00450002c10f4000b04390002c10d4000b0b590002c28e4000b06250002c113c000b008d0002c17dc000b04a50002c241c000b00c50002c20bc000b00050023c112c008f03790023c051c008f013f0023c134c008f04510023c1134008f08310023c2334008f0ab30023c2c0c008f01db0023c19cc008f07fd0023c07ec008f0b290023c2084008f040d0023c155c008f0a030023c02dc008f06710023c189c008f05b10023c074c0c450045806280116105e0045800280116008a004782758011e0cbe004780238069e106201a784668069e166201a783fc8069e0d4a01a7807c82d0a008f00450023c1b4c008f06d50023c20b4008f042f0023c22bc008f04410023c0014008f0c050023c0004008f09d90023c20fc008f0b050023c050c008f013f0023c1144008f03eb0023c112c008f02050023c218c008f003b0023c2514008f09550023c300c008f0c090023c1dd40539) (ReplayFast.packedGroup 4 0x18e089e006382258018e10c6006380a18018e00aa006382da8018e00a6006382288018e01920063801d8018e0c9a0063809f8018e008a006380238018e0cb2006380128018e09d60063832f8018e0da6006380028018e180a006381158018e06f2006385f58018e028a006382698018e0c060063852c8018e0e76006380e18018e17320063810a8018e0e7e006384d98018e0eba0063812a8018e09be006382a08018e06b20063831b8018e0dc209ce802ac04fc00ab0045002ac011c00ab0659002ac009400ab04eb002ac197c00ab06d3002ac001400ab0c05002ac08ac00ab0beb002ac050c00ab0603002ac112c00ab06db002ac253c00ab0107002ac112400ab0357002ac0d6400ab06a5002ac079400ab0b99002ac1cfc00ab09b3002ac1d7400ab0255002ac137c00ab0433002ac28e400ab095303194011e09d60047832f8011e08960047801d8011e10c6004786028011e02d2004780a18011e14b2004782278011e114a004783218011e084e004783528011e0892004785408011e10d2004785d28011e136e04468012c112c004b003b0012c218c004b03790012c0524004b01430012c04fc004b0afb0012c0094008f05650023c0d1c008f03430023c02f4008f039d029c401160896004583ba8011614ba004583ef82202004b044b0012c00ec004b08630012c0de4004b01490012c04fc004b0afb0012c0e6c004b039f0012c17fc004b0345005e400160896))
def a2 : List (Nat × Nat) := [(0,0xba01c40bc8304040019), (2,0x7102f20c1010007c032011), (18,0x7102f2057010007c032007), (34,0x1ac438811802a808003e019), (35,0x35887102f20c102d808003e019), (42,0x35887102f20c102f808003e019), (49,0x35887102f20e1060808003e019)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6350023c0b24008f089b0023c27d4008f054b0023c17d4008f00110023c00fc008f00510023c1514008f0391032c400ee0896003b809f800ee0d22003b83d6800ee0daa003b81bc800ee03fe003b80a0800ee14b2003b8227800ee0c6e003b8165800ee1136003b84fa800ee0a96003b82fa800ee0022003b801f800ee00a2003b82a2800ee072206588012c2ba4004b09070012c0014004b00010012c10c4004b04350012c10e4004b043d0012c1104004b049f0012c3014004b0beb0012c05a4004b01470012c1144004b03eb0012c1134004b03e90012c134c004b06030012c2964004b044f0012c112c004b04430012c10fc004b043b0012c10dc004b04330012c11bc004b0a410012c11c4004b09d90012c1cec004b087b0012c2894004b06a70012c2b64004b046d0012c08dc004b0b210012c1ce4004b065f0012c20ac004b0b430012c111c004b03d30012c00940077003b0023c0d5c008f03590023c290c008f04df0023c00f4008f04ff0023c2264008f00cb0426400ee07a6003b8269800ee08a2003b81f5800ee089a003b81f4800ee144a003b811b800ee17d6003b8000800ee0886003b821f800ee0876003b821b800ee08de003b81f1800ee10f6003b839d800ee13b2003b8219800ee000a003b8218800ee086a003b821c800ee087a003b8220800ee180a003b8225800ee06f2003b80b4800ee027e003b857d800ee14b2003b8227800ee08f2003b801d8011e0a96004782a78011e03fa004784a08011e15ea0047835f8011e08be004785918011e16960ad0801dc04fc00770141001dc1a4400770339001dc290c007704df001dc2aec0fd5002582698009608a2002581f580096089a002581f480096144a002580008009608620025821a8009608720025821e8009608820025824f800960e7600258236800960cbe002585a18009604620025811b8009607c600258002800960896002581bc80096027e002580a0800960c06002582278009610760025827b800960ef6002581ab800960d060025855d800960a9e0025840c8009603e200258337800960b920025810b8009615a20ace8002c0004000b04310002c3014000b022b0002c2fac000b01470002c050c000b04510002c0fac000b044d0002c0fa4000b04d30002c113c000b044b0002c00ec000b00250002c110c000b043f0002c10ec000b04370002c11bc000b0a390002c11cc000b08470002c011c000b00630002c2b9c000b0005002ac2ba400ab0a41002ac1cec00ab0a25002ac08dc15350005860280016028e000580a180016089e00058225800160076000580128001608860005821f80016087600058000800160862000585f580016086e000582378001614720005823980016108e000580318001615ce0005800280156008e0055802a8031613b200c582198031610c600c5821a80316087200c5821e8031606f200c580a580316028a00c5809f8031614b200c5825280316125600c580628043606e2010d81b080436139e010d842f804361056010d84d780436065e010d81aa804360712010d81c6804361002010d85d3804360b2a010d82148043612ce010d80868163a018b044f0062c0234018b01470062c24ac018b01450062c1294018b00ad0062c110c018b043f0062c10ec018b04370062c10cc018b08630062c052c018b0a590062c1b34018b06fd0062c1694018b04f90062c111c018b04c90062c089c018b045f0062c070c018b07e70062c1cfc018b02330062c1d74018b004d02154018e180a006380008018e000a006380128018e08860063821f8018e08760063821b8018e0862006385f58018e08de0063851c8018e08e6006380a18018e089e006382258018e0076006384238018e008e0063802a8018e13b2006382198018e10c60063821a8018e0872006381bc8018e0292006380a28018e027e006380a08018e089a006381f48018e15f60063852c8018e08a2006381ac8018e0a9a006384e78018e10be006380f88018e06720063819b8018e08ae0063823c8018e0a0a006383ae8018e03060063809d8018e017a006381058018e1412006384368018e08e20063805681b8200ab0beb002ac11bc00ab09d9002ac10cc00ab0431002ac10d400ab0439002ac10f400ab0441002ac127c00ab0147002ac051400ab0143002ac113c00ab065f002ac19ac00ab0663002ac198400ab046d002ac20ac00ab073b002ac26bc00ab0215002ac290400ab0ae7002ac129400ab092b002ac0db400ab06fd032d4011e004a004782218011e087e0047821d8011e0002004782188011e17d60047821b8011e08de0047851c8011e08e6004784ec8011e0866004780028011e086a0047821c8011e087a004782208011e17fe00478023801560cbe005583358015617ea00558415826ba008f00010023c10c4008f04350023c10e4008f043d0023c1104008f0bff0023c050c008f08a50023c04fc008f044b0023c1dd4008f044f0023c00ec008f00250023c110c008f043f0023c10ec008f0beb0023c10dc008f046f0023c28e4008f04730023c211c008f09d90023c10cc008f00050023c218c008f0c050023c0de4008f01490023c051c008f0047002ac20ac00ab09af002ac2b9c00ab0143002ac229400ab021f002ac2fac00ab0001002ac009400ab0443002ac10fc00ab043b002ac10dc00ab046f002ac112c00ab003b002ac081400ab0431002ac10d400ab0439002ac10f400ab0441002ac0de400ab01ff002ac04fc00ab0359002ac258c00ab054d002ac115c00ab0941002ac2afc00ab018305c14011e15f6004782258011e06c60047839c8011e017a004783098011e02720047809b82a02004b00050012c218c004b0c050012c2fac004b014f0012c050c004b013f0012c113c004b044b0012c13ac004b06d30012c1b54004b065f0012c0114004b00470012c1964004b0025002ac015400c705b50031c014c00c700630062c1a94018b0bbb0062c142c018b00ef0062c16b4018b057b0062c0d64018b00e50062c11ec0b29) (ReplayFast.packedGroup 3 0x4785c48011e0cbe004784578011e1056004780758011e1776004785288011e0892004785408011e172e0047807c8011e13120047810e8011e0aee0047810d8011e0076004782348011e0336004780ca8011e13b6004784758011e111a00478268822b20077014f001dc04fc00770357001dc1e54007705ad032c40096000a002585f58009608a2002581f580096089a002581f48009609a60025830180096004a003b8275800ee0d4a003b832f800ee0e76003b80e1800ee0e7e003b8208800ee00760047848c8011e0a820840801dc001400770beb001dc2784007706d5001dc112c00770379001dc07fc0077013f001dc050400770a59001dc113c00770691001dc1eb40077003b0023c06cc008f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x829002ac210400ab09af002ac0f8c00ab0acd002ac03ac00ab0447002ac262400ab0adb002ac00fc15a9004784ec8011e15d2004780028011e0002004786028011e17d6004780a78011e08a2004781f58011e09a6004782258011e1482004780d98011e086e0047831b8011e10820047821d8011e087e004782218011e09d6004783698011e0daa) (ReplayFast.packedGroup 1 0x2ac134c00ab0451002ac0fac00ab044d002ac0fa400ab0a25002ac13ac00ab065f002ac2d0c00ab00f9002ac1b5400ab06d3002ac08dc00ab09d9002ac112c00ab))))
def a3 : List (Nat × Nat) := [(2,0x388179060808003e019), (18,0x1c40bc83040c002f016008003200a), (29,0xd6217904001840b405001b808003a019), (35,0x155438817906082c415206101780b0040019), (42,0x1ac4aaa1c40b003041600a904f01c40c203e016008003c019)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x139009dc0b44027702d3009dc175402770b4f009dc2cd4027701e7016a404e6089a013981f4804e609a601398278804e60366013981f1804e60a2601398406804e6159a0139857a804e615720ab48086c0154021b00250086c011c021b02a10086c1a2c021b0ae90086c0004021b0c050086c2fac021b013f0086c112c021b06350086c11bc021b061f0086c10dc021b0b610086c10ec021b043f0086c110c021b04eb0086c197c021b0bbb0086c0314021b00eb0086c1a44021b0a510086c1eb4021b00f905404031609d600c5832f80316177600c582258031606f200c580ff80316027e00c580a08031614b200c58227803160eba00c584e080316125a00c582d680316007600c5832c8031601c200c5837880316020200c58079803160a8a00c583f580316066e049c802ac009400ab021f002ac001400ab0001002ac301400ab022b002ac2fac00ab04d3002ac114400ab044d002ac080c00ab00550062c0314021b06350086c187c021b0b610086c097c021b0a430086c0654021b09db0086c1fe4021b0a3d0086c286c021b06730086c09f4021b01930086c2d14021b0b1b01ff4031600aa00c5801280316008e00c5857480316000200c586028031617d600c580a38031602a200c582268031607d200c58269803160c0600c5822880316089e00c582258031613b200c580628043609ee010d80cd80436032a010d84ed804361482010d80d9804360ff2010d8339804360ffa010d821b80436050a010d811b80436164e010d821d804361642010d814080436087e010d80968043601b6010d8221804361022010d82758043614a2010d84d1804360cbe010d82248043603ee09f28062c2764018b021f0062c2ba4018b00050062c3014018b022b0062c2fac018b013f0062c1144018b03eb0062c1134018b03e90062c134c018b0a590062c112c018b09e10062c1d6c018b02610062c2894018b0acd0062c10cc018b03e30062c08dc018b026b0062c10dc018b077d0062c2d14018b043b0062c2d3c018b02690062c03e4018b03d30062c2934018b07ad0062c277c018b01f10062c0994018b05c905a540156004a005580238015615d20055800080156180a005582258015606f2005585f580156027a0055809f80156089a005581f48015609a60055857d8015614b2005582788015608a200558075801560d2200558285801560f5a00558391801560de2005582a18015604320055807b8015601f2005580fb801560042005583388015603ea0055819e8015609b20055837780156067e005580fe8015608f2005584f880156045a0055802a80316018a010d821d80436086e010d85208043608e2010d81f1804360a26010d8406804361476010d857a8043607ee0ab48062c10fc018b06310062c110c018b01830062c197c09d500558002801560002005586028015617d6005580a78015608de0055816b80156086e005585a780156166a0055821d8015605b2005580b98294a008f0ae90023c0014008f00010023c3014008f0beb0023c053c008f04510023c0fac008f044b0023c011c00ab0635002ac11bc00ab061f002ac246400ab0437002ac2d8400ab043b002ac10fc00ab0443002ac13ac00ab06d3002ac1b5400ab0b89002ac197c00ab08af002ac20ac00ab00eb002ac2eec00ab0a51002ac2a0400ab00f9002ac262400ab0577002ac00ec00ab021b002ac11a400ab019b002ac065400ab09db002ac061c09b50047810f8011e000a004780008011e08620047821a8011e08720047821e8011e0882004786028011e0456004785f58011e02d2004780a88011e027e004782288011e07d6004782268011e07d2004782698011e0c06004782278011e0896004784ec8011e008e0055843d80156144a0055811b8015600aa00c5822180316087e00c5821d80316086e00c582198031608e200c5856c8031607c600c58062804360406010d827b804360efa010d85218043611a6010d85a28043615ca010d85a78043611e6010d83c280436044a010d8571804360fe6010d84918043603e2010d82818186a018b04430062c10fc018b043b0062c10dc018b04330062c134c018b04510062c0fac018b044d0062c0fa4018b0a250062c08dc018b09d90062c0004018b04310062c10d4018b04390062c10f4018b04410062c3014018b014f0062c04fc018b01410062c113c018b044b0062c0314021b065f0086c19ac021b06630086c20ac021b08af0086c26bc021b04690086c03ac021b03570086c24b4021b07950086c16b40c2500c580ff80316089a00c581f48031612ca00c581f180316088600c5821f80316087600c5821b80316086600c582698031608a200c581f580316144a00c5811b8031613b200c5800080316086200c5821a80316087200c5821e80316180a00c582258031606f200c580a780316027e00c5822780316168600c5848480316088e00c5807c803160d1200c580628043601d6010d833a80436080a010d822f80436043a010d847e80436037a010d80d680436158e010d856882c52018b087b0062c1134018b03e90062c180c018b09af0062c26cc018b099d0062c2a141055005582698015608a2005581f580156089a005581f480156008e0055851280156046e005584ec80156120e0055800280156180a005580b480156029e0055809f801560282005583018015614b20055822780156089600558275801560da60055836b801560cbe005584578015600aa00c5827b8031600c600c5807580316171200c584d980316086600c5831b8031606ae00c5849680316086e00c58566803160b5a00c5821d80316088e00c5832c80316087e00c585708180200c704d30031c114400c703eb0031c113400c703e90031c289400c704eb0031c197c00c70b430031c03e400c706d50031c08dc00c70ae90031c241c00c70c050031c053c00c706030031c112c00c70a510031c262400c704490031c00ec00c707710031c11a400c704470031c20ac00c70adb0031c18dc00c7003f0031c0f8c15a9) (ReplayFast.packedGroup 3 0x1838223820ca027704d3009dc180c027707ef009dc08dc027701b3009dc2b34027703e3009dc087c0277022b009dc1144027703eb009dc1134027703e9009dc113c02770513009dc135c02770227009dc06f4027701ad009dc2bc402770425009dc14d40277046b009dc074402770ac7009dc2b44162901398238804e60c6e0139821b804e6018a0139821d804e60886043e807bc043401ef0055007bc009401ef0047007bc2ba401ef0c05007bc112c01ef0379007bc04f401ef013f007bc2bec01ef0a59007bc03ac01ef0691007bc1eb401ef0723007bc150c01ef06c9007bc086401ef00f7009cc03e402730671009cc07d40273033d009cc0cfc027306ef009cc11e4027301fd009cc08b40273))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xc58023803160d1600c581508031613b200c5807b80316027200c580d98031612ca00c58566803160d6200c582178031615d200c5821880316086a00c5821c80316087a00c580a880316027e00c580a08031614b200c5822780316089600c583ae80316138200c580628060e125a018382d68060e0276018380fa8060e0a8a018382d08060e0202) (ReplayFast.packedGroup 0 0xc580ff80316089a00c581f48031600aa00c5808680316180a00c5800080316004a))))
def a4 : List (Nat × Nat) := [(35,0x5550e205e418206101780b0040019), (42,0x1c40bc830413a02f016008003200a), (49,0xd6257f0e205e41820b005482700c205001780b0040019), (98,0x5d20e205e418202f016008003200a), (123,0x1c40bc830405e02c010006402200a), (134,0x1c40bc830415002f016008003200a), (156,0x1744388179056027012007103080b004402000c804802000a), (157,0xd606870e205c01820ad054827c13808c038818406002f)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x10d841980436174e010d84b3804361662010d84a082a02018b01450062c113c018b04a50062c02b4018b09070062c051c018b0a590062c1734018b04b30062c0974018b019b05b74018e09d6006380238018e0cbe006383528018e0386073e802ac014400ab0031002ac080c00ab044f002ac009400ab008d002ac301400ab00ad002ac241c00ab0005002ac000400ab0431002ac10d400ab0439002ac10f400ab044b002ac0de400ab0147002ac051400ab013f002ac134c00ab0a59002ac114400ab044d002ac110c00ab043f002ac10ec00ab0437002ac10cc00ab075b002ac290c00ab082b002ac276c00ab066d002ac19cc00ab07fd002ac26bc00ab01fb002ac2cec00ab00550031c11ac00c704df0031c199c00c706e10031c02dc0a9500318227800c6004a00318046800c6180a00318056800c6120e00318002800c6000200318218800c6086a0031821c800c6087a00318220800c6028e003180a2800c609a60031852c800c608a200318226800c6089600318424800c609fe00318062800c609be00318221800c601ee0031821f800c608760031821b800c60866003180188018e115e006382178018e104e006380cd8018e13b6006383398018e0ffa0063859d8018e08d6006380968280a0063044f0018c0234006301470018c24ac006301450018c1294006300ad0018c112c006303790018c04fc0063038f0018c19fc006306630018c2c84006308670018c268c006301190018c00c40a490051822780146004a0051804680146180a005180a3801461256005180a280146094a005180568014600020051821880146086a0051821c80146087a00518220801460896005181bc80146027e0051803180146018a0051807b8014600a2010d81c7804360cfe010d8331804361642010d8433804361346010d808c8043600620524807bc113c01ef008d007bc051c01ef092b007bc051401ef04a5007bc02b401ef0907007bc084c01ef0435007bc10e401ef043d007bc110401ef0a59007bc0d8401ef0a7b007bc173401ef04b3007bc13e401ef046b007bc24dc01ef0b77007bc2d9408bd0051801280146028a0051822780146011a0051852c8014610920051822580146120e005180a380146180a005180568014609fe0051826f80146115e0051821780146018a0051822180146087e0051821d80146086e005182198014612560051825280146000a005180008014608620051821a8014608720051821e801460882005180a780146027a005180a080146089a005181f48014609a6005183018014608a20051841580146104e005182418014608d2005181ab80146002a00518545801460a8a005182b9801460a4a005180668014600a200f7810d803de06e600f78113803de023e00f7808c803de126e00f7824c803de0cee00f7853e803de070e00f783fb803de122e00f7807c803de149e00f78075803de080a00f782a8803de004e059a8062c112c018b09070062c051c018b044f0062c0234018b00ad0062c13fc018b01450062c2964018b08490062c24ac018b04a50062c0de4018b013f0062c1134018b04eb0062c1b4c018b06d50062c1b5c018b080b0062c1b74018b09a30062c1264018b06df0062c1bf4018b05250062c02dc018b03710062c00c40a95006386028018e028e006380128018e1256006380a28018e089e006382528018e015a006384838018e000a006382258018e06f2006385f58018e027e006382288018e07d6006382268018e07d2006382698018e0c060063803180316018a00f78219803de086e00f7821d803de087e00f78221803de09d600f78369803de0daa00f78352803de0dba00f7832f803de038600f7836f803de0dfa00f78208803de016e00f78041803de06da00f78129803de08f607348062c018c018b044f0062c0094018b008d0062c3014018b00ad0062c241c018b00050062c0004018b04310062c10d4018b04390062c10f4018b04410062c07fc018b01450062c0504018b04510062c0fac018b044d0062c0fa4018b04d30062c180c018b044b0062c1d74018b075b0062c2704018b07b10062c0154018b04df0062c031401ef09af007bc20ac01ef026d007bc19ac01ef01c30208403160d6200c582178031608a200c581f580316089a00c581f48031609a600c5830180316070600c581c480316071a00c5811e80316106600c580e18104200c706b10031c10bc00c7044f0031c009400c7008d0031c301400c701470031c24ac00c701450031c129400c700ad0031c241c00c700050031c000400c704310031c10d400c704390031c10f400c704410031c112c00c703790031c07fc00c7014b0031c04fc00c701410031c296400c700470031c110c00c7043f0031c10ec00c704370031c10cc00c7075d0031c270400c707b10031c24b400c705ad0031c015400c704df0031c018c018b082b0062c2e9c018b09af0062c0e0c018b03550062c1a24018b08330062c259c018b00f905404018e0282006382278018e125a006386028018e015a006384838018e028e006380a28018e029e0063852c8018e0e720063853f8018e0b9a006382598018e0c260063809881e5200ab0379002ac051c00ab013f002ac00f400ab04e1002ac0d0c0a95004780a38011e1256004780a28011e089e004782528011e015a004784838011e02a2004782258011e09d6004783698011e0daa0047836b8011e0dba0047832f8011e13460047836f8011e0dfa0047808c8011e1776004780418011e06da004782128011e08fe05928012c0004004b0c050012c07fc004b044d0012c0fa4004b04d30012c1144004b00250023c011c00ab068b002ac0a8400ab00550031c043400c709d90031c03dc00c706b10031c04e400c701b30031c0f8c00c70acd0031c259400c700c50031c10cc00c704370031c10ec00c7043f0031c110c00c704eb0031c018c0307065f00c1c0394030700db00c1c03840307090900c1c18c40307062f00c1c18b4030701d100c1c24cc030709ff00c1c22cc0b91) (ReplayFast.packedGroup 3 0x3180a2800c6089e00318252800c6015a00318048800c6089600318275800c60dae0031836e800c613460031808c800c6069205248012c0014004b00010012c3014004b022b0012c2fac004b06030012c0094006300310028c07e400a309d90028c11bc00a304370028c10ec00a3043f0028c110c00a300470028c2e640d4900318602800c6028e00318012800c61256003180a2800c6089e00318252800c6000a00318000800c608620031821a800c608720031821e800c6088200318225800c606f2003180a5800c6027e0031852c800c600a200318018801560d62005582178015600c6005580628015600aa010d81c180436065e010d81948043606aa010d81c480436071a010d811d804360d12))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4350015c10e40057043d0015c301400570beb0015c051c005701410015c134c005704510015c1134005700ad0015c1b9c005700310015c110c0057043f0015c10ec005704370015c10cc0057046f0015c27640057075d0015c1d6c00570a430015c276c005706730015c1ff400570b3b0015c11ac0057002b0028c04b40aad003180a3800c61256) (ReplayFast.packedGroup 0 0x15c113c005700250015c0244005709070015c0014005700010015c10c40057))))
def a5 : List (Nat × Nat) := [(18,0x7102f20c1017808003200a), (21,0xe205e418202f0168080032010), (24,0x1ac438817903880bc05a00b), (35,0xd621c40bc81c40c202f016807802000a), (123,0xd605f90e205e418207101780b4046011)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5070086c1a1c021b06590086c03cc10a500c582218031609d600c5832f80316046a00c5848480316160a00c580a28031602a200c582268031607d200c58269803160c0600c585d280316018a010d836e804360226010d808e8043606de010d8478804360f3a010d8352804360386010d853e804360e7e02cc8062c110c018b0ba50062c13ac018b065f0062c08d4018b09090062c2c14018b044d0062c112c018b00b10062c0544018b01710062c0eac018b03c50062c0444018b04c10062c2dfc018b05610062c131c018b02330062c03ac018b02270062c18b4018b06a50062c070c0fcd006386028018e160a006385f58018e0002006382378018e0896006382268018e016e006381058018e004a006380158018e08760063821f8018e0886006382758018e0cbe006380a88018e027e006381f48018e09a6006383018018e0892006385408018e174a006380288018e08e20063803180316075600c581e280316022200c585bf803160ac200c5807580316023e00c583528031610d204468031c110c00c70ba50031c2c1400c704eb0031c197c00c706d70031c05a400c701450031c054400c70a590031c114400c7044f0031c1b7400c701130031c0f5400c704c50031c18b400c704bd0031c047400c700cb0031c16bc00c7084d0031c18bc00c70b650223401460a8200518436801460d4a005180f88201a005704310015c10dc005704730015c28e408dd0025800080096180a002580a380096028a002580a780096027a0025822780096089a0025822580096120e00258012800ae0122002b801580146160a0051800e801460e3e005183d4801460e26005182ab80146017200518114801460256005180968014600c60051802880316087e00c5821d80316086e00c5823880316001a00c5829280316026205508028c114400a3044d0028c110c00a3062f0028c13ac00a306d70028c1b7400a3065f0028c088400a304490028c2a0400a304a10028c2e9400a300510062c1a94018b01c30062c073c1301006384838018e028e006380158018e004a006382278018e180a006385828018e0e3e006381058018e027a0063800e8018e0f9e006380f98018e0426006380008018e08620063821a8018e0872006382268018e07d2006382258018e00c600c5822180316087e00c5822b80316087600c5835d803161166086c8031c301400c709070031c113c00c700250031c024400c7002b0031c2c1400c701470031c007400c705570031c04ac00c702290031c113400c7044b0031c1c7c00c700b90031c1c4c00c707a90031c050400c7092f0031c001400c70beb0031c053c00c704d30031c180c00c704eb0031c1b5c00c706dd0031c197c00c702210031c112400c70a810031c128400c70ba50031c014400c706a50031c070c00c705410031c23e400c7073f0031c18d40ea1005185a78014609d60051832f8014608a2005182258014601d60051850c80146172e0051822380146043a05c28015c113c005700250015c0244005709070015c301400570beb0015c05a4005701470015c134c005706030015c112c0057002b0028c2ba400a307a90028c014400c704370031c10ec00c7043f0031c110c00c704eb0031c1b5c00c7080b0031c197c00c700c50031c043400c70063009cc06cc027307ef009cc1504027303e3009cc2b3402730237009cc2d0c027306a5009cc111c027306cb009cc1e1402730ad7009cc2b540cb1006380868018e17d6006380008018e00560063802a8018e00a20063821b8018e08760063821f8018e0886006382758018e0cbe006385748018e004a006380028018e180a006382258018e06f2006380a58018e028e0063809f8018e0282006382288018e0c6e006381308018e00c6013980cd804e61662013983fc804e613b601398352804e6168601398336804e601f2013980fd81532021b00c50086c2fac021b00010086c00ac021b00550086c0144021b04370086c10ec021b043f0086c110c021b04eb0086c197c021b03230086c1b5c021b0c050086c051c021b09070086c113c021b00250086c0244021b044b0086c2ba4021b07a90086c0014021b01510086c0504021b0a590086c1144021b044d0086c07f4021b00b70086c1b7c021b089d0086c1034021b06dd0086c07dc021b03490086c0d34021b012b0086c12dc021b06090086c2a04021b04a10086c2e94021b010d009cc095c027309f10130404360886010d82268043607d2010d8269804360c06010d8228804360366010d82a08043607c6010d857a804360d4a010d859180436176e062c8062c2fac018b00010062c00ac018b00550062c0144018b04370062c10ec018b043f0062c110c018b0ae90062c113c018b00250062c0244018b03270062c241c018b00050062c3014018b01ff0062c052c018b01470062c04fc018b01410062c1134018b044b0062c18d4018b061f0062c097c018b00c50086c1d74021b09c10086c018c021b09730086c02dc0ab100c585f5803160c6a00c585c48031609d600c5832f803160dae00c5848380316042600c580a38031602a200c5822880316089e00c580cd80316165e00c58598803160ff200c5833d8031604ee00c5835280316046e00c585a180316171e00c580898108a00c7080b0031c113c00c700910031c0ccc00c703270031c0cb400c709070031c112c00c703790031c07fc00c70a590031c1d7400c709c10031c013c00c705a70031c25cc00c7060b0031c1cd400c7042b0031c29dc00c707130031c155c00c703910031c056c00c704890031c1fa400c7012b0031c16f400c700ef04404015616c2005584ec8187a00a3002b0028c2ba400a3044f0028c009400a300910028c241c00a300050028c000400a3044b0028c0de400a30beb0028c051c00a3013f0028c050400a3044d0028c0fa400a306030028c10cc00a3046f0028c290400a304710028c276400a3087b0028c1d6c00a30a430028c267400a309730028c156400a3020b0028c02dc00a3086d0028c07c40a95) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5180318014607620051806280146150200518028804c608e20131837e804c6011e0131808c804c606e201318292804c60b5201318006804c6090205ba8062c1134018b044b0062c02e4018b00b10062c13ac018b065f0062c05c4018b044f0062c1b04018b09d70062c0434018b0ba50062c291c08a5006385f58018e0002006382378018e1472006380128018e00560063821d8018e087e006382218018e09d60063832f8018e000a006386028018e00c600c5836080316021a00c5835280316148e00c5839d8031608a600c5806282902021b044d0086c112c021b00b90086c02dc021b00b10086c13ac021b065f0086c0de4021b014f0086c05c4021b013f0086c113c021b00eb0086c2eec021b) (ReplayFast.packedGroup 2 0x5185f5801460002005182378014608960051822680146016e005181b1801460416005180128014600560051821d80146087e005182218014609d60051832f801460da6005186028014606f2005180a280146027e005181f48014609a60051830180146089e00518582801460dde))))
def a6 : List (Nat × Nat) := [(18,0x38817906080bc040019), (21,0xc6c5d10e2030405c028), (40,0x2fd07102f20c10138080032011), (42,0xba21c40608244058028), (134,0xd621c40bc81fc0e20610138080032011)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x378069800de17d600378000800de004a00378015800de08760037821f800de088600378275800de0cbe00378059800de0d8200378523800de08a6003785d2800de17460037811a800de121200378301800de089a003781f4800de0d4a00378269800de08a2003781f5800de038600378208800de160a00378002800de06f2003780a8800de15f60037852c800de06b60037807a800de07ae0037801b804c608f2013180e5804c6018a01318536818b201e7044f0079c112c01e703a304c7400de02e200378602800de089600378227800de01a6003785f5800de000200378012800de00560037821d800de087e00378221800de09d60037832f800de016600378360800de148e00378229800de174a003785d1800de046a00378484800de0c0600378226800de07d200378352800de09a600378228800de07d6003780e1800de08220037839f800de160a00378002800de06f2003780a8800de027e003780a0800de15f60037852c800de042e003781ad800de0cfa003781eb800de0a9e00378318800de08f2003780f8800de041200378062800de14da0037806f800de006e00f38316803ce0c5e00f38592803ce0c0e00f380e2803ce162e00f380ef803ce0ba600f38474803ce11c600f38100803ce162a00f38304803ce0b8e02c88062c1b5c018b04eb0062c213c018b06950062c1b74018b011102af402ce180a00b38582802ce17d600b38000802ce004a00b38015802ce087600b3821f802ce088600b38275802ce0cbe00b3836b802ce089600b381bc802ce029e00b380a8802ce02e200b3857d802ce14b200b38227802ce089a00b38075802ce177600b38062802ce016600f3805d803ce007e00f38098803ce0d8200f384eb803ce0a0e00f3832c803ce06b600f38079804e60aee0139810d804e6072a0139823c804e6109e0139834a804e60dba013982ae804e60abe01398113804e6022207f68098c112c02630c050098c03ac026300c50098c00fc02630beb0098c0004026300250098c00ac0263043b0098c10fc026304430098c13ac0263065f0098c2eec02630b050098c053c026301510098c1144026304490098c2a0402630b970098c03e4026309890098c0874026305770098c19640263021b0098c296c026304470098c078c026301dd0098c170c026305110098c08a40263022702ae40316180a00c585f580316000200c5801280316005600c5821d80316087e00c582218031609d600c5832f80316177600c58028803160dae00c582258031606f200c580b480316029200c580a780316027e00c5857d8031614b200c5822880316089e00c580778031610a600c582a6803160af600c582bb8031606ea00c58062804c60cae01318379804c60436013181d1804c6147201318224804c6150201318317804c60cb201318319804c6026e0131805e804c6018e01318086804c6088e013182d1804c60d8e01318238804c614820ae08086c134c021b04510086c1134021b01e30086c22d40fe900ef8225803be06f200ef8226803be07d200ef857d803be089e00ef810c803be01f200ef85a1803be08a600ef8540803be169e00ef8069803be121200ef805e803be045e08088062c3014018b0beb0062c0004018b00250062c00ac018b043b0062c10fc018b04430062c13ac018b065f0062c2eec018b01710062c1134018b03e90062c113c018b044b0062c0d6c018b00c50077c086401df00f90077c03bc021b0b430086c114c021b0a810086c1964021b0b4f0086c034c021b05070086c2424021b022f04044031606b600c581ba80316004a00c585f580316000200c58237803160c6600c5860280316005600c5821d80316087e00c582218031609d600c5832f80316177600c5802880316089600c581bc8031602d200c580a480316029e00c5857d8031608a200c58227803160af600c582bb80316043a00c5832b803160de600c581d180316089200c58540803160c5e00c5832c8031603aa00c5809b8031612da00c582e180316017a00c5830f80316088e00c580638168a00a30beb0028c000400a300250028c00ac00a3043b0028c10fc00a304430028c13ac00a3065f0028c301400a3044b0028c0de400a301690028c051400a3014f0028c04fc00a30a590028c114400a3044f0028c113400a300b70028c0144018b06330062c28e4018b00c50086c04c4021b06a50086c03ac021b010d009cc112402730a81009cc2e5c027300f9009cc087402730853009cc1534027306f3009cc0dc402730375009cc18bc027301d5009cc25b4027305c3009cc187c02730447009cc168c0273011f009cc032c10b901318062804c617d601318012804c600a201318319804c614720131831a804c6089601318226804c6016e01318000804c600560131821d804c6087e01318221804c609d60131832f804c6000a013181bc804c603fe0131809f804c6028201318228804c607d6013181f4804c609a601318301804c6089e013180e1804c60e7e01318208804c60ea20131844d804c6123201318497804c60d22054a8062c2fac018b00250062c0144018b06330062c28e4018b06350062c2db4018b044b0062c1134018b00b70062c0004018b002b0062c10ec018b043f0062c110c018b04eb0062c197c018b00050062c04fc018b01410062c1144018b03eb0062c0fa4018b04d30062c180c018b044f0062c1d6c018b00630062c2ecc018b00b10062c1a94018b01c30208402c601e600b18077802c6125a06588028c113400a3044b0028c02e400a300b70028c02c400a30beb0028c000400a300250028c00ac00a3043b0028c10fc00a304430028c13ac00a3065f0028c001400a30c050028c05c400a3013f0028c113c00a304330028c11bc00a30a390028c276400a300510062c098c018b00630062c031402630bbb0098c03e4026300f30098c03bc02630a810098c141c0cb100c5814680316033e0bc48031c112c00c703790031c114400c7060b0031c153400c70a430031c1d7400c701fb0031c19b413b5) (ReplayFast.packedGroup 3 0x51806681db2006f02c9001bc28e40599000985f5800260002000980128002600560009821d80026087e000982218002609d60009832f800260166000983528002603860009860280026160a00098028800260896000981bc80026029a000980a48002602a2000980b88002615f60009822780026046a00098069800260d820009848480026148e0009822980026174a000985d180026026a0009805e80026007e0009801b800260cb2000980ac800261316000984c78002609820009831780026043a0009836e80026022600098262800260c5a000983038002604320009807a800260c6200098004803a601d2013183ea8165a01eb01c7007ac07140c41003780b8800de180a00378225800de089e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x982218002609d60009832f80026000a000986028002602d2000980a08002608a2000981f580026089a000981f48002609a60009830180026089e00098225800260166000983528002603860009839f80026082200098004800de089200378540800de10d2003785d2800de088e0037801b8014606ae005183418014610320051832c801460ed6) (ReplayFast.packedGroup 0 0x985f5800260002000980128002600560009821d80026087e))))
def a7 : List (Nat × Nat) := [(4,0x3881790608080032011), (49,0x2e907102300c104f82400b002000f006402c010), (88,0x1ac423806102c80ec03a019), (98,0xd6217004001fc0f20710350140060025), (119,0xed61c409b03040c20590130080032016), (121,0x7102fc08003f81e40ba05b), (122,0xd620e106c83240ac054), (134,0x3880ff07e837019e0c1)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1190031c1cdc00c704d50031c124c00c703890031c0e3400c70591038d400fe0012003f8000800fe00ea003f8037800fe000a003f8483800fe040e003f83fc800fe046e003f8228800fe089a003f85c8800fe042a003f8602800fe17d6003f80b4800fe028e003f80a2800fe14b2003f8227800fe0896003f83f2800fe03c6003f801f8018e08da006382238018e094a006384958018e011a006384248018e0e4a006383668018e023e006383d78018e154a0063827f8018e0a4a006381e88018e06c20063800681252001300010004c01d40013006f0004c0014001302070004c1fe4001302370004c11440013044d0004c2e44001302150004c301400130beb0004c05a4001301470004c05140013044f0004c002400c700370031c112400c7003f0031c129400c7092b0031c28440e49003f8103800fe0fca003f8228800fe089a003f85c8800fe1482003f854b828b200770b21001dc241c00770147001dc05440077044f001dc112c007709a9001dc132c00770867001dc00d40077011102af400de120e003780b4800de028e003780b8800de089e00378226800de08960037850b800de12f6003782e5800de079e0037805c800de0dbe08668004c0014001309070004c0004001302070004c1fe4001302370004c11440013044d0004c2e44001302150004c3014001301470004c0544001301710004c180c0013044f0004c112c001304470004c1354001308050004c11240013012b0004c25ec00130ba30004c26fc001304a70004c219c00130035053040016000200058103800160ff20005811b8001608a2000582268001617220005810a80016180a000581158001603fe000585f58001602a200058269800160c06000580028002603f20009803d8002600de0009803a8002611060009821e8002608820009824f80026004a0009822180026087e0009821d8002600560009840d8002617b200098476800261566000985818002608da0009848b80026178600098339800260ffa0009818a800260cbe000985908002608e6000984fc800261046000985ac80026061a0009806f800260d3600098004800de1022003782af800de02320037826a800de022204be8012c13ac004b06a50012c197c004b01e90012c0794004b01eb0012c2054088d0005800080016040e000583fc80016046e0005822880016089a000585c880016042a00058602800160456000580ff8001617d6000580a88001602e200058269800160c060005822780016089600058002800961472002584ec8009603660025831980096178a002581478009610ee0025813f8009608660025803b8009611de0025859080096087e002583ae800960886002584ed8009609d600258339800960ffa0025832f80096164e002581458009601b6002580048009605220025826a80096100a002582248009601a60025809a817620013065f0004c047c001306f70004c1574001301290004c12e4001301130540400160c060005831480016000a000985b6800260c66000982398002608de0009821d80026141a0009821f8002605e2000985cc8110a000b06350002c081c000b07f90002c07fc000b083f0002c09cc000b002b0002c10ec000b043f0002c110c000b00050004c2ecc001308ef0004c1a94001301e90004c0794001301eb05114001603fe000582288001607d6000582268001607d200058269800160c06000581018001600ee00058442800160d4a0005847c8001614fa000583838288a00030c050000c08ac00030beb0000c04fc000301410000c29640003044f0000c112c000300010002c0014001300250004c00ac0013043b0004c10fc001304430004c13ac0013065f0004c0024006f0037001dc1a9400770bbb001dc02cc00770b43001dc03e4007700e9001dc18d40077046f001dc18cc00770b6d001dc097c00770063001dc2ecc007701fd001dc00fc0077092d001dc00ec026306590098c036c026302170098c25ac0263062f0098c080402630b190098c062c10ad00e985f5803a6000200e98012803a6005600e9821d803a6087e00e98221803a6180a00e98115803a6000a00e98004803a6006e00e98352803a609d600e9832f803a6016600e985a1803a601f200e98225803a606f200e9809f803a6028200e98226803a607d200e98301803a614b200e98227803a6147200e984ec803a60c6600e98131803a6115600e98219803a600c600e9801e803a6007e00e98074804c610f6013184ce804c61486013182a7804c6125a0131832c804c612d601318080804c607ae013182f3804c6009e0131819d8137a01d3013f0074c001401d30beb0074c000401d300250074c00ac01d3043b0074c10fc01d304430074c301401d3022b0074c002401d300370074c1a9401d304eb0074c197c01d300b30074c2d0c01d300f90074c276401d30a390074c098c01d306330074c10cc01d300630074c07f401d308ab0074c2eec01d3014f0074c134c01d304510074c085401d301bf0074c290401d30bf70074c1d7401d301950074c27c401d303ff0074c087401d3018d0074c15ec01d300db0145402ce17d600b38000802ce004a00b38015802ce087600b3821f802ce088600b38602802ce045600b38002802ce001200b3801b802ce0d4a00b38228802ce07d600b38226802ce07d200b38269802ce0c0600b3839e802ce0ff200b38512802ce042a00b38028802ce033600b38059803a6147200e983f7803a6115600e9812c803a617ee027e8059c1fe401670beb0059c0014016700250059c00240167073d0059c134c016704510059c0fac0167044d0059c0fa401670a250059c01440167019b0059c0854016700010059c00ac0167043b0059c10fc016704430059c30140167022b0059c00dc016706a50059c18d4016702730059c095401670b890059c06bc01670bf701384014609e6025e801bc13ac006f065f001bc1144006f03eb001bc1134006f03e9001bc134c006f0603001bc1cec006f01c3001bc2e64006f0411001bc13cc04bd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1f9001fc1144007f044d001fc2e44007f0b59001fc2904007f0435001fc2f64007f0439001fc11b4007f043d001fc127c0881000980fc8002608a200098226800260002000985c88002617d600098004800fe007e006382248018e00c6006f85ac801be1482006f821a801be17b2006f821c801be08da006f821e801be093e04408031c301400c700050031c04ac00c704510031c113400c700010031c2e4400c702150031c054400c702070031c1fe400c702370031c05c400c701470031c113c00c7044b0031c241c00c709bf0031c00d400c7055d0031c298400c700270031c007400c700210031c129c00c704b30031c25ec00c7006f0031c051400c70a590031c023400c708490031c176c00c7) (ReplayFast.packedGroup 2 0x6380a28018e089e006380468018e14b2006384248018e120e006380a48018e028e006380a88018e02e2006382288018e089a006382258018e0256006384bd8018e0966006384df8018e094e006380108018e003a0063801a8018e14c2006382ae8018e0232006384ca81cda007f))))
def a8 : List (Nat × Nat) := [(0,0x1c40bc8304040019), (2,0x1c40bc830405c019), (4,0x3b597e83881790608180032011), (18,0xd621c408083c0182060), (27,0x7030e205e410007f03e81c406002f), (29,0x7030e205e410007903901c40d406401800bc042011), (31,0x7022fd071018206001600a0042011), (40,0x6082c413c09001700a003c010), (49,0x3b507102f208003f81c407003001780b4042011)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7780b4801de02a20077852c801de089e00778224801de1502007780f1801de0226007781ea801de088e007784ef801de0802007785df801de01ca007785dc81d7200e304eb0038c197c00e306d70038c05a400e301470038c054400e301710038c113c00e3044d0038c26b400e304cb0038c112400e30a810038c158400e301e30038c044400e304470038c17f40db9006f8275801be0cbe006f8405801be02d2006f80a3801be028a006f80b8801be089e006f8226801be094a006f8495801be135a006f8433801be0892006f83d7801be03c604468024c20fc0093087b0024c241c00930beb0024c018c009304350024c10e40093043d0024c1104009301470024c05140093044f0024c112c009304330024c2904009304a50024c24ac0093008d0024c012400df065f0037c19ac00df06770037c198c00df082b0037c1b7c00df07130037c1bf400df01190037c26bc00df00830037c0db400df05250037c0d2409bd0049822780126107e004985f58012610f60049852080126011a00498000801260866004983ac801260ff2004980b480126028a004982288012607d60049852c801260092006f82d2801be0b9a006f8292801be06e6006f81b6801be03ea006f8037801c60892007180f1801c6088e00718261801c6043600718081801c60dea075c8037c051c00df092b0037c051400df044f0037c129400df09070037c05c400df04510037c113400df044b0037c04ac00df09270037c26fc00df0a0f0037c135400df03470037c0d2400df0ba305d340126089e0049841f8012617d60049843d8012614820049804680126028e0049849580126028a0049825280126000200498219801260eb2004984838012600c60049821a8012608720049821e801260882004980b8801260286004982288012607d60049830180126089a004982258012616de0049849b80126141e004982ab80126100a0049851a80126016e0049805c8012603ee00498224801260eba004984a8801260ad2004983ad80126043a05c08004c21ec001307f90004c241c00130beb0004c051c001301510004c05c4001306030004c113c0013044d0004c112c0013012d0004c108c001304250004c036c001303b70004c0014001304430004c10fc0013043b0004c10dc00130a410004c24ac001306670004c0464001309370004c02e4001306770004c2014001305d902244001609d60005836b8001614a20005832f800160892000585408001603c6000584f18111a00030beb0000c051c000301510000c134c000304510000c113c0003044d0000c112c00030c050000c08ac000300010002c081c000b0b910002c1fe4000b02150002c08dc000b00050004c241c001300090024c13ac009306d70024c00940093065f0024c28340093007b0024c01dc009300710024c011c00930a410024c0154009309e10024c10dc0093043b0024c10fc009300490037c06cc00df02570037c065400df09db0037c19cc00df07fd0037c2c9c00df062f0037c108c00df04250037c036c00df03b70037c294400df04490037c27cc00df01f704d44012600020049860280126045600498103801260ff20049800480126004a004985068012617d60049822880126089a004985c880126000a0049803d8012600e2004980238012614820049821b8012608760049821f8012613c20049802a8012600ee00498275801260cbe0049836b8012604260049811b80126042a004980a88012602e2004982278012610fe0049812a80126165e0049851e801260c5e0049822380126025a004982128012601b6004984ab8012613c60a808023c00c4008d0009800280026120e0009800080026040e000983fc80026046e0009822880026089a000985c880026042a00098602800260896000981bc8002617d6000980a38002602a20009809f8002607d20009826980026089e0009822180026087e0009821d80026086e00098219800260012004985068012600f60049803b8012600e200498024801be0862006f8237801be1482006f821a801be13b2006f821c801be0eb6006f83ae801be087a006f84ed801be0ce6006f8336801be0ffa006f81f2801be03f6006f8593801be08d6006f8333801be0846006f8105801be016e006f8112801be0a62006f80f881662001300050004c0004001302070004c1fe4001302370004c11440013044d0004c2e4400130c050004c2fac001301470004c0514001301710004c113c0013044b0004c002400df00630037c10d400df04390037c10f400df04410037c01d400df04a50037c24ac00df006f0059c02cc01d308930074c07a401d301e50074c07ac01d308170223402ce000a00b38483802ce000200b38103802ce0ff200b3811b802ce08a200b38226802ce172200b3810a802ce180a00b380b4802ce028e00b380a2802ce02e200b38301802ce089e00b38225802ce0dbe00b383d7802ce017200b38223802ce13ae00b384028112200df049f0037c197c00df006f0236401d614820075841f801d616c2007584ec8187200df065f0037c198400df049f0037c1a0400df00050037c241c00df00010037c081c00df07f90037c08dc00df04510037c113400df0b910037c085400df0c050037c05a400df01470037c051400df01710037c113c00df044b0037c129400df092b0037c196c00df06df0037c1ebc00df00b90037c275c10c1006382188018e0c52006384ec820fa001300050004c241c001300010004c081c001307f90004c08dc001304510004c113400130b910004c085400130c050004c112c001303790004c2fac001301690004c051c001301450004c113c001300090031c197c00c7003f0031c018c00df04a50037c24ac00df00350037c1fec00df006f003ac2c7c00eb0381003ac0e1c00eb038b003ac0f4400eb063f003ac1c9400eb08610236400d6028e003580a8800d6024a00358389800d602320035801a8157200df01f90037c18ec00df06770037c2f6400df04410037c10c400df043d0037c10e40869) (ReplayFast.packedGroup 3 0x7830059c013415e5007b843d801ee0366007b8000801ee0492007b8275801ee0cbe007b83fc801ee120e007b8228801ee07d6007b8301801ee15f6007b852c801ee089a007b8225801ee0236007b81dd801ee076e007b81dc801ee088e007b826a801ee100a007b851a801ee06f6007b8224801ee04ae007b823c801ee0256007b8514801ee06be0656803bc1fe400ef0049003bc10dc00ef043b003bc10fc00ef0443003bc01bc00ef04eb003bc197c00ef06d7003bc21ec00ef01b3003bc241c00ef022b003bc05a400ef0151003bc05c400ef044f003bc01c400ef03ab003bc01dc00f7012b003dc239c00f70561003dc044c09a9007781d5801de0c6e00778000801de04920077832f801de0ff2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x437003bc10ec00ef043f003bc110c00ef062f003bc13ac00ef06d7003bc197c00ef006f003bc092400ef0637003bc01dc00f7007b0059c26b4016709a90059c132c016704490059c2a04016701f70059c0014016709c70059c2d3c016701e30059c2a64016700e10059c04cc01670bb90059c111c016709e10059c2154016702570059c0f4c0167) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x83f0024c00240093087b0024c1fe4009309070024c0004009301690024c051c009301510024c05c4009301410024c113c0093044d0024c112c009301b30024c012400ef) (ReplayFast.packedGroup 0 0x930beb0024c018c009304350024c10e40093043d0024c11040093))))))
def a9 : List (Nat × Nat) := [(0,0xe205e4182019), (2,0x35887102f210106082000e206e036814006002f), (4,0x35797443881790608280100071030813c06002f), (26,0x5e410007103580f807603001780b4042011), (35,0x6b10e205e40e206101780b403c010), (36,0xe205e41820a9050024010007103080c005e010), (49,0x5f80e20304050010), (55,0xd621c40bc840418208003880c005e02d), (56,0x1ac43881790808304100071036019006002f), (58,0x17e83880c105880b0050010)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4981e98012615be0049808f8012604ae004980d982b82005f04430017c1b5c005f04eb0017c0024005f0a9f0017c081c005f09070017c2fac005f01690017c1144005f03eb0017c1134005f03e90017c134c005f0a590017c00b4005f00470017c097c005f09e10017c0984005f0a250017c2b34005f0b430017c111c005f0ae10017c0f4c005f01030261400b60886002d80b4800b6029e002d80b8800b60286002d80a0800b6089e002d8225800b609ba002d8026800b6152a002d832c800b601fa002d84bf800b6020a002d83d2800b60d9e002d8224800b60b66002d8223800b60c5e002d85b2818b2005300050014c0674005301a10014c002400530a9f0014c20fc005302070014c241c005301430014c05040053044f0014c112c005304330014c1d740053075b0014c21540053004d0014c2a54005300710014c00a4005b0b890016c1964005b04f50328400a600120029854f800a6040e00298483800a617d600298031800a6086a0029821c800a6087a002980a3800a6028600298227800a6089a00298225800a600920029839c800a6105600298014800b6144e002d83ff800b6016e002d84d7800b60fc2089c8014c113c0053004d0014c002400530a9f0014c081c00530beb0014c018c005304350014c10e40053043d0014c050c005301410014c00a4005b002f0016c00b400ef046b003bc137c00ef09af003bc0d4c00ef0351003bc254400ef096f003bc225400ef0449003bc111c00ef0b65022f401c617d6007180a2801c60282007183d8801c606ba0071803a801c612de0071856c8111a00df01430037c050400df038d0037c1c2c00df06510037c26bc00df035d027a401260286004984838012608960049822780126009a0049854a801260882004980b480126029e004980b8801260282004983bb801260c260049838b801260b66004984bf801260f4a004980178012608be0049822480126088e004985b2811aa00130a9f0004c1ac4001302070004c241c00130beb0004c018c001304350004c10e40013043d0004c1104001300010004c050c001301410004c180c0013044f0004c112c0013065f0004c19ac001304eb0004c198c001304430004c10fc0013043b0004c272c001304370004c080c001304330004c1d640013082b0004c0674001309af0004c1d6c001308550004c26ac0013004d0004c2a540013035d0004c1c2c0c25000584838001617d60005803180016086a0005821c80016087a00058220800160002000580a380016028a0005852c80016089e000582258001610f6000580028002613b200098004801260cbe00498275801260cc6004983308012608860049821f8012608760049821b8012608de0049803a80126106e004982528012612560049804680126111600498510801260cee00498292801260aea00498417801260dbe0049800780126010609028004c0014001309d90004c2d84001306ed0004c21ec001307f90004c241c001300010004c2fac001301690004c051c00130a590004c11440013044f0004c112c001304530004c0024009300490037c112400df01e30037c111c00df03d30037c17e400df00710037c10dc00df043b0037c10fc00df04430037c01bc00ef06dd003bc015400ef02b3003bc1ea400ef0a21003bc032c00ef0bdd0417401c613b2007185f5801c600c60071821a801c608720071821e801c6088200718000801c602d2007180a3801c614b200718237801c600ea0071841b801c612560071849b801c6144200718261801c60206082e8024c241c009302130024c0004009301470024c05c4009304510024c113c0093044d0024c112c0093012b0024c26fc009309ad0024c264400930a4b0024c1c6c009301f70024c110c009300cb0024c08740093043f0024c10340093043b0024c1aec009308370024c1704106100098002800260dda000982298002613b2000985b08002610f600098483800260002000985f58002602d2000980a380026028a000980a88002602e2000982268002607d200098269800260c060009822880026089e00098225800260756000981d680026094a000985908002600ea0009802a8002605660009821b8002614420009821d80026105e0009821f8002608860009827580026177e0009822380026100a00098224800260256000984df8002613220009838d80026138e000980fb8002613c200098287800260c620009849080026031e0b8c8002c1fe4000b09070002c084c000b022b0002c2fac000b00630002c10d4000b04390002c10f4000b04410002c0004000b01690002c05c4000b04d30002c113c000b044b0002c20fc000b06b10002c10bc000b00090002c0124000b02770002c18d4000b027b0002c21fc000b046f0002c091c000b0b210002c10dc000b043b0002c10fc000b04430002c13ac000b065f0002c001400e303ab0038c01c400ef012b003bc294400ef08e7003bc039400ef00e1003bc135400ef0631003bc18b400ef0991003bc1c6c00ef0699003bc1d3400ef050f05a4401c6075600718221801c609d60071832f801c60ff20071852c801c608a200718227801c6089200718540801c603c600718089801c607aa00718223801c613be0071808d801c60f0a00718300801c6177e00718316801c60c7a0071850d81d72000b0beb0002c20fc000b00490002c11bc000b04370002c10ec000b043f0002c110c000b04eb0002c197c000b02130002c21fc000b02110002c09ec000b0b210002c0004000b02470002c18d4000b00630002c10d4000b04390002c10f4000b04410002c0024000b02770002c21ec000b07f90002c241c000b01690002c051c000b01510002c05c4000b01410002c113c000b044d0002c112c000b09ad0002c26a4000b04cb0002c01c4000b04490002c2a04000b01f70002c001400ef09c7003bc2d3c00ef01e3003bc2a6400ef00e1003bc04cc00ef0631003bc111c00ef09e1003bc18b400ef0a1d003bc0f4c00ef0783003bc095400ef0855003bc013415e5) (ReplayFast.packedGroup 4 0xb00010002c2fac000b01690002c134c000b06030002c2964000b00050014c081c00530a9f0014c1ac4005300090014c00a4006302470018c1d64006304670018c0914006302510018c10cc00630b210018c10dc0063043b0018c10fc006304430018c13ac006300310024c011c009308290024c09240093019b0024c06cc009307ef0024c01dc009302410024c2d0c009304470024c0f4c009301030024c2b84098500318000800c6000a0031854f800c60052003183ac800c608660031821b800c608760031821f800c6088600318275800c604a200318590800c60472003184d8800c617d600318123800c6001200318103800c6120e00318269800c60c0600318017800c60492003180d9800c60fde0031803b800c6168600318223800c607a60031857082b7a005f01470017c0514005f01430017c113c005f04a50017c24ac005f00310017c1b74005f0ae70017c0db40df900298002800a600120029854f800a6040e00298483800a617d6002980a3800a6028a002980a1800a6089e002980d0800a6033a00298014800be086e002f821d800be087e002f8221800be0da6002f8017801260eba004981298012604aa004984d9801260092007b8223801ee00ee007b831b801ee094a007b8495801ee0062007b836e801ee15ce007b81b681bf200ef01b305664012617d60049812a8012608860049836b8012609d600498360801261502))
def a10 : List (Nat × Nat) := [(2,0x1c40bc830410007103080c005e010), (4,0x3b507102f20c1050818405e010), (22,0x3b59a2438817906082000e206101f008003e01d), (23,0xd625540e205e40e203001780b404001f), (55,0x2d405e412006102d80f807602f010007c03a010), (56,0x76b2fd1744388179060818406002000e8068020005), (59,0x1c407e830415a0a9)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x43d0018c1104006300010018c050c006301410018c1144006303eb0018c1134006303e90018c113c00630acb0018c2634006304eb0018c093c006304430018c06840063019d0018c10fc0063025b0018c099c0063043b0018c13740063004d0018c10dc006307770018c01c4006308d902b1400b617d6002d8002800b6107e002d85f7800b6120e002d8358800b600c6002d821a800b60872002d821e800b60882002d8000800b602e2002d80a1800b60282002d8228800b607d6002d8226800b607d2002d8269800b60c06002d8227800b60896002d810a800b615d2002d843d800b61722002d8512800b61596002d8108800b60012002d85a1800b609d6002d84c6800b613f6002d8221800b604de002d8127800b61592002d821f800b6033a002d809a800b61396002d8133800b60a0e002d826e800b6009a002d854a8184a000b0beb0002c018c000b00050016c00c4005b002d0033c02cc00cf00670072c085410f5002d8000800b617d6002d80b4800b602e2002d8301800b614b2002d8227800b6089a002d8225800b60dda002d854f800b616c2002d85b6800b613b2002d8179800b60c66002d815a800b608e6002d8172800b608de002d8510800b60876002d8417800b6087e002d806d800b60886002d817a800b609d6002d8402800b60cbe002d8224800b601a6002d809a800b60bb2002d8177800b6015a002d8418800b600da002c8056c2a7c015b044d0056c0fa4015b04d30056c0814015b018f0056c22fc015b09210056c1af4015b03ed0056c0f7c015b0b470056c05e417ad006780028019e17d6006780b48019e0c060067852c8019e08a2006782278019e089a006782258019e107e006780248019e00560067821d8019e087e006782218019e09d60067832f8019e01660067843d8019e00ce00ad8028802b6168200ad803d802b6015a00e580748039601a600e5806380396089200e585408039617ba00e584028111a015b0beb0056c0014015b00490056c02cc015b087b0056c019c015b00510056c2d04015b007b0056c20fc015b002b0056c10ec015b043f0056c110c015b04eb0056c197c015b00ad0072c00c401cb01690072c054401cb044d0072c0fa401cb04d30072c180c01cb0a590072c09cc01cb08a90072c2ed401cb02710072c09d401cb00e5007ec03f4025300db0094c0454025309c70094c111c025304010094c20140253011d05ba403f609d600fd832f803f60dae00fd80b4803f602a200fd8227803f6150200fd826a803f60d7207c48074c2fac01d300050074c012401d300b30074c21ec01d300670074c014401d30b410074c01ec01d3083f0074c00ac01d3043b0074c10fc01d304430074c13ac01d3065f0074c02b401d300310074c05a401d3044f0074c28e401d301b30074c09fc01d300e9007ec2d0c01fb0a81007ec135401fb005b007ec054c01fb011f0297403a6000a00e9851c803a6016600e9843d803a6036600e9813f803a617d600e98024803a600ce00e98028803a6168200e9803d803a6107e00e98015803a6087600e9821f803a6088600e98275803a60cbe00e9836b803a6006200e980b4803a602a200e980b8803a609a600e98301803a614b200e98226803a6089600e9806d803a6088e00e98402803a6052600e9809a803a60bb200e98145803a601c200e98143803a601ca00e984e3803a616e209e48070c05fc01c307d90070c14fc01c301c905a44036e020600db808f8036e07a604c28033c02cc00cf087b0033c2fac00cf00050033c20fc00cf002b0033c10ec00cf043f0033c110c00cf04eb0033c197c00cf00490033c02b400cf01690033c05c400cf04510033c0fac00cf044f0033c218c00cf00db0033c01b400cf00670070c01ec01c300e10074c28e401d301b30074c28d401d3027f0074c0a4401d3011f0074c2ccc01d30a810074c24ec01d30ab10074c0a2401d30a1d03184038617d600e180028038601b600e180368038600f600e180338038610c600e180598038610f600e1841f80386005600e1821d80386087e00e182218038609d600e1832f80386009200e180188038602d200e180a480386028a00e180b880386028600e182268038607d200e18269803860c0600e1852c8038608a200e1822780386089600e1831a8038604e600e185c480386115200e185e68038604e200e1822380386023e00e1839880386166600e183c2803860c0200e1822480386150200e1832c80386172600e181bd80386008600e184ba8038603ea00e185de80386068e0982806dc218c01b700b3006dc2fac01b70005006dc20fc01b7002b006dc10ec01b7043f006dc110c01b704eb006dc197c01b70049006dc02b401b70031006dc113401b703e9006dc134c01b70603006dc2d0c01b7002d006dc01ec01b700db0070c09cc01c308a90070c2f3401c302710070c111c01c3011f0070c0f4c15bd00db85f58036e000a00db84318036e006200db841f8036e005600db821d8036e087e00db82218036e09d600db832f8036e005a00db803d8036e015a00db85a18036e016600db843d8036e009200db82288036e07d600db851c8036e036600db851a8036e04fe00db81488036e023e00db81e982b7a01670beb0059c00140167083f0059c00ac0167043b0059c10fc016704430059c13ac0167065f0059c0124016700ad0059c00c4016702070059c06fc016701a10059c067401670aed0059c01ec016708630016402b617d600ad8002802b6006200ad8228802b607d600ad8226802b607d200ad8269802b60e7a00ad83fc802b6144a00ad841f802b6040e00ad8015802b6087600ad821f802b6088600ad8275802b60cbe00ad8024802b6034200ad80ce802b600a200ad803d802b610c6002c803dc095400f70a39012c401260002004985f580126048e0049851c8092a006302370018c05cc006301770018c1cf400630b0d0018c20fc006304430018c00ac0063043f021d40016005200058002800c6046e003185dd800c6001207f88014c02b415d1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x6785f58019e048e0067832380952001302070004c2fac001300050004c20fc00130bef0004c241c001301430004c05040013044f0004c112c001304dd0004c013400130a950004c002400cf04370033c10ec00cf043f0033c110c00cf06d50033c2fc400cf06590033c18d400cf082b003740026089e000980268002602820009826e800260062000985f580026000a0009841f8002617de000980048019e040e006784838019e0426006780318019e086a0067821c8019e087a006782208019e0286006782378019e00e2006780da8019e11b2006784388019e0ca207c68018c2fac006300050018c20fc00630bef0018c0024006302070018c241c006302130018c018c006304350018c10e40063) (ReplayFast.packedGroup 2 0x4c0014001300010004c2fac001306030004c1144001300310004c06fc001300670004c002400df006f0038c06d400e302470038c16fc04bd006f8127801be0b7e02668033c06fc00cf06b10033c000400cf06030033c019c00df0bf10037c06d400df04430037c09bc00df043f04e54019e0002))))
def a11 : List (Nat × Nat) := [(2,0x38817906081c40c2010), (4,0xe205e41820a10480184060010), (20,0x1c406081c406202f), (22,0xe205e41820900400184062010), (36,0x7102f20c104c024005c010), (61,0xe2030413809001700a0038010), (86,0x2e8071019e0c104f8264122018), (109,0x17c04001f40f207103080f005a01d), (112,0xcf064830417c0b7054828013e099)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa590004c11440013044f0004c11340013044b0004c241c00130009002dc2d6400b70435002dc10e400b7043d002dc110400b7049f002dc274c00b70663002dc198400b70681002dc2c8400b7045d002dc1a1400b7002d002dc016c00c305bf0030c067400c3018f0030c21ec00c30a410030c2de400c3082f0030c20b400c30b430030c10bc00c308af0030c019400c300610033c13fc00cf00cb0033c032400cf0bdd0033c25ac00cf07470033c201400cf07610033c1a5c1111006580fc8019616f20065809e8019602820065852c80196089e006580f6801960bea006584fb8019603ee0065845b801960cca0065806e811aa00c300010030c04f400c301410030c113c00c3044d0030c19c400c304df0030c002c00c307910030c154c00c301fb0030c07c417ad005b83718016e0886005b821f8016e0876005b821b8016e0866005b85f58016e16b2005b821a8016e0872005b821e8016e0882005b824f8016e10e2005b83308016e1642005b822e8016e0d0a005b84158016e0d02005b84e98016e000a005b80008016e02d2005b80a08016e09a6005b83018016e14b2005b82288016e089e005b815c8016e106e005b82728016e057e005b85208016e15b2005b803c8016e0fde005b83a38016e1686005b811b8016e0206005b81e98016e17ba005b82618016e019a005b81138016e0fda005b80fa8144a005b00010016c2fac005b044d0016c0fa4005b04d30016c180c005b04f70016c2d04005b0a41041b40026120e00098109800260dc60009822180026087e0009821d80026086e0009821980026000a000980fc800260002000980a380026028a000980a080026089a000981f48002609a60009852c8002608a2000982278002608960009810880026011a000984248002609fe00098004800b6005a005b83fc8016e00b6006185a080186032a006184ed801860ce600618464801860ffa00618594801860ce2006182168018605860061849880186111a006184888018603c202c6802dc112c00b70907002dc051c00b70005002dc113c00b7008d002dc13fc00b70211002dc084c00b701f9002dc051400b70141002dc016c00c304410030c10f400c304390030c10d400c304310030c2de400c3082f0030c1c9c00c309050030c0d5400c3004f04814016e089e005b80a08016e028a005b80008016e000a005b80468016e14b2005b84248016e0896005b84838016e028e005b827f8016e005a005b83718016e0886005b821f8016e0876005b821b8016e0866005b84388016e089a005b824f8016e13a6005b83308016e1642005b822e8016e0d0a005b84158016e00b6006180c78018600c20065848e801960ce20065826f801960fb6006582ab801960f320065800680196010a006581b7801960a4a006581e4813b200c306630030c1fe400c302370030c112c00c309070030c051c00c300050030c113c00c3008d0030c13fc00c301450030c296400c308490030c05a400c301410030c134c00c300790030c2dac00c300150030c1c9c00c30b430030c194c00c305250030c15cc00c302010030c013c00c3095b0030c0dbc00c307c30030c147400c304850030c1c3400c301f70030c160400c303c902ab4016e0dc6005b82218016e087e005b821d8016e086e005b82198016e1192005b82728016e09be005b803c8016e009e07268016c0814005b06e30016c110c005b043f0016c10ec005b04370016c10cc005b02070016c0674005b083d0016c1c9c005b08c90016c013c09bd000980008002617d60009843f80026033a02b88002c087c000b00010002c2fac000b01470002c0514000b04d30002c180c000b044f0002c1134000b00630002c10d4000b04390002c10f4000b04410002c0014001300090016c1bb4005b0b9b0016c2a7c005b0b610016c227c005b09d90016c21c4005b06e30016c0ba4005b02150016c21e4005b029f0016c0ae4005b04430016c0234005b0a210016c10fc005b02cf0016c10ec005b07670016c10dc005b046f0016c1de4005b042f0016c22bc005b002d002dc20c400b7018f002dc248400b70067002dc22e400b70179002dc1ad400b70935002dc2f5c00b70a1f002dc1f4400b703df0295400b60286002d80a0800b6089e002d8225800b600da002d826e826aa0013044d0004c0fa40013002d0004c08dc001306410004c00240ff1002d85f5800b6000a002d841f800b617de002d8483800b600c6002d821a800b60872002d821e800b60882002d824f800b60d02002d8000800b602d2002d80a5800b60292002d80a3800b6028a002d80a7800b608a2002d81f5800b6089e002d8225800b6005a005b80048016e10f6005b84358016e10e2005b84e98016e04f2005b83af8016e049e005b80d98016e0506005b80468016e00b6006181338018600de0061851a801860e8e006184cb801860f5e006183b9801861526006185408018609da006183298018606f6006181e980186010a00618368801860fb6006185d88018600ca00618030802ce0cba00b3807f802ce0fa605e68038c145400e305b70038c0fbc00e303f1058b401be04ce006f811f801be04de006f8371801be0886006f821f801be0876006f821b801be0866006f8415801be135e006f8227801be011a006f8438801be028a006f80a1801be0282006f8225801be04b6006f85aa801be10aa006f83b3826aa00b70005002dc002400b7086b002dc08fc00b7026f002dc1b8c00b70443002dc10fc00b7043b002dc10dc00b70433002dc20ac00b709af002dc2fac00b7083f002dc2fbc00b7044f002dc21ec00b70279002dc06cc00b70283002dc023400b70001002dc093c00b70147002dc051400b70141002dc134c00b70a59002dc113400b70b41002dc063c00b7025b002dc1d9c00b70031002dc019c00b701ef002dc05ec00b704df002dc23ec00b7004f002dc003c00b701fb002dc1ecc00b7005b02c24019e120e006782288019e0896006782168019e104a006782708019e03ee051c8018c05f40fb1) (ReplayFast.packedGroup 4 0x1306e30004c110c0013043f0004c10ec001308710004c0014001301f90004c000400130beb0004c0504001304d30004c180c001304510004c113c0013044d0004c0814001300090030c2fbc00c308370030c2de400c308cb0030c16fc00c30b410030c21ec00c302370030c20bc00c3005b0030c2dac00c300150030c018400cb06290032c28e400cb06250032c10e400cb043d0032c110400cb09d30032c2d0c00cb06530032c019400cf00dd0033c039c00cf030f0033c03840615006580a780196027a006582a880196114e006580fb80196043a05c08030c2fac00c300090030c2fbc00c300010030c20dc00c30b410030c20bc00c300050030c1b8c00c304430030c10fc00c3043b0030c081400c308cb0030c21ec00c3005b0030c005400c3044f0030c050400c30b6b0030c114400c306030030c16fc00c302370030c113400c3018f0030c07e400c30b790030c21c400c3014f0030c04f400c303eb0030c13c400c304350030c11cc00c304390030c28e400c30bb50030c1f0400c3043d0030c0bdc00c304630030c110400c300e70030c1e6c00c304610030c150c00c303df0030c07c417ad005b821b8016e16b2005b851f811ca001302050004c1b8c001304430004c10fc0013043b0004c10dc001308710004c0014001301f90004c2fac001301690004c051c001301710004c0504001304d30004c180c0013))
def a12 : List (Nat × Nat) := [(2,0x1c40bc83040c2010), (4,0xe205e41e00c104f81c00c2030), (22,0x17e8388179060827c13a02c), (24,0x16e0a9050027c132085), (45,0x18d83880c105880b8058028), (56,0x1ba0da0608274132088)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x90059c03ac0167014f0059c04f4016701430059c134c016706030059c11440167044d0059c07bc016709690059c20c4016708cb0059c16fc0167018f0059c08dc016700b3006ec07dc01bb0723006ec07c401bb07d9006ec14fc01bb0825006ec086401bb03ff006ec0874114d00b38228802ce0c0600b382df802ce046e00b38226802ce031e00b38269802ce0b8200b3828e802ce043a00b38412802ce114e00b381ee802ce0432084a8039c001400e701f90039c2de400e700090039c03ac00e7013d0039c2e7400e700730059c00440167042102a1401ce00020073841b801ce027a007380a0801ce089a007381f4801ce089e00738286801ce09be00738418801ce1196007384b9801ce0016007380c7801ce03f6007382a1801ce03e205288004c0014001300010004c2fac0013013d0004c050c001301410004c113c0013044b0004c002400e7086b0039c081c00e700730059c2e7c016708cb0059c233c016709690059c0134016700790059c02cc01bb00dd0072c137c01cb050d0072c26d401cb000b0072c154401cb010f03c94037616b200dd821a80376087200dd821e80376088200dd843580376040e00dd82288037607d600dd84578037616c600dd860780376085e00dd847f80376105a00dd80da80b7201670b590059c10d4016704390059c10f4016704410059c21ac016702070059c1a2c016706630059c2d8c01670acb0059c06d40535007980a2801e602820079852c801e6089e0079800a801e6151200798393801e60a9200798416801e60d6e007981a8801e6085e08ae8039c002400e7086b0039c081c00e700050039c000400e70beb0039c05a400e701470039c051400e701430039c180c00e70a590039c114400e7044f0039c113400e7044b0039c2fbc00e709070039c01b400e7008d0039c212400e704ff0039c01cc00f30929003cc008c00f30a87003cc1ffc00f307db003cc155c00f300b7003cc021400f30789003cc2ef400f30565003cc211c00f300cd003cc042c00f304df003cc121c00f30583003cc22bc00f303c9003cc272c00f30575003cc10fc00f30373003cc110c00f306c704e2401ce0896007385f5801ce17de00738483801ce028e00738002801ce089e00738004801ce00da00738046801ce09fe007380a2801ce14b200738424801ce08620073821a801ce08720073821e801ce08820073824f801ce0d0200738435801ce040e00738000801ce02e2007380a0801ce08a2007381f5801ce089a007381f4801ce09a600738301801ce00e600798221801e6087e0079821d801e6086e00798219801e608de0079841e801e6036a00798480801e6002a00798544801e60e4e00798512801e61596007983c6801e60a4a007982b9801e606aa00798027801e612b60079811b801e606de00798242801e60b42007982a2801e60cf2007982c0801e60ec600798080801e607920079834b81baa00e702070039c000400e70beb0039c051400e701410039c180c00e704510039c113c00e704eb0039c2fc400e70acb0039c18d400e701bf0039c20f400e707270039c013c00e704df0039c231c00e705bf0534401b60862006d821a801b60872006d821e801b60882006d8033801b6086e006d821d801b6087e006d8221801b609d6006d85f8801b60a06006d85d68187a00cf046f0033c23d408e100098002800260002000985f58002608a200098226800260dc60009822180026087e0009821d80026086e0009821980026001200678033801b60862006d85f7801b608de006d821a801b60872006d821e801b60882006d84e9801b600da007383aa801ce00de0073816d801ce08160073856c801ce10f6007385c8801ce1212007380d0801ce15d6007381fa827f200df091f0037c241c00df01470037c051400df0a590037c113c00df044b0037c023400df08490037c13fc00df06710037c137c00df07db0037c155c00df07990037c003400df00850037c0dbc00df05250037c0f2412b1006d8033801b60862006d821a801b60872006d821e801b60882006d824f801b610e2006d8330801b61642006d822e801b60d0a006d8331801b613a6006d85f5801b617de006d8483801b60dc6006d8221801b6087e006d821d801b6086e006d8219801b6000a006d8000801b6028e006d80a2801b6027a006d80a1801b60282006d8228801b607d6006d8301801b614b2006d8227801b6089a006d8225801b600e6006d84cd801b60046006d8328801b60f8e006d81bf801b609ba006d8036801be011a006f8424801be0fb6006f8401801be09fe006f805b801be08be006f85de801be108e006f8100801be09be006f8464801be115e006f848e801be1396006f84e682da200db00730036c10c400db04350036c10e400db046f0036c113400db03e90036c134c00db06030036c11c400db0a410036c2b6400db07ef0036c111c00db02370036c2b4c1685006780048019e0dc6006784388019e000a006780fc8019e0002006785f58019e027a006780a18019e08a2006782268019e106e006785bc8019e1062006780308019e119e006784178019e0ff20067843d8019e00ca0067821c8019e087a006782208019e093e006784e98019e0cc6006783308019e1686006785908019e08ba006783428019e16ce006784168019e08be006785ed8019e085e006785b48019e01ce006784578019e030e006780c48019e030a0067834e8019e11ba02e88032c218c00cb0beb0032c051c00cb01450032c050c00cb0a590032c113c00cb044d0032c112c00cb04350032c18a400cb0b590032c28e400cb01b30032c189400cb06b30032c008c00cb0a870032c212400cb04ff0032c156400cb07ff0032c20b400cb00b70032c10bc00cb08470032c22bc09bd006180028018617d6006180308019608820065821e8019608720065821a801960c52006585ac801961472006584948189200c308710030c127c00c306630030c198400c30be10030c2c8400c308af0030c117400c3042f0030c1a141059) (ReplayFast.packedGroup 3 0x7cd0074c20c401d30a9902354039e065600e7819a8039e000a00e780fc8039e16f200e780008039e08a200e781f58039e089a00e781f48039e09a600e7843d8039e144a00e784658039e17a600e785a18039e153a04488072c02cc01cb00730072c002401cb0beb0072c296401cb00050072c051401cb0a890072c2d6401cb04350072c10e401cb043d0072c110401cb0bd50072c1b5401cb04430072c10fc01cb043b0072c0cac01cb03350072c03ac01cb022b0072c000401cb01470072c04f401cb095d0072c117c01cb00dd0072c016c01cb04730072c21ec01cb0ac10072c2a4401cb0bd3016f4037606ca00dd81b180376120e05588059c0014016701f90059c2de4016700010059c20dc0167))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x730072c000401cb08370072c001401cb00090072c03ac01cb0beb0072c051c01cb01450072c296401cb044d0072c0ebc01cb06d50072c2a2401cb04430072c2d6401cb043f0072c10d401cb043b0072c10e401cb043d0072c110401cb0bd50072c303c01cb00e50073c07dc01cf00e70074c016c01d309070074c008c01d300270074c12cc01d3) (ReplayFast.packedGroup 0 0x72c02cc01cb))))
def a13 : List (Nat × Nat) := [(4,0x38817906081c00c2030), (48,0x5d00e205e41e00c1038018403e01d), (50,0xc685d00e205e41820b1018008003e011), (51,0xbf45d10e203c4058028), (54,0x17443880f106081c0058028), (55,0x38817907802780e003001780b403c011), (57,0x5d02aa07102f20c103080c003a006), (60,0xba01c40bc80c005a02000e8068022006), (89,0x2e807102f20c103080c003a007), (110,0x38812e01800bc04600e), (114,0x2e807102f20c103080c004601d)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x105832f80416046a010585408041606f601058004804161776010580028041601d6010580b4804160296010580a78041602a2010580b88041609a60105852c8041608a20105822780416136e010581d28041615fa010582238041603c6010580ee804160b86010582908041604520105811780416101e0105857f8157a01d304eb0074c197c01d302350074c2a0401d30b4f0074c002401d30bbb0074c1b5c01d300050074c03ac01d3014b0074c053c01d301510074c114401d304190074c21bc01d3021b0074c03ec01d30afd0074c111c01d301e30074c077401d30a130074c144401d304a10074c089c11e100738032801ce000a00738004801ce01d6007385f5801ce029e007380b8801ce028600738227801ce10c600738039803a609d600e9832f803a6177600e980748041600560105821d80416087e0105808380416020a0109853c8042612fe0109820c804260c5e010982248042604360109807d80426021a04468083c13ac020f065f0083c053c020f010b0083c1124020f0a810083c2d3c020f01090083c21bc020f04470083c041c022b0659008ac03c4022b00ff02bb4042e029e010b80b88042e0286010b8085804560c2e0115842881962021304eb0084c197c021302350084c2d3c02130a810084c21bc021301070084c0424022b0659008ac18bc022b0af7008ac2d940c5900e98004803a600e600e98275803a60cbe00e985dd803a60dae00e98431803a6000a00e98075803a6028e00e980a7803a602a200e980a1803a608a200e98227803a6089600e98011803a6133600e98528803a6135200e98328803a6089200e98540803a6022600e98408803a6169e00e9850c803a6045200e98437803a6088e00e9810e8170a00e700730074c218c01d300650074c10c401d304350074c10e401d3043d0074c001401d300090074c03ac01d300010074c2fac01d301470074c04f401d301430074c114401d303eb0074c180c01d3044f0074c113401d3044b0074c110c01d3043f0074c10ec01d304370074c00ac01d3046f0074c2a1c01d300230074c040401d309cb0074c080c01d309290074c257401d30a270074c03a4022b0471008ac117c022b00b7008ac23f4022b020f02ac404060286010184318040601ce010184578040200e708630039c019400e700050039c002400e700eb0039c000400e70beb0039c051c00e701430039c21ec00e701150039c110c00e7043f0039c10ec00e704370039c00ac00e700e90039c10cc00e70a870039c039c00e700730094c20ac025304670094c22bc0201011583fc80456046e011580028045601d6011580a78045602e2011580a1804560c06011582268045609d601158087804560cbe011584028045603ce011582248045612fe01158085821ba01d308630074c2fac01d301470074c050c01d304370074c00ac01d304330074c290401d30a870074c039c01d3082b0074c24a401d304690074c22bc0201007383fc801ce046e0073843d801ce10c600738032801ce08620073821a801ce08720073821e801ce088200738002801ce001200738075801ce03f2007385f5801ce028e007380a2801ce02a20073809e801ce089e0073807e801ce021e00738221801ce087e0073821d801ce086e00738015801ce148200738011801ce094a00738495801ce100600738389801ce0cee0073850a801ce17b60073808a82d0a00cb00050032c002400cb00eb0032c07e400cb00010032c2fac00cb01470032c20dc00cb0b790032c01cc00cb08cf0032c20bc00cb07f90032c21ec00cb0b410032c20c400cb08630032c03a400cb00650094c03f40253010f0094c110c0253043f0094c10ec0253005b0094c2a1c025301010094c20b4085d010f811b8043e09d6010f832f8043e1686010f856e8111a020308630080c051c0203013d0080c050c0203044f0080c11340203044b0080c008c020306650080c2eac02030ae70080c2274020300b705e3403f608a200fd81f5803f6146200fd85e6803f6146a087e8032c03a400cb00050032c07e400cb0b790032c000400cb00730032c233c00cb087b0032c20dc00cb082f0032c2d0400cb08310032c019401fb0439007ec1fe401fb0237007ec002401fb00eb007ec04f401fb0451007ec0fac01fb0a59007ec084401fb069d007ec03f402030bdb0080c13ac0203065f0080c2d0c02030add0080c111c02030bcd0080c28d410fd00fd80a2803f6027a00fd8401803f616fa00fd81b68143201d300050074c07e401d30b790074c000401d300730074c233c01d3087b0074c20dc01d3082f0074c2d0401d308310074c019401d304390074c10f401d304410074c218c01d307f90074c08dc01d300090074c2fac01d301690074c051401d301510074c050c01d306030074c113401d30c0f0074c2d0c01d300b30074c110c01d3043f0074c10ec01d300e50074c016c01d300e9007ec20b401fb042f007ec22bc01fb0801007ec042c01fb0449007ec201401fb0447007ec047c01fb093b007ec23c401fb011505ed403a6088200e980fc803a614b200e981b0803a6076600e982e6803a616fa00e9849b803a608be00e985e68279a01cb01470072c050c01cb0a870072c039c01cb082d0072c10bc115d00b38369802ce0daa00b38457802ce105a042e8039c001400e701f90039c2de400e700090039c03ac00e7022b0039c2fac00e701410039c296400e700b30039c01cc01cb00e50074c20b401d3042f0074c22bc01d303510074c0d5401d306d30074c01e401d3096f0074c151c01d304430074c2d6401d3043f0074c10d401d3043b0074c10e401d3043d0074c110401d30bd50074c303c01d306630074c111c01d300e9007ec016c01fb0473007ec2b0c01fb0a39014d403a6071e00e98000803a6106e00e980a3803a602a200e980b8803a6028600e98301803a608a200e98226803a6120e00e98073803a6106200e98465803a60b7e00e98402803a6168600e98224803a612f600e985d1803a614c208668073c008c0ffd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xf18437803c60d2a00f1832b803c607aa00f18078803fe08f200ff81cb815da01d300090074c13ac01d3065f0074c2eec01d306d70074c001401d300eb0074c05a401d301490074c053c01d301510074c134c01d30afb0074c114401d3044f0074c112c01d302350074c2a0401d3037b0074c03a401ff021d007fc041401ff0107007fc111c01ff03d3007fc17e401ff0109007fc23c401ff078f007fc1b2c01ff04bb007fc0e8401ff0659007fc03c401ff00ff02bb4042602260109808881b72020f01e30083c0774020f05c30083c1484020f02290083c0fe4020f022f0083c203c020f055d0083c157c020f02270083c0444020f0a010083c0ff40f910105807480416043a010582258041609d6) (ReplayFast.packedGroup 2 0x7fc114c01ff03fb007fc2d0c01ff0451007fc0fac01ff07f7007fc14b401ff021b007fc2c4c01ff021902bb403c609d600f1832f803c6177600f1836b803c6029e00f180a8803c602e200f1857d803c614b200f18227803c6089600f18118803c606f600f185d1803c6026a00f18062803c6021200f18283803c60836))))
def a14 : List (Nat × Nat) := [(50,0xba01c40bc83040c2030), (57,0x7102f20c103080c004001f), (89,0x1ac4ba0555), (114,0x5d02aa85e407c030017808003e011), (115,0x47807c02f010007c026011), (116,0x6b10e205e41fe0c103080f8060020), (120,0x1ac438817903f81e40e206102800f8060020), (126,0x7101fa0c10500274132090), (127,0x3b587102c00fd076030410007c03c01840a0020), (128,0xafc1c40bc81c40a0030017808003e011), (131,0x1d58e0617007f83f41bc0c105f02ec1000790388140070030), (132,0x6b103c81c40d4069), (135,0xd621c408083f0182071030814004001f)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x10b808e81a52020701710081c112c0207044f0081c034c02070ba30081c10d4020704390081c10f4020704410081c051c020701450081c2964020704510081c113402070a510081c03dc020704a50081c24ac0207008d0081c212402070a4b0081c04ac020704ff0081c0f44020709bf0081c0074165500af8103802be0ff200af811b802be086200af821a802be087200af821e802be088200af85f5802be028a00af8227802be0cbe00af8275802be088600af821f802be087600af8015802be024e00af8483802be094a00af801a819da00e700650039c10c400e704350039c10e400e7043d0039c110400e700050039c002400e700eb0039c000400e70beb0039c051c00e701450039c04f400e70a590039c113c00e7044b0039c01cc015f00af0081c110c0207043f0081c10ec020704370081c00ac020704330081c241c0207010b0081c040c022b0129008ac03dc022b04a5008ac0234022b0849008ac03c4022b04ff008ac24ac022b0131008ac20f4022b07f9008ac08dc022b0b43008a404c609be013180a2804c602820131800a804c60e4e01318292804c612b601318113804c60232013182a2804c6179e0131810d81fda0253046f0094c10c4025304350094c10e40253043d0094c11040253049f0094c1a0402530af90094c113402530a410094c11c402530ad90094c0f8c025304550094c1b1402530aef0094c2bc402530ab705804049e17d6012780158049e120e0127821b8049e08de012780a38049e02a2012782288049e07d6012782258049e024e01298495804a60f52012982ae804a6148201298238804a6041e01298113804a607c605168081c042c02070beb0081c0194020700af0081c110c0207043f0081c10ec020704370081c11bc020704330081c00ac020700730081c10c4020704350081c10e40207043d0081c1104020703210081c0014020700090081c03ac020700010081c05a40207014f0081c050402070a590081c113c020701750081c1b0402070a810081c197c020709bb0081c045402070a410081c11c40207087b0081c22840207083d0081c2d3c020702030081c040c025307a50094c193c025305ab0094c1b0c025306110094c088c02530ad105674042e17d6010b80328042e015e010b82218042e087e010b821d8042e0056010b84838042e086e010b82198042e00e6010b82188042e086a010b821c8042e087a010b82208042e000a010b80048042e01d6010b80008042e02d2010b80a38042e028a010b80a88042e027a010b852c8042e089e010b82258042e02ee010b8085804a607a601298094804c6107a0131843d804c614820131807b804c6094a01318495804c6011a01318424804c60b4601318078804c614220131827f80412025301690094c113c025301770094c0f4c025307830094c241c025301470094c053c02530a590094c11440253044b0094c040c02530bdd0094c1c74025304fd0094c130c025300cb0094c194c02530b210094c1ea40d95010b80048042e02ee010b85f58042e00ca010b80578042e0886010b821f8042e0876010b821b8042e08de010b82198042e0056010b80398042e0862010b821a8042e0872010b821e8042e0882010b80028042e01d6010b80008042e027a010b82288042e07d6010b8085804a60cbe01298335804a60cc601298415804a6022a01298520804a608e20129843d804a615b2012981f1804a6107a01298092804a60d9201298094804c6084206708094c241c025300eb0094c051c0253013d0094c112c025305510094c2e74025301f50094c13fc0253020f026b40496115e0125846980496033a0466808ac19ac022b065f008ac241c022b0147008ac0514022b0151008ac04f4022b0a59008ac113c022b044b008ac1294022b092b008ac0234022b0849008ac03c4022b04ff00824042e17d6010b82218042e087e010b821d8042e0056010b84838042e086e010b82378042e0866010b82188042e086a010b821c8042e087a010b82208042e0002010b80a38042e028a010b80a88042e027a010b80b88042e0c06010b852c8042e089e010b82268042e0896010b82238042e00ee010b82388042e01ee010b82528042e1256010b80468042e1092010b84158042e09fe010b80788042e09be010b80828042e01d2010b85908042e071e010b81e88042e115e010b85258042e085e010b82338042e0892010b84138042e033a08048082c198c020b06610082c2cac020b04990082c04940ab900f1800e803c6001a05508074c132c01d304bf0074c04640ab900af8039802be00ca00af8002802be001200af8075802be17d600af80a7802be02a200af8269802be08a200af8227802be089a00af8225802be09d600af836b802be0cbe00af85dd802be01d200af8483802be01a600af8057803c6018e00f18015803c6089200f18540803c6087600f1821f803c601e20105822380416020e0105810e80416020a010b810d81062020b04510082c0774020b01e30082c197c020b0bbb0082c03ac020b010d0082c1444020b062f0082c089c020b08f10082c1574020b0113025c403c617d600f18032803c6005600f1821d803c6087e00f18004803c602d200f18226803c607d200f18269803c60c0600f1852c803c607a600f185ee803c60d8e00f182d1803c601e2010580828042e10f6010b85208042e0c66010b851c8042e1152061e8082c0004020b0beb0082c20f4020b01bf0082c18d4020b0ae1031b403c6000200f185f5803c608a200f181f5803c6089a00f181f4803c609a600f183fc803c6144a00f1841e803c6148200f1831a803c6147206328074c002401d304eb0074c197c01d30bbb0074c0c8c01d306d70074c001401d300eb0074c053c01d301510074c114401d303eb0074c113401d300e90078c112401e309090078c1b0401e300f10082c2d0c020b04530082c03fc020b02270082c23c4020b055d0082c0894020b04a90082c16e4020b08750082c0864020b01d70082c15dc020b0b150082c086c1121) (ReplayFast.packedGroup 3 0xb210063c0544018f00050063c23c4018f00eb0063c1574018f03bf0063c113c018f01450063c1ebc018f00650063c10c4018f04350063c10e4018f043d0063c1104018f01470063c1144018f044b0063c0f4c018f01130063c168c018f04bf0063c2dcc018f00c70085c032c021706630085c1b34021704ff0085c14940217000d03884040e000a010380048040e01d6010380328040e00e6010380578040e040e010383fc8040e046e010382188040e17d6010380a88040e02e2010383018040e089e010382268040e0896010382238040e09aa010384028040e0892010380698040e1746010380818042e0056010b821d8042e087e010b82218042e09d6010b836b8042e0212010b84f28042e0836))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xaf8075802be02d200af80a8802be02e200af852c802be089e00af8225802be015e00c780818031e023e00c783c28031e0aba00c783468031e0c0200c785908031e018e010b85408042e01a6010b80a98042e0d72010b82848184a018f0a590063c05a4018f00730063c081c018f07f90063c08dc018f01030063c0024018f011f0063c1a34018f) (ReplayFast.packedGroup 1 0xaf8039802be040e00af83fc802be046e00af8032802be086200af821a802be087200af821e802be088200af8002802be0012))))
def a15 : List (Nat × Nat) := [(57,0x3881790608184060020), (87,0x388179060818406002d), (116,0x1d58e0617004001c40cc06402800c005e02d), (120,0x88014006002f016808002200b), (130,0x1c08d5e17004001c40cc06402800c005e02d011002800c004), (146,0x5a82aa83f01820a103e0078030012), (148,0x2fd17443880c103e01e0058028)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x849007bc001401ef0001007bc050c01ef044d007bc24a401ef0a87007bc008c01ef0713007bc1f6c01ef0893007bc02dc01ef01a3007bc211c01ef02a90595402ae00ca00ab800c802ae045600ab8483802ae001200ab8002802ae000200ab85f5802ae028e00ab80a1802ae08a200ab81f5802ae089a00ab81f4802ae09a600ab8301802ae089e00ab8225802ae015600f7821b803de087600f7821f803de088600f78275803de0dae00f78012803de0d4a00f7832f803de0ff200f78512803de082200f78103803de081200f78011803de135200f78110803de01ee010380648040e0e66010382b18040e0452010380958040e043a010384c08112201ef044f007bc13ac01ef06d7007bc241c01ef044b007bc26a401ef0221007bc197c01ef0451007bc113401ef0559007bc155c01ef00b7007bc08a401ef012b007bc159401ef0449007bc0874130100eb8483803ae08a200eb8227803ae089a00eb8225803ae019a00eb8065803ae0ab600eb805b81562015700650055c0064015709070055c10c4015704350055c10e40157043d0055c11040157049f0055c0024015700050055c000401570beb0055c05a4015701470055c0544015704510055c0fac0157044d0055c0fa4015704d30055c180c0157044f0055c112c0157046f0055c2904015704710055c1cec0157087b0055c2e4401570a250055c2b64015706a70055c0f8c0157046d0055c225c015702370055c0b1401570b210055c0c8c0157041f0055c1c54015703d30055c2774015702af0055c17e4015702c10055c23f40157020f0055c06f4015701ad0055c1ea40157045b0055c119401570af50055c0664158d0065800c8019604560065821880196086a0065821c80196087a0065822080196093e006580028019617d60065822880196089a006580578019608860065821f8019608760065821b8019608de00658032802ae148200ab8238802ae0e7600ab843d802ae172200ab856c802ae08da00ab80d0802ae033a00ab832f802ae121200ab8575802ae07ea09fc8032c001400cb022b0032c02bc00cb04430032c10fc00cb043b0032c10dc00cb04330032c10d400cb04390032c10f400cb04410032c0194015500af8269802be0c0600af8228802be004a00af82ce81a92015701470055c24ac015701450055c113c015704a50055c023401570a590055c2124015709070055c127c015700090055c0014015701710055c19c4015700730055c1c4c015709bb0055c01bc1125006580a3801961256006580a280196089e0065825280196011a0065848380196086a0065821c80196087a00658220801960012006580028019602e200658032802ae137600ab8037802ae0d4a00ab8449802ae01ee00ab8389802ae023200ab8415802ae004600ab8292802ae107600ab800a802ae1682077a8037c113c00df044b0037c1d0c00df07410037c2ebc00df0b090037c111c00df0237040b40196120e0065824f80196089e00658281801960d0a006582768019608da00658331801960e260065859f80196115e0065801180196104e042e800cc10c400330435000cc10e40033043d000cc11040033049f000cc002400330005000cc000400330beb000cc051c00330145000cc2fcc00330061000cc006400cb00650037c110c00df043f0037c10ec00df04370037c10cc00df0a410037c11bc00df01b50037c21c400df09d50037c11b400df06630037c198400df0b210037c117400df06850037c20ac00df00730037c232400df08af0037c1d0c00df0b3d0037c2ebc00df0b3f0037c11a400df09090037c01ac00dd00738225801ce120e00738227801ce011a0073827f801ce14b200738424801ce0ce20073826f801ce0fb6007382ab801ce0f3200738006801ce010a007381b7801ce0a4a007381e4813b200cb0beb0032c018400cb00190032c001400cb00010032c1b8c00cb0bf10032c1a9400cb086b0032c01b400cb06350032c100c00cb01a50032c068c00cb02ab0032c24a40e9d006185cd8018613b2006183718018608de0061822180186086e0061821f810ea00330005000cc000400330beb000cc006400c304370030c10ec00c3043f0030c110c00c306e30030c2fc400c306a50030c21ac00c301a5012340066000a0019821880066086a0019821c80066087a0019822080066093e001985f9800660002001985f580066029600198227800660866001985208006608de001983ac80066036a0019814a800660e860019859e80066175e0019859f80066052e0019812d800660532001983d081d6a001300050004c2fac001302150004c1cec0013089f0004c1a94001304430004c10fc0013043b0004c002400330063000cc20fc00330435000cc00ac00330439000cc00a40033043d000cc2fcc0033049f02204002615d20009810a80026000a000985f5800260156000985828002617e60009824f8002608820009821e8002608720009821a800260c4a0009851c818a2000b00010002c2fac000b01430002c0504000b04510002c0fac000b044d0002c0fa4000b06030002c2964000b044f0002c112c000b00050004c002400330215000cc2ba4003300ab000cc006400c30b050030c21ec00c30b910030c2fbc00c30b9f0030c232c00c308cf0030c218c00c300610032c137400cb004d0032c2a5400cb09610032c2dac00cb098d0032c173c00cb078d0032c20cc00cb05490032c18fc00cb042f0032c0d4400cb06810032c22bc00cb07630032c14340c95000980028002617d6000980b48002602a2000983018002608a20009822780026089a000980048019601d600658032801ce00e600af8103802be172200af83fc802be046e00af80578040e14820103821b8040e08760103821f8040e0886010382758040e10160103832f8040e018e010383198040e14a2010385408040e0892010384028040e088e010381e98040e0bf2010380848040e00760103808d823c2018f044d0063c0fa4018f04d30063c180c018f0a390063c22a40c3d) (ReplayFast.packedGroup 4 0x33800c800ce120e00338109800ce08620033821a800ce08720033821e800ce088200338004800ce000a00338000800ce028e003380a2800ce02a200338228800ce07d600338226800ce07d200338269800ce0c060033852c800ce089e00338032800ce015600338046800ce109200338252800ce12560033801a800ce01ee00338081800ce11f20033853e800ce0822003385bb800ce126e0033811b800ce0aae003382ae800ce006605248081c1d4c020708930081c19c40e25003580a3800d61256003580a2800d6089e00358252800d6120e00358004800d6000a003580b8800d6089a003581f4800d609a600358301800d6089600358103800d60ff20035811b800d6006a0103833b8040e1126010383f28040e10ca010380f58040e102e0446807bc051c01ef092b007bc051401ef044f007bc129401ef022b007bc241c01ef0009007bc001401ef0001007bc03dc020707f90081c08dc020700250081c110c0207043f0081c10ec020704370081c10cc020707550081c008c020707150081c1c4c020701c3033b403de089600f78483803de028e00f78004803de089e00f78046803de09fe00f780a2803de14b200f78424803de000a00f78000803de028200f78301803de01ee010382078040e0eae010383938040e009e04de807bc112c01ef0907007bc051c01ef0009007bc113c01ef008d007bc13fc01ef092b007bc051401ef04a5007bc296401ef))
def a16 : List (Nat × Nat) := [(2,0xe205e4182061), (4,0xe205e4182031), (12,0xba21c40bc83040e002f), (25,0xba21c40bc830405e011), (48,0xba21c406082440e0028), (55,0x3b587102fc0e106082640e202f), (57,0xe806ed2aa071025c12c01800bc05a011), (87,0xd621c40780304132060), (99,0x17443880c10578280058028), (117,0x1c409704780f6030017808003e00e)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x917006fc2c8401bf049f006fc11b401bf0049006fc051401bf0151006fc114401bf03eb006fc0fa401bf04d3006fc296401bf04f1006fc12f401bf0525006fc15cc01bf011f006fc046401bf0209006fc104c01bf0415006fc0c4c01bf04bf006fc1a5401bf04cd006fc044401bf0b49006fc157c01bf00df0186403de000a00f78312803de087200f7821e803de088200f7824f803de001200f7800c803de000200f7841b803de005e00f785f5803de006600f78221803de087e00f7821d803de08e600f78031803de0c5200f784ec803de010600f78236803de0cbe00f7848b803de164200f78024803de02d200f780a2803de02e200f78269803de0c0600f7852c803de08a200f78227803de089a00f7807b8042e1062010b84658042e0b7e010b85a08042e031e010b811b8042e1686010b84178042e0206010b81008042e0192010b83988042e07fe010b825e8042e0826010b810e81ba2020700150081c05140207013d0081c050402070a590081c11440207044f0081c01e4020707270081c152402070a650081c030c0207008f0081c0dc4020703750081c22640207056d0081c0474112500f78002803de001200f7800c803de000200f7841b803de005e00f785f5803de006600f78221803de087e00f7821d803de08e600f78031803de0c5200f784ec803de010600f78462803de009200f780b4803de028a00f780a1803de08a200f781f5803de089e00f78225803de10c600f78055803de119e00f78417803de0ff200f7851a803de046e00f78189803de023e00f78398803de161e00f7827d803de09be00f780068260a015701430055c113c015709690055c013400f1008380a18020e089e0083859e8020e167e008385ec8020e105e008384188020e12d200838026801e2009300050024c1894009304390024c10f4009304410024c127c00930beb0024c00cc009304430024c10fc0093043b0024c11cc009306290024c00d4009309d90024c018c009300010024c0064009308370024c2754009303110024c1d0c00930baf0024c2f64121100358115800d6036a0bf28019c0004006700190019c20dc006700050019c1a94006700af0019c069410d5002f8000800be0032002f841b800be000a002f85f5800be16b2002f8017800ce147200338239800ce08760033821f800ce0886003385f8800ce045600ae8017c2fac005f0b590017c0004005f00190017c20dc005f00050017c00bc006704730019c0bc4006702e50019c10ec006707430019c1d0400670baf0019c2f240067043f0019c288c0885002f85f5800be14aa002f821c800be087a002f8220800be093e002f800c800be000a002f8000800be08a2002f8227800be089a002f85b6800be107e002f8017800ce046e00338019800d60e760035843d800d6172200358352800d608da00358356800d605ce00358467800d60cbe003585e0800d6157a003585a1800d6088e00358484800d6044e003581e9800d6158a003585ef8117a006700010019c0064006708370019c001400670beb0019c06c40067005b0019c02bc0067043b0019c110c087d002f8000800be0032002f841b800be000a002f85f5800be08a2002f81f5800be089a002f81f4800be09a6002f8301800be144a002f82ce800be035e02e6800cc001400330beb000cc1144003303eb000cc1134003303e9000cc134c003300190017c2fbc005f002b0017c08ac005f043b0017c10fc005f04430017c0094005f0a250017c00bc00670a410019c18cc00670a390019c06bc0c3d002f85f5800be0032002f85f7800be0456002f8002800be0056002f821d800be087e002f8221800be004a002f83fc800be040e002f8301800be0d4a002f85cc800be015e002f8024800be0e7e002f8226800be07d2002f8269800be08a2002f81f5800be0822002f8004800be0002002f80a2800be0286002f80a0800be089e002f8017800ce147200338463800ce055600338152800ce12d200338026800ce0d6e07268017c113c005f08350017c0a9c005f02ad0017c25a4005f004d0017c1adc0e4d0019821880066086a0019821c80066087a0019822080066093e00198340800660012001980028006617d6001980b4800660296001980a380066028a001980b88006614b200198227800660032002f8115800be0066002f8017800d6015e00358221800d6087e0035821d800d6086e00358219800d608de003584ec800d6006a008385208020e094a008384958020e00ca0083859e8020e16120083859f8020e00de008383ae8020e046e008383ad8020e0cee008380268020e0f5e008384b38218200cb092b0032c113c00cb04a50032c023400cb09070032c127c00cb044b0032c245c00cb046d0032c08f400cb026d0032c132400cb0b210032c268c00cb082b0032c1b7c00cb06fd0032c046400cb09af0032c020c00cb036d0032c149400cb0349026f400d60d6200358217800d6000a00358115800d6015e00358221800d6087e0035821d800d6086e00358219800d6001200358228800d607d600358226800d607d200358269800d60e760035843d800d6144a00358136800d6033a0035811b800d60e2a08268017c00cc005f00190017c10c4005f00010017c2fac005f00650017c1cec005f002f001ac0154006b0249001ac06cc048d002f8032800be0002002f85f5800be089a002f81f4800be09a6002f8301800be006a002f8017802ae153e00ab84ec802ae0fca00ab8432802ae057600ab849380af2005f022b0017c0024005f00050017c0004005f07590017c08e4005f02430017c10cc005f09b10017c10dc005f043b0017c10fc005f04430017c0094005f002f0055c081c0ff100658002801960002006585f580196049a006584ec80ada006b0145001ac113c006b04a5001ac0234006b0907001ac084c006b0009001ac051c006b04d3001ac1144006b044d001ac23e4006b019f001ac2074006b0b8b001ac2ddc006b0557001ac07dc006b051b001ac147c006b0197001ac064c162d) (ReplayFast.packedGroup 3 0xdf807b8037e040e00df83fc8037e046e00df80028037e0c4a00df821c8037e087a00df82208037e093e00df80048037e003200df80008037e106e00df80178037e17d600df80198037e088600df821f8037e087600df82398037e00c600df83148037e13b200df80418037e08da00df832f8037e009200df80b48037e14b200df85408037e082600df808f8037e07a60588800bc1134002f00f7000bc081c002f0001000bc0064002f0837000bc2fac002f0033000bc110c002f043f000bc10ec002f0473000bc18a4002f0063000bc01ac002f0831000bc00c4002f0017006fc1fe401bf0237006fc001401bf0625006fc10e401bf043d006fc110401bf0009006fc00bc01bf09d9006fc020c01bf))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x837000bc00bc002f0beb000bc00cc002f0443000bc10fc002f043b000bc11cc002f0063000bc18a4002f09d9000bc020c002f0049000bc1894002f0439000bc10f4002f0441000bc0014002f0145000bc05c4002f0451000bc113c002f044b000bc005c021700cb0085c030c0217008f0085c037c021704c10085c224c0217011d0085c0dbc0f39) (ReplayFast.packedGroup 0 0xbc03dc002f0207000bc1fe4002f0237000bc0024002f0019000bc0004002f))))
def a17 : List (Nat × Nat) := [(11,0x38817906082b805c01d), (12,0x2e887102f20c1), (23,0x1c40bc830405c02c), (25,0x35887102f20c1), (26,0xdda1c40788304152060), (36,0x38817906082b80e002e), (50,0x6af2e9071025c12c07002400e206001800bc05a010), (65,0x5d00e205e41c209904800c005a011), (85,0x5d00e205e406002d010007c03a011), (111,0x7102f20c105701f80f402e), (123,0x38817906082b805c020), (129,0x1abcba01c40bc8380100079038818006002d0100074034011)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x190007c0004001f08370007c02ac001f083f0007c2884001f082f0007c0134001f042b0007c2fac001f00630007c10d4001f04390007c10f4001f04410007c127c001f06810007c0024001f01450007c1d9c001f09d90007c1cf4001f0b9b0007c051c001f01430007c1134001f044b0007c1d0c001f0baf0007c030c001f04f50007c1f6c001f04e10007c155c001f00b70007c137c001f05670007c003c019b016b0066c1494019b08610066c047c0ec100c3846b8030e0f4207448055c0064015700090055c0004015700c30055c081c015708cb0055c02ac119d00c380048030e003200c380008030e106e00c380fc8030e010600c380a28030e002e00c382278030e011a00c3852c8030e0bee00c382258030e120e00c380a38030e09fe00c380028030e0ff200c384358030e046e00c3806180336123600cd8492803360ce200cd826f803360fb600cd82ab803360f3200cd800680336010a00cd81b7803360a4a00cd81e4818ea018700090061c0064018700010061c20dc018701f90061c020c0187044b0061c005c018709070061c051c0187044f0061c0234018704ff0061c00140187014b0061c0514018701710061c050401870a590061c12940187092b0061c1c54018708310061c2fe401870b410061c20bc018700150061c1494018705730061c089c0187011f0061c0464018701210061c0dc40187063b0061c01240187042b0061c1614018703d10061c086c01870a770061c1244018704930061c2c7c018707f70061c12c4018704b50061c04ac018701350061c0dfc01870a030061c16440ad1004981aa80126009e09028017c0dc4005f07910017c1c9c005f035504814005e00020017800c8005e106e001780048005e000a001785f58005e005e0017800b8012616da0049851c80126107e00498041801260186004983fc8012610d60049811b80126009202fc8061c0064018700170061c2db40187083f0061c00bc018700090061c0004018702070061c232c018700ab046740126000a004980048012600320049800080126106e0049801780126002e004985b680126107e004980418012617d60049851c801260c520049821a8012608720049821e8012608820049824f8012608da0049832f8012605fe004985908012602d2004980a28012602e2004983018012614b20049822880126089e00498226801260896004980248030e019600c3806180336019200cd804780336019a00df800a8037e01a600df81808037e01be00f782b6803de023a00f7825f803de098200f78540803de089200f78081803de040e0804806fc2fac01bf0017006fc28e401bf0009006fc006401bf0001006fc20dc01bf002f006fc2db401bf083f006fc020c01bf0005006fc296401bf0145006fc05a401bf044f006fc114401bf0049006fc032c01bf00cd006fc034c01bf0301006fc005401bf008f006fc032401bf00c3006fc18a401bf0435006fc10e401bf043d006fc110401bf049f006fc11b401bf065f006fc0bfc01bf0b21006fc05c401bf0141006fc180c01bf044d006fc112c01bf0371006fc0dbc01bf0549006fc12fc01bf0207006fc130401bf080502244034e023e00d383ce8034e06e605888066c113c019b04510066c0124019b00cb0066c0024019b00190066c0004019b08370066c00bc019b00170066c2db4019b083f0066c020c019b0a390066c0014019b0beb0066c05a4019b01450066c2964019b08cf0066c2f44019b087b0066c0c04019b0be70066c047c019b01f50066c1624019b037302b64012600120049800c8012600020049841b80126005e0049800b8012616da0049841f8012601060049851c80126000a004985f580126028a0049802480336119e00cd85e88033610f600cd81808033617ce00cd808f8033603ea05248024c2fac009300050024c005c00930a390024c0024009300190024c0004009308370024c00bc00930b6d0024c20fc009300830024c0bfc00930b210024c18a4009304350024c10e40093043d0024c11040093049f0024c11b400930a590024c0514009304bd0024c0124019b06950066c112c019b044f0066c034c019b00330066c110c019b01510066c05c4019b01410066c1144019b00150066c1494019b01190066c12fc019b04c10066c1a7c019b00cd006fc115c01bf0727006fc2ed401bf006b041840126000a004980048012600320049800080126106e0049801780126002e004985b680126107e004980418012617d60049851c801260c520049821a8012608720049821e8012608820049824f8012608da0049832f8012602d2004980a2801260c060049852c80126089a004985408012608920049801c801260602004984028012617a20049810380126015608ca801cc047c007303d3001cc1494007304c3001cc07d400730015001cc086c1085001780178005e0066001782218005e087e0017821d8005e00020017800c8005e106e001780048005e000a001785f58005e02d2001780a28005e02a2001782288005e07d60017852c8005e089e001783128005e08720017821e8005e08820017824f8005e08e6001783148005e00c6001784ec8005e0092001780418005e122e001782368005e16420017832f8005e01ee001781038005e0ff20017811b8005e002e00398417800e6146a00398189800e6023e003983d7800e601be00398065800e602a60039825e800e60a4a00398540800e6097e0039801c8042e02220400806fc00bc01bf00f7006fc081c01bf07f9006fc08dc01bf0169006fc113c01bf0009006fc051401bf0019006fc000401bf0837006fc2fac01bf0033006fc110c01bf043f006fc10ec01bf0473006fc018c01bf0629006fc276401bf0083006fc001401bf0451006fc0fac01bf0017006fc20bc01bf0a35006fc0c4c01bf07af006fc2d0401bf0831006fc218c01bf0625006fc10e401bf043d006fc110401bf0917006fc2c8401bf049f006fc11b401bf0049006fc05c401bf044b006fc037c0217076f0085c1304097d) (ReplayFast.packedGroup 3 0xab8555802ae16f600ab858b802ae07b2081e8007c005c001f09070007c084c001f00010007c0064001f08370007c0024001f00050007c2fac001f01470007c0514001f044f0007c1134001f008d0007c02ac001f00630007c20fc001f04350007c2e6c001f09d90007c2884001f04390007c20bc001f043d0007c1d9c001f04410007c127c001f000f0056c20c4015b0b3f0056c2484015b00ad0061c0bf4018708390061c0bfc0187046d0061c0be4018704a50061c2c84171d000f800c8003e0156000f841f8003e0e7a000f811b8003e13b2000f85cd8003e002e000f80048003e000a000f85f58003e001e00c3838a80bf2001f00170007c241c001f014b0007c113c001f0a590007c0234001f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xab841b802ae106200ab859f802ae08da00ab8438802ae0cbe00ab8226802ae031e00ab8228802ae0c0600ab82df802ae002e00ab8483802ae006600ab8004802ae028e00ab81f5802ae07d200ab8269802ae09e200ab82ac802ae0aae00ab8105802ae025600ab8096802ae037200ab8224802ae08d600ab80f0802ae03b200ab84a1802ae1752) (ReplayFast.packedGroup 1 0x2ae000200ab800c802ae119600ab8435802ae000a00ab85f5802ae001e00ab85ac802ae086a00ab821c802ae087a00ab8220802ae093e))))
def a18 : List (Nat × Nat) := [(7,0xe205e418202d), (11,0xe205e418202e), (23,0x2e804b023803b01800b40540250100074022006), (28,0xba017c096030410007d03c81c407803001680a8030011), (36,0x174007602d0128074036006), (85,0x38817906080a803c00e), (105,0x5f025808003e81e80e203c01800b403a011)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6a90002c008c000b02050002c112c000b04350002c2d64000b007d0002c241c000b03770002c10c4000b09d50002c0854000b044f0002c0014001300a30004c0284001300a50004c029c001309990004c2c2c001308370004c26d400130b3d0004c20bc0013004d0004c25a400130a270004c2d6c00130a7103c84001610f6000584358001613a60005822080016087a0005821c800160d52000580118001608960005821a8001616b20005803e80016120e000581bb800160c56000582188001613aa0005810a8001608a200058227800160e3e000584a68001609de00058387800160d42000580648001616ba0005804580016130a000584d3800160a4e0005858380016077e000581e780016163a07fa8000c2fac000300050000c00cc000304430000c10fc0003043b0000c10dc0003000f0000c2d64000304350000c10e40003043d0000c11040003049f0000c00dc00030bf30000c01d4000300010004c1fe40013086b0004c21c4001309d30004c00fc001301c302364000600320001800480006002e0001848380006028e000180168000617d6000180078000600660001822180006087e0001821d80006086e000180028000616b20001821a8000608720001821e8000608820001824f80006006e000185f98000600ea0001854380006105a0001821780006004600018000800ee0296003b80a1800ee0282003b852c800ee089e003b8103800ee173e003b8467800ee01d6003b85d5800ee009a042a801bc00b4006f0beb001bc003c006f0b59001bc10d4006f0439001bc10f4006f0441001bc127c006f0017001bc00cc006f0001001bc0064006f0837001bc0024006f0005001bc1134006f03e9001bc134c006f0603001bc00dc0077046d001dc1c5400770739001dc08dc0077082d001dc1cf4007707f9001dc191c0077042f001dc20fc00770207001dc1edc00770101001dc038c08bd00378016800de17d600378007800de16b20037821a800de08720037821e800de08820037800b800de120e00378019800de08860037821f800de08760037821b800de00020037800c800de106e00378004800de028e003780b8800de0286003780a0800de089a003781f4800de089e0037839d800de167a003780d2800de00de0037803a800de105e00378607800de00d6003784e8800de17ca0ae68016c2fac005b000f0016c2d64005b04350016c10e4005b043d0016c1104005b049f0016c005c005b09070016c00cc005b04430016c10fc005b043b0016c10dc005b00010016c0064005b08370016c0024005b00050016c05a4005b01470016c180c005b0a590016c1144005b044f0016c1134005b044b0016c20c4005b08cb0016c2cfc005b05bf0016c21ec005b086b0016c245c005b046d0016c08dc005b00750016c2c84005b08710016c00b4006f0031001bc06cc006f003b001bc032c006f00370055c0c24015708050055c2aac015703070055c0c14015704af0055c009c135100378227800de08a20037801d800de019600378000800de003200378465800de10d600378002800de17d600378007800de16b20037821a800de08720037821e800de08820037824f800de106e00378418800de167e00378236800de10e20037832f800de0c06003782df800de046e0037800b800de120e00378004800de02e200378225800de006e00ab85258135200770001001dc006400770837001dc20c400770b3f001dc00140077000f001dc232c0077087b001dc00b4007701b3001dc230c0077086b001dc2fac00770b59001dc10d400770439001dc10f400770441001dc127c0077046d001dc21c40077065f001dc00cc00770443001dc10fc0077043b001dc10dc00770075001dc114400770603001dc16fc00770237001dc005c00770907001dc002400770147001dc05c40077044d001dc112c007704ff001dc02ac007701f7001dc2aa4007705c1001dc0c240077021d001dc04ac00770037001dc1c6c09a9002d8000800b60032002d8465800b610d6002d8002800b617d6002d8007800b616b2002d821a800b60872002d821e800b60882002d824f800b6106e002d8418800b6167e002d8236800b610e2002d8019800b60886002d821f800b60876002d821b800b610f6002d803a800b608a2002d8301800b60b7e002d811b800b6002e002d8483800b60012002d80b8800b6089a002d8225800b61072002d8056800b6064a002d8016800ee0156003b80fb800ee1552003b82e0800ee0606003b810e800ee0256003b801b800ee0e36041c8016c02b4005b00010016c0064005b08cb0016c21ac005b00050016c2fac005b000f0016c2d64005b04350016c10e4005b043d0016c1104005b049f0016c20dc005b08310016c2cfc005b046d0016c21c4005b065f0016c00cc005b04430016c10fc005b043b0016c10dc005b087b0016c01d4005b04510016c180c005b05bf0016c08dc005b002d001dc28b400770917001dc005c00770009001dc05a400770141001dc29640077044f001dc032c007700c9001dc024c007705f5001dc030c00770417001dc2a04007704af001d4030e000200c3800c8030e119600c384358030e000a00c385f58030e001e00c385ac8030e086a00c3821c8030e087a00c382208030e093e00c3841b8030e106200c3859f8030e08da00c384388030e08a200c383018030e0b7e00c3811b8030e002e00c384838030e001200c380b88030e089600c3801b8030e1496041c8056c0014015b00010056c0064015b08370056c20c4015b0b3f0056c2fac015b08390056c232c015b086b0056c003c015b0b590056c10d4015b04390056c10f4015b04410056c127c015b046d0056c21c4015b09170056c2c84015b00330056c110c015b043f0056c10ec015b04370056c21ec015b00750056c1144015b06030056c16fc015b02370056c005c015b09070056c0024015b01690056c051c015b01710056c113c015b044b0056c19c4015b09130056c02ac015b00cb0056c133c015b04170056c292c0839) (ReplayFast.packedGroup 3 0x1780078005e0e3e0017800c8005e0b520017801e8005e002e002d805f800b6017a002d81e782c72003304df000cc1364003307b9000cc07dc16a5001782208005e087a0017821c8005e086a001782188005e105e001780078005e06ae001780038005e08960017803e8005e120e0017852c8005e08a2001782278005e0b520017801e8005e09fe001780108005e00be001780438005e0bca001780648005e0126001785058005e0afe001784d38005e07860017837c818e2001f03570007c112c001f03770007c113c001f00a30007c0284001f00a70007c24bc001f05a904e440026076a0009858e82fa2000b087b0002c21ac000b07f90002c070c000b09d30002c1104000b043d0002c10e4000b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x582188001600120005841680016085e000584578001610f60005810a8001608a2000581f580016089a000581f48001609a6000583018001615f600058227800160896000585ac800160c56000583548001606ee000582cf80016120e0005803e80016000a001784188005e167e0017840e8005e1716001785988005e09ce001784178005e06ae) (ReplayFast.packedGroup 1 0x58435800160ff2000580e18001613aa000585528001613a60005822080016087a0005821c80016086a))))
def a19 : List (Nat × Nat) := [(0,0x7102f20c1), (2,0xe203841820a003800b0040011), (4,0x3b503c00e0023), (7,0x5540e204bc0600290100074032011)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4310016c0a8c005b091b0016c2494005b087b0016c0854005b0afb0016c2964005b044f0016c1134005b008d0016c00b4007b0691001ec00ec007b0021001ec008c007b0027001ec19c4007b0903001ec1364007b0831001ec189c007b0013001ec17dc007b0359001ec1f8c007b06ab001ec17bc007b0aab001ec02a4007b00b7001ec0ef4007b031f001ec1bec141d003b8348800ee089e003b8046800ee0896003b852c800ee120e003b842c800ee093e003b8220800ee087a003b821c800ee086a003b8218800ee0aa6003b8009800ee09be003b8270800ee0142003b80528005a005b044f0016c0234005b09070016c21ac005b08710016c000c005b046d0016c127c005b04410016c10f4005b04390016c10d4005b04310016c246c005b09250016c21ec005b02150016c0074005b00050016c20bc005b002d001dc01a400770095001dc027c00770945001dc1f5c00770557001dc2c0c0077036f001dc1bec063d002d8435800b610e2002d8001800b608da002d824f800b60882002d821e800b60872002d821a800b60862002d843d800b6042a002d848d800b6000a002d8417800b6001a002d800e800b603e6002d8483800b60422002d8487800b60ff2002d8226800b607d2002d8228800b6089e002d83cb800b60be2002d80f8800b6062e002d8016800ee014a003b8054800ee128a003b83eb800ee03b6003b8559800ee1606003b8104800ee07ce003b8458800ee168a003b82e3800ee063a003b858a800ee039a06e48016c21ac005b08710016c11b4005b049f0016c1104005b043d0016c10e4005b04350016c10c4005b082f0016c0074005b091b0016c241c005b02110016c21ec005b02150016c243c005b044f0016c0234005b09250016c1134005b03e90016c134c005b04510016c112c005b07db0016c155c005b020b0016c0214005b002d001dc026c00770945001dc20c4007701db001dc2acc00770b03001dc19cc007703e1001dc0c7c00770b51001dc04bc0631002d8227800b6011a002d83eb800b617da002d81b7818ea000b001d0002c113c000b008d0002c241c000b08130002c24bc000b05570002c017400790003843d8000e042a000384358000e0ff2000382278000e0386000384e98000e13aa000382208000e154a0003821e8000e08720003821a8000e0862000380048000e105a000382178000e115e000380028000e042200038001800b60c52002d851c800b60c4a002d8359800b6120e002d8019800b609ce002d8016800ee064e003b800e800ee0076004b83ed8012e0096005f802e8017e00d2005f84978017e14e6082e8025c112c0097043d0025c10e400970a390025c1894009709070025c113c0097001d0025c10d4009704310025c20b4009700330025c139c0097003b0025c1f6c009700850025c082c009702110025c1acc009705570025c0034009703270025c1134009703e90025c2964009707970025c03c4009705f10025c07c4009706230025c00f40097082f0025c2cc400970a730025c20c40097009b0025c033c009700530025c1f5c009705250025c2fb40097042b0025c177c0097036f0025c0f44009700d90025c0ea4009700d70025c123c0935003d800e800f6001a003d82f8800f601e2003d8483800f6089e003d8497800f6009e003d8396800f614d6003d82f0800f60796003d806c800f60752003d824d800f601da058c801dc029400770813001dc25140077082f001dc2cc41061002d8483800b6154a002d852c800b60896002d842c800b60d22002d8016800ee0ce2003b826f800ee09c2003b8050800ee014a00168019c2cf400670b3f0019c20bc006709290418400b614b2002d82fb800b60152002d8009800b6120e002d8226800b60896002d80ff800b606f2002d84f7800b60fc6002d80fb800b603fa002d85c3827aa000700050001c08440007086b0001c1fe4000701c30001c275400070aa50001c274c000704410001c10f4000704390001c10d4000704310001c00240007082d0001c10bc000708af0001c21ec000702150001c07e4000704d30001c11440007020d0001c21fc000700030016c00b4006704e70019c00cc007704df001dc136400770037001dc207400770b8b001dc230416a500378009800de105a00378273800de06b200378003800de06ce00378225800de06ee0037857d800de14b200378227800de1062003784f5800de14ae003784a4800de0fc600378025800de010e0037804b800de08ea003782f1800de010200378047800de0a86003782b8800de079a003781cc800de09d2003781de800de01aa003783f8800de091a037c8019c001c006704350019c10c40067044f0019c112c006703270019c2e84006700990019c026c0067009d0019c24bc006705fb0019c29cc105d002d843d800b6042a002d8435800b60ff2002d80e1800b613aa002d84e9800b60882002d821e800b60872002d821a800b60862002d8552800b60012002d8416800b6085e002d8457800b6000a002d8001800b606ce002d8225800b606ee002d8227800b6167a002d859f800b6105e002d8418800b6002a002d8026800b610c6002d800c800b609be002d8286800b61742002d8357800b60136002d84da800b6144e002d802182d5a0033044f000cc013400330367000cc112c00330377000cc275400330aa5000cc274c00330441000cc10f400330439000cc10d400330431000cc00240033082d000cc10bc003308af000cc2964003309d1000cc1e040033035d000cc022400330b85000cc2a9c0033008f000cc2c2c00330b1d000cc02040ff5000381b38000e0896000381bb8000e089e000381968000e00fe00038001800660f7e0019804480066010e0019804580066013a0019800b80066106e0019859e80066167e001984178006610620019800a80066009a001984e181eca002f032d000bc0c94002f044f000bc112c002f05a9000bc1eb4002f01fb000bc0d5c002f035b000bc076c002f001f000bc261c002f09b5000bc0e6c0c7d) (ReplayFast.packedGroup 3 0x5f7002ec03240c91004b81b38012e0896004b81bc8012e14b2004b82288012e089e004b8025801760192005d802e801a60c1200698351801a6011209c8802fc001c00bf049f002fc110400bf043d002fc10e400bf0435002fc10c400bf044b002fc1e7c00bf0087002fc022c002d005d800980176002a005d828680176105e005d85e1820c200970a590025c15cc009705f70025c00540097050d0025c20bc00970bc30418400f6000e003d8225800f606f2003d824f800f60882003d821e800f60872003d821a800f60862003d804b800f60136003d804e800f6002e09c88016c112c005b03790016c21ac005b08710016c000c005b046d0016c127c005b04410016c10f4005b04390016c10d4005b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1380038004e17420013804c8004e0136001384978004e128a001384178004e178608308003c127c000f04410003c10f4000f04390003c10d4000f0a390003c18a4000f03670003c017c000f00070009c07fc002704310009c2964002704510009c113c0027003d0009c137c002703590009c00dc00270bc30009c20bc0027004b0009c004c00bb) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1382368004e093e001382208004e087a0013821c8004e086a001382188004e1236001381718004e10f60013810a8004e089e001380168004e06220013851c8004e0c52) (ReplayFast.packedGroup 0 0x4e10d6001384388004e0006))))))
def a20 : List (Nat × Nat) := [(1,0xe203841820a00380180040011), (2,0x2aa07100e006001800bc05a02000e806402200b), (3,0x37615503880c105780c005a022010006402200a), (9,0x1c406082800e00600168080032011), (11,0x3761740aa81c408f046018202000c8044010007), (12,0x76a0e203c00e003001680a404001f00e804400c005), (25,0x17403880e104c80bc05a011), (27,0x174038809e04c00c005a0290110080022005), (29,0x37615503880c101800bc05a02000c804401c00a), (47,0x1bb0aa81c406080c00520240100064022007)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4f80268013e003e004f826f8013e0f02004f84e88013e0032004f80478013e0112004f85a18013e15460570800fc0ddc003f007f000fc007c0e55004b84358012e0006004b848d8012e001a004b84388012e08da004b824f8012e0882004b821e8012e0872004b821a8012e005a004b83148012e0d42004b81b38012e03f2004b81088012e10fe004b82188012e0036004b84178012e002a004b80098012e106e004b843d8012e042a004b82288012e07d6004b82268012e07d2004b82698012e09e2004b82278012e0896004b85da8012e0f82004b818b8012e007a004b80218012e07ba004b81ec8012e09b2004b84cf8012e1096004b83348012e0aa6004b840f8012e0c4e004b80fb8012e163205c08021c1134008704d30021c2ed40087087b0021c13c4008704510021c0fac008707c10021c00f4008707f90021c0fa40087044f0021c2304008705190021c22ec0087051d0021c06a4008701bb0021c06e4008704e30021c22f4008701e10021c0fcc008703f90021c1d2c092d003d81f4800f60a52003d82eb800f60fb2003d81ef800f6165a003d8460800f60fa2052a8016c21ac005b08710016c000c005b046d0016c127c005b04410016c10f4005b04390016c10d4005b04310016c006c005b082f0016c0054005b000d0016c004c005b08370016c0844005b091b0016c21ec005b02150016c1fe4005b01f90016c134c005b0a590016c1144005b044f0016c1134005b044b0016c28e4005b06250016c1acc005b0b810016c241c005b08590016c20c4005b00310016c00b4007b031f001ec2d14007b0043001ec0c74007b003d0025c079c0635004380f88010e02f6004382a98010e104a004380fb81472007b0907001ec21ec007b0215001ec1fe4007b0237001ec21ac007b0001001ec1134007b03e9001ec134c007b044f001ec112c007b0529001ec175c007b03df001ec0864007b0b49001ec1e2c007b0319001ec0dcc007b0027001ec04bc0f69002d8226800b610d6002d8438800b60006002d8236800b6093e002d8220800b6087a002d821c800b6086a002d8218800b60026002d841b800b60036002d80fc800b60422002d851c800b61702002d8418800b60062002d8006800b61236002d8225800b614b2002d8312800b6120e002d8227800b60d66002d842c800b6105e002d800a800b610f6002d810a800b608a2002d84a1800b61556002d818c800b60d26002d832a800b6062e002d80f8800b6143e05d6800dc00340037086b000dc21c400370003000dc11b40037049f000dc11040037043d000dc10e400370435000dc10c400370013000dc20dc0037091b000dc2494003707f9000dc08dc0037087b000dc07e400370001000dc1134003703e9000dc134c003704f1000dc112c00370b41000dc03f400370a67000dc0c7400370b45000dc2d3c0037031b000dc0dec003703d3000dc006c005b053d0016c28ac005b01810016c0864005b03170016c15ac005b058b0016c045c005b022f0016c18a4005b01ab00dc4006e07a6001b82258006e06f6001b84318006e03f2001b821a8006e0862001b841b8006e01fa001b81018006e10f6001b810a8006e0ff2001b811b8006e15f6001b852c8006e089e001b82268006e03fa001b800d800b60c52002d85f3800b606ce002d8350800b60f56002d80fa800b60a02002d8551800b60c76002d843e800b60ae2002d83ee800b60246002d8286800b6068205ea800dc113400370191000dc218c00370211000dc21ec00370215000dc296400370451000dc113c0037044b000dc28e400370625000dc1acc00370859000dc008c0037001b0016c07c4005b017d0016c154c005b08ad0016c07d41215001b80118006e0896001b82268006e036e001b80fe8006e07a6001b81bd8006e10c6001b843d8006e042a001b83fc8006e046e001b80008006e07d2001b857d8006e089e001b828a8006e0432001b82b58006e0b16001b81128006e134a001b805c8006e0a62001b83ed8006e145e001b81048006e0152001b836c8006e0dfe063a8006c21ac001b08710006c000c001b046d0006c127c001b04410006c10f4001b04390006c10d4001b04310006c004c001b08370006c246c001b07f90006c1144001b03eb0006c1134001b03e90006c13c4001b044b0006c0cb4001b03270006c006c001b06290006c0034005b0a350016c0f6c005b07650016c0c74005b042d0016c2d14005b0aaf0016c1dfc005b017d0016c2d3c005b05290016c06dc1559000d84358003610e2000d80018003608da000d824f800360882000d821e800360872000d821a800360036000d8314800361472000d831280036003a000d848380036001a002d8227800b610f6002d8357800b60862002d8009800b6106e002d8108800b6124a002d810a800b603f2002d8228800b607d6002d8226800b607d2002d857d800b614b2002d8225800b6105e002d85c0800b6009e002d84bb800b60e5a002d8418800b60f46002d84bc800b60466002d80c7800b60062002d838f800b60aae002d846f800b6010a002d81e5800b602f6002d831d800b60a52002d81b7800b603f606aa800dc00340037044f000dc21ec0037086b000dc21c400370003000dc11b40037049f000dc11040037043d000dc10e4003706af000dc10d400370431000dc004c00370837000dc08440037091b000dc0854003701f9000dc1144003703eb000dc13c40037044d000dc112c0037020d000dc0ddc00370367000dc2e840037087f000dc02640037009b000dc02740037002d000dc20bc00370791000dc07ec0037001b001ec20c4007b018f001ec2ed4007b084b001ec1f04007b0317001ec2cb4007b090d018d4006e089e001b80278006e001a001b81938006e0896001b84318006e0036003d84da800f60ab6003d802182d5a005b00950016c026c005b00030016c21ec005b02150016c113c005b044d0016c2d04005b0a670016c218c005b001b0016c014c005b055b0016c154c005b01fd0016c07c40a79) (ReplayFast.packedGroup 3 0x4310006c246c001b09250006c21ec001b02150006c1fe4001b01f90006c113c001b044d0006c112c001b02110006c004c001b08370006c0034002b001b000ac20bc002b0015000cc00b40033018f000cc299c00330b81000cc013400330a39000cc18a400330377000cc0d9c003306a1000cc007c003304df000cc1e04003309d1000cc00640097008f0025c022400970b430025c2a8c0ae1002d8435800b610e2002d8001800b608da002d824f800b60882002d821e800b60872002d821a800b60862002d800d800b6105e002d800a800b6001a002d848d800b6124a002d843d800b6042a002d83fc800b6089e002d8225800b6005a004b83148012e06ee004b81b38012e0d42004b80258013e14ce))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa1000ac0294002b009f000ac28cc002b0a07000ac25a4002b0553000ac0804002b0837000ac20bc002b01f502514004e120e001382258004e00fa0013821a8004e0862001382288004e089e001380458004e014e001385af8004e019205588006c21ac001b08710006c000c001b046d0006c127c001b04410006c10f4001b04390006c10d4001b) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x4350009c10c40027044f0009c1a8400270013000ac2c2c002b0887000ac149c002b04df000ac0dac002b0041000ac1e9c002b03c1000ac18ec002b094d000ac024c002b) (ReplayFast.packedGroup 0 0x2700230009c241c0027044b0009c01f40027))))))
def a21 : List (Nat × Nat) := [(6,0xe2030414007003000b4040011), (9,0x3a018d0afc5540e203801820ad03000c005e029010007c02200a), (15,0x6e030014809004001f0088030010007), (30,0x7003681900c105f02dc15e0a004f826412c088), (33,0x7101c00c105782a014009f04c8258120084)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0xd841680036085e000d80068004616b200118315800460d52001181bb8004600fa0011800a8004610620011800c80046001600118350800460036001180fb80046004200118013800460ce20011826c800460c4e001181b4800460022001d81ae800760e02001d84af800761556001d82f68007608ee001d80b680076014e001d810e80076063e001d81de800760df609a0800dc21ac00370003000dc246c00370871000dc11b40037049f000dc11040037043d000dc10e400370435000dc003400370b59000dc21ec00370215000dc10c4003706a9000dc2494003702e3000dc20b40037042f000dc18ac00370015000dc00640037000b000dc1a8400370907000dc112c0037007d000dc0ddc003707f9000dc08dc00370001000dc2bec00370a59000dc11440037044f000dc1134003707b9000dc137c0037001b000ec1564003b057f000ec032c003b0093000ec00740047031d0011c2d1400470b4f0011c0c6c004707030011c2a8c0047063b0011c1eec004709390011c1f740047015f0011c01640c19001d82258007600fa001d843580076124a001d843d80076042a001d83fc80076046e001d830180076089a001d84028007603ce001d818f800760636001d837d80076026a0946800dc21ac00370003000dc246c00370871000dc11b40037049f000dc11040037043d000dc10e400370435000dc003400370b59000dc21ec00370215000dc10c4003706a9000dc2494003702e3000dc20b40037042f000dc18ac00370015000dc00640037000b000dc1a8400370907000dc112c0037007d000dc0ddc003707f9000dc08dc00370603000dc113c0037044d000dc05bc0037009f000dc029c003700d1000dc058c00370553000dc1efc00370527000dc0dcc0037036b000dc006c003b031d000ec2014003b01e7000ec0c7c003b031b000ec1bec003b0135000ec1c841545001b84358006e124a001b83fc8006e046e001b852c8006e089e001b85a28006e169e001b818d8006e1546001b82fe8006e02aa001b85888006e00ae05868005c241c0017044b0005c01f40017044f0005c00740017000b038f4006610d6001984388006608da0019824f8006608820019821e8006608720019821a80066086200198418800660ff2001984178006616060019851e80066168a031c8005c027c001700a30005c113c0017044d0005c003c0017000b000cc1e4400330553000cc07ec003301f105eb40056120e001582258005600fa001581bb80056041a0015824f8005608820015821e8005608720015821a8005608620015843d80056042a0015852c80056089e0015801180056002600158357800560e3e0015830c8005600a6001583978005601460015805280056013e00158060800561466001582b180056095a001580fe80056074a0015831f80056002a001981af81e42002b0837000ac21ec002b0215000ac1144002b03eb000ac1134002b082f000ac28c4002b053d000ac2f9c002b01f1000ac07d40aa5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x443000dc10fc0037043b000dc21ec00370215000dc1fe400370237000dc000400370603000dc29640037044f000dc11340037044b000dc070c00370b43000dc11b4003700f9000dc228c00370971000dc1e2c0037056b000dc184c003700b5000dc02e4003700bb000dc0f0400370761000dc201400370747000dc1e0c00370157000dc03ec0037015d000dc057c00370167000dc059400370579000dc0e9c0037042b000dc00640037008d000dc140400370bef000dc1ca409d90019821b80066042a0019800080066089e00198226800660896001985208006608e2001985f1800660e52001983cf800661326001985b08006601260019804882e9a002b084b000ac23ec002b0219000ac0604002b056b000ac045c08ad00118435800460dc60011822180046087e0011821d80046086e001182198004608a200118158800460e9e001183368276a001b01db0006c10c4001b04350006c10e4001b086b0006c1b8c001b04430006c10fc001b043b0006c10dc001b04330006c1fe4001b02370006c0004001b04510006c1134001b044b0006c02e4001b06bb0006c25c4001b058b0006c17cc001b02190006c115c001b08e50006c0ac4001b074f0006c19b413b5000384358000e10e20003843d8000e042a000383fc8000e046e0003857d8000e14b2000382288000e089a000382258000e0006000d82368003605c6000d8492800361236000d824f800360882000d821e800360872000d821a800360862) (ReplayFast.packedGroup 3 0x7610d6001d8438800760862001d821a800760872001d821e800760882001d8330800761642001d822e80076093e001d83408007610f6001d810a800760ff2001d811b800760002001d83018007614b2001d822780076089a001d8225800760f16001d82c5800760ad6001d83b0800760172001d81e080076026e001d83f280076100a001d83098007608da001d83a3800760f06001d83478007602be001d80b0800760aea001d82b780076011a0bee800dc10c400370435000dc10e40037043d000dc11040037049f000dc21ac00370871000dc198400370b21000dc117400370685000dc1a04003709d3000dc1b8c0037))))
def a22 : List (Nat × Nat) := [(1,0x7101820a00380180040011), (5,0x2e815503880c101800bc05202000f007402200b), (6,0x1c406082b814009403c81d00e006101c009c03c01c), (8,0x1c406082801300940380078038018), (10,0x68832e85e01820b704f826412808003c81d0070029), (12,0x18d8ba21c409404601820b104001e40cc02c0158098048022010006402c004), (13,0x2e887101820a003a01c00a80380120080032004), (14,0x5d10e2030414007903a01c00b005401c00b4048008)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1545 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1545 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1545 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1545 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1545 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1545 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1545 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1545 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1545 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1545 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1545 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1545 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1545 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1545 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1545 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1545 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1545 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1545 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1545 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1545 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1545 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1545 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1545 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1545 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1545 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1545 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1545 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1545 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1545 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1545 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1545 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1545 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1545 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1545 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1545 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1545 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1545 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1545 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1545 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1545 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1545 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1545 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1545 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1545 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1545 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1545 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1545 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1545 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1545 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1545 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1545 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1545 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1545 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1545 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1545 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1545 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1545 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1545 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1545 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1545 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1545 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1545 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1545 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1545 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1545 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1545 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1545 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1545 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1545 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1545 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1545 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1545 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1545 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1545 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1545 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1545 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1545 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1545 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1545 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1545 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1545 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1545 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1545 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1545 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1545 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1545 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1545 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1545 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1545 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1545 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1545 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1545 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1545 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1545 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1545 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1545 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1545 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1545 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1545 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1545 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1545 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1545 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1545 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1545 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1545 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1545 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1545 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1545 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1545 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1545 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1545 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1545 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1545 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1545 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1545 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1545 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1545 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1545 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1545 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1545 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1545 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1545 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1545 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1545 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1545 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1545 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1545 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1545 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1545 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1545 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1545 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1545 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1545 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1545 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1545 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1545 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1545 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<1545 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<1545 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<1545 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<1545 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<1545 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 64, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<1545 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg143 : ∀ i : Fin 64, outRef (9152+i.val)%2≠0 → outRef (9152+i.val)/2<1545 ∧ newAt (outRef (9152+i.val)/2)=(9152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg144 : ∀ i : Fin 64, outRef (9216+i.val)%2≠0 → outRef (9216+i.val)/2<1545 ∧ newAt (outRef (9216+i.val)/2)=(9216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg145 : ∀ i : Fin 64, outRef (9280+i.val)%2≠0 → outRef (9280+i.val)/2<1545 ∧ newAt (outRef (9280+i.val)/2)=(9280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg146 : ∀ i : Fin 64, outRef (9344+i.val)%2≠0 → outRef (9344+i.val)/2<1545 ∧ newAt (outRef (9344+i.val)/2)=(9344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg147 : ∀ i : Fin 64, outRef (9408+i.val)%2≠0 → outRef (9408+i.val)/2<1545 ∧ newAt (outRef (9408+i.val)/2)=(9408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg148 : ∀ i : Fin 64, outRef (9472+i.val)%2≠0 → outRef (9472+i.val)/2<1545 ∧ newAt (outRef (9472+i.val)/2)=(9472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg149 : ∀ i : Fin 64, outRef (9536+i.val)%2≠0 → outRef (9536+i.val)/2<1545 ∧ newAt (outRef (9536+i.val)/2)=(9536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg150 : ∀ i : Fin 64, outRef (9600+i.val)%2≠0 → outRef (9600+i.val)/2<1545 ∧ newAt (outRef (9600+i.val)/2)=(9600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg151 : ∀ i : Fin 60, outRef (9664+i.val)%2≠0 → outRef (9664+i.val)/2<1545 ∧ newAt (outRef (9664+i.val)/2)=(9664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<9724) : outRef i%2≠0 → outRef i/2<1545 ∧ newAt (outRef i/2)=i := by
  by_cases he0_76 : i<4864
  · by_cases he0_38 : i<2432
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
      · by_cases he19_28 : i<1792
        · by_cases he19_23 : i<1472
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
              · have h := routePg22 ⟨i-1408,by omega⟩
                rw [show 1408+(i-1408)=i by omega] at h
                exact h
          · by_cases he23_25 : i<1600
            · by_cases he23_24 : i<1536
              · have h := routePg23 ⟨i-1472,by omega⟩
                rw [show 1472+(i-1472)=i by omega] at h
                exact h
              · have h := routePg24 ⟨i-1536,by omega⟩
                rw [show 1536+(i-1536)=i by omega] at h
                exact h
            · by_cases he25_26 : i<1664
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
        · by_cases he28_33 : i<2112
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
    · by_cases he38_57 : i<3648
      · by_cases he38_47 : i<3008
        · by_cases he38_42 : i<2688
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
              · by_cases he45_46 : i<2944
                · have h := routePg45 ⟨i-2880,by omega⟩
                  rw [show 2880+(i-2880)=i by omega] at h
                  exact h
                · have h := routePg46 ⟨i-2944,by omega⟩
                  rw [show 2944+(i-2944)=i by omega] at h
                  exact h
        · by_cases he47_52 : i<3328
          · by_cases he47_49 : i<3136
            · by_cases he47_48 : i<3072
              · have h := routePg47 ⟨i-3008,by omega⟩
                rw [show 3008+(i-3008)=i by omega] at h
                exact h
              · have h := routePg48 ⟨i-3072,by omega⟩
                rw [show 3072+(i-3072)=i by omega] at h
                exact h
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
          · by_cases he52_54 : i<3456
            · by_cases he52_53 : i<3392
              · have h := routePg52 ⟨i-3328,by omega⟩
                rw [show 3328+(i-3328)=i by omega] at h
                exact h
              · have h := routePg53 ⟨i-3392,by omega⟩
                rw [show 3392+(i-3392)=i by omega] at h
                exact h
            · by_cases he54_55 : i<3520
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
      · by_cases he57_66 : i<4224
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
              · by_cases he74_75 : i<4800
                · have h := routePg74 ⟨i-4736,by omega⟩
                  rw [show 4736+(i-4736)=i by omega] at h
                  exact h
                · have h := routePg75 ⟨i-4800,by omega⟩
                  rw [show 4800+(i-4800)=i by omega] at h
                  exact h
  · by_cases he76_114 : i<7296
    · by_cases he76_95 : i<6080
      · by_cases he76_85 : i<5440
        · by_cases he76_80 : i<5120
          · by_cases he76_78 : i<4992
            · by_cases he76_77 : i<4928
              · have h := routePg76 ⟨i-4864,by omega⟩
                rw [show 4864+(i-4864)=i by omega] at h
                exact h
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
        · by_cases he85_90 : i<5760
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
      · by_cases he95_104 : i<6656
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
        · by_cases he104_109 : i<6976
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
              · by_cases he107_108 : i<6912
                · have h := routePg107 ⟨i-6848,by omega⟩
                  rw [show 6848+(i-6848)=i by omega] at h
                  exact h
                · have h := routePg108 ⟨i-6912,by omega⟩
                  rw [show 6912+(i-6912)=i by omega] at h
                  exact h
          · by_cases he109_111 : i<7104
            · by_cases he109_110 : i<7040
              · have h := routePg109 ⟨i-6976,by omega⟩
                rw [show 6976+(i-6976)=i by omega] at h
                exact h
              · have h := routePg110 ⟨i-7040,by omega⟩
                rw [show 7040+(i-7040)=i by omega] at h
                exact h
            · by_cases he111_112 : i<7168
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
    · by_cases he114_133 : i<8512
      · by_cases he114_123 : i<7872
        · by_cases he114_118 : i<7552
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
              · have h := routePg117 ⟨i-7488,by omega⟩
                rw [show 7488+(i-7488)=i by omega] at h
                exact h
          · by_cases he118_120 : i<7680
            · by_cases he118_119 : i<7616
              · have h := routePg118 ⟨i-7552,by omega⟩
                rw [show 7552+(i-7552)=i by omega] at h
                exact h
              · have h := routePg119 ⟨i-7616,by omega⟩
                rw [show 7616+(i-7616)=i by omega] at h
                exact h
            · by_cases he120_121 : i<7744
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
        · by_cases he123_128 : i<8192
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
      · by_cases he133_142 : i<9088
        · by_cases he133_137 : i<8768
          · by_cases he133_135 : i<8640
            · by_cases he133_134 : i<8576
              · have h := routePg133 ⟨i-8512,by omega⟩
                rw [show 8512+(i-8512)=i by omega] at h
                exact h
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
        · by_cases he142_147 : i<9408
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
          · by_cases he147_149 : i<9536
            · by_cases he147_148 : i<9472
              · have h := routePg147 ⟨i-9408,by omega⟩
                rw [show 9408+(i-9408)=i by omega] at h
                exact h
              · have h := routePg148 ⟨i-9472,by omega⟩
                rw [show 9472+(i-9472)=i by omega] at h
                exact h
            · by_cases he149_150 : i<9600
              · have h := routePg149 ⟨i-9536,by omega⟩
                rw [show 9536+(i-9536)=i by omega] at h
                exact h
              · by_cases he150_151 : i<9664
                · have h := routePg150 ⟨i-9600,by omega⟩
                  rw [show 9600+(i-9600)=i by omega] at h
                  exact h
                · have h := routePg151 ⟨i-9664,by omega⟩
                  rw [show 9664+(i-9664)=i by omega] at h
                  exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<9724 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<9724 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<9724 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<9724 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<9724 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<9724 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<9724 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<9724 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<9724 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<9724 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<9724 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<9724 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<9724 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<9724 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<9724 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<9724 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<9724 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<9724 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<9724 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<9724 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<9724 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<9724 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<9724 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<9724 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 9, newAt (1536+i.val)<9724 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1545) : newAt i<9724 → wantedMask (newAt i)=get4 s23 i := by
  by_cases he0_12 : i<768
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
      · by_cases he9_10 : i<640
        · have h := newPg9 ⟨i-576,by omega⟩
          rw [show 576+(i-576)=i by omega] at h
          exact h
        · by_cases he10_11 : i<704
          · have h := newPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
          · have h := newPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
  · by_cases he12_18 : i<1152
    · by_cases he12_15 : i<960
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
    · by_cases he18_21 : i<1344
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

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
