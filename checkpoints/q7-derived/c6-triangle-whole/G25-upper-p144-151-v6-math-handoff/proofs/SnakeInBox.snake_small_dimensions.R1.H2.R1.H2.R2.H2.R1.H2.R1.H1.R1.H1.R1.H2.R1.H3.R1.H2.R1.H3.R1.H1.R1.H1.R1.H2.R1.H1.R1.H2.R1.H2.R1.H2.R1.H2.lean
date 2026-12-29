import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
  let v : Nat := (if page < 15 then (if page < 7 then (if page < 3 then (if page < 1 then 0x9da852f14ba7b59e867949dfe76910244083ff51b646ce7a09e4e77e9da02c5417905441447351ab46e019f07021a346d39e4a77d9d9c5262ea4521148277c9d98b9f0cf27650af895b25683f40a7429b143c2a00fb03ea0a685231424524144c50b14283f70fc43f00af42a80a9c186 else (if page < 2 then 0x9f4e7c89ee67a59e627839db4e2a38b56c14fc957a59dcdb436f0db14c90db2539cdca4cb8db35440dbb4c716093709323539a7d29f1e7b89e927979e08b834710bae2eb560c4708bac9f467c69ede7a39e5a781249c93f4191513418d060538d0611d9877f1df87521dda7c59e8a795 else 0x49d928649e52844a0db17461d89d460117f6261ae8460d1826c1e7f09f327a99e6e771a08678f9d80ddc376599f3768def376d9a36974ce4335a7466924b372d28b36624c7bf1ec87b51ed07ba1ee07b09dc050213fc53f66998af9fba799608d819604813e04f4139607981c9f927dd)) else (if page < 5 then (if page < 4 then 0x6d997a26da6839a0de7f49faa7da9f427c09eb679f9e2a7756d0db7fa0e28369fce7e99f3e7bf9eb1b3058cd63258de835a0b27f29fa27e19f627be9eae788692da4c6c6952d54b152f9fc67e79f827d79f367bd9eaa79c9e1e77267919e76cad3444d613434d699b64d55b0b4d5d277 else 0x54f21418db64b682d23c490a64648eca3b18ff5eb07aba3348d7636a768635e81861aa890e17785da29280f219388aa229859e13a7eae1348811e9987fe1fb84c613c762dd8a762212e761dfb479d1e7178b1cc7757d7855e1d7976af97885e61abf5e75ac76d957895e65ac15e79ac9) else (if page < 6 then 0x89b626a89f626c99d266e89e61d69b0a66c98e66389989f98651d9c8672e66a7ce2609993583460cd83b60e98388b3175c5d397ea5fd97e68c097e78bfd7e85fd17e95fd62a191aa29d8a7e4eb8a9e4718a822a891a25528aae46d93aa1ea574d5e658fd64258f220c900220852d5539 else 0x67ad8fc627d6eb5a3958a516943c4d91288472d18941bd00e3cacdf53394bb92d3898023f47c615084140d782d2979a5e797a25ec97ba5e997c67019cb256b95de56a95da5799b4e72093fa5069b264fd94165099b2a47f91f669691fa4869a5e44499f23d98f623e38f8669a8b062c8))) else (if page < 11 then (if page < 9 then (if page < 8 then 0x21a4868218085f217885a215c85621508532144850213c841210083f20f883a20b882d20b0829209881d206c818204480e203080b20288011fe4624188c621186c61a1860617185861517905d597dd8106ec1bae6ea9b986e51b806df1b6a6d15b326c75b0f6bd5acd6a21a706991a51 else 0x4af121d487121b4855210483d1d743b50ec43950da43190a23e48f593d30d653590d613550d533544d4f3490cf633cccee33b4cec3134c4c3128c413100c3e30f4c3b3030bfe2fc0be3292ca4a2924a442904a4028f4a3b28dca362878a10280ca0228049f527d09f327909e3265c86d) else (if page < 10 then 0x49a0b2b2c4557f2ca91695390b2045914e140348f056248f54018fff3fe4f703d5cf493d208e4210c8051fe07f70d0431a0c581c2070012d03d48230d2832e06d8114646591863498cd633187a61c5868619d85c616d85556955a256614a2522548351852ca4b252c74b0d2c24afd2bd else 0x933a104932a4c78cd5d0f8405cf273c60fa79b1d707579cd8732dd677331aef6bb9b794725b256c8db2141b1b0c6c25b06402182f60b9aec402982d6ba5ae73e90f9f6c98f9e6c35aed6ba9ae62edcbb42ed98b125f184d68cc8fa686982a60a486f21988652190cd149b8cc3333d26d)) else (if page < 13 then (if page < 12 then 0xa17a85da17285a00f1d512de5f875d2a67b991e480392490f8d2930598de0ef0e1d3cf3af573e27890285abd3d5976d8889ade6b69cde407901a72499623748dca7159c4e33f985a6159852707884e14b989e14a8525cb5965626090c654c895e54b94de1c38f363c7938e0ee8d0a102 else 0x3d0cf423cfcf3e1fcc7f11fbc7ed1fac7e31f7c022005401323388cf23288c9231c8cc23188cd23408c5230c8cb23114d44bd523b443175f57acd846aed980299dafc6b8da12637db646c7d8816e2db915d8a5c35c0d96b95215ef93814db6eb5ba5a1be866a196864a18a861a18285f) else (if page < 14 then 0x816439e4a0a87254ad8733f455404d2c5f3860408a95fc812933d64555d0a2542ba4978c658f6879d6d96b4e86b8421cbd29a0a636e25d406581f8f7e0dbde00dd9430e75be96e225b84db13e686b534c4f056665435ad4463093e66b0f6f3cc8b6e5acd24a49fa8685d34b782dc4f44 else 0x5aa96ac11b046b11d048d4f513e04f5d3d8136020c0da887b08b0a380e241f395e251e91020f67b59ed0971658f7f31fd8779ddf577c1e667f69fdc7f5e53094aa52687d25b096382f009e5a429971f587e0a4a70f65dd96ecddd396c65b396d5f5f8e05fdf7bd5bf29b8d37174999ea)))) else (if page < 23 then (if page < 19 then (if page < 17 then (if page < 16 then 0x8be5d9d958562a7b866ed73fa1b47e2a5630921f6a5cd82e75259a3005ca5e17971c91936dc5e673ce29239cb6a1b2015629fc6e321e556f4f28eb50cc0fd649e225b7d5cd5f053122f4b4590161b0a395ad0c4431158cf13180043ae8eb83ed8fd30f1427209b83cd559957300001ea else 0x201287008ac7dd94800840e3c38e6b4487a1940072020d9ec10a8375749c03389a4fab21d1b73a1cce2c1d8474867b476267c41f258a41e0862d6ae0a19af867f4df96660dd54a7198163818e148f510e6609a575d855ed53592f7620e25a67c039b4b6041c74a58033f21017556e493) else (if page < 18 then 0x248c9340e9836023006bd2d4894a19504831260b1f1960e7c8b70fdc3f6926c54ba152080c6a58a721bc235d35124d4b7024ba55e6d813b9379e86c3eb087524d81f959acecc77b10676e9d9f50e5d1e76ae43a00a547901b787974ed5ada1b7528186b9ed886cd86285f079521c8742 else 0x1a082aa49592421d749252b843ab0eb0f304dfd5341cf514b1b9c6b41d5494311e9528556466222188d61218b5f555dd02379518e40709024498a812d59de929bda0b77de16c6e863d36d6c58f85a45aa15e09ca2960bd626aa1844bcd2f45bf1b584b321cf8aee2663eb84d53f488bb)) else (if page < 21 then (if page < 20 then 0x5d30822194475710eccd8552446238962d815ddc2c4a75af61ef6712051a71157596d574a96d65b40dcd5828e631f643b068941b799ddb7a8b5a15d47304f123508d86bca6b911a173a02403d64ead6d740516a35b223171a6dad70fd43cb2dfc92a106477c4988fba2de87800f086f8 else 0x3ed15096d8813f78022d76b3c4518cc97c15d3cdcf057c885975cc7a8c625031cf8481327a2d191c94b69c41f5a616536b4aac7ca400e2b197082db207de2638f16cc5b298d619149873600d715c1d0fe4364bd529a54d13614c7335307cb3d18f4733a0e213870739225c82f08e96e7) else (if page < 22 then 0x3ca4f0a5d14f075fee584601a352195910a393daa935fc9ab2f6c9cc28fcd557090a3570964ed783c7f6709dc217d2dbb779ed8045a925b207e8ca845f64d45d5136f8fbd184403c94723b996d6f559737b54c546454fe8137d91b83b55017db63031d59f7b7f543ca01105e25c925ea else 0x87021d45b83a50ea0b4d45ce5a472801ab2e0113d110874431d437a5fc11141db21c856acb478c8e5865444e3f49ce22449fe3bb7f6474f49486d5494db8f6d49dfd84862995c69a9e34287cc5b6a2730f3df841b004d6242cedc4cd59e250d43af8af1de82bf87987a9490a3c89742))) else (if page < 27 then (if page < 25 then (if page < 24 then 0x88db8a43541fb155d97e05088774ea659f6e356d82a1ddf68f70aa008fe8696a45c7e4e5e15131d248b08a4094193804319d84271a80ec0138d39519c4ad410e518a1ba5ff5898876b107867d4e187510288d8d533c423408090d196d18b71edff61b44ae2106c8a90db65ac4cc218f else 0x2695c648ec046e1eb45171eb076e89be17595b562c5c6530940aa5495b256c2034876f7d5943d9569be52f402209b317b13941f707d8838852559920b4cdcb1ef1a2a07d13fa500dacc05955141de8bda7c153d11ad47403945b611a601da4e21edb96020f42f3d97f905008760d90b1) else (if page < 26 then 0x8d8a59b6d1e2069a45b6c6dae7049a1a2c39a4a6bd9b3640491ee2bd9a9a7032e314df87447a12f606595e321ee8f8869e516e8769bf20199645a7719fe0c29695c874b748764f90d823d55b8e336d3a242d4f1493c01ae8ef878989f969087a066d89a057b243865d19709121c24dba else 0x60025f05e45c9f923648a97721cc72763891f2594a3b34ecb860a16e868619272587c886399457069f957051c9a53622b57201ab272a5ca5848a4766ad268b724a6fe7ba26707ba5eed3b3e0dc9cce1de888a16800c9c159c6a4c672c66aa8bae49d8bcdf0a920a4818395c7371da685)) else (if page < 29 then (if page < 28 then 0x3b093781bea859192416786410b22f48edba1609a32658cce1ce09c86b089ac00d21801d1622e6b12195874084a6ea04187598f157e420e94d89c84448d97484ddc5a01e223c022657c70155d13c2d39879194ab7064b7501f64f519987431bdcf23968100c318a73c9cd650b7039c83 else 0x360d7b77b69e92897d39e65f0cf7218e3b80e19a9d77fc90664a53e20e3591e8bee5cf5efd7b2959d7c0973037697544457b5d6cb6545c175b357c33f815875091c7571457c7503e4395025cbc72a9413506542095625b467fa2964950c7737d08b61928bca2f787311de65f2199d23f) else (if page < 30 then 0x37c908051bcae642064910248d882abcb6637aa4e93759c714cb1e41040c5037239ca82084c7008be5c855c50b067b93876e6cb6f1b2c38519c8b1342cc9cb26bc9ae22b0cdc4f406e41590faa0b7014919d5b9a49017554955ba02df90563818e0e5ed1c881c3c36b36192fc23adb9d else 0xa1e46705b7843e271e4e15f5545e57121570f6c3c4708d8bd707a4e88a980992ba16c362f8d874c00b1d0acd9215ae4b3179593b82f44bbd131e1f172706a67031b447dd568f71b1b636e655e847555302f5e50c56fe218897a223)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 15 then (if page < 7 then (if page < 3 then (if page < 1 then 0xa24803b26c6892a24a8922a4489e2aac85d1f41b1f56153a519387491b3def334c8fd3a248b7920d0dfaa249b88193d4e4924e273a24843f02800a1024e8924ebd38d34ce48f11313855a8883349a91484921b5a451c65319486fd19441352acd6a10f786505bb93f436f1a9936f4d8a else (if page < 2 then 0xa24a892a24a892a24a892a24a892a24841ca24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a8925b26892a248dffa24a892210a892a24a892a248edfa249e6ca24a263a24a892a24a892a24a892a2492937e9289249ba892a24a892a24a892a24a892a248c2d else 0xa24a892a24a892a24a89289c6892a24a8920f12892a24a892a2496c8a24a892a249782a2496ca64f2892a24a892a24a892a24a8923db880b1958f5ca24864ca24a892292a892a2488412cde892a24a892a24a892a24a892a248ff17ea068609fa892a24a892a24a892a24a892a24a892)) else (if page < 5 then (if page < 4 then 0xa24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a89220ca892a24a892a24873ea24a892a24a892a24a8925f9e892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24965ca24a892a24a892a24a892a24a892a249380a2486df else 0xa24996b891a892a24a892a24a892a24a892a24a892a24a892a248d307072892a24a892a24a892a24a89220c6892a24a892a24a892a24a892a248840a24a892a24884ba248b83a24a8921b86892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892) else (if page < 6 then 0xa24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a249f95a2496d3a24a892a24a892a24a8925f72892a24a892209e892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a249b59192c928a24a892 else 0xa24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892))) else (if page < 11 then (if page < 9 then (if page < 8 then 0xa24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a89238fa892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892 else 0xa24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892) else (if page < 10 then 0xa24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892 else 0xa24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892)) else (if page < 13 then (if page < 12 then 0xa24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892 else 0xa24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892) else (if page < 14 then 0xa24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892 else 0xa24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892)))) else (if page < 23 then (if page < 19 then (if page < 17 then (if page < 16 then 0xa24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892 else 0xa24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892) else (if page < 18 then 0xa24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892 else 0xa24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892)) else (if page < 21 then (if page < 20 then 0xa24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892 else 0xa24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892) else (if page < 22 then 0xa24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892 else 0xa24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892))) else (if page < 27 then (if page < 25 then (if page < 24 then 0xa24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892 else 0xa24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892) else (if page < 26 then 0xa24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892 else 0xa24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892)) else (if page < 29 then (if page < 28 then 0xa24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892 else 0xa24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892) else (if page < 30 then 0xa24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892 else 0xa24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892a24a892)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 15 then (if page < 7 then (if page < 3 then (if page < 1 then (0x978447780bc05600ffc05e02b007cb42532d08fcb423b2d08ccb4223b405a02b006fa02d0158037680b4056025d603b01680afb01780b40572908fca423b2908cca4223c80a404e009ce037017809f380dc052027dc05e029013e1020808402304042019008c10108074023080740320118202100f8046100f80640230807c03a0118f84763e1198f8446f80fc03e00fbe03f00f806ef807c03600ffc03e01b007c742331d088f601f00e806fe01d00d802e32111b203900c8026b807c032017dc03e01900bd1010804401b4402200d004c201100680268808402200fa201100780268804401e00d8402200f006c401e00d004fe02f00f803e100f804401f3c05e01f007cf017804401f3c03e011007de01f008803e680b402200d9a01d0088036d00e804401b24052019004c900c804401348064022009c8044012007,0x9e809d209a409770961094b0935091f090908db08ae088008520825080f07f907e307cd07a007720744071706e906bb068d06600632060505d805c205ac05960568053a050c04df04c904b30486045a0444041603e803bb038d035f0332030402d602a8027b024f022201f501c70199016b013e011000e200b500870059002c0000) else (if page < 2 then (0x28212fa084b682129a0847e8211da0846682111a0020008203e01e00e0060020a0030010004101e00e0060020c1040810407f8204101f80c70408203f01ce0810407e03dfe03f017807ff80fc06e01ffc06e02f00fff01f80ec05ff80ec05e01ffe03f01d80dff810407e01ffe04101f80be080fc05e01ffe04101f80de080fc06e01f8203f01b80bff810407e03b8203f01d807e080fc07602f8203f01d80de7612f9d84b6761299d847e7611d9d8466740ba03d00f807803b019006aec0f603b015dd80ec05601bf603b015806eec0f603f01ddd80fc07602bfc07602b00dcdc25f37096cdc2533708fcdc23b3708ccd80ec03e01c00dc06402600b4d816c07601f00e006e03200b5b81dc06e027b703b80fc06f6e03f01b809fb80dc066027b703b80e406f6e03901b809e080c4052011e20310168046080c405a011c405a029008e202f01680465e12d97847e5e11d,0xa860a700a5a0a440a2e0a180a0209ec0988092408f508c608970868083a080c07df07b107840756072806fa06cc069e06700642061405e605b8058a0574055e05480532051c050604a204730444041603e703b8038b0375035f03490333031d030702a3023f021001e101b201840155012600f800ca009c006f0042002c00160000) else (0x3881b409a02dfa07103680b7881b40ca02dfa06d03580b7881b40d602d8103c81c40d3e40e2069014f903881a4093e40d2065014f10348194053c40d2065024f903881a40cbe40d2067014f1034819c053e40e2069033d8428361096d8423f6108ed842235f0acd7c2375f087ff02f813c03f7c0ae04f00fff02f815c09f7c0b604f00fff030817c03f840be04f00fff030817c09ffc0c205f02dfd030817403b840ba04d00ed64213020790308167c8164092019f206102c806708164092019f206102c8127881840a2011e205102480478814409a011c205102680478814409e011c205102780468813c092011a784469c0ce03701780a004f023003a9c0ce037017809e04a023003b3c0de04f007e781bc0be04fcf02f813c0974d0a0d3423bb40a204d022d9028812408b64092047022e2819408a005c502a811400b8a0490228017140ca049022e28154092045a084ee82137,0xaa60a780a4a0a1c09ee09c0099109630935090708d908ab087d084f082107f307dd07c707b1079b0785076f07590743071506e706b9068b065d062f060105d305a5057705610532050404d604a8047a044c041e03f003c2039403660338032202be025a022b01fc01cd01b701a101730145011700e800b9008a005b002c00160000))) else (if page < 5 then (if page < 4 then (0x4081fc0f20718103f81f40830207f03e81c6fe179bf85c6fe141bf84eefe12fbf84b6fe129bf847efe11dbf8466fe1118103f81ec0df0207f03d81defa179be85c6fa141be84eefa12dbe84a6fa11f8103e81ec0dbfc0f606b01dfd03d81ac077fc0fa07b01dde42e3790b0de42837909dde426f79097de42537908fde4233e40ea06902cf903b81a40b3e40ee075034ff03b819c06fe40ee06701bff03c81dc06f710a0dc42777109bdc425f71096dc42537108fdc423b7108cdc4223c40da069028f103781b40a30207103781b7f81bc09e02ffe06f03580bf881bc09e02ffe07103780bff81c40de04fe206f03380bff81c40de067e206f03580bfe81b409a02d,0x80f07e007b10782076c07560740072a071406fe06e806d206bc06a6069006610632061c060605f005da05c405ae05980569053b050d04df04c904b3049d04870471045b0445042f041903eb03bd038f03610333030502ef02d902c302ad02970281026b0255023f022901fb01cd019e01700142011400e600b8008a005c002e0000) else (0x1ee0b705380dfdc16e0a704bfb82dc1660a78083c41820b1f106082c4123e20c105882a7c41820b1056f883041620aff105882bc153820b105782a7ac1760af055dd82bc15608bbb05682ac117d20b10548296c415e0a9053f382dc15e0a7b7057829c10f6e0af054829f841820a1048f08304142099e1060828413bc20a104e82670414209d04cf0830414209fc1050827c123820a104f82678414209f04ee0828413e09da104f8274133be0a104f825e8413e097047d0827c136097db05d827c1377609f04d822f6c17609d04ddd827c13a09bd9050826412fae0b704f825f5c13e097043db827c12e087b704c825c10f6e09f04c825e7c132097043e782bc13e08fcd04e82341179a091046822f24152099044d48264112085a904c822410f020710308106040f2061020c081e40e20418103c81c40c30207d0308106040fa071020c081f40e20618103e81e40830207d03c8186040fa079038c081fc0c20418103f81c40830207f0388186040fe079020c081fc0f2061,0xbc10b920b630b340b040ad50aa60a770a480a1909ea09bb098c095d092e08ff08d008a108720843081407e507b607870758072906fa06cb069c066d063e060f05e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000)) else (if page < 6 then (0x1fa0dd0668277741aa0cd04efe83841ba09de106e833413bfa0e106e8337841ba0d5066fe83741b609df906c8324133f20e106c835fc41c20d1066f8834419e0c9e1068833c193e20d10678337b81bc0d0067832818c08eee06f034019e0ca047013bbc19e0c7027f7833c19604fe106e834419bda0cd0628237b41a20cd062ed833c19a0cbe5062821408baa0c50428117941aa0c5022ea833418a045d5064831408b0006082f81780b80580282000c105f02f01700b00204001820be05e02e0140040808304142041808304162041c105882840830106082c4143820b90508107041720b1050e082f4142041c105e82c4083820bf05081070417e0b1020ff82fc15e09fff05f82dc15f7e0b7057827efc1760af04fff82fc1760b7bf05d82dc13ffe0c105f82bf0417e0af04fe082fc16e09fc105f82dc15ffe0c105f82ef0417e0bb04fe082fc1760afc105f82ec16ff40be05e02ec1640aa04d5f02f01760b20550268075f40be05e02ec1640aa01d7d82ec13603bfb05d82ac077760ab04d80efec1760b304dfd82ec1660abbb05982ac137ec0be05c02dc14c09601b7b82dc12e037,0xd250cf60cc70c980c690c3a0c0b0bdc0bad0b7e0b4f0b200af10ac20a6c0a1609e709b80989095a092b08fc08cd089e086f0840081107ba0763070c06dc06ac067d064d061e05ef05c0059105620533050404d504a604770448041903ea03bb038c035d032e02ff02d002a1024b01f5019f01700141011200e300b40085002f0000) else (0x1a2051cd026e48126fc07f7a03db901cd980cec40635e02fad016d580aea40534e027a5012d080867c03f3a01d9b00dcc80665c02f2a01591008c7803e3401b1600b89004c041e20e1060c041f20e1060c041fa0e1060c041fa0f1060c041fa0f9060c041fe0e1060c041fe0fd060c041fe0fd070ff83ec1ee0efff07d836c177fe0fb07582eff41f60db05dfe83ec1d60bbff07e83ec177f20f50748366020f907b83a7fc1ee0d705bff83dc1ce0b7ff07b839c1aff20f706b82dfe41ee0e705bff83e41ee0b7ff07c83dc1affe0ef06782bfbc1d60cf057ff83bc1d60cff1077833c15ffe0f107782bffc1e20ef067f883b419a0adf107683ac19bf20e906482a7c41d20c9054fc83c41d20a9f9074839c153c20dd06c8347fc1be0cf04fff83841be09f,0x925091008fb08e608d108bc08a70892087d08680853083e0829081407ff07ea07d507c007ab07960781076c07570742072d0718070306d306a306730643061305e305b305830554052504f604c704980469043a040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000)))) else (if page < 11 then (if page < 9 then (if page < 8 then (0x3f01c007c030004fe01c0078030004fc019c070027004f8019c060027004fe0198078026004fc0190070024004f3019004c024004ff818007e020004fe0180078020004fc0180070020004f3818004e020004f3018004c020004f20180048020004ff815c07e017004fe015c078017004fc015c070017004f8015c060017004f0015c040017004ff815007e014004fe0150078014004fc0150070014004f3015004c014004eb815002e014004ff813c07e00f004fe013c07800f004f3813c04e00f004ea013c02800f004f8013806000e004f3013804c00e004f2013804800e004f0013804000e004fe013007800c004e7013001c00c004ff019809003e0130021f00cc04801e0098010f006602400e004c0087e032012007c0240043e019009003c0120021e00c804801c0090010e006402400c004800867032012004e0240043301900900260120021900ae048012005c010c8056024009002c008714189c5022404103fe07ffd03efd81efe40f3ee077f503af881c7bc0dfda06de9034f3819f940cbc2061df02fee81776c0b7b2059,0xc860c4a0c0e0bd20b960b5a0b1e0ae20aa60a6a0a2e09f209b6097a093e090208c6088a084e081207d6079a075e072206e606aa066e063205f605ba057e0542050604ca0481043803ef03a6035d031402cb0282023901f001a70191017b01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000) else (0x3301900ae026012005df80cc05601f009802cf806602b00f004c01678033015807002600b3f01900ac03e01200599c0c8056013809002ccc06402b00980480166402b815804801700b3f01980a803e0130051f00cc05401e0098028fc06402a00f804801466032015004c02400a3301740a802600e8051900ae054012005c028f806601e0098023b605600d8058023b605400d8050023fe06702780fc04e00f7e033813c07c027007bc019c09e038013803dfc0c804f01f809001efc06402780f804800f78032013c070024007b3819009e027012003d9c0ae04f013805c01efe04f01f804601ece04f013804601eb604f00d804601eae04f00b804601eac04f00b004601efc06602700f804c00e7c03301380780260073c019809c0380130039f80c804e01f009001cf806402700f004800e78032013807002400738019009c0300120039980c804e013009001cc8057027009002e00e6402b013804801600732015009c02400a00399009c024008c039fc0ce04c01f809c018fc06702600f804e00c7c03381300780270063f019809803e0130031e00cc04c01c0098018e006602600c004c00c7e032013007c0240063c019009803801200319c0c804c0138090018cc064026009804800c6702e813004e01d00633016c09802600d80319c0ae04c013805c018cc057026009802e00c6402b813004801700633815809802700b0031980ac04c0130058018c8056026009002c00c6602a013004c01400632015009802400a00319009c04c0120038018fc07801f00e0013,0x11be1175112c10e3109a105110080fbf0f760f2d0ee40e9b0e520e090dc00d840d480d0c0cc30c7a0c310be80b9f0b560b0d0ac40a880a4c0a1009d40998094f090608bd0874082b07e207990750070706be0675063905f005a7055e051504cc0483043a03f103a8035f031602cd0284023b01f201a90160011700ce0085003c0000)) else (if page < 10 then (0x7a03b016f901c806790148067c81040730407201982039014f901c80df901b8067901b80a6080e406fd404b28057a80e7900af2025ca02d012da029012e6023ac0473808e5011f4032015cc027b009dc0275009d601b005d600f005ec01e00b8e017003ce017003c501280162802400b1804e3005cc0173003cc00bfc0f806701f80f004efc07c03380f80780277c03c01980780380133f01c00cc03e0180099f00e006601e00c004cfe06401f80e6048fc07003200f80600247e033819007c0270123e019c0c803c0138091f80cc06401f0098048f806603200f004c02470033019006002601238019c0ba0300138075f00cc05d01e009803acc06402e809804801d7f03c016c07e03800dbc01980b6038013006d9c0c805b0138090036c805d02d809003a01b7e033015c07c02600bbe01980ae03c013005de00cc05701c009802efc06402b80f80480177c032015c07802400bb801900ae030012005d9c0c8057013809002e,0xb370b170af60ad60ab50a940a730a520a320a1209f109dd09ca09b609a30990096f094f093c09290916090308e408d108bf08ad089b087b085b083c081b07fb07da07b907a607930781076f075d071406cb0682063905f005b4056b052204d90490044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000) else (0x7a82cecc12b720b3bb05b82cf941520a5a905282175413a0959d04a82166412a0859d04c82563c11a08b97047821e5c112087c50468217141120858b043c58217e81d40cbe40ea065fa07903aef03580afd81bc0d7ec0da06bde06d035ef033809fb81bc0cfdc0d2067de069033e50228097a819408bb40ca045ea06d032e903280974819408bd40d2065da069032f3011eb011f3035e7011f3033f3032eb032e7032fb02d806ed812c0377c0b601bba05b025d7023805ec815c08f7c0b2057ba05500af502e8156e815408b640aa045e6013b6013ae013aa013fa03d00efd01e80b7d0168076080f403b0407a02d,0x773075e07490734071206f006ce06ac068a066806460624060205e005be059c0587057205510530050f04ee04cd04ac048b046a04490428040703e603c503a4038303620341032002ff02eb02d702c302af029b02870273025f023e021d01fc01db01ba0199017801570136011500f400e000cc00b800a400830062004200210000))) else (if page < 13 then (if page < 12 then (0x31a17e6fd174efc1746d315feaa02181080060027303581900c70434e80f403e01e00ec05401aee05f02c015e0a60474001820be05e02dc140040e2839419bc50728326000f107603a01a00afa0030010004101f00c00411e02780f804001f00d005bd41d00b0054829ae008003881b00c204f01800bf8a0cd064fa03041760b70520252f00f807602000f807402c0140065c00f207103701a00c205001858010006102f01700a00208003841820be05e02e013e040b905b81000500189701b807c03001780a804d7e04001fc0f407602f00fae008003881b00d00500187083781b80d806803078a04d024fe83d41abf20f506afe83e41ebf60eb055f783ac157f60ef075f683ac197ee0e7053f4839c14fee0e9073f783a41cfca0c5052fa839418bda0e5062f4839418bce0e5fb06d826fdc1ae097f706b831f7c1ae097d906b825f901a80cc0640314109fa0c105ee082f413b820bd056fe82f41777a0bb04ee082f4177f20c105ce082e4133820b9054dc82dc153820b905bfa02f01700b20520253d414b4a095,0xc460c2e0c160bfe0be60ba70b6b0b140acb0a740a510a2e09e4098d093608fa08960873082a07bb07570700069c0660060905b2055b051204ef04cd04ab0489046704450423040103df03bd039b037903570335031302f102dc02ba029802760254023201e901c701a501830161013f011d00fb00d900b700950073002a00150000) else (0x16f03901a80cc0640115b40e406a03301900455d03901a80cc0640115640e406a03301900457703901680ac0540095b40e405a02b01500255f03901680ac0540095640e405a02b01500254b03901680ac05400946c0e405a02b01500250903901680ac05400957c04401200500180090f011004801400600242404401200500180097903a00f00700320120052fa07401e00e006402400a4ec0e803c01c00c80480149b81d007803801900900292d03a00f00700320120052c207401e00e006402400a4a40e803c01c00c8048014b881d007803801900900297f03a00f007003201200523e07401e00e006402400a4640e803c01c00c8048014a081d007803801900900291d03a00f007003201200531b17e416c036c6c5f905700bafd174415802cbf45d105400a32f18d4180040cbc63505d00eae916a413c01ee046ed0700183581a1c19c04eb5057f04c0063a01c541d40e6035019b8b1bb41c8064db46b106a0153581a1c19804ceac74107801c3a01c5c1d406ad1065d0640123b483f01f007c03c76b07c01e38a0ce02071419c0c0e28138081c5060013b880bae200eb880b6e200dbb583f80fddac1f807ce286edd60689d5c687d1065fd0c65dcbc637cb8635c6c5fb,0xe350deb0da10d570d0d0cc30c790c2f0be50b9b0b510b070abd0a730a2909d2097b092408cd0876081f07c80771071a06c3066c061505be058c055a052804f604c404920460042e03fc03ca037e034c031a02e802b602840252021301ee01cb01a801850162014c01360120010a00e500c000a80090007800600048003000180000)) else (if page < 14 then (0x2000f107083701b00a0048c7007601f00e8064019d58e0607d036819805bd00e077804001e40e807103380ded007803801a40cc0640244b009a03c01800b4054024e282dc06fd00dda071037819005f6c09001b0042000c105f02c013a099aa802f00f803c0090007e83e81e80cd06282f2c415209e02000b803c013e202cf8a0bb01dde010007d03c81d80d0038cc06402e813003a00c7141980c805702a005c0288003c41dc0e506282c3c41d00b705782a4149c50328137880fa055029413e09ae2010407fd00dda06a0330193811ac7901980c80628257c41c80d4068833c18a084b4c09800c7141f00cc06402600f0018e283f01f00cc06401f00f1ac09e04c025c10d820bd050813bb817c0b005782a811ddc0be05782a814c08ecc04e024011a08a0425540050018009dc0de067833418c08e0275e01d80dc03e01d00c8033401900b005402801300910460213b5840418207c03c7101820bfa0030010004101f00ec070030f007403001700ae05602a414c0a40187e83541780b80590290133d58e06071037819005f7004001c40dc06802680c2f808003e81d00d805c01e5f810007f03d01c40ce03e01bf5638181a80cc0649601c40ca03c01800b405536037819c07c03801b80c802dd58e06071037819009f2e03700f806002f011fe03e01ec0d40660320168045e80d803e01d80c005a02a012006afc08003f81cc0dc03e9601c40ca03b01780b7ab1c0c1c8071036819805bbb0d5fe20c105f02f01700a00204001fc0f407603700f807803b015006bd01b807c03c01d80c005e02a013006aee07203501980c8022,0x1276121f11d511891171111a10c3106c10490ffd0fce0f840f450eee0e980e820e5f0e080dbf0d680d1e0cd50cb20c680c450c060bee0bb20b5c0b370ae00a890a4d0a1e09d5098c0943091108bb086607f607b70794073006b3065d061105ba056304ff04c00469040503b9036f030d029e0254020a01b10199014300c6004a0000) else (0x5f810007f03b01b80bc03ebf02000fe07a037017807d1e02f00f803e01a00b003a3c05e010007c0340160074780bc03e010007c02c00e8f017807c02000f806801d7003881b80d806802800c2e008003881b80d80680185c010007103701a00a0030b802000e206e03601400612e03700f806002f015003a20050018008002200e0044400a0030010004401c00c8c016007002000c80580291801c008003201600a0022b006002c81580a804800c47007802000e806802800c88014006002000880300110007e83e81e80ec05dc001f20f607a03241710007e83d01b80cd056fa03701b00d50620253701780a004e8250119780a004e826812808c8083f81f00f00700302000fd07a03b01b80bce0060028413c0980487802c415c0ac0540243a01700a90530290111d00b805802a414c088e805c02c01520a40446502a813408e046022fc01800b105602a0121e00c005882b8158090c005882b81580a80484001f20f607a03a01710007c83d81e80d805c7c83d81e80e806c02e3e81bc0dc06d8328135fe0fa07b03b81bc0befd07d03d01d80dc05e5280d405a027012c0152803400c00520260045e010007903b01a00b1f80e006e83681a80ccde05f027c1340960477702c015e0aa053023bc41dc0ec07403401612c03600c005a02a0066c02e014009904b0223201300900448218109b00b805002641280888003fc1ec0ee06f02fa000ff07d03b81bc0be8003fc1f40f606f02fb7817c0a004f825811df00e907303901900a8f007003441980c80487602f015a0aa05202333015809c04802341090007e83e81d80dccbc6350a0030010003e01e00e0061c506482178a0f00700354120051,0x134312ec1295123e11e71190113910e2108b10340fdd0f860f2f0ed80e810e2a0dd30d7c0d250cdb0c910c470bfe0bb50b6c0b220ad80a8f0a4609fd09b4096b092208d90890084707fd07b3076a072106d8068f064505fb05b10568051f04d6048d044303fa03b10368031e02d4028a024101f801af0166011d00e0006d004a0000))))) else (if page < 23 then (if page < 19 then (if page < 17 then (if page < 16 then (0xf907083781b80d00507402e01600a9052021ff41e80f107083341777c03f81f40f205c01df0833417809d04c8233880ff07d03e41dc0ded806282e0140099042f101f20c905802a4133dc0be05782a815208e8003fc1fa0f406682ee300580208074032008de06082dc13e0990474001820bb04f82640811a02d00e803c01b0055d80f0077033015806d7603f01e00ee06602b4980cc02e014009c00dfa0f90740360183d40ae05602ac115c80ac0540294109f00f7073035816da809c04c0254109c4067813e000fe07a037017808203e01e00e0060020ba04001e808203e01d80c004001a00ac7417408003d010407c03b01800800351e03f813c07c02000f8068023c80b4056011007402a00a0035d01e809e03b01b807c03a01996010405a02a01200740231802480e004001900b0052f008003c81d80e206501c5c010007103601a009e030b002000c205c02b81400411c02e00f004001d00a002e5807103600ec05e02d0125f00fa07a03a01c40c202d8003f41e80ec07082ec13bfe0cf05f027c1340960475780fc05f02d015809c01e87013805c01e007802800d6c03e01c00da06a03200b2dc07e03781a80cc04e0175780fc06002f81680ac04eac01e00c005902b01500915803c01640ac0540240062fc08003f81e80ec06e01f5700c005d02d015009801cae01f00ba05a02a01300396c03e01c00da06a03201325c06e01f00c005e02600742009002800c002400c004b002000c205e02c01400416004001840b805802800825006801c00c00520260124b00d803c01800b40540249600f006002d01500900192803400e006002901200225003801800a404c0240044b00d803c01800b404800cbc01e40ec07403401600717804001e40ec07403400e29806c02e014009a04a0064400a00300088038018008,0x14c4147b143213e9139f1356130c12c31279123011e6119c1153110910bf1075102b0fe10fa50f690f2d0ef10eb50e920e080d8b0d0d0ca90c470be40b8d0b360adf0a880a3109da0983092c08d5087f082807d1077a072306cc0675061e05c70570051904c2046b041403bd0366030f02b80261020a01b3015c010500ae00570000) else (0x8c016007002000c804f9f1bb6300380100064026008f007203001680b205602a01200250007c83d81c20d505c554027804401e0048e018409a03c010007402800c8003081780a004d01e008003a01400676a35781a80cc0648003081780b005001c008003201600a4600b004901c0080032014008f56381955025c06e03200f806002f016803800955005e01100780135783800c005a02b01522004f02480c0040019008803ac013c06002901000640280110067a03701b00d506682164e06a033019004400a0030013e41aa0cd0648277b51abc047c08d5e013e046af039f6a381d0018007f02080f00700300104a00ce04901b80c00520119401a00920300148098023da80e406a03301900b405602a4a00ca04901c00c0052011d6205a02b01522004f018008002200c0045f010007f03e81b00b803bf006002000e80680280110070030011c4080030413a099bf02000fe07302f00fa5007103280e00600290046ae0e2819758835c0b4054c680c005702b00d804101d80e0048020d620d403f817c0a804fd5e0e006a017c0a804f00fe3605b02b806c02ed120ce02768906601335703300997e015802cbf00a80146ae067013b6d83680b5970180040cb80ba01d63405b00db1a02b805da181900488003f41e80db05d8277811abc0b405602a47007802000e806803200cd600ce057013805d1e01f00dc03e01a00c804401dc50668217880c1020ca00e206701b80c00520249401c40ca03801800a404d7804001e40ec07402480e2000f1072833c18a0b0,0x11a4115a114210f81089103f10000f9c0f1f0ee00e630dff0d650d260cda0c760c070bbe0b5a0b1e0af90ad40aaf0a970a3309dc0985091f08c80896083f07e8076d073006e6068f066a063805b8056c051304d404af048a04650440041b03f603d103ac03870362033d031802ce028f023801f901950172014f00f800a1004a0000)) else (if page < 18 then (0xec06801f00dc0640300148098048016f206e03380f806e03201800bc054016f403e01d80c005a02a010007403400ca003c018008003a01a00a004401c00ce806c034019408803c01c00c804801496047006002d015008003a01a008f102e014009a04a016808003a01ae205f826c08003f81e80ce04100b40010407c0380168074034014008c780ae04f01f008003e0190074780bc03e01d808003e01d0077d03c81c40dc05002480c00330006102c013407801d00a0047e81d00e206102f01340780208003841bc0d806683141412c03e81ac07603001680925807103580ec06002d0125f010007d03c81ac07602dbc02000fe07903a01a006fc507c839c1ac0be05c02dc16409e04c6e02800f806002f013008002200e00444009e04901800bc040019008c001c20c105e02e01600af04ffc83d01ce0c905b82668206903280f007003200a74037681fc0de064017f100fe06701c00c005e02a00b7a03881ac07c03b01800b404801ae204d80fe06701f00e0052016fd07a03ac1b80cd05deb107801c2e008003881b80ce06102480c35881fc0be05400ff57358eb1011eb1009f1026c12e03380e006002f015005a800e006002000c80580280110070022f807d03d01d00d806101e7100fe07d0107c832416e0af05482901118d015c0a801b809fab1c0c3880f807801fc0fbb68d5e0e106c82640ac054e803c01c00c806002d015009002800cc680c105880b8059ac41c0060e2046406002d012008003a0190065540148044014009b802000e206e03381240600118003e81c40dc04d018008003a011b802000fe071036013c060011b802000fa0710328140092030eac70303f81c40de064aa8110027812406002000e8047a01bb40fa06d03300b7880f906b82f814c099db06682ec13a0940467101f20c905782a4133ac0cba1c50260123880f906482a413a099b802000fa0710370134060011aa80139601b009a03c01800b4048011,0x163815bc154014c4144813cc135b12ec127b120b11a7114310e1107e101c0fc50f6e0f170ec00e690deb0d6f0d0b0ca70c5e0c070bbb0b570ae80a840a3b0a1609b20973095b0943092b08ba083e07e707b70761072206c9067005f405b50590051f04e0047c040c03a8034402f80292024601fc01b30169012a00e0007c00640000) else (0xaa807d038813406001d00c80474303e41600a90530064022009be04b010007d03580ec06002de202000fe07a03380c005e02d9701b809e03e01b80bc052011e201fc0e206701800a40480168003c81c409203001480800332f01800b405402000e80680193b01800b405402000e8068019f00f007503501980c80540117d03a01c40dc06102680f0061d00d805b82a414009904400de5007102480e0052024008dc0100071033814005e0299601b006002d01200740232801b80bc05a02900c80465806c02680f005a029008f1426c07602080ec06e016e2047808201f00d006401d7804001fc0f207402c00def007903a01c40c204901c4780c204f01f007c02c0118c016006e02000f80640294103e819407003201680523c05e02080dc03e0190074780fe04f017808003e01abc01f40f207102c0124071e80bc05902a4132085d5e0e003f817c0a801f9601f40ca03001680aa5007903280c00520268c016008201d00c805a5006801b80bc05a0298c016006e01f00e80663807d02a808003a01af906482a414c0a40444700b804100e80680335f03e01e00ea06402a7c83941520a60446682ec13e09d04cf3f07f03f00fc07cfd07283341920a9e7e0fe07801f80e174813809000e00432416e09f04e8266e9027812001e0085d204c0240030010ba409e04c00780315541c00980300062e9027813801e00e5d204e0260038018e106d82ec13a099aaa0fc05701f005d5541fc0ae03f00baaa833018004c02073f07e03c00f8070aaa0cc057013005dc407e8384182099e203c41c20c104ff102000e1060827781808f0010006e02080f807803801800bc05400ee206e03601a00a003c01800b4054024e806801e00e00640300148098048014,0x13e4137e131812b4125011ec1188112510c1105d0ffb0f990f360edf0e880e310dda0d830d2c0cd50c7e0c270bd00b790b220acb0a740a1d09d40988093e08f408aa0860081607cc0783073906ef06b30677063805fc05bd057e0542050304c404850446040703c8038c034d030e02cf02900251021401d7019a018200f8007c0000))) else (if page < 21 then (if page < 20 then (0x3fc1fa0c105b82800811e02f00f804001f009c001840bc04901c0064028011fa079030812405a029008fd027813406002d010007402200ebe02000fa074036013403b0007d03d01e40ec06c03400f00711e01f008003e01300750018004101f00f006e0300107102000c10507141980c804c0240030010e283541780ac050027412809004263406082fc06c02ed6065d0e2819758197438a05102780475707141cbac0cba1c5002e5f0e28397e817c0bb05502680757e41fc0b6057010407fac0cba1c5042e362fc82d815c04101fdd02d815c04101fe3605b02b808203f00fe3605b02b808203f01de002000fe076037017808203e01e00e0041c0c2fc17c0bc03900fe07d03c81c80c805e02a010407c0220094700b802000e8068019ac0cba1c502ac600b003801000640280078003f41f40ec0708337b584001f40ec05d81e40ebc407f83841820a0f80700364190098cb80ba05702b0057ac425c07b03b81b80c803e01800bc01d6e08003c819407803701900c0052014a081b40ca03c01c00c8029ac038a085032eb032e87141ab780b004101f007c03a01900b003a000e106082f817009d02055402780bc01e0049601b007803001680a40197004001c40ca05002280c31a02d815c04101fca00ca04501c00c0052026e806af0bf02000fe07d03701900bc05401f7f02e815c09e02080ffa01cc0b805b02c015c0a90527102680f005a0290100064023d58e060e607201980c97009402000e206c03280e0052011006c001c40dc06c02800f006002d0120032dc10007f03580f007603701800bc0350007903b01d00d003e01b80c804c016fa05002680c004001d00a004401d7c09602000fa06102680c005a011eac7030e2050410007d03300c005b2903580f807803001780b404c0248003e81e80e806c01f00ec05401a8003e81e80e8071037014005a0118002080ec07002f016809004000c88013c092030014808003e011,0x162215d9158f152c14d71468141113a1135712f312c3126c11fb11bc118a113e111910e710c21079102d0ffb0faf0f730f270edb0e510d830d390d070cb00c660c0d0bd00b940b550ad50a580a0109cf099d092e08d70898084107ea07ab075406c7067e061b05b9056d04ef047203f5037803090298022501b4014400d400640000) else (0x10007103701a00a003801800a404c0248003f81e40e806e034017807c037e060f003871409a005f107282e01600a90447101e20c105070303901a80cc06488014009a030016808002200ee406282b01500a5ed60fe07e0204083fa0e106082f81700a002071007e01faa804500e804401a0068c012406e02000f8064029fa0f9075837019a0c18e015408a03b010007c03bd00c105b82bc1520a48003fc1f40ee06f02de5806c01e00b4054024008c780bc037017808003e0190077d03c81c40c204901c008003bfe0e106c034019e0c105071017e0aff605f02dc14c09601b6b032e87141cbc406f027c1340960477141e00e5038013009140060018408203e01d80e006197017e09f01d00bbf81f20f50600046e008003881940a0030012f1017e09fe203fc17f550108058028013c08a037018008003201100560013c08203e01e00e006002000f804f5813c09804b822680079030810407c03c01800831a02d813c04101fe34057027808203faaa0f006601c0099740120010ba40c10508078038018aaa0fe04f01f803d5541c009e030007aaa838018006002a0102aa838015006001455506002a0080028aaa09e04e00780397401300188003e41d40e807202f816e0af01b5d004f007ae8027003955418009e020007bf81f80f90600046e8169c045748b52022ba45a704f008803da1cbf40ce05602400fe07d02f011408203b01c00bc041a1c19c07f03e817808a04101d80e006002f0105d004e02600420118003e81e40ae03701000640293a05d00f807803b015004e30079030808003201600463405b02b80fe03f,0x126911ec117c1157113410eb10bb107c10180fdc0f9d0f470f240ed80e810e380de10d980d4e0cf70c930c310bdb0bb80b6f0b3d0af30aa90a450a0609ca09730950092d0893081607da0776073706f806b906940648060905ca057e053f050004c1049c042b040603e103a203660341031c02dd0229018f015000ed0096003f0000)) else (if page < 22 then (0x174013c0980480086e80270120041010c001820bc05c02bc140040ba00980480104043fe0fd07c83341820be020fe83e81ca0dc06682f32f8714083c507c839c17c0b805b82c814d0007d03a01b009a02000e80500235541f80a803e00a3f01f20f00608104060020aaa0fc07001f00c15541f809e03e007ae8030414201c00c5d0060828403c01cba00c105080780315541900980240062aa832013c04800f57827c11e084aaa0c004c01000319e09f0478212000ff072035019e0be05be482a4114089afc5550096782bc11e084af048823c109a00cd05802a4140091047450218109bc0db05b828013e08e045e5f06081075885f810007f03e81b80c805e02a00fbfc1f40f9077037817d600a003801800800320140088038011f40f2071030817809a02000edc010007103701b00a00298003fc1f40f806f035817c0b680030417c0bc05782a408140060018408203e01e00e0061f40ee07603ac19e0cd05574037681c40d4069014dfa2e882b0150025e204d80d206701f00e002d74813c09c04c007802bfe0f9060813ba01900b8058029013009004482132e871419c0cc064013b6c1780a004e8250119c5067033019009c02700738a0f0067033019007002765c31a04b01740ae05601b008203c012634097030417609a04b00f807403601800bc01dc507f033814207e0277e83e41760b805902901297e04001fc0f407902780f806fbc0b7050027c13408ee283381620a19601c409a03c01680a4023dc0c105802bc15409f0477101820ae05602a01400908003881b00d005001e00c005a024006554088014006002000b8044010004cbc0b1054824008002e00855507e03000f8040fd07c83d81d00c1,0x1375133612f712a01261120b11c2119d113910c9108a10340ff50fb60f770f380ef90eba0e7b0e4c0e0d0dde0d870d580d330d040cd50c7f0c5d0c070be20b620b190a9d0a3b09e40980092908c5086f082307e4078d0741071206a20656060d05b6055f04df044503fb03a5034102f802c80271021b01c4014700d4007b003c0000) else (0x18409e03e018007c02c0110047d028013406001d00c8044011c40bc01e40e205802080f8053c80c005a02a010007403400cea03001680a804001d00d0032f008003c81d80e806100cdc00f207103701400820298003fc1fa0e406a033c17de20cf06082f815e0aa0424400c204d01800740220079d01fc0d603c01d80bc0357003e81e40e204f01680a62005002080b403a0110074b00fa04d01800b4048011ba00d5062830417609f00e4400a0041014806402200cdb06082f81760b205501065807d03880f005a02a014dc00f20710360184052011f9070837819a0c50608267381980c805d0138075abc1c007902d0164033d80bb05802bc15a0a4fd07c83ac1c20cd05e5d02d813c04101f80df8814002080f0060020be01f40f206102680b75418a0bb050027c13babc1f8071036819805bec0e7067832415e0a9f005f82c41580a804871028202f01680a4023c409701c40ce02f016f1005e02d00f8074023c403f81f40e202f016f3f07f03e00fc078aaa0f807801e00e1d00c105682a4111c407b02bc152096e203f41b60aa04fd5507803000e0040aaa0f007001c00c155415009e014007a020f907880472f810407f0007083781b00d004ef5638182000fa07a035019806002d0120033c417c0af055029811d0007d03a01c40c202d01000740340119701fc09e03e01800bc05400e8003c81d80c205e0280080032016ed61c407f03f0041c401f80bf58197438a0710308146fc02b0150090018c001840bc05c028008003a01a0067101fe0e1060827fc41700a90530290111c40bc04601000790340184040019b802000e206c0340184060011e203e81780af04e822e000f206803081780a002000c805ae80278120061010c001e20c105e02a4140040,0x141513b3135112ed128c122a11d3117c112510cf107810210fca0f730f1c0ec30e6c0e160dbf0d680d120cc90c7d0c340beb0ba20b580b0e0ac50a790a3009e7099d0953090908bf08800841080507c8078b074c070d06ce069e0679062f05a2055904dc0478040803c903a6035a031b02ab026e022501b401500106009600570000)))) else (if page < 27 then (if page < 25 then (if page < 24 then (0x17403880e1060828407002d00f8044011dac3880f103e01e2aa87101ca0c005c02500f80400145001f00c004001f00d005802200e0045d204e026012001500865d0e2839419c04ecba1c5067013800b780b003e01c008003e01a00c80580297004001c40ca04f02280c2000ff07703901bc0d4067831c17ddac2000ee07203781a80be03f01e2000ff077039c1c80d706a033c15c04101fe781f40e205802781240600290100074033d00b00548298111f20f607a03a01b00a9fc07c03c01c00c805701c008a02e00e8066e8046013809801c008002c008ed4741357e5d0e283800d40660306a033c1760b7050027c109c40a003001000410187142000f807083501a00cd06082741317402000c105782a413e01cf107603a01c20cd06082c2aa02000fa07903881b80a004f026811405201100455409701b808203e01800bc03601700880133c0c205c02c013c0600290100064028011aa806e03400f807002f01680a401c0080024001c40d804902280e005a02000e80640235006802c0140060029010006402200e8003c81a00c205e02800a4040019008f0232e87142c008003e81840bc05001075638184b80e206401d80dc06002f00765c05d02b815809e04e02400f40410184f024811406002d014808003a019008de02300b704001e40b00370128080033b80a003e01d80bc05a02000e804401d0007903b01c40ca03c01c00c005a02ad003801800b40540290130074023c507083341600ad0540280130091fe07e83e81f00f4070033418009d8003c81d00e206e02c0140052011d005001800a404801f00c804401d600a004902080c005a01d00c8047f81d80e206e036018409e03e0184001c40d004d01e00c005a029008d54088014009202f0148080022004e205f823c07f038817804e02000fc001f20e8073839017c0b705480db4014006002901200800320110075e025008003c81d80e2030014809a300f907b03a0170075010006402d2808c00c0052026010006402c0118003c81c40ca05001e00c005a02aee06f02f81600af050027c109c506e83341600a805002601231e03f813c07602000f80740235008003c81240600290100066800c005a01d00d006402200efa079026810405a02000e8053e01e008003e01d00980380190007f83f41dc0e406f035017d7e41e80c1052025008203f017ff03e41c20cf062830413c099,0x1b1d1a9d1a5e19eb196f192318e418a5182917d2176116ee166315d9159d155414ca1464143f13f3139d135312d5127c1226117f10f210680fdb0f510ed40e570dd70d570cd70c5b0bdd0b610ae40a750a040994092408b5084607d7076706f40683061205a3053204c1045003e0037d031902b5025201f0018e012d00c900630000) else (0x5d206a8254038018e203e81e80b805782a814809d04b8213880b005782a63c03e01d808003e01d00b003bb587101f80f803b01a0082011d5c0ce04f004401fc403e81e40ec06802080465c06e02780dc06002f01500478810007f83f41f40ee0668277880cd064828013a0998003fc1fa0e506e02ef8181f40f606603200ef8812e07f83f41de0cf06001c0081d00dda1c409701e40ee06e03200c005fc409701b806002f016809bfc1fa0f407603701780bbcbc63605d02b813c04101fe3606f035016c0ae050023810804101feb12aa04b80dc06402780f806e03001780125c06e02780f806002f0150047fc1bc0bb04f826812c08eff077833c063fe0fd07a03b01820bbde06782f816e09f04d02281097401a80cf05f028010801e00e4400a0030016808003a0110044001f20f607403637683e01e00e00408106020f907803040820300107f83501820a004f826811dec0de06c035018c0be05d827c12c08e8003c81840a004d01e008003a01900a00338a0f005b02400a204f01b7141e00e006602400a204fba012e08800f806002f010006402401100700300159781740ae04f010407e01fcba1c5078014409e011e0465d0e281680ad9701740ae04f027013009001e00c004000c0045fa05602400e2041018ff03c015809003f0104063daceac7410e202040fe061aa811c02d811407802000e80640280110037141c80bb05802bc10807f01f80de5806c03581340760300168046e904001c20c105f02e01600a100f00739418a0bc05802b41194104001d00e206c03401940a0030e202000fe079038818406002900c8046000e206e02801340780300168090023c40a00104060020ed46ed07801c3819740aaa1c403e81e40c203e00f806402374025811804c01b007803701800b405402000880280110007f03d01c40dc06c02f014007c030fd06682f013a09a04c8232000fd07d035418a0bce506282f01700b204a5d007f835019e0c104e821003c01cd601c5072833809dd80e505e02e81600ae056dd2060828409e02f011007802400f0024001fe0fd078039019e0c505f02f0158045c6c0f106082c405c028,0x186f183017b21782171e16b81679162215be155a151014c6147a14091389133212dc128312031176111210bc108d10440fe10f7b0f170eda0e8e0e370de10d640cda0c830c2c0b850b2c0ae00aa10a0709bb0965090c087f080e07aa072a06e1067005f2057505380506047903c5034802f202a8025f01ec01ad015700d7004c0000)) else (if page < 26 then (0x3a81c80b7054829ffc1f20e406a033c1820bee8210106081f80e4070e203fc1be0d405c0298137e20ef072033fab81cbb51d040e5fe0f10778393fc1be0d4067ff837c1a809fff077839019ffa0e106e835be41c20da06cf783a41c80abef072033c15fbe0d4067827f681ac0d4ea07303938813a03681ac07c01abc02000fa079037819c070037e204001c20c104cf100e2031008dd00e203fc18209d00f00738814104001c40ca06101c00c0028011dda0fc0780380102061020f101fe0eb05e02bc135f20ea07482a78814107c83d81e80300148080032011e200cfb41cff880ff07e83d81c3c20cd05802bc132091fd07d03d01d80e105e7030e2047c10007f03c81c40bddac1d80c1030812406002d00e8064023e20ec07403841820918003fc1f40ee06a033c17dc407f833c14009f042555070030416207003000bb76004f2e07102800c004000c2e807101fe0c1050027403d2803c81c4070030014808fb5871018207e03c6af07001f40ba05602a0076e807102800c002080c32f07102800c005400c00517403880c00208086000ff07d03841ae0be05bc400a004d01800b4040011003f101e20af054dc010007f03881940a002f008f101fe0fd070837813bc401ef101fe0fa06f02c415e0ab04f826b700f806e03001780a803e01a00c80478810007e83e41ee0c104edd2060828412001e00e0043f81e80f206101f00dc04001f00d005be01b80c005e02a014808003e01a00b0047e01800bc054026010007c034016008c001fc0f407603080f804001f00d005b8808003f81b80c203001780a803e011bf01fc0f407903080f806e01f,0x12ae1272121c11d01179114a1132110d10de10af1080105110220ff30fc40f950f660f440f220ed80e740e370e070dae0d300cd70c8d0c5e0be00bca0bb20b750b2c0ae30a7d09fd09b4095d091308ba08a2085607fd07a60767070e06c20669062a05d3056f053f04db0491047b040a038e033702de026201da015f00e200640000) else (0x3fc1f20f107203841a80cd0608107880ff07c8306fc04a01dc0c105f02bc15408e04201a00ca0418003c41dc0d406803141820a90427d83c41d80e407083401820b0f907883b81c80d00668304161fa0f9070837c1a80c1f9070834019a0c104cc001e20ee06a034018a0b00548213c417c0b705782a8153c407c83c4180011d6065d0e283b81bc0d0067823809dc408083f81e00e003e8083b587102020c103c0083880e105c0274133c404f8274133c4070827c133800be05b828013e099e405b82bc1560a70427101f20e10600047880e104e8267b81c80de06a034019e0c9047013bb81c80be05d82c015e08e0427141dc0cd05f02dc1600af0477703901820be05782a411c084e4067830417c0af0548213fc1f20e406f03501820b701b7c83841a80d0066830413fa80cf05f02dc14009f0427c838419a0c1058028013c09d04881839019e0be05d82c015e084e4067830417c0af0568213880f9075039017c0a904b7f83e41c80de06a030415ff20e106f03341820910307101fe0f907303901bc0cfe406782f815e0aa0530213880fd07c83875819a0bb0500274119c20dd06b0337701ac0bb0500274119be0dc06b02f014009d0467101fc0f903e8083e41b40d405b8280132094e203fc1f20f1f906d0364133c406682bc14009f04efc82ec16e09f04e82675781c80d4066032008801400600278839017c0af0548238109f20f107503a6e816c0b38003c41d00d40678314160084ff070837c1a90007c83841bc0d00668282000f907883b81c80d006682c38a0f107083701b00d40680282000f1072034019a0c10568233fc1de0e4057f883bc1c80afe406b03501900c505e028013e09d04a6a033c17c0a004f8274109a80cf06082f813e09d04270837c1a80cf,0x143613c6139612fc128b122811c5117c113310c21079103c0fc90f720f260ee90eb90e890e400df70dba0d8a0d1a0cb70c530bf00b9a0b370ae10a8b0a0e09b80962090b08b5085f080807b207820739070a06c1066b062e05d805a80579052f04e60473041d03ee03cc0368033902e2027e021a01b60187015800db0085002f0000))) else (if page < 29 then (if page < 28 then (0x76b0e205801fa0ec06082000f80780308140041d58e0617007f83f41bc0c105f02ec1000790388140070030ba05550bc80f806002f010007c023ac4ba05558f00f805e02000f804c02374038817901800b404001d00d004400d9e0c906082f816e0a9050027c1338d8ba21c406080b80517403880c104a0078039dac3881010708304041da8d5e5d02aadd00e203f01c00c105882a011801c00c5550e203f018207c0260120038018be01f40f407903080f003b7403880e104800840237401820b704a022003c018d5e5d02aa87101820810388186e807101fa0c10578070031da8aaa06a033019004400a0030013880fd06082bc13a099aaa1c409603f41e00c104c81c00d60300168090023c406082bc13e09ded61c404081c40c3c4064830415e09f04cf101fe0e106082678813607801c00de06a03200f8070013e204001f20c103ee1026810406002000e805002200ec105d02dc1600af0560238114087c102080878a0e406082ec1600af056823b7c1b60bc050027412997438a0fe06701bc05fa80cf06082ec14009f0427103701ac07c03c01b80bc05a029d601c5067033019004e8003fc1dc0de06a02f8136097e407083501a20c50488213a01bb4aa812e037019007c03b01800bc01c004f107083781a80c9060828013b6a012004f017804801e004fd07d03d01c20dc06082f3781a80be050027c13208e0427141a80c105d82dc14009d04c80eae80278120041010f1028008002080c3041740b705802bc1580a6047022b401820bb05b82c014009104380dbc41c80be05b82c015e08e04271427403e01e00ec06402a00d74038b955029c12e06701fc0bc05002780f806002f0070012000ff072035019e0c105bf102200f9060029013004001680800300119601c409a03c01800b4048011ba01c407e03300fe07c038818405a029010007c02374038809003080878810007f83f419e0cd05f5f80e203c40ca025e283f81e00ce06402700de01ce203fc1fa0f9e203fc1fa0f18003f41f20df06a02f0171bc0d405f02ec14009f04702135019e0be05d828013e084,0x17df17451684161115ec1595151514a51459140d13c1138f130f129c124511f911a0113a10e1106e10240f7d0f400f010eb70e7a0dfc0dbf0d500ce00cbe0c5a0c110bc50b6f0b000ab40a5009fa096008fd08a4084e07eb077a073b06fe068e061e05bb05570496043f03b4035002a9026a021301d401700140011000b900560000) else (0x5d00e203fc18209d00f6ed0e203e01c0081020ee02ec13a09a04c82337019a0bc05d827412808b8003f41f40d505e0277f01f20c105f02f014009102080c2aa87141aa0ce02764030413c04802080b005001ed5e0f007002040fe054009eb032e871419e0c105f02bc1531c01e008003a0130067141e00e006603200e0060e506282e01600a90444600aa04501c0080032016e284001fe0f007003781ae0cf066032017c0af042013b1b17442500b605702b015006801840017008203e01c00c004001d00a00338a0810277e83e41c20de0680282000f9072835c18a0c1ed60fc07c0204083bb41fc0f007002040830007e83e41c20d905df6b07f03e01020418003f41f20ef072033418a0c1ba011901f00f006002f010007c03a01900880338a10007e83c41c20ce0668306000c205e02680c003a0110076d830414009d04a02332f03f81740b604f010407fc5057824409ddc0be05d82dc1600af04702132e02e813c04101ffa03b81c80c506082c015e0a104a02381080419601bc0d603c01800b40498d038a0e405802bc11c08402700e78a04e018ea033c1820af04f8274109f20f1072032018a0c105802a4122084f1072035019a0c506082c015c0ad04f0244108041c105702400820318003c41dc0e1066830415b7e81580a80480104063c80e106a034419e0c50424001fe0fc07c03901a80cf06082c015e084bf00c104801040637e8ba20ac05401040637441820ae02080c78a0ff07e83781820bbff07d03d81e20de05f70206701fc0c205f02a7101fe0f907282f015e0a904ff030e205c410007d03880bc05bc408e82000fe061015808003e01dba01c406081f40f2071035818403fd00dda5d00e2030414009d04801f40f2070030807c029c40bc01f40f2064030808003e01900b0050023c406082800e001e00e5d00e2038403c01ce2030414007003000800237403880e104c80bc05a011e205e41837402f812c06082000fa07903880f006002d0150060023d58e0617004001c40cc06402800c005e02d,0x173316e7169b165215fc15b21542150314a0144713e11397134012f712a011ee117b10fe10db1092104810090fbd0f730f340ed00e360dd20d6f0d260ccd0c9d0c3a0bfb0b640b0d0a9a0a770a2109a4090008c4086d082107cb0740070106b50676062c05e30597053304cd045c03e90335029d0253021401bd01640141008d0000)) else (if page < 30 then (0x6b032e87141fc0ce02f807efd174418204101600a32e037c1a80c105e0274074036a0020008203e01e00c0040019bf00c102080b0051c406082c2e80710250118060828405a029010006402c0110027101820b000f5e017608003f81e40c205e01f00ec06e02000f8067b59abc38812d08083040fa07203881840b402000f806b811abc1c005f02a007e000ff07703901bc0be05d82df5783f80be054027807f5019e0be050027c134084bf21c5080035019c0be05e02e015c06f02080fc05f980c5056024011a08a880114060020008803800bda8d5e14e06701b80c805e02a014009e0490074001f20f107203841bc0d40628280109c80cf06082dc1600af04271428011e02080f8078038010007c02774019e0c506082ec14009f047007230037010007c0320140045d00e203e41c20c0ed61c40bc03e01e208003f01bc0ce038c6c5d10e202c005c028f807803a81a80d206602d01580a90007f03b01c40dc06c02f014007c030ed60f606f030417c0bb03f01f2000e206b03400f80760300168090035da8ba05550e204a010007103080c005a029010007c03a011ed41c40330190070030016809004001d00d004c019c409400c005a0290100074032011bf01c40bc04a012008003c81c4052019c681c406080b8051da8aaa0c10508078031748afe0c1050808803c018e04555060828404401e00c71023208003e81e40c2038010007402955438813a07001fc0e406a03301900c005602a00778185c010007f03c81c80e206a0320140061c409600bc05a02400e8046e9030414209000f0060021550047740afc12906082840e206101e00e006002d014808003e0110055d02bf04601820a101c00b40400110078034014006c681c409782b8158030016808003a019008f690e203e41d00e006082a414807e03e71025e0c105481e40e206b03080c005e02df9078830417c0bc05c02a40817c09601f40e206b03080ec06002ded610106081f80f9c409d01fc0d602d00d7030e205e010007903901c40d4029013f030e204a018207d03901c40d40300148083b587102000c104e81c40d20290106ed0e203c41c0081020f101fe0e405e02bc15409f0426340e204b815c0ac03700c003e011bf01c408802bc0a002000880380197403880ff07c83d81dc0d405882bc03dac40fa079038818409a03c01800bee803241820b700f007402bdac3880cf06683040fc07c,0x1b5f1b061aba1a5419f019b1198e18e718b71812175e171216ae1662160c1565151c14c5142b13ad135712d91266120f11d011501104109510180fb20f350e740dcd0d5c0cdc0c9d0c510bf80b9f0b210a7a09ed0996093d0925085707b0072306a3061805b50544050504bb043b03ae033b02ef028b021801a5012500b200590000) else (0x5d20e2858029812c06082f813809004702000fc06c02e014009c04d02400fc07803001680a004001d00c805002200f00600180093408a04101800b405202000e80640238d038a0d5067830414008402700fe000a004d02080f8070030010007402200eba00d4067830417c08400f0062000ff07c839418a0b805bc041fe0c105b82bc13e08e020c041fe0c105d82dc15e08f0420104074036ee05f02f01760b205802bc15408f04200ea000f907283801a80c806283041312c03600ec06002f01680332e02e815c0ac04f027007c03001000330417809d04c823c109fe0ce060826009c04c8003fc1f80f807202f81600af0470212000ff07703781a80be05d82df8810007f83dc1a80ce06082c413f55010005e024810407c03c018008003e0190088012fc02a010007902480c0040019c680ff06a030416c09d042010407f9c0cc06081380997401fe0fd07203501820af00f75638185c01c808003e81e40e205002280c005fd58d6217808003fc1f80f007203781a80be04001f40f2071028011408203c0180066580e805c02a414c06c02880f006002d0088026000f1072035019e0c906282c011c0840276081fc09c04101fe081fc09c04101f8067a81980cb04d822a000f207603881b80c205802480c2e8035019e0c105f021003c01ccb80cf062830407402e00f00732e871425c0fe06700f806002f013003b8a0fa06082ec16e09a8003c41c80e106a03141820af05482120009e04902080f807802f0100064023fe0d4060828013e09d047021358197438a0fe07803380df74038a0d406082ec13e09d0476700f7901be0d4062830414009d04c8213b51cfc1e0070ed61c507703501820bc05d82740fc07cee06283041760af05680eb1b17441dc0c506082ec07402e01676b064830417007f03e01dc06f74038a0de06082f017609d00f0073f41f20ea06c03141820b8ed61c506a030417c0bb04e01f80f803ae284001fa0e5070035017809c8003f41c20d4068030417809de283781820bc05d828013e09d,0x17271589150d149a141013aa135312ef126411da116911121092104910000f820f1e0ead0e060da00d2d0cf10c8b0bf10ae20a4a09bf0983093a08fe088e082807c2074206f8067a05fd059a054104db04c60456042403a4034e02db0275020201ac012c00c800640000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1972 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<10361 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank) i else 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000010000100000001000000000000000000000000002400000001001400140001000100161009001210122129050
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<10362 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<10362 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<10362 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<10362 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<10362 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<10362 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<10362 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<10362 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<10362 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<10362 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<10362 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<10362 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<10362 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<10362 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<10362 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<10362 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<10362 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<10362 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<10362 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<10362 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<10362 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<10362 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<10362 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<10362 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<10362 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<10362 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<10362 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val)<10362 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val)<10362 ∧ rawSeed (1792+i.val)=rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val)<10362 ∧ rawSeed (1856+i.val)=rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg30 : ∀ i : Fin 52, refAt (1920+i.val)<10362 ∧ rawSeed (1920+i.val)=rootMask (refAt (1920+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1972) : refAt i<10362 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_15 : i<960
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
    · by_cases he7_11 : i<704
      · by_cases he7_9 : i<576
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
          · have h := seedPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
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
          · have h := seedPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
  · by_cases he15_23 : i<1472
    · by_cases he15_19 : i<1216
      · by_cases he15_17 : i<1088
        · by_cases he15_16 : i<1024
          · have h := seedPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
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
      · by_cases he19_21 : i<1344
        · by_cases he19_20 : i<1280
          · have h := seedPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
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
    · by_cases he23_27 : i<1728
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
      · by_cases he27_29 : i<1856
        · by_cases he27_28 : i<1792
          · have h := seedPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
          · have h := seedPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
        · by_cases he29_30 : i<1920
          · have h := seedPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
          · have h := seedPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<10362, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1972) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<10362, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1972
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16180ac80586146a0161871f805861c820161816183d2202b30acf00acc33bc02b3031d00acc2aa402b303a700acc38d402b3015900b0c0b0402c302bd00b0c1afc02c302c500b0c094402c3024d00b0c17c402c306bd00b0c32dc02c3071700b0c1f5402c305b900b0c170402c30cdd00b0c17ac02c305ed00b0c1b6402c30c0d00b0c398c02c3027b03eb405560da2015581d380556074a015581bc8055605a601558168805561ce6015587b18055605820d4280a9c1c0c02a7080b06dc4050e072a014381cd8050e1e66014380738050e01d2014380758050e01da014386e28050e0da2014381d38050e074a014381bc8050e1176014383068050e0c12014383028050e120e0143829a8050e0a620143826d8050e0c0e014384e38050e1362014385278050e13ae014383058050e0c720143842c8050e0c26014386778050e19d6014380a18054e02a601558721805561cda015586a080556159e015586b48055606fe015587148055617b6015580aa8058602b20161851a8058602c201c780658071e01a201c787758071e0c7e01c783248071e08c201c783768071e08be01c7870f8071e0bf601c780b98071e195601c783088071e178601c7803c8071e03aa0e0280b0c03a402c300eb00b0c1b4402c308bb00b0c183402c3060900b0c181402c3060100b0c17f402c30ea900b0c14c402c3044900b0c249402c3044500b0c2cac02c30b4f00b0c32ac02c30e1f00b0c068402c30b4705ad40566159e01598677805661dca015985c9805660e2201598161836da02ab0d4100aac0b0402ab06bf00aac0b1402ab0c0307134054e1176015383038054e0c72015383688054e149e015387998054e0c160153842c8054e0c26015386758054e1362015386778054e13ae015384e38054e01ce015380748054e01da015386e28054e06f2015383068054e0c12015383028054e0a6a015382988054e09ba0153825d8054e09ae015383238054e105e015384e78054e13a6015384e88054e0bf60153870f8054e1e56015382238054e1ebe015383088054e1b020153856b8054e09aa015382ac8054e140e015381288054e1ad2015383258054e0cb2015385ed8054e194e015381bf8054e02aa093680a1c181c0287060b00a1c21640287061300a1c22ec028709d700a1c293c028709b100a1c271c02870dc500a1c241c0287053500a1c14c402870d9900a1c0b14028702c300a1c3a640287034100a1c351c02870ed900a1c156402870bdb00a1c111c02870b1500a1c3bac028708e500a1c2f040287088900a1c071c0287013304a5404f609b2013d826b804f6031a013d80b9829fa022f03a7008bc370c022f05b105a9402b6074e00ad81d2802b604c200ad812f802b619ba00ad816a82b2200fb0a13003ec286c00fb0a1f003ec2b8400fb05f9003ec163400fb071d003ec1fcc00fb0ad1003ec08ac0bed003d809f800f60256003d8005800f60a06003d86e2800f6007a007d8439801f611ce007d8438801f61cbe007d801b801f60a36007d827c801f609ea007d827b801f60eba007d85b6801f60f4a007d809e81e62007b0dc5001ec0104007b003f001ec04fc007b012b001ec002c007b0503001ec2b14007b0605001ec1804007b05fd001ec1394007b04cd001ec13a4007b0357001ec1354007b00f1001ec03dc007b00f3001ec03ec007b00fd001ec045c007b0161001ec076c007b09c9001ec1d74007b0b6d001ec1f14007b05d7001ec1ef4007b0795001ec00f400fb04c7003ec148c00fb034d003ec1adc00fb0381003ec2b4400fb007b003ec14d400fb0537003ec19bc00fb0675003ec19b400fb0673003ec19ac00fb0671003ec1f9400fb0799003ec1e9400fb072d003ec32ac00fb0783003ec1eb400fb07f903d8401ee1422007b875b801ee0c6e007b82c681c620083012b0020c3d84008304e506e4400fe0256003f86e2800fe007e00418020801ee1ec2007b827283722008306650020c136c0083013f0020c04ac0083000b0020c140c008304c90020c132c008304f50020c03c400830e5f0020c03dc008300f30020c0584008301f50020c1334008309c90020c2db4008305d70020c1ef40083003d0020c199c008301430020c1ebc008307c90020c01f40d1d003f8095800fe0016003f8281800fe1b8a003f8799800fe007e0041803d8010609920041801d80106099a0041825b801060a1a004182878010610e200418020802b60f5e00ad80a981ec20077003f001dc13240077007b001dc136c0077013f001dc04ac0077000b001dc00ec015b0b110056c2724015b00410056c00dc015b0b6d0056c199c0f5d003b801f800ee0992003b803d800ee09b6003b809f800ee0256003b801d802b6015a015980aa8056602b2066985b6819a60cce07ae80aac175c02ab07bd00aac148c02ab07b100aac05540fc906658095819960cca066987b0819a609ca0dc88332c136c0ccb013f0332c04ac0ccb000b0332c140c0ccb04c90332c132c0ccb04f50332c03c40ccb0e5f0332c03dc0ccb00f30332c05840ccb04cd0332c27240ccb0b6d0332c175c0ccb07bd0332c19a40ccb003d0332c148c0f6104cb809f8132e025604cb80058132e0a0604cb826581996006e0665807b8199602b6066583ae8199616da0665877c81996146e066583de819960f2a066583cc81996027a07a48265c04ac0997000b0265c140c09970e6b0265c21cc099704e50265c1354099700f10265c03cc0997075d0265c2db40997066503cc400fe027e003f8095800fe0016003f8724800fe0ece003f801b800fe02b2003f84e4800fe0f7a003f801f8132e015a04cb8265832760a460c9d83d88327602aa07e4808ac187c022b0e5d008ac140c022b0dc5008ac13dc022b0e37008ac03dc022b00f1008ac3ccc022b0379008ac00dc022b0a71008ac0d4c022b0c9d008ac056c022b011507b3c01d41ecf03a507b3c3d941ecf000b07b3c17241ecf0a7907b3c13541ecf035f07b3c0d541ecf0ac507b3c18141ecf060107b3c17f41ecd) (ReplayFast.packedGroup 3 0xd0b0115c0c54045705eb0115c17b404570c090115c2a7c04570b570115c3cfc045706cd0115c226c04570e1f0115c184410a501998721806660bfe019982fd80666145e019981b78066619da01998554806661b8a019981d3806660fd2019987a680666143e019981be806660b92019980e38066607260199868580666062a019982f5806660b62019982d580666153e019982518066614be0199809680666104a019985b9806661336019980cc808ae08ea022b8452808ae16c2022b82cb808ae06a20c2280e3c3d6c038f0ced00e3c1c5c038f071500e3c0cac038f0cdf00e3c169c038f0a9300e3c1c94038f02c100e3c09f40be10161867780586063a01618301805860da2016181bc80586159e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x25f83688097e074e025f81d28097e06f2025f82f58097e0bda025f816a8097e1812025f85fa8097e1e7e025f856d8097e0d9a025f83018097e0b92025f80e38097e10a6025f82ff8097e0922025f82518097e1e82025f82fd8097e018e025f850c8097e16ae025f87888097e1b06025f87838097e104e025f85708097e09aa0b888115c0e4c0457) (ReplayFast.packedGroup 0 0x97e19da025f81b08097e1552025f87998097e1b8a))))
def a0 : List (Nat × Nat) := [(29,0x8003f018409c04d01f80c005602000e8048022004), (30,0x18208003201840a804e026812008203e0180074022004), (31,0xc104001840a804e02681200820300158074022004), (32,0x100061026810407c030010007402200e), (61,0x5d22bf8360182094044008803c018), (62,0x17401b00c5060822004401e00c004800c004), (86,0x38a0ea05b82bc14e08a), (138,0xe2847418206c02e014009c04d0168074032011), (139,0xe283b01820bb05802bc15a08e), (158,0x100079038814009e03801800bc052023), (161,0x65d06081e40e204e02080fc05c023), (169,0x6b00e2833810a04e), (170,0x6342aa83541820bb057813808203f), (172,0x7141fe0d4067830417c0af04f821009c041), (176,0xcb80ff06a033c1820af042013808203f), (204,0xc681c507f835019c0c105f02dc15e09f047013808203c), (227,0x1fe0ee06a030417c0b7057827c11c041), (277,0x38a0ff077837819c0c1057820009c03a018008003a011), (303,0x3fc1dc0e506a03381820af04f813808203f)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4270118c104c046305fb0118c0324046305ff0118c2754046304170118c180c046305910118c387c04630d830118c181c046304290118c0b140463024f0118c092404630a2d0118c3aac046306390118c156404630f490118c33c4046305870118c3b8c046308c30118c09440463096b01694002e03be000b80638002e0226000b81bc8002e19da000b812f8002e1e9a000b85548002e001602318095808c60e220231811a808c6046202bd866f80af6158e0ac88095c1b44025705eb0095c29e4025700c70095c03ac025700ed0095c3714025708230095c3c6402570aa90095c33b4025703610095c0de4025702c50095c093c025702510095c0924025702bd0095c17fc025708190095c17ec025700c90095c2b8c02570a2f0095c3a0c025702d30095c37240257012b018ac219c062b062506f540b4e104602d3834480b4e074202d3831d80b4e093602d3842980b4e1e9202d3878380b4e072602d3867880b4e11360a7a8095c04dc025502bd812480af604a202bd812780af6058a02bd836880af60bd602bd806380af601d602bd807680af6105a02bd830480af60c0a02bd878c80af6155202bd867680af606c202bd81d080af606f202bd830180af60c0e02bd831c80af60d9a02bd845180af610a602bd831280af6026e02bd809580af60bf602bd832380af6019202bd831f80af61e9202bd878380af619e202bd87428230a02570ae30095c28bc02570e8304734002e01da000b86e28002e105a000b83048002e0c0a000b878c8002e06c2000b84d28002e13aa000b862e8002e0c06000b82fd8002e049e000b81288002e0c0e000b85718002e145e000b831c8002e09aa000b8005804ae0d9a012b8451804ae10a6012b809580af61882062480efc2aa403bf037900efc33b403bf025f00efc0d8403bf0d0300efc1f5403bf031500efc0e9403bf03a700efc187c03bf0af300efc38dc03bf0e5d00efc056403bf0dc500efc039c03bf02d300efc181403bf02d100efc0b0403bf02bd00efc0b1403bf024f00efc094403bf03af00efc269403bf09d300efc275403bf060300efc387c03bf05fb00efc3cac03bf0a1f00efc104403bf037b00efc17ac03bf088900efc33ac03bf0d5500efc3cd403bf06cd00efc22f403bf08c300efc228c03bf0cb700efc0dfc03bf085300efc0e7403bf062500efc184403bf0de500efc077c1e710411872e810461c6e041181d3810460822044582ce8111619d6044585f681ad2082303a70208c16a4082305ed0208c16c4082305ab0208c293c0823099d0208c20ac082306cd0208c18a4082308530208c3d0c0c4903af86e280ebe074e03af86cc80ebe0bd603af82f680ebe0b6203af82d580ebe0b5e03af840080ebe154e03af82ee80ebe1cce03af81d580ebe019203af836d80ebe08fe03af820880ebe091603af84b981222075706dd01d5c12640757046701d5c2e34092d0315867680c5606c20315830a80c560c2e0315830d80c561de20315865a80c56057e0315816a80c5619be0315811f80c5606720315862b80c5605020712816ac186c05ab0619016ac185c05ab032b016ac08d405ab0713016ac0a3c149902d381bc80b4e1a0602d3867680b4e04be02d381b080b4e0da202d380ac80b4e05a202d3816080b4e057a02d3835f80b4e058a02d3812780b4e04a202d3816980b560bd602d5856a80b5619d602d584e980b56196e02d5819b80b56067202d5866e80b5617d20cde8169c1b4405a703a70169c0e9405a700e70169c03ac05a70dc50169c0df405a707d50169c0de405a7059d0169c16b405a705b10169c16ac05a705af0169c2a9c05a70d170169c3c1405a705850169c399c05a702d3016ac15e405ab0c07016ac0b54062b05ff018ac17ec062b0825018ac209c062b0f2b018ac287c062b0f65051740b560da202d582e480b56164e02d5830180b560c7e02d5852780b56019202d5846180b5608ca02d5820780b56075602d584cd811c205a70b270169c181405a700eb0169c1b4405a703790169c269405a709d50169c180c05a705fb0169c293c05a70f2b0169c37e405a70a1f0169c28bc05a706cd0169c230c05a7097f0169c184410a502d1859380b460c0a02d181bc80b461a8e0c5c8089c0de402270ced0089c097c022701130168c0df41e99025f8126836aa022706d10089c0e9c02270f3f0089c2a940227059d0089c1724022706030089c16c4022705af0089c1204022705ff0089c2694022700c90089c17ec022707e90089c2d5c022705dd0089c3c6c0fa900c786768031e01ce00c780758031e01da00c786e28031e0da200c781d38031e074a00c781bc8031e1c8600c7813e8031e1e7e00c782e48031e022600c786858031e0bd600c7816a8031e17ea00c781d78031e15b600c783018031e033200c7840d8031e1e8200c780638097e04560aa08089c0de4022706d10089c09f402270ced0089c2aa40227025f0089c044c05a307030168c2b6c05a302c30168c0b0405a302c50168c2e141e9502c3856d80b0e19da02c385c980b0e188a02c3838880b0e05860db6813ec33b404fb037d013ec202c04fb0f4d013ec2b6c04fb024d06d54044e04be011383688044e1c86011386768044e06c2011385548044e01d6011380768044e1b8a011381d38044e074a011381bc8044e1e7e011382ce8044e154a011383658044e0b92011382b18044e0c06011381d78044e0946011382ff8044e0bf60113879e8044e094a011382ac8044e04c2011380638044e1036011380e38044e1bc2011381a98044e04f60113850c8044e09aa011384c78044e02260aee813dc167404f70565013dc1b2c04f70ced013dc166404f70249013dc391c04f70753013dc341c04f70727013dc0cac04f70341038b40986154a02618301809860bfe026182fd809861c860261879f809860b92026181d7809861b8a026181d38098616ae026182c8809861e22026184138098603020261878582a82030301810130c156404c30b890130c27d404c304e90130c075c16c9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4030089c103c0227041f0089c10240227001304fb403b6074e00ed8676803b619be00ed811f803b6067200ed8792803b6196e00ed855c803b619d600ed82f583d5201d70ced0075c0d8401d706230075c186c01d70ef10075c360c01d702bf0075c0b5401d70f470075c337c01d7033903894002e19da000b81b08002e06f2000b80ef8002e001600eb830f803ae0c3600eb8778803ae1b0600eb815f803ae05aa00eb87a3803ae19be00eb819c81c4a001701df0005c20b4001706090005c1814001706010005c17f4001703790005c33b40017025f0005c3d3400170f190005c2aa4001703610005c1b4400170dc50005c03b4001700eb0005c031c001701130005c17ac0017000b0118c287c0463) (ReplayFast.packedGroup 2 0x1df82188077e087201df84948077e086e01df821e8077e087601df85a58077e042201df80ee82212023307d3008cc1724023301df008cc0ecc023303b5008cc0ec4023303b7008cc0ea402330abd008cc04fc0233011904794077e09aa01df80098077e131e01df85c5811da022705c90089c27ac0227))))
def a1 : List (Nat × Nat) := [(5,0x7f835018209f047021009c03f), (99,0xff06a03381820af04f813808203f), (117,0xff06a03381820be04f8238108040), (118,0xe284001fe0e006b035019e0c105f02ec13e098), (137,0x38a0fc066032015c0ac04e026012004f02680c0040018), (140,0xfc07c03c01c00cf06402b0120050027813406002f0100074034019), (149,0xff06a03381920c105b828413e04e026810407e019), (192,0x10007d03c8134082030016808003a011), (239,0xba40fc07c03c01c00c8056027012006e026812006001c), (303,0x6f03501820be04f826411c084), (304,0xe283b81bc0ce06603201820af04001f40f204e02080e806001e), (317,0xff07e03b81c80d4066032018a0c105f02dc13e09d), (318,0x38a0ff06a033819a0c105f02bc13e04e), (353,0x1fe0ee06a030417c0af050027c108041), (360,0x1bc0d406782b814009f047021008203f), (362,0xe204001fe0de06b82f813e08e), (469,0x3e01980c805d02a013008002600e8060020)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6d100efc185c03bf051100efc33d403bf0cb100efc134403bf050b00efc133c03bf0d6b00efc189403bf014100efc27c403bf09fd00efc179403bf035300efc0e1c03bf080f00efc077c04230a1f0108c355c04230e7d0108c251c042306130108c361c042306110108c262c04230aad0108c06bc18e501df82c48077e117201df83068077e099a01df82678077e10f601df83e18077e069a01df83148077e14ee01df81858077e05d601df867b8077e0e8a01df83908077e05c601df82dd833fa02830a1900a0c12f402830a1300a0c143c0283050d00a0c142c02830a1b00a0c382c02830d6100a0c2194028306c700a0c04dc10fd013f877a804fe1106013f81ee804fe18f60a228044c220c011303710044c33540113008b0044c0224027f0087009fc3bd4027f03dd009fc2cbc027f0c9b0511404e609a201398266804e60012075e805dc1864017700bb009cc01cc02730069009cc336c14b50135842b804d610a60135830a804d609de0135826f804d6198e01358266804d60c9e01358287804d60a1a01358285804d6033601358039804d600c201358044804d60ab6013582ae804d60a8201358312804d617fa01358308804d613520135869a804d614f6013584cb804d61ba60864808cc145402330519008cc145c023303a5008cc331c0c9d0113826f8044e02e6011385b48044e0342078c8076c022401db04df0076c2e2c01db0b9d0076c10e401db0173021d403ae04a200eb8075803b60fa600ed8676803b604be00ed80768044e02320113819b8044e022601358675804d619ba0135819381c5a022703370089c33b40227025f0089c1f4c022702510089c03b4022705910089c093c02270d030089c1f54022703a70089c17ac022705ed0089c396402270113009ac1c5c026b05a3009ac1694026b07b3009ac08f4026b0289009ac3cbc026b0c0d009ac0b94026b02bb009ac20040e19011383e98044e13ba011383028044e0c02011382fe8044e13c2011383448044e10fa011381d38044e0b62011386768044e04be011386818044e0faa011382d78044e0bba011381288044e0bd6011384de8044e0b56011382d68044e0bda0113870f8044e0b22011381278044e06c6011381b08044e07260113862a8044e063a011381898044e05c20113816f8044e0676011386218044e0482011381198044e15920113838d8044e069e01138089804d6166a01358133804d60e16013581a8804d6027e013580a0804d6026a01398250804e60d8601398488804e6095a01398237804e6042e0972809ac1f4c026b05ed009ac30f4026b05eb009ac04d4027303ad009cc127c0273049d009cc292c02730469009cc15640273020b009cc04dc1759013583e9804d6187a013581d2804d6027201358257804d6088201358255804d608da0135809a82f9a027308e9009cc04e403bf0a3100efc124c03bf0a3d01dc4050606c60141820c8050608460141821080506080e0141836280506082a0141851680506084a014182778295a027f07d3009fc17b4027f0c3d009fc17ac027f03a5009fc1724027f013f00a0c27ac028306c500a0c2b7c0283041f00a0c10740283040500a0c082c0283089f05e7404fe0fa6013f82e4804fe0bda013f82f5804fe06c6013f80a0804fe027e043c80a0c29e4028305c900a0c17b402830c3d00a0c27740283060500a0c1804028305fd00a0c17ac0283036300a0c050403bf021100efc10b403bf03c500efc10bc03bf043900efc10dc03bf043b00efc10cc03bf0c0500efc05cc03bf013705e24050606c6014181d980506076a014181d880506191a014185fb8050604160141828483102022707d30089c17b402270c3d0089c2774022706050089c1804022705fd0089c2784022706890089c21f4022703a70089c16b4022705eb0089c1644022707090089c1d04022702870089c30340227058b0089c0504022705c90089c044c03bf01df0118c04fc046305090118c0844046303b30118c0ed4046303b10118c156412d50211826a808460bda021182f58084616fa021184c78084600060211800981b6a027f04d5009fc1f4c027f05c9009fc0edc027f06c3009fc129c027f046b009fc04fc0423013705e5405060fa6014181d2805060266014180a080846077a021182508084608fa02118221808461776046e80a0c1f4c0283021100a0c0eb40283043500a0c127c0283049d00a0c11a4028304d500a0c05040463013705e540846187a021181d2808460462021184748084608820211823d808460776021185dd811b2026709eb0099c1064026704210099c101c026706c50099c102c026709f902124046619da0119812f8046601d6011983e98046604a201198076804661c3e01198370804660b2201198127804661a06011983ea80466074e011981b080466196e011983898046607260119862a80466063a01198675804660632011981898046607320119818f804660b4a011982f6804660f660119811e804660d720119808c804ce059201338611804ce0af6013383ed80a42023307d3008cc277402330605008cc1804023305fd008cc278402330689008cc21f40233035d008cc0e9c023305b1008cc16b4023305ed008cc17ac02330591008cc0d8c023302bb008cc303402330285008cc1c2c023301190099c0844026704190099c108c026704210099c1b14026704250099c083402670133079640846187a02118108808d6047e0235811a80af6077a02bd823e80af6088602bd800982e2a047f03ad011fc10d4047f0473011fc004c17150235861e808d6074e023581d2808d6021202358118808d611d202358231808d608820235823d808d607ee023581dd808d6180a0b8a8118c3c54046304790118c10fc04630e690118c32ec077102118246808460916021182448084611d2047e808cc1d2402330605008cc1804023305fd008cc1f4c02330c3d008cc0e94023305c9008cc044c023301df008cc0464042304870108c2f8404230a850108c1214042304830108c08341135) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x8b900efc183403bf060900efc181403bf0ecd00efc3bd403bf013f00efc328403bf0c9500efc022403bf0ca500efc03dc03bf013900efc286403bf00f900efc03d403bf061500efc13b403bf06d100efc12f403bf0a1300efc220c03bf04d100efc31ec03bf081900efc180c03bf060700efc182c03bf085700efc37ac03bf01df011fc29ec047f0233011fc0f7c047f0d59011fc355c047f0625011fc1b1c047f0219011fc21ec047f023d011fc382c047f002104ad408f60356023d8081808f60202023d864a808f60a22023d8269808f609a2023d825e808f6096a023d825c808f6096e023d8266808f60462023d811a808f61a3e023d82ad808f6136a023d846783082046b0615011ac134c046b04cf011ac2ab4046b069903b7408ce035602338081808ce020202338044808ce0c2a02338288808ce09a602338268808ce097a0233825a808ce09720233825b808ce099a02338267808ce1ba602338668808ce026202338118808ce1a3e02338556808ce0d32076e8118c3254046306190118c01a404630cdb0118c17cc0463055503b6408460c2a0211826980846099e02118556808460d3205d880efc22e403bf060d00efc182403bf060500efc3b3403bf088300efc31ec03bf081900efc180c03bf060700efc182c03bf0deb00efc215c03bf0ef500efc04fc03bf0ca100efc325403bf008900efc329403bf00f700efc04e403bf0a1900efc040403bf00f900efc03d403bf061500efc13b403bf) (ReplayFast.packedGroup 0 0x3bf))))
def a2 : List (Nat × Nat) := [(68,0x1c401880b4026011), (93,0x1c408c81ac07c03c0168090034011), (117,0x8003fc1a80c105f02ec14209f047021009e040), (118,0xf8078032013805002400b405202000d006402200e), (137,0x7d03c81c409e03801800b4052008), (140,0x23205d02a80f0070024), (153,0xe283f01f00e006603201580a804c0240098018), (154,0x6af0e204640ca03c01680a4026011), (156,0x47007802d0100074026011), (159,0x3880b002000b8050013), (160,0xd5e5d00e204600f20380100078038013), (239,0xe202c015202e01680a0026011), (264,0xe205c026c079038819c0c205001f00e0060013), (280,0x7102e013a04001c40d605001f00c005a01a), (281,0x1dacd5e1c40a081c40c203e01c00b4026011), (282,0x7102e013604001c40ce05001f00e0060013), (286,0x357871028208003c81c40a003e01c00c005a013)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x21d803a808760102021d805180876017a021d83258087606a6021d831c8087612c6021d83c7808760ab2021d82ad8087619b6021d81b5808761506021d868f808760d7a021d846380876100e021d863380876062e092a80a2c143c028b050d00a2c142c028b035500a2c378c028b0d9104324014e0c2a0053809f8014e09de0053877a8014e01120053864a8014e0c32005382878014e0a1a005382858014e0da2005380a28014e169a005385eb8014e194a005385248014e009a00538029808760bf6021d82ff808760c06021d8303808760c16021d842b8087610ca021d8429808761ab2021d8143808761ca2021d872b808760432021d86c3829ea028b06d100a2c1854028b013f00a2c13bc028b04df00a2c3bd4028b008900a2c3254028b061b00a2c220c028b051100a2c1434028b04d300a2c1344028b04bd00a2c12d4028b04b900a2c12dc028b050b00a2c1334028b04cf00a2c0d54028b00f700a2c03ec028b00fd00a2c06ac028b01c500a2c1934028b039700a2c099c028b028500a2c0514043b0395010ec2a3c043b0967010ec087405770ddb015dc19e405770d1f015dc182c05770829015dc181c05770603015dc17fc05770819015dc17ec05770a53015dc328405770139015dc286405770593015dc0aec057b039b015ec0864057b0b7b015ec1564057b0ebd015ec1d84057b0611015ec0e24057b0b5b015ec0bfc057b0391015ec1d34057b0c6103a740aee096e02bb828880aee09a202bb826f80aee04ce02bb825e80aee097202bb826780aee011202bb814280aee096a02bb868f80aee0c1602bb830380aee0c0602bb82ff80aee0bf602bb807b80aee192a02bb809c80aee143202bb807d80aee0c2a02bb827780aee12ce02bb840b80aee01fa02bb854780aee105202bb834080aee110602bb86ed80aee099a02bb826980aee0c9a02bb81cb80aee020202bb830d80aee0c2e02bb828680aee0a1602bb84b680aee0c4a02bb80be80aee116202bb869580aee064202bb842d80aee135202bb83f080aee199202bb81a880aee013e02bb850f80aee06ce02bb82b680aee111e02bb84468337a043b0c95010ec1854043b04ef010ec1334043b04d3010ec137c043b064d010ec06ac043b00fd010ec03ec043b00f9010ec1b44043b0089010ec220c043b055b010ec26d4043b083b010ec26a4043b0963010ec0094043b0003010ec265c043b001b010ec0874057709f1015dc0a1c05770a29015dc0f2405770d61048f40a1e1ab2028781e780a1e1abe03c080a2c133c028b008900a2c04fc028b04df00a2c1b44028b028500a2c1344028b026700a2c3254028b061500a2c13bc028b04cd00a2c134c028b064d00a2c03f4028b00fb00a2c03e4028b0ef500a2c185c028b051100a2c0514050f0287015dc15740577053b015dc26d405770849015dc1e34057709a9015dc258c05770025015dc000c0577001b015dc27c405770289015dc1be405770857015dc182c05770607015dc205c05770603015dc17fc057705fb015dc286405770a1f015dc249c14350289867a80a2619e6028985fe818b2050f05110143c33d4050f0cb10143c220c050f04bd0143c12d4050f04b90143c12dc050f050b0143c376c050f06cf0143c25b4050f06250143c18b4050f039f0143c349c1429014582678051601120145809f8051609be0145836880516050a014582688051604ce0145864a805160c2a0145827780516099a01458269805160c9a0145807c8051601ee0145877a805160a220145867a8051619620145844180516097a0145825a8051609720145825b805160736014582ac805160ab6014580ef805160c1601458303805160c06014582ff805161032014582fd805161426014586508051602720145850c805161bb601458539805160d9e01458308805160c5a014586c380516048201458309805161ca2014581a980516035a014584f880516143601458705805160452014586b0805160c7601458411805160d8e0145809380516028a0b1a8142c0404050b00fb0142c1854050b04ef0142c2ab4050b005903c94099e02060267807e8099e192a0267830c8099e00d20267866d8296a049f01030127c0404049f06150127c13bc049f0cb10127c1344049f04cf0127c3a5c049f08c7036740906192a0241830a8090609de024182668090609a60241826f809060c9a024182ac809060c2202418529809060ab6024180818090602020241807e809060112024182888090609a20241825e80906099e024186c3809060c260241874b80906035a0241846380906013e0241833e8090606ce024185908090606d602418379809060f3a0a5a80efc325403bf061500efc13bc03bf04cd00efc134c03bf04df00efc193403bf055b00efc156403bf010300efc040403bf051100efc134403bf04bd00efc12d403bf04b900efc12dc03bf04cf00efc215c03bf085300efc29ec03bf061100efc361c03bf061300efc3a5c03bf08c7068f404fe1dea013f8044804fe192a013f830d804fe0c32013f830b804fe0c2a013f845c804fe0c1a013f8304804fe0c0a013f8441804fe09a6013f8268804fe099e013f8766804fe027e01df83688077e09da01df86508077e194a01df807b8077e01ea01df807c8077e020201df809c8077e03be024181e980906104a02418529809060bfe02418301809060c0e024183058090610ae024186f580906047e0241853d809061ad602418312809060282024184f88090613fa024182f28090606a6024181c3809060c720241818b809060be20241835e8090606ce0241813f80906051a0241804f809061c3a024180d68184a047f0883011fc2094047f05ff011fc180c047f0607011fc182c047f0deb011fc3284047f0c95011fc0224047f0ca5011fc03dc047f0139011fc2864047f00f9011fc03d4047f0615011fc13b4047f06d1011fc12f4047f0a13011fc08cc047f0a25011fc3564047f0d57011fc382c047f0625011fc1b1c047f09f1011fc0864047f087b011fc00840479) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xa83015ec361c165d02bb826980aee099e02bb802c80aee02ce02bb80d7823fa026b0615009ac13bc026b04df009ac0224026b0c95009ac1444026b04d1009ac12f4026b04b5009ac12e4026b04b7009ac000c026b087b009ac0184026b00bb009ac04d40577078b015dc01641a3d021d877a808761172021d8306808760c12021d8320808760bfe021d82fd80876103e021d8303808760c16021d80a28087614a6021d830a8087609de021d826f808760112021d864a808761962021d843e808761106021d82888087609a6021d826880876097a021d825a808760972021d825b80876099a021d8267808761aae021d86af808761432021d850d808760012021d809c80876170e021d80088087600c6) (ReplayFast.packedGroup 2 0x57b0619015ec12dc057b0511015ec12f4057b04b9015ec207c057b0607015ec182c057b04b5015ec1854057b0089015ec137c057b02bb015ec347c057b0069015ec215c057b0c95015ec220c057b04d1015ec1e44057b0691015ec068c057b01cf015ec31a4057b0b5b015ec0fc4057b))))
def a3 : List (Nat × Nat) := [(41,0x71016004101700b4026011), (154,0x6af0e200f805a0290100064026011), (159,0x71016002e01680a0026011), (162,0xd5e5d00e20084026011), (239,0x6af0e205040f207001f00b4052013), (270,0xe203841600af04c81e408003e01680a4026011), (287,0xba01c406002a00e204101680a0026011), (288,0x76b0e205041e20af04701e40e003e01680a4026011), (295,0x7400e205040fe06401f00b4052013), (307,0xe205040d603e0168090034011), (322,0xe205040ce03e01800a4048016), (323,0xe2038418007800f0060026011), (324,0xe821c403e01e00e4070), (349,0x3c819c07c03701800a4048013), (350,0xe203000f206c032018408003e01680a4026011)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6070037c180c00df05ff0037c17ec00df06190037c137c00df00890037c01e400df08df0037c133400df0c950037c185400df04ef0037c134c00df06570037c068400df0cb10037c220c00df05110037c12f400df04b50037c12e400df04b70037c156400df01730037c065400df0a730037c376c00df06110037c01bc037b096300dec2d6c037b0a1900dec18ec037b03470484406560c2a019582778065609be01958044806560c360195830c8065600b20195815d8065614d201958057806561436019585d9806561baa0a188037c0e4400df01730037c133400df04df0037c325400df06150037c13bc00df04d30037c195c00df05590037c04fc00df060b0037c181c00df06030037c17fc00df05fb0037c01e400df0a8f0037c20a400df061b0037c164400df06170037c161c00df03970037c06f400df00c10037c029c00df005f0037c07b400df00890037c186400df04d10037c133c00df03550037c184400df0c530037c184c00df00db0037c07fc00df01ad0037c1ca400df009f0037c0e0400df03670037c07cc00df036b0037c01bc032b00b700cac2a54032b07a300cac208c032b039300cac0654043b06bb010ec0d4c043b0229010ec2b3c043b0781010ec3a24043b0aff010ec15bc043b034d010ec0d8c0e3101f382f9807ce0f1e01f381ce807ce001201f38397807ce05fe0a18809fc1864027f04df009fc0224027f0079009fc237c027f04cd009fc3254027f0615009fc13bc027f04d3009fc195c027f0397009fc186c027f0511009fc12f4027f04b5009fc12e4027f04b7009fc133c027f0857009fc214c027f013f00f9c347c03e7097500f9c32a403e7061300f9c156403e702bb00f9c184403e700af00f9c314c03e70391052d404fe10ae013f8429804fe072a013f8266804fe09be013f864a804fe0c2a013f8277804fe09a6013f832b804fe0342013f8044804fe0a1e013f8286804fe0a16013f82ad804fe02da013f80bd804fe0aba013f8654804fe0c4a013f8308804fe1a6a013f8432804fe1cde0b088029c022400a706150029c22e400a7060d0029c182400a708830029c144400a7050f0029c143400a704d10029c12f400a704b50029c12e400a704b70029c142c00a70ef50029c04fc00a704ef0029c014c03e7064100f9c207c03e703dd00f9c17fc03e7060700f9c294c03e705fb00f9c182c03e70deb00f9c215c03e701f3010ec0fbc043b0ed1010ec35ac043b0865010ec29ec043b0dd3010ec04c4043b021d0162c0b14059301a10164c029c059300c10164c08c4059302350164c347c0593016d0164c05ec161102c5845c80b160c1a02c5830480b160c8202c582ff80b160bf602c5844180b16103e02c5830380b160c1602c580a280b16043a02c5809a80b1615b202c5842b80b161ad602c5853d80b16057a02c581e180b161ac202c5850d80b160a1e02c5828580b160a1a02c5876880b1610ca02c5809880b161bd602c586e980b160c2a02c5827780b1609be02c5804480b16192a02c5830b80b160a2202c5826980b1609a202c5825e80b16096a02c5825c80b16096e02c5826680b16099e02c584b380b16100e02c581f380b16058a02c9803b80b26034602c9806180b260cb602c984aa80b2613fa02c9811880b26072e02c9831c80b26070e02c980a480b261a3e02c9846880b2607e202c981c5834e2058b04df0162c207c058b06070162c182c058b08570162c35ac058b0a7b0162c1854058b04ef0162c259c058b03e70162c0224058b08070162c220c058b08b90162c1834058b06090162c1904058b05ff0162c17ec058b01450162c0874058b01350162c2b64058b02bd0162c0f0c058b056d0162c3254058b061b0162c1864058b05110162c12f4058b04b50162c12e4058b04b70162c2a3c058b08df0162c0fa4058b0d1f0162c216c058b08050162c05ec058b03670162c26a4058b088f0162c0d44058b088d066f40af609be02bd804480af6192a02bd830c80af60c2a02bd828880af6097a02bd825a80af6097202bd825b80af6027202bd803180af600ea02bd840380af611be02bd84b180af602f60d1e810ec207c043b0607010ec182c043b0857010ec35ac043b0a7b010ec22e4043b060d010ec1824043b0641010ec17fc043b05fb010ec0514043b0883010ec37ac043b0089010ec3254043b061b010ec1864043b0617010ec1854043b04cf010ec025c043b0a69010ec036c043b00af010ec285c043b03f1010ec3624043b0611010ec2d74043b0075010ec01cc043b0079010ec04e4043b0b97010ec0f0c043b0d61056c407ce1dea01f3845c807ce0c1a01f38304807ce0c8201f382ff807ce0bf601f3840f807ce0c0e01f38305807ce028a01f3842b807ce0c2a01f38277807ce09be01f38044807ce0c3601f3830c807ce0c2e01f38441807ce03e6021d804b8087614d2021d806d80876015e021d81f880876043a02bd82ac80af6150602bd86c380af614f602bd80b980af6176602bd83c980af600c20140810ec0514043b0089010ec3254043b04d3010ec1344043b04cd010ec193c043b065b010ec192c043b08f500a0407ce1dea01f3845c807ce0c1a01f38304807ce0c8201f382ff807ce0bf601f3840f807ce0c0e01f38305807ce028a01f3830a807ce09de01f3826f807ce011201f3864a807ce0c2e01f38441807ce0a1e01f38286807ce09a601f38285807ce099a01f3809a807ce15b201f3810e807ce10ca01f380bc807ce0ab601f380b7807ce136e01f38331807ce120201f3809d807ce0136078680bcc185402f3008900bcc137c02f302bb00bcc22e402f3060d00bcc182402f3064100bcc17fc02f305fb00bcc207c02f3060700bcc182c02f3014500bcc220c02f30deb00bcc13bc02f30c9500bcc144402f304d100bcc12f402f304b500bcc12e402f304b700bcc347c02f300bb00bcc0af402f30cdb00bcc05e403e7055300f9c05dc03e700bd00f9c07cc058b0a830162c2cbc058b01390162c361c058b01410162c32040c25) (ReplayFast.packedGroup 3 0x1bd8509806f60bf201bd80d0806f600ca01bd830a806f609de01bd8044806f6192a01bd8287806f60a1a01bd8268806f6097201bd8267806f613fa01bd82f2806f60f5201bd8098806f61d4e01bd83b7806f6074609ec8014c29a4005300790014c0684005300650014c022400530c950014c26a4005307730014c00a4037b001f04f8406560c320195826f8065601120195803c8065611be0195864a80656151e01958266806560c2a019582778065609a60195832b8065603aa01958053806560a220195828780656097a0195828580656099e019581aa8065601b601958463806560cf6019584b68065602fa019584588065603f6019584218065612c6019586c881e8200df013f0037c182c00df))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x298286800a60a1600298267800a600de002980ca800a6195200298429800a619e600298425800a61562002980ea800a602720029850c800a61baa0029850d800a614d20029834c800a6005201bd80de807b602fa093480eac0d5403ab0de300eac36440c7501bd8534806f6097a01bd809f806f60c1601bd8303806f60c0601bd82ff806f60bf6) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x29830c800a609be00298044800a600f20029846f800a6099a0029864a800a60c2a00298277800a609a60029832b800a6014e00298031800a6196200298288800a60a1e) (ReplayFast.packedGroup 0 0x29809f800a60c1600298303800a60c06002982ff800a60bf6))))))
def a4 : List (Nat × Nat) := [(20,0x7102520c105f02bc0e206401680a4026011), (41,0x3880b001700b4026011), (159,0x6af0e204a418207101680a4026011), (188,0x710180079032018408003e01680a4026011), (234,0xe046ed2e80710042011), (249,0x5d009d04b01fa0f4076033417803e01e00ec06002d0150090034011), (350,0x6af0e201c405a0290100074026011)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1bd8441806f61afa01bd8313806f602e601bd83c6806f6000601bd850f806f61ba201bd86e7806f6143601bd81ff806f6042e01bd85d2806f61d860de6804bc137c012f0615004bc0224012f0807004bc13bc012f0c95004bc185c012f0cb1004bc134c012f04cd004bc05f4012f0195004bc1b3c012f083b004bc2014012f055d004bc000c012f009700dec196c037b065100dec287c037b09a900dec3744037b001b00dec27c414350195804480656192a0195830c8065609a2019580348065611c2019580e6806560d220195803a8065614d20195809c806561436019586ea8286201830e050060c1854018304ef0060c185c018306110060c22c401830ca90060c05cc0183020b0060c1e4c0183009b036f4018e0c2a006382778018e09be006380448018e192a0063830c8018e1106006382888018e09a6006382668018e10ae006386f58018e028a006383088018e1d26006384588018e11c2006386548018e0ab2065a8030c00a400c306150030c13bc00c304df0030c0da400c300530030c022400c30c950030c186400c308b90030c183400c306090030c181400c305110030c134c00c304cd0030c0db400c303550030c17fc00c306470030c180c00c30a530030c181c00c3060b0030c215c00c308530030c018400c703950031c259c00c7073f0031c18a400c700630060c1844018300c100cac3a4c032b08b100cac2384032b0ca900cac15640cb500c18702803060c3600c182c8803060c2e00c182c380306101200c1826f803060c2a00c1804480306100e00c1842b8030610a600c1830c8030606c600c1816380306074600c180b68030601820195804b8065601320195806d8065617360ca880b6c214c02db0c9500b6c186402db061700b6c185402db04d300b6c133402db01cb00b6c31a402db09b706544030609be00c1830a80306011200c184038030610ae00c18277803060c3200c182888030619ea00c1826880306097a00c1825a80306097200c1825b80306119200c18591803061a3e00c18012820ea00c70e050031c186c00c705910031c185c00c705870031c202400c708570031c214c00c704df0031c022400c706190031c185400c705110031c134400c7039f0031c018c018306130060c036c01830f0d0060c030402db036300b6c0b1c02db03a300b6c1abc02db017300b6c2e6c02db0ec5074a403060c2a00c1830c8030610ae00c184298030600c600c183098030601b600c181cf803060c2e00c182c380306101200c1804480306117200c18306803060c1200c18302803060c0200c182fe803060a1e00c18286803060a1600c1815e80306026a00c18060805b610ca016d8486805b6068e016d84d68246a018306150060c1864018300db0060c38140183061b0060c1644018306170060c161c018308090060c137c018308070060c215c018308530060c22e40183060d0060c1824018306050060c1804018305fd0060c1444018304d10060c0814018300c100b6c28b402db02c700b6c1abc02db017300b6c2e6c02db0ec5074a40306040a00c181c4803060c2a00c1830c8030601b600c1842b8030609de00c1826f80306192a00c1830d8030609a600c1826880306097a00c1828580306099a00c1826780306128e00c186428030613fa00c1805b80306039e00c1803b80306197a00c18328803060d36096c8031c381400c708090031c215c00c708530031c185400c704ef0031c137c00c700890031c186400c706170031c144400c7050f0031c143400c704d10031c142c00c703a10031c0cfc00c709ff0031c32a400c703630031c05cc00c702bd0031c1e4c00c7078d0031c025c00c700030031c018c018308650060c374c01830ec5074a4018e1212006386e780efa00c306030030c181c00c3060b0030c215c00c308530030c022400c308b90030c183400c306090030c29ec00c302710030c190400c30d6b0030c1b4400c306250030c077c00c30bd70030c394400c30d87072b400a600a600298044800a6117200298306800a60c1200298302800a601f6002980148018600c2006382fd8018e0bfe006383238018e0c06006383038018e0c160063842b8018e10a60063853d8018e04e2006383208018e1ad6006385eb8018e1ca2006386c38395a00c300530030c00a400c300650030c018400c700fb0031c018c018300890060c32540183036d0060c01bc01830c1b0060c04e4018300c100b6c05b4032b0ae30706405b60c2e016d82c3805b60d5a016d830d805b61432016d82c9805b606d2016d830a805b61962016d843e805b60a22016d867a805b6099a016d81aa805b614d2016d84fe805b6027e016d8572805b6143e016d8704805b60d0e016d8545805b61bb2016d80a4805b61832016d8316805b61222016d8708832a2027f000307694030600c600c1864a80306027200c1807d80306011200c1860d80306099a00c1826f803060c2a00c182778030609a600c1832b803060182013f8030804fe06d2013f8441804fe0a22013f8268804fe097a013f825a804fe0972013f825b804fe06da013f81aa804fe0e7e013f840f804fe1ad6013f8303804fe07de013f8305804fe0ab2013f82ad804fe1bd6013f80a0804fe1506013f8534804fe1b0e013f815d804fe0c26013f874b8347a00df08830037c142c00df03550037c378c00df0d910037c32cc00df0ca50513400a6099a0029826f800a6192a0029830a800a609de00298269800a60cae0029803c800a606d200298044800a60c360029830c800a606da002981aa800a6072a002983a4800a616860029839f800a6027e00298305800a60c0e00298301800a60bfe002982fd800a60052006f80b6801be02f6006f834d801be0aba006f84d4801be12c6006f8057801be1432006f86ea801be1436006f8037806561bc6019586c88065615fe019586ec80ffa00df04bd0037c284c00df05f90037c068400df00650037c018400df00890037c12e400df04b70037c27c400df001f0037c3a9400df05cd0037c0e8c13d9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x4b81b68012e06aa004b81ca8012e0e7e004b82c88012e0c2e004b82c38012e1012004b85a18012e0e92004b826f8012e0c2a004b80448012e100e004b82778012e12ce004b830c8012e0a22004b867a8012e1962004b84418012e09a2004b80318012e0c16004b840b8012e012e004b81b18012e1bc6004b86c88012e03aa004b81638012e15d2004b81d18012e02da004b80de8012e1436004b85348012e0092004b8025807b6119201ed86f4807b606a20b2280dec3754037b0dd105044025e09be0097830a8025e09de009784b38025e00c6009783058025e102e009780448025e100e009786588025e10fa009782888025e0182009786798025e012e01bd80de807b6125e01ed80fd807b6143201ed80f6808161baa0a1a80f6c137c03db061500f6c022403db080700f6c030403db01fb00f6c186403db00db00f6c13bc03db096700f6c018c03db060b00f6c205c03db0c9500f6c143c03db050d00f6c134c03db04d100f6c142c03db04cd00f6c07b4040b00030102c04fc040b078d0102c193c040b00bb0102c05cc1d9501fb830a807ee09de01fb826f807ee011201fb864a807ee09a201fb8004807ee027201fb8760807ee00ea01fb80bd826a203db0a1f00f6c286403db0ae500f6c355c03db0c6d00f6c364c07fd01bd826f806f60c2a01bd8277806f612ce01bd8031806f60c1601bd840b806f60a2201bd8044806f6018201bd8679806f6012e01bd864a806f6196201bd843e806f6198a) (ReplayFast.packedGroup 0 0x4b830d8012e06d2))))
def a5 : List (Nat × Nat) := [(20,0x71025202e01680a4026011), (37,0xba01c409403f016207101680a4026011), (48,0x17e438802e01680a4026011), (55,0xba01c40a002c40e00300170084026011), (96,0xed61c409403f018207101800a4048020), (159,0x8c00dc05202000f8064028011), (202,0x2e807101820af03e81b00d602d0120080026011), (253,0xed41c4038819805a0290100074026011)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x61900b6c32c402db051100b6c143c02db050d00b6c142c02db04cf00b6c212c02db0a7300b6c184c02db01d500b6c036c02db013900b6c090402db0a1900b6c0d4c02db09f100b6c286c02db0e0b00b6c358402db063b00b6c1b1c02db000305014059e0c2a016782778059e09be016780448059e192a016786588059e10fa016786628059e1106016782888059e09a6016782688059e099a016785418059e0c22016783138059e0da2016786528059e19e60167802c8059e0c9a016781338059e0ab606ce804bc0da4012f036d004bc014c012f0355004bc018c012f073f004bc35ac012f0029004bc0184012f05fb004bc012c012f0615004bc13bc012f04df004bc0224012f0c95004bc134c012f04cd004bc059c012f0559004bc025c02db064d00374059e0c2a016782778059e09be016780448059e1962016782888059e09a6016782688059e099a016782678059e07de016783128059e0da2016786528059e19e6016781338059e050a016784a881b3a012f0615004bc13bc012f04df004bc0224012f0c95004bc1864012f0511004bc33d4012f04d3004bc12f4012f04b5004bc12e4012f04b7004bc1334012f0059004bc1564012f064f004bc1934012f065b004bc1944012f064b004bc2d34012f08e1004bc04e4012f081f004bc181c012f060b004bc215c012f0d1f004bc0504012f06fb004bc05bc012f0a69004bc27c4012f09a9004bc006c0f19006380298018e0052006380308018e0bf6006380258018e0c2a006382778018e09be0063864a8018e1106006382698018e096a006382668018e099e006380318025e012e016780b68059e04e20167853a8059e02ce0173848b805ce06c601738779805ce0ab2064e80b6c014c02db006100b6c17ec02db002900b6c012c02db006300b6c025c02db016d00b9c05bc02e7061500b9c022402e704df00b9c016402e70cb100b9c21f402e7051100b9c33d402e70a7b00b9c0f8402e7062d00b9c244402e701d500b9c224402e701950367405b600a6016d8030805b60bf6016d8014805b60096016d8031805b6012e016d8702805b60c2a016d8277805b609be016d8044805b60c2e016d8658805b610fa016d8441805b60f26016d83c6805b60136016d8001805b6143e016d80b3805b614f6016d860c805b61222016d80ea805b61632016d836f805b61b9e016d8106832ca02cf005300b3c018402cf05fb00b3c00a402cf004b00b3c018c02cf009700b3c185402cf04ef00b3c137c02cf0c9500b3c220c02cf04d300b3c133402cf027100b3c29d402cf091700b3c0d8c02cf0ae500b3c156402cf064b009c4016609de0059802c8059e02ce0792804bc32c4012f0883004bc025c02db027100b6c09e402db091700b6c372c07c50097843e8025e14f60097860c8025e1222009780ea8025e11620ca88031c014c00c700290031c018400c705fb0031c012c00c706150031c13bc00c704df0031c022400c708830031c025c00c7006300b6c016402db084f00b6c1e4c02db078b00b6c0fd402db038f00b6c059c02db000300b6c2cdc02db0a1f00b6c0bc40fb9009780308025e0bf6009780298025e0c320097830a8025e0a16009782668025e099e009781388025e14ea009786c38025e1032009781b18025e07ca009783018025e01b6009783038025e0c160097809a8025e143e009785728025e15c2009784868025e0012009784a38176a00c700530031c00a400c700610031c17ec00c7004b0031c185400c704ef0031c137c00c700890031c325400c705110031c33d400c70cb10031c220c00c704d30031c133400c70a7b0031c0f8400c7062d0031c075400c70063004bc3afc012f0139004bc287c012f0075004bc192c012f0dd7004bc258c012f054103674018e0c2a006382778018e09be006380448018e192a006386588018e09a6006382688018e099a0063850c8018e1bba006386ea8018e00060063850d8018e10f6006383c68018e14d2006383278018e0a760063805d81b3a009706150025c13bc009704df0025c0da4009700890025c3254009706190025c0db4009703550025c0e54009708070025c1d2400970b430025c1cfc0097004b0031c018c012f009700b6c237c02db007500b6c01cc02db013900b6c377402db0003043d4025e09be0097830a8025e0112009784038025e09de009784b38025e02e60097804b805b613da016d80de805b61d7e016d850f805b615c2016d8534805b60c2a016d8277805b6192a016d8269805b6099a016d826f805b60272016d8325805b6097a016d81cf805b60a16016d8004805b60112016d803a805b61352016d80bd805b612da016d830c805b60c36016d83c7805b6016e016d8547805b6121a016d805e805b61106016d8288805b60a1a016d8268805b6099e016d80b6807b60c1601ed840b807b61ba201ed85c3807b618ea01ed8414807b61d0201ed864583ac2037b061500dec13bc037b0a1900dec3774037b0e9100dec000c0f19016d815e805b6026a0ddc804bc0e7c012f0089004bc3254012f0617004bc1854012f0cb1004bc37b4012f009700b6c215c02db063b00b6c182c02db016d040b405ce09be0173830a805ce011201738403805ce09de01738288805ce0a1e01738286805ce0a16017380fd805ce1096017386ee805ce0006083a80b6c0e8c02db039f00b6c381402db061700b6c161c02db061500b6c13bc02db008900b6c325402db04d100b6c3a6402db06af00b6c3c3402db017300b6c307c02db078500b6c287c02db0ddd00b6c374402db000900b6c04e402db0a1b00b6c385416ed009781d18025e0a22009782698025e099a009784298025e14e6009784db81aba00c7039f0031c186c00c705910031c185c00c705870031c202400c704df0031c022400c70c950031c186400c706150031c32c400c705110031c134c00c704d10031c133400c703630031c075400c702c70031c27fc00c708530031c0e8c00c706af0031c184c00c701730031c26dc00c700db0031c3b1414e5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x6f8266801be00b2006f80b6801be00de01358652804d6103e013581f8804d60c0e0135806d804d60c160135809a805be15b2016f80b7805ce1a3e017384db805ce0ab601738100805ce0c9601738432805ce0272017386ab8286202df088300b7c207c02df060700b7c182c02df061500b7c186402df00db00b7c04d402df0ad900b7c325402df050f00b7c143402df04d100b7c142c02df052b00b7c3a5c02df017900b7c02f402df086500b7c04e402df0d57050c405b609be016d8268805b60206016d80b6805be1d2e016f8133805be0da203f080b6c325402db061500b6c13bc02db04cd00b6c134c02db04df00b6c193402db055b00b6c03e402db00f500b6c03dc02db04bd00b6c284c02db) (ReplayFast.packedGroup 2 0x6f81b4801be06da006f8029801be06aa006f8031801be0e7e006f8014801be00c2006f82fd801be1ad6006f804b801be02ce006f86c3801be0e76006f8025801be0c2a006f8277801be09be006f8044801be192a006f830c801be0c2e006f8441801be0a22006f8287801be0a1a006f8269801be097a006f825a801be0972006f825b801be0a16))))
def a6 : List (Nat × Nat) := [(37,0x5d00e204a016207101680a4026011), (44,0x4a00f206701b80c0052024), (49,0x71018202e01680a4026011), (55,0x7100f202e01680a4026011), (75,0x7100fa02e01680a4026011), (179,0x174038812807e03e018007c01680a4026011)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ab0025c040c009701010025c03f4009700f90025c03d4009700f70025c00a4009700630025c12f400970a130025c022400970c950025c185400970cb10025c14440097050f0025c1434009704d10025c142c009704cd0025c133c0097004b0037c01bc02af03ef00abc189402af04ed00abc328402af0cf300abc04e402af0a1900abc04d402af038900abc382c02af0d5700abc28ec02af09f100abc27f402af06c700abc21ec02af087f00abc1f0c02af001b00abc008402af07a700abc055c02db07a900b6c3a5c02db020700b6c08d402db06cf00b6c290c02db017b03c4404d60c2a01358276804d60c4a013580d5804d6020601358080804d6011201358658804d60a2201358287804d60a1a01358268804d60a1601358266804d61892013581fe804d6026201358668804d604620135811a8212a00df00f90037c03dc00df036d0037c014c00df03550037c1cf400df073f0037c325400df061b0037c185c00df06150037c220c00df04d10037c142c00df04cf0037c3b4400df006f009ac207c026b0a27009ac181c026b0d91009ac182c026b0139009ac059c026b0a19009ac13c4026b0ad9009ac3484026b06e5009ac1794026b09f1009ac27f4026b03eb009ac0d4c026b0387009ac251c026b03f1009ac0c74012d006f8768801be01f2006f807a801be01ee006f81b6801be06aa006f839e801be14a6006f839f801be04c6006f830b801be0b12006f825e801be1426006f8044801be192a006f8371801be0c36006f830a801be09da006f8650801be0272006f850c801be0b26006f809a801be148a006f850a801be02ce006f8305801be02da006f850d801be1476006f84f8801be1046006f81a9801be02de006f835d801be19c6006f818d801be0aee006f8037805ce0b0a017382b68287a02df061b00b7c164c02df0a5300b7c185c02df058900b7c1b8c02df026b00b7c09a402df006f00b7c287c02df056d00b7c252402df0a9700b7c2b2402df057700b7c08bc1a7d006f8529801be0c2e006f830a801be10f6006f8037805be069a016f8140805be12660d3e80b6c294c02db061b00b6c185c02db061500b6c133402db04cf00b6c348402db023900b6c1b1c02db087b00b6c1f0c02db034d00b6c24cc02db006f00b6c205c02db028100b6c24e402db0d3f00b6c09ac02db033303694059e1106016782878059e0a1a016782858059e1bd60167811982192026b061b009ac03dc026b0c95009ac3284026b0139009ac2864026b0593009ac1854026b04ed009ac03d4026b036d009ac0d54026b073d009ac1cfc026b04bd009ac284c026b0617009ac0c84026b013500b3c286c02cf0d2100b3c08e402cf0e1900b3c1b1c02cf0ccd00b3c342c02cf087f00b3c332c02cf0e8700b3c0e0402cf05c505f1404d619420135830a804d609da01358768804d601f201358044804d6192a01358441804d61476013584f8804d613fa013581a9804d6070e0135804b804d6063a01358411804d607f201358119837aa012f0a53004bc186c012f0619004bc1fbc012f028d05604012e03b6004b807e8012e01f2004b807a8012e01ee004b80148012e00c6004b80298012e0112004b864a8012e0c36004b830c8012e0c2e004b830a8012e0a22004b867a8012e1962004b84418012e09a6004b82668012e00c2004b82768012e1942004b809c8012e1432004b80258025e147e0097853d8025e07c2009783168025e07ae0097859b8025e10ae0097812e8025e1da2009786c48025e0642009783058025e165a009782008025e16660097810a8025e12a2009784c68025e12f6009783678025e1462009781c68025e00de0097850f8025e1116009786908025e111e009781178025e0bea0097850d8025e1476009784f88025e13fa009781fd8025e06a6009781c38025e063a06b48037c133400df04cf0037c21ec00df087f0037c1f0c00df034d0037c0e0400df08170037c22bc00df030d0037c160c17c5006386b58018e07c60063864d80f62009700530025c00a4009700610025c32c40097087d0025c220c0097004b0031c0f6c00c7092b0031c09bc122900618441801861446006181f68018604de03dc8025c040c009704d10025c3a5c009701f50025c0404009700f50025c03dc009704bd0025c284c009700290025c32540097061b0025c185c009706150025c32c40097087d0025c220c009705110025c142c009704cd0025c133c009704ed0025c3284009708b10025c04e4009702890025c2864009706f90025c164c009708570025c182c009706070025c180c009705ff0025c2064009708250025c326c00970a530025c244400970b370025c3b4400970b2d0025c39540097004b0030c373400c306cf0030c06c400c308f10030c273400c3039d0030c0e1c00c301490030c386c00c30b070030c286c00c30d210030c08e400c306c70030c314400c3087b0030c1f0c00c305750030c0d3400c308af040b4012e0b86004b830b8012e0b12004b807b8012e192a004b809c8012e1432004b807e8012e01ea004b80448012e0c36004b86588012e0c1e004b84418012e09a6004b82668012e099e004b81c58012e0a52004b82708012e136a004b83268012e0f12004b84408012e06a2004b85188012e05fe004b84628012e0c6a004b86658012e1a7e004b81918012e17c6004b85cc8012e0b3e004b850f8012e046e0d2e8014c014c005300890014c32540053061b0014c1864005306150014c32c40053087d0014c1444005304d30014c13340053036d0014c0d54005303690014c137c005304ef0014c00a4009700610025c17ec0097004b0031c018c00df073f0037c35ac00df00970037c059c00df05950037c361c00df006f009ac0fbc026b0b39009ac0a24026b06d1009ac3294026b0ca1009ac093c026b00f7009ac03f4026b064d009ac233c026b09b5009ac04e4026b0397009ac1e34026b09a9009ac257c026b0a19009ac000c026b0351009ac0fdc026b0a1f009ac3044026b07fb009ac0a3c175d) (ReplayFast.packedGroup 3 0x15780398055e0346015780eb8055e0b9a015784598055e071e0b988037c220c00df0d890037c2a0c00df017d0037c185c00df03210037c2ccc00df050b0037c3b4400df0a270037c207c00df06070037c182c00df0deb0037c374c00df01310037c022400df0c950037c1c7c00df07910037c003400df00090037c13ac00df03e90037c286400df09850037c348c00df03930037c090c00df0245004b4012e0052004b80318012e0112004b864a8012e0c36004b830c8012e0c2a004b84418012e0a16004b807e8012e03b6004b8025801be01b6006f8058801be015e006f8368801be07e2006f81f6801be07de006f86c4801be1da2006f8541801be144e006f80be801be1166006f827581e420097))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6f86f5801be1ba6006f8098801be028a006f830b801be06da006f8029801be06aa006f839f801be0b12006f839e801be097a006f8509801be192a006f830d801be0c32006f830a801be099e006f8534801be01b6006f8058801be015e006f8372801be07e2006f86c4801be0642006f8541801be1666006f80be801be045a006f8363801be00de) (ReplayFast.packedGroup 1 0x6f8285801be1106006f8044801be0096006f8652801be07de006f8768801be144e006f8014801be00c6006f81f6801be103e006f8303801be0c16))))
def a7 : List (Nat × Nat) := [(20,0x38802e01680a4026011), (37,0x5d00e2050418007801700b4026011), (48,0x30016207002000b8050013), (49,0xe203c418007801700a0026011), (55,0x5d00e203000f003f01700b4026011), (75,0xe203fc1f20ee06f02bc15208e), (154,0xe205041f00f007001e00e204101f00b4026011), (179,0x1abcba01c40a083800e203e01c00b4026011)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1bd83b6806f603520e9680b5c207c02d7060700b5c182c02d7008900b5c325402d7061b00b5c186402d7061500b5c220c02d7051100b5c134c02d704d100b5c12f402d704b500b5c12e402d704b700b5c133402d7017300b5c347c02d701bd00b5c02dc02d7079100b5c068c02d7065b00b5c2c2402d704f100b5c05ac03af0ad900ebc222c07cd01bd81c5806f614a601bd8029806f604c601bd8044806f6192a01bd830c806f609a601bd8268806f6099a01bd8348806f606d601bd8049806f60caa01bd844c806f6161201bd81f5806f602d601bd869b806f607ce01bd82af806f60aea01bd8569824e20127061b0049c185c012706150049c220c012704d10049c133c012704f10049c024c037b0ad900dec3214037b0d210372405ce039e08c880b7c022402df004b00b7c329402df015700b7c0fc402df03ef00b7c285402df081f00b7c181c02df060b00b7c051402df0d2b00b7c291402df006f00b7c142c02df088300b7c3b4402df0a2700b7c00a402df006300b7c0fb402df0deb00b7c374c02df013100b7c0db402df005300b7c0d5402df073d00b7c1cfc02df026300b7c325402df061b00b7c186402df061500b7c134402df04eb00b7c05e402df0a1900b7c05bc02e7019500b9c05cc037b01cf0464405ce09d6017381f7805ce0c2e017382c4805ce01120173864a805ce0c3601738441805ce0a1e01738286805ce097a01738285805ce099e017384b6805ce1d96017381c5805ce0b9a01738544805ce0336017381a8805ce001a017381f4805ce05fe01738462805ce19960173866e805ce0646017385cc805ce02e60ad880cac0614032b076d00cac07dc032b01a300cac1a7c032b00b7052d405be0c36016f82ca805be103e016f8303805be0c16016f830b805be0b12016f8044805be0c2a016f8441805be0a22016f825e805be096a016f825c805be096e016f81c8805be02f6016f80bb805be02fe016f868f805be07d2016f81c6805be05fe016f8397805be118a016f81ce805be19ba016f834f805be17f6016f82bb805be03ca016f82b6805be02de0d9680bcc13ac02f304e700bcc022402f30c9500bcc186402f304d100bcc12f402f3050b00bcc002402f3013900bcc2ddc02f3007500bcc028c02f3019d00bcc01a402f3096300bcc08d402f3017b04b6405be09d6016f8273805be0c36016f82ca805be14a6016f830b805be0b12016f864a805be0dc6016f82c0805be0ae6016f80b7805e6064a0179866f805e604760179819a805e6102a01798179805e60e5e0179814a805e6065a017981c8805e606d6017983a3805e60f22017981a6805e600e6087a80b7c15c402df057300b7c160402df061700b7c162402df061b00b7c2ccc02df016f00bcc332c02f3026b00bcc0ccc18f9016f8599805be0c2e016f82c4805be0c36016f83a3805be0e6a016f82b3805be0b3e016f8564805be1472016f866f805be04d20b3080abc01bc02af008900abc012c02af0ca500abc207c02af060700abc182c02af014500abc0fbc02af002900abc018c02af03ed00abc185c02af036d00abc014c02af035500abc1cfc02af058900abc1cf402af04bd00abc284c02af0c9500abc1b8c02af061b00abc220c02af0d8900abc0c8402af0a8300abc2ccc02af017d00abc055c02df016f00bcc13ac02f3039700bcc365402f3078900bcc296c02f3096300bcc0fa402f3035100bcc0dac02f30a1900bcc164c02f3017300bcc1b1c02f3017900cac1614032b057300cac15c4032b0c7d00cac0cdc032b033900cac332c032b0cdf00cac167c0e690179830b805e6064201798529805e604c6017982c4805e60c2a01798268805e6099e017982ba805e60aee01798132805e61a1601798746805e617320179835d805e60dca01798022805e606a6080c80b9c186c02e7059300b9c185c02e7058900b9c1b8c02e7056d00b9c161402e7088d00b9c099402e70d25039a405be06da016f8029805be06aa016f8014805be00c6016f839f805be0112016f8025805be194a016f81f6805be07de016f8037805be1106016f86c4805be1506016f80ab805be02fa016f839e805be0c2e016f8190805be1666016f8285805be1da2016f8513805be103e016f8303805be0c16016f86f5805be1ba6016f80a2805be14a6016f8131805be0b12016f864a805be0c36016f8268805be163e016f850c805be0b26016f80b9805be15b2016f8690805be0ada016f8447805be045e016f8372805be02de017986ca805e60f12017981f4805e606a201798699805e6111a0179811b805e619be017982e2805e605fa0179842f805e61cf20ac880b7c186c02df059300b7c05f402df013100b7c207c02df060700b7c182c02df008900b7c325402df06e300b7c186402df04d100b7c133c02df036500b7c05bc02f3058500bcc067c02f301dd00bcc171402f305e500bcc27f402f3098d00bcc1edc02f306a100bcc337c02f303eb00bcc0e1c02f303e900bcc0e7402f3038500bcc08ec02f302d70399405ce02620173840f805ce0c0e01738305805ce01120173830c805ce0c2e0173830a805ce099a01738267805ce09e2017380b6805ce06ca017380b7805ce03360173843d805ce0f86017381a6805ce115e03e680b7c05f402df085700b7c144402df04d100b7c12f402df04b500b7c12e402df04b700b7c1db402df05cd00b7c152402df053f00b7c31a402df0d1f00b7c01a4130d016d80be805b6192a016d830d805b60c32016d8269805b6099a016d852d805b60cc2016d805b81eda02af017d00abc142c02af088300abc3b4402af0a2700abc207c02af060700abc182c02af0deb00abc374c02af013100abc051402af008900abc325402af061500abc144402af04d300abc134402af04bd00abc12d402af04b900abc12dc02af04cd00abc01d402af01a300abc030c02af013900abc1db402af05cd00abc08c402af0a1900abc152402af0d1f00abc290c02af055d00abc225c02af065b00abc0f9c02af04f100abc221c15b1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x9381f48024e03620093817f8024e0e5e009381ce8024e0d3e009383428024e0126019580358194a02d7061b00b5c165402d7050b00b5c220c02d70a2700b5c04c402d7081f00b5c181c02d7060b00b5c294c02d7061700b5c162402d7005300b5c022402d70c9500b5c1b8c02d7061900b5c185402d7016b00cac0614032b01b100cac0654037b076d00dec3b24037b0ba700dec0d94037b01f700dec0e1c037b094700dec0fac037b0a9700dec1a7c037b06e500dec15c4037b039d00dec08e4037b0b070628405ae0262016b840f805ae0c0e016b8305805ae10ae016b8044805ae0a22016b867a805ae09a2016b825e805ae096a016b825c805ae096e016b80b5806f609c201bd844a806f61a3e) (ReplayFast.packedGroup 2 0x24e0c36009382ca8024e103e009383038024e0c160093842b8024e0a16009384418024e144e009380298024e192a0093830c8024e0c2a009382888024e19ea009382698024e09a20093825e8024e096a0093825c8024e096e009382668024e02d6009381c88024e02f6009380bb8024e02fe0093844a8024e1a3e))))
def a8 : List (Nat × Nat) := [(73,0xe203f41f20f4070030015e0a904e82000fe074038810007c02e0168080026011), (171,0x5d00e203fc18007801700b4026011), (182,0x71025807d03a01c40c20380168090026011), (183,0x5d00e203000f007501700b4026011), (185,0x7f03881ac07c03b01800b404801a), (188,0x1c404001f00f0075038814007c02d0100074026011)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3e90022c055c008b0a190022c011402df02ff00b7c05cc02df039700b7c231419b9015780448055e192a015780048055e02720157803a81c7a008b06150022c012c008b04f30022c014c008b00290022c0184008b08830022c288c008b03dd0022c098c008b00bb0022c058c008b000d0022c0fa4008b038d0022c024c008b03f10022c207c008b06070022c182c008b01450022c186c008b0a190022c05cc008b0d0b0022c011419b9000d8044800360c2a000d826980036099e000d80068055e025a0157838f8055e0346015780548055e0d3207728022c186c008b03310022c1654008b06150022c06bc008b00530022c00a4008b00610022c058c008b081f0022c181c008b060b0022c0f74008b0a530022c220c008b0a230022c098c008b06170022c1624008b04f30022c0224008b08b90022c1834008b06090022c1814008b06010022c17f4008b050f0022c1434008b04d30022c142c008b04cf0022c3334008b026b0022c08e4008b06bb0022c1b94008b03530022c27c4008b004500abc01dc02af00a500abc067c02af01bb00abc1c7c02af069900abc1dcc02af016f00abc1bdc02af078700abc003402af013100abc009c02af0cf900abc0e8c02af038100abc0fa402af086500abc21ec02af02f500abc31fc02af05c700abc303c0ea900bb8049802ee07e200bb840f802ee0c0e00bb8305802ee10ae00bb8529802ee0c2e00bb82c4802ee011200bb8371802ee0c3600bb830c802ee0a2200bb867a802ee110600bb8268802ee097a00bb825a802ee097200bb825b802ee06aa00bb805d8055e06ca015782758055e09c20157868f8055e00d2015780bb8055e02ae01858613806160e3e018581f48061606a201858004806161432018582c980616030a01a785418069e066201a7817f8069e02e601a786858069e133201a786378069e065201a7819e8069e166601a783988069e0b4201a786968069e048a01a783a58069e1cf601a78353833e2030b020b00c2c31a4130d017382c9805ce06620173817f82bd202af017700abc186402af006900abc207c02af060700abc182c02af014500abc294c02af061500abc13cc02af008900abc325402af088300abc134402af04cf00abc01d402af007300abc01dc02af01a300abc030c02af013900abc17cc02af0a1900abc050402af01cd00abc155402af05e500abc27f402af0a8300abc0fac02af038700abc0c7402dd00bb840f802ee0c0e00bb8305802ee028a00bb8529802ee0c2a00bb8279802ee011200bb864a802ee0c3200bb8441802ee0a2200bb8268802ee097a00bb825a802ee097200bb825b802ee099e00bb80ab802ee1a3e00bb846f802ee02ee00bb805d805ce1192017382aa805ce00ea0173803b805ce03460173809c805ce1432017380a0805ce0bca017384fe805ce07d6017381c3805ce063a017380b7805ce039a0a8280b7c186c02df088300b7c142c02df033100b7c1c5402df0c9700b7c0e8c02df0a2700b7c04c40ed9015780a28055e14a60157830a8055e09e6015780448055e192a015782698055e099a015781c58055e02f6015782ad8055e1a16015783258055e0c9e015783288055e0cb60157809c8055e0282015783c88055e13e2015781b58055e06a606ba8049c207c012706070049c182c012701450049c220c01270deb0049c1854012704f30049c022401270c950049c1864012705110049c134c012704d10049c12f4012704b50049c12e4012704b70049c1334012703a10049c06b4012701ff0049c2c640127009300abc05cc02af015700b7c347c02df07c100b7c156c0cc5015782688055e0c32015780448055e02e60157830d8055e11060157840f8055e0c0e015783058055e1bd6015780a28055e07420157858c8055e0b2a015780ff8055e192a0157830a8055e071a015782948055e02c6015780c28055e02ae016f81cb805be032a016f834f805be03de016f80fb805be1b2a016f844e805be02de01a781f48069e07ce01a781998069e125a0cdc80cac07fc032b015700cac0e5c032b018500cac058c032b052900cac1344032b061900cac0224032b017300cac186c032b088300cac37ac032b014500cac0e84032b0b1900cac1654032b061500cac06b4032b04f300cac3254032b04d300cac142c032b04cf00cac0e74032b00b700cac05bc032b019d00cac066c032b019f00cac068c032b01a700cac04e4032b014100cac1e44032b009f00cac0e44032b0cbf00cac07dc032b094705d0405be03fe016f842b805be0a22016f8287805be0a1a016f8285805be1d5e016f83b8805be0262016f81c8805be197e086480abc185402af04f300abc325402af04d300abc133402af0663037b4024e03fe0093830a8024e035a0093840f8024e0c0e009383058024e10ae009380448024e0c36009382888024e19ea009382688024e097a0093825a8024e09720093825b8024e09d6009382708024e112a009380378024e1a3e009381c68024e02c60093837b8024e0392009383518024e03f2009387578024e0ee20093844e8024e07d2009383d18024e0252009381c88024e07ce009384968024e073a009381f58024e19ba009386718024e04d60ab28037c325400df06190037c01a400df01cf03424012e0052004b80298012e0112004b864a8012e0c36004b830c8012e0c2a004b82888012e19ea004b84418012e09a2004b825e8012e096a004b825c8012e096e004b82858012e06da004b81aa8012e00c6004b839f8012e0e7a004b81318012e0096006f8652801be07da006f840f801be07de006f8303801be1da2006f8305801be144e006f842b801be1bd6006f80a2801be0262006f86e9801be00de009380ab8024e148a0093850a8024e07e2009380b78024e01260195850c8065600120195809c80656006e0195803a8065601460195805e80656033a019580f480656189a0195811880656069a019584998065602d6019582718065609c20195811a8347a02d7078900b5c1e3c02d7068b00b5c02dc0d3d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xa5300b7c185c02df023b00b7c011402df017300b7c171c02df0d0b00b7c33e402df0cdf00b7c0cac0e6100a981c6802a6011200a9864a802a60c3600a98441802a60a1600a98275802a6072e00a98054805be07d2016f83f6805be008a016f81d1805be067a016f850c805be144e016f8004805be02620a888054c022401530c950054c1854015304d30054c133c01530d950054c04b4015301a30054c02a402df069903b94011605fe004580b980116118a0cdc8006c014c001b00290006c0184001b004b0006c220c001b0a230006c0f74001b02630006c02ec001b01630006c0e34001b00930006c0fc4001b081f0006c181c001b060b0006c0514001b06150006c13cc001b061b0006c0034008b) (ReplayFast.packedGroup 2 0x5be0c2a016f8279805be02c6016f8054805be071a016f840f805be0c0e016f8305805be028a016f8529805be0112016f864a805be09a6016f8268805be096e016f8267805be02de0185850c806160272018586fa806160146018580ce806160dee0185834c806160746018583b9806161b1e0185809480faa02df061b00b7c0cc402df))))
def a9 : List (Nat × Nat) := [(6,0x2e807101fa0c0036010007c02e01680a8026011), (34,0x3fc1fa0f4073033417609d), (37,0x2e8071018007801700b4026011), (55,0x1c404001fc0ec06e03580f805a01a), (73,0x5d00e2030015e0a903f81e40e204001f00b4026011), (84,0x2e807101fe0fd06001d40e206c034019c08003e01c00b4026011), (93,0xba01c406002bc1520a603c81c40cc04001f00b4026011), (171,0xe201b005a02a0100074026011), (181,0x75638185f82580e405d82000fe07101f00f007603701800b404800c), (183,0x17403880ff07e83341800b8057829813607903881b00ce04001f00b4026011), (185,0x1fe0fd072833417609d), (202,0x6af2e807100fe07b03c81c40ce03e0168090026011)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4b50035c12e400d704b70035c058c00d705f30035c01a400d70d1f00354058e09e6016382698058e097a0163825a8058e09720163825b8058e099e016380b78058e10ba016380b1805c60fbe017180d68027a02df017700b7c15540ee1016382888058e0a1e0163825e8058e0cfe016383498058e02fa00988035c13cc00d700bb0035c01a400d500bb8269802ee099a00bb8270802ee0ab6064c8058c18640163061b0058c02dc0163036b0058c182c01630a530058c086401630a190058c1b44016306150058c13cc01630cb10058c21f4016308830058c134c016304cf0058c0e34016301af0058c1a64016302350058c1bdc0163069f0058c31cc0163089d0058c1a8c016301290058c04c4016303970058c205c016308290058c208c016300a90058c24bc01630ae90058c0c7401630e0b0058c1aec0163035304f8402a6125a00a9817f802a6118a0cdc8035c164c00d701ab0035c040400d704f30035c220c00d705110035c134c00d704bd0035c12d400d704b90035c12dc00d704cd0035c133c00d70ddb0035c217400d7067f0035c1f7c00d7009f0035c06b400d706130035c026400d703910035c05fc00d7017d0035c01ac015308290054c18440153064d0054c0bfc015303310054c0e5c0e5d009983b8802660f7e07aa8030c014c00c302630030c185c00c305890030c325400c300f70030c04e400c30a190030c071400c301030030c040400c300fd0030c03d400c306150030c13cc00c300290030c186400c304d30030c12f400c304b50030c12e400c304b70030c133400c304cf0030c0e3c00c301630030c05a400c301710030c01840133060b004cc205c013300990054c01a40153085d0054c1f7c0153009f0054c06cc015301b50054c193401530bb90054c0d9401530a1f0054c088c0e8d0099830b802660b120099830d802660b260099804480266192a0099830c8026611060099826880266097a0099825a8026609720099825b802660be6009981ce80266160e00998569802660e8e009982c18026606ca0099852d802661b2a0099846f802660722009980be802661052009986ed8026603e606108030c05a400c301630030c0e3c00c306170030c162400c30c950030c03dc00c301390030c286400c300fd0030c03d400c306150030c13cc00c300890030c186400c305110030c12f400c304b50030c12e400c304b70030c059c00c3023d0030c347c00c30d630030c065c00c30f370030c01a41829000d830a800360096000d827980036097a000d8509800360052000d8029800360112000d830d800360c32000d830b800361106000d828880036096a000d825c80036096e000d8285800361446000d840f8003607ba000d8030800360c0e000d830580036028a000d800680266013200a98534802a601b600a98058802a6015e00a98372802a607e200a98054802ee02c600bb80b4802ee02ea00bb868f802ee02ee00bb80ab802ee143200bb80a0802ee1c1600bb86b0802ee00e600bb80dc802ee144e00bb8363802ee11be00bb827582dd20153081f0054c181c0153060b0054c215c01530a530054c1854015304f30054c022401530c950054c186c015306190054c144401530cf50054c220c015300930054c2a0c015303310054c02ec01530bb50054c02a402df039300b7c1a5c02df03eb00b7c08a402df030300b7c1fbc02df028b0649402ee0c3600bb8198802ee14a600bb830b802ee0a1e00bb8286802ee0a1600bb81d1802ee042e00bb8432802ee060200bb864f802ee0e2a00bb8674802ee18d60d0a8054c207c015306070054c182c015301450054c220c01530deb0054c1854015304f30054c022401530c950054c1444015304bd0054c12d4015304b90054c12dc01530bb50054c02a401770391005dc05dc0177017f005dc347c017703e9005dc0e34017701a7005dc05bc030900a980a2802a60c2a00a98279802a6011200a980ab802a60ee200a980cd805020127017d0049c082c13e5000d81ee8003600a6000d8014800361106000d85118003604c6000d8030800360c2a000d80258003609e6000d80448003609a6000d8267800360176000d80b180036035e000d80068024e1506009380be8024e0416009382ac8024e0dbe009384c88024e0392009382a781dc2001b06150006c012c001b00290006c220c001b0a230006c0f74001b00530006c0184001b02630006c02ec001b01af0006c058c001b038d0006c024c001b03f10006c207c001b06070006c182c001b01450006c37ac001b0a530006c13cc001b00890006c186c001b03310006c0034015303910054c05fc015303e90054c02a40327019300d8c069c0363016f00c24069e103e01a783038069e0c1601a782878069e0a1a01a782858069e025201a780988069e07d601a784328069e067a0d8e80c9c143c0327050d00c9c142c032703a300c9c085c032709c30432406160ede018580e481e1202df061b00b7c0cc402df008900b7c325402df039700b7c270402df004500b7c0e8c02df0a1900b7c1dbc02df019d009c402a60c2a00a980d7802a602c600a981c6802a609e600a9864a802a60c3600a98269802a6099e00a980c9802a60d3200a982a7802a6014600a984c8802a6027200a981cb802a6008a0a188006c186c001b004b0006c00a4001b08830006c288c001b03dd0006c014c001b00610006c024c001b03f10006c0cc4001b05950006c098c001b00bb0006c058c001b081f0006c181c001b060b0006c0514001b0a530006c185c001b05890006c1854001b04f30006c0224001b0c950006c1b8c001b000d0054c0dac015302950054c02a402df016f00c2c244c030b012d00c2c0614034f013900d3c2864034f023900d3c1b94034f01a700d8c17340363077300d8c0e8c0363039300d8c39dc03630cf9052e4069e09a201a782678069e033e01a780e48069e0bca01a784fe8069e0dee01a781f58069e070e01a781d18069e063a071480c2c134c030b04cf00c2c028c030b019d00c2c1a640ee5) (ReplayFast.packedGroup 3 0x6190013c0db4004f03550013c0e54004f023f0013c0864004f073d0013c098c004f00610013c01ac004f02350013c1bdc004f04eb0013c02c4004f078f0013c009c02c7001f00b1c21ec02c709f100b1c287c02c70d61050d402c6011200b1810c802c6035600b1830a802c609e600b18267802c609a600b18368802c6020200b1834c802c60ee200b181c8802c6038a00b1837b802c6072e00b180d7802c6192a00b1807b802c6027200b1850c802c603ea00b1807c802c6073600b1830d802c60c3200b18441802c6016e00b180588058e0d3e016386f58058e02ce016383098058e18ee0163819e81ed200d704f30035c02ec00d701ab0035c040c00d701010035c144400d704d10035c12f400d7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x618044801860de6006181cb801860c32006186588018610fa006184418018609a2006184888018603e60a308013c0034004f0ca10013c3254004f00890013c3294004f00f70013c04e4004f0a190013c0714004f01ab0013c0404004f00fd0013c03e4004f00f50013c1b44004f06150013c012c004f04f30013c00a4004f00530013c186c004f) (ReplayFast.packedGroup 0 0x61864a8018609d60061852d801860722))))
def a10 : List (Nat × Nat) := [(6,0x2e8071018004001700b4026011), (19,0x2e8071018007101700b4026011), (48,0xba01c409d04b01e00bc03e01d40e003e01680a8026011), (73,0x7d03d01e40ec07103400f007002d), (76,0x5c02dc08003f01c40d806a034019806002e), (84,0x7e83d01cc0cd06482ec15209d), (93,0x5040f206501e00e005a013), (194,0x10007903b01d00e206e0340140070030)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6b869a801ae10ca006b8737801ae00d600b18278802c6016200b7850c802de15c600b78647802de128e00b783ac802de13f606288058c1854016306190058c0034016308b90058c1834016306090058c1814016300290058c37c401630ebb0058c180c016306070058c182c016301450058c220c01630deb0058c32a401630d650058c27b4016300db0058c189401630d7d0058c2c6401630d350058c01ac016304f10058c014c01630c010058c215c01630a7b0058c143c0163050b0058c1434016308650058c04c401630e6f0058c372c016300890058c3254016305110058c134c016304d10058c12f4016304b50058c12e4016304b70058c1334016301390058c05e4016300a30058c02f40163019d0058c192c01630e970058c08d4016304e1068f401ae0a16006b8266801ae099e006b8572801ae15c2006b8004801ae128e05da8006c00a4001b00890006c3254001b06150006c22e4001b060d0006c1824001b06050006c1804001b050f0006c1434001b050b0006c003400d705fb0035c190c00d705ff0035c191c00d706030035c190400d70c9b0035c181c00d706d10035c13b400d7060b0035c215c00d708530035c29ec00d7006b0058c189401630d590058c219401630233055a401ae0052006b845c801ae0c1a006b8304801ae0c0a006b8300801ae001a006b8321801ae0bf6006b8323801ae1936006b82ff801ae0c06006b8303801ae0c16006b842b801ae14f6006b8429801ae0c2a006b8320801ae09da006b8368801ae0112006b864a801ae0c2e006b8288801ae19ea006b8287801ae0a1a006b8285801ae0432006b8382801ae047a006b8080801ae0206006b80e2801ae0176006b8119801ae0252006b8096801ae025e006b8432801ae0c72006b8317801ae0c52006b8013801ae0c22006b817b801ae125a006b8034801ae02c6006b84cc801ae0c26006b819482d1200d3061b0034c185400d3038d0034c1bdc00d30cdd0034c0e5c1189002780e28009e0c2a002782ac8009e0dee098a8006c00a4001b00530006c0224001b0c950006c1864001b06170006c1854001b05110006c33d4001b0cb10006c134c001b04cd0006c0db4001b03550006c012c001b04f30006c0034004f06d10013c3294004f0ca10013c03dc004f00f90013c0404004f01030013c076c004f01390013c02ec004f00270034c01ac00d300b70034c02c400d301670034c0e3c00d301630034c01a402df055900b7c262c02df08dd00b7c193402df085700b7c1b3c02df036500b7c182c02df062d00b7c1b5c02df060700b7c180c10310163830a8058e09e6016382698058e09a20163825e8058e096a0163825c8058e096e016382678058e035a0163874b8058e013e0163842e81f7a00d306170034c162400d3061b0034c325400d300f70034c04e400d30a190034c164c00d301030034c03f400d300f50034c014c00d300890034c186400d306150034c32c400d3087d0034c144400d30cf50034c134400d304b90034c058c00d3092b0034c0f8400d3062d0034c244400d303310034c097400d306cf0034c2c1c00d3006900b7c336c02df026700b7c0d9402df074700b7c0d3402df0c1500b7c088402df021f0564402c6020600b18288802c619ea00b18268802c6097a00b1825a802c6097200b1825b802c606da00b18412802c60bfe00b18301802c60c0e00b18305802c610ae00b1868f802c6131600b1874b802c202cf0c9500b3c185402cf04f300b3c02ec02cf00f700b3c04e402cf0a1900b3c076c02cf01c500b3c040c02cf00fd00b3c03e402cf005300b3c022402cf051100b3c33d402cf04d100b3c12f402cf04b500b3c12e402cf04b700b3c059c02df026f00b7c206402df060300b7c181c02df060b00b7c215c02df0d1f00b7c262c02df0e9700b14059e0c36016782c98059e0c2a016782798059e01120167864a8059e0c32016786588059e10fa016782888059e19ea016784418059e09a2016781f08059e0c5a016785298059e0d9e016780348059e1d2e0167866d8059e184e0167846e8059e0be6016780308059e12560167838f8059e1462016784888059e073a016783c28059e02e6016781a88059e05fe016781cc8059e1a16016785998059e0e62016781c38059e0b42016784fe8059e1a5a016781228286a016f0a19005bc3284016f06d1005bc0e6c016f0cb1005bc21f4016f0203005bc083c016f0e7d005bc02c4016f0e0b005bc058c016f09fd005bc2444016f092b005bc0e1c192d006b8013801ae001a006b8650801ae192a006b8044801ae194a006b807b801ae0272006b850c801ae0202006b807c801ae0da2006b830a801ae0096006b8279801ae0736006b8014801ae00a6006b8658801ae10fa006b8267801ae06da006b81aa801ae035e006b8556801ae18e6006b8035802de040600b7873e802de016200b78705802de02c600b784fe802de122200b78495802de070e0c968035c003400d704cf0035c022400d70ca50035c040400d706150035c012c00d704f30035c1b4400d70aad0035c06bc00d70c730035c009c00d7061b0035c328400d70c950035c03dc00d701390035c286400d705930035c07d400d701c50035c040c00d700fd0035c03e400d700290035c014c00d706e30035c186400d70cb10035c21f400d7036d0035c0d5400d707850035c01ac016f036b005bc02dc02cf08f100b3c02c402cf016300b3c0f8402cf091100b3c24ac02cf0a5300b3c0cc402cf029500b3c08e402cf0a1b00b3c28ec02cf09f100b3c0fec02cf035300b3c0c740fdd016384418058e04de0163848b8058e1b0e03e48058c220c0163073f0058c0f6c01630d870576401ae072e006b8275801ae0052006b8044801ae192a006b830c801ae1106006b8268801ae14b6006b8379801ae0722006b8030801ae00d600b1864d802c615da00b180f980f5200d70c950035c13ac00d70a5b0035c0e4400d700890035c1bcc00d703970035c186400d708830035c134400d709170035c07cc121d) (ReplayFast.packedGroup 3 0x8570037c29ec00df01450037c220c00df0deb0037c381400df05110037c33d400df04d10037c12f400df04b50037c12e400df04b70037c142c00df03a10037c06b400df01ff0037c2c6400df07c10037c225400df006f0058c347c016306f70058c13ac016301950058c1a7c016301e70058c07ac016301410058c27f4016309470058c0d1c1211006b845c801ae0c1a006b8304801ae0c0a006b8014801ae001a006b86f8801ae1d76006b8301801ae0c0e006b8305801ae028a006b8441801ae1bd6006b8029801ae1802006b830b801ae0b0e006b830c801ae0c2a006b8287801ae0a1a006b8285801ae099a006b8312801ae1aca006b8654801ae1afa006b84f6801ae01b6006b858c801ae0b86))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6ad005bc186c016f0511005bc33d4016f04cd005bc133c016f0c17005bc2d54016f0611005bc21fc016f086d005bc066c016f038706fe402c61bda09088037c22e400df060d0037c182400df06050037c00a400df000d0037c37c400df0a190037c185400df006b0037c13cc00df00530037c300400df0ebb0037c180c00df06070037c182c00df) (ReplayFast.packedGroup 1 0x5bc143c016f050b005bc1434016f0865005bc04c4016f0615005bc13cc016f0145005bc220c016f0deb005bc215c016f))))
def a11 : List (Nat × Nat) := [(6,0x3880c001700b4026011), (19,0xeac7030e2050410007d03c81c406002d), (52,0x38817807e83901b80cd04001e40e2067), (53,0x38807801700b4026011), (55,0xe201fc07c02e0168070026011), (88,0xed61c4070830413a020), (91,0x1abcba01c407f838018208003c81c407c03000f8064026011)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2182f0800861b4a002186fb800861932002181ce800860726002181f580086142e0021830980086060607f4800ec215c003b000d000ec2c5c003b0089000ec3254003b0619000ec1854003b08b9000ec1834003b0609000ec143c003b050d000ec134c003b050b000ec1334003b039b000ec13cc003b001d0010c04c4004308650010c0084004700230014c00a400a707050029c17fc00a705fb0029c014c00d7068d0035c138400d7055b032d4014e001a005387038014e097a005385098014e0d8e0053842b8014e0c32005380338014e162e005380448014e0c2a005382888014e19ea005382698014e09a20053825a8014e09720053825b8014e099e005383528014e11fa005386488014e1a3e005387058014e02ee01568014c1854005304f30014c215c005306190014c0034005300670014c022400530c950014c144400530cf50014c12f4005304b50014c12e4005304b70014c03f4005300ff0014c02ec00530b3f0014c2efc00530d1f0014c007c00530177038f4008e0c2a002382798008e0c32002380068008e00ce0023858b8008e01120023864a8008e1172002383068008e0c12002382888008e19ea002381aa8008e1bc600238011800a60bf6002982ff800a60c8200298382800a6120a0029805d81a92004303950010c215c004308530010c185c004305110010c33d4004308090010c1ab4004305870010c0084005303630014c29ac005309bf0014c1844005308ab0309400860c36002182c8800860c2e002182c3800860d5a002184048008610ae00218429800860c32002180068008600ce00218044800860a220021826880086097a0021825a8008609720021825b800860162002186f68008619ae002182ea80086004200298004800a602ae002984b8800a602f6002980bb800a6167e0d1e8010c18640043000d0010c019c00430b170010c022400430c950010c1854004308b90010c1834004306090010c1814004306010010c17f4004305110010c33d4004308830010c13440043091b0010c288400430df70010c3244004300770010c1a6c0d49001d830a8007609e6001d81ca8007610ae001d8429800760c32001d80068007600ce001d858b8007606de001d804480076192a001d830b800761172001d8306800760c12001d8302800760c02001d82fe800760a22001d867a8007609a6001d826880076097a001d825a800760972001d825b80076099e001d81b680076047a001d85ca800761b4a001d83528007611fa001d868f800761c02001d86dd8007602ee001d84c9800760336001d80d180076034a001d80e4800761c2e001d87a9800760f72001d8309800760ed6001d82e8800760c22001d80048007606ca001d827580076001e001d800e800860036002181b3800860136002183c28008602820021843d80086071e00218321800860ba60021835480086145a09fe8006c0224001b0c950006c186c001b06190006c1854001b08b90006c1834001b06090006c1814001b08830006c1444001b050f0006c1434001b04d10006c12f4001b04b50006c12e4001b04b70006c142c001b00530006c00a4001b000d0010c37c400430e050010c3aec00430c010010c180c004306070010c182c004308570010c37ac004301450010c29ec0043006b0010c008400df0a690037c036c00df00af0037c286c00df06130037c2c3c00df0e7f0037c219400df0a190037c04c400df0ddf0037c002400df01570037c2e5400df0b770037c05dc00df06f7068f400860c2a002180358008609e60021801480086117200218306800860c12002183028008600a6002180068008618020021875d800860c0600218303800860c160021842b8008614f6002186f880086028a00218441800861bd60021825e8008614260021830d800860b220021830b800860b0e002183568008610120021804480086192a0021830c800860a1e002182868008609a20021828580086099a002182678008600de002180048008602720021801c80086008e0021805180086017a002180ce80086016e00218432800861bda002182ea8008613da0021866b800861436002185ff800860d8e0021863c800860d660021849e8008614ca002182f2800860042012f81c3804be0702012f8314804be0c72012f8174804be0b96012f8096804be03fe012f8105804be0c26012f8763804be0c22012f8195833a2025b06150096c13cc025b0c950096c1444025b04d30096c1344025b04bd0096c12d4025b04b90096c12dc025b04cd0096c08d4025b02310096c347c025b04e10096c05ec025b055b0096c05a4025b09a7047b402de117200b78306802de0c1200b78302802de005200b78006802de1be200b7875d802de0c0600b78303802de0c1600b780a2802de192a00b78037802de027200b780ce802de017a00b78051802de0c2a00b78035802de09e600b78029802de180200b7842b802de14f600b78044802de110600b78288802de09a600b78268802de097a00b7825a802de097200b7825b802de099a00b78098802de1bbe00b78108802de046200b7868f802de09c200b780bd802de0ab600b780b4802de134e08f68037c00a400df08b90037c183400df06090037c181400df00530037c003400df0c010037c3aec00df06030037c181c00df060b0037c215c00df0a7b0037c37c400df01450037c220c00df0deb0037c143c00df050d0037c142c00df0a190037c02c400df08650037c377c00df050f0037c142c00df00290037c003400df0ebb0037c180c00df06070037c182c00df050d0037c22e400df060d0037c182400df06050037c37c400df08830037c37ac00df01450037c286400df00b10037c219400df006f005bc184c016f0e7f005bc1854016f006b005bc13cc016f0053005bc3004016f0857005bc29ec016f0e05005bc0224016f0511005bc1344016f04bd005bc12d4016f04b9005bc12dc016f00b70096c287c025b083f0096c3a64025b05590096c3bb4025b0e130096c05b4025b06f70096c13841a3d) (ReplayFast.packedGroup 3 0xb170029c325400a705110029c134400a704bd0029c12d400a704b90029c12dc00a701a50029c06a400a70e170029c2cfc00a705f30029c184400a70d1f0029c073c00a70d890309400a6117200298306800a60c12002986d2800a60c82002982ff800a60bf600298288800a619ea00298352800a6162e0029830a800a609a600298267800a61c02002983b7800a6167e002984b2800a600b600298460800a60a9600298055800a61946002981f3800a6013e002983f8800a609e20a1e8011c068c004700850011c2cfc1c0100218098800860c32002180068008600ce0021858b800860112002184418008609a2002183468008609c2002180bd8008601fa0021803b80086034600218348800860eda))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x36f0010c0224004308b90010c1834004306090010c143c0043050d0010c142c0043036d0010c0d540043073d0010c3564004308650010c04c4004300290010c008400ab0d91002ac015400d705fb0035c19040bfd0029842b800a60a220029867a800a600a600298700800a60052006b807f82cfa00a708570029c214c00a706190029c019c00a7) (ReplayFast.packedGroup 0 0x4308570010c214c0043001d0010c1894004303950010c00340043))))
def a12 : List (Nat × Nat) := [(6,0x1c401700b4026011), (14,0x357871010007903880b4026011), (16,0x357871018008003880b4026011), (17,0x1d58e061c409682000e206402800c005e02d), (41,0xd5e1c40b883e410007103200bc05a013), (150,0x6af0e205c027413604001e40e205001f00c005a013)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x511002bc143400af04d1002bc142c00af04cf002bc0e8c00af0057004dc0084013709ed004dc32a401370dd3004dc0d8c0137018b004dc01bc01370085004dc002401370157004dc2de40137096f004dc05dc013708cb07584021615c60085864882b9200df03630037c007400df060b0037c181c00df06030037c17fc00df05fb0037c186400df000d0037c019c00df0b170037c1a3400df017b0037c01dc00df01570037c37dc15c5005784298015e1ad60057840f8015e14f6005781098015e1caa005786c481842003b0511000ec143c003b050d000ec142c003b0857000ec214c003b001d002bc0e8c00af00570037c189400df006b0037c219400df0dd30037c29ec00df002106b5401ae1ab2006b869a801ae1b960610802bc007400af03a3002bc215c00af0853002bc1be400af0619002bc003400af0067002bc2c5c00af0089002bc325400af0615002bc144400af0cf5002bc143c00af050d002bc134c00af04d1002bc142c00af04cd002bc13cc00af00570035c138400d7055b0035c196c00d706f30035c3ab400d7065f0035c1a6c00d709450035c1e4400d705f30035c29ec00d706110035c0e4400d7039d0035c361c00d707070035c184c00d70c2d0035c219400d709c30035c0bec078d0057800e8015e07460057842b8015e10a60057830c8015e001a005780338015e162e005780448015e0c360057830b8015e0c2a005782888015e19ea005782878015e0a1a005782698015e0a16005782678015e00ae006b853d801ae1ba6006b80ff801ae0416006b8352801ae10ca006b8309801ae0c22006b847e801ae1986006b8194801ae0656006b84cc801ae19d20c6a802bc185400af04f3002bc007400af0857002bc214c00af06f9002bc186400af000d002bc019c00af0b17002bc022400af0c95002bc144400af0cf5002bc220c00af050f002bc143400af04d1002bc12f400af04b5002bc12e400af04b7002bc142c00af04cf002bc01ac00af0ef5002bc09d400af0a75002bc0d8c00af006f002bc184400af0d87002bc184c00af08cb002bc30b400af0d1f002bc219400af018f002bc2dac00af01cf002bc242c00af0683002bc02fc00af00570042c37dc1655006f8035801be14ea006f81b1801be1dea006f813a801be003a006f842b801be0c32006f8006801be00ce006f858b801be0112006f845c801be0c1a006f8304801be0c0a006f8300801be0a22006f867a801be0a1e006f8286801be09a2006f8285801be06da006f8106801be10ca006f8485801be010a006f837d801be18d2006f80378026e155e06908042c1854010b04f30042c1864010b000d0042c019c010b0b170042c0224010b04d30042c1344010b04cf0042c016c010b08fd0042c06bc010b0c870042c027c010b05490042c0f2c010b00a7049f401ae0c2a006b8279801ae0736006b800e801ae10ae006b8429801ae0c32006b8006801ae00ce006b858b801ae0112006b864a801ae1172006b8306801ae0c12006b8441801ae0a1e006b8286801ae09a6006b8268801ae0a16006b8267801ae00d6008586c3802161cae00858541802160c8200858106802160bfe00858432802160bf6008580a28021600de0085802d80216035e0085864380216013e0085870580216014601388037c186400df000d0037c019c00df0b170037c325400df05110037c33d400df04d10037c1bec00df0c690037c055c00df05f30037c382c00df00bf06fb401ae0c2a006b8279801ae0736006b800e801ae10ae006b8429801ae0df2006b830c801ae001a006b8033801ae06de006b8044801ae192a006b845c801ae0c1a006b8304801ae0a22006b867a801ae0a1e006b8286801ae09a2006b825e801ae096a006b825c801ae096e006b8285801ae099e006b81b6801ae0c26006b8728801ae1196006b8616801ae0c82006b868f801ae10ca006b82ff801ae031e006b85b5801ae0bf6006b805e801ae018a006b80a2801ae1d16006b809c8382a003b0857000ec214c003b0619000ec0034003b0067000ec2c5c003b0089000ec3254003b0615000ec220c003b04d1000ec133c003b001d0035c29ec00d7006f0035c35ac00d706250035c13cc00d700850035c014c00d7006b004dc184c013701c5004dc06fc013701c1004dc070c01370d87004dc3694013708b7004dc17cc01370c690541402160c2a008586b5802160c4a00858279802160c32008580068021600ce0085804480216192a0085826980216099a00858270802160ab60085805d802160cc60085832d802161b4a008584a28021614b600858308802160a72008586c38021611b603f08037c215c00df001d0037c29ec00df000d0037c2c5c00df00890037c325400df06170037c185400df08b90037c183400df06090037c181400df06010037c144400df04d30037c133400df0ef50037c381400df02750037c29d400df03630037c008400df04f30037c01ac00df04e10037c26dc00df055b0037c192c00df06510037c190c00df01390037c37dc15c5006b830a801ae09e6006b842b801ae10a6006b830c801ae00ce006b858b801ae09a6006b8267801ae00a6006b8309801ae1b0e006b8308801ae0ab2006b802a801ae19b208fc802ac144400ab0cf5002ac134400ab06fb002ac31a4130d0053864a8014e0c320053830b8014e0c2a005382888014e09a20053825e8014e096a0053825c8014e096e005382678014e1326005384658347a00430a7b0010c29d4004303630010c214c004306f90010c0a24004308b106544007610ae001d842980076001a001d804480076192a001d830d800760c32001d830b800760c2a001d8288800760a1e001d82868007609a2001d825e80076096a001d825c80076096e001d828580076003a00218312800860042005386548014e1676005380c58014e1326005383088014e0d5e005382e18014e1a6a005384328014e0262005380148014e00a60055868f801560eda005584bc801560722005581ce81d6a0053068d0014c068c1931) (ReplayFast.packedGroup 3 0x9b000fc35ac003f0caf000fc29ec003f00fd000fc03fc003f0103000fc06ac003f069b000fc2cfc003f0bbf000fc17cc003f0e01000fc29cc003f0553000fc007c1ea5009b84298026e003a009b83058026e0c0e009b83018026e0bfe009b82fd8026e0c32009b80068026e00ce009b858b8026e0112009b864a8026e0c2e009b830a8026e0a22009b82688026e099e009b80108026e1952009b859d8026e0316009b84c98026e0d5e009b84f68026e06c6009b80378026e010a009b85398026e0012009b85bc8232a00af0853002bc189400af001d002bc182c00af0607002bc180c00af05ff002bc17ec00af0619002bc003400af0067002bc2c5c00af0089002bc185400af0cb1002bc220c00af))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5785a08015e104a005782c48015e162e005781b78015e06da005781aa8015e072a0057839e8015e026a005784be8015e061a0057813f8015e0e86005782c182f8a003f001d000fc182c003f0607000fc1864003f000d000fc019c003f0b17000fc0224003f0c95000fc1854003f0511000fc33d4003f04d1000fc214c003f0625000fc015c003f) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x5786588015e0c06005782ff8015e0bf60057800f8015e03aa0057843f8015e07020057843d8015e069a005782668015e099e005783e18015e102e0057830b8015e001a) (ReplayFast.packedGroup 0 0x15e01ea0057830a8015e003a005783058015e0c0e0057840f8015e09da))))))
def a13 : List (Nat × Nat) := [(14,0x6af0e200b4026011), (15,0x1c0c3880e003c00b4026011), (16,0xe061c406081e00e4070), (20,0x8003f81c40ca05001d80bc05a011), (41,0xd5e1c404001fc0c803801800bc054013), (42,0x1c0c10007d03a01980c803e01d80b4054013), (43,0x38814107003000f00710168064026011), (53,0xed61c408003e41c2011), (55,0xe2030414207103280b4026011), (66,0x2e8030414206e01f00dc06002f0150070034011)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x67002bc2c5c00af0089002bc325400af0615002bc144400af050f002bc143400af04d1002bc142c00af04cf002bc27b400af00570030c37dc00c3000f0030c321c00c300830030c02fc00c3076b0030c016c00c305f30030c078c00c305550030c32a400c3006f04254015e0746005784f68015e19620057800e8015e0c16005783038015e0c06005782ff8015e0bf6005780ea8015e0c32005780068015e00ce0057858b8015e06de005780448015e192a0057830a8015e0a220057867a8015e1106005782878015e09a20057825e8015e096a0057825c8015e096e005782678015e06da005785718015e1d6a005780538015e00120057809c8015e02ae005782788015e1d46005782708015e12de0057847d8015e0146005780e88015e19b60057845b8015e0d26005786ed8015e185a06ce8014c32c40053001f0014c18ec0053001d0014c182c005306070014c180c005305ff0014c17ec005301d50014c18640053000d0014c019c00530b170014c0dbc005300890014c32540053061b0014c185c0053087d0014c33140053036d0014c0d54005300570014c2024005306ad0014c161c005305910014c0204005300610014c01bc005302c70014c1a1c00530a8b0014c3064005301310014c1a6c0053017b0014c00a4012300770048c068c012301570048c37dc012305cd0048c286401230def0048c32b40123038f0048c359c01230b390048c16041d41006f8270801be1dea006f8658801be003a006f8305801be0c0e006f8301801be0bfe006f82fd801be03aa006f830c801be001a006f8033801be162e006f81b7801be0112006f830a801be09a2006f8267801be00de00918053802461832009186438024604ea08ac8030c020400c304e10030c186c00c305910030c32c400c3001d0030c182c00c306070030c180c00c305ff0030c17ec00c301d50030c186400c3000d0030c019c00c30b170030c022400c30c950030c185c00c306150030c134c00c304d10030c133400c304cf0030c189400c30d650030c026c00c30d7d0030c34ac00c309ed0030c2ff400c300a70030c37dc00c30c870030c01dc00c300bf0030c024400c3006103284029e196200a7800e8029e0c1600a783038029e0c0600a782ff8029e0bf600a780ea8029e0c3200a780068029e00ce00a780448029e192a00a7830a8029e110600a782698029e09a200a7825e8029e099a00a785718029e1d6a00a780048029e09e200a785bb8229a01030cb10040c00740103060b0040c181c010306030040c17fc010305fb0040c0754010306190040c0034010300670040c022401030c950040c185c010306150040c220c010305110040c1344010304bd0040c133c010300810053c1894014f0ca90053c3594014f0d7d0053c34ac014f09930053c27b4014f009b0053c0a24014f08cd0053c1b3c014f0c830053c232c014f04f1075a4026e0c4a009b86be8026e1632009b86b28026e13da009b86958026e1952009b800e8026e0c16009b83038026e0c06009b82ff8026e0bf6009b830c8026e001a009b80338026e162e009b80448026e192a009b830a8026e09a2009b80988026e0316009b80428026e0272009b80ab8026e02b6009b81c8837fa0103001d0040c182c010306070040c180c010305ff0040c17ec010306190040c0034010300670040c2c5c010300890040c3254010306150040c32c4010308830040c1344010304bd0040c12d4010304b90040c12dc010304cf0040c026c01030ddb0040c016c01030c870040c286c010300a70040c3064010301310040c2cfc010300810055c0694015700ab0057c04e4015f02350057c2864015f04f10057c3584143d00a7800e8029e0c1600a783038029e0c0600a782ff8029e0bf600a7850d8029e1dea00a780448029e0c2a00a784418029e099e00a7813a8029e14ea00a784128029e15c600a7875c8029e049200a781268029e09be00a782778029e001200a784508029e00060bde804dc144401370cf3004dc3bd40137001d004dc182c01370607004dc180c013705ff004dc18640137000d004dc019c01370b17004dc0dbc01370089004dc325401370615004dc32c401370883004dc1344013704cf004dc026c014f0c190053c09d4014f0a750053c2094014f08ad0053c137c014f0c890053c2624014f0961075c4026e0c2e009b830a8026e09a2009b830c8026e001a009b80448026e192a009b84c98026e0c36009b82c88026e0b0e009b83568026e1012009b800e8026e0c16009b83038026e0c06009b82ff8026e0bf6009b80338026e162e009b86588026e10fa009b80988026e0dde009b80bb8026e02ae009b83b68026e1432009b80428026e033e009b80d18026e03ba009b81638026e1bee009b874d8026e19a6009b84978026e06860b38802bc32c400af001d002bc182c00af0607002bc180c00af05ff002bc17ec00af001f002bc075400af0619002bc003400af0067002bc2c5c00af036f002bc022400af0c95002bc185c00af0615002bc220c00af0511002bc134400af04cd002bc133c00af036d002bc207c00af0caf002bc13b400af08ef002bc03d400af00f9002bc03fc00af0101002bc040c00af0b41002bc286400af0df7002bc22dc00af05f3002bc209400af0a1b002bc162400af0d61002bc287c00af07c3002bc21ec00af087f002bc205c00af034d002bc0e0400af0057004dc026c014f06250053c2cdc014f0cf30053c029c015f03650057c3634015f0b0d0057c1b3c015f03670057c155418c500a780448029e01fe00a7830a8029e003a00a783058029e0c0e00a7840f8029e09da00a7830c8029e001a00a780338029e099e00a780808029e116e00a783018029e162e00a781b78029e192a00a784418029e09a600a782688029e097a00a7825a8029e097200a7825b8029e099a00a781b68029e04ce00a7841a8029e136a0dda804dc185c01370589004dc185401370355004dc35ac0137030d004dc1cf401370be5004dc1d0c0137027f004dc160c17c5) (ReplayFast.packedGroup 3 0x619000dc003400370067000dc2c5c00370089000dc325400370cb1000dc1444003704d1000dc1334003704cf000dc207c00370ca5000dc328400370e7d000dc03d4003700f9000dc03f4003700ff000dc040400370103000dc02ec003708ef000dc37dc003708b7000dc17cc00370a19000dc286c00370d61000dc287c0037087b000dc21fc00370137000dc18ec00370a73000dc336c00370555000dc3d4c0037001b04824007e003a001f83058007e0c0e001f86588007e003e0029831d800a600520057802b80186103e0061873e801861d1e0061872a801861b120cce802bc0e8c00af0cb1002bc007400af060b002bc181c00af0603002bc17fc00af05fb002bc075400af0619002bc003400af))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x29864a800a60be600298429800a6003a00298305800a60c0e00298301800a60bfe002982fd800a601120029830b800a60c2a00298288800a614e600298634800a613260029866d800a60aaa0029874c800a602ae00298042827b200370615000dc007c003704f3000dc0e6c0037001d000dc182c00370607000dc180c003705ff000dc17ec0037) (ReplayFast.packedGroup 0 0xa6001a0029858b800a60c3200298268800a600ce))))
def a14 : List (Nat × Nat) := [(13,0x3880e006000b4026011), (15,0x3880e003c00b4026011), (20,0x1c0c38813a06082000cc0640168080026011), (83,0x7020e2030414202d0120078026011)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x298658800a609a600298266800a60052006180ea801860102006180308024609c2009182ad802460c9600918328802460cb60091809c802461bee009183468024615c60e0c8040c32c4010300290040c18ec0103001d0040c182c010306070040c180c010305ff0040c17ec010301d50040c006c01030e050040c18540103001f0040c13cc010306190040c0034010300670040c2c5c010300890040c3254010304d30040c1344010304cf0040c016c010308fd0040c06bc01030c870040c027c010301870040c1524010300a30040c028401030b0b0040c04e401030ae1070640186196200618014801860c760061800e801860c1600618303801860c06006182ff801860bf6006180ea8018600360061870280186003e0061800680186162e0061830d801860c320061830a8018600c2008182758020601220081802b80206014e008180408026e167a009b80a48026e1dde0ae48048c007c012300610048c1564012303970048c13ac01230cb10048c00a40123063b0048c00740123060b0048c181c012306030048c17fc012305fb0048c07540123061b0048c006c012305910048c185c012305870048c1ab4012308090048c18640123000d0048c019c01230b170048c022401230c950048c1854012305110048c33d4012304d10048c12f4012302c70048c1a1c01230091004dc3a6401370611004dc264c013701ad004dc1b3c0137067b004dc18b401370131004dc062c01370685004dc30740137039d004dc20a40137009b0055c3ab4015707910055c2864015703910055c0bfc0e5d009b80448026e0262009b864a8026e09d6009b860e8026e0ab2009b82878026e0a16009b803a8026e0346009b80af8026e0272009b83b78026e0f3e009b80db81e520123000d0048c0224012306190048c32c4012305110048c143c0123050d0048c142c0123084b0048c3064012301310048c060c012301770048c237c012301a303b640186196200618014801860c760061800e801860c1600618303801860c06006182ff801860bf6006180ea80186003600618702801860c36006182c8801860c2e006182c3801860d5a00618404801860c2a0061800f8018609e60061830c80186001a006180338018606de00618044801860a2200618287801860a1a006182858018606da006181aa8018600c2009186798024610960091802b802460d0e00918545802461832009180c18024612ae0091874f8024618ca0091863880246102e009187458024616ea00918411802461436009186f98287a00af006f002b40186196200618014801860c760061800e801860c1600618303801860c06006182ff801860bf6006180ea80186003600618702801861dea0061830a80186003e0061827980186001a006181b7801860c2e006181b68018606aa00618030802460742009180d68024611b6009184ac802461632009185ba802461006009181c78024607020091850f80246102e009180488026e13da009b85728026e167a0ae08048c0d14012302bf0048c1d240123022304b440186196200618014801860c760061800e801860c1600618303801860c06006182ff801860bf6006180ea80186003600618702801860c36006182c8801860c2e006182c3801860d5a0061840480186003e0061830c80186001a0061803380186162e0061804480186192a006182888018609a20061826680186099e006183098018600c20091836780246010200918163802461d320091867d80246163e0091850c8024619a6009186fb802461c1e0091803b8024603a60e028040c32c4010300290040c18ec0103001d0040c182c010306070040c180c010305ff0040c17ec010301d50040c006c010306150040c007c010304f30040c18640103000d0040c019c01030b170040c3254010308830040c143c010304d10040c12f4010304cd0040c01bc010305f30040c1a4c010300810048c2cf401230eb30048c3ad401230137043f402061c0a0081826680206099e00818571802061c1e0ae48037c007400df060b0037c181c00df06030037c17fc00df05fb0037c003400df0b170037c325400df00bd0037c02fc00df01390037c37dc15c50061865880186003a00618305801860c0e00618301801860bfe006182fd801860052006180ea8018600360061800f801860c32006180068018600ce0061858b80186192a006182688018600aa0061874c8018613da0061802b80186017a0061805f801860272006186fb82b8a00af001d002bc182c00af0607002bc180c00af05ff002bc17ec00af0619002bc003400af0067002bc2c5c00af0089002bc325400af0615002bc134400af05f3002bc336c00af0555002bc055c01090055846e80156039a005580ec817ca0053001b0014c38140053061b0014c1644005306170014c161c005306ad0014c3bd4005308090014c007c0053001d0014c182c005306070014c180c005305ff0014c18640053000d0014c019c00530b170014c022400530c950014c1854005305110014c1344005308530014c01bc005300570014c29cc005309930014c00a400ab0363002ac0b1c00ab0e99002ac156400a900298044800a6001a0029830c800a600ce0029800f800a6003600298702800a60c2a0029830b800a6192a0029800e800a60c1600298303800a60c06002982ff800a61dea00298037800a600ae0029858b800a600c20029801480206017e0df68037c13cc00df04d30037c133400df04e10037c26dc00df055b0037c209400df065b0037c09d400df068d053d4018610a60061800d801861c0a0061800f80186003a00618305801860c0e00618301801860bfe006182fd801860c32006180068018600ce0061804480186192a0061830b801860c2a006182888018609a20061802b8018614e6006180148018613260061805e801860c260061809c801861cfe0a18802bc214c00af0615002bc13cc00af039b002bc2c5c00af0511002bc33d400af04d3002bc133c00af08fd002bc232c00af0ecf002bc1a9414f5) (ReplayFast.packedGroup 3 0xae10042c25c4010b00390042c028c010b01d10042c21fc010b08b70042c1a4c010b013b07584020606c600818658802060a22008182878020609a20081825e80206099e0081857180206010a008186438020603c60081802d802060d260081853980206041a063a8030c006c00c300290030c0e8c00c309ed0030c0d8c00c306150030c007c00c304f30030c007400c3060b0030c181c00c306030030c17fc00c305fb0030c003400c30b170030c325400c304d30030c133400c304e10030c156c00c3064b0030c194400c301390030c37dc15c50029800d800a60c2a0029800f800a609e60029800e800a60c1600298303800a60c06002982ff800a60bf600298006800a6162e0029864a800a60c32))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5fb000dc18640037000d000dc019c00370b17000dc022400370c95000dc185400370883000dc14440037050f000dc1434003704d1000dc12f40037050b000dc133c0037001f000dc13cc0037001b0014c00a400af03a3002bc27b400af0363002bc015c00c3006f0030c17cc00c300610040c0204010b0b3d0042c0024010b01390042c055c010b) (ReplayFast.packedGroup 0 0xdc00740037060b000dc181c00370603000dc17fc0037))))
def a15 : List (Nat × Nat) := [(13,0x1c407000b4026011), (42,0x10007d03c81ac07c03c01d80b405401a)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2f8036800be1072002f842b800be10a6002f837c800be0a86002f82a2800be0a7a002f81c5800be0a22002f867a800be0a1e002f8286800be09a2002f8285800be099e002f830f800be0c46002f8017801760102005d83cd8017600ea005d81f980176010a005d85fc801760ee6005d802e802260c5a008984128022605ce0089867b802260d0e0089813a8022616020089814b802261aea008981d18022619f60089840d8022611b606248042c0dfc010b01290042c049c010b062d0042c2194010b0d010042c0be4010b07f70042c1ffc010b034b05ea401d610ae0075837c801d60a220075867a801d60a1e00758286801d60a160075803a80216025200858093802160c5a00858432802161a020db0803ac37dc00eb019f003ac020c00eb000f003ac144400eb0cf5003ac134400eb04cf003ac01d417f100818429802060df2008180c880206031a008183098020619f60081814e80b1a00eb034d003ac0dd400eb079b003ac1dcc00eb0367003ac017400eb062d003ac209400eb030b003ac09d40e89002f8301800be0bfe002f82fd800be1432002f82c9800be06ea002f842b800be10a6002f8287800be0a1a002f8285800be099e002f812b800be15ca002f8432800be1062002f8278800be09fa002f827d800be024e002f85bf800be1036002f877d800be0c4a002f8412800be005e0075814b801d61a96007583cb801d61d3a007587378184a00b708b9002dc006c00b709e5002dc180c00b705ff002dc17ec00b704e1002dc0e9400b70543002dc021c00b7001f002dc37dc00b70077002dc258c00b70a19002dc020c00b70043002dc003c00b703a7002dc1b5400b70107002dc01b400b70839002dc13fc00b70501002dc207400b7005b040f401b6059a006d816780fca00b70857002dc214c00b70507002dc184400b7001b002dc140400b7061f002dc0ddc00b70087002dc015c00b70767002dc01b400b70b1d002dc316400b7039307894015e10ae0057837c8015e0a220057867a8015e0a1e005782868015e0a16005781bf8015e0252005780938015e0c5a005784328015e068a0f02800fc22e4003f001b000fc2794003f0603000fc17fc003f05fb000fc26cc003f03a7000fc286c003f001f002bc3c6400af04ff002bc140400af0505002bc2b5c00af081d002bc207c00af0ae3076a4007e1172001f800d8007e13ca001f83018007e0bfe001f82fd8007e1436001f80438007e06de001f81d28007e0a86001f82a28007e09c2001f84d98007e09a6001f82668007e06da001f802b8007e06d6001f84dd8007e00ce001f802d8007e00de001f850c8007e003e007582c9801d604720075832d801d60c9a007583c4801d606a20075803a802060526008182be802060af2008183a8802061036008185718020613de081e803ac180c00eb02a7003ac0a6c00eb081b003ac27bc103d006f800d801be074a006f82a1801be09c2006f809c801be00ea0962802dc22e400b7001b002dc279400b70603002dc17fc00b705fb002dc286c00b70087002dc0e9400b70543002dc151400b704e1002dc0e9c00b704d3002dc133400b70a1f002dc018400b70075002dc196c00b70139002dc016c00df0a190037c206c00df02470037c2d2400df02a70037c36a41ab9006184b1801860f120061850c8018606a2006182c980186047200618123801860ada0750802dc22e400b7001b002dc279400b70603002dc17fc00b705fb002dc287c00b70a1b002dc021c00b70839002dc215c00b70853002dc26cc00b703a7002dc134400b704cd002dc0d5400b70375002dc13b400b704f3002dc187c00b70623002dc207c00b707e7002dc189400b70013002dc2b5c00b70591002dc0a6c00b70ae1002dc1a1c00b70dbd002dc0d2400b70ed5002dc1c0400b70009047c4015e11720057800d8015e13ca005783018015e0bfe005782fd8015e1436005781d28015e074e005780838015e0a86005782a28015e09c2005784d98015e0daa005782698015e09a2005782668015e06da005781aa8015e0f220057803a8015e01860057832d8015e0272005786ce8015e14320057840e8015e0b260057811c8015e003e0057850f8015e1262005781238015e0ada005781f98015e13d2005783a88015e124e005787708015e1036005782b58015e09da0057878d8207a003f0603000fc17fc003f05fb000fc286c003f03a7000fc13c4003f04f7000fc206c003f0623000fc207c003f02a1000fc2d8c1e55001b82698006e09a2001b82668006e06aa001b830a8006e0c32001b864a8006e0112001b80068006e162e001b80338006e003a001b83058006e0c0e001b83018006e0bfe001b82fd8006e0036001f86f18007e1c0e001f850f8007e09e2001f800f8015e09c2005780148015e1bee005787058015e0012005785bb8229a005304e10014c134c005304cd0014c01dc005306510014c15040f21001f800e8007e0c16001f83038007e0c06001f82ff8007e0bf6001f80068007e0036001f87038007e143e001f81aa8007e1bc6001f830c8007e00ce001f858b8007e0112001f864a8007e0c2a001f84418007e09a2001f825e8007e096a001f825c8007e096e001f82678007e003e0029850c800a61c16002986fb800a6190e00298648800a601f20029805f800a600b6002985a6800a60be60029840f800a60aaa002980588376a003f0615000fc0074003f060b000fc181c003f0603000fc17fc003f05fb000fc0034003f001b000fc381c003f0a1f000fc13c4003f0355000fc378c003f0619000fc019c003f0b17000fc0dbc003f0089000fc3254003f061b000fc185c003f0883000fc134c003f04d1000fc12f4003f04b5000fc12e4003f04b7000fc1334003f04cf000fc0db4003f0b3d000fc0024003f0139000fc055c003f0ea3000fc286c003f0b77000fc25bc003f08a7000fc028c003f00f7000fc2904003f0cdb000fc137c003f08b7000fc2d34003f0825000fc376c003f081f000fc1624003f0ded000fc16440ba9) (ReplayFast.packedGroup 3 0x7910017c1e24005f09bb0017c019c005f03510017c164c005f002f003ac188400eb081f003ac13b400eb04f9003ac179c00eb04f7003ac206c00eb0625003ac0e8c00eb0a1f003ac017400eb0255003ac219400eb0215003ac082400eb0611003ac184c00eb02a905b8401760ada005d8551834a2005f08b90017c2794005f06030017c17fc005f05fb0017c2864005f03a50017c0e9c005f06d50017c041c005f006d0017c00bc00bb04ed002ec13dc00bb081b002ec287c00bb0ae506d4400be1172002f84f2800be0c06002f82ff800be0bf6002f850c800be0b26002f81ba800be1bee002f80cf800be02ba002f8041800be1106002f86fd800be001e002f81d2800be074e002f836a800be020e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1b000fc0e94003f03a7000fc1b54003f0107000fc01b4003f08b9000fc2794003f0603000fc17fc003f05fb000fc20e4003f0857000fc214c003f0543000fc1514003f04e1000fc0e2c003f050f000fc1434003f04d3000fc142c003f04cd000fc0db4003f001f0017c37dc005f00f90017c01dc005f09630017c2864005f005b0017c1944005f) (ReplayFast.packedGroup 0 0x3f0087000fc0dbc003f))))
def a16 : List (Nat × Nat) := [(13,0xe200b4026011), (15,0x19407c02f0168080026011), (20,0x8f819407803801800b4054013), (43,0xd5e0fd06a030417809d028813c026011), (46,0x7c83501780b7050027413208c), (48,0x17402580bb04f82640d803c01800b4048011), (54,0x1aa0c5026012008a013), (55,0x3280f006002d0100074026011), (64,0x1c0c1820bc05d82e0140072037813c08002f)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9e50041c2074010704ff0041c180c010700190041c2064010703a50041c0e9c010706d50041c041c0107006d0041c17fc010705fb0041c20e4010708570041c214c010705430041c1514010704e10041c26cc0107038b0041c134c010704cd0041c37140107008b0041c00bc010707890041c0d44010700810041c19440107064d0041c01d401070ed70041c0a8c1435008182ff802060bf60081850c802060b320081827b8020609f20081827680206143e00818572802060c4a0081802e8206a00eb0dc5003ac17fc00eb05fb003ac134c00eb04cd003ac01d4010304f70040c193c0103064d0040c21ec01030ed70040c03c4010300030040c286c010303a30040c2f4c1049007582ff801d60bf60075850c801d60b32007586e2801d6074e00758269801d609a200758266801d6099e0075850f801d615ca0075878b801d61e9e0075812f801d61436007582f2801d600ce0075832683b5a00cf05ff0033c13d400cf0e390033c09b41049005b845c8016e0036005b84f28016e103a005b827f8016e0c06005b800c8016e1032005b81d28016e074e005b836a8016e020e005b80368016e0bfe005b82fd8016e1072005b842b8016e10a6005b82a18016e0a8a005b829e8016e09c2005b84d98016e0716005b82698016e099a005b803b8016e0346005b80618016e0cb6005b85028016e06d6005b800f8016e1b8a005b80458016e09ee005b827c8016e09ea005b82768016e005e005b850f8016e0c4a005b84128016e13ce005b840d8016e1432005b81368016e1ada005b862381baa003f05fb000fc214c003f04d1000fc133c003f061f000fc188c003f0acf000fc338c003f0017000fc1af4003f0d4f000fc2dbc003f0371000fc2094003f0a7b000fc13ec003f0129000fc1dcc003f0f5f000fc046c003f011d03bd4005e09a2001782678005e054a001781518005e0c260017850d8005e02a2001783e58005e002e077a800cc006c003303a5000cc0e9c003306d5000cc041c0033006d000cc22e4003309e5000cc180c003305ff000cc17ec00330543000cc1384003309b3000cc0db400330355000cc0dbc00330087000cc0064003f0363000fc007c00b70afd002dc282400b70a19002dc188c00b7081f002dc0d6c00b70505002dc012400b70963002dc286c00b70f5f002dc030c00b70dbd002dc0de400b709bb002dc28141039001f800c8007e06c6001f80438007e06de001f800d8007e074a001f81d38007e0daa001f80838007e00da001f845c8007e13ca001f83018007e0bfe001f82fd8007e1072001f842b8007e0a86001f82a28007e0a7a001f82708007e1366001f81c58007e0a22001f82878007e0a1a001f82698007e09a2001f82858007e099a001f81b68007e06aa001f81af8007e003e005b83108016e103e005b82808016e009a005b857c8016e1b4e005b86278016e06f2005b802d8019e17b2006780308019e1036006782768196a00b70603002dc26ec00b7081d002dc2a7400b700c305024007e06de001f83018007e06da001f800f8016e00b6006784dd8019e103a0067827f8019e1b3a0067806181e4200b70dc5002dc188c00b7061f002dc166400b70363002dc17fc00b705fb002dc214c00b703a7002dc1b8400b70dbd002dc2bfc00b70b03002dc286c00b70da9002dc3c5c00b7058d002dc219400b7081b002dc020400b70e29002dc246400b70821002dc22a400b70a55002dc2c9400b70613002dc3b9c00b70b81002dc0e8c00b70a7d03124007e1b8a001f83118007e06be001f81b18007e0c06001f82ff8007e0bf6001f81bc8007e189e001f86818007e01ba001f80708007e15fe001f840e8007e1b52081a800cc021c0033001b000cc0e94003303a7000cc1b5400330107000cc01b4003308b9000cc279400330603000cc17fc003305fb000cc20e400330857000cc214c003309b3000cc007c0033002f000cc286400330019002dc207400b700df002dc037400b700c9002dc184c00b70623002dc302c103d0019845c800660036001984f2800660c06001982ff800660bf60019804380066005e0019850c80066003e001981bc8006606de001981d280066074e0019836a80066020e001980368006610720019842b8006610a60019837c800660a7a001984d980066071600198288800660a1e00198286800660a1600198267800660032005b802d8019e0c420067840f8019e1b020a32802dc180c00b705ff002dc17ec00b70a19002dc164c00b706e1002dc0dbc00b7005b0033c033c00cf0a330033c3bec1e01005b82ff8016e0bf6005b850c8016e0b26005b83708016e06f2005b830f8016e0c46005b86278016e01c2005b80728016e1036005b83098016e0bde005b86d48016e19fa005b81d18016e19f6005b81a08016e143e005b83128016e0252005b84328016e10620b048017c141400dd0019800f8006606de0019800d80066074a001981d3800660daa001980838006600da0019845c8006613ca00198301800660bfe001982fd8006610720019842b8006610a6001984d98006606be0019800c800be1402002f840d800be134a002f8309800be01c2002f8311800be1816081e800cc22e40033001b000cc279400330603000cc17fc003305fb000cc0dbc0033001f000cc00bc00330a1f000cc164c0033035f000cc0de400330087000cc0e94003303a7000cc1b5400330107000cc01b400330839000cc215c00330853000cc1be400330545000cc13840033038b000cc144400330cf5000cc143c0033050d000cc134c003304d1000cc142c003304cd000cc133c0033005b000cc2b8c00330257000cc0354003300190033c039400cf08650033c187c00cf06230033c184c00cf01270033c051c00cf0cfd0033c33ac00cf0d990033c1de400cf06250033c3c4c00cf03a30033c33ec00cf019f079d4016e06f2005b83108016e103e005b82808016e09ee005b806b8016e0c9a005b80778016e0c26005b81d182b52005f06030017c091c005f02530017c28cc103d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x963000fc2864003f0599000fc38d4003f0afb000fc2c0c003f03a3000fc2194003f0bef000fc0d2c0c590017800d8005e0106001783118005e0c3e001781d28005e0a86001782708005e1172001784f28005e103a0017827f8005e00b60017852d8005e06d6001783018005e00320017840c8005e074e0017836a8005e020e001780368005e0bfe001782fd8005e10720017842b8005e10a6001782a28005e0a7a001784d98005e0716001782698005e09a2001782668005e099e001781b68005e06aa0017800b8007e1a9a001f869b8007e1626001f84128007e06ce001f84b18007e0f12001f84808007e1e56001f800f800960bca002580d080096004a072a8041c016c010708b90041c006c0107) (ReplayFast.packedGroup 2 0x3f0363000fc006c003f0623000fc187c003f08b9000fc2794003f0603000fc0064003f0819000fc0e94003f03a7000fc1b54003f0107000fc01b4003f05ff000fc17ec003f0839000fc215c003f06f9000fc150c003f04e1000fc26cc003f0511000fc33d4003f050f000fc1434003f050b000fc0d54003f))))
def a17 : List (Nat × Nat) := [(11,0x8f030417406501f00b4026011), (12,0x6501780b4026011), (15,0x5c02580c105c01940800300168084026011), (23,0x19406002d0100074026011), (45,0x96830417406501f00b4026011), (51,0xc681c5072030415e08e0420138082039), (58,0xc681c508f03901a80c105f02bc10807402080f80780300120070026011), (64,0x3b598d01a80c1046010407201c), (65,0x6082e80ca04101f00b4026011)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2f8589800be0c3e002f82fd800be1072002f842b800be074a002f81b0800be0092002f850c800be005e0057857f8015e143e0057827d8015e0006087a8024c1414009300490037400be0b1a002f82cc800be04a6002f857d800be0d0e002f81d1800be17de0a7a800fc007c005f036b0017c22e4005f001b0017c2794005f06030017c17fc005f09b30017c005c005f03790017c0064005f08190017c0e2c005f00250017c188c005f0d4d0017c2094005f036d0017c0d54005f0b130017c338c005f061f0017c0e94005f03a70017c1b54005f01070017c01b4005f05fb0017c20e4005f08570017c214c005f05430017c14f4005f04e10017c258c005f07910017c2514005f0a190017c3cac005f03770017c13fc005f06110017c0044005f081d0017c015c005f0f130017c2eac005f00e30017c287c005f0ae50017c36a41035001f845c8007e0036001f84f28007e0c06001f82ff8007e1366001f800b8007e06f2001f800c8007e1032001f81c58007e004a001f83118007e1a9a001f84128007e06da001f81aa8007e1626001f830f8007e074a001f81d38007e0daa001f80838007e00da001f82fd8007e1072001f842b8007e0a86001f829e8007e09c2001f82688007e099e001f85b78007e1a6e001f853d8007e06ce001f80948007e005e001f80328007e0342001f803c8007e0ee6001f84b18007e0236001f808e8007e1432001f87958007e0ef2001f871a8007e003e005b82c682bfa005f08570017c29ec005f01290017c214c005f05430017c0e2c005f050f0017c1434005f04d10017c142c005f04cf0017c0d54005f09a30017c250c005f04fb0017c1894005f0a1f0017c3d7c005f0cfd0017c0d84005f00110017c184c005f0b810017c3b9c005f01890017c2194005f0e6f0017c2aec005f0b030017c067c0ef10025800b8009611720025800d8009613ca002583018009600320025840c80096074a002581d3800960daa002580838009600da002582ff800960bf60025841c8009610ae00258429800960a86002582a28009609c2002584d98009609a600258266800961b8a002580738009601160025807480096005e0025832b800960cb60025850c8009614b6002581b580096004a005b840e8016e1c7e005b80668016e0492005b856d8016e1e3e06128012c1664004b03790012c180c004b05ff0012c17ec004b038b0012c1b84004b0025002dc2b6c00b70a1b002dc28d400b700d1002dc036400b70efb002dc184c00b70d0b002dc3d641dd1002581bc800960bf6002581d2800960a7a002581c5800961e36002586bd800961436002586858009601b20612800bc22e4002f001b000bc2794002f0603000bc0064002f0819000bc0e94002f03a7000bc1b54002f0107000bc01b4002f0839000bc215c002f0853000bc150c002f0545000bc1384002f09b3000bc0e2c002f04d3000bc1334002f00170012c0a64004b0025002dc371400b7008b002dc140400b7002f002dc01d400b70077002dc194400b70789002dc0d4401010025845c800960036002584f2800960c060025800c8009610320025800b800960532002582c8800960dc2002581d280096074e0025836a80096020e00258036800960bfe002582fd8009610720025842b800960a860025829e8009609c2002584d980096071600258287800960a1a00258268800960a1600258267800960c3e00258311800961a86002586a68009606e20025813880096104a0025853d80096004a005b802d8020e057e008386c08020e1436008380088020e12aa008383bd8020e10ca008381a083b9a00b7001b002dc0e9c00b708b9002dc279400b704e1002dc0e9400b7053d002dc150c00b70019002dc005c00b706e1002dc164400b7061f002dc188c00b70603002dc206400b70299002dc26cc00b7038b002dc350c00b70371002dc17fc00b70d4d002dc209400b70839002dc215c00b70271002dc29ec00b70025002dc04a400b70acf002dc1b5400b70107002dc01b400b705fb002dc214c00b704d1002dc133c00b70355002dc016c010707730041c068c010709630041c286401070f290041c38d4010705e50041c0d8c01070aff0041c163415f5005b82688016e099e005b808d8016e023a005b80c48016e0ef6005b83098016e1436005b807583602004b01290012c180c004b08190012c17fc004b05fb0012c01dc004b019f0012c258c004b07bf0012c1dcc004b0f290012c0e8c004b011d0012c2eac004b0a1f0012c2b94004b058d057d4005e11720017800d8005e13ca001783018005e00320017840c8005e0bfe001782fd8005e10720017842b8005e10a60017837c8005e074a001782a18005e0a8a001782708005e0a22001782698005e09a2001782668005e103a0017827f8005e00b60017852d8005e06d6001780418005e0c3e001783118005e002e0025802380096017e002580cf800960ca20025805c8009606ea002580128021602720085850c802160b32008580428021e010e0089857d8022615ca0089827d8022609e2008984128022613ce0ab68043c33d4010f03a30043c2fbc010f062d0043c33ec010f03450043c072c0c210085845c802160036008584f2802160c060085800c802161032008581c58021619c6008581d280216074e0085836a80216020e00858036802160bfe0085841c8021610ae00858429802160df2008584d9802160a220085867a8021606da008581aa8021606e2008580468021616260085876c802160c5a0085840d802160d92008586b78021616520085827981892004b08b90012c006c004b09e50012c180c004b00190012c2064004b038b0012c188c004b0ce30012c26cc004b0acf0012c0e94004b03a70012c1b54004b01070012c01b4004b05ff0012c17ec004b08390012c215c004b06f90012c1444004b0cf50012c143c004b050d0012c142c004b036d0012c0d54004b001f0012c0dc4004b008d0012c2c4c004b0a8d0012c18b4004b0b030012c1b24004b0d6f0012c0d2c10c9) (ReplayFast.packedGroup 3 0x8650012c13dc004b064d0012c03bc004b08510012c0e8c004b021b05f54007e1172001f800d8007e13ca001f800b8007e103e001f82808007e0116001f8028801ba002f08b9000bc006c002f09e5000bc180c002f0019000bc2064002f03a5000bc0e9c002f06d5000bc041c002f006d000bc17fc002f05fb000bc26cc002f038b000bc0db4002f0355000bc005c003f0379000fc0094003f0623000fc3534003f0b13000fc007c005f0f2b0017c3d7c005f05050017c013c00dd001f800f800be0346002f8039800be1172002f800d800be13ca002f8301800be0bfe002f84d9800be002e002f81bc800be0032002f840c800be0716002f8012800be0c46002f86a6800be104a002f81b6800be06aa))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x2f840d800be09da002f8326827ba004b0ce10012c215c004b08530012c143c004b050d0012c134c004b050b0012c1334004b0d050012c091c004b024b0012c287c004b) (ReplayFast.packedGroup 0 0x258671800960bfe002582fd8009609a60025826680096004a002f81bc800be055a))))
def a18 : List (Nat × Nat) := [(11,0xc103280b4026011), (15,0x650168074026011), (18,0x6af31a03901a80cf06002bc13e09d04201d008203c0180090040013)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x349001cc371400730aeb001cc393c007305c3001cc0bdc007306e7001cc1d5c00730af7001cc2d440073039d001cc3c2400730381001cc394c0073006f001cc180c00730e3f001cc207400730bbd001cc17fc00730e3d001cc17ec00730827001cc0d4c00730a2f001cc287c00730a1b001cc286400730009001cc13dc00730035001cc1354007306fd001cc23bc00730b8b001cc00e4008f00470038c397400e301290038c254c00e30b8f0038c013c0929006f8310801be0692006f8311801be074e006f82f6801be1016006f81d2801be059e006f81c3801be00be006f8032801be0572006f86e2801be15d6006f82e1801be05ee006f83a6801be0722006f815a801be15ee006f83ab801be0582006f8128801be0712006f869d801be16b2006f82ef801be15e6006f8302801be0c02006f82fe801be0b1e006f8028801be184a006f8492801be1436006f8490801be0c8a006f827b801be00de0071872e801c608b2007185e38114200df06230037c2bcc00df06050037c180400df05fd0037c188400df03890037c0e1c00df0d3b0037c0e9c00df05ed0037c202c00df03a50037c0b3c00df005f0037c019400df02510037c177c00df02b50037c371400df0aeb0037c2bdc00df00510037c249400df02c10037c163c00df03490037c309400df02f70037c170c00df07570037c286c00df06450037c002400df0b590037c248400df02b90037c2d4400df0f090037c394c00df03810037c1d3400df03910037c095c00df07d50037c3c6400df004f0037c30dc00df0d190037c2ea400df05850037c114c00df04570037c0d9400df02070037c06241329006581a4801961b8a0065876d8019611c6006586898019615d6006581828019605b2006582cd801960b86074c802fc188400bf0389002fc0e1c00bf0d3b002fc0e9c00bf03a5002fc0b3c00bf05ed002fc177c00bf0623002fc2bcc00bf0605002fc180400bf058f002fc0d2400bf0371002fc38dc00bf0e25002fc38bc00bf05ff002fc34f400bf0603002fc014400bf005b002fc352400bf0251002fc234c00bf02ed002fc238c00bf0597002fc339c00bf0c2f002fc30c400bf0383002fc053400bf0a7b061a4016e0bfa005b84928016e1436005b80458016e011e0efc8027c1884009f03890027c0e1c009f0d3b0027c17b4009f06f10027c0d24009f06230027c3374009f004f002dc015c00b70e2f002dc0a7c1439004f82f68013e19ba004f81c38013e0c42004f82c78013e0692004f83118013e074e004f82db8013e009e005b82bf8016e065e005b85788016e056a08e28027c17b4009f0cdd0027c16dc009f05b30027c0c8c009f06230027c1bc4009f06210027c0d24009f004f002dc0e2400b70387002dc34ec00b703a7002dc2d6400b70af3002dc181400b70601002dc163c00b70737002dc0bbc00b7005b002fc0dc400bf0e2b002fc38bc00bf0597002fc0a7c00bf0d51002fc234c00bf0283002fc15a40d81005b82f68016e19ba005b81918016e0c42005b81a48016e0b1e005b839b8016e05de005b86988016e0702005b82db8016e1a36005b83118016e0de2005b80278016e0712005b81c38016e1a76005b81d38016e16b2005b80248016e074a005b81678016e0bbe005b85798016e0c0a005b83008016e0bfa005b86e28016e15d6005b82cd8016e0dce005b87298016e0eae005b83a68016e073a005b816c8016e1a92005b86898016e1e06005b815a8016e0582005b81418016e0d82005b82b08016e0ad2005b86e38016e177a005b80288016e124a005b850d8016e1242005b85558016e123a005b83228016e0c86005b80048218200af03a7002bc2d6400af0323002bc0e9400af02cf002bc202c00af05ed002bc163c00af0349002bc371400af0c4b002bc1ce400af0a81002bc0bbc00af057f002bc2bac00af0edb002bc0ad400af0251046c40146074e005181d2801461dfe005183668014610a6005183098014602a20051845f80146105a00518082818a2009f03230027c163c009f0cff0027c0c1c009f07390027c2e7c009f02b302f1401360a5a004d8299801360a5e004d834e821520093058f0024c0d24009306150024c0e9c009303210024c3d740093087706a5400be12be002f8038829c2004b06030012c13d4004b04ef0012c279c103d001f80b281a2a00330981000cc017c10990017800d8005e074e001781d28005e1172001782698005e099a001781c58005e10720017836a8005e13ca001784d98005e09c20017829e8005e0a8a001782a18005e020e0017842b8005e0c06001782ff8005e00da0017800c8005e10320017800b8007e0c42001f830e8007e103e001f85678007e19c6001f80458007e0a02001f800f80096004a002f8026800be005e004980248013e104a004f827a8013e1202004f832d8013e06ce004f83c88013e06d60d368024c13840093001b0024c0e94009305430024c20e4009308570024c22e4009309e50024c180c009300190024c2064009300170024c18740093081f0024c26cc009306210024c2b3c0093038b0024c338c0093008b0024c1514009303a70024c1b54009301070024c01b4009305010024c007c009300250024c01340093002f0024c00440093053d0024c1344009304cf0024c3474009307ef0024c29ec0093036b0024c04a400930a5b0024c240c009300770024c046c0ef1002f8280800be0bfe002f8429800be09a2002f8267800be06f2002f82f2800be1476002f807c800be00ee002f827a800be09da002f82f3800be0f22002f8412800be1036002f81b5800be04ba002f8157800be0e46002f8309800be04de002f8103829ea004b06030012c17fc004b05fb0012c2864004b081f0012c2064004b08570012c214c004b04d30012c1344004b04cd0012c133c004b0a1b0012c0094005f03630017c313c005f03790017c0ac4005f02ab0017c0ab4005f0a470017c184c005f081b0017c13b4005f065f0017c1974005f064d0017c1aac005f009d0017c07840171) (ReplayFast.packedGroup 3 0x8190027c003c009f04f70027c28cc009f0d7f0027c177c009f0dc50027c0e6c009f0f190027c0db4009f00090027c3d44009f0b870027c3934009f00470027c206c009f002b0027c2994009f09530027c3994009f04a9043c4011e0dc2004783108011e0692004783118011e074e004782f68011e1016004781d28011e059e004781c38011e00be004780328011e05820047801c8011e05da004786888011e05720047815a8011e009e004782bc8011e0b7e004782de80a42007303a7001cc0e94007302cf001cc188400730387001cc2d640073080b001cc188c007305ed001cc017c00730065001cc095c007307d5001cc0b04007302b9001cc0944007302b5001cc0e2400730d3b001cc163c0073))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6210027c0e9c009f06230027c17b4009f080b0027c0e94009f02cf0027c0e1c009f005f0027c0194009f02510027c180c009f05ff0027c17ec009f0a1b0027c052c009f01510027c053c009f0b590027c287c009f02570027c2864009f04d50027c0e24009f0d3b0027c28bc009f00390027c0d24009f02c10027c0bb4009f0d110027c3424009f) (ReplayFast.packedGroup 0 0x9f))))
def a19 : List (Nat × Nat) := [(11,0x3280b4026011), (12,0x680278124060029013008003e011), (15,0x3ab1c0c1c807103681a405a029), (18,0x65c05f80e405c029), (23,0xd805002680f006002d014808002200e), (28,0x7141f20f0070833819a05f), (35,0x1c507c838419c0cd05d82dc0be04f), (36,0x3fc1f20e106f030416e036), (38,0x1d58d5e073), (39,0x65c0e283e41c20ce066817c09e02d), (40,0x197438a0fe06703200be01f), (43,0x7141f20e807383841bc0cd06082dc082030), (45,0x17e818209e048010406201e), (47,0x7141f20e106703340be031), (50,0x7c83901c20de06a033418a0c10500210082030)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x378165800de0b22003782cb800de0c7e0037801b800e608ba003985068116a006f0623001bc2bcc006f0605001bc1804006f0a1b001bc1914006f0355001bc182c006f0621001bc3714006f03a5001bc004c006f004f001bc2edc006f0a0d001bc049408a900318138800c61a120d108000c188c000306210000c2bcc000306050000c1804000303550000c016c000303a70000c0e94000302cf0000c202c000305ed0000c163c000303490000c3714000300010018c0194006302cb0018c35cc006305910018c2bac00630c5f0018c0bb400630d0906ba4000609aa00018311800060c4200018579800060c0a000183008000606aa0001802d800061436000182fd800060bfe0001800280006074e000181d280006059e000182f6800060bbe000182c78000606920001815c8000600720001802380006006600018000800c6072600318018800de006e005f831f8017e019a005f83098017e10a6005f83668017e1e3a005f8176835d2006f0d51001bc202c006f05ed001bc1b84006f0579001bc3d5c006f0d5b001bc09ac006f0af1066e400c60726003181b7800c60c4600318310800c615e600318302800c60c02003181aa800c600b60031850d800c60bf6003181d3800c6074a00318167800c61016003182f6800c60bbe003186e2800c61c8a00318324800c60dc200318787800c6185200318309800c608ae00318429800c6177600318366800c60c860031879183c7200030a1b0000c17ec000305ff0000c181c0003060b0000c177c000306230000c2bcc000306050000c013c000300cd0000c18fc000300010018c034c0c9100018018800060c46000183108000615e600018302800060c02000181aa8000600b600018405800060bda000182ef800061b8a000181d380006006e000181a9800060002005f84318017e0ed2005f85b38017e00060e708018c17b40063037f0018c30dc00630d0906884000609aa000183118000609ee000182ef800060c42000186e280006074a00018018800060246000180008017e15ba005f80928017e00be0120801bc3714006f0d53001bc367c006f0e4f0575400061e32000181d280006074e00018311800060c42000186e28000609ee00018039800060246000180188000609aa000181ad8000606fa00018000800de006e00758444801d613c60075802f80482006f0579001bc0e9c006f03a5001bc0b3c006f05ed001bc163c006f0631001bc20dc006f0821001bc2364006f0b5f001bc09ac19b9000180918000600620001801b8000609aa000183118000609ee00018310800061b8a000181d2800061e32000186158000600de00018000801d6023e0075826281d8a00e700310039c00dc00e704d50039c144c00e705150039c042c00e709c50039c1eec0d6d0071828e801c60a3e07648037c149400df0521049b4017e021e086a8027c188c009f06210027c2bcc009f06050027c1804009f03550027c016c009f0dc50027c0e9c009f03a50027c184c009f0a2b0027c115c009f08930027c0494009f01090027c0414009f01070027c048c009f0875076e4011e1a2a0d3c801cc188400730623001cc0ae400730a1b001cc17ec00730005001cc0e9c007303a5001cc0b3c007305df001cc2bcc00730605001cc163c00730349001cc191c007309d5001cc3b8c007300d7001cc033c0073000f001cc34540091000f826a8003e0c46000f83108003e15e6000f83028003e0c02000f81aa8003e00b6000f83038003e0c16000f86e28003e074e000f81d28003e0066000f83098003e1456000f822b8003e0026000f84498003e024a000f80828003e020e000f809183b72000b03a70002c0e94000b02cf0002c202c000b05ed0002c177c000b06230002c2bcc000b06050002c1804000b05fd0002c1884000b058f0002c0d24000b0dc50002c3c64000b03890002c0e1c000b0b590002c34ec000b005f0002c0194000b02b50002c095c000b02510002c0b04000b00390002c0bb4000b0d7f0002c392c000b0d110002c0e4c000b0d090002c003c000b00510002c3094000b09250002c286c000b09210002c2aac000b05fb0002c191c000b00330002c0014008f099f0023c011c13b1000580098001609ee00058303800160c16000581be8001615e600058302800160c02000582fe80016074a000580278001614da000584298001610b20005836680016141e000584448001613be000584f1800160bf200058002801be11aa006f845a801be11ae006f801b801be00fe006f8261801be00de0071842b82b4200df0bcd0037c299c1021004f80098013e09ee004f81d38013e074a004f81678013e0bbe004f81be8013e01e2004f87908013e01ee004f80798013e01ea004f807f8013e1112004f822b8013e15ba004f822a8013e1dbe004f84198013e1cca004f85e6824ea006706230019c13dc00670af30019c1814006706010019c17f4006706210019c3714006703a50019c3c6400670e5d0019c2fcc00670a990019c0f340067044b0019c114400670f310019c03c400670a0f0019c0014006700f30019c03d4006705f90019c1fac006707630019c2b440067011105434003e0072000f82f68003e0c42000f81a48003e0c46000f81d38003e1016000f81d28003e059e000f81c38003e00be000f80328003e0582000f81768003e1a22000f86848003e04a2000f812b8003e056a000f81c48003e1a76000f85ac8003e1b8a000f878c8003e0c06000f82ff8003e1466000f840c8003e0bf6000f85178003e143e000f850d8003e1432000f827b8003e001e0033826a800ce00de00338004800ce009e003385c3800ce1cba00338078800ce11de00338079800ce01fe00338019830ea00df06030037c17fc00df05fb0037c287c00df0a190037c135400df0a2f0037c342400df08190037c286c00df000f0037c0bb400df0dc50037c209c00df0ef70037c0c4400df0d0d0037c000c00df0d770037c2f4400df03510037c210400df0ce50037c30cc00df035d0037c00d413b5) (ReplayFast.packedGroup 4 0x4f83118013e15e6004f83028013e1436004f82fd8013e0c42004f82ff8013e0c0e004f827b8013e06f2004f801c8013e0c7e004f814b8013e0c92004f826a8013e0c02004f81aa8013e00b6004f83058013e1b8a004f81d28013e1e32004f80098013e009e0075802f801d603fa00758078801d61e4200758079801d601fe007580fa801d611120075856e801d61dbe007584bb801d61e4e007583bf801d618b60075877e801d6012a0950802fc004c00bf0623002fc188400bf0af3002fc181400bf0601002fc0d5400bf005b002fc1a2400bf0dc5002fc0e9c00bf03a5002fc2b9c00bf0611002fc115400bf0893002fc2f7400bf0125002fc042400bf0107002fc01fc00bf0123002fc366c0c6500398311800e60c4200398579800e60c0a00398300800e606aa0039802d800e60c1600398344800e61b8a003981d3800e6074a0039801c8017e0026005f80278017e1416005f85738017e0c22005f822a8017e1126005f85ee8017e0212005f80838017e00fe0db2801cc188c00730621001cc3714007303a5001cc117400730a0b022d400de074e003781d2800de059e00378311800de0c42003782f6800de101600378579800de0c0a00378300800de06aa0037802d800de00ca0037868a800de1436003782fd800de0692003786e2800de1ae600378575800de05da00378018800de0c8e003786df800de09ee003782ff800de0c0e00378002800de0bbe003782c7800de0002))
def a20 : List (Nat × Nat) := [(0,0xcba1c507c838419c0cd05f02c013c03f00f0074032011), (2,0x38a0f9070833819a05f), (7,0x197438a0fe067032014209e03f01b80bc02f00f0074032011), (24,0x8003e41e20e406803341820af), (25,0xcba1c507f03381900a104f013806001e00e8064028011), (27,0xcba1c507c838419c0cd05f02c014009e00f0074032011), (28,0x34387141fc0fc067032013c06e02f00f8076038017807803a011), (35,0x3fc1f20e407083501820af), (39,0xcba1c507f03f01c80ce06402fc13c06e02f013c09802f00f0074032011), (47,0x35787141f80e4067032013c07f03e017809e03e017807803a011), (55,0x23805b025810403a019), (56,0x4600ae04701c0080032014), (57,0xaa8111062815408a03c01c008003a019)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1383028004e0c02001382fe8004e1b8a0013878c8004e1522001380328004e1ae6001385758004e0006001381768004e04e20013872e8004e08a20013822d8004e089e0013831c8004e1e66001386b88004e020a001380838004e1b7e001384908004e1586001380fa83be2000f0a1b0003c17ec000f05ff0003c180c000f06070003c182c000f06230003c1884000f00330003c0014000f03a70003c0e94000f02cf0003c202c000f05ed0003c177c000f0af30003c1814000f06010003c17f4000f0dc50003c001c00270a910009c0acc002702b70009c019400270d730009c345400270aeb0009c39d4002706130009c28ac002704570009c1174002702710009c09d4002709250009c0424002701050009c041c002706470009c190c00270013001bc0494006f0ba3001bc36fc006f0123076e4001e1436000782fd8001e0bfe000783018001e0c0e000783058001e0c46000783108001e0066000785798001e0c0a000783008001e0bfa0007831e8001e000a000781d38001e074a000781678001e1016000782f68001e0bbe000781a48001e1b8a000780008001e00ca00078003800de1ae60037868a800de15d600378309800de07a20037822b800de089a0037822e800de05da00378791800de1c66003786b7800de021200378082800de020e00378507800de1ae200378323800de124a003781c9800de1b5e00378363800de024a0037846a800de02460edc8000c286c000305fb0000c17fc000306030000c188c00030af30000c1814000306010000c17f4000306210000c163c000303490000c0ad4000302590000c096c00030c250000c24840003000104924001e1436000783118001e15e6000783028001e0c02000783218001e0bf6000782ff8001e0c06000783038001e0c16000783108001e0066000780028001e074e000781d28001e059e000784058001e0bda000782ef8001e0bfa000781a48001e1b8a000780328001e1ae60007868a8001e15d6000783098001e14560007822b8001e089a0007822e8001e05da000780848001e020a000780838001e141e000786b88001e0062000786888001e0d8e000783238001e072600078003800de13560037801b800e6124a00398092800e611aa0039809183b72006f0349001bc17b4006f02ed001bc3444006f0393001bc17ec006f0af3001bc1814006f0031001bc191c006f0d71001bc1804006f0643001bc13d4006f03a7001bc0e94006f02cf001bc202c006f05df001bc0e24006f0d45001bc38c4006f06b1001bc2e44006f07d5001bc1914006f0a6f001bc0b6c006f06ff001bc32e4006f038f001bc0cbc006f0b8305e4400ce1436003381d3800ce074a00338167800ce1016003382f6800ce15e600338302800ce0c02003381b8800ce1c420033802d800ce159a00338660800ce04b6003386da800ce1596003385d88388a00070a1b0001c17ec000705ff0001c180c000703a70001c0e94000702cf0001c202c000705ed0001c177c000706230001c2bcc000706050001c1804000705fd0001c18840007058f0001c0d2400070dc50001c3c6400070aeb0001c0bb400070d710001c00c4000709210001c191c00070dbf0001c00cc000709250001c000c006f091d001bc1664006f0257001bc0be4006f0065001bc343c006f0381001bc0bbc006f0ce7001bc34b4006f0dc1001bc0d44006f0227001bc1604006f0357001bc2b24006f0861001bc190c006f0275001bc0c240ff90033850d800ce0bf600338302800ce0692003386e2800ce15d600338176800ce006200338323800ce01ae00338300800ce0bfa003386b8800ce12420033827b800ce059e0033813b800ce04b600338718800ce1c6600338322800ce0c8600338358800ce06a20033816d800ce044a003385e8800ce1592003381c7800ce001e003380fe800ce15ce0033822a800ce021200338003800ce13560bc88007c1814001f06010007c2abc001f06430007c1914001f05fb0007c191c001f05ff0007c3714001f00f10007c260c001f00fb0007c18fc001f0e610007c24fc1b41000383118000e1436000382fd8000e15e6000383028000e0c42000381a48000e0bda000386e28000e15d6000381768000e0062000383238000e01ae000383008000e0bfa000386b88000e12420003827b8000e0bfe000383018000e0c0e000383058000e000a000382ef8000e1e32000380008000e00be0003813a8000e04e6000380fe8000e0c86000383228000e01e2000380018003e0012000f807982112000304d50000c188c000306210000c2bcc000306050000c1804000303550000c016c00030a1b0000c0014000303a70000c0e94000302cf0000c202c000305ed0000c177c0003058f0000c0d240003000f0000c392c0003059b0000c170c00030d850000c0bdc000306e70000c1d5c0003074d0000c2d44000300650000c0e74000306450000c0e4400030f090000c0ad4000303810000c000400670af70019c00cc006f0c37001bc2ea4006f0457001bc114c006f0207001bc06241825000f826a8003e0c46000f827b8003e0c42000f85798003e0c0a000f83008003e06aa000f802d8003e1436000f82fd8003e0bfe000f83038003e0c16000f80028003e074e000f81d28003e059e000f82f68003e0bbe000f81be8003e0692000f86e28003e1e32000f85758003e05da000f86bf8003e0062000f86888003e0c8e000f81c98003e009e000f80008003e006e000f801c8003e0572000f80198003e001e0075831f801d600260075802f801d603fa00758078801d61e42007583e8801d601fe007580fa801d61112007581ce801d618b2007583bf801d606d6007584dc801d60522007582a3801d60a8a007581b981932009f06230027c13dc009f06210027c2bcc009f06050027c1804009f03550027c016c009f06070027c3714009f03a70027c0e94009f0f190027c0de4009f004f003ac397400eb045d003ac114400eb045b003ac18e400eb00f1003ac041400eb0107003ac07d41585) (ReplayFast.packedGroup 3 0x38374821a2000300050000c0e9c000303a50000c0b3c0003080b0000c17b4000305df0000c188c00030af30000c1814000306010000c17f4000306210000c0d2400030dc50000c3c6400030a1b0000c00cc000305fb0000c17fc000306030000c181c000300070000c0e84000300130000c0004000700650001c35cc00070aeb0001c000c006f02ed001bc3974006f0451001bc116c006f0639001bc3ccc006f0d71001bc3444006f0105001bc041c006f0921001bc0e4c006f0ac3001bc07d41df1001380038004e07420013850d8004e0bf6001382ff8004e0c06001383038004e0c46001383108004e0066001380028004e074e001381d28004e059e001384058004e0bda001382ef8004e15e6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x381d38000e020e000380828000e02120003872e8000e0c460003806c8000e15e6000383028000e0c02000382fe8000e0c42000386e28000e1e32000383668000e11720003845d8000e117a000384298000e1422000383088000e1586000380fa8000e03e2000380788000e1df20003827a8000e143e000382098000e0c6e0003877e8000e15a2) (ReplayFast.packedGroup 0 0xe074a))))
def a21 : List (Nat × Nat) := [(0,0x7141f20e1067033413c01e), (1,0x6b10e283f019c0ae04c01fc0dc05e027012406001f), (7,0x1978ba20d006082c015c0ac054028012208704001a008203e01e00e006000c), (25,0xe2838419a0c104f010406201e)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5e88016c0bb4005b034b0016c1df4005b05cf0016c0e4c005b054d0016c38b4005b0d790016c1b3c005b08270016c2094005b04df071d400ae0c46002b871b800ae1e32002b8310800ae1b8a002b872e800ae01e2002b827c800ae09ea002b877c800ae0696002b8725800ae05da002b81d3800ae074a002b8167800ae1016002b82f6800ae0bbe002b8579800ae0c0a002b8300800ae0056002d8312800b60c86002d86bf800b60062002d86a4800b61ae2002d813a800b61af2002d8215800b60002002d820d800b6072600068008c38dc002308230008c3974002306210008c0d2c00230e4b0008c0bb4002303a70008c0e94002302cf0008c202c002305ed0008c177c002306230008c3c64002308130008c211c002309070008c214c002306390008c184c002306110008c181c002308170008c180c002301090008c041c002305ff0008c17ec0023002b0008c03f4002301f50008c0044005b083d0016c1df4005b05cf0016c12dc005b04b90016c0e4c005b054d0016c347c005b0e2d0016c35e4005b05570016c1544005b08270016c2094005b04df03c8400ae1b8a002b8078800ae1df2002b827c800ae143e002b86b881892002308530008c241c002301c50008c076c002301f50008c20f40023077d0008c173c002309cb0008c1534002306250008c29cc002300310008c063c101d0009831080026074e000981d280026059e0009831180026006e000986a4800260002000986b880026000a000982f6800260bbe000981a480026071200098579800260c0a00098300800260bfa000982c7800261b8a0009878c80026073600098575800260b36000982e1800261b0a0009817b800260eae00098531800261b5a0009872d800261e0600098784800261a760009866e80026073a0009815a80026070200098673800261ca6000981c68002615ee000981c18002600220009872e80026153200098799800260012002b827b800ae1df2002b83e8800ae01ee002b807a800ae03ea002b86c5800ae10fe002b84a0800ae127a002b82e7800ae107a002b81ac800ae005a002b81cc800ae0fc6002b8540800ae0cee002b82db800ae020a002b8530800ae14a2048e8004c3c64001309230004c10340013091b0004c105c001300090015c00d4005707cd0015c1f3c0ebd0011831080046069200118311800461b8a0011857580046074e001182c78004605ee00118531800461e120011872980046074a0011816780046006e001182cd800461e06001182e1800460eae001186a4800460002001186b880046000a00118579800460c0a00118300800460bfa0011801c800460022002b80158010e143e0043848d8010e0bf6004383228010e0bfe004383018010e0c7e0043861b8010e0196004384758010e00860b668015c1884005703a70015c0e94005702cf0015c188c005700370015c3524005700010015c371400570aeb0015c00e4005700110015c0d240057058f0015c0bdc00570a630015c3c2400570e530015c0bbc005703810015c35c40057080b0015c166c00570f030015c1f5400570d850015c396c005702c10015c0ad4005705ed0015c3374005705c30015c1d5c005700050015c2bcc0057004f0015c28640057002b002bc16d400af05b7002bc332c00af0a6f002bc161400af0d19002bc1bc400af0283002bc0d6400af06c1002bc26bc00af0561002bc15a400af0da3061c400ae0c42002b81a4800ae074e002b81d2800ae059e002b8311800ae006e002b86e2800ae15d6002b82cd800ae1e06002b8027800ae1432002b826a800ae09ee002b86a4800ae0002002b801c800ae0022002b82c7800ae1b0a002b872d800ae056a002b857b800ae05ee002b8531800ae1e12002b8729800ae0702002b86b8800ae1016002b83ea800ae0582002b82f6800ae19ba002b81c4800ae1a76002b82e1800ae0eae002b8002800ae15e6002b8540800ae00ae002b82dc800ae1c8a002b868c800ae135e002b82c2800ae0056007583ec801d6187e007585f2801d6069a0abe8027c1884009f03a70027c0e94009f02cf0027c188c009f00370027c3524009f00010027c3714009f0aeb0027c00e4009f00110027c0d24009f058f0027c0bdc009f0a630027c3c24009f0e530027c0e04009f05ed0027c3374009f059b0027c3614009f00050027c2bcc009f06050027c1804009f05fb0027c17fc009f06030027c18fc009f0c370027c013c00eb0a81003ac015c00eb0399003ac192400eb094f003ac00ac00eb00a504ae4013e071e004f86658013e178a0642801cc188400730349001cc0e9c0073058f001cc0bdc00730a63001cc3c2400730e53001cc0e0400730623001cc0e94007302cf001cc166c00730d85001cc00dc00730e5b001cc0ad4007305c3001cc36b40073039d001cc17b400730cdd001cc0e2400730d3b001cc3c0c00730d49001cc000400730d71001cc001400730af3001cc181400730601001cc17f400730dc5001cc2fdc00730929001cc248c00730a2f001cc13dc007305fb001cc17fc0073063f001cc032c00730035001cc1f1c00730bf1001cc192400730359001cc0c8c00730057001cc16dc14a1003781a4800de1b8a00378176800de05b20037816e800de15d6003782cd800de0b86074c800ac0e9c002b03a5000ac1304002b04bf000ac0424002b010d000ac1bd40f190013807f8004e01f20013800a8004e129a0013852c8004e0eee001384768004e0ed6001381ae8004e0a4e001381ac8004e01660013861a8004e103a0013830182a6a000f0e5d0003c188c000f00d90003c0e9c000f03a50003c0b3c000f080b0003c17b4000f06210003c3714000f0f190003c0424000f00030003c18e4000f080f0003c181c000f06030003c17fc000f05fb0003c287c000f0ef90003c03e4000f00ff0003c27f4000f06950003c284c000f05f90003c2b44000f0f450003c1ba4000f0a2f0003c2964000f07770003c1dd4000f076b0003c38c4000f03590003c0d74000f09bb0003c02d41535) (ReplayFast.packedGroup 2 0xd6104600358344800d60c6600358429800d60d9a0035831c800d60c0e00358301800d60bfe003585ee800d603ea0035807e800d605da003581a5800d61e3200358259800d6096200358016800d61342003582aa800d6072600358466800d610de00358315800d61af200358407800d6071a00358187800d60e1e))
def a22 : List (Nat × Nat) := [(3,0xe283f01e20ce06682c015c09e04c01fc0dc05e027012406001f), (4,0x7141f20f0070833819a030), (8,0x1c507f03c41c20ce06681e80bc05a02b015009c03e), (9,0x1c0838a14106081fc0f606e02f013c07c030017808003e019), (10,0x38a16809401e00e006601c00c0052005), (21,0xed61c50a003c41c20ce066817809c03e), (22,0x3a01bb4bf017e09603c41c20d4066831418208404001fc0f406402f00f8078030), (26,0x1da82820fe07e03e01e20e4070835019c0cd064031418208404001e00c805e02a013807c030), (27,0x7c83841a20cd0628304082030)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1972 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1972 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1972 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1972 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1972 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1972 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1972 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1972 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1972 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1972 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1972 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1972 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1972 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1972 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1972 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1972 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1972 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1972 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1972 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1972 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1972 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1972 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1972 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1972 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1972 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1972 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1972 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1972 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1972 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1972 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1972 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1972 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1972 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1972 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1972 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1972 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1972 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1972 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1972 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1972 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1972 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1972 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1972 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1972 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1972 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1972 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1972 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1972 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1972 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1972 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1972 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1972 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1972 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1972 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1972 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1972 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1972 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1972 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1972 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1972 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1972 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1972 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1972 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1972 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1972 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1972 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1972 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1972 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1972 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1972 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1972 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1972 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1972 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1972 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1972 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1972 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1972 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1972 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1972 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1972 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1972 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1972 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1972 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1972 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1972 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1972 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1972 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1972 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1972 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1972 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1972 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1972 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1972 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1972 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1972 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1972 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1972 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1972 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1972 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1972 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1972 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1972 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1972 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1972 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1972 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1972 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1972 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1972 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1972 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1972 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1972 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1972 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1972 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1972 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1972 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1972 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1972 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1972 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1972 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1972 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1972 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1972 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1972 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1972 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1972 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1972 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1972 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1972 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1972 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1972 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1972 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1972 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1972 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1972 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1972 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1972 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1972 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<1972 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<1972 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<1972 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<1972 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<1972 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 64, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<1972 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg143 : ∀ i : Fin 64, outRef (9152+i.val)%2≠0 → outRef (9152+i.val)/2<1972 ∧ newAt (outRef (9152+i.val)/2)=(9152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg144 : ∀ i : Fin 64, outRef (9216+i.val)%2≠0 → outRef (9216+i.val)/2<1972 ∧ newAt (outRef (9216+i.val)/2)=(9216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg145 : ∀ i : Fin 64, outRef (9280+i.val)%2≠0 → outRef (9280+i.val)/2<1972 ∧ newAt (outRef (9280+i.val)/2)=(9280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg146 : ∀ i : Fin 64, outRef (9344+i.val)%2≠0 → outRef (9344+i.val)/2<1972 ∧ newAt (outRef (9344+i.val)/2)=(9344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg147 : ∀ i : Fin 64, outRef (9408+i.val)%2≠0 → outRef (9408+i.val)/2<1972 ∧ newAt (outRef (9408+i.val)/2)=(9408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg148 : ∀ i : Fin 64, outRef (9472+i.val)%2≠0 → outRef (9472+i.val)/2<1972 ∧ newAt (outRef (9472+i.val)/2)=(9472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg149 : ∀ i : Fin 64, outRef (9536+i.val)%2≠0 → outRef (9536+i.val)/2<1972 ∧ newAt (outRef (9536+i.val)/2)=(9536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg150 : ∀ i : Fin 64, outRef (9600+i.val)%2≠0 → outRef (9600+i.val)/2<1972 ∧ newAt (outRef (9600+i.val)/2)=(9600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg151 : ∀ i : Fin 64, outRef (9664+i.val)%2≠0 → outRef (9664+i.val)/2<1972 ∧ newAt (outRef (9664+i.val)/2)=(9664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg152 : ∀ i : Fin 64, outRef (9728+i.val)%2≠0 → outRef (9728+i.val)/2<1972 ∧ newAt (outRef (9728+i.val)/2)=(9728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg153 : ∀ i : Fin 64, outRef (9792+i.val)%2≠0 → outRef (9792+i.val)/2<1972 ∧ newAt (outRef (9792+i.val)/2)=(9792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg154 : ∀ i : Fin 64, outRef (9856+i.val)%2≠0 → outRef (9856+i.val)/2<1972 ∧ newAt (outRef (9856+i.val)/2)=(9856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg155 : ∀ i : Fin 64, outRef (9920+i.val)%2≠0 → outRef (9920+i.val)/2<1972 ∧ newAt (outRef (9920+i.val)/2)=(9920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg156 : ∀ i : Fin 64, outRef (9984+i.val)%2≠0 → outRef (9984+i.val)/2<1972 ∧ newAt (outRef (9984+i.val)/2)=(9984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg157 : ∀ i : Fin 64, outRef (10048+i.val)%2≠0 → outRef (10048+i.val)/2<1972 ∧ newAt (outRef (10048+i.val)/2)=(10048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg158 : ∀ i : Fin 64, outRef (10112+i.val)%2≠0 → outRef (10112+i.val)/2<1972 ∧ newAt (outRef (10112+i.val)/2)=(10112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg159 : ∀ i : Fin 64, outRef (10176+i.val)%2≠0 → outRef (10176+i.val)/2<1972 ∧ newAt (outRef (10176+i.val)/2)=(10176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg160 : ∀ i : Fin 64, outRef (10240+i.val)%2≠0 → outRef (10240+i.val)/2<1972 ∧ newAt (outRef (10240+i.val)/2)=(10240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg161 : ∀ i : Fin 64, outRef (10304+i.val)%2≠0 → outRef (10304+i.val)/2<1972 ∧ newAt (outRef (10304+i.val)/2)=(10304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg162 : ∀ i : Fin 18, outRef (10368+i.val)%2≠0 → outRef (10368+i.val)/2<1972 ∧ newAt (outRef (10368+i.val)/2)=(10368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<10386) : outRef i%2≠0 → outRef i/2<1972 ∧ newAt (outRef i/2)=i := by
  by_cases he0_81 : i<5184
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
          · by_cases he75_78 : i<4992
            · by_cases he75_76 : i<4864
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
            · by_cases he78_79 : i<5056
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
  · by_cases he81_122 : i<7808
    · by_cases he81_101 : i<6464
      · by_cases he81_91 : i<5824
        · by_cases he81_86 : i<5504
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
        · by_cases he91_96 : i<6144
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
      · by_cases he101_111 : i<7104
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
        · by_cases he111_116 : i<7424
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
          · by_cases he116_119 : i<7616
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
            · by_cases he119_120 : i<7680
              · have h := routePg119 ⟨i-7616,by omega⟩
                rw [show 7616+(i-7616)=i by omega] at h
                exact h
              · by_cases he120_121 : i<7744
                · have h := routePg120 ⟨i-7680,by omega⟩
                  rw [show 7680+(i-7680)=i by omega] at h
                  exact h
                · have h := routePg121 ⟨i-7744,by omega⟩
                  rw [show 7744+(i-7744)=i by omega] at h
                  exact h
    · by_cases he122_142 : i<9088
      · by_cases he122_132 : i<8448
        · by_cases he122_127 : i<8128
          · by_cases he122_124 : i<7936
            · by_cases he122_123 : i<7872
              · have h := routePg122 ⟨i-7808,by omega⟩
                rw [show 7808+(i-7808)=i by omega] at h
                exact h
              · have h := routePg123 ⟨i-7872,by omega⟩
                rw [show 7872+(i-7872)=i by omega] at h
                exact h
            · by_cases he124_125 : i<8000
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
        · by_cases he132_137 : i<8768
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
      · by_cases he142_152 : i<9728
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
        · by_cases he152_157 : i<10048
          · by_cases he152_154 : i<9856
            · by_cases he152_153 : i<9792
              · have h := routePg152 ⟨i-9728,by omega⟩
                rw [show 9728+(i-9728)=i by omega] at h
                exact h
              · have h := routePg153 ⟨i-9792,by omega⟩
                rw [show 9792+(i-9792)=i by omega] at h
                exact h
            · by_cases he154_155 : i<9920
              · have h := routePg154 ⟨i-9856,by omega⟩
                rw [show 9856+(i-9856)=i by omega] at h
                exact h
              · by_cases he155_156 : i<9984
                · have h := routePg155 ⟨i-9920,by omega⟩
                  rw [show 9920+(i-9920)=i by omega] at h
                  exact h
                · have h := routePg156 ⟨i-9984,by omega⟩
                  rw [show 9984+(i-9984)=i by omega] at h
                  exact h
          · by_cases he157_160 : i<10240
            · by_cases he157_158 : i<10112
              · have h := routePg157 ⟨i-10048,by omega⟩
                rw [show 10048+(i-10048)=i by omega] at h
                exact h
              · by_cases he158_159 : i<10176
                · have h := routePg158 ⟨i-10112,by omega⟩
                  rw [show 10112+(i-10112)=i by omega] at h
                  exact h
                · have h := routePg159 ⟨i-10176,by omega⟩
                  rw [show 10176+(i-10176)=i by omega] at h
                  exact h
            · by_cases he160_161 : i<10304
              · have h := routePg160 ⟨i-10240,by omega⟩
                rw [show 10240+(i-10240)=i by omega] at h
                exact h
              · by_cases he161_162 : i<10368
                · have h := routePg161 ⟨i-10304,by omega⟩
                  rw [show 10304+(i-10304)=i by omega] at h
                  exact h
                · have h := routePg162 ⟨i-10368,by omega⟩
                  rw [show 10368+(i-10368)=i by omega] at h
                  exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<10386 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<10386 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<10386 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<10386 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<10386 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<10386 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<10386 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<10386 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<10386 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<10386 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<10386 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<10386 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<10386 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<10386 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<10386 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<10386 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<10386 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<10386 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<10386 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<10386 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<10386 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<10386 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<10386 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<10386 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<10386 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<10386 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<10386 → wantedMask (newAt (1664+i.val))=get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val)<10386 → wantedMask (newAt (1728+i.val))=get4 s23 (1728+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val)<10386 → wantedMask (newAt (1792+i.val))=get4 s23 (1792+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val)<10386 → wantedMask (newAt (1856+i.val))=get4 s23 (1856+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 52, newAt (1920+i.val)<10386 → wantedMask (newAt (1920+i.val))=get4 s23 (1920+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1972) : newAt i<10386 → wantedMask (newAt i)=get4 s23 i := by
  by_cases he0_15 : i<960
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
    · by_cases he7_11 : i<704
      · by_cases he7_9 : i<576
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
          · have h := newPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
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
          · have h := newPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
  · by_cases he15_23 : i<1472
    · by_cases he15_19 : i<1216
      · by_cases he15_17 : i<1088
        · by_cases he15_16 : i<1024
          · have h := newPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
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
      · by_cases he19_21 : i<1344
        · by_cases he19_20 : i<1280
          · have h := newPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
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
    · by_cases he23_27 : i<1728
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
      · by_cases he27_29 : i<1856
        · by_cases he27_28 : i<1792
          · have h := newPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
          · have h := newPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
        · by_cases he29_30 : i<1920
          · have h := newPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
          · have h := newPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
