import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
  let v : Nat := (if page < 15 then (if page < 7 then (if page < 3 then (if page < 1 then 0x32f91474fb4cc6968900b2b265bf9684e8622448c0487cf7496fa5b1968259495cd13b96c259f964e58395c832e3fee59e964a58295c42a93aace9f2e0a591960657095bcac40c7c31d2af256e22b08ab07144d806ac2fa132c4c2069c2f00f4c3c10f0010c0b842ad0a9829b0a5c107 else (if page < 2 then 0x42c50c058a50b45f390be42f56276000fbd3ef0fc53f225e497125b7969e58a33d0cdd5a50bd858817095d18a5b29aca5a5738a6329955cb1d255c61d315c01d3967b1d215c5571161213b44ec58543390ac555255e415a055a5db97565cb97065b4968e587489521d333515832c92f9 else 0x705dfe36bd5ede6bc5ed56bbded174b1d2b7001d1d6b51cb16895a2272a1bee6fb5b9c6e3da19685da166851a136b19518546660c981e5e8976a5d297225bb96ae606979d755503a5e697425b996a658c4c253174c6972d98125e5973e5a848bd7f34595178459117c5aa96a45a9a565)) else (if page < 5 then (if page < 4 then 0x55ad5756a09a8190d20f254ee0c78a460c383522998c3229f8319fce4ec93b65079423506d4267afd32a4cb93274ca53287889e39791a1d374c1cb78875c328891c308885c2e887e21e6e8a1546e85ba46c361896c2db0885f604080620177c19d257b71d247fa5ea27f89feb7065fe7 else 0x8ebe50a8e8a3ae8eca55b8cca33b8cfe4f58b8e2ad95324ab89f24af9522201880220a91ea47d882e47c839e4bb820608b81fa49f824a08f81fdfb591e1fbd7ec647091ca4ed91a5e6a91b2493919dd16593d659594dd33920dc3a70e5c3770da4819201b146c4db119145b10913e44e) else (if page < 6 then 0x144450e143450c142050513d04f3544242b55198ab629d89a620187c617d85a611981960318055fed7ef5f617b05db17595d3d7405cb97125b995da52b124046090c34048fd13af0e6436f0cf72b588cf213876e13bc3e20ce82b5057a526907242294a252a957651f944e514957e3a3 else 0x170c5c217045c016fc5be16f45bc16ec5b81684590163c58e163058b1628588160c58215fc57d15f057a15c857115c056f15b856d15b056a158c55b153454c152c5491520547151854514f053b14cc53214c453014bc52e14b452c14ac52814985251480519146051714585151450513))) else (if page < 11 then (if page < 9 then (if page < 8 then 0x612500f3add7e95f9d7cc2b5174823397061f61452429d3ce4dd8a543eb0a4c3e992c9398c842211d37b494414a3958e53051ce5120fc12f20ec12e20e4105042e64598f14db533d4cd52bc5e217845e0177c5de17685d917605d7174c5d217445ce17305cb17285c917205c717185c4 else 0x921a4859411eeb91664587ba64ec7aa9eac9116444936a4dd9365541550a07181563cc81c23798181f9b87d23698c19f9187b5e8b8585ea47a9e15c8bca2f069c215969ba15569b6153691dea36915e9f6911e9c70cdaf66bcdaca6b21ac569bda466899a246869a186845acb683184c) else (if page < 10 then 0x4f197a05bc56745f797c75f1960e5ff97fd016d5bc61e63f659a23764f263034b0d8a56256643990a63b98ea63998de63698d663498ce63298c662e00d5d056ae1d0692b247b217513691a9135217cd6e0da8e7c52124e3938a536956a22e88b6191916a449912253f94ce52f7fe6488 else 0x1669bf642a408d8ed62f7509cf9b82be2701214fcb8811fca52657b798fd576729cc8f6a8617385b9bf8743dd036358d8b00bdc6685ac372424da5f00f9f7745bd1e45ee0fd437008905a7d44829e548841d50b998f5168000cd85698dbda6ad8dc41e5478a2090828448506b3d3550c)) else (if page < 13 then (if page < 12 then 0xdac1fd69e63ad8d423b08d51e9779f9c508a05eca931dd3c71563f98f1dd3e6835d5285da14d7259bdc7545d4e6dbdb708d6dfdc7bedef609aa006736dd0285b22d16dcdb3562b5d478f9dce2735daba8671d57923dc7a84fd8d76ec22366291a875d9a21399181be9099441012d16e else 0xdc5c516a2621b54f0e2239e8e6f41e426438389aa4d44344228089c3fc1a0385dcde19459b5d742639a8e303a686cdfc66ab19c66f056ca48609a8285c7e047d47f9334c32c6aedcda25cd5ff0104d6b35a4e2d097839f51fd48110d044b4815214482120a10a449407cc23408b8364) else (if page < 14 then 0x512df285a7a3517dd9a5c7ac9ce62864a28289ce0b69997b590c56a35b9da06727207d1f6e64751ca05869e9a8038fccfa1c1d6ec5be234e5a356895008d4d21b886574fc1ee09d906c3d3912254355bd59d560f41b4f4f543912357cc24e0c58c961fb4a8227896eb5c6a38784fa3b3 else 0x7c02450cad0770c2445811a841310c8e368f7205d425d6ac64906c9082568a8d55a5a26c94797b1975b4bc2395220983b27b8a045eda17a990088538cd7e450e544610a1e292d056fa6d5cf583acceb209fd00c179579e0dd42815a3226233a96f7474d7be7dea2937e1217283555a6)))) else (if page < 22 then (if page < 18 then (if page < 16 then 0x5ef147703057bd5a757bb27b51d428691535cc4d0e2a78f771fc109c86542c2046013f7e610871bcc1ea1110fdb0e103820e0c1ce7194e1b38687ec4fed09b58860d76964ce9834232b27ccf6209b9b54896db6262461fa177053616cc54e1471eb643ece0d321118e2b2844e12c037d else (if page < 17 then 0x93ae2a094e5e9654540eb33e4502216053f3594e5935ce0dc8fd4f015a845e652d54c5268cc79374cdd42fb18ba85286d53e0d204726e05a1ed85f32858d5e336645d5f656856d541616a2d494851d67f0e1d71513b8a6a7a349e37be883011fa4e5336809259b4e280e9cd0f2878fa2 else 0x5e1149a8220f7802844487411b291b64d951a041df5b6d8de3e4a1cc6d4c20a1b916dd70923bc45299be6df5cce646d91c6df9a99646590564798b154f56f951823e8476c9b3886226f59dcfca27ece65225d76f42ddfd47a2822a73b85d650f241d60f5c998b4cd6d05717b265a87eb)) else (if page < 20 then (if page < 19 then 0x86dc8c95c6c3418ff454a36d583a5c4dd1a4720a60722023d98f97dc13c80d310f124635c449e59104b13538c7f107820711e52d54b9a3e18f80c9844e837c0e0437f473813545199ab20f42151a88e7229a21425a21e7f71349b93d8209142e89cb5b69b04275cf8d41f86617b060bd else 0x8ac590773bde82664e4b586024c261224b683aa4c393e22aa838e4d294b0eea8cd1fd5883525679121bd69a853a890a145165c6a03fa19ef4de42368789d49516599586d9c101484a1c7a51fc38749c407ecce7e13fd9ae73652416374fb34238ac093dd52654b859884f15295a1962c) else (if page < 21 then 0x338a3830b2163954a152f1664e6748ada098e34ce7751045f98ac35b3f1ccf633311e30029d190f918f946057d38bb033e02385e32a4a55e8d08ec276058268f6165a89463d77c59f478f55f4354c165566b22767b0978b8a8e4ba67220ae523652771b4d8394a60347f05f0c8bbe4d5 else 0x5e70faa42455c359cc073514d664646986722616344d1d4a76a295628e014900874213670a06e80855631ff1c6017ae04f29853e0488d818516183e4ef0ecf028c5061324cee02415258058f0456e22eb599e0a219f85e48d85ae666dda7c531a337663159e745dc5b7044bb05f5d68e))) else (if page < 26 then (if page < 24 then (if page < 23 then 0x291449b33d4ce00c4916700060d9689c27b7b9d1ee777d18d6f74e3b3425330366c87c014dbc96839a9e36e0db06d1db7b36e81368901a778c690287e2de93811d9b80d98d0a3510d5a5b71fc83ac49f48d3634c59f1f6204f82ca127130f0ad9ec46efd527545d51a91cc4e4108c5d4 else 0x173d08a3b219c93a3558a08b0ef00af153646f8370868119c8544d1e544c44d461931959bd342866cd707844de9457cce34890aa2291083232b414f32b95141180cab7f44f9e67b446732a91bc42111e2470509f47e8d43470146d4ea8d158304a2267aca474690a1f28840c327c1521) else (if page < 25 then 0x357597a164d1ab165459465b0a254648d647a45f21320435a894c6fd05e435f880ce2e6de4bd51658d14469d3a64a361d0438159a4f505b954b4d7e35f262f507d51f025483144ac60e50a11a543121bb516c5a746b151d8a5d53189052cc0aa04828a54f977c045a4176cd7a73e552a else 0x14f830a7f34f663095e733d591c3875ca3c16a06ef3ec51ae6bf522a5b79495809dd0b69b239f692922648891c4488453548a122716993f148a660e54ce15254fcfb0463065966913d969d8cbd01bd1886af8ccf3ee0c943898d7f1aa5f307e4df2238f051e32b1511823408015405b5)) else (if page < 28 then (if page < 27 then 0x742932448e51bb4ad061492d046d033a1f9121c862449848938c537854b1f7d78f4cd417c93f07305f0b8089f343efe03b2924cbc2eed15c606a3115a1071d5449f59546c61a4cde32728191973354fb46db48c24ce8cb64b811904ced191463d524525cfb64881a3f82c05ba6bf8cf3 else 0x8c980968a6d49103460237cb809715440ca460ca0c3e2007d3ed449d01993d864b4a265920d5c3458d3d44940cd5188d725abd86929211761be90aa46f404d1281bd608642c928751bf54e164508881511edd196428048046a11a946998fc66752b087a1523596c6858c35f4063f427a) else (if page < 29 then 0x54d566534d846681b56fd525a3f043191c64e20d0846d8c9581184375ac15225aed5204250fd934007f34960d398d05a6981449e437ed0893861f83668df82324df2a8071fcb7f41f527c9201a5af609654794936cf02c1812506a82ecee18090edf816de8444a515b46aa1f5455553e else 0x99351b8526200f27d9198465597b496413854d148f518551c8111faf1d191c252491ad825126a44ba34f81491b754e9f9954dcf00660e0436af553981799f0697518b3e3cef1667a0196e29b8946e55167d0a067292a02081cd52b54c945a467519e4dddf3b46e8cce)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 15 then (if page < 7 then (if page < 3 then (if page < 1 then 0x4879c4a7f94cb89575c4d957655d957421717e655d6fac5ee957655d957655d19b0357957655d957655d0d3d8a1957655d0ad5d549575ce27e5655d9575bcb7f506523308f353e7e55d95740a333046c017f99459575f349574f29552902e00017c20d39ce843204010abc69144b944b else (if page < 2 then 0x78b655d957596e957655d9575f2b7cde55d9574f4c957655d957655d957655d957655d7b8255d7cca55d957655d957655d9575666957655d9574c61957655d957655d957655d40f655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d079d12f else 0x7cc655d77ea55d9575c4e957655d957655d957655d957655d957655d9575f30957655d957655d957655d957655d957655d957655d957655d6b3a55d957655d957655d9575c117cedfdc957655d957655d957655d9574071957655d957655d12aa55d7a7655d7b71e5c957655d957655d)) else (if page < 5 then (if page < 4 then 0x957655d957655d4d7e55d61ca55d957655d891255d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957596c957655d957655d77e255d9575ec0957655d957655d9575f547b6255d957536677e655d9575e32957655d9575e2e else 0x957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d434a55d957655d957655d957655d8e0de2c957655d957655d957655d957655d957655d) else (if page < 6 then 0x957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d else 0x957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d))) else (if page < 11 then (if page < 9 then (if page < 8 then 0x957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d else 0x957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d) else (if page < 10 then 0x957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d else 0x957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d)) else (if page < 13 then (if page < 12 then 0x957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d else 0x957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d) else (if page < 14 then 0x957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d else 0x957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d)))) else (if page < 22 then (if page < 18 then (if page < 16 then 0x957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d else (if page < 17 then 0x957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d else 0x957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d)) else (if page < 20 then (if page < 19 then 0x957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d else 0x957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d) else (if page < 21 then 0x957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d else 0x957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d))) else (if page < 26 then (if page < 24 then (if page < 23 then 0x957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d else 0x957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d) else (if page < 25 then 0x957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d else 0x957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d)) else (if page < 28 then (if page < 27 then 0x957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d else 0x957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d) else (if page < 29 then 0x957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d else 0x957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d957655d)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 15 then (if page < 7 then (if page < 3 then (if page < 1 then (0x10407e03700fc101f80dc05ffc08203f01dc101f80ec03f3b08fdd81ec07602bbb01d80ac03737096cdc23f3605b01d807c03801b80c804d3605b01d807c03801b80c802d6e037013805e040e2041018c101880b40532f096cbc2532f08fcbc23b2f088c101f80c405f2d094cb423f2d08ecb42332d088f602d015802fb01780b40572908fca423b2908cca4223a4052025004e701b80bc04fb80bc052027c202100f80763e11d8f84663e1118e8446d80ec03e01bec03e01b005f601d00d802fb00f807403719088d700f806402fb807c032017f806402e0079e02f00f803ef00f803c00f3c05e00f005cf017804401f7807c02200fbc02200f003fc02200f005cd016807401b3403a011006da01d0088037a0110068017a011006802f481240520099202900c8026480a402200992019008802648064012005,0x9cd099f09710943091508ff08d008a1088b0875081107ad077e074f0721070b06f506df06c906b30685066f06590643062d061705ea05bd05a70591057b05650537050904dc04ae04980482046c0456042803fb03ce03a1038b035d0330030402d602a9027b024d022001f301c70199016b013e011200e600b8008a005c002e0000) else (if page < 2 then (0x3881b409a02dfa07103680b7e81c40da04de206d03280b7e81c40da065fa06d03580b7881b40d602de206d0358137e81c40da06bf206902480a7881a4092029e206903280a7881a40ce029b08506c212db084a6c211fb08467f81840be01fc205f027807ff81840be04fc205d0268077e81840ba04dfa06102e8157e81840ba05bf20590248067c81840b2019c20590248067c81840b2049c205902a8067081640ae019c205902b812708144092011e206102881270814409a011c205102681270814409e011e2061028813e8813c092011e205102781270814409e049e205102781373c0de04f007e7817c09e00fda05d02881375813c09600bd2049022802748164092045ae04f024811f140aa045002e2812408a005a084ee82137a084be8212da084a68211fa0846704102041018e0810407e031fe04101f807ff810407e02f8203f017807ff810407e037,0xa660a380a0a09dc09ae09800952092408f608c8089a086c083e081007fa07e407ce07b807a207740746071806ea06bc068e06600632060405d605a8057a054c051e04f004c2049404660438040a03dc03ae03800352032302f402c60298026a023c020e01df01b0019a0184016e01580142012c011600e700b8008a005c002e0000) else (0x17609d04d822eec13e09d04deb82dc12e087d705b827c12f6e09f04b821f5c16e09904bdb826412e087b704f826412fbe0cf04f823f3c15e09f047e7827c11e08bcf04f824411f9e091047821f3415a09d046e682b411a085ad04e823410b9a0ad04882373413a08d045d6827411a08bc9054826411392099048822724152089042e48264112085a904c822410b920910448216a4122089042d482641120878103c81c40830207d0388106fe179bf8586fe141bf84defe12fbf84b6fe129bf847efa161be8507e81ec0da05dfe07b03580eef2141bc84bef2129bc847ef2119fe07702b80dff81dc0ce037fe07903b80dff81e40ee057b88586e2141b884bee211fe206d03480c7881bc0da069fe06f02780bff81bc0ce02fe206f02780bff81c40de02ffe071037813f881bc0ce04fe206f035813eda109,0x9bd098e095f0930090108d208a308740845081607e707b80789075a072b06fc06cd069e066f0640061105e205b305840555052604f704c80499046a0454043e0428041203fc03e603d003ba03a4038e03600332031c030602f002da02c402960268023a020c01f601e001ca01b401860158012a00fc00ce00a00072004400160000))) else (if page < 5 then (if page < 4 then (0x1ca0c50428117941aa0c5022ea832418a085cd064831410bca0cd0648316000c105f02f01700b00504041820bf020ff82fc15e09fff05f82dc15f7e0b7057827ffc17e0bb04fff82fc1760afff05f82ec16ffe0c105f82bf0417e0af04ffd02f81780bb05902a81357c0bc05d82c815409a01d7d02f81780bb0590268075f60bb04d80efec1760ab01ddd82ac13603bfb05f82ec077ec0be05c02dc1640a604b7b82dc12e037f705b829c06f6e0a704b80defc16e09701bdc82dc12e037f105882a4123e20b10568247c41620af048e082c415e0a9ef05782ac11f620ad0558236c415e0ad055f582ec15608beb05d82bc157760af055822fac1760ad055dd82b415608beb05782b4157760af05682afa41520a5044f482c41520a5b10548294113d20a905382279c16e0a7043f382dc15e0a7b7057829c10f5e0a9053821edc15e0a9053f0830414209de1050827c13b820a104f82768413e09d04cef827c12e08fdf050827c12f4209f04b823f7c14209f04dee828413a095a104f8274137b60bb04f826eec13e09b045ed82ec13a09b,0xc850c560c270bf80bc90b9a0b430b130ae40ab50a860a570a2809f909ca099b094508ef0899086a083b080c07dd07870758072906fa06cb069c066d063e060f05e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x7f83ec1d60bbff07d83ac1b7fa0fb06d82eff41f60eb05dff83f41f60bb8083fc1f20f7f907b835c16ff20f707382dffc1f20f705bff83e41ee0d78083c41a20b1ff077833c15f0107e83c41dbfa0ed0728337f41e20ed056fe83c41da0cdfd07883b41d7f20e906482a7c41d20c9054fc83a41ca0a9f90748394193f20e90738327c41d20e7054f883a41ce0c9ff06f833c13ffe0e106f833ff41ba0cd04efe83741aa09ddd06a833413bfa0dd06a8337f41c20dd04efe83741b609ddd06d833413bf20d90648267e41c20d9064fc83641aa099d906a8324133f20d906a8327e41b20d7064fc83841b20d7f10688334193e20d10678247c41a20cf064f8834419e0cdd10678334193dc0de068033c1940c604777034019e0ca063023809ddc0de068033c19408e0277703781a00cf063023809d9e0cb063823fb41ba0cd065f5833c19608bdb067832c117b60cd065822f3c19a0cb045f5833c19a0cbdb0678334197ce0cf063821f5c19e0c7043eb832418e087e706b832418f9e0c9063821f9c19e0c9063eb833c1920c7,0xc5f0c300c010bd20ba30b740b440b150ae60ab70a880a580a2909f909ca099b096c093d090e08df08b008810852082307f407c5079607670738070906da06ab067c064d061e05ef05c0059105620533050404d504a604770448041903c3036d031702c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000)) else (if page < 6 then (0x1900980480120030010ae04c024005c01800856026012002c00c0042a013009001400600213c09804800780300109c04c02400380180084f024003c0130084c024003001300867831418204f02281078a0c4e2811202081ff03ffe81f7ec0f7f2079f703bfa81d7c40e3de06fed036f581afa40d3ce067e5032f081877c0bfba05ddb02dec81675c0afaa055d1028e48126fc07f62031af017d680b6ac05752029a7013d28096840433e01f9b00dcb805e5402b220118f007c680362c0171200985002c041fa0f9070c041fe0e1060c041fe0f9060c041fe0f9070c041fe0fd070c041fe0fd07cc041fe0fb06fc041fa0f506ec041fa0fb06ec041fe0fd07dff83ec1b60bb,0x82507dc0793074a070106b8066f063305f705ae05980582056c05570542052d0518050304ee04d904c404af049a04850470045b04460431041c040703f203dd03c803b3039e03890374035f034a03350320030b02f602e102cc02b702a2028d02780263024e02390224020f01df01af017f014f011f00ef00bf008f005f002f0000) else (0x38019809003001300219c0cc0480138098010fe06402400fc0480087e032012007c0240043e019009003c0120021900900398120021e00c804801c0090010e006402400c004800867032012004e0240043301900900260120021f00ba04801e0074010fe05702400fc02e0087e02b812007c0170043e015c09003c00b8021e00ae04801c005c010e005702400c002e0086702b812004e01700432015c09002400b8021fc0ac04801f8058010fc05602400f802c0087802b012007001600438015809003000b00219c0ac0480138058010c8056024009002c0087f02a012007e0140043f015009003e00a0021f00a804801e0050010a804801cc050010f005402400e00280087002a012006001400433815009002700a0021900a80480120050010ac05402400580280086402400900230087f027812007e00f0043f013c09003e0078021f009e04801e003c0109e04801cc03c010f004f02400e001e00870027812006000f00433813c09002700780219809e048013003c010ac04f024005801e00854027812002800f0043f813809003f0070021f809c04801f0038010f804e02400f001c0084e02400e601c00878027012007000e00438013809003000700219c09c0480138038010cc04e024009801c00864027012004800e0042b813809001700700215809c04800b0038010a804e024005001c0084f027012001e00e0043f813009003f0060021f809804801f0030010f804c02400f00180084c02400e601800878026012007000c00438013009003000600219c0980480138030010,0x11f211a91160111710ce1085104910000fb70f6e0f250edc0e930e4a0e010db80d6f0d260cdd0c940c4b0c020bb90b700b270ade0a950a4c0a1009c7097e093508ec08a30867081e07d5078c0750070706be0675062c05e3059a0551050804bf0483043a03f103a8035f031602cd0284023b01f201a90160011700db009200490000)))) else (if page < 11 then (if page < 9 then (if page < 8 then (0xea073da06b015e9033809fb81a40cfbc0d2067ea069032fb02d806fd81740b7dc0ae017ea05902af3009fd02080f6080f405b0407a03bf204101cc101c8066080e4053c80dc033c80dc05304072037ea0259402be8057a80e7d019e50128017280b404b94052025a404a005b4052025aa01d00af402a005aa01900ae402a005e806402b50048016c00bc58e07b08d5ff00c003c01cc081fc0e006001f80c0040f807003000f00600207003201800600240103f81f809003f01f0021fc0f804801f80f0010fc07c02400f80780087f02400fc0730087e02400f80730087f03c012007e0380043f01e009003e01c0021f00f004801e00e0010f004801cc0e0010fe07002400fc0600087e038012007c0300043e01c009003c0180021e00e004801c00c0010fe06702400fc04e0087e033812007c0270043e019c09003c0138021e00ce04801c009c010e006702400c004e0087f033012007e0260043f019809003e0130021e00cc04801c0098010,0xb680b540b330b120af10ad00aaf0a8e0a6d0a4c0a2b0a1709f609d509b40993097209510931091108f008dc08c908b608a2088f086e084d082c080c07ec07cb07ac078b076c074d072e071d070506ed06b10668061f05d6058d054404fb04bf0483043a03f103a8036c032302da0291024801ff01b6016d012400db009200490000) else (0x37c1b60cbdd06d832f7c1ba0dbf706b825fdc1ae0c7df06b831f641ae097df06c835f5418a095dd06a8257741aa0c5d906a8317741b20d5db06aeb8357501980c80628210089c80cc0640314108044fd05e8276f415a09dfd06082f70417a09dfd05e82eef417609df905c8267e41720a9f906082e7e41720b7b905b8266e416e0a9f405e02e01640a404a7a82969412b72095b9052dc82ceec16e0b3e505282179415a0a5ad0528217941520a5a90528216b41520a5d504a82175413a0959d04a8217541320959904a821674132095cb055822f1c12e087a704b821f1c112087a7044821e5c112087c505282171412a085c504682169411a085c50448216941120858d04482162c10f0e085f6073,0x8720850082e080c07ea07c807a6078407620740071e06fc06da06b806a3068e064505fc05da05b80596057405520530050e04ec04ca04a804860464041b040603f103dc03c703b20390036e034c032a030802e602c402a20280025e023c021a01f801d601b401920170014e012c010a00e800c600a400820060003e002900140000)) else (if page < 10 then (0x65e31a82e8075c08dda0e00306da35783581a805602a6b0343833809dd00e2a0ea07301a80cdcb0e060e403271637683900c9ac0d0e0cc02675639683a80d5d00e2e0ea0355540450210014004d1065d0640123b583e00f1c506703038a0c0027710175c401d71016dc401b76b07f01fbb583f00f9c50ddbc08db7ac0d13ab8d0fa20cbfa18cbb978c6f970c6b8d8bf78d0bf37e8ba77e0ba3698aff55010c0840030013b81760b0057829811dcc0d6064031c10ddc0be05802bc14c08ee2839419bc507283263c04f01f008003e01a00b5c0100071036018409e030017f1419a0c9b802000e2068030813c06002f8f017807c02000f806802d6004001840bc05c0280082000c205c02c014007802000e80500192e03700f806002f015009afc08003f81e80ec05e01f7e83d41abf20f506afc83d41cbfa0f907afd83ac157de0eb055f4839c14fd20e7063f6839418bd20e5062f5839fac1cbce0e5db065826fec1b60cb,0xb230af10abf0a730a4109f509c30991095f092d08fb08bc088a08650842081f080907f307dd07c707a2077d0765074d0735071d070506ed06d506bd06a5068d0675065d0645060605bd05810538051504f2049b0437041403b0035903020285022e01d701b501930171014f012d010b00e900c700a50083006e0059004400220000) else (0x16c09001b0043281760ad04e8238117d58e0617007202000e206e028012408202daa802f00f803c0090007e83e81e80cd06282f3880b3e282ec077d58e0617004001c40c804f02680c0053e20cf05f02bc1540a604fc001fa0f4078837015b2e01f00dc06002f01500a401dd58e060e403c81a80d20298003c41dc0ec06802a7880fa055029413e09ae2010407fd00dda06a0330193811ac7880c5022f503681960ad0488236c0080030816009e049010007f5813c09804b821bb81d00e706b833c16e0a6ed07582f81600af0535d82dc1600af0530238117dc0be05802bc15408eee05f02bc1540a604766027012008d0450213801bc0c005f027c13809a04c02580415500140060026e02f014009d04d02333c17c0b005782a814d7807603700f807403200cb802000e206e027813406002ddc05e028013a09a042c2009003700f805c0200090027e83541780b80590290133d58e06071037819005f7004001c40dc06802680c3ab1c0c0d40660324b00e206501e00c005a02afc07203781a80cc06402700b804536037819c07c03801b80c802dd58e06071037819009f7c04001f40f407103280f38813608f015c070026010007c0357e04001fc0e606e01f4b00e206501d80bc05bd58e060e403881b40cc02ddd86afe80717037813c05f0802400600200090030013801a00c005802781380910470230041b80cd05e0274134085ea06d033019608ad6067032018e0868681c80d4066032008ab207202d01580a80128481c80b405602a004a5a07401e00e006402400a5040e803c01c00c8048014c6c5f905700bafd174415802cbf45d105400a32f18d4180040,0x12e512b6126d11e011a1114a113411111091103b0ff10f8d0f340eea0ea00e7d0e3e0e260e030dba0d560d1a0cc40c7b0c250bdc0b930b4a0acd0a9b0a520a0909b40950090708a3084d080107aa076b071406a5064105f5059e052d04e304990440042803e90392031502cc02900254020a01c00176011f00c80096006400320000))) else (if page < 13 then (if page < 12 then (0x11c02e00f004001d00a003220050018008002200c0046282f01600ad0550216000fd07a03c41d60bbf907b03941b00c905c4001fa0fa07a03b01770007c83d81e80c905c7a03701b00d50620253701780a004e8268129b80bc04e826812808cf007783a81cc0ce0577b03781b00d7063025a000e106f03701b00d0e006002841380980486e02f014009d04a0232020fe07e03c01c00c08003f41e80ec06e02f3801800a104f0260121880a404a0230110085f006002c415c0a80487b03b81d00e7063029bd01d80e80728310149d80dc068033418808cca055026811c08c045f803001620ac0540243001620ae05602a0121b00d00648318188088e8068032418c0c40447c83d81e80e806c02e3e81bc0dc06d8328135f00e006c83581a8098e006c83581a80c804c4a00d00300148098011c00dd06d035019809cde05f027c1340960477702c015e0aa053023bb817c0b005782a814de20ee07603a01a00b0e806c03401920c40446c02e013209604a0223201300900448218109c00c005082781380908003fc1ec0ee06f02fb7817c0a004f825811d7c0a004f826812c08ec6053025811c088043f803a41cc0e406402a3c01c00d10660320121f80f007683a81c80ccec05e02b41540a40467602f01600ad0550293301580900468228109980ac04e024011a08af007683a81c80cc05676b08003e81ec0ee06f01fb8a0c9042eb106a81fc0c205fe706782f816e0b005782aba01c0e5c03e01b80c005e02a008801fa01b00d006483181897c04001f40e605c01e72035019006e0290138048014004e806ed03881bc0c802f,0x1265120e11b7116e112410db109110470ffe0fb50f6c0f230eda0e900e470dfe0db40d6a0d210cd80c8f0c460bfd0bb40b6b0b220ad90a900a4709fe09b5096c092308d90890084707fe07b5076c072306da0691064805fe05b5056c052304da0491044803ff03b6036d032402db0282025f022001ca01b2014e010500bb004c0000) else (0x11c01e008003a01a00c80338417809d04d0250119c506682172c15c0ac055f101820419401c40ce03701800a40492e02780f806002f015009a5007103280e00600290135c0100071027813405e02d9400dc06002d01480980112802480e006002901300923c04f02080dc03e01a00cde010007903b01d009203888012406002000880380196103b01780b0057023005a3e07602f01600ae04600b5040f406e03601ac09402ae203501980c80628213d81e20e7067832414d2c03600f006002d011f101fe0fa07c83b81bdce0c905b82a4148088ee05f02bc1540a90474001fe0fd07a0334177fe0fd07703781820bb9600ec05e02d0148033b01760af05682a7f41aa0a004e826b9815c0a8053821b901580a805282136813c09c04d822b880cf027c001e20ee07403401800ae05402400611e02f00f806e02000f80680336004001840bc04f02480800331802480e004001900b0052e008003881b00d004f0184600c205701b8080032014b001f40c204f026810403f2e03700f806002f013002f3c1920a604b0238110087ff06782f813e09a04b023ab007802c81580a804800c5b00f807003681a80c804c86013003801000680280096004001840bc0580280082c008003081700b00500104b00d803c01800b40540249400e006002901300900112c03600f006002d0120032fc08003f81d80dc05e01f5f810007f03d01b80bc03e8f017807c02000f805801d1e02f00f804001f00d003ae007103701b00d00500185c010007103701b00d0030b802000e206e03401400617004001c40dc06c02800c23c03e010007c0340160074b80dc03e01800bc05400e8800c004001100700300111802c00e004001900a002230038010006402c01400447007802000e806802800c,0x142d13d6138d136a133b131812c1126a121311bc1165110e10b7106010090fb20f5b0f040eba0e710e270ddd0d940d4b0d010cb80c6e0c320bf60bba0b7e0b420b1f0aa10a3d09d90982092b08d4087d082607d0077a072306cc0675061e05c70570051904c2046b041403bd0366030f02b80261020a01b3015c010500ae00570000)) else (if page < 14 then (0x2f808003e81cc0d803ce203e41920a904e8267b51abc0e206f032013e000f907283601920b8f906482c01520a404cfa03141780b8059026410bf20e104e826412dbc0bb05b827c13409904758010006102a814009a02000cd8010007f030815c0a002000cd8010007d03081540a002000cf40376808eec15a0a004f827410bda8d5e06a0330193880e406a03301900c5e806ed03f81bc0c804fd5e0e003001680ac054e203901a80c80628213c41d60dc0678334119f20d5066832413bc08d5e013ed4703bf02000fe07302780fbb01c20d0066832815a09dec06282f015a0aa042fc83701b00d506202168205d02a80f007003201250410006102f0154078038019009004128032812407003001480475881680ac054d6207f030817c0a9f20f607403541920b8e046af03f817c0a804fe046af030817c0a804fbe02000fa07103581700776004001f40c205502801240411e030816c07c03b010007c02d1e02f00f807602000f807402d0007083781b00d00600278130090f006002000e806802801100700300112803881940700300148022e982b005974c150028bf60ae01763706001032f8320091a2419c04ed120cc0265f805600b2fc02a0051970180040c680ae017687067033009c04ce046af08c01840b40370100064011c401800bc05202000f8064017c40bf047810007f02b808003f8008002c010407803700f80640291e030815c07c037010007c0351802c015406e02000f8067811abc0b405602a70236183540b4056fd07d03e01e80f107003701800bbfc07803a81c80bc05802b41540a4fe07e83e81f00f407003701800bc,0x12a21258120e11c21178112f10d9109d10470fe30f7f0f1b0ef60ead0e6e0e240dd80d8c0d420cf90cbd0c980c800c360be00b970b4e0af70a790a2209f009b10968091c08d00879081507b1074d06dc0661060a05e505c0059b05760551052c050704e204bd04980473043403c1035d02f90289022501ce018f015000e000700000) else (0x700300148098048020008803801800894046016e06801b80c005202000c80227412c03d00f807603001680900177c09602000fa07a03880ec05e02d9700f8076030017809802200b8f017807c03b010007c03a00e9701b806e03001780a403e00e88013c092030014808002200e8f017807602000f805801d2c03881ac0760300168093fc1f20f6077038419e0be8003841820be05c02c013b7004001f40e206802780c005bd58e2e0ea07301c40de04fdc06602f01580a004e8250120084b002000c205e02c0124040011dc05001f00c005e026010004401c008d6206102f815009ffe0fd07c83d81920b8f405e02e01640ad04c8216aa071006002f016807c03a019e046af0e205f810007f03701780a803ef906f035c19e0c905b825bab1c0c38817e04001fc0e206402f5f810007f038819c0bc03e01bfe83d01d60dc06682ef8813603f819c08202900b6b107801c2aa071008202f016807c033c409404600c204901800a4040019d6206a03301931c15c0a8053f57358f1026c12e03380e006002f015005a5807d03880ec05e02d01275638181f40e206d0335f010007d03d01840aa03cbe01f40f40740360184079f00c005e02a013008003e01a00b003bc419a0bb05682a81239783880c004e0100039c08d0e0ce03f817c0a9f20c905b82bc1520a40444b80e206e01f00dc05e02a014e3405702a006e027c6c5d105702a006e027aa802700680280138d015c0ac01d80aebf0240021ac41c0060e2046406002d012008003a0190065540148044014009d5e0e003f817c0a804ff907283341920ade046af03f817c0a801fe046af03f81840be054b802000fa0710328140092030eac70303f81c40de064e203e41ae0be0530267e41ce0cf06482dc15fc407c832415e0a904cfc83b81ce0cf06482dc14df40de06e036c1940bb04feb032e8714098048,0x153f14c4144613d513641300129c123811d4117d112610d0107910150fbc0f4c0ee80e6c0e2d0de40d8e0d280ca80c520bdf0b7b0b320adb0ab60a5d09ec09ba098b0973090208ab085f080807b1073606ed06a1065505ff059b055c051004d10492046d044803d70398034c031002c40278021401c8017e013500eb0095003f0000))))) else (if page < 22 then (if page < 18 then (if page < 16 then (0x34383380fe0710378193a01abc2fc08003f81f40dc06402f015007d55028205e02b812407c02000f8064009da8d5e07f03881bc0c9abc1fc071037819009fd58e060e607201980c9c08d5e5540e2018406002f014807c033d58e0617004001f40e206e0280124061c08d5e16004001840bc0500268080033d58e0617e04001fc0ec06402f00ec05fd58e0617807201fc0f207103501900b14104001c40dc06102f013408a0300105b82000fe06b01e00ec06e030017806aaa02000e206502800f007002d014f0235784600c205a01b807c032014eac7030e2050410007d03300c005be80d506683141780b805902b015155025003801800a404c024008802b801800a404c02000e804401c005e204b0238030016808003a005e203d01980c806282f0170099be04b010007d03580ec06002dca04d02480f007002d0148046aa04600b003701000640140088f01fc0c204101b807c03200e9701c40ce03e01b80c005e02abc80c005a02a010007403400c9780c005a02a010007403400c9d80c005a02a010007403400c9400dc060029012006400fd80ad055028013a09a0464a00d003701800bc05202494012406e03001780a40491802c00dc04001f00c8052f808003e81b00c205b01df1028208003e819406002dbe01f40f40710308137fc1b80db06502ec13fe80bc05902a4132085d5e0e003f817c0a801ff906b833c1920b704ffc83d01ce0d806482de3006102a80dc03e0199401a006e02f01680a65003701780b4052008f906482a414c0a40447f83ac19e0cd05d82b7e41ca0a905302239f83f81f807e03e7e839419a0c9054f4107802400e0010ba409c04800700219781800900200042e9027812001e0085d204c0240030010f906a8280132096b4e0cc057013005dc0c0477e08f02ec16e08003f81c409e03b01b808003f8008003881b80d805002080f80780380185f02580bb04001f40e203b01800b4037e807c03c01d80c005e02a013006801d0007f038819c0bc05001f00c005e00ef403e01d80c005a02a010007403400c,0x176e17221695161515c9157d153114b1143113b1133112b1123311b6114310d0105d0fed0f7a0f0c0ea80e440de00d7e0d180cb40c500bec0b880b240acd0a770a2009c90972091b08c4087a083107e8079c0753070a06c00676062c05e3059a055e051f04e304a40465042603e703a8036c032d0315027d01f3017500f9007c0000) else (if page < 17 then (0x7f03e01ee0e906b71017e0afd6065d0e28397f41da0e505e02e0164094c005f81840aa041ed46af2aa04b80e406402780f807603001780128208003081540a003c01c00c8048020ed61c405e02e015c0a403e01e005c01c00c00423005802a80e004001900b71015c09e03c00b803c010b002000c205e02a81400417004001c40ca0500180096c00fd07d03e41ec0ec07402f01700800308140041c405f827f880ff05fe362e883b819e0be055027c05c028eac6af07801fc0de064027dd00480042aa832018004802055507003000c00540205d004c0062e8027803d740b4e022ba45a90115a904f008803d7609f04d8218109b20d505e02e01640a4ba009c04c00840232e03f81ac07603701800bc0537004001c40dc06502800c3f41d80db068033c19a08c8003f41e80cd05682763c05e01f008003e01380030817809203800c80500236004001840b804f02480800336004001840b80580278083811abc0be054027807f58197438a0cc0646b032e87140cbac0cba1c5038814409fce0c905802bc1520a40446b032e871400bac0cba1c5042e362fc82d815c04101fe6832c18a0bc05802b4149ac0cba1c5030814409f1c02e008003a01a0066b032e87140abc5060014401fac40f205a02c8067d01780b705902b41520948c01e40aa037010007c033f00e006c83201316e08003c819407803701900c00520149700f807603001780b404c00ed6065d0e2835758817c0a804f00fd5402780bc01e004ee07303781ac0d0067832819004e9401bc0ce03801800a40492c03600f006002d0148032fe08003881b80c205e0268114060020e046af0b002000fa061028013c040019eac7030b802000fa0710370140060029,0x1397135b1338130612b0127411da115c10c2106b10140fbd0f660ec10e9e0e7b0e080daf0d8a0d4b0cff0cda0cb50c900c6b0c390bfd0bb40b750b110aba0a640a1a09d0096d090908b20866082707f507a90753072106ef06a3064d060105b705850555051604c00469042d03b0034c031a02db029c022c01d5017e010000800000) else (0x35783800e6060cbe04101fc001c20de06c034013bd58e0655409604a00e206a03300f007002d014d5408802100a004901800bc04001d00880123c05e01b808003e01a0077882f815e0aa053023b0016e09e04e026412c09404802225007902480c0052024008f6b0e203f81f8020c6812c05702b00760300120074023c409701b809e030017801f58197438a0710308147a01b00d0067832415208a0425e025008003c819c06e030014f101e20ad054f882e01520a60520222800f806e02f01500a40400110070022aa071025812801680a404c011d6065d0e283000c2051e203e81780af04e822ff41f40e506e03341797e04001fc0f205e02780dc05fc407702c015e09f042648244114089d006482c015a0a0048823abc13e08f04267827c11e084c905482281139a0ad046821b3c12208f0427702f815e0ad05482381099e0af04782122810c084cbe0c1020eb10e283e40c205f02a6b10bf03901a808003f81e40c805402780fbfc1f40f9077037817d7004001c40d604f02680c2f012407603700f8074033f40ee07603ac19e0cd0557f83f41f20ec06e02b78a0ff07c813ba01bb40e206a03480a78811e030816c03e019bf45d105602a004bc409b01a40ce03e01c005b5783800d40660320183b51abc0e4071036819805bc407d02bc15a09afd07c82ec1700b205202525003701780a40480110046f02dc14009f04d023bc015809003e81c00da0660085f010007d03881940b803cfd07c83d81d00c1e060f00387e83b01aa0d00668324119fa0f107703a01a00b0d6216007c02000c205e02d0140041c502680178181c80d406603272035018a0c104e8268132096042460092037010007c032014,0x13661334130f12c5122b119e114710fe108e10370ff80f850f2e0ee20e7f0e1b0deb0da20d260cc00c740c2a0be10b7d0b330b040aae0a7f0a500a2109f209c3096d093e091c08f708ab081e07d5077e072906d3068a065a060e05c40585052e04e20489044c03f6039f035602f3029c0260023b01e5019c0129010600c700570000))) else (if page < 20 then (if page < 19 then (0x7141ca0bc05c02c015a0a9ba009e04c00dc02fc08cba1c502d015a800f806002f015009804001100700331b8714181c407e02780f807800f00432f071018009e04e0240043da8d5e0f003865d0e283940ab9c0ae055829c12008fb802000e2065027811406197438a0d606a01840b204c00cf602c015a0aa0465d008c02701300380100058011da8e826afcba1c507801c00d4066b505550480048021ac4aa811e042015009e03e01b808003e004dc05e01b80c005e029010007c03200ebc04d816c08003e81e40ce03e01b80cb81197438a16004001f40c205e0280083ab1c0c25c07103200ec06e030017803bb819e0c9062824411c08d044813a000f6071035814007c030017803b58858010007d03081780a00490107102fc11e03f81c40bc027010007f6013407c03b01780b404c0110077002d014809804001d0088038011a007c03b01c00bc05a029013003afc08003f81e40bc05b01d80defc08003f81c40ae04f01f00de000ff07e83b81c80de06a02fa000ff07c83b81c80de06a02fb8817e08f02000fe05b010007f8817e09702000fe06701800bf901800b405402000e80680191f01800b405402000e8068019d406002d015008003a01a0065c0100071033813c0920308c00dc05202000f806400bc509d01f40d603b01b80bf7819e0bb05b828013e0849600c005a02a00e806c02bd80dc05e02d0148038011c409701ac05e02900f8046000f207603280c0052026d5e0e003c81680b2019ec05d82c015e0ad0526af07f01840be054027ee033415a09d04d0253f41e20ad05502441191c02e00ec03e01d00cca009203701780b40530007f83f41e80db04eeaf07e01c40da066016c600c204901480740339c0c804801c40c2051e203d81700a904f821e3806102d80ec03a019e204b80e206b01780a78812e038819c05e02de200bc05a01f00e8047880f605782a412dc407e836c15409f,0x15c71570153114f21476145113fa13a1136f133d12f4129d123711fb11951170112410e510580fdc0f5e0ede0e5e0dee0d7e0d0b0c9a0c2b0bbd0b4e0aea0a860a2209be095a08f60895083107cf0778072106ca0674061d05c90572051c04d00487043b03f203a9035f031502cb027f023501ec01a20158010e00c4007a003d0000) else (0x1fe0ef07202bfb81c80be05802bc15208e0426a033c17c0a004f826811dc80d606a032018a0bc050027c13a094d406782f814009f04e8213841be0d4067f5039016e0a9053f883bc1c80cfeae072ff06f835019ffe0df06a027ffc1de0e4067fc83841b40d9ef072033c15fbe0d4067827f681ac0d4ea0730392fd17443880af01600a3fc1f20f4074036016fc407f83ac1780af04d7c83a81d20a9e200cf880e406782c015e091e203f41f20b005682a6ec1600af056827410bc4058027812002e0140078021c407f83341600af056fe83981c80bb05802b41499781800a804801c40620109700f806002f011807c023c409d01740b603e0157101dc0cf05802bc1098d8ba20af05381040732801b80c005e02900a8023880f105782a7880ff07203381780b005782a813c09d04871007bc407d03d81780ad054827c13a084e202bc15a0a9dc05e02ec15a09d04a022ee9030414209000f0070021c08d5e16004001fc0c20500268080033f20e505e02e01640ad04a7102000ff07c83b8133c405802bc153800bc04f027413409804a0240119b40d906482678812e03700c005e02d01371019009802400780380180087f835019e0b7050027c109fe0de05d827c1340960477f83bc19e031de06782f816e09f04d02281097004001c40dc04f0248104053d58e0617007202000e206e027812406002dba00be050025811c03b00e806e000f907b03a01b1bb41f00f00700204083cfc1f80f807802040839781740b604800cc021ee0e705c02c01520a4ed46ed0780380102041e283c01c00cc048014409fa1c1e00e006703300a204e,0x127d124e11eb1195111810c210931057102810100fe10fb20f830f540f250ef60ed40eb20e660e1d0dd30da40d8e0d440cfa0cb10c4d0c030bad0b540afd0ab30a690a1d09c60996090b08f50884085407fe07a5072506cf0685065505e505b6055f04fb04a5044f042003bd035902cc0266022901dd0191014500fc00b000590000)) else (if page < 21 then (0x1c08d860e002f813c03f0007f83f41dc0de05f02eeaa04a023003701800a404c02000c802b8a0810276ed07f03c01c0081020f3f07f03e01e0081020fb02f81760b804b024006c010d004d01e00e006002d01500a404dc502700c7901c20d4068833c18a084e283fc1fa0de06082ef5881840be05400ff101f20f0064830015c0a904c82438812e08f01ec06002f010007c01dda8d5e5d02aac400c204901800a40400110066af07c01c40d406903300a7ab1c0c38817e03f81c40c806100fdf810007f039818407c01fb802000e2068032818409a0309003501980c8022008002800c004ce057027812008fc204901c00c0032014008803b781a80be050027c13a08e04265d0e283f819c06f017e5d0e282140cbe80e406a03301900c505e02e01651001780a4040019008803801955009e01f0078013589748aaa09000871427403e01e00ec06402a00d7101fe0fd07cc001fa0f906f83501780b8c6c5d1072033c17c08e04200b8058028e2030013e099048f3f0e203f81f20c003f01f00e1fe0fd07c83901a80cf05f7703901bc0d4068033c19a08e0277101e20af056ff83e81ec0e406a033c17dc404f8274133800be05b828013e099ff07c83901c20d406782fb880e104e82679f83f81f80f00408107b81c80de06a034019e0c9047013b5019e0be05b828013e084fd076839815bc407c83a81c80be054825b7687101fc0f903f01f00c1fe0f907203781a80c1057f101fe0f907303901bc0cfe406782f815e0aa05302139019e0be05782a814c09feae6870bf033810007f01f7101fa0f9070ee03581760a004e8233880fe07c81f4041c407f83e41c3c4070827c13bf20da06c8267e41760b704f8274133740b6059ff83841be0d4,0x13cd1381132a12aa1287123b11ef118c111d10fa10a4105a101b0faa0f390f070ea30e4a0dd70d800d1c0cac0c700c0e0bab0b5f0b2d0abd0a590a1a09db0977094708f00870083307cd0777070706d706810651060805b20582053604c60470044103ea0391033b02e4028e023801df01af0166012900f900c9009a0051002f0000) else (0xd5e5d02aa83800c17804001fc0f206501b80a75885c0100071032013c09a030016f1409c049e283f41f20de06a033c19a04eed46af2aa04b80dc06401f00c005e02d0070012e883b818a0c1057810407bc504f813b0413a0990478213b5837c1a80c105c01f00f17e02300a804e026012003800b65d0e283380ca04ebc02000f206802a8114071820af04280ff8a0d5042e5d066032018a055022c001fe0ee07203781a80be05de081fc08203fba009c04c0140070030016808002c0110045e02c015c07c02000f806401c008fd07203841a80cf0628304140084fd07083501a00c105e02778a0fa05f02ec16409f04eeb103e81840ba056022c600ae04701c0080032014f906a02f016e0a004e8264119c4016804c023fa0f407303341920bb054827758858010007f03081580a80500268066fc08003f81ac0bc04f01f00eefd174418207102080c758197438a0fe07803380df9c03ded473f07801c3f41b60c105e02ec16e09d01d5fa2e8830408202c0145d00e204b823c030017809804001f0088012e9030414209000e006002155038812e09400bc052011007f0235783800be05400fda807002400c004f017803c009cfc1f80f00608204083ac0cba1c506782f814009f04ee362e8871016002e01465f07b03d01d00da05b81e0091fa0f407603a01cc0dc06c03541760b80597e82f409dfc0e006f835413dc409600bc05a02400e8047b515541200108003e41ec0e807282e3601920b804c8258128087e203fc1c80bc05782a813e084f406a82f01700b20568217f81aa0c004f01840be040fd07b83d41d40da05bf101f20e405682ac132084cbe0f906a8274098048e203b81bc0d0067831811db80bb04e826813208cdc06682f017609d04a022f4385801f00cc04001840bc05001000772e87141980c8032eb103f817c0a804f,0x14fc14bd146613f313d0136c12d212791256121a11c1115b111c10c51096107310270fc30f940f070e980e280dd20d7b0d2f0cd80c750c450be20b620afe0ab20a590a440a1209af096308d6087d081707cb0765071906b30667060105770555051904c20490044603f0038c033602e00297024001f4019d015400fe007e003f0000)))) else (if page < 26 then (if page < 24 then (if page < 23 then (0x3811ac0cba1c506002000c204f02080f005e019c6c5f909703501820be05d81b807c03601800bc01d97438a0f007001c00be01fcba1c5070017c09e01fec06002d012008003a019005e5d0e283c00de04f017c1010ff83e41dc0de06d82ec13fa00a5050024411c085c6c5d109402b81580a801b80c0011c5072831c12f97438a1700780380190080035018009e030e2035019e0a004f82475783f818008003881b00c8050027810407c03c01c00c32815409f04e823811808b9601ec0d603c01800b4049abc1c00c003f81c80e206403001500a004f02080f8060020f1073833c1920b905b80df2f07101800ac0160087b5871026c0fe07c00f804c016afc03700f805c014004e203341920ad0548274115c407a83301900a4046022010bd80bb05802b4122086e041c4070030013c091010f101c00c004f02440f0021e203f41b00ad05002781380990444c8244114089ba009e04e02600431802280dc04001f00c80178a0ff07702ec1600af056f403141700b00548217fc1f80fa07803b81c00de06002f816f8d03880f101700b3880e506a82b4133ca0d505e02e01640ad04a7101fe0f905802b415209de202c015e0ad04f82138811c010007c03a01400670235783c018008003f81900c2050027810407c0300106af0b003f810006102e014009e0450107141f20f006603201200640308138041f20cc04801840a3c407e83e41aa0c905f02f013a09ac6c5d107c839415c08801b809f811abc23006102f80dc03e019e203fc1f20e406f035819e0c905c7101fe0f906f035419e0c905c780330120061028813f880ff07c835c13e099ec06002d015008003e01d002dfa2e8955038814105781c407002c0100064015bb42fc12e07f03f01760b704001f00e203e01d80dc06002f00776b0bc03f81f008003a016006f7e01500980480027f41ec0f507503a417c0b7059025bf41b40cc06582f81760b204d022b7683f01e00e00408106aa07141f80f004e82040f807002f0106040fe0418003e41ce0d7064f141f009003c013c05e00fb005702780f807002000f806402800eba455507002400c0010,0x1832179816f11698164c15eb159f158b153514ec1479144913bc137212be12681211115010fa10ae10480ffc0fa50f410ef80e9f0e480dd70da80d690d120cbb0c720bf50bb60b790b230acc0a820a2b097708f70879083d07cc07660700068f062b05e205980537049d03cf0369032a02ba024a01fe017e015c011f00c8004c0000) else (0x7101fa0f904801c00c001096033c17c0af05482380e206501e00c005b8d8ba21c401700b0051fe0cf05f02bc1540a6042710282080030815c0a00410136b032e83f41be09f04c8138098048bf0128056829406e02f0088022fc07101e202c01455408f047007c03b01b808003e01d008802a440838d8ba21c40a0833015c0ac054010406174038811c04f02440b802000c0033e01d60e906402a31b174438814106602b81580a803200e00618a0ac0540296e8047813c09c04c017807c03b01b80832f85801c008002f014009e041ba011e04f026007c037010006801d8d8ba212805702b015006801c00dc061dac2f00fe07c02000e806801be5d0e2833819004ee806af06001fc0fa06e03201780a804101f00e3e01d20e4064031c151ac42c00f804001f40c205e0280082000fd07883b81c80d005602a41232e02780f806002f011eaf07f01bc0c804f017e5d0e283f80be04f00ff100e2041018f102e013a04001c40d606801f00c0035da8ba25540a082a00e206e01f00ec07003701800bc033da8d5e1c404001fc0e204101800bc029c4030813c082030017807e5807d03880ec05e02d002f10100071027810406002f00fe8832e97442e00c805402000e206e0278107811974aa81c50b083801a806e02a014009e03e017808003e00ecba1c50a0838013c08003881b809e04101f00c005e01fe282f81780bb05b82a813597438a17007002000e206002780c0053fe0e406782ec1600af042702358197438a141040018409e03e010007c01d97438a1410780380100071030813c08203e01800bc03ff20f006082f81600a002080c32e87141c00c004001c40c004101c00c005b7004001f40e206e0278134061f20f006a83040820308003881b80c204d02080f807002dd6065d0e285c01f80f804001c40dc04f0186b10b002000c2058028013c08a020e283f81f20f0072035019e0c9060810406197438a17e07f03f01e00e404001c00dc04f01f5f02ec1640af04e822c075ac0cba1c50a083f8100071037018409e0300107141fe0f007203801800be05d82dc15c09fcba1c50b003c01c0080038013c040019ff072033c16e0b005782135783f81e00c104001c40c204f022810407c03c0180067811abc180080030817c09e04502080f8061c08cba1c50b002000c2050027808003397438a16007802000e00610278080033c08d5e55408f01840a804f02080f803e0190025540a082100bc04f022810406e01f00ceed078038019e0c505d82bc102041,0x1c831c2c1ba11b551aff1a9b1a2819c2198318f618e1186117ee17b2172516f616761610159d151d14b7147813de1395132212b11267121b11cf119f1121106d0fed0f960f3f0edb0e4e0d800ccc0c750bf50b9f0b050a5109ee096108fd08b4084407b7074406b9061f05c9052f04a4042403ce031a028d020d018d00f300730000)) else (if page < 25 then (0x197438a16007002000c205502780835019e0be04f8274132084d625d10e283501800ae04f8264100078030815009804101f00c005e010cba1c5070030010006102a810407c030ed46b032e87141c00c1057020009e04d02080f8060010ed46b032e87141c00c1057020009e04902080f8060010d406782f817609f04e8258109c08cba1c50b0038010004f01000678a140040013c08203e01c00c3811ac0cba1c50b002000f20610278083880f407282f0152094e203d014809d04cd540e205040e803801800bc05a02000fc4009a04901800a40400110067e83e01e20e607203801b80c005d82c015babcba01c40bc04b82500fe07c02000d003001780a4023ac0d0e5d009604401e20d106780f006002f01680a8040012008801b4419742200a904c822409a0300100044019c407e83ec1dc0e8072035019e0a9d6068709603f41d80d5068031007803001680a8049d00e706a834019e0c90444100eeb00e283f01f00f007002000f005e0278104060010ed46b032e87142820f007002000bc04f01800835883000fe07103201780a004101f00c3f41f20e406782ec16e0af04200eb8a0f907803901a80c005d82dc15e09f048021006d9e0c505f02dc1600af054e5e2fc839019e0b004f821007402ecba1c50428130091d00e046af0bf02000fe06e032015009e03e01df141aa0900260120021dace7e1c40708204083dac3880e103c00839f87101fc0fc07081f80f0020e7c5a7e203f41f60de06a033c15e09f01df6b37683fc1c80e006a030413e081020dd2070030415c08404001900c004f02080f807803b00c8040009dace065f90e203f815c080038810407803b01c00c005e014ed67032fc87101fc0ae04001c40c804101d80c005fda8d5e5fa0e204702300e005400ec04001d00c804758174438a14006082bc10004e02080f8079dacd5e0fe078038018008003881900a8050027810407c030ba21c50b803901c00c005f0238108080038818008203801800bb5819741fa0f907202c015a0a9ed46b032e87141e00e006002b810006e02080fb5885042000fd07c83141820b804001fc0dc06102f010407c010e046b032e87141c00c004001f408203e0186b032e87141fe0f0077038018009904081078a10007f83f41dc0de05b82bf5883f01e0081020eb032e871419e0be05802bc15b3a09b03fc1dc0cf05d02d81600af04f810407c03c01d80df2e87142c00c004001c40de06403081300400099701c409e03e01800bc04c00e8003fc1c80de06a02dc15fd58e061c40bf04a01fa0f905782a813e09904202000fe07102080ec060029e2037819e0af04f826813355438814107e83e40e006102080ec021748aaa0f004801c0021ac43880f90300083880de06c835014009f0476ed0e20380102041,0x1f8d1f1a1ec41ddc1d5c1ca81bf41b911b1e1aba1a3a19f019b3193318cf1845179116b6162915b8151114bb14a71400136612e6127611d1117b110810c9102f0fe50f990f5a0ef40edc0e6b0deb0d1d0c5c0bb50b0e0a8109c008f2088c07f207240697060a05a605670501044203a8034402ed01f801a1012100d50096003f0000) else (0x6360e2813805c01e0084b007602d0148044017c406b833c15e09f04d7100dc06801780b40538d815c09e02080c403df20d7050027c1320949601f40e202d01500a7f01f20f00608104061c507b02ec16e0af054ca00e204901680a4033fc0ae04f010407e010aa81c401780b4052011a001f40e204101f00a6800c0040010407c030af05682a4132087ed45d10e20104063c407c83300c2051bf20ba057010407ff20e1060027c13b820b705782a411db60cd05d827410bfa0f90708364177f20c904c825810b7e81580a802080c71b02b80e2041018c041f20c102080c2fd02b00e2041018d5504e0240038010f005702b0082031f005702a0082031fc05d010407a010a002ec10004101de082b8082031e2c6b032e87172f8714102041c505602a014b97c38a041a001c40c204101f00f00534003f81040780370184700c204d00e8068023c507203781a80d006782ec16e0af04e8213b51abc2fc08003f81900a804f01f00ef1416e0b005782a410bda8cba1c50bf02000fe06402f013c08203e01b807f2f17e4aa811e07f82fc15e05e010007c01c004d5e17e06002000fe07203701900c205e028010407c03b01b80c36016e09904a022010f8d8bf20cf06282c015e0a902080fc03f7804001e40ec06102480a7b5169c38817e08f02000fe054010007f8814106c026412806701f00e006002901276b0e203c40f0020aa812c09404401e20be05780f007603801b80c005a0290100047880ee06a034019e0cd06482bc13a099f606f035c19e0c905b8267f41b00d505e02e01640ac05402741332c077035419a0be05d82dc15e09f04e80f006002d0126b10b0033019008003081780a805002781140820190086b132e87141fc0c0040010407c030017807ef008003c81940b0045020ff83f41f20e106c8277589978bf255409704001fe0ee07203780dc06401f00c005e00e0025540e285841f20d406082b8100061027810407c03000f80435887142c00f906082000c205e028013c082010,0x16e31697164d160315b9156d152414da1491144713fd13b41368131e12d412981259121c11dd11a11165112910ed10b1107210330ff60fb70f780f3c0f000ec40e870e580e260df40dc50da00d490cff0cb50c2a0baa0b610aba0a20095209090889083207b2072706e8061a059c054604c90417036302d6027f0236015b009a0000))) else (if page < 28 then (if page < 27 then (0x3fc1c80be05802bc15a0a904778834016e0a90500264122037ff06782bc15a0a904f8238063c507c83c01a20ce04801040618d8bf20d706082f81760a601b71025003001680a403a019008ff83f41f20ee075835c1a80cfe046af0e204780c205400f803aaa0710282030017808003e004ff07e83e41dc0de06b83141539407603701800bc05a0290076b10e204780c205400f806802d6e07f035810407603701800beb80d003b01b80bc05a0290076001b008203b01c00bc05a024c105d82bc13c09802080e75883fc1e00e50708204083c507e833c15e0ad0548267880f107703341920ad048e5f0b001c40c204f020807e300790248080032014008df80fe07102d813c08203bf106782b4140099048823b8a0ff06782bc13e09d04cf141bc0c105e02ec13e09de283501820bb05b82741338d038812c05702b009a0298003841a80cf064828013b40040010407c03c01800666c0b603c815c07603700fdd006002f816e0610108077880c003f81c40bc041017eed08083040f807803901c3fc1d60e406b833c1760b7e283c01c0090038014409f2c0358134076030016804758871028207d0388134083fc0fd07c832418209f04cdd307e03c01800b803f81063805c02680ec03a019008d0018008003f8104076038ff07c83901bc0d406082de000f204901800a4040019a003000fa07102080e00617e03f81e80dc04f020807ee00710370184092041014c001f20f607402c0152088e2050410007f03880bc02f4006001c408203e01e00e3880e004001c40c002f00fd0018008003f8104078037a0030008203e01e00e006140060020008203e01e00e2800c0040010407803801850010004101f00f0070030cba0f006a8304102041c6a0fe07282e808203fd620f00600204082029c6c09d04581c4082031f107502dc152091042ff833c15e0aa053027f841a20cf02601200219e0c905b82bc132087cba1c503c01840be01f,0x161a15b7155414f1148d142713c3136012fa1294123111cf1169110610a310400fea0f910f3a0ee30e8a0e330ddc0d860d2f0cd80c810c280bd10b7a0b230aca0a730a1a09c4096d091608bd0867080e07b70760070a06b4065d060605af0558050104aa045303fc03a5034e02f702a00254020801bc0170012700de0095004c0000) else (0x10007f83b81c80de06a030416f7482820ba03d017809e04101f00f007603700f80400090007f83901a80cf05d82bf2f18d8bf20e406782c015e08402080feaa04780bc04f01d80dc04001f0026b032e87141c20cf05f027c13bac0cba1c5070833c16e0af04e8267b504780bc054027810407c03700f8040009da8d601c50a0838010004f02080f803e010aa812c09404780bc04f02280f807803801800b4052024010007c009c80c105d82dc15e08403f81b80bc04101f00f00700360186362e8955038812e094046015004f01c00c005e02000ce002f015a08c04001c40ce04101f00f007603701780a7b51abcaa808003f81b80c805e02a00ec06002f0070013ab1c0ccba1700660320100071037019009e041014df825c0bb05b82000fe04f01d80dc06002f007702357955023c05402780f804001f00c8038009d00e046af0bf03c010007f032015009e03e01df101fa0f9078033c1920bc058827c1320900426b132e85801980c804001fc0c20540280080033f00e907203681a00cf066032015008e046813b5887142c00fd07c8304100061028013c041ac0cba1c50a082000e206e0308178060020cbe17c0b003e410006c030814009e0410105d82dc10007f037017808203b01b80c005f55028206e02f00f806002f010007c009ac42fc0d404001fc0f206402a013c07d6007e83e418a0c104001840bc0500104001c80e106a033c18a09d04c821009fdacd6065d0e284001f20ef06081f00f10006102f014009204101f00f0060019d621c40bf04b816e08003f81c40c802faa812e094019407603701800bc052011d621c40b803f80e2061024810405bc507c83c01c20d40670280082030aa8118014808003e01900a0028009ac425c0f003200ec06e030017803b8a0f9075039017c0b705902bc115840a004d01e00c003a0140088022aa071025011801800a40400190056b10b002000fe06102801340400198003e41e00df06a030417004101870232e83841a80c1057827c13a041ee06f034019e0c9062823c11204ed005001c00b405202000e804401197438a170078038019c06801780170010004f02080f807803800f804f000fa06102f014009a04101c00c300100071037013c09a04101c00b70010006e02080f806002f013003b000fe07103381780a004101f00c3000fe07103581780a004101f00c30010006102f01700a004101f00c3b81760af05682a413a08e0427101dc0d4068033c13e09d0427141fe0d406082ec16e09f01b4001fa0f107703901a00b0054eb107f83c01c20cf05f0204083fe0e406a034019e0cd047013ae8155438812c01800b403a011ff07383901a80cf06382ec16f0007c83841a80cf0628274133f20ee05782b415209d04702131a07101e20b10488134052008,0x1f911f2d1e791e221da21d2f1cc91c561bc91b3c1a6119a318ef183e178a16e3164b15b11517147f13e5134e12c1123411a7111d109d101d0f9f0f210ea10e240da40d240cb10c400bcd0b5a0ae90a7a0a070994092308b0084007d1075e06ee067e060e059e052e04be044e03eb0387032302bf025901f60190012d00c900660000)) else (if page < 29 then (0xff07203501820af04f8210083ac0cba1c5072038419e0af02776a357850410007f03881900c205402800f8041c08cba5540e285fc0dc05e028013c07c02000f803bf41c20de06a033c18a0c105e0277a01c08d5e0d703f81ec0cc06402a7f83f41f20e4067831417404101fff83f41f20ec074036017fd58e061c50b803fc1f20e406782f8176080038814009e03001775638185c0100071034014009e0450187141fe0fa072030017c0bc05d82dc15e04101d6b10e205c02c013607f83e41e808003881b80c205f02800f80700300106b10e203fc1f20f406002000bc05002080c35887102fc11e04001fc0a802000feb032e87141fe0fd07083781a00b005682a413bc509d03b816c0b005782380bc05801f00f0076037010007c0340190074001c80e106f033c18a09d04c821009fac0cba1c507f83901c20cf05f0204083fa0f9070833c13a099027eb032e87141fe0e4070033c15e0ad0408107b5197438a17004001c40c805002780c005bdac2820ff07703901a80cf05f01e00e204101680ab58197438a14107f038010007102780c005a020d6065d0e285c023008003881ac0a004f01c00c004001900a65e2fc839019e0c0057827413208402080fc074036e046af0a082000fe06e03081780a003e0107f83f41f20dc06c03141780b8cd06482a413a085f4072033c17c0bb05c02dc1640af0568277b51abcb4e1c40b00478230080030814004001f00ceaf0e2050410006102801040472c072033c19a0c905f02ec16e0af054827c13a04e01e00c005bd58e0655409604a00e206601e00ec07003001680a4049c407c83d01c80cf05e02bc152099e406782f81760b705782b413a084e203fc1f20f0072038019e0c005e02bc152099e046af0e205f82c011e04001fc0c2050010007f880ff07c83341920af0568274133c407e83e41e80e4066832415e0a904f8277880ff06782c415e0ab04f826bf41d60be05d82c815409ae203f41f20f4072032415e09f04ceb032e838415a0a904e826758197438a0fd07083781a00b005682a413e09dff07e838419e0c504f827409fc407f83f41c209dd6065d0e283fc1c80e0067827c13a081020e362fc87141fe0e4070030015c09f02080ffe41b40d405b8264128088c685d0094046015c0a804c00e006e0300100044015c407f83f01f20f0072038019e0c005682a413b7e8ba21c407f83f01f20f0072038019e0c00548274059c407f83ec1f20e406a02a413f7e8ba21c407c835413a02c0147101fe0fc07803901c00cf066832418009f04edfa2e883d01780b70590250058028e203f419a0ad04ef101fa0de067833417c09f04e8252fd17442580fd06a82f016e0b2054827413403c01d80c005fc08d5e1c406001fc0e206102a010405fc08d6065d0e283f81c00c005701b80a004101f00c3880ff07e03c01c80e006a033c1800a9bf45d109602a414a07d03880ec05fe2041,0x20fc209920331f991ef21e821e0f1d9f1d491c7b1bfb1b631a7b19ee197b18e117fb177d16fd16a7161a158d14e6144c138b12e4125711f411b8112e108710210f550ea10e300dc00d280c8e0c1d0b920b2e0ad80a670a0e0974091108d4084707ba076406bd06250571050d04a7040f039c035f02ee022d01ad0106008800150000) else (0x1abccba1c507f03c01c009004001e40e004f02080f8021f008003c8104061ac038a0e1067810407ffe0e4070833c18a0c104f027758071423c0de068033c15e06f035019809e04101f007c033c50a003901800be05d82dc15e0840400104070030d601c50a0026410004101f80e0061c5072035017c09f04e8264109ac038a0af04c810407e03a01b4600b004501c0080032005ff07c03901a80c506082bc13a09904201078a0e1038010407fd00e046af0bf035010007f03c81900a804f01f7101f0080020fe83541780b8059029013bfa0d5066832413304023f20e50608104061978c6c5f907f83e41ca0d4064031415c09d02080fee887141f20e5060020008203e0187e83e41e80ec07082772f18d8bf20e5062827413203a01b6b107f033c180071028013c08a04101800bfe41ec0e506b8324171c407f836c15e0ad04ee890e203fc1f20e506002b413a08003881840a00410187101fe0f907283001580a904e8107e41ec0e506482e0133c407f83e41ca0c005702b415009f04e81071b17443880ff07c839417809801700a3880fa07b02f81700af04e8264109ca0d505e02e01640a404eeb832416e0a6047022010fc407283341800ad0540274083ca0dc06c03541780b80590277880ff06782c015e084da06a032416e099042dfa2e884b02500e005602a00c806002080ec06e030ed45d109604a01580a8038819008203b01b80c00537443880fe07a03941800ac05402000e2061028010406002e0147101fa0d4067827c13a084e203d81cc0de06b82e015c0a804f8277880fd07c83941a80cd05f02a413a090044f101fa0f9072835019a0a904f8274120089dda1c407f03f41f20e507003501800ae05482741000410185801f20cc04001840bc058020f101fa0f9072835013a099fd07a03b01b60bb04ef0235795503880fd07c83941800a904e82000fe06102080c0033c406b833c15e09f04ec001fe0fd07083501a20c50608277588380102041e826af07c0204083cfccba1c507f03f01c808003801b80c205e028013c08203eba20f9072030415e09d0420104072030d606af2e885041fc0e0060820009e04101f00ec0618d8ba210007e83e41c80d4062826410804101cc001fa0f906d035c18209d04cfc83901a80c105d82b413a08402080c2fc83fc1dc0d406082ec15e09d042010407e01f,0x1ab51a0119c519791916185517b0173d16d91673161c1592155514bb148b143513f913e513a91302128f124611d3114610fd10b30fff0f8e0f450eba0e3a0dc90d730d1d0cb90c560c0c0bc30b1c0a7509a7095008d2084707bc06fb0697064005f7052904df046e043c03fd033c02bc0215017b0117009a0000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1916 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<9805 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank) i else 0x80000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000004001000100000000000000000001000102010000000080024000000000010000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<9806 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<9806 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<9806 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<9806 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<9806 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<9806 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<9806 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<9806 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<9806 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<9806 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<9806 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<9806 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<9806 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<9806 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<9806 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<9806 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<9806 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<9806 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<9806 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<9806 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<9806 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<9806 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<9806 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<9806 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<9806 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<9806 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<9806 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val)<9806 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val)<9806 ∧ rawSeed (1792+i.val)=rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 60, refAt (1856+i.val)<9806 ∧ rawSeed (1856+i.val)=rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1916) : refAt i<9806 ∧ rawSeed i=rootMask (refAt i) := by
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
  · by_cases he15_22 : i<1408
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
      · by_cases he18_20 : i<1280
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
          · have h := seedPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
    · by_cases he22_26 : i<1664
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
      · by_cases he26_28 : i<1792
        · by_cases he26_27 : i<1728
          · have h := seedPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
          · have h := seedPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
        · by_cases he28_29 : i<1856
          · have h := seedPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
          · have h := seedPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<9806, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1916) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<9806, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1916
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa5818280296073a00a581f4802961a2e00a5804780296012e00a5804c80296025a00a586ef8029619ee00a580cb802961bea00a584ce8029603d600a582bf80296131200a584ac8029609fe00a584978258200db04e50036c0ae400db03e30036c2fb400db0c550036c3b5c00db0cb70036c132400db04c50036c130400db07990036c0bb400db085d0036c12fc00db04c30036c131c00db006d0052c342c014b0ccb0052c271c014b0ccf0052c116c014b013f0052c157c014b06d50052c1364014b00a50089c34bc022704ff0089c273c0227064b0089c22fc0227048d0089c27941b2900a5865b80296099200a5866780296098a00a586658029614de00a585f6802961dae00a5842e80296097e00a5826180296098e00a580a080296023a00a580528044e059e011384b78372a014b0a6f0052c32dc014b04c90052c1314014b0ccb0052c333c014b01410052c0474014b02ed0052c0bac014b0bed0052c3b5c014b085d0052c12fc014b04c30052c131c014b00a50089c19ec022705910089c293402270ae1045b40296196e00a5826480296199e00a584f28029614de00a5826280296199600a580a080296023a00a5809680296011a00a5808380296098200a5876b8029617da00a58522802960e7e00a582af8029618aa00a583cc802961a1600a5815c8029607c600a581758029610ba00a5825f80296098600a585b980296117a00a5845f8029619c600a580ce802961b2a00a582dc802960f2600a5827f80296056600a586aa80296103a00a5877280296191200a583f58029609d600a5845b80296025e00a580528044e15ce011380898197a023b0107008ec2fb4023b0c55008ec3b5c023b0cb7008ec1324023b04c5008ec1304023b0799008ec0bb4023b02eb008ec2174023b04bf008ec130c023b02c1008ec2b8c023b01fd008ec2a04023b08bf008ec2794023b061b008ec3654023b011d01e7c13fc079f0d550362404fe085a013f8176804fe10f6013f8408804fe1056013f84f2804fe13ea013f8536804fe117a013f845f804fe033a013f82dc804fe035e013f84ef804fe041a013f8112804fe104e013f841a804fe118e082e8036c139400db0a6f0036c0ae400db03e30036c2fb400db0c550036c3b5c00db0cb70036c132400db04c50036c130400db07990036c0bb400db085d0036c12fc00db04c30036c131c00db04cb0036c133c00db051f0036c380400db079b0036c1d2400db088f0036c0e7c00db08330036c21ec00db08110036c20ac00db08210036c1afc00db0edf0036c1b8400db09f50036c29b400db01410036c04dc00db013f0036c2f5400db0d170036c34bc00db039d0036c0f3c00db03e70036c13fc00db03570036c0fc400db09e50036c22fc00db0caf0036c12e400db057f0036c0abc00db011f003640fc617da03f1876b80fc610ba03f1825f80fc6098603f1826380fc61c0203f183a480fc6104203f1841680fc6196e03f1826480fc6098a03f1826080fc6180e03f1844780fc614de03f1815c80fc618aa03f183cc80fc6099603f1826780fc616e603f1866280fc606c603f1871580fc61c5203f1840680fc6060a03f186ef80cca01970edd0065c139401970ef50065c29bc019702b90065c0f8c01970bed0065c315401970ed70065c32dc019704c90065c1314019704c10065c1e64019702eb0065c2174019704bf0065c130c019704c70065c2dcc019703f10065c26640197043b0065c342c01970ccb0065c271c01970ccf0065c2d0c019704ff0065c0f9401970d1f0065c03940197051d0065c157c0197071d0065c1b54019700b50065c31fc01970b9d0065c1d74019700cb0444c2f44111307930444c357409ad051d80728147609ca051d865b814760992051d8262814760982051d81758147617da051d876b8147610ba051d825f814760986051d82638147616e6051d843d814761056051d860b81476171e051d845e8147603e2051d82bf8147619c6051d83ca814760f26051d85bc814761b46051d8638814761706051d83c68147610a2095e821dc139408770a6f021dc0ae4087703e3021dc2fb408770c55021dc3b5c08770cb7021dc1324087704c5021dc130408770799021dc2174087704bf021dc130c087704c7021dc380408770b73021dc1e6c08770749021dc223c08770c07021dc34ec08770391021dc21ec08770811021dc32f40877082d021dc20ac08770821021dc31b4087700e5021dc345c087703e5021dc0fa4087703e7021dc13fc0877039d021dc0d5c08770baf021dc09dc08770cc5021dc0d8c0877042d021dc14740877080d021dc272408770bb7021dc33dc087701eb021dc2b4c08770a31021dc10ec130d03f1876e80fc609ca03f1877a80fc614de03f1815c80fc607c603f185f680fc618aa03f1876b80fc6196e03f1826480fc6098a03f1826080fc60f3203f1817680fc610ba03f1825f80fc6098603f1877b80fc61a1603f1866580fc6138e03f1866780fc6085a03f1856280fc60abe03f1838e80fc60daa03f1805a80fc609b203f1808380fc607e2088986978222609fe0889849082226139e0889824682226117e088984f28365207e3055f01f8c1b5407e304d901f8c035c07e30edd01f8c0bac07e30bed01f8c3b5c07e3085d01f8c12fc07e304c301f8c131c07e304cb01f8c133c07e30b7301f8c039407e3014101f8c222407e30b2f01f8c0fc40c310ac5827282b1617da0ac5862a82b161dae0ac5865b82b1609920ac5826282b1609820ac583cc82b1610ba0ac5825f82b1609860ac5826382b1609960ac5826782b1616e60ac5841982b1610f60ac5841582b1610420ac584f282b16117a0ac5845f82b1619c60ac580ce82b161b2a0ac582dc82b160f260ac5827f82b16035e0ac581f282b1613be0ac5868f82b1605a20ac5807282b1602820ac5863882b160daa0ac5826c82b160da60ac5838b82b16158a0884877bc2fb41def0ed7077bc21741def04bf077bc130c1def04c7077bc132c1def04cf077bc38041ded) (ReplayFast.packedGroup 3 0x4c30052c131c014b04cb0052c133c014b0e010052c2dcc014b07490052c223c014b0c070052c21ec014b082d0052c20ac014b08210052c029402270baf0089c2e3c022704ff0089c15fc022703e50089c345c0227008f0089c025c022700990089c3054022703330089c20dc1bed00a585f6802961dae00a5842e80296097e00a5826180296098e00a58700802960e9200a584158029609ca00a5843d8029605da00a584088029614da00a5841080296105a00a5865b80296099200a5826280296098200a5860380296111e00a5803680296049a00a5853780296057200a581f18029618aa00a583cc80296099600a582678029616e600a5866280296198e00a581b1802961c5600a5873180296101a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x11385f68044e148a011384cc8044e14de011381758044e16e60113845e8044e117e011386718044e1af6011384608044e0f26011383ca8044e03de011382bf8044e168a0113840c82572014b04e50052c01b4014b09990052c29bc014b02b90052c0f8c014b0cb70052c1324014b04c50052c1304014b0bed0052c3b5c014b085d0052c12fc014b) (ReplayFast.packedGroup 0 0x44e196e011382648044e098a011382608044e1dae))))
def a0 : List (Nat × Nat) := [(54,0x1c507f038418008003c810407c031), (82,0x1c50708300100079038010407c031), (101,0x3e01c00c004001e408203e), (137,0x1ac438a11e08c03fc19e0af05682a411408403c810407c031), (159,0x1ac0cba1c5070833c1780b005782b415208a), (1915,0x1c507f0380100079038013c08203e)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x12d862a804b61dae012d876e804b6196e012d8264804b6098a012d8260804b60f32012d8035804b6025a012f80cc804be10ba012f825f804be0986012f8263804be0996012f8267804be00b2012f8273804be12c6012f828f804be1c02012f81cd804be0daa012f82af804be1066012f81b2804be0b02012f8561804be1042012f8415804be105a012f8408804be10f6012f854e804be05da012f85b9804be15e2012f857c804be0716012f819b804be06ee012f8778804be15ae012f82bc804be1a92012f81d3804be074a012f80f9804be0e26012f81f4804be0ffa012f86e6804be1bca012f8659804be027a012f85be80daa025b0ed70096c0164025b0bed0096c0d94025b0edd0096c32dc025b04c90096c1314025b085d0096c3804025b039b0096c01ac025b0ac30096c139c025b06d50096c157c025b04bf0096c130c025b04c70096c0e4c025b012d0097c31dc025f0c750380404b61dae012d8700804b617da012d802c804b60736012d8273804b60daa012d82af804b610ba012d825f804b60986012d8263804b61dba012d8473804b60996012d8267804b612c6012d828f804b61066012d82c0804b6196e012d8264804b6098a012d8035804b61586012d8416804b61022012d843d804b6153a012d8175804b616e6012d8578804b615f2012d81c5804b6066e012d8380804b61a02012d82bc804b6100a012d86e9804b60226012d81d3804b613d2012d84f6804b6023a012d855c804b6196a012d8673804b607ca012d81d2804b60c9e036a808ec258c023b051f008ec1604023b00ff008ec2bd4023b011703064044e0b02011383c18044e0c32011384a88158200d70edd0035c2fb400d70ed70035c217400d704bf0035c130c00d704c70035c016400d704e70035c1b5400d7055f0035c20ac00d7087b0035c380400d7039b0035c315400d70cb70035c132400d704c50035c130400d707990035c2dcc00d704e30035c139400d7006b0089c0ae402270d0b0089c332c022709c70089c333c022708bd0089c116c0227013f0089c2794022708bf0089c338c02270d950089c0c240227036b0089c0f8402270c710089c0f94022700e5068b401ae1dba006b876b801ae1c02006b85f6801ae00b2006b81cd801ae10ba006b825f801ae0986006b8263801ae09ce006b836a801ae0abe006b8271801ae1062006b8265801ae099e006b8419801ae0df6006b8272801ae1042006b8416801ae1022006b843d801ae12c6006b862a801ae196e006b8264801ae098a006b8260801ae0f32006b8176801ae19ca006b8047801ae0232006b85cf801ae00d6011381b28044e13ca011380528044e13ea0113808980476074e011d871380476051a011d819b804761836011d841b804761be2057e8089c2fb402270ed70089c2174022704bf0089c130c022704c70089c132c022704cf0089c147c022706bf0089c366c02270d9902b04029617da00a5876b8029610ba00a5825f80296098600a58263802961dba00a5802c8029609ce00a5836a802960abe00a5841080296099600a58267802961c0200a585b980296072600a5835e8314200d70ed70035c380400d70bed0035c016400d7039b0035c139c00d7085d0035c12fc00d704c30035c131c00d704cb0035c133c00d70edd0035c1b5400d7055f0035c20cc00d704e30035c1bec00d708310035c339400d701190035c183400d7060f0035c025400d709630035c147c00d70b050035c367400d706090035c0fec00d703fd02b0401661dba0059865b80166099200598262801660982005981768016617da0059876b8016610ba0059825f801661c020059877a80166057200598035801660576005980448016600b200a58272802960a0e00a58036802960abe00a583a4802960daa00a5866580296138e00a5865080296189200a583ca802960afe00a580b680296010200a586bd8136200db0cb70036c132400db0bed0036c3b5c00db085d0036c12fc00db04c30036c131c00db087b0036c20ac1bf1006b876e801ae1dea006b8537801ae07c6006b85f6801ae18aa006b876b801ae196e006b8264801ae098a006b8260801ae0f32006b8176801ae10ba006b825f801ae0986006b8263801ae0996006b8267801ae1c02006b8036801ae197e006b8561801ae0f36006b83a4801ae111e006b8419801ae10f6006b8408801ae1056006b8410801ae014a006b86d5801ae0666006b8065801ae00de006b809b801ae1dbe006b81cf801ae0526006b80f2801ae1dc6006b84ff801ae1402006b856f801ae181e006b82d5801ae060a006b82bf801ae1312006b816f801ae004a006a8065c2fb401970ed70065c2174019704bf0065c130c019704c70065c3804019707490065c20b401970cb70065c1324019704c50065c130401970c070065c291c019704cb0065c133c0197088f0065c2084019708370065c20ac019708110065c21ec01970c550065c1e64019702ed0065c2dcc01970ddf0065c185c019706150065c0c14019702a50065c0a9c110500a585f6802961dae00a5842e80296097e00a5826180296098e00a5876e802961c0200a5865b80296099200a58262802961dea00a5803680296158600a583a480296104200a5841580296105a00a584088029610f600a5826080296180e00a5844780296197e00a585378029618aa00a583cc8029605da00a5826580296099e00a585b980296072200a5877b8029618da00a5873f802961dc600a5806f80296066600a585c280c1200db0ef50036c0ae400db03e30036c2fb400db0c550036c3b5c00db0edd0036c32dc00db04c90036c131400db04c10036c1e6400db02ed0036c217400db04bf0036c130c00db04c70036c139400db00cb0036c01b4014b09990052c029402270d0b0089c332c022709c70089c333c0227045b0089c2d0c0227013f0089c13fc022703e50089c347c0227008d0089c023c022700990089c044c023b0427008ec103c023b0cab008ec17ec023b067d008ec2624023b02b3008ec0a9c1485) (ReplayFast.packedGroup 4 0x96c045c025b02b70096c01ac025b0bed0096c3b5c025b085d0096c12fc025b04c30096c131c025b0edd0096c0164025b04e70096c1b54025b055f0096c2084025b082b0096c2044025b087b0096c20cc025b0e010096c0e6c025b0c550096c32dc025b04c90096c1314025b04c10096c1e64025b02ed0096c132c025b04cf0096c2dcc025b0af90096c0e2c025b0cff0096c1c04025b0e7d0096c2794025b0ab10096c0e4c025b0af30096c239c025b0c2b0096c0394025b0e7b0096c1fbc025b03a70096c3b8c06110117876e8045e196e011782648045e098a011785f68045e1dae0117842e8045e1c020117802c8045e0736011780358045e15860117825f8045e0986011782638045e09ce0117836a8045e0abe011784168045e1066011782658045e099e011784b18045e153a0117828f8045e06ca011782c08045e025a011784188045e160a011780978045e18de011781ef8045e15720117872b8045e022e0af48097c3b74025f00590097c3b5c025f0bed0097c0d94025f012d0097c2c14025f0e010097c0e6c025f085d0097c12fc025f04c30097c131c025f04e70097c1b54025f055f0097c20c4025f04cb0097c133c025f09630097c147c025f08330097c1604025f0cb70097c1324025f04c50097c01ac025f0ac30097c20b4025f0a9d0097c0254025f01190097c3044025f06090097c2bd4025f060f0097c1834025f03fb0097c0ff4025f0a5f055c404b617da))
def a1 : List (Nat × Nat) := [(44,0x7c02000f2041), (53,0xf8060020008203e), (54,0x1ac038a0cf05802bc08203f), (82,0x5041f00e0040013c082030), (101,0xe28478182070027810407c01f), (137,0x74037685f810007f03881900bc05001f00c005e00e), (139,0xf8057020008203e), (142,0xed46af2aa02000e2064028013407c03001780b401c004), (150,0xf8040013808203e)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa582298029610ba00a5825f802960a0e00a585b980296141a00a5804980296012200a580468029609ba00a58225802960aea00a5838f80296097a00a5861c80296072e00a583cf80296092e00a5803e802961d4e00a584f180296084e00a5870680296088a00a582178029608660bea803ec133400fb04c9003ec131400fb04c1003ec3b5c00fb0bed003ec315400fb0799003ec28bc00fb0793003ec138400fb017d003ec219400fb0453003ec26dc00fb0575003ec137c00fb04dd003ec217400fb04bf003ec130c00fb04c7003ec2dcc00fb0b29003ec382c00fb04e9003ec1d140a05006b8260801ae16e6006b802c801ae141a006b826f801ae09c2006b8660801ae0282006b804a801ae011e006b826d801ae07b2006b84ea801ae136e006b826e801ae17da006b876b801ae10ba006b825f801ae0986006b8263801ae0996006b8267801ae0a3e006b838f801ae097a006b861c801ae1c02006b83cd801ae111e006b851c801ae180e006b81c8801ae073a006b86b3801ae1276006b82b0801ae00d6007d8199801f61ade007d8348801f6127a007d806d801f6079a007d836481a2200d70e010035c223c00d70bed0035c315400d70ed70035c130400d707990035c137c00d704e10035c330400d700e50035c024c00d700910035c023400d700590035c217400d704bf0035c130c00d704c70035c132c00d704cf0035c2dcc00d708650035c28bc00d703050035c01ac00fb0ea7003ec278c00fb0427003ec383400fb0381003ec2cac1359006b8700801ae17da006b876b801ae18aa006b8260801ae0f32006b8517801ae060a006b8270801ae02fa006b8432801ae08a6006b84db801ae0aea006b826f801ae09ba006b842e801ae16e6006b8594801ae1c16006b81b9801ae0e8a0346802cc2fb400b30ed7002cc217400b304bf002cc130c00b304c7002cc315400b30edd002cc32dc00b304c9002cc131400b304c1002cc1e6400b300590035c139c00d706d50035c157c00d7087b0035c204400d7082b0035c01ac00fb00a5003ec2b7400fb03a7003ec01f4022f0e7f008bc27fc022f0337008bc01e4022f0e8101b5401f617da007d876b801f615ba007d81d3801f610ba007d825f801f60986007d8263801f609ce007d836a801f60abe007d8408801f6196e007d8264801f606ca007d8414801f619ba007d8041801f600fa011786c880cda014b006b0052c0164014b04e70052c1b54014b055f0052c3b74014b04e50052c045c014b006d0052c0ae4014b0edd0052c1394014b0bed0052c3b5c014b085d0052c12fc014b04c30052c131c014b00590052c139c014b06d50052c157c014b087b0052c01ac014b01170052c2794014b04e30052c132c014b04cf0052c2084014b0ef30052c0e4c014b06bd0052c0aec014b08110052c3154014b0cb70052c1324014b04c50052c1304014b07990052c3804014b0c530052c1174014b012d0052c0e9c014b09ed0052c2504014b02830052c0294025f03370097c01fc025f00790097c15fc025f0e6b01b54029600d600a5815d802961dba00a585f6802961dae00a5842e80296097e00a5826180296098e00a5802c8029609ce00a5836a802960abe00a584088029610f600a5809680296074e00a58272802961de600a5827180296099600a5826780296104200a581c9802960d7a00a587008029618a600a584f680296022e00a584f280296128200a5814180296146200a5816f80296014a012f8415804be117e012f8269804be18aa012f865b804be0992012f8262804be0982012f83cc804be16e6012f8555804be1dd2012f80c3804be0612012f8316804be07c2012f8638804be054a012f823c804be1a2a012f806e804be09f6012f81e9804be0186012f85678198a025b0edd0096c138c025b00590096c139c025b06d50096c157c025b006b0096c1394025b0ef30096c0294025b01170096c0aec025b0bed0096c3b5c025b085d0096c12fc025b04c30096c131c025b082b0096c21ec025b0c550096c32dc025b04c90096c1314025b04c10096c1e64025b00810096c01ec025b057f0096c393c025b036b0096c0c24025b03e107764045e09ce0117836a8045e0abe011782728045e1de6011785f68045e1dae0117842e8045e097e011782618045e098e0117843d8045e196e011782648045e06ca011780428045e0106011781d38045e1c4203368035c2fb400d70ed70035c217400d704bf0035c130c00d704c70035c3b7400d700590035c139c00d706d50035c157c00d708210035c20ac00d708110035c21ec00d70a9d0035c380400d7039b0035c315400d70cb70035c132400d704c50035c130400d707990035c0bb400d702eb0035c132c00d704cf0035c01ac022f0ac3008bc045c025b012d0097c0bbc025f0abf0097c04bc032f0dab00cbc0cdc032f083700cbc065c033303a700ccc0a4c03330ee300ccc280403330c0f00ccc0c240333057f00ccc2e0c1a8d019785b98065e1dba0197802c8065e09ce019785f68065e1dae0197842e8065e097e019782618065e098e019782658065e099e019787008065e07360197836a8065e0abe019784198065e025a0197837d8065e00d60197862a8065e196e019782648065e098a019782608065e0f32019784088065e022e019780978065e1b560197819b8065e10620197854e8065e10420197841b8065e105a019785238065e1cf2019781768065e05d6019781778065e157e019785618065e10560197843d8065e195a019786548065e06d6019782bf8065e1bd6019786a683582025f0edd0097c0bb4025f02eb0097c01ac025f012d0097c0bbc025f0abf0097c045c025f0cb70097c1324025f04c50097c2fb4025f0ed70097c2174025f0e010097c0164025f039b0097c2b0c025f04bf0097c130c025f04c70097c139c025f06d50097c157c025f082b0097c3154025f04c10097c1e64025f03930097c0294025f0c6f0097c351c025f0cb50097c0f64025f03090097c0d2c025f057f0097c2bbc19b1) (ReplayFast.packedGroup 4 0x1f6099a007d8264801f6098a007d85f6801f61dae007d842e801f6097e007d8283801f600d6007d8270801f618aa007d8260801f60f32007d8229801f609be007d8660801f60282007d804a801f60126007d8048801f6011a007d802c801f609ba007d8225801f609b6007d81ec801f6136e007d82ba801f616e6007d8517801f60f26007d8052801f60212007d8292801f61ace007d8690801f61276007d84f7801f600fa00c580628045e0daa011786188045e0a66011784768045e0546011782918045e092e011787538045e088a0117821981412018b04db0062c0f64018b0bed0062c3b5c018b085d0062c12fc018b04c30062c131c018b04cb0062c133c018b051f0062c2dcc018b04fd0062c045c018b00c50437401f609ba007d826d801f617da007d876b801f610ba007d825f801f6099a007d8264801f60a0e007d826f801f61ace007d862a801f6098a007d8260801f60f32007d8270801f602fa007d8432801f608a6007d8225801f607b2007d84db801f60aea007d85b9801f60582007d8214801f60936007d8222801f6055a007d808b801f60daa007d8299801f611da007d8291801f600fa012d8594804b61c16012d870a804b606e2012d8392819aa022f0bed008bc3b5c022f085d008bc12fc022f04c3008bc131c022f04cb008bc133c022f051f008bc382409f900a584328029609c200a585f68029618aa00a5876b80296099a00a5826480296098a00a58260802960f32))
def a2 : List (Nat × Nat) := [(44,0x3e0100041), (53,0x17e83880fe070033c180080038010406002f), (62,0x34407101fc0e0067830015c09f040010407c030)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3468062c3804018b0bed0062c3b5c018b0c550062c0c7c018b0a2f0062c0c14018b024f0062c1d24018b04d10062c1334018b04c90062c1314018b04e10062c114c018b0a410062c0e74018b0a0b0062c0e44018b04dd0062c112c018b04db0062c0f64018b05750062c137c018b085d0062c2dcc018b04290062c126c018b0b210062c1114018b03730062c0ab4018b07450062c0d1c018b0e150062c31ac018b042d0062c358c018b0a190062c0b441129006b826f801ae09c2006b8660801ae01ca006b802c801ae17da006b876b801ae10ba006b825f801ae1c02006b85b9801ae141a006b803580316018a010982838042606d2010981b38042606c601098264804261422010981b080426016a0109806b82f7a018b04df0062c1384018b0cc10062c0464018b00590062c2fb4018b0ed70062c2174018b04bf0062c3804018b0b730062c0314021304c90084c1334021304d10084c157c021307490084c3014021306d50084c042c021300b50084c2114185d00c5826f8031609c200c5866080316028200c5804a8031609b600c581ec80316136e00c5826e8031617da00c5876b8031610ba00c5825f80316098600c5826380316099600c58267803160a3e00c587008031618aa00c5826280316098200c583cc80316018a01098087804261bc2010986e78042600420109806b804260f2a0109850480426145e0109838b8042609fa010981c8804260f26010981df80426186206d48062c1384018b0bed0062c3154018b0ed70062c1314018b04c10062c1e64018b04530062c2dcc018b00590062c2834018b04df0062c3304018b01190062c0394018b00950062c0244018b008d0062c1374018b044b0062c136c018b03d90062c2174018b04bf0062c130c018b04c70062c132c018b04cf0062c147c018b071f0062c12f4018b0c390062c3804018b039f0062c1364018b03a30062c2874018b079f0062c2eec018b0a9d0062c0b34018b00b50062c12b4018b04a90062c125c018b00c50084c0cec021302d70084c0b4c021300a50084c219402130e990084c1e4c021309e10084c37a4021302730084c05e402130e9f0084c219c02130279050f401ae16e6006b802c801ae141a006b826f801ae09c2006b8660801ae0282006b8047801ae011a006b826e801ae0896006b826d801ae07b2006b84ea801ae136e006b8170801ae1dae006b862a801ae17da006b8035804260abe01098602804260daa010984768042609b201098551804260212012d81af804b60d52012d8260804b6025a012f83ca804be01b6012f8732804be0f56012f8364804be055a08708096c1aa4025b04c10096c2fb4025b0ed70096c2174025b04bf0096c141c025b04c90096c3154025b03150096c0164025b04970096c2dcc025b0c050096c137c025b04e10096c3304025b00e50096c1374025b044b0096c136c025b03d90096c2754025b09b70096c15d4025b071f0096c12f4025b08650096c28bc025b017d0096c1e4c025b01170096c278c025b0ea70096c109c025b04450096c3834025b02ad0096c2cac025b078f0096c21cc025b06ed05634045e16e60117802c8045e180a011787008045e0e92011784db8045e0b1e011785948045e0d4a0117805e8370a02130b730084c157c021306d50084c23b402130aa30084c0164021304970084c136402130c050084c3804021307490084c137c021304e10084c3304021301410084c0464021300950084c024c021304dd0084c112c021304db0084c0f64021309b70084c15d402130bed0084c3b5c0213085d0084c12fc02130dc10084c30c402130109008bc3504022f02cf008bc148c022f0845008bc0a8c022f02cb008bc163c022f00db008bc1b0c022f0cdf008bc02f4022f0445008bc21dc022f03bf008bc01f4022f04c5008bc1324022f04cd008bc1a94022f06a3008bc045c025b0e0f0096c383406550117826e8045e1dae0117862a8045e17da011781898045e061e0117817a8045e0866011785478045e0f5e011784808278200fb0bed003ec3b5c00fb085d003ec315400fb04c1003ec141400fb0e0f03cc401ae16e6006b802c801ae141a006b826f801ae09c2006b8660801ae0282006b804a801ae09ba006b826d801ae05c2006b85f6801ae1dae006b842e801ae097e006b8261801ae098e006b8265801ae099e006b828f801ae0e3e006b825e801ae1872006b8700801ae18aa006b8268801ae09f2006b8266801ae0992006b8262801ae0a0e006b8260801ae0f32006b8035801f61422007d866d801f61452007d861e801f61876007d81ce801f6162e007d84ba801f60f26007d854e801f61782007d81de815e200d704cd0035c132400d704c50035c130400d70bed0035c3b5c00d7085d0035c12fc00d705070035c137c00d704e10035c330400d700590035c01ac00fb007d008bc1e54022f0d1d008bc045c025b00db06a04045e0982011785b98045e141a0117804a8045e0122011780478045e011a0117826d8045e17da0117876b8045e10ba0117825f8045e0986011782638045e0996011782678045e0e3e0117825e8045e18720117826c8045e0746011783cf8045e0daa0117854e8045e092e011786b78045e014a011783c98045e114e011781de81f8a014b0bed0052c3b5c014b085d0052c12fc014b04c30052c131c014b04cb0052c133c014b09630052c1384014b0c550052c1304014b07990052c114c014b05750052c1374014b04db0052c147c014b04210052c31a4014b02ad0052c0294022f0e11008bc2424022f08a903e04031617da00c5876b8031610ba00c5825f80316098600c5826380316099600c582678031612c600c582708031618aa00c58260803160f3200c582298031609ba00c58225803160aea00c5826d803160a3e00c5876d80316055a00c58052803161c2a00c5848480316115207c08052c136c014b03d90052c137c014b0bed0052c3b5c014b085d0052c12fc014b04c30052c131c014b04cb0052c133c014b0d630052c241c113d) (ReplayFast.packedGroup 3 0x7af01b940426018a0109862a8042617da0109876b804261c020109818f8042609c2010980be80426049e01098229804261416010981c8804261482010984318042609ba01098225804260aea0109815f8042619be010980848043e0932010f8087804b6088a012d8213804b61446012d8639804b6132e012d80c4804b602f2012d8109804b60f6a09e08087c3804021f07490087c1344021f04cd0087c1324021f0c550087c2fb4021f0ed70087c0c7c021f04db0087c2174021f04350087c10c4021f04370087c0d5c021f07250087c364c021f02d904d0404261c02010985f6804261dae0109862a80426063e0109851780426060a010981c88042616e601098709804261c0a010981b9804260e8a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x12d876b804b610ba012d825f804b60986012d8263804b60996012d8267804b60e4a012d8752804b617ee04fa8087c3804021f0bed0087c3b5c021f0c550087c0c7c021f0a2f0087c0c14021f0a0b0087c0e44021f04dd0087c09bc021f0a410087c218c021f04e10087c2dcc021f0a310087c3814021f02810087c0d1c021f09e10087c1d14021f) (ReplayFast.packedGroup 0 0x12d826f804b609c2012d8660804b600b2012d826e804b60896012d826d804b617da))))
def a3 : List (Nat × Nat) := [(53,0xe203f81800ae040010407c030), (62,0xbf41c407e833408202c), (82,0x76a2fd071025c12807a0300132072038810406002f), (98,0x1c409404601fe0f906a833c18009f038010406002f), (132,0x71025c12808c03fc1f20cf06002b813e070028810406002f), (135,0x1c409404601fe0f9072035019e0c004f81c0082030), (139,0x1ac4cbe1c407e835417c0bc04e826810007f02080f8060019), (150,0x36d18d83880f607303781a80ae054027c13a08003081500a0041)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x19d8349806760cea019d801e806760f8a019d83e0806761262019d83388067605a6019d852b806760d82033c80ccc137c033304e100ccc33040333011900ccc0164033304cd00ccc13440333055f00ccc1cfc033306d500ccc135c03330d3700ccc2a34033300bd00ccc1c3c0333053703f84065e09ba019782258065e0aea0197824d8065e09c2019782298065e0852019782228065e055a0197826d8065e17da0197876b8065e10ba019782608065e1c2a019783c98065e0f820197811c8065e05a609da80c4c136c031303d900c4c137c03130bed00c4c3b5c0313085d00c4c12fc031304c300c4c131c031304cb00c4c133c03130d6300c4c241c1225012d802c804b609ba012d8137804b61482012d826f804b609c2012d8660804b60126012d8170804b61dae012d862a804b617da012d85b9804b60f32012d8664804b6064a012d8187804b60982012d86b7804b6098a012d85de804b60992012d8189804b6099a012d8268804b61a6e012d8534804b60632012d8733804b60f46012d805e804b60d4a012d8553804b60e2a012d812a8277a021f00590087c126c021f006b0087c0314021f0a410087c137c021f04e10087c3304021f00930087c1374021f044b0087c15d4021f0bed0087c3b5c021f085d0087c12fc021f04c30087c131c021f04cb0087c3154021f010f0096c0c6c025b04f90096c1a8c025b038d0096c114c025b04290096c05f4025b04cd0096c34dc025b04450096c1324025b06970096c0ab4025b04c50096c091c025b073b0096c24740a09010f802c8043e00d6010f80848043e0936010f85208043e10c6010f826f8043e09c2010f86608043e09ba010f82258043e049e010f85908043e021e012d809680626025e018980ba806260992018982668062609a201898350806260abe0189869b8062609ae06d480bac218c02eb024f00bac04bc02eb042900bac138402eb045300bac126c02eb04dd00bac112c02eb04db00bac0f6402eb057500bac2fb402eb0ed700bac217402eb017500c4c0b3c03130b3900c4c31ac17c901758262805d610c601758127805d6025e0175826e805d60896017582ba805d6093601758214805d609c201758229805d6088a017580be805d6148201758049805d609be017585f6805d61dae0175842e805d61c02017584f4805d614320175832b805d60912017580ec805d60b3e017580ba806260bb2018985f58062612ce0189854a8062602b6099680bac0ab402eb0a4100bac282c02eb04db00bac0f6402eb04df00bac2fb402eb0ed700bac217402eb0e0100bac380c02eb0e1900bac0e0c02eb00ff06b1404be09c2012f80be804be0852012f8229804be09ba012f8123804be0a2e012f85438265a025b00590096c2904025b04df0096c1384025b0cc10096c0464025b00e50096c025c025b04db0096c0f64025b0ed70096c3154025b0bed0096c2dcc025b03210096c1e64025b03250096c0c5c025b09ef0096c1304025b00c90096c02f4025b070f0096c1314025b06250096c1324025b04cd0096c1344025b055f0096c14dc1cd1010f802c8043e0936010f85208043e1416010f826f8043e09c2010f86608043e0126010f80488043e09ba010f82258043e0aea010f826d8043e1dae010f87008043e18aa010f85f68043e05ea010f83c98043e0616010f817f8043e08a6010f82148043e0982010f805e8043e088a010f82628043e055a010f82648043e0e76010f83df8043e099a010f817d8043e05f2010f87628386a0213049b0084c13740213026f0084c218c0213044b0084c15d4021304250084c08e4021301710084c276c021305b10084c074c021304170084c1244021301a503234031600b200c585058031609be00c5827080316198200c5804b80316012a00c5804880316011e00c580468031609b600c585f6803161dae00c5842e80316097e00c5826180316098e00c5826580316099e00c587008031616e600c583a480316111e00c581c880316071200c5826880316099a00c5826480316098a00c5826080316180e00c58062804260666010986b7804260212010f8087804b6060a012d8453804b6077a07e28087c27b4021f04dd0087c09bc021f08630087c1384021f010f0096c28c4025b0a190096c0a04025b0d870096c2784025b0a070096c05d40bd1010f862a8043e17da010f876b8043e1c02010f818f8043e0842010f83a48043e09a2010f82668043e0992010f82708043e08a6010f826e8043e0896010f826d8043e07b2010f82ba8043e10ba010f824c8043e1d82010f84d58043e18d6010f81b98043e17b6010f85b68043e001203468084c380402130bed0084c3b5c021307490084c1344021304cd0084c1324021304c50084c130402130c070084c282c021303910084c31540213031f0084c223c0213085d0084c12fc021304c30084c131c021304cb0084c133c021301090087c0c14021f07470087c1fcc1c290109826e804260896010982ba804260936010982708042618aa010985f6804261dae0109870080426063e010982298042608520109822280426055a010983a48042609a20109826680426099201098262804261482010981ce8042609b6010981ec8042609be0109842e804260472010984ed8042605a6010983e080426068e0109870a804261036010980d5804261ac601098025804260b620109844a80426054a073c8062c3804018b07490062c1344018b04cd0062c1324018b04e10062c3154018b0bed0062c3b5c018b031f0062c114c018b088f0062c134c018b00590062c2904018b039d0062c282c018b03910062c1374018b026f0062c218c018b04df0062c3304018b00e50062c0254018b00910062c0234018b04db0062c2174018b04bf0062c130c018b04c70062c132c018b04cf0062c2dcc018b0a2f0062c093c018b03050062c0314021301090087c1bac021f010f0096c1214025b04990096c04b4025f0c6b0097c0964025f02a30097c109c025f09db0097c18d4025f0c730097c11cc09f5) (ReplayFast.packedGroup 3 0x12d84f5804b600b2012d826e804b604de012d8431804b60896012d82ba804b609c2012d858e804b602e2012d84f0804b603a6012d80c2804b616e2012d8157804b60de2012d816c804b6053e0d9c8087c01ac021f00c50087c0164021f0ed70087c3154021f0bed0087c1194021f02c10087c126c021f010f0096c0624025b012d018d4062600b20189824d8062609ba018981378062614820189826f8062609c20189866080626012a0189804880626011a018982258062609b6018981ec806260aea018985f6806261dae0189842e8062616e6018982298062608520189822280626055a018980c48065e0332019782648065e098a019782608065e1c2a019780cb806760f2a019d83a2806761212))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x18987008062618aa018985f6806260642018983cc80626064a018984f780626098201898262806260992018982668062609a2018982af806260bca018980c48065e062e0197805e8065e0e1e0197829b81fc2031309eb00c4c13740313026f00c4c112c031304df00c4c136c031307af00c4c2c8c031302cf00c4c17dc03130db700c4c0a7c1805) (ReplayFast.packedGroup 1 0x62600b2018985208062614160189826f8062609c2018986608062602320189804a806261dae))))
def a4 : List (Nat × Nat) := [(98,0x3880ff06002b8100070027010406002f), (132,0x7101fe0f906a82b813e099), (135,0x7101aa0c005702000c204e02080f806002f), (150,0x7101fe0d4060027c13208002080f806002f), (151,0xe203781aa0cf06682f813e09d), (186,0x18d838814107f83e41aa0cf06002b813e09d038810406002f), (196,0x3880ff06a033c18009f04e0260100071030810406002f), (204,0x197c3880fc06a8274100071030810406002f)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa5808c80296012a00a5804880296011a00a5826e80296089600a584db802960aea00a5826d802961dae00a587008029617da00a580ce8029608a600a5807880296014a01f38113807ce099201f38262807ce03e6023f8260808fe0f2a023f83c9808fe03d6023f8702808fe1d86023f824c808fe04b2023f84d5808fe13b6023f8151808fe058a068e8113c1334044f06a50113c1344044f00bd0113c1c3c044f055f0113c1cfc044f053703f8407ce09c201f38229807ce00b201f3826e807ce04de01f38520807ce141601f38431807ce09be01f38660807ce026601f3804a807ce012601f38048807ce09b601f381ec807ce17da01f3876b807ce10ba01f38700807ce098a01f3807d807ce18d201f3824c807ce146201f38702807ce05c601f380ec807ce04fe01f382ec807ce0ef201f383418141201f704c5007dc137c01f704db007dc12fc01f704c3007dc131c01f702ad007dc380c01f70503007dc1c9401f70909007dc1efc01f70671007dc19d401f704e9007dc1d0c09a100a5826e8029604de00a5852080296141600a5843180296012a00a580488029609b600a581ec8029609c200a5826f802961dae00a587008029617da00a585b98029609ae00a581d080296067200a5836a80296153a00a580f9802960abe00a581858029609a200a5826680296099200a5826280296014a00fb8221803ee05ba00fb824c803ee18ce00fb8518803ee1c0a00fb81ac803ee03b200fb813f803ee0bb206828078c138401e304530078c27b401e300590078c137401e3026f0078c290401e30a0b0078c218c01e304df0078c330401e301190078c039401e300970078c025401e3044b0078c136c01e303d90078c15d401e30bed0078c3b5c01e3085d0078c12fc01e304c30078c131c01e304cb0078c133c01e30e010078c2dcc01e302170078c0b3c01e304990078c17dc01e30ec90078c0b1401e309e10078c0a0401e301810078c2cfc01e301e10078c065c01e302d90078c0acc01e30b2b0078c3a7401e307cd0078c183401e30e690078c13c401e300fb0078c03c4044f04d703724085e09ba021782258085e09b6021784f48085e16460217850c8085e0ea6021780e681c12042b04df010ac2fb4042b0ed7010ac2174042b0505010ac3b0c042b08a5039d407ce011e01f38453807ce011a01f3826d807ce17da01f3876b807ce10ba01f3825f807ce098601f38263807ce099601f38267807ce16e601f3836a807ce153a01f3834a807ce0fc601f381dc835ba034b04dd00d2c09bc034b044b00d2c3b04034b0c9305914067600b2019d826e8067604de019d85208067610c6019d826f8067609c2019d8660806760266019d807280676012a019d804980676136e019d826d806761dae019d862a8067617da019d85b9806760642019d83cc806761992019d819280676061e019d84f7806760982019d86b780676098a019d85de806760992019d818980676099a019d8268806760abe019d869b806760632019d80ce80696062e01a5805e806960d7201a585348253a033b022700cec1c54033b0a3100cec362c033b02e300cec0a7c033b052904aa40626021e0189803580626018a0189802c8062614820189826f8062609c2018986608062602320189804a8062617da0189876b8062610ba0189825f80626098601898263806260996018980c48067609f2019d81c6806760abe019d839f806761a6e019d834b80676033a01a584878069606de01a583f8806960e1e053680cec1384033b0c5500cec3b5c033b0bed00cec0c6c033b017d00cec114c033b09eb00cec1374033b026f00cec218c033b044b00cec15d4033b019d00d2c2784034b017900d2c3b24034b023300d2c074c034b05bb00d2c17a4034b096d00d2c1d04034b0e1700f04067609c2019d862a806761dae019d85f6806760636019d80be8067608a6019d8431806760aea019d826d806760502019d85b880676047e019d80f0806760b8a019d816c806760566019d810a806760cf2019d83948067616aa034280c4c01ac0313012d00c4c27ac0313005900c4c29040313086300c4c137c031304e100c4c33040313011900c4c0254031304dd00c4c136c03130e0100c4c0624033b017d00cec0674034b04c900d2c1334034b04d100d2c157c034b06d500d2c135c034b0d3700d2c1a84034b019700d2c2784034b07af00d2c05e4034b06a500d2c16ec034b00bd00d2c1c3c034b029f06db4067600d6019d8096806760312019d80ce8069600b201a5852080696141601a5826f8069609c201a5866080696012a01a5804880696011a01a5870080696034a01f380f5807ce1c0a01f3824c806aa03d704c500f5c130403d704db00f5c0f6403d70bed00f5c3b5c03d7085d00f5c12fc03d704c300f5c131c03d70b7300f5c140c03d7072500f5c1d1403d7067100f5c13a403d7037500f5c134403d709ef00f5c157c03d70a4500f5c14dc03d7063106d8406ae09c201ab8229806ae148201ab8505806ae10c601ab826e806ae1c0a01ab8635806ae04b201ab8213806ae13b601ab8639806ae08e605c080d2c1314034b04e100d2c05f4034b045300d2c27ac034b005900d2c1374034b026f00d2c218c034b04df00d2c3304034b00e500d2c0254034b044b00d2c15d4034b04db00d2c2fb4034b0ed700d2c2174034b0b7300d2c1ebc034b0b2300d2c2784034b05f700d2c0a04034b0b7100d2c065c034b02c500d2c0784034b02d900d2c2cac034b062300d2c0acc034b02c900d2c1ca4034b04a100d2c1ed4034b050300d2c2c9c034b021704634067609c2019d80be8067613d6019d802c806761482019d84318067609be019d8660806760232019d804a8067609ba019d826d806761dae019d87008067617da019d83c9806760616019d826080676098a019d826480676099a019d8268806761a6e019d835080676032e019d84f0806760f5e019d80bc806760d4a019d82dd80676017a019d838780676053e0db680cbc0a04032f020f00cbc08fc0b89) (ReplayFast.packedGroup 3 0x4f90078c1a8c01e3038d0078c0cbc01e30a550078c114c01e30d370078c133401e306970078c132401e304c50078c130401e30a450078c35bc01e30bbd0078c0d4c01e301650078c03c402ff010f00bfc243c02ff036f00bfc253c02ff06b905344043e02ca010f82708043e08a6010f87008043e17da010f85338043e16aa010f82ee8043e02fe010f80d88043e0afa010f82a28043e043607c28078c131401e304df0078c138401e30cc10078c025401e300910078c136c01e303d90078c26dc01e30bed0078c3b5c01e3085d0078c140c01e307250078c242401e306710078c379c0e8500a580c480296021e00a5803580296018a00a5802c80296148200a585058029609be00a58270802961982))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xf182ba803c60f5e00f1810b803c613c200f1810a803c6135600f18140803c61d7e00f18213826d2014b006b0052c0314014b00590052c2904014b0a0b0052c137c014b04e10052c3304014b00e50052c024c014b0bed0052c3b5c014b085d0052c12fc014b04c30052c131c014b04cb0052c3154014b0b730052c0624014b00a50078c0c6c01e3) (ReplayFast.packedGroup 0 0xf18127803c609c200f18229803c609ba00f18137803c60896))))
def a5 : List (Nat × Nat) := [(82,0x3880c005702000c204e02080f806002f), (120,0x2fd07102580ff07c835019e0c906002b813e09d03e81c408202f), (125,0xc6c5d10e204b825812806402b814a07d03880e006002f), (135,0x1c407c838019a0c906002b815a0a904f027411c041), (203,0x7f83781b60cf06682ec13a09a), (210,0x7101fe0f906f033c192099), (213,0x1c407f83e41e80f006a033c1900c0054827c13a098), (245,0x18d838812e09404601900ae05401c40c204101f00c005e019), (267,0x7101fe0f9072037819e0c9), (275,0x65f0b8032010007d038818406002f)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4ad0000c0004003b0a55000ec0cd4003b0975000ec1e54003b030f000ec27bc003b0ba5000ec03f4003b04c1000ec1ab4003b032d000ec1314003b04c9000ec1334003b0227000ec1344003b010f000ec157c003b0801035540006014a0001826f8000609c2000186608000602320001803580006007e000182548000605a6000182568000605ae0001805a800060216000184228000600b20001826e8000604de000185208000610c60001804a8000601260001804880006011a000182258000609b6000181ec800060aea000185f6800061dae0001842e80006015e0001822980006145e000180628000602ea000180008007601fa001d807780076044e001d826480076098a001d807d800760982001d8282800760f26001d80f580076003a0189870b8062603b20189824c806261356018982ea806260b3a01898213806260aba018980b281182003b04e1000ec05f4003b0453000ec042c003b08e9000ec2f34003b0575000ec136c003b0ed7000ec2fb4003b01e1000ec26d4003b02b3000ec0a5c003b07cd000ec1824003b001d052b4000617da0001876b8000610ba0001825f80006098600018263800060996000182678000616e60001826b800060742000181bc8000606160001854e8000610ea0001806480006076e0001800081f4202eb04e100bac114c02eb04df00bac330402eb011900bac12a402eb02d300bac02d402eb005900bac290402eb00e500bac025402eb009300bac024402eb04dd00bac112c02eb04db00bac0f6402eb057500bac2fb402eb0ed700bac217402eb04bf00bac130c02eb04c700bac132c02eb04cf00bac2dcc02eb02c100bac126c02eb042900bac066402eb09db00bac111402eb04c900bac0b1402eb00fb00bac189402eb04d700bac1b540d7900c5803580316014a00c580578031609be00c5827080316198200c5808c80316007e00c582548031605a600c5805a80316021600c5842280316095a00c5804a80316179a00c583208031600b200c5826e8031604de00c5850580316026600c5807280316089600c584db8031609b600c58700803160d8200c58062805d601de01758096805d602ea0189826480626099a018985ef8062609a2018983ae806260e860189839b8062600ea07cc80bac137c02eb04e100bac330402eb011900bac12b402eb00fd00bac016402eb04dd00bac09bc02eb04a900bac0b4c02eb044b00bac1b0402eb0a2f00bac02d402eb010b00bac039402eb009500bac024c02eb009100bac023402eb04db00bac0f6402eb0bed00bac3b5c02eb085d00bac12fc02eb04c300bac131c02eb04cb00bac133c02eb0b7300bac131402eb04c100bac141402eb085100bac1e4c02eb080300bac055402eb050300bac37a402eb080100bac257c02eb03eb04f74055609be015585f6805561dae0155842e805561c0201558701803c2025b09eb0096c1374025b026f0096c112c025b04e10096c1214025b04870096c3b24025b05eb0096c2dc413c100f184f5803c609c200f180be803c608a600f1826e803c604de00f18520803c6141600f18431803c60aea00f1870b803c6167e00f180f0803c6136a00f18249803c602aa00f184f981e92018b0a2f0062c042c018b04dd0062c09bc018b0a410062c218c018b00950062c112c018b04db0062c0f64018b04e10062c137c018b0bed0062c3b5c018b085d0062c12fc018b04c30062c131c018b04cb0062c133c018b04d70062c0e84018b030b0062c2a74018b08750062c2f0c018b02970062c031401e30e170078c0a0401e30ec904f0403160daa00c582af8031609a200c5826680316099200c582628031609c200c580be8031608a600c582ba8031609b600c5825f80316098600c5826380316099600c582678031603c200c584da80316056600c58282803160f9a089e8057c137c015f04e10057c3304015f01190057c00fc015f04a90057c0b4c015f00b50057c0164015f04dd0057c09bc015f0a410057c282c015f00e50057c112c015f0ed70057c3154015f0bed0057c2dcc015f07990057c0c94015f04c10057c1314015f04c90057c1334015f0bdf0057c089c015f04d10057c1b04015f075d0057c04b4015f06eb017a400fe177e003f802c800fe09ba003f8137800fe1482003f8431800fe09be003f8270800fe1982003f8072800fe012a003f8048800fe011a003f826d800fe07b2003f85f6800fe1dae003f842e800fe097e003f8261800fe098e003f8265800fe099e003f8700800fe18aa003f85b9800fe0e92003f8447800fe063e003f81ce800fe0666003f8268800fe145e003f8266800fe060a003f8264800fe1006003f8262800fe163e003f8057800fe0982003f81b9800fe180e003f836c800fe1bd2003f8724800fe007e00c5870b803160e2a0ec2801fc137c007f04e1001fc3304007f008d001fc2dcc007f0e01001fc1d24007f04d1001fc1334007f04c9001fc2fb4007f0ed7001fc3154007f031f001fc28bc007f0305001fc136c007f03d9001fc0244007f0095001fc2174007f04c5001fc1304007f0c07001fc37a4007f017d001fc114c007f079b001fc04cc007f0093001fc15d4007f04bf001fc130c007f04c7001fc132c007f04cf001fc147c007f01e1001fc26d4007f02b3001fc0d5c007f0673001fc1ee4007f07d5001fc00fc0ac100a5802c8029600d600a5852080296141600a5826f8029609c200a5866080296012a00a5804980296012200a580468029609b600a581ec8029617da00a5876b8029610ba00a5825f80296098600a5826380296099600a58267802960a3e00a587008029618aa00a585b980296018a00a58052803c6180a00f1818e803c611fe00f1868e803c609fa00f18198803c6072a00f181c3803c609a200f18517803c613de00f18266803c6060600f18264803c6098a00f180ba803c6098200f18580803c601e2018980bf806260a0601898392806260ce2018986d8806260a6e063080bfc28bc02ff0a4100bfc282c02ff0e0500bfc12640355) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xc550000c2dcc000300a50000c190400030001000ec3014003b031d000ec23fc003b04fd000ec0e44003b0395000ec1344003b09ef000ec2eec003b010b000ec2e94003b04cd000ec0cc4003b08e9000ec0dfc003b04c9000ec28bc003b04c5000ec0c0c003b04c1000ec2c04003b0de9000ec0074007f0371001fc02c40fe1001d826e800760896001d813780076121a001d826f8007617da001d876b8007610ba001d8700800760db2001d872480076025a001d825d8007602aa001d85de81412000300a50000c1904000300590000c01ac00030a410000c282c000304df0000c138400030cc10000c0464000302e10000c3b5c00030c550000c2fb400030bbf0000c00fc0003010b0000c02d40003) (ReplayFast.packedGroup 2 0x300590000c01ac00030a410000c282c000304df0000c138400030cc10000c0464000300950000c024c000300910000c0234000304db0000c0f6400030bed0000c3b5c0003085d0000c12fc000304c30000c131c000304cb0000c133c0003051f0000c38040003))))
def a6 : List (Nat × Nat) := [(0,0xe2030015c08002080f806002f), (120,0x1c407f83e41e00e406a03241800ad054829013e09d), (150,0x3880ff07c83c01ca0d4067032415c09f), (191,0x7101fe0f9078035019e0c806002a413e09d)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x44b007dc136c01f703d9007dc26dc01f70bed007dc3b5c01f7085d007dc12fc01f704c3007dc131c01f704cb007dc133c01f702b1007dc097401f709dd007dc2ff401f707f9007dc2e8401f70383007dc392401f706d9007dc390401f70c73007dc0744153500ef8270803be02fa00ef8229803be10fa00ef826e803be089600ef824b803be1652001c8057c2dcc015f00590057c2834015f04df0057c1384015f0cc10057c0394015f0ed70057c3154015f0bed0057c1e64015f03270057c0c94015f04c10057c2844015f04c50057c0c74015f04c90057c02bc01df031b0077c02d401df00d705ef402be17da00af862a802be1dae00af83cc802be098200af8262802be099200af8266802be09a200af82af802be00b200af85b9802be141a00af8192802be142200af818e802be09c200af822a802be092e00af8190802be13de00af8193802be09be00af8660802be028200af8048802be011e00af8046802be09b600af81ec802be015e00ef8187803be01b600ef8732803be14ba00ef84a6803be0f5600ef8167803be0ce200ef817a803be1c7a03108057c2fb4015f0c550057c3b5c015f07990057c1304015f04c50057c1324015f04cd0057c1344015f055f0057c0164015f0b730057c2834015f03250057c2844015f031d0057c1384015f04550057c125c015f03210057c27bc015f03270057c137c015f0cc10057c0504015f01190057c0244015f008d0057c1374015f044b0057c15d4015f00af0077c0c5c01df0dbd0077c0c4c01df01ad0077c26cc01df06ab0077c1d1401df02f50077c1d64181900af80b6802be17da00af862a802be1dae00af83cc802be098200af8262802be099200af8266802be09a200af82af802be00b200af8508802be063a00af8190802be13de00af843e802be09be00af8270802be198200af80a0802be012200af826d802be07b200af826e802be0f5e00af8384802be015e00ef82f2803be018a00ef83a8803be059e00ef84f2803be13be00ef80db803be142a00ef8329803be055e00ef833881aaa018b04e10062c1374018b02cb0062c163c018b08970062c061413c100af80b6802be09c200af822a802be092e00af826e802be089600af826d802be1c0200af85f6802be1c5a00af80b8802be1a0600af8760802be19a600af845e802be039e00af86ed8154200d70b730035c016400d70a0d0035c000400d704df0035c138400d70cc10035c050400d700e50035c136c00d703d90035c275400d709b70035c2fb400d70ed70035c217400d704bf0035c130c00d704c70035c132c00d704cf0035c1c7c00d704bd0035c30e400d70e010035c315400d707490035c223c00d7031f0035c28e400d7039d0035c134400d704530035c125c00d70bff0035c133400d70c090035c132400d704c50035c130400d700a50035c1e5400d70a2f0035c05f400d7006b0057c0c14015f03890057c035c015f063b0057c0dcc015f00af0062c092c018b0e0f0062c145c018b00c50077c229401df05cf0077c1b2401df08d10077c0b640ea900c5802c80316092e00c585f6803161dae00c5842e80316097e00c5826180316098e00c5826580316099e00c5874b838ca015f0e010057c223c015f0bed0057c3b5c015f085d0057c12fc015f04c30057c131c015f04cb0057c133c015f0b730057c0e04015f0b1f04d64029618aa00a585f6802961dae00a5870080296063e00a584478029609be00a5827080296198200a580a080296011e00a580468029609b600a581ec8029613aa00a584db8029610ba00a5825f80296098600a5826380296099600a582678029616e600a5834880296127a00a5806d802960d1200a583d5802960d9200a5818280296055a0c688035c380400d707490035c134400d704cd0035c132400d704c50035c2fb400d700590035c3b5c00d70bff0035c125c00d704e10035c315400d7031f0035c114c00d7088f0035c21f400d704df0035c330400d701410035c039400d700930035c024400d7008d0035c137400d7044b0035c26dc00d705750035c217400d704bf0035c130c00d704c70035c132c00d704cf0035c2dcc00d70a2f0035c05f400d703050035c007400d702c10035c3b6c00d70b290035c1c4400d707550035c0ab400d703730035c0b6400d707450035c032400d709dd0035c323c1d39001d82708007602fa001d867d8007608a6001d82ba8007609be001d87538007613c6001d84f080076084e001d861b800761202001d874c8007619ae001d844e80076036e001d843c81652000300590000c2fb400030ed70000c217400030e010000c315400030b730000c0004003b02b9000ec3384003b0bc7000ec3314003b0cc7000ec0c7c003b0b37000ec274411d90001826f8000609c2000186608000601ca0001802c8000605c2000185f6800061dae0001842e80006097e000187008000618aa000185b98000600d6000185058000614820001800080076062a001d82838007606ce001d81b18007606c2001d826480076099a001d826880076003a00a5835180296016a00a586ac8029617be00a58436802960eba00a58517802960dd602fc800ec2fb4003b0ed7000ec1c7c003b04bd000ec3804003b0363000ec0164003b0a41000ec0d9c003b04df000ec1384003b0cc1000ec2174003b04bf000ec141c003b04c9000ec1334003b04d1000ec34dc003b078f000ec282c003b0361000ec3154003b0315000ec0394003b0091000ec0234003b02e1000ec2dcc003b001d0052c21b4014b003f0052c0d74014b00bd0052c1ae4014b0a6904a7400fe09ba003f8137800fe09c2003f8170800fe057a003f836c800fe13da003f810b800fe0932003f812b800fe154e003f80c08065a003b0ed7000ec2fb4003b0a0b000ec0d84003b06a9000ec3154003b0315000ec218c003b04e1000ec1374003b085d000ec3804003b0b73000ec28bc003b017d000ec093c003b02fd000ec04bc003b0197000ec2784003b07af000ec0d74003b017f000ec1d140a05) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xbed007dc3b5c01f7085d007dc12fc01f704c3007dc131c01f704cb007dc133c01f70e01007dc03bc01f708ed007dc178401f703a9007dc0c2c01f706d5007dc2a7401f7055f007dc134401f704cd007dc132401f704c5007dc03ec021705030085c36c40217029b0085c042c021f09e30087c2784021f09970087c335c021f0b2b0087c26b40705010b802c8042e17da010b876b8042e10ba010b825f8042e0986010b82638042e0996010b82678042e16e6010b81608042e0db2010b83888042e1656010b83f780e0a01f706d5007dc157c01f704d1007dc133401f704c9007dc131401f70e01007dc016401f700ef007dc05b401f7087d007dc137c01f704e1007dc330401f70093007dc137401f7) (ReplayFast.packedGroup 2 0x42e10fa010b82708042e09ba010b80cd8042e0862010b850a8042e036e010b80da8042e143e010b80c78265a01f70001007dc01ac01f700af007dc3a5401f704e1007dc05f401f70a2f007dc282401f70b73007dc016401f70a0d007dc21f401f704df007dc330401f700e5007dc024401f7008d007dc137401f7))))
def a7 : List (Nat × Nat) := [(0,0x3880c0057020008203e), (14,0x3880fd07a03c01a80cf05c02bc13e09d), (31,0x32f87101fe0f9067833419209d), (53,0xe203f8180080038010407c030), (82,0xe203d010007f038018408201f), (87,0x1c407f030015e09c04001c4082030), (98,0x6b10e2035814009f04701fc0c205f), (119,0x1c407e83e41e00cf06482bc13e09d), (125,0xe203f819e0c9060027c100061027010407c030), (133,0x3880f906782bc1520a5050827c134084)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f7823d8278203e704dd00f9c066c03e7087d00f9c138403e7018f00f9c06dc142d01b5826e806d6089601b582ba806d609c201b58213806d6085e089a80cec125c033b018900cec1374033b019b00cec1384033b045300cec21f4033b024b00cec1d34033b018f00cec31ac033b07a100cec10a41d45018f84eb8063e09ba018f80cd8063e10fa018f84f28063e13be018f850f8063e04e2018f82aa8063e0aae018f820e8175a031304e100c4c114c0313042100c4c31ac1c79010b81668042e09c2010b80008042e00d6010b80578042e08a6010b843e8042e0aea010b826e8042e00b2010b85f68042e057a010b83848042e0312010b80c78042e0bba010b80cc8042e1656010b808580676021e019d80ce806d6036a01f380f5807ce13c201f380c0807ce048201f3813d807ce0a8a01f3829e807ce11ae01f3844e8166203d7044b00f5c09cc1d9101b585f6806d61dae01b5842e806d6097e01b58261806d6098e01b58265806d6099e01b5826f806d609c201b58660806d600b201b58595806d61c8601b5824b806d610fa01b5815b806d601ca01b58049806d6012201b58047806d609ba01b58225806d609b601b581ec806d6136e01b582ba806d61c0201b585b9806d61c8e01b584f2806d613be01b582e7806d6138201b5816a806d6036e01b58213806d60a9e01b5844d806d6053e01b58156806d60f9e01b58427806d6066a01b58179806d6139a01b58195806d6065a01b584f7806d612be01b5833a806d611f209ac80cec125c033b045300cec112c033b024900cec3b6c033b042900cec08d4033b0eb300cec17c4033b0e4700cec07ec0c890199824b8066609c2019982298066609be01998125806660e9a019984ef8066604ae019981328066603ee0199846a806660baa019980ed80666088205ee80c7c125c031f04e100c7c114c031f087d00c7c1374031f044b00c7c15d4031f042100c7c08f4031f0c6900c7c063c03330e9b00ccc391c0333064500ccc3abc0333040d00ccc06040333024102f64063e08a6018f81248063e1922018f87598391a0313000100c4c0164031304dd00c4c1c24031302bd00c4c125c0313006b00c4c02bc031304df00c4c138403130cc100c4c039403130bed00c4c2dcc0313070700c4c2b2403130b2b00c4c042c0313010f00c4c0624031f04c500c7c1324031f04cd00c7c1344031f0daf0350406260562018980008062610fa0189826f8062609c201898660806260282018980728062601260189804780626136e0189826d8062617da0189876b8062610ba0189825f80626098601898263806260996018982678062616e6018982608062613ba018983ca8062601b60189871b806260f9e0189852d806260e9e018986cc80626053e018985fe8221202eb024900bac3b6c02eb042900bac10bc0ec5010f826f8043e09c2010f86608043e01ca010f80478043e011a010f85f68043e1dae010f842e8043e097e010f82618043e098e010f82658043e099e010f838f8043e097a010f85b98043e09b2010f872280cea021704df0085c138402170cc10085c0504021700e50085c023c021700590085c0b8402170ed70085c2fb402170b730085c0c34021702f70085c0c1c021702f10085c1a440217093d0085c036c021706250085c21ac0217050f0315403ee09c200fb8000803ee00d600fb8057803ee08a600fb85b9803ee00b200fb8506803ee09be00fb8660803ee012200fb8046803ee09ba00fb8225803ee0aea00fb826d803ee1dae00fb8700803ee17da00fb8504803ee145e00fb80be803ee01f6010b81ca8042e070e010b81818042e092e010b80778042e003a010b81b88042e0492010b876d8042e0c92010b82148042e0bda010b82068042e0216010f81a28043e000e010f807581df201f70001007dc01ac01f700af007dc28bc01f70a09007dc2dcc01f70059007dc283401f704df007dc138401f70cc1007dc046401f700e5007dc024c01f70091007dc26dc01f704db007dc2fb401f70ed7007dc217401f704bf007dc130c01f704c7007dc132c01f700fb0087c13e4021f06a30087c0e34021f038f0087c0c04021f04cd0087c1324021f04c50087c043c02eb007d00bac383c02eb015500bac36f402eb011701b74055617da0155876b8055610ba0155825f805560986015582638055609960155827c805560d46015582668055609920155826280556098201558522805560e7e015582af8055607b2015581a180556114a0155833a805560eda08f8808bc125c022f079d07194043e17da010f876b8043e10ba010f825f8043e0986010f82638043e0996010f827c8043e1c02010f85b98043e1302010f86d780df201f70001007dc01ac01f700af007dc138401f7017d007dc28bc01f70b73007dc016401f70a0d007dc21f401f704df007dc330401f700e5007dc023401f704db007dc0f6401f70bed007dc3b5c01f7085d007dc12fc01f704c3007dc131c01f704cb007dc133c01f7016d007dc03ec021f010f008bc23b4022f03a9008bc0c2c022f0379008bc1b54022f00c9008bc02f4022f0625008bc0b2c022f0711008bc16ec022f02a504374043e09c2010f80be8043e145e010f82298043e10fa010f826f8043e1982010f808c8043e00b2010f826e8043e0896010f82ba8043e1dae010f87008043e17da010f824b8043e003a010f81608043e0492010f876d8043e0c92010f82148043e0bda010f81568043e081a010f80858043e021e011782628045e0992011782668045e0d4a011782688045e1b7a011782af8045e0daa0117826c8045e022e0155817d8055616720e3a8087c137c021f04e10087c3304021f00e50087c024c021f00910087c0234021f04db0087c0f64021f09b70087c0164021f0bed0087c3b5c021f085d0087c12fc021f04c30087c131c021f0b730087c1304021f05030087c1e4c021f06750087c1d14021f037b0087c13a4021f03750087c1344021f09ef0087c157c021f0a450087c38fc021f007d0087c2cac1bb1) (ReplayFast.packedGroup 4 0x43702cd010dc2fb404370059010dc0604043705dd010dc125c043704e1010dc114c0437087d010dc137c04370cc1010dc0394043704dd010dc112c04370575010dc136c04370e01010dc2dcc04370e47010dc2794043705cf010dc2704043701f7010dc109c04370b2b010dc226c0437040d010dc2694043705e3010dc075c043702c9010dc1634043705b7010dc188c043705a3010dc073c043702c502e34060609c2018182298060609ba01818225806060aea018180c08086e1d36021b859d8086e04720c9080c0c125c03030c6900c0c10840303087d00c0c13740303044b00c0c15d4030304e100c0c391c0303064500c0c10240303040d00c0c085403030e1f00c0c06040437024105444085609c2021582298085609ba02158225808560aea0215811c8324203ef045300fbc092c03ef074d00fbc145c03ef09df00fbc075c0b19019d807d806760216019d802c80676092e019d81668067609c2019d80008067600d6019d80578067608a6019d826e806760896019d826d8067607b2019d84db806760aea019d87008067617da019d84d9806760336019d80c4806760bba019d80ce807de165601f782d0807de02ea01f780da807de117e01f7832e807de03e601f7812c807de086201f783d0807de0baa01f782d7807de05ae01f78202807de082a01f7820c807de0f1201f782cc807de120601f7816c807de04e601f7810f807de141e))
def a8 : List (Nat × Nat) := [(125,0x1c407f030013e080027010407c030), (133,0xe203f81fa0cf064830013c080030810407c030), (135,0x1c407f027810007e0308140082019), (139,0x1c407e83e419a0c905782a413e09d), (170,0x12c09403381580a8038813808203c01d80dc06002d), (186,0x3f41aa0cc05e02e01640ac054828013a090), (192,0xe203f41f20cf05782a013a099), (196,0xe203e41e80cf05782a413a099), (199,0x1c407c83a81c80cf05782a413c098), (204,0xe203f41f20e6066832414009d), (206,0xe203f81fa0cf06002a4100061027010407c030), (218,0x3880fd07c82a413a085), (245,0xf9072835c1920b7), (249,0x1c407c839019e0af0548278130084), (251,0xfd07a039019e0cd05f02ec16e0b0057827410a03b), (266,0xe203f41f20d505602a013a099), (269,0x1c407e839019e0c806002bc15009e04e82000c2041)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbfb007fc367c01ff037f007fc045c01ff0371007fc02c401ff057b007fc3a840f4100fb802c803ee092e00fb8020803ee000200fb8035803ee015e00fb826f803ee09c200fb8660803ee023200fb8072803ee012200fb826d803ee17da00fb876b803ee10ba00fb825f803ee098600fb8263803ee099600fb8267803ee0a3e00fb805a803ee01ae00fb826c803ee12c600fb807f803ee069e00fb8085803ee01f6010f81c28043e18d2010f84598043e055a010f84548043e0cea010f852c81582021706d50085c157c021704d10085c1334021704c90085c131402170bed0085c3b5c02170a9d0085c137c021704e10085c3304021700930085c0244021704db0085c0f64021709b70085c217402170e0f0085c01f4021707e50755403fe01ae00ff826c803fe0daa00ff8035803fe008200ff805a803fe00b200ff824b803fe142200ff8000803fe015e00ff826f803fe09c200ff8660803fe01ca00ff826e803fe089600ff826d803fe17da00ff876b803fe10ba00ff825f803fe098600ff8263803fe099600ff8267803fe076600ff85b9803fe134e00ff807f8042e0676010b80878042e14fe010b81868042e0c4a010b82108042e18d2010b81628042e0352010b80d38042e0b8e010b80e8816c201ff0bed007fc3b5c01ff0001007fc26cc01ff00d7007fc0d6c01ff04d9007fc1b5401ff055f007fc134401ff03a3007fc01ac01ff0041007fc02d401ff00af007fc137c01ff04e1007fc330401ff0119007fc039401ff04db007fc0f6401ff09d5007fc26dc01ff0059007fc217401ff04bf007fc130c01ff04c7007fc132c01ff04cf007fc2dcc01ff0a2f007fc0c3401ff00fb007fc045c01ff04e9007fc18ec01ff083b007fc24cc01ff091f007fc1b2c01ff089f007fc21a416c900d780358035e008200d7805a8035e09be00d782708035e198200d780a08035e023200d7826d8035e17da00d7876b8035e10ba00d7825f8035e098600d782638035e099600d782678035e0da600d780838035e01ae00ff84228329201f70bed007dc3b5c01f7085d007dc12fc01f704c3007dc131c01f704cb007dc133c01f70b73007dc136401f7030d007dc0e1401f706d5007dc1bbc01f7091f03f74010600d60041800080106056e0041826f8010609c200418660801060282004180478010609b6004181ec8010613aa004184db8010600b2004185f6801061dae0041842e80106097e0041826180106098e004182658010616e60041807d80106008200ff827c803fe0d4600ff81c7803fe065e00ff82af803fe0e7e00ff8602803fe1cca00ff8266803fe01b600ff852e803fe099200ff8364803fe079200ff81e582fea008300fb0020c00040083006b0020c02bc00830b730020c016400830a0d0020c137c008304e10020c3304008301410020c0464008300990020c025c008300910020c023c0083008d0020c136c008303d90020c2754008309b70020c137400830bed0020c3b5c0083085d0020c12fc008304c30020c131c008304cb0020c133c0083051f0020c1c7c008304bd0020c03fc00830c050020c2874008304d10020c1334008304c90020c1314008304c10020c1e540083010b0020c23b4008303950020c2a7400830c9d0020c28a40083030b0020c00940083068b0020c0efc008306390020c180c008303ed0020c13a4008302990020c1424008302ad0020c1cac0083034d0020c36c40083074b0020c0f240083004100aec00bc02bb0bc503724042e16e6010b826f8042e09c2010b86608042e0282010b80478042e1dae010b85f68042e00b2010b86028042e09a2010b82668042e0992010b82628042e0982010b83ca8042e127a010b83488042e0232010b80468042e09b6010b81ec8042e13aa010b84db8042e09ba010b842e8042e097e010b82618042e098e010b82658042e099e010b828f8042e1422010b824b8042e11fe010b827e8042e0dbe010b84f78042e0216015d81a2805760302015d82ee805760f26015d8012805760d16015d81df805760c72015d830180576058a015d81f68057606e2015d83d6805760a12015d80cc805760792015d80208057606fe015d8386814d2021704970085c3b5c02170bed0085c1e54021704db0085c0f64021704dd0085c2dcc0217019b0085c0624021701b50085c1e4c021701f30085c0094021703bf0085c1e84021702990301403fe01f600ff8000803fe00d600ff8057803fe16e600ff802c803fe141a00ff826f803fe09c200ff8660803fe028200ff8072803fe011e00ff8046803fe09ba00ff8225803fe09b600ff8170803fe17da00ff876b803fe10ba00ff825f803fe098600ff8263803fe099600ff8267803fe076600ff838f803fe097a00ff8700803fe059a00ff807f8042e11da010b82f08042e0752010b84ba8042e0daa010b83488042e127a010b864e8042e0abe010b871b8042e0d0e010b83d58042e09a2010b815f8042e19be010b805e8042e0616010b82748042e047a010b864a8042e0df209e4807fc0b3401ff00fb007fc138401ff0001007fc01ac01ff00af007fc114c01ff087d007fc016401ff04dd007fc112c01ff0575007fc2fb401ff0497007fc042c01ff019d007fc060401ff05dd007fc086c01ff0485007fc057401ff023f007fc03fc02f701ad00bdc26ac02f7043500bdc288402f7059d00bdc10a402f70e9900bdc056c02f709e100bdc22f402f7027300bdc067c02f7017b00e9403fe00b200ff85f6803fe165600ff815b803fe09be00ff8270803fe198200ff808c803fe1dae00ff842e803fe1c0200ff82e7803fe1d5200ff84e0803fe05b200fe811fc1374047f044b011fc15d4047f04e1011fc109c047f0437044d403fe00b200ff85f6803fe165600ff876b803fe1a4a00ff8306803fe06a200ff807f80db202bb04e100aec114c02bb087d00aec137c02bb04dd00aec380402bb0bed00aec092c02bb0e0f00aec235402bb05cf00aec076c02bb01d900aec145c02bb054500aec150c02bb015d011fc067c1179) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xc05003ec287400fb04fd003ec134400fb0a13003ec250c00fb0d55003ec041c00fb078b003ec133400fb06df003ec0cc400fb04c9003ec0b0400fb0a2f003ec131400fb0303003ec130400fb0b01003ec03fc00fb0345003ec36c400fb007d0085c0dfc021700ad0085c21140ae1007d84db801f609be007d826d801f617da007d876b801f610ba007d8707801f600fa010b87568042e009a0530807fc2dcc01ff0059007fc301401ff04d1007fc133401ff04c9007fc2fb401ff0ed7007fc217401ff04bf007fc130c01ff04c7007fc132c01ff04cf007fc147c01ff0a11007fc13f401ff02b7007fc137c01ff04e1007fc330401ff0119007fc136c01ff03d9007fc137401ff02b1007fc066c01ff) (ReplayFast.packedGroup 2 0xfb0041003ec190400fb0001003ec01ac00fb00af003ec2dcc00fb0059003ec283400fb04df003ec138400fb0cc1003ec050400fb0119003ec024c00fb0091003ec023c00fb008d003ec137400fb04db003ec2fb400fb0ed7003ec217400fb04bf003ec130c00fb04c7003ec132c00fb04cf003ec147c00fb0a11003ec03ec00fb))))
def a9 : List (Nat × Nat) := [(32,0xe203f8180080027010407c030), (62,0xe203f81fa0c0040010407c030), (107,0x1c407f030010007f030810407c030)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4c300aec131c02bb04cb00aec05f402bb09d900aec277c02bb02d100aec042c02bb04f900aec0e3402bb035300aec157c02bb073f03f04042e10fa010b87188285201af09b3006bc016401af0ec3006bc138401af0453006bc290401af0a0b006bc137c01af0cc1006bc039401af0bed006bc3b5c01af085d006bc12fc01af04c3006bc131c01af04cb006bc380401af0b73006bc28bc01af06fd006bc38e401af032f006bc0dbc01af04f9006bc02f4071900af8270802be00d600af8229802be00b200af826e802be008200af8137802be148200af8505802be000200af843e802be09be00af8660802be026600af8049802be012200af8047802be011a00af8225802be09b600af81ec802be13aa00af84db802be0aea00af85f6802be1dae00af842e802be097e00af8261802be098e00af8265802be099e00af828f802be09aa00af81d9802be1c0200af85b9802be0f3600af83a4802be111e00af81ce802be072200af8268802be099a00af8264802be098a00af8260802be180e00af80578035e068e00d7806b8042e0666010b808b8042e060a010b82108042e0216015d81c48057614fe015d86fb80576052e015d81e3805761d76015d83648057603b2015d813f805760502015d86b880576140e015d814f805761936015d809880576090a015d84d58057609ee015d83ea80d5a026309ff0098c277c026301a102a64045e09be0117826d8045e17da0117876b8045e10ba0117825f8045e0986011782638045e0996011782678045e16e6011785928045e1b6201178017818f202170ed70085c380402170bed0085c282c021703910085c29040217039d0085c223c0217087d0085c136c021703d90085c15d4021704e10085c13740217085d0085c12fc021704c30085c131c021704cb0085c133c0217010b008bc043c022f02c1008bc03fc022f0ab1008bc0e04022f0b2b06d04043e09ba010f81378043e10fa010f82708043e13da010f85188043e1432010f81408043e0342010f838582782021704210085c1384021704530085c13740217044b0085c15d402170e010085c2fb4021704990085c26ac02170c690085c173c021704370758403fe084200ff8229803fe089600ff824d803fe047200ff8123803fe1c8e00ff83ef817c201af0e01006bc3b5c01af0bed006bc0d1c01af0749006bc134401af04cd006bc132401af04c5006bc130401af0c07006bc016401af0a0b006bc0e4401af0a41006bc0e7401af088f006bc138401af0453006bc137401af026f006bc137c01af0cc1006bc039401af0099006bc024c01af0091006bc023401af044b006bc26dc01af085d006bc12fc01af04c3006bc131c01af04cb006bc133c01af0b73006bc28bc01af017d006bc0c1401af09d9006bc1d1401af0db1006bc0dcc01af00d7007fc0e2401ff0803007fc2c7c01ff06d9007fc03ec01ff0715007fc17dc01ff0357007fc229401ff02c5007fc013401ff077b007fc20e401ff01310310403ee13d600fb8137803ee13fe00fb84ef803ee16e200fb80d0803ee04aa00fb82eb803ee040e09e0806bc137401af044b006bc138401af0269006bc093c01af0e95006bc2dc401af0b2104f0402be1c0200af83a4802be09a200af8266802be099200af85f6802be1dae00af802c802be148200af81ce802be0f3600af8270802be08a600af826e802be04de00af8505802be10fa00af815b802be09be00af8660802be026600af8049802be011e00af842e802be097e00af8261802be098e00af8265802be099e00af828f802be16e600af8158802be136600af8761802be120600af85fd802be13fe00af8152802be0f7200af83ea802be09e600af8276802be04fe00af80db802be13b200af859f802be0ca600af80be802be059600af814f802be0ede03328035c016400d704dd0035c010400d7026f0035c290400d70a0b0035c000400d704df0035c138400d70cc10035c04cc00d701190035c039400d70ed70035c380400d70c550035c2fb400d70b730035c0c7c00d703210035c1e6400d703250035c0c7400d709ef0035c130400d704c50035c132400d704cd0035c134400d7055f0035c01ac015f03110057c02bc01af031b006bc02d401af0dd1006bc200401af0105039c402be17da00af862a802be1dae00af8000802be00b200af826e802be008200af8137802be148200af8192802be00d600af8188802be1c0200af818f802be09be00af8270802be198200af83cc802be098200af8262802be099200af8266802be09a200af869b802be063200af8505802be063a00af8664802be01ca00af8048802be011e00af8046802be09b600af85b9802be00fa00af8187802be0b5a00af805e802be062e00af80578035e05ea00d783d58035e004a00d786d88035e14d200d780178129a017b00bd006bc1ae401af0a6904a7402be04d200af84d4802be09ba00af8137802be10fa00af8225802be09c200af826d802be1c0200af85f6802be0e1200af8760802be034a00af84ef802be13da00af8144802be036e00af83d1802be0f2200af8457802be0b9e00af80e68154a00fb0269003ec282c00fb04e1003ec137c00fb04dd003ec093c00fb016d003ec195c00fb01db003ec302c00fb05e5044b401ae17da006b862a801ae1dae006b83cc801ae0982006b8262801ae0992006b8266801ae09a2006b82af801ae0642006b84f7801ae1c02006b818f801ae09be006b8270801ae1982006b808c801ae012e006b826d801ae07b2006b84ea801ae1366006b8481801ae0626006b8152801ae01fa006b83f0801ae0a5a006b845181842008300010020c137c008304e10020c3304008301410020c023c008300590020c13740083044b0020c136c00830bed0020c3b5c0083085d0020c12fc008304c30020c131c008304cb0020c133c0083051f0020c380400830b730020c28340083006b0020c02bc00830041003ec01f401af08ed006bc0ea401af0d33006bc1b5401af078b006bc035c01f70795007dc282409f9) (ReplayFast.packedGroup 3 0x15d80be80576121a015d80bc8057613b2015d84eb8057613be015d82eb805760a26015d8360803ea01af0059006bc137401af026f006bc240c01af02a5006bc26cc01af0ec3006bc066c01af09a7006bc290401af04df006bc138401af0cc1006bc04cc01af0093006bc023c01af008d006bc136c01af0bed006bc3b5c01af085d006bc12fc01af04c3006bc131c01af04cb006bc035c02bb015d00cec05ec033b04f900cec0e34033b035300cec0c04033b032f00cec1e1c033b07ab06b4405ee09ba017b8137805ee1206017b8270805ee031e017b80f9805ee1a7a017b82018155a02bb04e100aec114c02bb005900aec290402bb04df00aec330402bb0bed00aec3b5c02bb085d00aec12fc02bb))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4e10060c3304018300e50060c023c018302e10060c2fb401830ed70060c2174018304bf0060c130c018304c70060c132c018304cf0060c0ecc01830b730060c135c018309750060c0de4018306d50060c1adc01830a7f0060c15640183086b0060c03040d11015d84ff8057609ba015d8137805761206015d80cd8057609c2015d8229805760896) (ReplayFast.packedGroup 0 0x18300590060c290401830a0b0060c137c0183))))
def a10 : List (Nat × Nat) := [(32,0x7101fc0c0040010407c030), (53,0x71018009c040010407c030), (62,0x1c407f83e419e0c0057827c138090), (87,0x710180080038010407c030), (94,0x6b10b002000fa071030812404001f), (96,0xe203fc19009e04001f00c2050027810407c016), (107,0xe203fc1800af05482741000710308138082030), (125,0x1fe0f907503901a80c905d82dc15e09f), (127,0xf9072035419e0cd05f02ec16e0b205782a013a099), (133,0x1c407f839019e0b1057829813e09a), (135,0xe203fc1f20e406a033c15e099), (139,0x7022aa071025011e08c018408203e01800a403e019), (152,0x7f83a81c80be05b82bc15408e), (174,0x1c407f83e41c80ce05782a413e09d), (189,0x1c407f83e41c80cf05782a413c098)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xfb0026c0634009b07b90026c03f4009b07d50026c0f14009b0cf30026c1964009b06ff0026c201c009b06750026c01d4009b004d00cec1444033b07b70313406360122018d80468063617da018d876b8063610ba018d85b9806360a0a018d817d80636098a018d83a2806360992018d835280636099a018d801f8063609a2018d869b81a8201f704df007dc138401f70cc1007dc04cc01f70093007dc023c01f7008d007dc136c01f70bed007dc3b5c01f7085d007dc0be401f70329007dc0cfc01f70aa9007dc1eac01f70025007dc1e1c01f704c9007dc35a401f704d10266403e609b600f9826f803e6136e00f98270803e6198200f98048803e6012600f980aa803e600b200f98520803e601d600f9807d803e202ab0ed700aac2fb402ab015501a9403ee09c200fb8229803ee05ce00fb843e803ee056e00fb826f803ee198200fb8099803ee023200fb8048803ee00b200fb826e803ee089600fb84db803ee0aea00fb826d803ee17da00fb876b803ee10ba00fb825f803ee098600fb8263803ee099600fb8267803ee1d6200fb8087803ee093600fb811c803ee01fe00fb8634803ee0dea00fb84ed803ee165600fb8156803ee0d9a00fb8169803ee1c8600fb833a803ee059200fb8307803ee0d7600fb82c2803ee1126052e807cc136c01f304df007cc26dc01f304e1007cc330401f30091007cc024c01f30059007cc290401f300eb007cc0adc01f30133007cc023c01f30bed007cc3b5c01f3085d007cc2dcc01f30343007cc0ca401f3033f007cc2aa401f3010f007cc03f401f30787007cc132401f302c1007cc1eec01f3068d007cc133401f306c50268403ae07b200eb876b803ae17da00eb826b803ae06b200eb81a6803ae033a00eb854e803ae078a00eb8338803ae0d5e00eb8298803ae01f200eb830e803ae009a07228068c016401a304dd0068c09bc01a30a410068c282c01a304df0068c138401a30cc10068c024c01a300910068c112c01a304db0068c2fb401a30ed70068c217401a304bf0068c130c01a304c70068c132c01a304cf0068c147c01a3018d0068c0b3c01a300d30068c067401a300d10075c23fc01d704fd0075c0d5401d703450075c27bc01d703c50075c19d40fc100d382708034e02fa00d382298034e09ba00d382258034e0aea00d387638034e086a00d384d58034e1d7200d382138034e13d600d384f08034e119600d380bc8266a01a300590068c137c01a304e10068c330401a300fb0068c02d401a304dd0068c112c01a30a0b0068c290401a3026f0068c063401a304990068c0b3c01a30a2f0068c0aa401a301190068c024c01a300910068c136c01a30ed70068c315401a30bed0068c067401a300d10069c034c01d701a90075c267c01d702fb0075c03ac0ecd01a9826f806a609c201a98660806a601ca01a98048806a6011a01a9802c806a617da01a9876b806a610ba01a9825f806a6098601a98263806a616e601a983a2806a60dd601a98274806a609a201a983ae8399a01a700b50069c137c01a704e10069c330401a701330069c046401a700e50069c024c01a70bed0069c3b5c01a7085d0069c12fc01a704c30069c131c01a704cb0069c133c01a70b730069c0d0401a702f90069c0cfc01a703490069c24cc01a708030069c1f54110900d182708034602fa00d182298034600b200d1826e8034604de00d1843e8034609be00d186608034601ca00d18225803460aea00d185f6803461dae00d1842e80346097e00d1826180346098e00d182658034616e600d182fb8034603d600d1816280346046a00d1841c803460c4a00d184f58034613c200d181648034601a200d38069806a6050201a985b8806a60eba01a98278806a611ae01a980f0806a6037e01a9828b806a6133601a980bb822f2033b0bed00cec3b5c033b085d00cec135c033b0eab01a64063609c2018d82298063602fa018d84ec8063610fa018d82ba8063609be018d826e806361c02018d85f68063613fe018d84ef806360342018d80e9806360322018d82e780636035a018d854b806360a9a018d80c681b9a032305b700c8c12d4032301d900c8c0644167d00fb8270803ee02fa00fb806b803ee08a600fb84ec803ee145e00fb8520803ee012600fb8048803ee011a00fb84db803ee09be00fb826e803ee09b600fb85f6803ee1dae00fb842e803ee097e00fb8261803ee098e00fb8265803ee16e600fb827c803ee068600fb8180803ee071a00fb869b803ee0e8a00fb834b803ee06de00fb836c803ee01f6019d875a8067602aa0352806bc21f401af04e1006bc137c01af04dd006bc136c01af0269006bc093c01af016d006bc195c01af05bb006bc076401af01cd068340306015e00c1802c8030609ba00c180208030604de00c1852080306141600c180008030609be00c1827080306198200c1808c80306012e00c1826d8030607b200c184ea8030617da00c1876b8030610ba00c1825f80306098600c1826380306099600c18267803060a3e00c184d980306120600c1815280306018200d7847f8035e09fa00d781ca8035e06aa00d784f78035e0fc200d7807e8035e0a5a00d7845181842018300590060c1374018300410060c09bc018300010060c240c018302a50060c26cc0183006b0060c3b0c018302b10060c02bc01830a410060c0adc018304df0060c138401830cc10060c03940183008f0060c0234018302e10060c2fb401830ed70060c2174018304bf0060c130c018304c70060c132c018304cf0060c1c7c018304bd0060c2dcc018300d70060c1904018300b50060c05740183019d0060c135c018309750060c030403530e4500d4c1c1c0615019d826f8067609c2019d8660806760266019d8072806760126019d80478067617da019d876b8067610ba019d85b9806760336019d86ac80676095e019d8264806760f0e0bfa80cdc02d40337013300cdc03940337005900cdc3b5c03370bed00cdc2dcc0337079500cdc0cac033704c100cdc03f4033704c500cdc37440991) (ReplayFast.packedGroup 3 0xf9875d803e6053e00f9813f804c200eb087d003ac137400eb044b003ac15d400eb04e1003ac391c00eb049b0087401360002004d80208013600d6004d8057801360182004d80688013609c2004d82298013600b2004d852080136056e004d826f801361982004d8072801360126004d804880136136e004d826d8013617da004d876b8013610ba004d8700801360b9e004d807580136009a007580cd801d60c82007586ac801d6137200758264801d6056600758262801d615520075867981412009b04db0026c137c009b09b70026c1384009b0cc10026c0244009b00930026c0164009b0a410026c03ac009b02b70026c04cc009b0ed70026c3154009b01550026c3ac4009b02970026c03e4009b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xf98072803e6012200f98047803e6011a00f98225803e609b600f98170803e617da00f9876b803e610ba00f9825f803e6098600f98263803e6099600f98267803e616e600f9826b803e612ea00f981a6803e60daa00f9854e803e60abe00f9808b803e6061600f9803a803e609f200f9805a803e601b200f986fb803e610d600f9814b803e61ae2) (ReplayFast.packedGroup 1 0x3e609c200f980d6803e600b200f9826e803e604de00f98520803e610fa00f9826f803e61982))))
def a11 : List (Nat × Nat) := [(38,0x1c40720300158080030810407c030), (58,0x1c407f83e41c80cf05782b413a099), (96,0x7101800a9040010407c030), (104,0x7101fe0c005782a013e09d04001c4082030), (105,0xe203fc1f20e505782b413e09d), (107,0x7101fe0f906782bc13e09a), (117,0x9604a01f80ac05401f00e204101e00ec06e030), (124,0x7101fe0e405782b415009e04e82000f8071030810407c030), (170,0x9604a019c0ac05401c409c04101e00ec06e030), (200,0x3fc1f80f007703801800be05d82dc1600af053027c12e03b), (205,0x2820ac04f02000fa071030813c08201e)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3910035c0e7c00d708330035c204400d7082b0035c208400d709ef0035c336c00d70ddd0035c217c00d709f50035c29b400d704ff0035c2e6400d70cd50035c396c00d7029503594013619ca004d808c801360002004d82718013605d6004d85f6801361dae004d842e80136097e004d826180136098e004d826580136099e004d87008013616e6004d81668013618f2004d848f80136009a006b84b5801ae016a006b83fb801ae1852006b86e9801ae0daa055e8026c0b34009b00010026c138c009b0bed0026c3b5c009b085d0026c12fc009b04c30026c131c009b04cb0026c133c009b0e010026c2dcc009b07490026c223c009b039f0026c34ec009b083305984010619ca0041808c8010617da0041862a801061dae004180008010612ee00418262801060982004183cc8010609c6004181758010600b20041842e80106097e0041826180106098e0041826580106099e004185b9801060a0e00418026801060f2a0041866d801060082006b84b5801ae00ca006b838e801ae072e006b847f801ae1042006b841882d7a00cb0bed0032c3b5c00cb085d0032c12fc00cb04c30032c131c00cb04e30032c380400cb0b750032c139400cb02eb0032c2dcc00cb0b950032c02d41d95004d80008013612ee004d8262801360982004d867280136012a004d827180136179a004d84288013617da004d876b8013610ba004d825f801360986004d8263801361c02004d85ba80136011e004d85b9801361916004d85e480136107e004d84168013612be0dcc8020c2fb400830ed70020c2174008304bf0020c130c008304c70020c138c00830e010020c25dc008305070020c2dd4008307490020c223c00830d3b07034000600b2000181708000617da0001876b8000610ba000187008000618aa000185b98000609be000182708000619820001807280006000200418020801360572004d867080136178e004d84d380136187a004d818f801360722004d81a38013600ca004d81ab80136139e004d859a801360666004d8026801ae1482006b84e5801ae1d62006b826b801ae0702006b831980e22009b0ed70026c3804009b0bed0026c2dcc009b00590026c0b84009b0c3d0026c0e44009b08ed0026c1364009b049700524010600020041815b8010609be00418270801061982004180468010600b20041826e801060896004182ba8010609b60041876b8010617da004185b9801060082004d85058013604de004d80358013608a6004d8057801360182004d806880136009a00d9824c8036601f200d9806c803ae1d8e00eb821a803ae135600eb875a803ae1d7200eb8634803ae054600eb84f0803ae1d9200eb8075803de066200f78181803de110203708075c016401d704990075c10d401d70c690075c138401d704530075c137c01d70cc10075c024401d7008d0075c2fb401d70ed70075c217401d704bf0075c130c01d704c70075c2dcc01d70b2b0075c3b1401d704cd0075c13a401d704c90075c131401d70ebd0075c130401d7074503c94036600b200d9852080366141600d9826f8036609c200d9866080366023200d9807280366012600d9804880366136e00d9826e8036609b600d985f6803661dae00d9842e803661c0200d985b9803660b9e00d980758036601ee00d987588036602aa00d9805a80366033600d986ac8036601b200fb8264803ee0c4a00fb8262803ee058a00fb8282803ee13b600fb816981d9a01f30427007cc10dc0889004d8000801360082004d803580136015e004d80608013601a2004d802c801361482004d85058013609be004d8270801361982004d808c80136011e004d826d8013607b2004d85f6801361dae004d842e80136097e004d826180136098e004d826580136099e004d828f8013616e6004d8026803e6180a00f9847f803e609fa00f981ca803e6068a00f98198803e609a200f984f7803e6099a00f98264803e6098a00f98260803e6160200f9807b803e6056a00f9803a803e609f200f98074803e6100200f9807c803ee060600fb8334803ee005e0b188074c041401d3052b0074c1ce401d300e9031b403e6141600f9876b803e617da00f98058803e6015a00f981b8803e61c6a037e807bc2dcc01ef0059007bc301401ef04d1007bc133401ef04c9007bc131401ef04df007bc138401ef0cc1007bc024c01ef0091007bc136c01ef0bed007bc3b5c01ef085d007bc0d5401ef07b90756401360002004d80208013600d6004d8057801360182004d80688013600b2004d826e8013604de004d843e80136056e004d826f8013609c2004d86608013601ca004d8047801360896004d826d8013607b2004d84db801360aea004d85f6801361dae004d842e80136097e004d826180136098e004d826580136099e004d85b980136009a00f7815a803de01f200f7803a803de01f600f7805a803de1c8600f7808b803de01ee016186d1805861ab20161806c805860992016186cb80586098a01618164805860982016184288058612be016186fb80586052e016181db8058602c20173858c81e4a02c3045300b0c108402c309b100b0c22f402c3017300b0c067c03a500f7805a803de026600f7808c803de01ca00f7802c803de1dae00f785f6803de16e600f783ca803de066a00f78260803de13de00f78262803de099200f78266803de1ba200f78268803de01ee016182af805860a560800808bc2fb4022f0ed7008bc2174022f0329008bc2fec022f0d590264403ee1d8e00fb826f803ee09c200fb8660803ee01ca00fb8047803ee011a00fb826d803ee00b200fb85f6803ee1dae00fb842e803ee097e00fb8261803ee098e00fb8265803ee16e600fb827c803ee065e00fb869b803ee017a00fb834b803ee06de00fb836c803ee1c6a00fb84f0803ee060200fb8161803ee0f5600fb845381b1200eb04e1003ac114c00eb04dd003ac09bc00eb087d003ac112c00eb0575003ac137c00eb0e3b003ac391c00eb0075007dc109c01f70161007dc126c01f709a5007dc076c1461) (ReplayFast.packedGroup 4 0x8e0002002382718008e17da0023876b8008e10ba0023825f8008e0986002382638008e12ee002382628008e09820023802c8008e18aa002383cc8008e009a002380358008e19ca0023808c8008e05d6002384b58008e014a0023866d8008e0f2a002385e48008e0996002382678008e0fee002380208008e0282002380478008e1da2002382728008e196e002381768008e16e60023829f8008e015e002382af8008e0e7e002385228008e0daa002384c98008e09b2002386208008e188a002386828008e189e002386938008e0c36002384fa8008e103e0023830b8008e0c2a002381528008e07de002381f98008e0de6002383628008e0f260023804e8008e004a00238011803060afe00c182a380306195e00c18017813fa015f053f0057c132c015f04cf0057c20c4015f07010057c1834015f09330057c0b5c015f09130057c125c1d9d00a582718029617da00a5876b8029610ba00a5825f80296098600a5826380296099600a582678029616e600a5838e80296072e00a5847f80296104200a5841882d7a00d7004d0035c339400d701410035c016400d70bed0035c3b5c00d7085d0035c000400d70ed10035c315400d709770035c131400d704c10035c1e6400d704e50035c138c00d70cb70035c0bb400d704bf0035c130c00d704c70035c132c00d704cf0035c380400d7079b0035c1d2400d7088f0035c0e6400d7))
def a12 : List (Nat × Nat) := [(0,0x1c4060020008203e), (17,0x3f818008002080f806002d), (32,0x3f81800ae040010407c030), (38,0x3f8180080030810407c030), (50,0x38a14107f0300100071030810406002f), (53,0x3f8180080038010407c030), (58,0x7101fe0f9072033c1800af056827813a090), (82,0x38a0fe07003000e2064030010407c030), (87,0x6b032e87142e00f90708274100071037013c06002d), (116,0xeac7030b802000fa071037813c060029), (124,0x3d01ca0bc05c02c813a085)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4d863c80136016a004d802680276013a00a182af802860e7e00a1845c80286173a00a1836a802860a5600a18736802861b2e00a18162802860c1a00a183f48028605a600a18050802a6059200a9816b802a6188200a98622802a6117e00a98054802ae1b0600ab8456802ae0a0600ab84008135a015302d70054c25dc015304c50054c1394015302e10054c2fb401530ed70054c2174015305050054c01ac015300fd0054c39c409ad009d802680276059a009d8672802760232009d80008027605d6009d827180276004a009d84b58027600b2009d85f6802761dae009d842e802761da2009d8272802760046009d84f4802760266009d8072802760122009d80478027618aa009d84bb80276098a009d8260802760f32009d865b80276097e009d826180276098e009d85b9802761022009d8416802761056009d845f80276013a00a986c1802a60a0600a98052802a60f2a00a985bc802a6107e00a986f7802a61ba600a98081802a6020a00a98055802a6175a00a983c6802a6110a00a98428802a6080200a984af802a6194e00a9860b802a6146e00a980dd802a609ae00a985fc802a607d200a983db802a60dfe00a98157802a6182600a98088816fa014b0bed0052c3b5c014b085d0052c12fc014b04c30052c131c014b082b0052c22fc014b08110052c27b4014b02cd0052c27a4014b0c550052c1e64014b00590052c132c014b0b730052c07c4014b0d510052c2aac014b08b50052c305c014b0a370052c1e4c014b01870052c0b8c014b01bb0052c31c4014b062d0052c2fe4014b06d50052c106c014b04d70052c22f4014b07b70052c056c014b0b630052c084c09e1009d80008027609ca009d80268027617da009d876b8027610ba009d825f802760986009d8263802761056009d845f80276105a009d840880276004a009d827180276016a009d81668027619ca009d808c8027605d6009d84b5802760046009d802c802761da2009d84bb80276098a009d826080276196e009d81708027616e6009d82828027607ce009d872b8027600d6009d80f88027603d2009d80f7802760f2a009d827f802760afe009d85bc802761ba6009d86fe802760206009d8082802760156009d820080276110a0bac8035c27a400d70e010035c2fb400d70e550035c0acc00d7054f0035c194c0b9d004d8012801360002004d827180136016a004d85f6801361dae004d842e80136097e004d826180136098e004d81668013618f2004d80118013619ca004d808c8013601ca004d84bb80136098a004d82608013605d6004d802c8013605c2004d87008013616e6004d82838013616ea004d85d5801360952004d83ca8013605a6004d8026801ae0abe006b845c801ae173a006b836a801ae0fd2006b86cb801ae058a006b8050801ae1882006b863d801ae0f26006b8061801ae12d2006b8568801ae04da006b826b801ae0516098e8026c0094009b00010026c138c009b0ce50026c0464009b09770026c2fb4009b0ed70026c2174009b04bf0026c141c009b04a90026c0b4c009b04ad0026c0b5c009b04c30026c131c009b0e010026c2dd4009b02cd0026c008c009b00950026c0164009b0ed10026c3154009b04c50026c1304009b07990026c1394009b0cb70026c132c009b0b730026c1344009b0c230026c374c009b00a90026c3044009b06090026c0fec009b02b30026c00bc009b05050026c116c009b00410026c135c009b0ba50026c1c04009b04f10026c0af4009b01650026c2ee4009b042d02ce4010610220041824b80106146e004181458010610820041848a801061ce20041841a80106046609e08017c131c005f04cb0017c133c005f053f0017c012c005f09130017c13c4005f04ff0017c125c005f028b03284009600460025867280096011e0025802c8009617da0025876b8009610ba00258000800961da20025862a8009612ee00258262800960982002583cc8009609ca002582718009605da0025825f8009609860025826380096099600258267800961c02002585b9800960e920025844780096180e0025840880096105a0025841580096104200258012800be0722002f866d800be051e002f8199800be1b8e002f8523800be1bbe03048012c2fb4004b0ed70012c1c7c004b04bd0012c30e4004b0e010012c2af4004b088f0012c1d24004b00230012c3394004b00e50012c3154004b00010012c25dc004b04c50012c1304004b07990012c138c004b02ed0012c0bac004b00590012c2174004b04bf0012c130c004b04c70012c132c004b04cf0012c2dcc004b02cd0012c2e1c004b08d90012c2e2c004b0c1f0012c0c14004b0d970012c1894004b04d70012c1144004b02c90012c0b14004b045d07254008e19ca002380a08008e0232002380478008e011a0023802c8008e17da0023876b8008e10ba002380008008e1da20023862a8008e12ee002382628008e0982002383cc8008e09ca002382718008e196e002381768008e05d60023825f8008e0986002382638008e0996002382678008e16e6002380208008e13ca002380268008e00d6002384b58008e0fee002380528008e19b6002383ca8008e179200238011800960a0a00258060800960abe00258522800960daa0025826c80096189e00258693800960c360025815f80096103e0025805880096015a0025830b800960c2a0025862080096188a002581528009607de002581f98009613ea0025845f800961b0600258379800960d8a00258281800960f26002581df80096013a00258012800be1b72002f82bf800be005e00d18657813fa018302eb0060c25ac018309e50060c2fb401830c550060c3b5c018304c10060c1e64018302ed0060c01640183085d0060c12fc018304c30060c131c018304cb0060c133c018304d10060c20440183082b0060c20c4018309f50060c29b4018308bf0060c360c0183060f0060c140c01830bb90060c2654018300e70060c08ec018307010060c23ec018308b30060c2e94018302950060c135c0dc9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x8fb0054c279c0153023b0054c20d40153020f03684028617da00a1876b8028610ba00a1825f80286098600a1826380286099600a18267802860a3e00a1847f8028609fa00a1855780286072a00a184f780286182200a181fd81ce2013b0bed004ec3b5c013b085d004ec12fc013b04c3004ec131c013b0831004ec3804013b0b75004ec1834013b0059004ec19bc013b00af004ec03cc013b037f004ec12ac16d1004d8672801360232004d80008013605d6004d827180136004a004d84b58013600b2004d85f6801361dae004d842e801361da2004d8272801360046004d84f48013601ca004d862a8013612ee004d8262801360982004d83cc80136097e004d826180136098e004d85b980136059a) (ReplayFast.packedGroup 2 0x830bed0020c3b5c0083085d0020c12fc008304c30020c131c008308110020c27b4008308310020c20ac0083082d0020c3154008304c10020c1e64008302ed0020c016400830e010020c2dd400830bcd0020c18340083060f0020c2144008302d70020c0b4c0083009d0020c1414008300410050c02840153028f0054c29b40153))))
def a13 : List (Nat × Nat) := [(17,0x1fc0c0040010407c030), (18,0x180080038010407c030), (23,0x3581978c6a17007f83e410007103701b40cc04f01800bc05a02b), (32,0x35817e838a17009703fc1c80cf04001c40c004f02080f806002f), (38,0x180080030810407c030), (53,0x1dac2820ff072035019e0c005f02bc15808e03c01c408202d), (82,0x358174838a17c0b003fc1c80cf05782b413e080038818409e041), (96,0x1ac0bf41c50b803901c20cf05782b4100071037013c082030)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4d83cc8013605da004d802c8013616e6004d828380136198a004d866380136004a004d85ba80136101a004d82168013608b6004d81ce8013607d2004d84ab8013616fe004d85db80136060a004d867b801360842004d80c9801360dee004d867a827e2008300010020c2fb400830ed70020c2174008304bf0020c130c008304c70020c3804008307490020c20ac008308110020c21ec0083071f0020c12f400830c390020c2af400830c550020c25dc008304c50020c1304008307990020c139400830cb70020c0bb4008300590020c0104009b03910026c27d4009b0a6d0026c0134011b03e50046c0fa4011b04ff0046c135c011b0cd50046c090c011b029502f3401360002004d82718013609ca004d85f68013618aa004d876b8013612ee004d8262801360982004d83cc801361c02004d8603801360082004d81c88013600b2004d866d801360666004d8046801360046004d842e80136097e004d826180136098e004d83a4801361066004d843d801361042004d81cf801360732004d84f7801360996004d82678013610be004d8447801360d7e004d8026802561a2e0095868d8025607c2009582bf802561be603048046c2fb4011b0ed70046c2174011b04bf0046c130c011b04c70046c3804011b07490046c20b4011b0a470046c0e64011b09ef0046c132c011b04cf0046c20cc011b039f0046c217c011b08210046c21ec011b088f0046c0164011b0b730046c023c011b01410046c377c011b0b990046c396c0609004d8700801360e92004d85f6801361dae004d83cd8013610ba004d825f801360986004d8263801360996004d826780136198a004d866380136004a004d871580136073a004d81828013607c20bd48020c2fb400830ed70020c2174008304bf0020c130c008304c70020c132c008304cf0020c0004008304e30020c38040083088f0020c1d24008308210020c0e7c008306bf0020c0e64008309ef0020c20cc0083085f0020c134c0083082b0020c20b4008308110020c21ec008309770020c1314008304c10020c301c0083079b0020c008c008302b90020c139400830cb70020c01640083071f0020c12f400830c390020c2dcc008308d90020c3a3400830e4d0020c0094008302b70020c0104009b0c250026c0d1c009b03df0026c34bc009b04ff0026c311c009b0c4d0026c0ccc009b057f0026c291c009b0e790026c1864009b061b0026c0484009b01230026c39d409f5004180008010609ca004185f6801061dae0041842e80106097e0041826180106098e00418700801060e920041841580106117e0041843d8010613ca0041826580106099e0041827180106111e00418410801060d7e004181cc8010613de004184198010610be004184168010612ee0041826280106098200418603801060f36004180118010605720041865b8010616e600418668801060a0a004184fe8010607ce0041868b801061a36004184df801060afe0041825c8010603da0041827f8010606660041862180106148e0e788012c0ae4004b0bed0012c3b5c004b085d0012c12fc004b04c30012c131c004b0e010012c3314004b0c2506634008e17da0023862a8008e1dae002380008008e12ee002382628008e0982002383cc8008e09ca002382718008e196e002381768008e05d60023802c8008e10ba0023825f8008e0986002382638008e16e6002386728008e1da2002380468008e011e0023804a8008e0232002380118009613d2002580128010612d600418026801060082009b82af8026e0e7e009b838e8026e148a009b82958026e19b6009b81268026e051e009b83ca8026e0136009d852380276190a009d828380276013a00a1833d802860b2200a185718028615c200a1851580286101e0ca6804ec2fb4013b0ed7004ec2174013b04c1004ec0274014305050050c291401430a470050c01640143028f0050c0934014302eb0050c25ac0143055f0050c1cfc0143052b0050c27a401430c550050c1e6401430cb70050c0bb4014304bf0050c2dcc01430e5f0050c22fc014307930050c360c014305030050c15c4014309950050c310401430d050050c28ac01430c0f0050c23ec01430ca70050c15fc014302c50050c1a2c101d009d876b8027617da009d852280276148e009d802c80276051e009d81268027605d6009d84b5802760abe009d839f802760a56009d862a802760f32009d865b8027605da009d842e80276097e009d826180276098e009d85b98027615f6009d84c9802761882009d8622802761a0a009d8515802761b8e009d86078027611f6009d8653802760f26009d82bf80276058a009d83458203a01370bed004dc315401370ed7004dc25dc013704c5004dc130401370799004dc1394013704e3004dc0bb4013702eb004dc2dcc01370297004dc221c0137009b004ec397c013b0d05004ec1e4c013b06b3004ec0f84013b02c5077240106009a004180128010600b2004185f6801061dae0041842e801060002004187688010609ca004180118010613d2004186728010602320041804a80106011e0041862a8010612ee00418262801060982004183cc8010609c60041817680106097e0041826180106098e00418408801061056004184f6801060082009d828380276117e009d804e802861b0600a1828180286176200a1866d80286051e00a1853680286018200a183ca802861b8e00a1808180286020a00a1877781e4a013b0001004ec1394013b0bed004ec3b5c013b085d004ec12fc013b04c3004ec131c013b082b004ec25dc013b04e3004ec1314013b0059004ec3b44013b0ce5004ec0254013b0119004ec008c013b0025004ec0134013b0041004ec141c013b08bf004ec2044013b09ed004ec20c4013b02eb004ec25ac013b008f004ec3154013b04c1004ec1e64013b02ed004ec0b84013b0505004ec395c013b006b004ec07c4013b01ef004ec1e54013b057f004ec0f64013b0ba7004ec0a3c013b0a6d004ec02bc013b0dc7004ec040c013b0105004ec3bbc0f25) (ReplayFast.packedGroup 3 0xbed0026c3b5c009b085d0026c12fc009b04c30026c131c009b0e010026c1d24009b08210026c20ac009b082d0026c21ec009b09770026c1314009b04c10026c301c009b088f0026c0ae4009b04e30026c32dc009b04cb0026c133c009b0b730026c1af4009b004d0046c2ebc011b0b8f0046c13fc011b057f0046c0f94011b03d90046c345c011b008f0046c025c011b00990046c37dc011b0c1503ca401360002004d8271801361c02004d84478013617da004d876b8013610ba004d825f801360986004d8263801360996004d8267801360e92004d8410801360d7a004d846c80136059a004d8416801361022004d843d8013612ee004d8262801360982004d8603801360046004d815c8013618aa))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4183a480106111e004186038010610f60041840880106105a00418415801061042004180208013613da004d8026802360722008d866d80236051e008d8536802360666008d86c28023611f6008d852380236060a008d86438023607c2008d86ef80236073a008d80478023607d20d168026c008c009b00010026c1394009b00410026c2664009b) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x4184bb80106098a00418260801060f32004182728010609c6004181768010600b20041842e80106097e0041826180106098e0041826580106099e004187008010616e6) (ReplayFast.packedGroup 0 0x4185f68010618aa0041876b801060002))))))
def a14 : List (Nat × Nat) := [(17,0xc0040010407c030), (18,0x1ac01fa0f907202b8082031), (32,0xc004001c008203e)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6d805a801b60046006d8032801b609ca006d86a8801b60f26006d82af801b60daa006d839f801b6056e006d8176801b605d6006d815d801b610ba006d825f801b60986006d8263801b616e6006d8072801b60232006d863f801b6173a006d8737801b61172006d8061801b61ce6006d8252801b60d8a006d80678135a00d700590035c000400d700230035c019400d705630035c139400d709e90035c2fb400d70c550035c3b5c00d709770035c131400d704c10035c1e6400d708fd0035c0aec00d7085d0035c12fc00d704c30035c131c00d70e010035c204400d7082b0035c01b400d709ed0035c24fc00d702750035c01ac00f70795003dc01fc00f70079003dc15fc00f704ff003dc38ec00f70cef02e7401ae0002006b82b1801ae00b2006b8011801ae00ca006b8272801ae00da006b815c801ae17da006b876b801ae10ba006b825f801ae0986006b8263801ae1056006b845f801ae0576006b8408801ae146e006b8779801ae056e006b8020801ae18aa006b84bb801ae098a006b8260801ae0f32006b86a8801ae0f26006b81f0801ae00d6007b8613801ee072a007b808c834a200d700010035c158c00d704e50035c016400d702bb0035c008c00d70bed0035c3b5c00d7085d0035c12fc00d704c30035c131c00d708110035c28dc00d700650035c01b400d702b90035c27a400d709ed0035c22d400d709770035c131400d704c10035c315400d707990035c354400d707930035c01ec00d703e10035c20ac00d708bf0035c010400d704e30035c20c400d702e10035c2dcc00d70b890035c1b5400d704d70035c34a400d701330035c029400d7006b0282401ee07c2007b8000801ee0ac6007b8020801ee17da007b876b801ee10ba007b825f801ee0986007b8263801ee09c6007b8418801ee197a007b8011801ee0996007b8267801ee16e6007b8072801ee01ba007b808d801ee1a2a007b8694801ee07a6007b8661801ee09ae007b8728801ee04fe007b84b1813b200cb05630032c139400cb09e90032c25dc00cb04c50032c130400cb02bb0032c2fb400cb0ed70032c217400cb04bf0032c380400cb08290032c337400cb05070032c09bc00cb00830032c1dac00cb0b9303ca4008e17da0023862a8008e1dae002380008008e0ac6002384bb8008e098a002382608008e0f32002382728008e05da002381758008e05760023842e8008e097e002382618008e098e002380118019610f6006586878019603fa006580ff801960abe006582b9801960daa0065826c80196010e0065804080196010a006583ca801960afe006582838019602fa006584f1801960872006585cb8265a00470bed0011c315400470ed70011c0004004705630011c25dc004704c50011c1304004707990011c23f4004702bb0011c01640047085d0011c12fc004704c30011c019400470023003dc157c00f706d5003dc136400f70087003dc020400f7007b0046c1e54011b057f0046c13fc011b04390046c114c011b017d0046c2ecc011b0b970046c06dc1b69002380328008e056e002380208008e17da0023862a8008e1dae002380008008e0ac6002384bb8008e098a002382608008e0f32002382728008e09c60023815d8008e00b20023842e8008e097e002382618008e098e002382658008e099e002385b98008e1066002384088008e1056002387798008e0046008d8036802360fee008d845f8023609b2008d81cb802360572008d85ca802360daa008d84b180236011a00958186802561dd60095863e8025607b2009583ca8025600f20ee68046c0004011b05630046c1394011b0ef30046c0104011b0bed0046c3b5c011b085d0046c12fc011b04c30046c131c011b04e30046c20c4011b082b0046c25dc011b02bb0046c132c011b04cf0046c147c011b0b730046c0f84011b0c710046c3454011b00dd0046c046c011b03d30046c0f9c011b060f0046c3944011b08a9051e401960082006585f68019618aa0065876b801960002006582b18019612ee00658262801960982006583cc8019609c60065815d8019600b20065842e80196097e0065826180196098e0065826580196099e0065828f8019616e6006584148019619ba0065828380196199e0065867580196140a0065821c801960ae6006582298019602fa006580428019619b6006581868019603ba006580ef8019609b2006581cb8019607c20065824a801960daa006584b180196016a00658032802361a2a008d84ef802360abe008d86388023607a6008d8168802361066008d806e802360236008d872881582008300010020c158c008309770020c1394008304e30020c0aec008300590020c2fb400830ed70020c2174008304bf0020c130c008304c70020c132c008304cf0020c380400830b730020c1e6c008307490020c223c00830ee10020c21ec008308110020c32f40083082b0020c2084008303910020c34ec008306bd0020c008c0083039f0020c27a4008309ed0020c22d400830a370020c0b8c0083039d0020c0fa4008309570020c0394008301350020c0104011b02b70046c01b4011b08bf0046c0ae4011b0d150046c0f44011b03df0046c26fc011b07350046c28f4011b054d0046c03d4011b04950276401060ac6004185f6801061dae0041842e80106097e0041826180106098e00418700801060e920041843d801061dc2004184bb801060a0e0041871080106010603328011c158c00470bed0011c3b5c0047085d0011c12fc004704c30011c131c0047082b0011c20440047087b0011c25dc004704c50011c1304004708fd0011c3804004700870011c0204004700850011c01ec004707950011c15fc004705070011c312c09fd0001802c800061dae0001862a8000617da000180008008e05da0023865b8008e09ca002384bb8008e098a002382608008e0f32002380118010605720041802080236199e008d866580236138e008d822d80236089e008d84bf8023613ca008d8026802360bf6008d85a080236035e09d68026c22fc1b05) (ReplayFast.packedGroup 3 0x6b8020801ae0ac6006b84bb801ae098a006b8272801ae11fa006b815d801ae1dae006b85f6801ae02da006b8035801b60572006d8665801b61afe09c68035c000400d705630035c25dc00d704c50035c130400d70ed70035c2fb400d700590035c008c00d700650035c139400d70c550035c1e6400d70d510035c1e4c00d703e10035c093c00d7006b0036c157c00db06d50036c27a400db00410036c23f400db02bb0036c217400db04bf0036c130c00db006d003dc345400f70d29003dc0f9400f704d7003dc13fc00f7028b053e401b60082006d8000801b60ac6006d8271801b600d6006d802c801b617da006d862a801b61dae006d84bb801b6098a006d8260801b60f32006d866d801b60e3a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x230035c2fb400d70c550035c3b5c00d700010035c158c00d709770035c131400d704c10035c1e6400d708fd0035c0aec00d700590035c217400d704bf0035c130c00d700650035c01ac00db07950036c01fc00db00790036c15fc00db04ff0036c10e400db04530036c2e5c00db0e6b0036c09fc1b69006b802c801ae0002006b8011801ae00ca) (ReplayFast.packedGroup 0 0xd7))))
def a15 : List (Nat × Nat) := [(0,0x60020008203e), (17,0x7f0300100041), (32,0x6002000e0041), (38,0x7c83b819e0af05682a413a084), (50,0x3fc1f20e406002b808203f), (53,0x720300100041)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x230040c0bb40103044d0040c2174010304bf0040c130c010304c70040c132c0103038f0040c0e1c010304f90040c2f5c01030ae90040c036c010305910040c1ffc01030c210040c3a2c1a25007b8000801ee00b2007b8700801ee19e2007b85f6801ee18aa007b876b801ee1176007b8264801ee098a007b8260801ee0f32007b85d1801ee08ae007b833b801ee1af2007b856a801ee05da007b842e801ee097e007b8261801ee098e007b85b9801ee16f6007b81c4801ee0196007b81c8801ee1a76007b806f8372200d700010035c19dc00d702ed0035c0bac00d702ef0035c29bc00d5006d8011801b617da006d862a801b61dae006d8000801b61176006d8264801b6098a006d8260801b60f32006d802c801b6089a006d8700801b603c6006d80ca801b600da007b8044801ee15ca007b85d1801ee199a007b8465801ee1b5a0a508036c000400db06770036c0bb400db02eb0036c2bc400db02ef0036c2fb400db0c550036c3b5c00db08bb0036c132400db04c50036c130400db07990036c065400db00230036c078c00db04570036c016400db044d0036c217400db04bf0036c130c00db0e010036c2dcc00db006d003dc2b0c00f70cf1003dc2e8c00f70ccd003dc2ea400f70dbb003dc36b400f701c1003dc353c00f70503003dc13fc00f703df003dc010400f70c6f003dc1c7400f700e5003dc02d41ba9006d8000801b60cee006d8176801b605d6006d8578801b605de006d85f6801b618aa006d876b801b61176006d8264801b6098a006d8260801b60f32006d80ca801b60046006d80f1801b600b2006d8226801b605c2006d842e801b6097e006d8261801b6098e006d8265801b60e3e006d825e801b61872006d8700801b60e92006d8447801b6157a006d81cf801b61022006d8415801b61042006d8560801b60e5a006d86d5801b61196006d81c8801b61a76006d8528801b61d1a006d817282bb2004700010011c2fb400470c550011c3b5c004708bb0011c1324004704c50011c1304004707990011c115c004706770011c0bb4004700590011c1134004702e10011c2174004704bf0011c130c004704c70011c380400470cbf0011c141c00470cf10011c2e8c00470ccd0011c008c00db0ceb0036c1e5400db006b0036c2afc00db0d790036c293c00db0ad50036c01b400f7007b0040c157c0103071d0040c1b5401030d010040c136401030c210040c32cc01030d130040c351c0103057f0040c2ad4010307930040c2b340103040f0743401ee0002007b802c801ee1c02007b8678801ee17da007b862a801ee1dae007b845d801ee0992007b8262801ee0982007b83cc801ee1746007b822b801ee0cee007b86bc801ee15aa007b855f801ee0f2a007b8666801ee05da007b842e801ee097e007b8261801ee098e007b8265801ee1056007b827c801ee176a007b8637801ee1a8e007b874381e4a00db00010036c016400db0e010036c32fc00db0cf10036c2fb400db0c550036c3b5c00db08bb0036c132400db04c50036c130400db07990036c2e8c00db04570036c19dc00db0d790036c2b5400db02ed0036c217400db04bf0036c130c00db04c70036c2dcc00db07490036c301c00db03910036c2dec00db03890036c209400db0c8306e4401ae00b2006b8000801ae089a006b85f6801ae18aa006b876b801ae1176006b8264801ae098a006b8260801ae0f32006b822b801ae199a006b8700801ae1746006b8678801ae147e006b833b801ae05da006b8175801ae10ba006b825f801ae0986006b8263801ae16e6006b8177801ae1736006b873b801ae15f2006b857b801ae1506006b859680dc2004700590011c00040047044d0011c2fb400470c550011c3b5c004708bb0011c1324004704c50011c1304004707990011c115c00470cbf0011c333400470e010011c2e8c00470cf10011c28fc0047085d0011c12fc004705070011c19dc004702ed0011c0bac004704c30011c131c004704cb0011c133c00470af10011c353c004701950011c0bbc00470b750011c13fc00470cdd0011c2afc00470dbb0011c008c00d700410035c1c7400d70b8d0035c1e4c00d704210035c34d400d70cf504fc4010600020041833b8010605da004181758010605de0041855f8010600b200418666801061c02004185d18010619e20041845d80106099200418262801060982004185f6801061dae0041842e80106097e0041826180106098e0041826580106099e00418415801061d1200418637801061a8e0041874381e4a004700010011c19dc004702ed0011c016400470bed0011c3b5c0047085d0011c12fc004704c30011c131c004704cb0011c133c00470e010011c2dcc0047079b0011c1d240047088f0011c0e7c004703910011c34ec004708330011c2084004707110011c310c0047014306e44000600b2000185f6800061dae0001842e80006097e000182618000618aa000180008008e0576002382b18008e11fa002381758008e05da002382728008e12ee002382628008e0982002383cc8008e0046004180358010609620041824c8010603fa00418245801061da600418134801060082006d83ca801b600fe006d803c801b60afe006d8766801b609fe006d8225801b604de006d84ed801b614e6006d83b5801b608e605c08020c0004008302bb0020c008c008305630020c1394008302eb0020c0bb40083006b0020c07f4008309ed0020c0164008304b10020c23f4008309770020c2fb400830ed70020c2174008304bf0020c3154008304c50020c1304008307990020c3b4c008302690020c22d4008302b70020c138c008304c30020c131c0083087b0020c157c008303b50020c121c008304850020c010400db073f0036c1d9400db01ff0036c22fc00db096f0036c12cc00db02cf0036c380400db0cdb0036c354400db09f70036c1c7400db05a10036c260c00db07930036c061c00db08b90036c18b400db0c8d0036c2dac00db011b0036c089400db0de30036c120400db08610036c107c0a29) (ReplayFast.packedGroup 3 0x61b0041c39b40107060d0041c2ae4010703f902904010601020041876b8010617da004180008010611760041826480106098a004182608010600da004183ca8010600d60041803d8010600b2004187008010619e20041862a801060f32004185d18010608ae0041833b801061af20041856a8010600460041842e80106097e0041826180106098e004185b9801061056004180208020e1d160083827f8020e18de008387418020e1ca605048040c3b5c01030bed0040c0004010308bb0040c1324010304c50040c13040103006d0040c1e540103006b0040c01ec010300590040c380401030cf10040c3154010307990040c2e8c010304570040c19dc01030d790040c2b5401030ccd0040c2afc0103))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7950020c3154008307990020c115c008306770020c0bac008300590020c2174008304bf0020c130c008304c70020c380400830cf10020c2e8c00830d790020c2b540083007b0020c020400830bc90020c01040107055f0041c1cfc0107071d0041c1b54010700b50041c3204010704d90041c0394010701430041c046c010701070041c32d40107) (ReplayFast.packedGroup 1 0x83006b0020c2afc00830ed70020c2fb4008300010020c22ec008304c90020c1314008304c10020c01b40083))))
def a16 : List (Nat × Nat) := [(0,0x300100041), (17,0xfe07202b8100041), (32,0x1fc0e4040010407c030), (53,0xfe072033c100041), (54,0xfe072027c100041)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6b876b801ae17da006b8011801ae0082006b84bb801ae098a006b8260801ae0062006b862a801ae0f32006b802c801ae19b6006b83ca801ae09ca006b8126801ae0002006b853c801ae05da006b8174801ae10ba006b825f801ae0986006b8263801ae0996006b8267801ae1c02006b85b9801ae0e92006b8447801ae180e006b8408801ae105a006b8415801ae1042006b841b801ae148e006b8536801ae1b0a006b847d801ae0f26006b8643801ae07c2006b86ef801ae1616006b8047801ae07d20d18802cc00c400b30023002cc010400b304e5002cc27a400b30bed002cc315400b30ed7002cc25dc00b304c5002cc130400b30799002cc000400b30a79002cc32ec00b302ed002cc0bac00b30b09002cc0ba400b3085d002cc12fc00b304c3002cc131c00b304cb002cc133c00b3051f002cc380400b30b73002cc2c3400b30e91002cc261400b30e23002cc125c00b304d1002cc204400b3082d002cc307400b30795002cc245400b309ed002cc1e4c00b30b79002cc278400b303e1002cc09b400b30d73002cc35b400b30593002cc277c00b30503002cc09dc00b30b07002cc13fc00b30835002cc13a400b303e5002cc210400b30d19002cc141400b308a5002cc023c00b30091002cc024c00b30ced002cc301c1bd900318011800c6008200318272800c613d2003185f6800c618aa0031876b800c612ee00318262800c60982003183cc800c600020031853c800c6197600318176800c605d20031842e800c6097e00318261800c6098e00318265800c6099e0031828f800c60e3e0031825e800c6187200318700800c616e600318747800c6131a003184c5800c60b1600318374800c61c4e00318126800c60abe0031836b800c610a2003183ca800c61cba00318408800c6105a00318415800c6104200318779800c612be0031841b800c614da00318523800c61b8e0031847d800c60f2600318162800c607c2003186ef800c6011e0031801b800c600de0031803b800c600b20031868c800c61a3e0031815c800c6073600318035800c61bf60031845f800c618360031827f800c60afe003186a2800c61cc200318018825ea00d702b90035c008c00d700410035c139400d7024d0035c2fb400d70c550035c3b5c00d709770035c131400d704c10035c1e6400d7085d0035c12fc00d704c30035c131c00d70e010035c331400d70e63066340166000200598020801661976005985f6801661dae0059842e80166097e005982618016616e6005981e98016607ca005983de8016609fe005980f3815fa008300010020c2fb400830ed70020c2174008304bf0020c130c008304c70020c132c008304cf0020c147c0083071f0020c12f400830c390020c380400830c550020c300400830a0b0020c30fc0083098b0020c25c400830e250020c05240645002380008008e1612002381748008e17da0023876b8008e10ba0023825f8008e0986002382638008e0996002382678008e0a3e0023838f8008e097a0023861c8008e1c020023862a8008e16e60023853a8008e14ee002385138008e073e002381938008e09b20023866d8008e0486002385088008e092e0023822e8008e00ce0023836a8008e153a0023819d8008e0bbe002381758008e05da0023853c8008e09ca002382698008e0abe002385e48008e05ae002382468008e1cb6002384198008e1022002384168008e1056002384108008e1de6002384188008e061a002383fb8008e13ea002385368008e148e0023847d8008e1bbe002381628008e0476002381188008e022a002381bd8008e09f6002383098008e01460ad88000c2fb400030ed70000c2174000304bf0000c130c000304c70000c132c000304cf0000c380400030c550000c2dcc000300590000c0004004706770011c22ec0047044d0011c1324004704c50011c1304004707990011c115c004700410011c008c00d708ab0035c0a4400d7006b0036c0ae400db0ac30036c32fc00db00890036c1d2400db088f0036c301c00db01e50036c20b400db08210036c07d400db07690036c2ad400db09af0036c0e4400db0b910036c037c1709006b8000801ae0cee006b8176801ae05d6006b802c801ae0082006b8011801ae1156006b8177801ae157e006b8148801ae17da006b862a801ae1dae006b845d801ae0992006b8262801ae0982006b83cc801ae08ae006b8226801ae10ba006b825f801ae0986006b8263801ae1c02006b85b9801ae19e2006b85d1801ae1af2006b86d6801ae092e006b848a801ae15aa006b8696801ae14d6006b850d801ae13c2006b82bf801ae1052006b8501801ae09fe006b8283801ae04da006b8742801ae07b2006b8448801ae0eb6006b83c9801ae18de006b8169801ae1496006b8072801ae0232006b86d2801ae0cf6006b85c8801ae12d6006b8254830ca008300010020c22ec008304c90020c1314008306770020c016400830bed0020c3b5c0083085d0020c12fc008304c30020c131c00830e010020c21ec00830ed50020c2b0c0e91002380008008e17da0023862a8008e1dae0023845d8008e0992002382628008e0982002383cc8008e08ae0023802c8008e10ba0023825f8008e0986002387008008e004600418036801060f2a00418020801ae0576006b8044801ae15ca006b803f801ae00f2006b8678801ae1746006b82bf801ae09fe006b855d801ae0872006b84f0801ae172e006b86bb801ae033e08bc8020c01ac00830ed70020c2fb4008300010020c22ec008304c90020c1314008304c10020c01b4008307950020c3154008307990020c115c008306770020c0bb4008300590020c1134008302e10020c2174008304bf0020c130c008304c70020c132c008304cf0020c147c00830e010020c010400f70a6f003dc2b0c00f70bc9003dc1e6c00f70749003dc0e6400f7039f003dc032c00f70833003dc208400f70ac1003dc04dc00f707fd003dc2e6400f70619003dc186c00f70d3f003dc125c00f702e3003dc0b7c00f70577003dc17cc1069) (ReplayFast.packedGroup 3 0x5987008016600b2006b8035801b61832006d8686801b608ba006d8121801b6190e006d8281801b6089e0e4a8035c000400d7006b0036c051c00db0ed70036c2fb400db00230036c010400db09770036c131400db04c10036c00c400db0c550036c1e6400db00590036c336c00db07950036c139400db024d0036c29e400db02ed0036c0ba400db085d0036c12fc00db04c30036c131c00db04cb0036c133c00db0b730036c134400db08110036c20b400db082b0036c208400db0a6d0036c361400db08fb0036c1e4c00db02c50036c321c00db09e70036c08ec00db03e10036c135c00db02c70036c13a400db06d50036c2a7400db097b0036c20dc00db0a470036c1fec00db0b030036c0f4c1a31))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x310032c008c00cb00650035c010400d704e50035c0bb400d700010035c2fb400d70ed70035c217400d704bf0035c130c00d704c70035c132c00d704cf0035c147c00d70e010035c2c3400d70b810739401660062005985f68016618aa0059876b801660046005980208016612ee00598262801660982005983cc8016605da005980008016610ba) (ReplayFast.packedGroup 0 0xcb))))
def a17 : List (Nat × Nat) := [(0,0x100041), (17,0x3f8180041), (24,0x7c0390180041), (32,0x7101fe041), (44,0xe4060010407c030), (50,0xe4070030008203f)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5982708016604560059812d801660b0e00598472801660406005980c18016613be005980dc838ba006300010018c0b2c006308650018c1344006304cd0018c1404006306990018c1384006304550018c130c006305750018c1374006304490018c28b4006304250018c05c4006305390018c062c006302ad0018c009c0063069d0018c0104006305b10018c10240063003103224010600020041826f8010609b60041834d80106099600418267801060a3e0041816280106046e00418274801060f7e0041809c8010601c200418094801060ec2004181d68010609fa0041847f80106075e0041857e8010613de0041808f81fb2006300010018c1384006304550018c15d4006304dd0018c1124006305390018c0ab4006301710018c10940063049d0018c136c0063069b0018c132c006305f10018c16c4006302450018c0a14006302990018c13c4006305650018c2264006300110018c06c4006300430018c22f4006305fd0018c319400630a990018c02ec0755002780008009e09c20027822a8009e0aea0027826e8009e08920027829c8009e055a0027824e8009e09a2002782668009e0a02002782618009e09be0027826d8009e0d36002781588009e11c2002785f88009e11d6002780078009e0276002780278009e01c600278013800c6058a0031811b800c608ce00318274800c60d02003183b0800c605c6003181d6800c6075e0031808f8127a004f04250013c1274004f04d10013c132c004f05f10013c16c4004f02450013c317409e10025815580096145a08488003c0004000f08650003c1344000f04cd0003c1404000f06990003c1e5c000f049d0003c1384000f04550003c130c000f04bf0003c1cbc000f09b70003c137c000f04dd0003c136c000f069b0003c132c000f00070012c215c004b05e50012c0eec004b092d0012c10ac004b00210012c2c4c004b00230012c0724004b05490012c16a4004b02a70012c076c004b029f0012c1a14004b06b10012c0914004b001102784008e0856002380108008e0d3a002382ba8008e152a002382228008e0d3e002381568008e1aea0023802b82a7a004305750010c13740043042f0010c111c0889000780008001e09a2000782668001e0a020007834c8001e093a000782708001e08aa000782618001e0aea0007826f8001e09ba0007826d8001e0892000782128001e02e20007829c8001e055a00078003800860866002183d98008608120021834f8008611d60021834e800860e4e002182d88008600ae002186748008607b60021811b800860cd6085a8003c0004000f04dd0003c05c4000f04250003c1124000f049d0003c1344000f04cd0003c1404000f04c30003c1384000f04df0003c1a6c000f04cb0003c2324000f06f10003c0a9c000f01db0003c2134000f06850003c0b24000f02450003c119c000f04f10003c328c000f0a990003c0044000f014b0003c13a4000f08230003c1a74000f003306324000617da00018700800061dae0001842e80006097e0001826180006098e0001826580006099e0001828f800060002000780038008601160021801180086131a0021876a80082004700230012c2fb4004b0c550012c3b5c004b00070012c22ec004b04c90012c1314004b04c10012c1e64004b00010012c1c7c004b04bd0012c30e4004b0e010012c2ab4004b04590012c19dc004b02ed0012c2174004b04bf0012c130c004b04c70012c3444004b02e90012c3a4c15a9002180118008617da0021862a800861dae002180038008611760021826480086098a00218260800860f3200218000800860e3e0021825e8008618720021870080086155a00218172800860cee0021853c8008605da0021842e80086097e0021826180086098e002186888008601160021817480086099600218267800860a3e002185b980086131a0021874880086130a0021817080086089a0021824b800861b8a0021857680086186a0021848a800861bfe0021850d800860f2a002184f0800860afe002182838008616f200218742800861ada002185ba800860042002583c98009612b605028011c2fb400470c550011c3b5c004700070011c22ec004704c90011c1314004704c10011c1e64004706770011c0bb4004702eb0011c000400470a790011c0bbc0047071f0011c12f400470c390011c380400470aad0011c11640047085d0011c12fc004704c30011c131c00470d110011c022c004704cb0011c133c0047051f0011c29d400470a770011c35e415a9000780008001e17da0007876b8001e10ba0007825f8001e0986000782638001e1c02000780118001e0082000780038009610f6002586af83a42000f0bed0003c3154000f0ed70003c008c000f00410003c25dc000f04c50003c1304000f07990003c1394000f00010003c29e4000f02ed0003c2c24000f02e90003c2174000f04bf0003c130c000f04c70003c132c000f04cf0003c1c7c000f04bd0003c30e4000f0e010003c2dcc000f09e90003c00c4000f00650003c0164000f02b90003c019c000f07490003c223c000f0abd0003c301c000f08110003c20b4000f082b0003c2084000f04d30003c27b4000f00250003c336c000f0a6d0003c3614000f07950003c23ec000f07930003c20dc000f0a470003c0b14000f09e70003c08ec000f02310003c377c000f03730003c13ec000f00270003c027c000f0ad90003c1984000f02990003c001c00d702df0035c0d1c00d705930035c348c00d7027d04eb400960046002580208009609ca002585f6800961dae0025842e80096097e0025826180096098e00258700800960002002580328009600b200258033800960e92002584088009613da002580188009613d20025862a8009612ee00258262800960982002583cc8009605da0025817480096099600258267800960a3e0025858680096092e00258012801ae122a006b872c801ae13c2006b86b68334200cb00230032c010400cb04e50032c000400cb0e010032c0aec00cb00650035c36341de5) (ReplayFast.packedGroup 3 0x6d8265801b6099e006d8353801b6098a006d8023801b6008a006d809c801b6185a006d8302801b61932006d826c801b6128a09228035c137c00d7000f0035c35d400d7005703264019e00020067824e8019e13e2006782708019e08aa006782668019e0a02006782618019e0aea0067826e8019e0d36006781588019e088e006785f88019e00ca006782748019e04560067812d8019e00b2006782da8019e08ce006784258019e0d02006780d38019e04f20067862b8277a00cb00010032c003c00cb04db0032c0f7400cb03bb0032c1a6c00cb04cb0032c133c00cb051f0032c20f400cb03ad0032c13f400cb00cd0032c355c00cb06d50032c049400cb071b0032c0f5c162900598432801660aea))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x49d003bc138400ef0455003bc15d400ef04df003bc1a6c00ef04cb003bc111400ef046d003bc1a0400ef0aa5003bc076c00ef01d9003bc169c00ef059d003bc0a9400ef0177003bc074400ef01cd003bc0a7400ef0aeb003bc231400ef065b003bc00a400ef04f1003bc319409d1006d8000801b609b6006d81ee801b60776006d826f801b60d36) (ReplayFast.packedGroup 1 0x3bc000400ef04d1003bc133400ef0501003bc130c00ef069d003bc136c00ef04bf003bc215c00ef03dd003bc179400ef04dd003bc1e5c00ef0865003bc009400ef))))
def a18 : List (Nat × Nat) := [(0,0x41), (3,0x35807101fa0f807883801bc0d5067830015c09f04e0240060020), (16,0x3880f405e02a4128085), (17,0x2fc07101e80d505e02e010a0300178074032011), (18,0x2e8030017c0b704f8270042011), (19,0x6b00e203f81fa0f807883801aa0c406002b815209904b02000bc03e018008003a011), (24,0xd601c408083f81fa0f807883901c00df06a83101800ae04f826410003e018008003a011), (32,0x6880e203f81f00e006c8354180099040017806002f0148090040011), (44,0x7101fa0f1072036019e0c906202a413e084), (50,0x3880fe07c038018008002f012406002d0100074032011), (51,0x1a203880fe07e83e01e20ec07203801aa0cf062030015209f04202000bc0300100074032011), (53,0xe200c005e02d0148074032011), (54,0x38812907f03c41c00c005402000bc02000e8064022008), (59,0x1ac03880fe07e83e01e20ec07403801b00d506783001700ad054029013e09c04c024011c030)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x78003800360596000d80b780036001a0027842b8009e0bca002782d38009e02ee002780e88009e0392002780e68009e00460027832d8009e117a002782748009e08be002781098009e0ba2002780328009e118a069e8006c0004001b02d10006c11bc001b04690006c1274001b06410006c1384001b04550006c1344001b04cd0006c1404001b04c30006c15d4001b04dd0006c1124001b06f50006c05c4001b05390006c16c4001b02990006c0034004f069d0013c0564004f0027001cc09840fad000d80008003609c2000d822a800360aea000d826e800360892000d829c80036055a000d81658003609a2000d8266800360a02000d826180036097e000d826d800360d36000d826580036099e000d844c800360086000d80308003601c2000d8094800360062000d801c8003609d2000d853080036017e000d83b080036001a0041847b80106018e0041864c8298a007302cb001cc132c007302bd001cc3b6400730bf5001cc02ec150900318000800c609be0031826d800c60d3600318265800c6099e0031828f800c6075a0031827e800c611fe003181d7800c615fa0031842382212004f04dd0013c1124004f02530013c0564004f01a70013c1f5c004f022902da4005e0002001782688005e099a001782808005e01020017834c8005e0f2e0017824e8005e09860017825f8005e0e5e0017826f8005e00620017800b8009e10aa002782d68009e12e6002784828009e00320027803c8009e17e20027834f8009e0eea002780338009e0ada0027801c8009e10ae0027816482462002f0001000bc0204002f0031000bc1344002f04cd000bc1404002f0699000bc1e5c002f049d000bc130c002f04bf000bc1cbc002f04e1000bc137c002f04dd000bc136c002f0865000bc0094002f0007000bc0b2c002f016f000bc005c004f08570013c1794004f00270020c1a74008307270020c2c4c0083006b0020c01b40083069f0020c16fc0083056d0020c098c00830bf30020c0b4c008304670020c17d4008300770020c076c008301c902d34009e0002002782708009e093a002782fc8009e13be002784f88009e08aa002782668009e0a02002782618009e0aea0027826e8009e0d36002781588009e088e002781298009e17e2002780118009e00ca002782748009e04560027802c8009e18ae002786c78009e034e084a800bc0004002f04d1000bc1334002f0501000bc1a64002f049d000bc0b04002f04e1000bc1154002f04c3000bc26dc002f0575000bc137c002f04dd000bc136c002f069b000bc132c002f0449000bc1094002f0171000bc14e4002f0027000bc0ab4002f069d000bc1c9c002f03db000bc0104002f05f1000bc01fc002f05b1000bc0b24002f0245000bc0a64002f04f1000bc2fcc002f0011000bc011c002f0043000bc0184002f077f000bc17fc002f05fd000bc1ddc002f00170041c0f04010700bb0041c21640a8d008180008020609a200818266802060f2e008182708020608aa008182808020609860081825f802060e5e008184db802060aea0081826f8020609ba0081826d80206056e0081843e8020613760081851980206167a0081834e80206001e008181ed8020601020083842a8020e12e60083803c8020e0a820083842b8020e0892008382128020e0a72008383228020e0812008384788020e054a0083835a8020e006a008380248020e00aa008386c48325a010300010040c1344010304cd0040c1404010304c30040c26ec0103069d0040c0adc01030b3d0040c28cc0103049d0040c12fc010304e10040c137c0103069b0040c132c0103007b0040c1a14010302c90040c0914010304670040c11b4010304f10040c01fc010308570040c35d4010300470698401fe09c2007f822a801fe0aea007f826e801fe0892007f80b8801fe0a72007f82d8801fe08120644803dc21f400f704e1003dc137c00f704dd003dc09e400f701d9003dc277c00f701a102b7400c6000200318268800c6099a003183cb800c60a0200318261800c6097e00318397800c609be0031826d800c60d3200318018801ee10aa007b82d6801ee12e6007b8482801ee0032007b85f8801ee0562007b81ed801ee00f2007b83ba801ee00ce007b801b801ee12fa007b85898259200f30001003cc0b0400f3069b003cc132c00f304cf003cc2a4c00f307b101d74019e0002006782708019e08aa006782ba8019e09ba006782248019e0a72006781568019e09b6006781ed8019e007a006782668019e0a02006782618019e0e5e0067825f8019e10aa006784828019e0d3e0067800c8019e09be006783ba8019e0082006780248019e16960067814c8187a006300010018c1344006304cd0018c1404006306990018c099c006307970018c1274006304e10018c1154006304c30018c12fc0063072f0018c26dc006304df0018c1374006304db0018c1a6c006304cb0018c2194006300250018c001c006302cb0018c05bc006300310033c215c00cf05e50033c019c00f3042b003cc008c00f30021003cc10f400f301c9003cc1a7400f30b13003cc1c9c00f305a7003cc264400f3006b003cc01b400f301d7003cc076c00f3069f003cc16fc00f3059b003cc167400f30685003cc0b4c00f3026b003cc0a7400f30407003cc058c00f30467003cc19fc00f305b3003cc13c400f30033003cc319409d1006780008019e09a2006782668019e0a02006782618019e097e0067842b8019e09ba006783cb8019e10ca006780128019e000e006780b78019e05960067834c8019e093a006782708019e08aa006783978019e0aea0067826d8019e00ce0079834e801e6162600798393801e600d60079834f801e600da007985f9801e60b7e00798169801e600f2007b840b801ee08ce007b8425801ee16ba007b8340801ee04f209de803cc179400f30865003cc127400f304e1003cc115400f304df003cc137400f304db003cc01dc00f3043f003cc072400f305f1003cc169c00f30245003cc075c00f30183003cc152c0b39) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xd84ef80036121a000d813c80036096e000d8342800360446000d8236800360432000d8010822f2000f00010003c1344000f04cd0003c1404000f04c30003c12fc000f072f0003c137c000f04db0003c1e5c000f00810003c1a64000f00170003c001c001b08550006c16b4001b09730006c2414001b00190006c01e4001b0bf10006c1dd4001b02b10006c0f6c001b00670006c00dc001b0b130006c25f412c9000780008001e09c20007824e8001e08aa000782358001e0d020007813c8001e13be0007826f8001e03b2000780ed8001e03aa000782ae8001e09a2000782668001e0a020007834c8001e0f2e000784f88001e09860007825f8001e0e5e0007826e8001e09b60007834d8001e004a) (ReplayFast.packedGroup 2 0x2f0169000bc08b4002f09f1000bc1384002f04dd000bc0714002f0b51000bc222c002f0177000bc1064002f062f05e94003602d2000d811680036093a000d82318003613e2000d83208003609c2000d822a8003609ba000d80e380036088e000d84458003604b6000d81298003610fe))))
def a19 : List (Nat × Nat) := [(3,0x35807101fc0fd07c03c41c80e006a833c18009c048020007c030), (6,0x1c407f03f41f00f107203801aa0cf06002a413e091), (11,0x1c407e83e01e20ec072033c18e0ad054029813e091), (24,0x1c40bc04b81fc0f8070030010006603000c005e029), (60,0x3f81c00d506002780be01f), (61,0xe203f41f60f1072033c15e09f), (64,0x35807101fc0fd07c03c41c80e006a833c1800af04e024007c030)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7780bc8278200cf04dd0033c111c00cf08e10033c278c00cf08650033c27c400cf06410033c138400cf04550033c137c00cf01710033c016400cf0a350033c2a2c00cf02210033c16ec00cf01db0033c060c00cf04830033c165c00cf09e10033c16f400cf020b0033c1a0400cf08bd0033c110c00cf015105a940166053e00598464801660cca005982178016602a20059802d8016611be005981578204a006f09e3001bc27c4006f0641001bc1384006f0455001bc15d4006f04dd001bc096c006f0a25001bc316c006f016b001bc2324006f08c7001bc10bc006f05b3001bc1724006f0655001bc0804006f021d001bc277c006f09e1001bc170c006f025f001bc1c0c006f07b3001bc0a1c0acd000780008001e13e2000783208001e09c20007822a8001e09a2000782668001e0a02000782618001e097e000783978001e0aea0007826f8001e09ba0007826d8001e0d360007824e8001e000e00378116800de008a0037834c800de006e0059842a8016615420059803c8016600b20067834e8019e0e4e0067803b8019e00ce007f8235801fe0d02007f813c801fe03b2007f84ef801fe00fe008382748020e11620083842b8020e08920083829c8020e0fae0083839882f8a00ff01fb003fc080c00ff08c3010f401de000200778280801de09860077825f801de10aa0077803c801de09be00778397801de005600778270801de08aa007784db801de0aea0077826e801de09b60077834d801de099600778267801de0076007785a3801de169a007785a7801de11fe007781d7801de08920077829c801de13de0077808f801de0fce00778156801de124a007782b4801de0fda0077809c81f0200cf04db0033c130c00cf069d0033c0f6c00cf00450033c1c9c00cf04df0033c12fc00cf08550033c00ac00cf06990033c08b400cf09f10033c138400cf04550033c134400cf09b70033c15d400cf04dd0033c132c00cf0067003bc13a400ef08b1003bc215c00ef0449003bc14e400ef02ad003bc1efc00ef0049003bc015c00ef08f5003bc0a7c00ef0a8b003bc009c00ef0bd3003bc222c00ef01c5003bc1a7c00ef0721062c4019e045a006783208019e09c200678033801de038a00778131801de16a200778102801de02ce021e8033c136c00cf03db0033c130c00cf04bf0033c215400cf06990033c26dc00cf04df0033c133c00cf069f0033c1c8400cf0067003bc215c00ef0be1003bc25f400ef0757003bc01bc00ef0b5905314019e1db20067811b8019e02ae006782788019e0b6600678169829c200b30001002cc133400b30501002cc130c00b304bf002cc215400b3022d002cc127400b30465002cc118c00b309f1002cc190400b3072f002cc15d400b304e1002cc137c00b304dd002cc136c00b3069b002cc071c00b30447002cc222c00b3025b002cc094c00b304e9002cc277c00b3080b002cc22c400b30279002cc084400b30219002cc215c00b30685002cc2d2400b30643002cc2c3c00b30425002cc119c00b301cb02d840116038609d2801bc0004006f04d1001bc1334006f0501001bc130c006f000d001bc1a74006f04bf001bc28ec006f0857001bc05a4006f022d001bc1274006f09f1001bc1904006f04e1001bc1154006f04df001bc1374006f0699001bc0164006f00370022c1574008b046b0022c11bc008b06810022c09e4008b01d90022c277c008b00450033c071400cf02630033c2d4400cf06cf0033c1cc400cf091b0033c05dc00cf020d0033c068c00cf05a50033c254c08bd0045800080116099a004582808011609860045834e801160aea0045826e8011609b60045834d801160d3e0045865c80116088a004585ae8011609d20045848b801161a56004580228019e122203ac802cc000400b30a3b002cc215c00b303bb002cc219400b309d5002cc26dc00b304df002cc137400b304db002cc1a6c00b304cb002cc133c00b3051f002cc0aac00b30d43002cc0eb400b304fd002cc23fc00b303af002cc205400b309ef002cc047c00b30041002cc0b2c00b307ed002cc04e400b3013d002cc051400b308e300184010610ca004180b4801060aea004182708010609ba0041826d80106125a004182d4801060856004185b78010603920444801bc0004006f04d1001bc1334006f0501001bc1a64006f04c3001bc0034006f069d001bc12fc006f0a3b001bc215c006f0169001bc08b4006f09f1001bc1904006f04db001bc1a6c006f00370020c087c008302230020c010400b3069f002cc016400cf04e90033c245c00cf0d2b0033c011400cf091101d640166045a0059824e8016609c20059822a801660aea0059826e8016609b6005980288016608ce005983408016604f2005984ef8016604a20059862b8016616ba005980a7801660c8a084a8028c08b400a305870028c172c00a302510028c233c00a3021904ef4010608ca0041827080106038a004181318010616a20041844580106080a0041801c8010617ce004182ad801060a2a004181228174a007304e1001cc098c007301c5001cc2d4400730405001cc219400730575001cc356c007308cd001cc062c161d00378000800de09a200378266800de0a020037826d800de0e4e0037834c800de09860037834e800de097e0037851d800de10ae003781ee800de077600378116800de0582003784ea800de136e0037826f800de0d3600378265800de099e003781d9800de0e8200378013800de002e0037834f800de0e42003781e2800de16ee0037862c800de00a600378028800de00ae00378031800de0a160037853d800de0c3e003783df800de0f52003784d0800de07fe0037842c800de10b600378169800de07ea00378404800de13de00378485800de0c6a00378343800de05320037862b81fd2004f022d0013c27c4004f04c30013c1344004f09b70013c137c004f04cb0013c097c004f02630013c0984004f09df0013c1a7c004f07210013c13c4004f048f0013c080c004f0a710013c222c004f04e90013c00241b01) (ReplayFast.packedGroup 3 0x69b0041c132c010702290041c13c4010704d10041c08ac010704e90041c2b2c0107000f0041c1334010705010041c130c010704bf0041c26dc010704db0041c24d4010709390041c1f24010707cb0041c16240107007f0041c32c4010700330041c014c18bd007f8000801fe075a007f81d7801fe023e06668033c000400cf04cd0033c1cbc00cf07970033c140400cf04c30033c0ac400cf0bf10033c003c00cf04dd0033c12fc00cf08650033c009400cf09f10033c190400cf04db0033c1a6c00cf00370033c13a400cf0067003fc215c00ff05e5003fc0eec00ff03dd003fc01dc00ff029f003fc199400ff0a53003fc00a400ff0d5701d6401de13c600778110801de13f6007782d4801de0906))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4d10001c13340007072f0001c1404000704c30001c0ac400070bf10001c003c000704dd0001c12fc000708650001c0094000704db0001c1a6c000702bf0001c08ac000704e90001c020c000702a70001c0164000708570001c1524000703dd0001c000c010b02a5056d4016609ba005982238016609c20059826f8016600b206f08041c00040107) (ReplayFast.packedGroup 0 0x1c00040007))))
def a20 : List (Nat × Nat) := [(1,0x1ac03880fe07c03c41c00de068833c1800a904f827010003e01800bc054011), (3,0x1ac03880fe07e83e01e20e4070035419e0c004e020007c030), (19,0x3581974c681c407e83c41da0e4067831c15c09101c00c0052026), (27,0x1c407e83e01e20e407003501a00cf064831015209f), (28,0x1c407e83c41dc0df06d03401960c9056827c12208e), (32,0x3880f406f03541a00cf05e028013e091), (34,0x3880f1072033c15e091), (40,0xf1072036019e0cb0648318188091), (44,0xe203c41bc0cf054827c13409902480f806002f016808002200c), (51,0x34407101fc0fd07c03c41c80e006a034019e0c406002a413e09c04800f806002f), (59,0x1dc0d4068033c17c0b7050027c11c04e), (63,0x5e01fc0f807003001000740300124070037)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4bf0005c21540017002b0005c25cc001707970005c136c0017069b0005c132c001704cf0005c2414001700190005c2fc4001703db0005c00f4001707db0005c00a4001708f50005c2f740017060b0005c2adc001702a50005c01740017004f0005c002c00b70bef002dc298c00b70aff002dc036c09b1004f826d8013e007a004f800c8013e09ba004f85998013e0106004f81518013e053208f08014c136c0053003d0014c0064005304df0014c01240053005f0014c01bc005301270014c3184005309270014c2714005307730014c1ddc005308530014c0fdc005304bd0014c2d5c00530b590014c298c00530dbf03724000e0002000382688000e099a000383cb8000e000e000382808000e09860003825f8000e0e5e000384db8000e09be0003826e8000e09b60003834d8000e0996000384328000e004a00038001800a6056e002984dd800a6167a0029834e800a6001e00298565800a607b6002980148013e057e004f81158013e0452004f82748013e09e2004f80028013e0fa6004f86328013e1b4e004f80198013e0086004f80278016e01da005b83368016e0fb2005b867e8016e1a72005b81d88160a005300010014c1344005304cd0014c1cbc005307970014c1404005302b70014c2cf40053000f0014c130c005309bb0014c1a740053016d0014c278c005304dd0014c12fc005308650014c0094005309f10014c1904005304e10014c137c005304db0014c1a6c005304cb0014c289400530a350014c01dc005304e90014c13c4005305e50014c001400530c650014c302c005300430014c075c0053066d0014c0abc0add000380008000e09ba000382688000e099a000382808000e09860003825f8000e0f2e000384328000e004a000383978000e136e0003826d8000e0d36000382658000e099e0003834c8000e00060029834e800a60e4e002980148016e057e005b81158016e0452005b82748016e09e2005b80028016e0022005b86328016e0106005b80218016e00b60085855980216137a008586d982bfa005300010014c136c005304d10014c1334005305010014c130c005300030014c1a74005303db0014c1c9c005306990014c001c005309e30014c1374005304bf0014c1e5c005308650014c0094005309f10014c1904005304e10014c11540053072f0014c15d4005304df0014c1a6c005304cb0014c00a4010b00850043c1b8c010f06dd0043c13a4010f02610043c28d4010f00050043c021c0113029f0044c24a4011304490044c1bd40113069f0044c0b74011306cf0044c0acc0113056b0044c23740113012b0044c02fc00fd0085834e8021613c6008583208021609c20085822a802160aea0085826e8021609b600858267802160a3e0085851280216053e00858464802161b52008580fc802160822008582788021600220085804180216162600858224802160dea008580b8802161d5e008582d88021605ba0085848080216058a00858159802160ad6008584bc8021602560085805d80216162a0085836a813f2005300010014c136c005304d10014c1334005305010014c130c0053069d0014c0f6c005306990014c1374005304bf0014c1e5c005308650014c0094005309f10014c19040053072f0014c137c0053069b0014c00a4010b04e90042c0014010b00870042c019c010b00850044c0a7c01130929034f4021e0002008780128021e10ae008782f28021e0776008786958021e00ee008781d68021e053e0a528042c0004010b02630042c1344010b04cd0042c1404010b04db0042c1c9c010b04c30042c1a74010b06990042c2194010b07970042c1384010b04550042c15d4010b04dd0042c1a6c010b04cb0042c1124010b01710042c019c010b029f0042c2324010b04330042c1d64010b00830042c0a74010b00110042c1674010b04f10042c06cc010b05d30042c210c010b0a910042c0a1c010b0b11031f4020e09b6008381ed8020e136e008382708020e09be008383038020e0efe008380198020e00b6008381ea8020e0ad6008380398180200cf04dd0033c05c400cf04490033c278c00cf08650033c190400cf05750033c138400cf0a8b0033c088400cf06f10033c1d0400cf04830033c074c00cf047704f0400a600020029826d800a609a200298266800a60a0200298261800a60d3a002981ed800a60e4e0029834c800a613c6002984f8800a60c820029826f800a6144a0029814f800a600520067834f8019e0b9a006784a38019e05a6088a8014c0004005309f10014c278c005306410014c2894005308c90014c0a7c005304dd0014c1344005304cd0014c1404005304c30014c12fc005307970014c2194005300250014c1384005304550014c1cbc005304df0014c1a6c005304cb0014c098c005304330014c019c00530b130014c00a40107029d0041c00440107059d0041c13c4010701d70041c210c010705490041c05e413c100298261800a6097e0029842b800a607760029826d800a60d3a002981ed800a60d32002984db800a609be00298524800a60d62002980148020e0086008380168387200cf04330033c138400cf04dd0033c3abc00cf01530033c108c00cf09010033c176c00cf01b30033c06f400cf09df0033c09441115000380008000e09a2000382668000e0a020003834c8000e000e000384f18000e09ba000382618000e097e000383cb8000e10ca000380128000e13e2000382708000e08aa000383978000e09be0003834d8000e0996000381588000e11c2000382238000e17e2000383908000e0006006780338020e010600858371802160dba008581308021608260085820580216081e00858208802160ace0085846f80216004200858143802160db609f28041c003c010704dd0041c111c010709e30041c27c4010706410041c26dc010704df0041c28940107029f0041c232401070da90041c104c010701f90041c237c010704f10041c0abc010708130041c25e40107094b0041c0174010700630041c1f24010700a70041c24ac0bfd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4980248015600aa005f86c48325a00bb0001002ec140400bb04c3002ec26ec00bb069d002ec0f1400bb04db002ec0f6c00bb072f002ec1e5c00bb000f002ec137c00bb04bf002ec215400bb002b002ec25cc00bb09f1002ec190400bb04dd002ec289400bb02cb002ec006400bb005b002ec23d400bb06b5002ec005400bb02a5002ec011c00bb066d002ec1f7400bb0299002ec362400bb08f1002ec014c00bb02a305994011e09be0047826d8011e008e005d802b801761b120bee802dc012400b70055002dc362411b50019843e8006609be001980158006609ba0019826d80066055e001980348006611e60019835a80066056609368005c0004001704df0005c1cbc001705010005c130c0017) (ReplayFast.packedGroup 2 0x338000800ce18ca00338019801560086005586588015611de03ac8024c00040093072f0024c1404009304c30024c12fc009307970024c25cc009309bb0024c1a74009300350024c27c4009306410024c137c009304db0024c28940093005d0024c0b2c17c10035826d800d607b60035843e800d6136e0035826f800d6006a))))
def a21 : List (Nat × Nat) := [(1,0x35807101fc0fd07c03c41c80e0067830013e09c048020007c030), (5,0xcbc1c407f03e01e20e0060027813809004000f806002f), (12,0x1c407882bc11c05e01f00c005a027010007c03a00c), (20,0xd5e5d00e2047c1fc0f804000f806002f014807c022004), (25,0xf8070030009a04901800a404802000e806802200c), (26,0x174038811f07882bc06002d014808003a011), (35,0x2e8071025211e01f00c005a02000f807402200a), (36,0x65e0e203c41c80d4068033c1920c0057827813809004700f806002d), (39,0x1c408e030013c09c04c825812003e01800bc05202000f807402200c), (45,0x5d00e2047c06002d014809803a011), (51,0x3880ee06a034019e0ae054027c13208e), (65,0xe200f806002f014809804001d0088038018008)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x1f84f88007e0c82001f826e8007e057a001f85128007e0596001f800f80126053a004980098012609e200498130801261086004984f08012608ea0049823880126044600498028801260422004981098012603f2004984ef80126117a004981288012603460554800fc0f14003f04db000fc0f6c003f04df000fc2154003f004b000fc2c6c003f002b000fc0a84003f09d5000fc26dc003f064d000fc1e04003f0935000fc24dc003f07c7000fc1504003f0053000fc015c003f0071000fc142c003f0401000fc20fc003f0775000fc2fa4003f07a7000fc149c003f03c3000fc007c009309c30024c14340a3500338000800ce09be00338280800ce09860033825f800ce10aa00338397800ce00960033858d800ce00560033826d800ce0d3600338265800ce099e00338445800ce0a3200338169800ce053a003383c0800ce126a0033849b800ce0f92003383e5800ce17b200338532800ce14c605788013c08b4004f09f10013c1904004f04e10013c2fc4004f069f0013c0ac4004f01c50013c098c004f088b0013c2d44004f01670013c1464004f015f0013c005c004f0bd30013c375c004f021f0013c11fc0445001784f88005e1116001781288005e040a001786318005e04460017823e816f2001f00010007c1344001f04cd0007c1404001f00450007c1a64001f022d0007c27c4001f06410007c130c001f04bf0007c1cbc001f09b70007c137c001f04dd0007c136c001f069b0007c132c001f01690007c28ec001f0b670007c2194001f09e30007c215c001f02ab0007c2894001f0a350007c2a2c001f02210007c0eec001f03dd0007c13a4001f04f10007c003c002f02b5000bc012c002f0013000bc19e4002f0901000bc2784002f0179000bc1524002f02a7000bc24d4002f07cb000bc01fc002f00c9000bc02e4002f00d502514003e008a000f834c8003e0986000f826d8003e17e2000f834f8003e0562000f801e8003e004e000f83a08005a000700010001c001c000704d10001c1334000705010001c130c000704bf0001c1cbc000704df0001c1a6c000704cb0001c1e5c000700030007c2154001f09730007c00ac001f000b0007c2cf4001f06990007c003c006709bb0019c1a74006703c50019c00d4006700190019c00540067022b0019c08a4006704e90019c00cc09e1001980008006609b6001981ed8006609be00198397800660a020019826180066097e0019842a800660056001984b9800660f2e0019826e80066053e0019845f8006617ba00198305800660846001981528006600d2001984788006605320948800ac0004002b04d1000ac1334002b072f000ac1404002b04c3000ac12fc002b0797000ac25cc002b09bb000ac1a74002b0035000ac0f14002b04db000ac0f6c002b000f000ac137c002b0855000ac00ac002b09f1000ac1904002b069b000ac132c002b0049000ac13a4002b0033000ac13c4002b0a35000ac0b2c002b0019000ac1dd4002b066b000ac0054008d) (ReplayFast.packedGroup 4 0x1384928004e1142001382b48004e09ea001380868004e09de0013867c8004e04be001385ad8004e038a001386a98004e02ce0b508004c0004001304df0004c1344001304cd0004c1cbc001305010004c130c001304bf0004c001c001300030004c003c001308550004c00ac001300450004c1a64001302a10004c0b94001302db0004c26dc001304db0004c1a6c001304cb0004c009c001302b50004c012c00130b1b0004c007c0013029f0004c230c001300130004c1a74001307270004c0f14001309290004c359400130d6b0004c15ac001307850004c1ccc001300090024c018c00930b610024c14ec00930d4b0024c18840093010103144004e09be001380258004e056a0013842a8004e0056001381168004e13e2001382708004e08aa001382ba8004e09ba0013826d8004e088e001385e78004e1a12001382178004e029a0013846f8004e055e001384098004e0e66001383e48004e12fa0013814e8004e0026004983d98012609e20049814381b6a003f0001000fc1344003f04cd000fc1404003f04c3000fc001c003f0003000fc003c003f0027000fc137c003f04bf000fc2154003f072f000fc0114003f0699000fc012c003f0b1b000fc08b4003f09f1000fc136c003f069b000fc132c003f04cf000fc00cc003f01c7000fc1a74003f0727000fc007c009304e90024c245c009300610024c04a40093056b0024c15e400930a630024c2bfc00930c990024c13640093011f064f4007e045a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xf80418003e045e000f8008813c2000b001b0002c02cc000b00050007c1dc4001f075f0007c010c001f06c705e54002609b60009801e8002605620009826e80026000e0009804180026053a0009800880026111a04f08003c0a64000f0b130003c1124000f04250003c05c4000f023702d84000e0002000382688000e099a000382808000e09860003825f8000e0e5e000384db8000e09c20003826f8000e09ba0003826d8000e0d36000382658000e099e000380038000e00060009811680026008a0009834c80026001e0009842a800260056000980048004e05560013801d8004e168e001385a68004e169e0013847f8004e075e001386be8004e13de0013808f8004e0fce0013834e8004e0e4e) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3ad0009c234c075d0011826e8004602e2001182708004609b60011837880046030a001184268004613c2001184d18004604120011875b80046039e05e88007c006c001f04db0007c00f4001f00830007c1384001f04df0007c00b4001f00730007c1c64001f09790007c02dc15fd0009826d80026007a000981588002609ba00098003800260012) (ReplayFast.packedGroup 0 0x2706730009c25e40027013d0009c02dc0027))))))
def a22 : List (Nat × Nat) := [(1,0xd601c407f03f41f00f1072038019e0c004e020007c030), (2,0x35783f809e04901f00e006002f0148098040011), (3,0x2fc03541920b7054027c120009), (4,0x1ac0d0e5f80e203f41e20ec06a832413e09001f00c005e029010007402200e), (7,0xd5e5d00e2038009e03e01800bc05202000e806c02200c), (8,0x1c406f035019209f04c8238110084), (9,0x1fc0f8070030010005e027810007c03701800bc054026010004401c00c), (10,0xd601c407c03c41c80e006a034019e0c0057827813809004700f806002d), (11,0x1fa0f807883901c00d4068033c1980c906002ec1600ad04e023810e04e), (12,0x65e0e2047819e0c0057827813809004780f805a029), (19,0x17e03880fd07c03c41c80e006a033c18009e04e0244058020), (25,0x65e0e203f81fa0f807883b81c00d006002c013c09c048823810003e01800bc05a020)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1916 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1916 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1916 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1916 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1916 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1916 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1916 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1916 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1916 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1916 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1916 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1916 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1916 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1916 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1916 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1916 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1916 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1916 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1916 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1916 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1916 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1916 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1916 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1916 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1916 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1916 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1916 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1916 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1916 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1916 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1916 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1916 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1916 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1916 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1916 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1916 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1916 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1916 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1916 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1916 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1916 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1916 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1916 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1916 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1916 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1916 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1916 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1916 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1916 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1916 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1916 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1916 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1916 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1916 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1916 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1916 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1916 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1916 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1916 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1916 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1916 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1916 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1916 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1916 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1916 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1916 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1916 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1916 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1916 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1916 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1916 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1916 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1916 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1916 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1916 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1916 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1916 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1916 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1916 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1916 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1916 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1916 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1916 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1916 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1916 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1916 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1916 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1916 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1916 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1916 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1916 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1916 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1916 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1916 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1916 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1916 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1916 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1916 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1916 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1916 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1916 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1916 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1916 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1916 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1916 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1916 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1916 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1916 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1916 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1916 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1916 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1916 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1916 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1916 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1916 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1916 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1916 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1916 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1916 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1916 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1916 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1916 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1916 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1916 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1916 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1916 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1916 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1916 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1916 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1916 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1916 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1916 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1916 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1916 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1916 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1916 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1916 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<1916 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<1916 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<1916 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<1916 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<1916 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 64, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<1916 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg143 : ∀ i : Fin 64, outRef (9152+i.val)%2≠0 → outRef (9152+i.val)/2<1916 ∧ newAt (outRef (9152+i.val)/2)=(9152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg144 : ∀ i : Fin 64, outRef (9216+i.val)%2≠0 → outRef (9216+i.val)/2<1916 ∧ newAt (outRef (9216+i.val)/2)=(9216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg145 : ∀ i : Fin 64, outRef (9280+i.val)%2≠0 → outRef (9280+i.val)/2<1916 ∧ newAt (outRef (9280+i.val)/2)=(9280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg146 : ∀ i : Fin 64, outRef (9344+i.val)%2≠0 → outRef (9344+i.val)/2<1916 ∧ newAt (outRef (9344+i.val)/2)=(9344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg147 : ∀ i : Fin 64, outRef (9408+i.val)%2≠0 → outRef (9408+i.val)/2<1916 ∧ newAt (outRef (9408+i.val)/2)=(9408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg148 : ∀ i : Fin 64, outRef (9472+i.val)%2≠0 → outRef (9472+i.val)/2<1916 ∧ newAt (outRef (9472+i.val)/2)=(9472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg149 : ∀ i : Fin 29, outRef (9536+i.val)%2≠0 → outRef (9536+i.val)/2<1916 ∧ newAt (outRef (9536+i.val)/2)=(9536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<9565) : outRef i%2≠0 → outRef i/2<1916 ∧ newAt (outRef i/2)=i := by
  by_cases he0_75 : i<4800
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
    · by_cases he37_56 : i<3584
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
        · by_cases he46_51 : i<3264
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
              · by_cases he54_55 : i<3520
                · have h := routePg54 ⟨i-3456,by omega⟩
                  rw [show 3456+(i-3456)=i by omega] at h
                  exact h
                · have h := routePg55 ⟨i-3520,by omega⟩
                  rw [show 3520+(i-3520)=i by omega] at h
                  exact h
      · by_cases he56_65 : i<4160
        · by_cases he56_60 : i<3840
          · by_cases he56_58 : i<3712
            · by_cases he56_57 : i<3648
              · have h := routePg56 ⟨i-3584,by omega⟩
                rw [show 3584+(i-3584)=i by omega] at h
                exact h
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
        · by_cases he65_70 : i<4480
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
  · by_cases he75_112 : i<7168
    · by_cases he75_93 : i<5952
      · by_cases he75_84 : i<5376
        · by_cases he75_79 : i<5056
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
              · have h := routePg78 ⟨i-4992,by omega⟩
                rw [show 4992+(i-4992)=i by omega] at h
                exact h
          · by_cases he79_81 : i<5184
            · by_cases he79_80 : i<5120
              · have h := routePg79 ⟨i-5056,by omega⟩
                rw [show 5056+(i-5056)=i by omega] at h
                exact h
              · have h := routePg80 ⟨i-5120,by omega⟩
                rw [show 5120+(i-5120)=i by omega] at h
                exact h
            · by_cases he81_82 : i<5248
              · have h := routePg81 ⟨i-5184,by omega⟩
                rw [show 5184+(i-5184)=i by omega] at h
                exact h
              · by_cases he82_83 : i<5312
                · have h := routePg82 ⟨i-5248,by omega⟩
                  rw [show 5248+(i-5248)=i by omega] at h
                  exact h
                · have h := routePg83 ⟨i-5312,by omega⟩
                  rw [show 5312+(i-5312)=i by omega] at h
                  exact h
        · by_cases he84_88 : i<5632
          · by_cases he84_86 : i<5504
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
              · have h := routePg87 ⟨i-5568,by omega⟩
                rw [show 5568+(i-5568)=i by omega] at h
                exact h
          · by_cases he88_90 : i<5760
            · by_cases he88_89 : i<5696
              · have h := routePg88 ⟨i-5632,by omega⟩
                rw [show 5632+(i-5632)=i by omega] at h
                exact h
              · have h := routePg89 ⟨i-5696,by omega⟩
                rw [show 5696+(i-5696)=i by omega] at h
                exact h
            · by_cases he90_91 : i<5824
              · have h := routePg90 ⟨i-5760,by omega⟩
                rw [show 5760+(i-5760)=i by omega] at h
                exact h
              · by_cases he91_92 : i<5888
                · have h := routePg91 ⟨i-5824,by omega⟩
                  rw [show 5824+(i-5824)=i by omega] at h
                  exact h
                · have h := routePg92 ⟨i-5888,by omega⟩
                  rw [show 5888+(i-5888)=i by omega] at h
                  exact h
      · by_cases he93_102 : i<6528
        · by_cases he93_97 : i<6208
          · by_cases he93_95 : i<6080
            · by_cases he93_94 : i<6016
              · have h := routePg93 ⟨i-5952,by omega⟩
                rw [show 5952+(i-5952)=i by omega] at h
                exact h
              · have h := routePg94 ⟨i-6016,by omega⟩
                rw [show 6016+(i-6016)=i by omega] at h
                exact h
            · by_cases he95_96 : i<6144
              · have h := routePg95 ⟨i-6080,by omega⟩
                rw [show 6080+(i-6080)=i by omega] at h
                exact h
              · have h := routePg96 ⟨i-6144,by omega⟩
                rw [show 6144+(i-6144)=i by omega] at h
                exact h
          · by_cases he97_99 : i<6336
            · by_cases he97_98 : i<6272
              · have h := routePg97 ⟨i-6208,by omega⟩
                rw [show 6208+(i-6208)=i by omega] at h
                exact h
              · have h := routePg98 ⟨i-6272,by omega⟩
                rw [show 6272+(i-6272)=i by omega] at h
                exact h
            · by_cases he99_100 : i<6400
              · have h := routePg99 ⟨i-6336,by omega⟩
                rw [show 6336+(i-6336)=i by omega] at h
                exact h
              · by_cases he100_101 : i<6464
                · have h := routePg100 ⟨i-6400,by omega⟩
                  rw [show 6400+(i-6400)=i by omega] at h
                  exact h
                · have h := routePg101 ⟨i-6464,by omega⟩
                  rw [show 6464+(i-6464)=i by omega] at h
                  exact h
        · by_cases he102_107 : i<6848
          · by_cases he102_104 : i<6656
            · by_cases he102_103 : i<6592
              · have h := routePg102 ⟨i-6528,by omega⟩
                rw [show 6528+(i-6528)=i by omega] at h
                exact h
              · have h := routePg103 ⟨i-6592,by omega⟩
                rw [show 6592+(i-6592)=i by omega] at h
                exact h
            · by_cases he104_105 : i<6720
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
              · by_cases he110_111 : i<7104
                · have h := routePg110 ⟨i-7040,by omega⟩
                  rw [show 7040+(i-7040)=i by omega] at h
                  exact h
                · have h := routePg111 ⟨i-7104,by omega⟩
                  rw [show 7104+(i-7104)=i by omega] at h
                  exact h
    · by_cases he112_131 : i<8384
      · by_cases he112_121 : i<7744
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
        · by_cases he121_126 : i<8064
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
              · by_cases he124_125 : i<8000
                · have h := routePg124 ⟨i-7936,by omega⟩
                  rw [show 7936+(i-7936)=i by omega] at h
                  exact h
                · have h := routePg125 ⟨i-8000,by omega⟩
                  rw [show 8000+(i-8000)=i by omega] at h
                  exact h
          · by_cases he126_128 : i<8192
            · by_cases he126_127 : i<8128
              · have h := routePg126 ⟨i-8064,by omega⟩
                rw [show 8064+(i-8064)=i by omega] at h
                exact h
              · have h := routePg127 ⟨i-8128,by omega⟩
                rw [show 8128+(i-8128)=i by omega] at h
                exact h
            · by_cases he128_129 : i<8256
              · have h := routePg128 ⟨i-8192,by omega⟩
                rw [show 8192+(i-8192)=i by omega] at h
                exact h
              · by_cases he129_130 : i<8320
                · have h := routePg129 ⟨i-8256,by omega⟩
                  rw [show 8256+(i-8256)=i by omega] at h
                  exact h
                · have h := routePg130 ⟨i-8320,by omega⟩
                  rw [show 8320+(i-8320)=i by omega] at h
                  exact h
      · by_cases he131_140 : i<8960
        · by_cases he131_135 : i<8640
          · by_cases he131_133 : i<8512
            · by_cases he131_132 : i<8448
              · have h := routePg131 ⟨i-8384,by omega⟩
                rw [show 8384+(i-8384)=i by omega] at h
                exact h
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<9565 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<9565 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<9565 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<9565 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<9565 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<9565 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<9565 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<9565 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<9565 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<9565 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<9565 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<9565 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<9565 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<9565 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<9565 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<9565 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<9565 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<9565 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<9565 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<9565 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<9565 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<9565 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<9565 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<9565 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<9565 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<9565 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<9565 → wantedMask (newAt (1664+i.val))=get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val)<9565 → wantedMask (newAt (1728+i.val))=get4 s23 (1728+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val)<9565 → wantedMask (newAt (1792+i.val))=get4 s23 (1792+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 60, newAt (1856+i.val)<9565 → wantedMask (newAt (1856+i.val))=get4 s23 (1856+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1916) : newAt i<9565 → wantedMask (newAt i)=get4 s23 i := by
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
  · by_cases he15_22 : i<1408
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
      · by_cases he18_20 : i<1280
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
          · have h := newPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
    · by_cases he22_26 : i<1664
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
      · by_cases he26_28 : i<1792
        · by_cases he26_27 : i<1728
          · have h := newPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
          · have h := newPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
        · by_cases he28_29 : i<1856
          · have h := newPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
          · have h := newPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
