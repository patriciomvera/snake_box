import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x1ee22fc8bc22e58b662c914a4f3941890640d150650d122ee8b8e2d78b1d0163cd42c03bc8f34078c6a78b8a2d68b1a2d58b14b690cc43300cbc32e2d8832d8b102bd252c2ba25601d60750949074c52406f43071460510143c1b50c043000f983de046c2f60ac82be0acc2ae04581a7 else (if page < 2 then 0x3644d92325cca032a0c965420c953298b0e2c3480d204080f202881320494b953e94f98c4e2ce142453414cd56014bd4780fd03f3516c34c534c349533d45407c147635b8d7a466cd6b35fd1a335b52d8465e3118bfa2f28b2cb532d04b722db63108bf62f18b68918246492e257c95a else 0x8bea2ed8b862d35c7233a8cde3178c122f98bb22d258293c04f413d38ce631c8c5a3038be22eb8b4530b4c6930a4c6531d8cd632f8c9e3218c6e3158c0a2f78baa2de8b416b15b351b746d957355b56a955bd6c4543d50e54356b3409d02640e90358c523018bda2e98b762cf364cd90)) else (if page < 4 then 0x801e0056a9e0047e099af7e0d9ae6f85c0e74adbc470a5d5d6f3de1f7009d166e11b7f77c5deb77cda9277b5dec6899ce5665dcf1664dcea6645ce66e15a7c6df1b136c718d56349b156c3d8cf69ada686865a1b631596b596d65c5bfd65d5c017028cf633b8ce23318c9231e8c62305 else (if page < 5 then 0x8149eed7bc5ef37bd1eec88cde857a49e84888624d886e2728879dba76e61fe71f5c7f72021f26dd153b54cd58456221d06c921cc6ac9ab1881daaf881a20568c9a3166da1e166ce1dc64c1eca7b4e0657b19edb81adec88321ed14e013dc4f8a0de73512ad4c9132c4ca9c5e6e1e003 else 0x8dde3748d9e1be512d76e5d897585ce97385c757195b1d6c05ad96ad59b9620583960557e55cf56a94db532944749851d444c50733d24f0039d4dad32acb7a2c8496723d083314d83f50d342c905ba28e8a422918aea2b989f22b084fa14884f614b89e22af89ba0f483b20f383d6047))) else (if page < 9 then (if page < 7 then 0x7d6e0af64758f463cdcb36ab599565fd97c65c596f65b196865c98cb573568f5c5970c5c2507141bd6bc3d1ceab2de15ff2598964578547d572d5c73244c8b407caf240608f33bfc8e923b4efc49c92700574e923a30e8a239c8e405088e221e4861215c8560cd42fa0bdc1ea06bc11a else (if page < 8 then 0x57114f65ae56b801414b25ca9735847939883012d05d7d7538db63668d963648d8a35e8d7235900a9b630a0c4842d119412408d3e46261f146191884894e2448254b7894a2518ade1e57e262a1780e26073ee1d6893e24b893203a798203476860c37665ca17d85cbb8461f5c82d5cbd else 0x857e1807429d090a095eb883df1d682d9d17c6df1f6e6e17f6cf9f975dbe2116bd5aef89e4085307c03d4cb9c8582d9aea5dc8b468911675652db625e39bf40090c366b681826bb5c1476007f355a14e02caa3682cf0e3d7a79a593a0c852234c8d0595d5b457795415a916865a155fc)) else (if page < 11 then (if page < 10 then 0xd01a0d6585b400a5934927b54031338e2009e427a09e13444d3c200080d42b50b8459118c4851315228565123c48ad22d11604e308741ff0d6824f092437b22d0383082a036841a1416d09e977a71cde7c842536e461876b31ac6862db9273f98bf6ea5b086815b0a844e10f843217b else 0x1c40870e01673223c7b656ac12b22241c58dc92b4188c79355584a6554820983c0b1b7c783093eed6564b3117f57e832656bd5d656ddf3e4c3c388138a2150d39ac93b34c2084a0f0a096d3cc22c82ed414c19e067cd827c8134e8a0da47695da46891ca211a54c562b2088e38741bf) else (if page < 12 then 0x132c4cd3c189231220500097c291400506704953b10c652f512588c313ec4ad10d81f7118501d04ed7e46b5821847ee107720d4254711cda4bcd3b98414f1a136c29c4fc88a608413f656edac23d0c24d0a655557cf47f7641dd83819d49d1fd58f809dde2a061d4158dbc2486a15913 else 0xe755d2073e2222a1c8de8950ab2023cdc84eb8ace4048f4b508d56684116790e7845f2d1cc3e47f47b90b64ebd1010f27088470106047aa07d89222accc493078ffa383825e1e18ffd1eb14a63b18ec5185922a312832518907952cc5ed44afcca22c9e0354bfd6ed732d6e53ae0d31)))) else (if page < 20 then (if page < 16 then (if page < 14 then 0x6b2dddc6d4dffc22947473aeca1f73556fb897967077a8d8a81d12b11188096098db4469f41080be48397b8a1865000bc755a8e152874d28301083a3a20f1e50b077b22ae11053ed43f4044220078028136384832c5044e4d0d06d879cf2124756975538217228417164e4406104154a else (if page < 15 then 0x514f0c7d095065545c9728f525c4e2ca630c3cfff5ccd6df7a280ee02f048267192aa39191ae058039c21b4d5240087fc0865bda4675da368e404668420227b017de65157df83599465f708555f8577469719c47dba17d481d959134421a40b195423054181365ecd40dc24e3c3d623 else 0x39ad4465be0e6881398348198212132800b5cbd8074979afd701578b8da562a07ad69a75c006b12e91eb40400e6389446f38a47101eec652140428a089826c18797804e9d2ea4b697a523d46530bec5040eb4d4809882402cadc6030d08b680cc3296198d5b08507ae1ef06550bf5add)) else (if page < 18 then (if page < 17 then 0x7185b036c25c9278e1dc90081c8782018ae6145eef88ba0445c1e22f88e626581f1eea890a2932d65ddd73452778dd6027422202681259198095bea299c3df7db2038357471d4de9b9d5035c17772c45d6aedbcd76e1e3a463900b61a47c4494d796669481c25855d70d55bb92c0d00c else 0x1e00abc12d460b1039e3c256cd8d125044f07d58db092e18a54e4af43acd87364ac35b65d88cb79d8d970b80b797c8a0fe10b581762f0b99181c66607250345e2892c01e008c592ce5861b58798aedbd460f5c1e6f19dbd85bdd73756616c7551aa454c5867813c5616221eae162e21d) else (if page < 19 then 0x78fdb5b3c21a5b248004523c49681fecab88130e633924e4a6785c84683822339c4a23808e0d548b1d957bb82d761d43db00aca330798dfc87f0d4d260ce6d0b2a1fd0a020504e644b1594dbd277fd7045e91082407197769255207e68936780185050f420559c4508361c8645755711 else 0x121d31c73a494e2b49bbe613da16700cd3660114f520f4e9c0354d985c3dc3400a44a0776900e629d2a22ee8e1170ed20d5c840bf4881810488616d709541b2cb186c7b04ad161e18a5362cb0b041cc19231452b0c8c19111e449b3654a2f717d38346e4914832dbf85fe999e726d8ad))) else (if page < 23 then (if page < 21 then 0x4af460570b4a385d24a3c7abcd8c6fa5bb36685660759de3284e877f8cfce0f839cc0502ac43a766c0692cb981e386990e14480ac7a74d73489071b75a83fd4e860da83a0e38308cc5780906d81255d64610900934484cc85cc6d97aae02f622439f002824705d02d40d3cdc51154893 else (if page < 22 then 0x1014a651cf038f6d488b500e803f0109d4660bc2e229982502ba479760e06b413c840f1dd16e883257ab29b8d55077532218fa0ca1a0069170f17a7477c7af09fa0cd30e9ed775c4eca756120670bdd6c8350e48746460c40f068b834587a7908e101ae86b33745f6f19106b70d98ab4 else 0x6671dd32a287441df455e061979802bc1fb1df1b9e6dad82d5045af279758a9642965a12a4890848a14a1fe53a27e208a419d1e5a1c8dd38831985c74e5d3f75a1e131059d184a8c9a279983da77f80e878c0aaf40107e401893a346897bb09d49505ea804e2964acf5e315784b58649)) else (if page < 25 then (if page < 24 then 0x2ffd6f317e97525bc8d7288ae18f863a19055113942820ead3aa163358e56e35909744591d6dd5c8d63d5c2ca0d22188845b6536f4da929d5cc06fa39b043b137454c2bb048935147b71fb02380b4822d0a9441d0ad871c38a97656dc08037895d9362751e41cec82580b47e91ba409a else 0x700075b10e42e11af8232186d0293ff17670341e4701800a308b0db41af1808303d8456fed9081bd84a1396474285b91e32470adb46b57c22e3d7ac228810c035cd546721e9a03392fe37604b662a848b0ffc42c770c21610ac0a06254811112898960d618d151d31516ace3623c896f) else (if page < 26 then 0x39597ad3948e553989e5b784900d7815ee96e89a43758e04061293ce17fc33c61d1c2c4b89eb07af992c5e1c32a5e2044c20c4727706d8846f3859001984458109bc029b073460d943b5fdcc991fb87ed6fb5ab31ddc0917380a3f2e417fc600d8446184d8820e1c226e91ecb8630a2a else 0x8de068136bdb981df8f1d30fd7636be047d14997641030c6e705a04823e48272ab8435864603e5ea1c046175da6)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x615a3688da23688da236839947a91e204971efa3688da15530f863688da1036393dd708da13413a063681ce4e668da02718da23683512368129e3688da105e5c780005c7ce8240dce4e0714826195470e5c957241c3cd4c00fc4991a9cdb309fd3195c9d721315c4532a616535ca1788 else (if page < 2 then 0x8da23688da23688da2368748a3680a2cc7f8da23688da23688da23688da23688da163b03aa3688da23683162368729e36810f101f8da1bce8da23688da172240757871f3901e663902d1d6842c1aa57231e3a3687c7a3688da17bb036171b8da23682c0ce500dc2368371c6a88da021d else 0x8da23688da23688da23680b80dc903523682a647d541623688da0a958da202c8da0d488da23688da236802663688da23688da23681f50acf39363688da017b8da23688da23688da23688da078f8da15928da2368034406b2b2e3688da23688da23681c4c7568da23688da23688da2368)) else (if page < 4 then 0x8da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23686f7a3688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da2368111e368 else (if page < 5 then 0x8da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da236829a636818ca3688da23688da23688da23688da2368 else 0x8da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da2368))) else (if page < 9 then (if page < 7 then 0x8da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da2368 else (if page < 8 then 0x8da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da2368 else 0x8da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da2368)) else (if page < 11 then (if page < 10 then 0x8da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da2368 else 0x8da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da2368) else (if page < 12 then 0x8da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da2368 else 0x8da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da2368)))) else (if page < 20 then (if page < 16 then (if page < 14 then 0x8da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da2368 else (if page < 15 then 0x8da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da2368 else 0x8da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da2368)) else (if page < 18 then (if page < 17 then 0x8da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da2368 else 0x8da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da2368) else (if page < 19 then 0x8da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da2368 else 0x8da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da2368))) else (if page < 23 then (if page < 21 then 0x8da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da2368 else (if page < 22 then 0x8da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da2368 else 0x8da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da2368)) else (if page < 25 then (if page < 24 then 0x8da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da2368 else 0x8da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da2368) else (if page < 26 then 0x8da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da2368 else 0x8da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da23688da2368)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then (0x3880c40520119784a65e11f9784765e119978447780bc05600ffc05e02b013fe03101780aff01d80bc057ac05e02b005eb01d80bc057d80bc05600b94847e5211d94846652111e206901880a7480c4052027c4052027004e9014809c04b9c05e029013de029013801e100f80740231f08ec7c2331f088c742331d088db01d807c0376c03e01b005f601f00d802ed807403600bec03a01b005f601f00e806fe01d00d802e32111b202100c8026c808403201784032017004d701b807c02fb807c02e007dc032017003ee01f00c805fe01900b801e780bc03e00f9e02f007801e780bc01e00b9e02f008803e7807c02200fbc03e011007cf008803c00f3c02200f005de011007802e8813402200d9a01d0088037a01100680166807401a00bc4052011004c9014806401324052011004d20190088026900c802400b48044012007,0x9fe09d009ba09a4098e097809620934090708da08ad087f08510824080e07f807e207cc079e07700743071506e706ba068d06770661064b0635061f05f105c305960568053b050e04e204cc049e04700443041503e803bb038e03620334030602d802aa027c024f022101f301c60198016a013e011000e300b50087005a002d0000) else (if page < 2 then (0x17c0b604f00fe102f813c03ff40ba04d00efd02e815403bf40c205d00ee102e813403bf40c205d026dd02d813403b840ba05b00ef902c8124033840b204900cf10288124023c40a204d008e102881340234409a049008f1028813c023840a204f008f1028813c093c40a204f026e1028813c09b4f097d3c2234e03701780a004f025011801d9e06f027803f3c0be04f007e781bc0be04fcf027811c01f7c0a204f023ed026811401b7409a045006ed02e813408bac09e04b005eb02d813c0973c09a04b005eb0278134097a40b2049022cf024811c00f9c09e049023ff01f80bc03ffc07e03700fff01f80dc05ff80dc05e01ffe03f01d807ff80fc07602ffc07602f00fff01f80ec06ff80ec06e02f9d84be761299d847e761119d02e80f403e01e00ec06401a9d02e80f403c01d80c805401abb03d80ec0377603b015806e6e12f9b84a66e11f9b84666c07601f00e006e032013005a6c0b601f00e006e032013005a6c0b603b00f8070037019005adc0ee03700bdb80dc04e017,0xbd90bab0b7d0b4f0b210af30ac50a970a690a3b0a0d09df09b109830955092708f908cb089d086f0841082b081507b107820753072406f506c70699066b063d060f05e105b305850557052904fb04cd049f04710444041603e803bb038d0360034a0334031e030802a40240021101e201cc01b601a0018a012600c2005e002f0000) else (0x17f08fdfc23b7f08cdfc2230207f03d81defa171be8586fa12fbe84a6fa11fbe8476fa111fa07b0368177d81ac0b603bfe07b03580eff81f40f603bbc85c6f2137bc84bef2129bc847ef211dbc8447f81dc0ae037fe07703380dfc81dc0ae037f207703380dff81e40ee037b88586e214fb88526e213bb884dee212fb884a6e211fb88476e2119b88446040e206d034c081fc0e206ffe06f02780bf881bc09e02ffe071037813f881bc0ce04ffe071037819f881bc0d604f8103e81c40dbf40e206d026fd03681ac09bc40da06b026c081e40e2069f206902480a7881a4092029f207103480a7881a40ce029b084bec2129b0847ec211db08466c2111fe05f027807ef815c09e01f,0x83d0827081107fb07e507b607a0078a0774075e07480732071c06ee06c006920664064e06380622060c05f605e005ca059c056e0540051204e404ce04b804a2048c04760460044a0434041e040803f203c3039403660338030a02dc02ae02800251022301f501c70198016a013c010e00e000ca00b4009e00880072005c002e0000))) else (if page < 4 then (0xeb05d82b4157d60af05682aebc15a0ab045dd82bc15a0abbf05b82bc14fce0af053821f9c16e0af053db82bc14e087e10508264123c20a104e82478414209d04cd08274132091e1050827c123c20a104f82668413e099048f0828413e09da104f82741234209f04e82677c14209f047d0827c12e08fdf050827c1374209f04e826f6c17609f04ddd827c13608bdb04f82741377609f04e826f64132097044d0827c132097d705b825c10fae0b704f825edc13e097043eb82dc132097b704c825c10f6e09f04c825f3c15e09f047e782bc11e08bcf057824411f620ad04882373415a09d046e682b411a085ad04e823410b9a0ad0488236b413a091046d6824411a085ad04e82341175a091046822e84132091044e48264122089c9048822410b92091044821e040f2071030c081f40e20618103e81e40e30207f0388186040fe079038c081fc0fa071bf85e6fe171bf8586fe14fbf84eefe137bf84befe129,0xaf80ac90a9a0a6b0a3c0a0d09de09af09800951092208f308c4089508660837080807d907aa077b074c071d06ee06bf069006610632060305d405a505760547051804e904ba048b045c042d03fe03cf03a003710342031302e402b502860257022801f901ca019b016c013d010e00df00b0009a0084006e00580042002c00160000) else (if page < 5 then (0x3f41da0eb056ff837c19e09fff06f835c13ffe0df06d827ffc1c20df04ff0837c19e09fff070837c19ffa0dd0668277f41c20dd04ef0837419a09dfd070837419bfa0e106e8357841ba0d5066fe83841ba0dbe106e836c19bf20d90648267841b20c904cfc83841b20c9e10688324123c20d10668247841a20cf048f0834419e0c9ee06f034019e0ca063023bb81bc0d0067832818c04eee06f034019e0ca047013b3c1960c7027e8833c19604fed06e833418b9a0cb0628237b419a0cb062f5833c19608bdb067832c117d60db067832f3c19a0cb045f5833c19a0cbdb0678334197d20c90628227641920c5044f3833c18e087e706b833c18f9e0c9063821f9c19e0c9063e6832418a085ff05f82bc13ffe0bf05b827ffc17e0b7057df82dc15e09fff05f82ec13ffe0bf05d82befc1760af04fff82fc1760b7bf05d82dc13f7c0bc05d82c815409a01d7d82ec13603bfb05d82ac077fe0f705f82dfd817c0b805b82c814c096be05c02dc1640a604b00dadc14e09701bfb82e416e037b905b829c06f620af0568246c415e0a7047d882bc15a0ab,0xcaa0c7b0c4c0c1d0bee0bbf0b900b610b320b030ad40aa50a760a470a1809e909ba098b095c092d08fe08cf08a0084a07f4079e076f0740071106e206b306840655062605f705c80599056a053b050c04dd04ae047f0450042103f203c3039403650336030702d802a90253022401f501c60170011a00eb00bc008d005e002f0000) else (0x1da8eafd00e5bb08d5fc506271408901040ff81fff40fbf607bf903cfb81dfd40ebda06deb035f481a79c0cfc2061df02fee81776c0b7b2059d502ae881472c09792049bf01fd880c6bc05f5a02dab015d3809e9404b420219f00fce80766c037320199700bca8056440231e00f8d006c5802e240130a0058083f41f20e18083fc1f20e18083fc1fa0e18083fc1fa0f98083fc1f60f7fd07a83b41bb0107e83d41dbfe0fb06d82effc1f60eb05dfe83ec1b60bbff07e83ec177fe0fd07d836ffc1fa0fb075c041f20f506cff83dc1ce0b7f907b835c16ff20f707382dffc1f20f705bfe83b419a0ad,0x7410729071106f906e306cd06b706a2068d06780663064e06390624060f05fa05e505d005bb05a60591057c05670552053d0528051304fe04e904d404bf04aa04950480046b04560441042c0417040203ed03d803c303ae039903840354032402f402c4029402650235020601d701a80179014a011b00eb00bc008d005e002f0000)))) else (if page < 9 then (if page < 7 then (0x1660a5bb05b82ceb414a0859d04a82166412a0859d04c82572c15608ba704b821e9c11e08797047821f1c112087a7044821e5c1120878f044821e2c10f16085f207502af903a8197e81e40ebec0e7dc0e7ec0d602bda06b015fb03681afb819c04fac047ec0b601bf605d02df702b805ec815c02fdc0b2057b2057023f502e8156e81640abf407a01df407601df2039014f202900cf2037014f500af5012ca015f402be8097d019f6037019d2025002d60239c0472808ea807402b54032015c805400bd00c80573009ec0277009d40272c03600b9600d005d600d005c7013801ec00f6005,0x721070c06ea06c806a6068406620640061e05fc05da05b8059605740552053d0528050704e604c504b1049d047c045b043a0419040503e403c303a203810360033f031e02fd02dc02bc029b027b025b024702330220020d01fa01e701c701a701940181016e014d012c010d00ee00db00c900b700a5008400630043002200110000) else (if page < 8 then (0x6d835783500a9ac0d0e0cc02675639683a80d5d00e2e0ea0355540450210014004d1065d0640123b483f01f007c03c76b07c01e3880bae200eb880b6e200dbb583f80fddac1f807ce046dbd60689d5c687d1065fd0c65dc685f9bf05d1b4c57faa80860420018009dc0bb05802bc14c08e94019409203801480980110006102f01600a003e010007c03400e9d01e807c03c01d80a80359c09e048023c1140868f013c07c02000f806802d6004001840b804f026808003f7004001c40d806102780c005fc50668326e008003881a009e04901800bee008003881a00c204f01800bee007903881b80d006102800c2c008003081780b80500105c010007103701b009e04d01871409a049fd07a8357e41ea0d5fd07c83d7bc1ce0c7e9073829fbc1d20e7df06d826fdc1be0d7d906b825fd41aa0c5f506e8357d41b20d5db06afe82f415b7a0ad04ede82ec15bf20b904cfc82e416f720b704cfa02f01700b20520253d414b4a095f505cdc8297d416766095,0xb870b550b230af10abf0a800a4e0a0f09ea09d409be09a80992096d094809300918090008e808d008b808a008880849080007a9072c06d5068c063505d1056d054a04e60482041e03c703630340031e02fc02da02b80296027402520230020e01ec01ca01a801930171014f012d010b00e900c7007e00690054003f002a00150000) else (0xfd07d03d01d80dc05e4001fe0fa07b03b817df00d906b0350190098e006c83581a80c804c4a00d003001480980117804001e40ec06802c7e03801ba0da06a0332000e106e03601a00a0e806c03401920c60446c02e013209604a0223841bc0dc06c03401410007083781b00d005070030014209e04e0242000ff07d03d81bc0bede050027c1340960477c03c01d20e406402a2a01300900448218109f80f007683a81c80ccec05e02c015a0a40467602f015a0aa0520232000fd07d03b01b955003e0110078012000fa07a02a80ec04001f00ef2035019006e0290138048014004e282dc06fb00b8050026412c094e202cfd41b80a004e82332015009804482181093a05d01e807c03b015006b6c1abc1ac0d4e806ed03501980c9ac09e04c025c10ddc0be05782a814c08ecc04e024011a08a0424001c20de06482641235500140060024700c205501d807c03bb80bc050027413408caa8085005001af01600ad0550290119720b005682a813a091fd06a82f01700b20520266e008003881b80d604d0180047ab1c0c0e206f032013eb807c03001740b405402671026c11e02b80e004c02000f806b761abfd01b807c03c01d80c005e02a013006b801a00c005802781380910470230041c00df06d035819c09eea06d033019608aae81c80d4066032008ab207202d01580a80129481d007803801900900291903a00f00700320120053811bb41c0060db46af06b03500ac054db06c306b015b581a1c19c04ee58717073019b961c0c1c8064e2c6ed0720193811b641b405a,0x11c8117f113510ec10a31059100f0fc60f7c0f330eea0ea10e570e0e0dc40d7b0d320ce90ca00c570c0e0bd10b920b2f0ac00a9d0a540a3e0a0209b90962093008f108b5086c082307d907a7075d071406e20699065005fa0596054a04f30482046a03ee0371032802ec02a20258020101aa0178012c00fa00c80096006400320000))) else (if page < 11 then (if page < 10 then (0x9701b807c0300178098017f20e706c034019e0c904467832414c096047022010ffe0cf05f027c1340960475200d0058028012408c008bc02000f207603a01600715803c01640ac0540240062f808003e81e80e806c01e4b80dc03e01800bc04c00eb002000c205c02c01400412803400e005202601200225006801c00c00520240044a00700300148098048008bc01e40ec07403401600717804001e40ec07403400e220050010004401c00c0044400a00300088038018008bf02000fe076037017807d7e04001fc0f406e02f00fa3c05e010007c0340160074780bc03e010007c02c00e8f017807c02000f806801d2e03700c005e02a013003ae007103701b00d00500185c010007103701b00d0050b802000e206e03601a00617004001c40dc06802800c2e008003881b80d805001847807c02000f806802c00e9701b807c03001780a801d1002800c0040011007002220030010004401c00c0044400a0030010004401c00c8c016007002000c80500111801c008003201600a00223803c01000740340140064700b803c01000740340148e017007802000e80500191002800c00400110060022000fd07a03ac1760ad8003e41ec0f406482e2000fd07a03b01b80bbe105f027c1340960476002fc1740b6057027bf81800bf05d02d813dec0de06c035c18c0968003841bc0dc068028230058010006402c008e006002841380980484041f80f80780380181b80bc050027412808cbc05002741340940464041fc0fc07c03c0181c00c00508278130090e0060028413c09c04c62029012808c0440217c01800b105702a0121d80dc068033418808ce8068032418c0c40447603701a00cd0650232000f907b03d01d00b88003e41ec0f406c02e3e41ec0f40740360171fe0fa07b03b81bc0be,0x1468141113bb1365130f12b81261120a11b3115c110510ae105710000fa90f520efb0ea40e4d0df60d9f0d480cf10c9a0c430bec0b950b3e0ae70a900a3909e2098b093408dd0886082f07d80781072a06e00696064c060305ba0571052804de0494044b040103b8036f032502dc0293024a020101b8016f012600dc009200490000) else (0x756381955025c06e03200f806002f014803800955009e0110078012000c205e028013407802000e8050019da8d5e06a0330192000c205e02c014007002000c80580292803b819c09203001480475783800c005a02b015220050018008002200e002f02357804e2005002780c0052020008801fb51c0fe41ce0b705902bc12c0368f017809e03e010007c02c0119401a00920300148098023c08d5e07f02f815009f1e02d813c07c03b010007c01dc08d5e06102f815009f1002780c00400110060023fc1fa0f906c02df811abc0f205a02c8067f41c20de06c03401411c01e008003a01a00a00440177e0150028db60e003063405b00db1a02b805db641c00da030016b8803001780a404001f00c802f811abc0b405602a70236183540b4056e046af06b81680a9f80f007503901780b005682a81497803c81d80e807102c00de3803c01000740340190064b80fe06b01f00c005e02a0074001fa0e106f036019e0cdafc0d806282e014009904a002f8417809d04d025011928038819c06e03001480923807d02a80ec04001f00eff83f41f20f607702f8177280388194070030014809a3005801b808003e0190045f010007d03c81b00d603b8e013407802000e80680297102500a803400e006002e5e07a03701b00d604a01546408c02600b00380100078f811804c016007002000f7e03f81f40e204f01d807fe41c20de06e03401417804001e40e606801c7101fe0fa07c83b81bdbe09e04e026c115d40ba05702ac115b409e04e026c115f80f807a83901a91e02f00f806e02000f80680331e03f813c07c02000f80680236004001c40c205e026808003b6004001840bc04f02480800331802480e004001900b0052c008003081700ae05001046006e02000c8050022007,0x1437139d135e12e112a2122511ce1182112b110610a2108a10340fd00f790f2d0ec90e7d0e260dea0d9e0d550cf10ccc0ca70c820c5d0c1e0bba0b7b0b3c0afd0a8d0a3609df097b092408be0875081e07c70771071a06c3066c061505be0567051004b90462041903cf03850349030d02d10295023101cd0169010500ae00570000)) else (if page < 12 then (0x10007103701a009a03e01800bc04c00e8003881b80d805001f00c005e0260074001f40f407103280f0070030014809bc81b80ce03e01b80c806002f015005bd00f807803b01800bc05402600d003a000fe07103381780a003e01800bc01d2808c02dc0d003701800a40400190045e025008003c81d80d00300148022f012805b82000f206501b80c00530007f03881ac0bc05001f00c00574007803001000740340110070016fc08003f81d80dc06b01f00ee5c03e01d80c005e026008802efc07f03c81c40dc05e01f00de3c05e01f00ec04001f00e803a000fa07402d80ec04001d00a4b80e206b01f00ec06002f0074b80dc03701800bc05201f00744009e04901800a40400110074400a002000e804401c00b0044780bc03b010007c02c00ebc02000fa07903380dc0532801c00c00520260088017601900b805402801320940480213701780a004e8264119b80a003e01800bc04c02000880380117003881b80d80680278124061fe0fd07c83d81920b8e203e4123c08d5e1c40bf02000fe06e02f015007dd00dda07f037819005ff20de06b833c1920b704b5f810007f038819c0bc03e01bf6a35781ec0cc06402b0150077fa0f907403841920b89701c40d603e01d80c005e0269701c40dc03e01b80bc05200eaa802900c80280137c04001f40f406102a80f2000c205e02b814006e02000c8052800e006002000c80580280110070023b51d00d5e17c04001f40e206a0330170079c08d0e0ce03f817c0a9760af056829012208cc680ae05400dc04fc403f815c04c02000c805001155005201100500275783800fe05f02a013f341780b005682a81497004001fc0e206c02780c00239a0c9056826410bc407c835c17c0a604cfc839c19e0c905b82bf58197438a04c0245c010007d03881b809a030008ec032417009904b02165003801800a4046008e106782ec15e09f04ed54026804401a006bf02000fe07d037016c09e03ee7c6ed8c00e00400190098022ec15a0a004e8250117760ad050027c13a085,0x1719169c161f15a2152614aa142d13af133e12cd125d11ee118a112610c2105e0ffb0f970f330ecf0e6b0e140dbd0d660cf60cad0c310bcd0b840b610ae10a950a3f09db0975092c08c80864082507ce075e06e20655060905c00581051d04de0492044903e503a9035f031602d70273022a01e00197015800f400dc009200490000) else (0x11c02e008003a01a0066b032e87140ab1802c00e004001900a001e000fd07d03b01c20cd8c01e40aa037010007c0336e08003c819407803701900c0052014d6065d0e28357401600a004902300c005202000cd5402780bc01e004bf82000e206e030817809a0450180083a01c08d5e17e04001fc0dc06402f015007c03be046af0b002000fa061028013c040019ed46af0b802000fa0710370140060029c680b605702a004fd00d5e17e04001fc0fa06e03201780a803ed5e0fe03881bc0c804f8003fc1f20e706c0324171d58e060e607201980c91104001e40ec05501e00e003a01a0066e02f00f806002f013008003e0160077a03701b00d605e02e016c09402a00d7102f811c04001f40c20250100077b51abc2e008003e81c409e04901876a35785c010007f0388134052011aa812801c00c005202601200440150007903b01d00d00300148098049780b003e01b80a403e019008803a000f207603701a00ce058023009af016007c02000f806402c00e00444009e04901800a404001f008d5409400c005202600c802800d2e037013c07c03701780a402355023005801b808003200a00471010007903a019c07c02900b4001e40e204901800a4040019be047010007d02d80ec04001d8003e81b00aa03b010007c03b7607f03c81c407603701780a7e81c40dc068030817809a02097816006002901300800320089401c409203801480900237004001c40ce05001780a65007102480dc05e029008f803200e006a03301900912803400dc06002f01480925004901b80c005e0290124700fa04d0100074028011b801f40e206e03401400611f04001f40b603b01000763804d01d808003a019005c780c204f01f007c02c0118003881b809202901300463c07f02780bc04001f00d7c835c19e0c905b827fe41ae0bb05b827c06d7c04001f40f405500ec700fa0550100074035fe0eb06783341760adbc01fc0fa07902480df9f83f81e007e0387c835414009904b73f07e03c00f8070e06023bf04781760b704001fc0e204f01d80dc04001f,0x1779172f16fd16a6165c16051588155614e714a8142a139013101290125111c41178112110d510570fdb0f5f0eee0e7b0e080d950d250cb60c460bd70b730b0d0aa90a4309df097c091808b5085207f0078c073506de0687063105da0583052c04d5047e042703d0037a032302da0291024701fd01b4016a012b00ef00b000980000))))) else (if page < 20 then (if page < 16 then (if page < 14 then (0x1b60bc050027412808ce203e815e0ad04d6f02dc14009f04d023bf41dc0ec07583281760aabe82dc10007903a01600780370190080032014d6065d2aa071422004f01800a40400118003881b80d005001c00c005202601247009a03b0100074034019e283d81700b7059029812dc0c1e0070e204001fe0fd06f035f8181c80d40660326582e813809be200fc03fc405f82bfd817c0b7053025806dabc23c0e006a015009e03e010007c02c00eba055408f02ec13a09b01f008002c0110027102f206801800a40400190047101bc09f04d025811dc407d02f817808f045f6a357955025c072032013c07c03b01800bc0093a05d00f807803b0190034017fc0f907a8300023c405f827f880ff05ff5638185f010007d03d01d00e206601e63406f033c17c09f04b00b8039d58d5e0f003f81bc0c804fd6065d0e2858010006102f016009e020ba009800c5d004f007ae80270039fc0fc07c8300023740b4e022bf0128054026012007903880c004dabc38817e07f03e01aa08003c01b80bc03eba009c04c00840230007d03c815c06e02000c8052000fd07c83d81b00b8b802000e206e03601a009e04dc680b605701fc07f7004001e40e206e02800c00537807c038010007c03201600a00380112e03700f806002f014807c00ff40e206e03401400600290130023811abc0be054027807e3c06102780f804001f00d003ac008003081780b805000cc7807c02000f804c01d7804001f40f206802b80e2f808003e81d00e206b01e00af58197438a0cc0644d816c07601f00ec0700370134d816c07601f00dc04c016d6065d0e2819758197438a071028813e20050018007402200e0044600b00490148080032014d6065d0e2801758197438a0858801c40a002900f806402200e8801c40a0029010006402200ed6065d0e281840a204f,0x14e11498145b141213bc132412a4122711d011791154110a10cb109c10791056100d0f800ef30e8f0e450dfb0d610cfd0cc10c9e0c7b0bfb0b950b3c0abc0a970a720a4d0a1109ec097908ec08ad084a0800079c075d06f9067d061905aa055e04fa04a304590402039e035f02fb02a40272022601cf01780146011400b0004c0000) else (if page < 15 then (0x600290130080032016002c001e40ec06501800a404dd80bb05802bc15a0a4be02000fa06b02d81375783f80c205f02a013f7019a0ad04e82681291c02e00ec03e01d00cf8030015c0a804800c7fc1b60bb055027c07518030812405201d00cc7007601d00c8044017c409701c40d602f014f3f07f03e00fc078e7e0f807801e00e10007083781b00d004ef5638195502fc11e072021010007f032015c09e03e010007c009d58e0655409701b80c803e01780a40220048f017806e02000f806801d800b704f027013209604a0240111ec0be05b829813e08701b76b0e203f81f8020e200fc05f7e0aa81c4048809400b0006102f01700a002000e80680196c05e01f00e006e026010007c0272e037013c07c02f015009803f7809402000f206701b80c00537004001c40d806803080c00234007c03701780a80520200088038011ac0cba1c506782c0140099048df810007f03c817809e037017fe83ec1f20d905d8267601700a004c825011a08aba009801b808802e00a002648244114089ee06783141760b705802bc15bc507c83ac1a80bb05b82b413f5e09f0478212b412208d04367827c11e0848003fc1c80d406782f816f9a0ad046821b3c12208f04257e2aa804b3c15e08f042450218109940bf05d82b413e08e046022fc01a00c005702a014009104702238a0f605f02e016e0b20537f83e81f20ee06f02fae008003881ac09e04d0187b82d81500a70434b80dc03e01780a805200e88014005e029010004401c008b802000e206e0360140053d20b6053829410d0006102f016c0a003b01000740297e04001fc0f406b02f013c07d2e033813c07c03001780a401ddc0e1068033c1940c6057827fa01bb40e206a03480a78808003c81a00b00290100064028008b882000f207603400c0052026d5e0e003501980c8060,0x14db1487143113e8139e1352130912bf1276122d11e31199114f111010d110870fb90f2c0ed50e650e0f0dd00dad0d610cf10c810c1d0bb90b550ad90a730a0f09c60970091708e80885082107f207c30794073d070e06df06ba068b066906060596053f04f6049f0463040c03a80351031502a5024101dd017a012e00b0004c0000) else (0x65e0e2030013c09c0480087880fe060027807fda8d5e0f003865e0600278130090010fa83c01de0ed07302b7880af056828013a0990427703a01ce0d706302dc15f4007c030010007c03401600880380116c07603700f807003701900c005e0260074e817405a02b015007c03c01d806802400a0030013b584001dc0e406f035017c07e03c7f839019e0af056827c122084e2833413e091018f602c015a0aa04666827c13a091c8054029c13008904276a3a09abf2e87141c006a03301825c06e02780f806002f014801f2e87141e0070035019bf41c20de068032413e099aa811e02f00ec06e02000f8038009c08d5e11104001b80c2054027813408a02000763405b02a00fe07903881b80bc05001f00c3ab1c0cd6065d0e285c010007102780c0053c08d5e55408f01840a8037017808003e004e046af0b002000f607703081780a0020dc05e01b80c005e029010007c03200ee0465d0e2858010007d03081780a0020e204b823c07701800bc04001f008c001e40e807103701600a0029008ca023003701800a404c01f00c8046000f6071035814007c030017803bb51abc25007103500e005e0290045002780dc06001f00c80500220088003c81a00c205e02800800320089404600600290130080032016008e802dc13a0990488238110084bf02000fe07102d813c07c03bbf02000fe07102b813c07c037bf02000fe07902d813c076037db068033413a09904882381093c09a03e01d807c03a01900b4dc06e030014809803e019008d001d80c003a019008803801755038812e04281b806002f0077d03881840bc04d0100074019c40bf047810007f02d808003fc408e81a00600290100064011c409e03e01780a80400110047f02780c005e02a010007c0359e0c9063831415e0ad048f1427406b01d80dc03e01d8e01f40c202000e8068029c507f83ac17c0bb05902b63c05e01d80bc03e019005ef033c1760b7050027c1092e038813c06e02f014807f8801f00e806402200e0044b80fe04f01b80bc052011b801e40e206c03080a4023c403b00bc05201f00c80478811e010007c03200e005f101fa0ec06e02b413608c,0x187f182617e917b7176b172216cb167515f9156f14ca145713f413b7137b134c130312de1292122e11e2118c1119107f0ff20f650ed80e580ddc0d5c0ceb0c7b0c0a0b9a0b270ab80a4809d70974091008ac084807e50783071f06bd065705f50591052d04cb0469041303bc0365030e02b70261020a01b3015c010500ae00570000))) else (if page < 18 then (if page < 17 then (0x1c405782b4123c407603981600ad0467603981b80cf0668324119f20da06a02dc14009904a7101c209f04efc83681b2099d5e07203501980c80220050018009be0d405c028013609904a7f83bc1c80afe406f034019e0ca06302bc109a80cf05f028013e09d04270837c1a809fe106f835019fda0e606682b7ab81cbfc1be0d4067ff83bc1c80cff907083681b3de0e406782bf7c1a80cf04fed03581a9d40e607271027406d03580f8035c407f83ac1780af04d7101fe0f906f02c415e09f04b710067da0e7fc407f839c1600af056f100e20310167101fa0cf05802bc15bc407f83f41ea0cf056dd82c015e0ad04e8217880ff06682c015e0ade106782c015a099048f02357955038816103080a403a019d6068707e82c015a0aa00e804401bdc0be05d82c015e0ad0537e83e81e80dc06682f015b3a03e816c07c03b015007e3c05b02780f807602000f8047b017c0bb05902b41540a404580eb880ff07203381780b005782a813c09d04871007bc407e83841780ad04e82478810007f83e41dc0998f00f807602000f807402c00ec005e027813a09a04c025012008ce20274132091da06c8324133ac0cd05d82b414009de806ed0e204b80f2077037019006002fd5e17007c02000e206e0278134060029ff06a033c16e0a004f82125c06e02780f806002f01500471a02b8150071018ef033c17c0b704f8268114084e283d817c0b7053027c10f97438a0f0028813c02374013c09801b805f81197438a05a02b5001f00c005e02a013008002200e006708324132096048de010007f03c815406e019d5e17007c02000e206e0368134060029,0x12a11271122711d1117b114b111c10a9105310240fc10f6b0f3c0f0d0ede0ec60e970e680e390e0a0ddb0db90d970d4d0d030c9f0c890c710c270bf70bad0b630b1a0ad00a870a1409a1094b08f5089e083a07ca073f072906d20688062405b405840555050c048c040c03b60352031302b00259020d01ce018f011300d700800000) else (0xe046ed2e80710042011bf00a804001e40920300100067581974ba01c508802b413a08d02780c004000ea004f01b80c005201f00c8050023ac0cba1c5088013c060029010006402200e8003f41b60bc05d828013bc40bc04a010007903880a402fabc1fc05f02a013c03fabc23c0e002a013c07c03b010007c03a00e8f017804001f009803ae8155400f9c09e048023c10b1801b808003e01900a0022e807101f20e10607c82e409d7e0388178094024010007903880a4033550047c407f83901780af055027c109e80d505e02e01640ad042df80e2044015e050010004401c00ccf0648298132096047021ee8047013c09c02680ec0400148003f41f40d505e0277811b0c1c005f027807eaa04a023003701800a404c02000c802ae8027813805b00dfe83e41c20de0680282000f907a035c18e0b880030817809a03000e804401dc80d4068833c18a0910427203841a80d106783141097403880e100f00723c03e017808003e013008f102f205801800a4040019008ca00d003701800a4022007d5e0f803881a80d2066014e402a01300970448213b583f81f00b604001b80bc03e01c00dc064016e806ed2aa04b80dc06401f00ec06002f0070012aa013c03e00f0027c03c01c00c004081fc0c17403880900308087b81a80d006782f814009f04272033c1760b0057827c109c407f83f41f3c4060027c132091d406782f814009f04c8213e41c20d606a033c13a091d405d82dc13a099048fe83e41c20d40678334133fe0fa07b03901a80cf05f7101c209f04ce002f816e0a004f8267fc1f20e4070835019e0bee2038413a099e406782c015e0ad053022fb81c80de06a034019e0c9047013b5019e0be05b828013e084fd076839815b74038801e00e00439019e0be05782a814c084e406782f815e0aa053027ee8071013a01e0087083741ac0cd,0x151c14d0146a13d0136112d4127d121911cd114010f610d11095103e0fff0fdd0f5d0f450ee10e8b0e180dc20d5c0d120cc60c460c070bbe0b740b110abb0a650a2609cf096b091408bb087207d8073e06ff06a9066a060705b10581054404ee0498044f03f903a30373032a02d402a4024e01de01880159011a00c4006e002f0000)) else (if page < 19 then (0x6b032e87141fc0fc07c03c01c20de060028013bc4070835014009f0476af09403c01c006a0330180070030014809b2815409f04e823811808bed61c409b03f81f003e013005abf00dc03e0170050012e807101c205500add00e203d817c0a604f005ee008003881b00ce06101800478808003c812405202000cf101fe0fd07082b7880e00600278122078010f082b413c09504880a4043fa0e10568278122029010f101fa0d8056828013c09c04c8223841b40b7050026412c094990488228113b80d003e01800bc05202600700238a0ad0488086aa071423c11805b015009e038014808003e01d00d80678a0ff07702ec1600af056ff83f01f40f007703801bc0c005f02dee007903881b80d80500187102000ff077037815a099e204001fe0e4067827efc1740250118054026007003701800980400110057101600af056827c109dacd606870e202c015e0ad010007402200daa8099048822400c004e201fc0f202f014807c03a019c681c4016009c00fabc2c00fe04001840b805002781140410007f83e41d00d7064f100c202100fdd00e20244038018ba01c407082400437e01500980480027841b40d9064cbc16c07601f00dc0600290130022000fd07d03d01cc0adba055509d02e80f403e01e00eee8047813c09802b813c07c022010003b579740aaa0e00306002f816e09f04c8247741ac0c504df6b07e03e0102071d0058027413209104702131a071012202e0165e010007f03c819406e029cf06482dc14c099047021f7417409c04d822b901c20d4067833415e0840277c03c01de0e907202a2fc046015009c04c0240070016ea066032c137a80cf063827c13a09b04263405b02780fe03fba009c04c013c070030010005802200c0046af2e815f8aaa06a03301929c06e02f016409e04a024811401d9781800b603f80fc03f1c02e00f004001d009eb032e87140e406a03301680add58d5e073,0x15d7153d14f31466141013aa135e131f12c61262120b11ce1177112110cb105a10040fd50f660f360e820e2b0dae0d570d000cb60c0f0bc50b380aec0a880a4909c9097f094f091008d10892086307f207a8074206c20683063a060b05cc0576053704e0048a044e03eb03a2033c030d02b7027801eb0192012100d5008b00250000) else (0xba011e04f026007c037010006801ddac2f00fe07c02000e806801bf101f40d406582f015409904bf6a3579974aa81c50a703800c804f017807c036017e046ed32e87142c00e0040013c040019e283841a80cf066032413e09c04c02478a0de06782ec16e0ad04f8268109fe0e406a034019e0c906282d813c09804882381139e0c505802b413e09d048f6a3579974ba01c507c038013c098040014009e03e010007e000e4070835019e0c504e8244109ac0cba1c506782c015a0910440133579974ba05550e285801c00c0040008003201297013c07c030017808eaa071417c0bb05b82b410801f00e806c00997438a0fe02f813c03f740aaa073e2038419e09f048e362aa04b815c09e037013c07c03b01800bc00c004e0465d2aa07142c20e006a01b80a805002780f805e02000f803b8a0be05e02ec16e0aa04d65d0e285c01c0080038818009e030014ff839019e0bb05802bc109fe0e406a034019e0cd06302ec16e08e04200dafc03b015e0a404880b0039974ba01c50b003e01c009e04c02000c20500278083901a80cf06282bc15a0a0048dc010007d03881b809e04d01876b07083781a00a003e01e3a01bb4c6812e05701b80c804f01f00ec0600120026b032e87142e00fc07c02000e206e02780c3fc1fa0e4070835019e0c50500244109dacd6065d0e285c01f80f804001c40dc04f0187f83f41c80e106a033c17ddc0d4068033c18a0be050027c12397438a17e07f03f01e00e404001c00dc04f01f4780bc04f01f00bc04001f00d7f835019e0bb050027c109c507f83c01c80e006002f81760b7057027f2e87142c00f007002000e004f01000679019e0b705802bc13e084ff072033c16e0b005782135783800be054027807f811abc0c205a02c8114033d00dda55409701b80c804f01f00ec06002f0026af08f03800a804f01f00ec05e02000f80763806d030813408a03c0100074029974ba01c5070018009e02f007c7007802b010007403200baa81c508e018409a03c0100074028006cba5d00e2847813805e01f008003e01900763405b02600bc03e01c00c805e029010007c01d97438a0e002f813c03f1e02780f8076037017808003e01d00cf2034019e0c505f02bc15a091eb06582ec1600af056826807597438a0f0037813c05f3605b00f8070037011805a000ff072035019e0bb05bff83f41c20cf04c8247e41dc0e406a034019e0c8062828013a0990488213681a80c9050026410fb80cd056828013a094e406f037419e0cd063031415e084,0x1ca01c2d1bc71b631abc1a3c19be194d18a918531792172116ae161415ca153d14f114cc148f13e8131a12c3124311ed115610fd10560ff30f8f0f360e8f0e020d850ceb0c950c250b8b0b270ad10a4609c60970091a08ce087507db074e06dd0677062005a005130479042d03af034c02e9029d024601ef01a6010200b900700000)))) else (if page < 23 then (if page < 21 then (0x1fe0d705f02dc16409901b46005202000c804c023c20c905802b413e0918c012406e01f00e8067b587101c20cf03f01f23804d01d807c03a019ff06782bc1540a604feaf070017c0a804f00ff083241600ad04c8247841920b804c82501239e0c905b82bc132087fc07c0300102071030f082dc15e09f04cfc838418009f04efe83e41c20d905ddd00e20384042011e2c6b032e8717e81e80e206102f01340410007f83e81dc0d406782df1a03841a80cf05b82bc13e09d00e57e08f017809e03e01d80dc04001f0088012aa04400a004d01800a40400110077b03781ae0cf06482dc13355023c05e01f00ac04e02000f803800997438a11e070013c07c02f010007c035a80cf05f02ec13e09d04b0213811ac0cba1c50b002000f20610278083f01f00e405e02e01640ad04e826810b740aa81c408c03fc19e09d01c00bc040011007d5408f0178076037010007c022004e006f835419c09ed6065d0e285c01f80f8078030010005f018007fb5197438a17007e03e01e008002780c23c05702780f806e02000f8047841800be05b827c133c08cba1c508e01e40a003c01c00c005202000e806402200ee8070235785f810007f03701900a804f01f00ef8a0ff07e83b81c20de05f02dff41f20e106f03601a00b7ed61c407081e0041c08d6065d0e285801fc0e0040013c04001f00eeb032e87142c008003c81c40c205e027808003bac0cba1c506782f81600af056f02358197438a160070020009e02000e8047811abc23c05402780f807602000f807401dac0cba1c507f038419e0ba05b02c015e0ad04f8267fc1c20d406782bc13e0990426af0b803e0100078038819009e04d01800a7579974ba05550e2833c17c099030007a5c07102780f806002f013003b58197438a10007f83f419e0bee046b032e87142c008003081780a002000e8047880ff07b83901780af050827f880ff07b833c19a0af056ff833c17c0af0550298109abcba05550e204d82380e103c8168078038010007c03a00cd5e1780b804a016e08003c81c80e206101c00dc060029008802800c004bf0128056829406e02f0088022e8155400b55023c11c01f00ec06e02000f807402200aba0555005eb0343974023c11c070033819809e04e00f807602f0105d00e2047813c09101f00800300160075d00e2047013c09102e0080030014,0x1aad1a571a0d19c4197a192e18e4189b184f180617bd1774172b16ef16b316771638160615b1155a14e7145a13e7139113111291122e11ae1131109710240fe80f4e0ece0e6a0e210d600cc60c620c0c0bcd0b330a990a3309a609190872080f07820702069e0638059e053a04e3048d03cc02e4027e025901cc01a700f300730000) else (if page < 22 then (0x3881a00a004f01b80a403e019008803b811abcaa81c408e04600c202900e8067811abc38811e030815009e01f008c001840bc05002680f003a0190067141fe0d006783341760b704c823a000fa06102f014004001d00d0052aa04a006e030014809002200a00255408c00a404001f00c8050014004cba5d00e2816803e01900b8028009ac0cba1c5070833c1980b704e826758197438a0e1067827c13a0990425540e204a0230030014808003200ae046af2aa071025e0610148074033e40ae03e01b80c804c01900a0022f012803c81c40c2030014809803300071036013c07c0300178098023dac3880fd05e02bc15a09d04c8212000fa074036013407601f00e80478a07d03701ac07603701800bc01da00b005001800a4040019008803b9f87101fc0fc06001e0040011e7e1c407e83c01c20af03f01c3fc1ce0e406a033c18e0bb05bef02b413e09d04d026411c084c205e02b814009a03700e8066000fe07602780c005e02600fcd816c03e01b80c8052019003ff83dc1c80bb05b82bc11c037aa81c409780c005201d00c8047fc1ce0e406d835019e0bb05bf102f207903080c0052019008c001840bc0500268074034011e406a033c18a0b00568280123fe0e106a02ec13e0910470213e81d00e206803081340780309701b80ce04f01f00bc052011fa071027812405e0290130023f41f20e106f03401760b7b002000c204f026807c03b0007f83b81c80d405b827f5819742000e1067827c1332803c81c406e02f01480935019e0bb057828013e099b801e40e206b0278134061c5070833c17c0bb04f8247841ae0cf06282ec13e099e284001fe0ee06f02ec16fc20ad04f02440f8029010f141fe0cf057827c13a0998c00dc05201f00c80500237804001f40f207603880a6c00800308178092019008c001fe0ee07203781760b7ee07202ec1600af04f8212000e106a033c1920a004ed800fa071030817809a020ba05540e2026003e01d008c700b804d01d807c03a011ed61c407f83f415a0310107141f20e705f02dc1640a68e017009a03b00e80640231e03f813c07601f00e8047701780a403e0190088032000f204901800a4040019,0x18be184217c2174f16df166e15fe158b151814a5143213bf134c12d9126a11f91189111610a610350fc60f600efa0e970e340dd20d6f0d0b0ca80c420bdf0b7b0b180ab50a5209f0098c092a08d4087d082607cd0776072006c90672061c05c5056f051804c1046a041303bc0366030f02b8025f020801af0158010100aa00560000) else (0xc905b828013a099043ea033c17c0af050027c135d00e046af0e205e010007d03c818407c02000f8066aa04400c204d01780a4040011cbc1c40600270042011ba01c4060027c030010aa801d008803400d9e0cd055027c13408c045821357974038811f07f03e010003e01800bc05201f00880138803e01800bc052026010007402200e0060022e8030017c0b704f8270042011e203fc1f20e4067830015e0ad04f0274121fe0ea07202f816e0af055023b8a0e406a02f813e09d04c8213a01c08d5e17e06a02000fe079032015009e03eec05e02bc15a0a40467101fe0db05782b413bc407f833c1600af0426d03501920b704c82175787102f817807e03e01e0070030f0232e955038a17f03701780a004f01f008003e00e8003c81840bc05001c008003201600a7f83f41f20e4067831417c0bbff07e83e41d80bbb803f41f20f4072038417608003f81c409e030008f3f35785f81fc0f004001c00c805402780f80770007c839c1b00a7d6065d0e285c023008003881ac0a004f01c00c004001900a7023581974aa81c504001840a004f0180080032011f4072033c17c0bb05c02dc1640af0568277811abc38816008f02000c2050027808003e011f4072033c17c0bb05b82c815e0ad04e8267fc1f00f607803b81c80e006f030017c0bb05bf2033c17c0bb05b82bc15a09d0427101fe0f9066832415e0ad04e8267880ee06783341920af04e8267880ff07e83901800af04f8267fc1fa0f9070830017e0ae04f0277581974aa81c5088013c06002000c804401dc507f03841800ae04f8274133fa0f907a039019a0be05d82dc13a09904200dae8071013a01e00c7101fa0cd0568276aa04400e204d01800bc0400190088036000fd07a036c17809baa811e02f013c076037010007c009ac0cba1c5070833c17c09f04edd02aa071025011c08c027007803801800ac05202000ce3409b04b82500b605702a00dc04501f00e0060029e060e404001fc0e407103201780a004f01f00bc023c08d5e55408f015009e03e010007c03200e0027403811abc2fc0f004001fc0c805402780f8077c0c38817e0bc04b81fc08003c81c407c038017f141fe0e406a034019e0bb05b82b413a08e0425d008c03781a80be050027c11c08401c0080011c08cba5540e285380dc050027807c036017d4067831c16c0a004f827413008e0425d02aa046013809801b80a404000a0027023578580100061028013c04001d00cf0232e87142c0080030814009e02000cf2035019e0cc062828012208c0450212000e4070835019e0c504e826410804fe0617e04001fc0dc06402f00f8076037e205e02780f806e029010007c032011,0x1e4c1e031dad1d061ca01c541c081bc91b661ab21a1a19b4192918c6186217c8177f173516eb16a2162f1588150b14a8146c13c7132d12f0122f118810fe10640fda0f430ed30e620dfe0d9a0d2a0c9d0c390ba20b630b260aa60a5c09e9098308cf0828078106e7064d05b3051b048103f4037702f7027701f7017a00fc007c0000))) else (if page < 25 then (if page < 24 then (0xcbc1c40600270039d041e00c003865e06002400215541f80c003e55507803000e1c00cd05f02e0138060017807f8a0cec6e0c0cbc63506065c06071409d9781800ba01d7c83641920c00300063c0180070011f003000c0023f007003000e0060e006001cc0c1f80f006001f00e1f80e006001f00c1fc0fc06001f80f9fc0e006001f80c1f00f006001e00e1f80f806001f00f1f00e006001e00c1f00c003c01cfc01800980380063e0180078009f803000e0013f006001cc0e1fc0c005d01f8075e00c005d01c0075e00c005b01c006dfc0f806001f80f1c08cba57e0e281b80bc04f01f00c005e029010007c023ac0cbc1c508003841bc0c004f0240043c08cba5540e282000f206e030813c060029010004401df40dc06b027813407c03b01780a401d7403880c000f0060021c409b01e40ae03e01300678807a03700f805e02a014806801dc08d5e1c40bf047810007f02a008003fc407f03e01c20c0057027813209004001e0060029008dd02aa071025e0e104e80f8070030008f0235798d0aa81c40bc03f815c09c04c02000f202f014808003a0110045d02aa071025209c04c00a404001d00d0044015c08d5e5540e2015805e02a014808003a0190088022aa07100a003001780a404c02000e804401c009aa805001f00dc06002f01500a404c02000e804401da20cba5f806a82dc15009f0480044013c08aa81c508f03b81c80c005802bc0bc037010007c023c08d601c50b003f01f00c004001840bc0500107101fc0e40700300101dc0e405f02ec16e0b0057823b880fc06002bc0f8031008f101600af056827c13bc407e83d01c80cf05c02bc15a099e203f41c80cf05782b4109c407e83e41c00c005702b413e09d04001b80c005002780f8061c08d5e1c408882000c2050027807c023e00c806001840a2011e203f41c80cf06682bc15bac019c0c0054027813009003080f806e030008eb00e20330180098038818406002e0160074023740aa81c4028013c07003000e8064022004,0x16e016a1166f163d160b15d91576156015481523150b14f514c3147a144b141c13e013b11375133912fd12c112851249120d11de11a211731144111510d9109d106110250f710ef10e3d0dc10d750d1e0cad0c2d0b7b0afb0a13097908d2083807910711065d05c30579051604bf0475040403ad02e10261021801c10127008d0000) else (0x3841ae0d405f02dc13e09a048dd004f027012007d02781340760300100046200c004e013c09a030014808002200eaa81c408880c005202000c802aaa04400c204f01800a404001d008f1023008003c81840600290100064022008aa81c409701d005e02a0148050023c403f81f40f206e02480a6e8155038809e04e02600e804f01c00bc053fc0fc0700300120081cbc5540e2838418009c04881fc0dc05e01e00bc05202000f8064009c408003f41aa0a004edd02aa0710138098037017005e029010005001c004d5e5d02aa07101fc0f804e026006002f014808003a01100271005e01f00e8064022008ba05540e203f81f00c004f027013209001780a4041740aa81c404e026009e02f014808003a011e106f02ec16e09f0488212aa07102f207402f013c070029010007c03bc508003901c20d404f8264109ac0cba1c508003841bc099048f101e80ad04c8216aa071025e05e01800a404c02000f8046e8071023c09102f00bc04001f00765e0e20300122061010eb032e955038a06e01f00dc06002f01480800230007f83e41dc0e406a033c17d8d02c20b605702a00dc04501f00c2d810007f03b01b80bc03e01b809802dac0cba1c50b003f01c00800308178040019fe06002d813c03f017f141dc0e406f03501a00c805f02e016e0b205702a011c084ba00a10488078039c507f83b81c80e006a03401980be05d82dc1380990470212000fa07902480a404001900a7c035019e0c005b828013e08404001e00c805402780c005e004cba5540e284781c003e01b80bc04001f00e8012000fe07902780dc06002f013007f5807141c00d006002c013c0980488222000ff07b03b81bc0c005b02b813d974ba05540e282700dc05e01f00f005e029010007c03a019002634057027807e037e283f81f00e4070035018009e04c020007c037010702357974023c09e04e01580a804f01b808001dc507f03e01c80de06a034019a0be05c02dc1640af0425d01e80dc03e01d80c005e02a00d003b58197438a07d03c80c004001d00c804401da20cba1100708280132096028013c06002900e804401d0007e83841bc0dc06802662004f026808003a01100700222004f02480c005201d008803b811abcaa811103e81780a804f01f008003e01d0088013b81c80cf05b82c015e0aa0425d008e037817c0a104f826411c0610268046e803781a80cf05f028413e099042018409a030008803ae807141fe0af04f8070031a80c905b82b414009d04c8213b515541819783880c000e0060021bb41f00f006001dc0e006a03200df2f071018002e0160043880fe07e03e01800780107101e00e1060027c0e0015cbc57f0508088038018,0x1e761e131d861d081ca21c2f1ba41b311ada1a4d1a04192918df183817771720167915ec1596150914a5143f14021382130f12c3122911c5115210d510480fff0f400f010e420ddf0d140c7a0c0a0b8a0b190a4b0a0c096708cd081b079e0711065d060605a2053e048a0427039a02e6028d022a020501b9014600fa00a3004c0000)) else (if page < 26 then (0x2e80270120061010ef03501920ad050027c13a0990470212e80260120061010e5e0600270120061010dd00e282b413c061010ff83f419a0af0568277880ff07e838019e0c005782b413c09deac7030b802000fa071028013c060029e203fc1fa0e406782bc15a09e04e7101fe0f9072033c19209fe203fc1f20e4067830015c0ad050027c121f20c905b828013a0990457101fe0f907202b815a09f04cf101fe0fd072033c19a0ade203fc1c80ad05582641097c04001f40f207103580ef2f07141c80e106002c015a09f0084e817407a01f00ec05e01d005ff839019e0b005782b413e084e4070835019e0c505802b413e091c680bb05702a00fe07903880ec06fc4072033c15e0ad053027f880ff072037819e0af056827f880f906a82b410bc507f03e41c80e106002c415c09f04c82441120848e016c09a02000e8068017c507f03e01c80e106f03501800ad05002641220890426340b883fc1a80cf05702a013e09804201e40e2050018004401dfc0f907203841a80cf062830015a09e04c021002374038a0fe07203841a80c0056826410802100f8047901c20d4067831416009d048f141fe0f907203841a80a00427101fc0fd07203841aa09e04c82472f07101c20c004f026005802100865e2aa04782000ff072035019e0c002f013c07c02000f807401c004bf010007f83f01f20e4070835019e0c506002b413c0980420140060020008803a000fd07a038419a0ad8003f41f20e4070835019e0c506002bc15a0a104f0260123978afc5540e2847c1fe0fd07203841a80c005702b413c09104201c407003000e806781839010007f03901c40c805e028013c05e01f008f703901c20d4067831415a0a004e826410997838a0e4070830015a09103f80ff8a0fe07c03901c20d406002dc15a09d04c02441097c04001f40e80710268076e8155038817d070827407c0380180046e81550388179070827407c0380180047880fd07203841a80cf0568264123b60d006782ec15a0a004c824411c08cba00fd07c835013e06101080470013c090027803c009fe0f906f035c19e0c904b65e06002e816c04f00f807403374038a0e406a02c012201e00e7c83b81c80d4068033c18a09d04c8244109fe0fd07c83901c00d4067831415e09d0488213841a80cf05f027c132084e283fc1fa0f907403841a809e04265e07e83ac18007f01f807e020f90708300023c507f83e41c209d048f101fe0f9067830015e09f0487101fe0f807703901c00cf06002bc13fe20c0ba05540e200c005e029010007c03a019,0x1d061cc71c4a1c0b1bbf1b731b2a1aac1a2c19bb196418d91883181f17c81771171a16a7164315e0157014fd14a614421405136013091257118910e5103e0fdb0f770f060e930db80cb60c6c0bad0a9e09f7096d08fa085507fe077e06fe068d061005aa0561050b04a5043f03b5031e02c8025701fe01c101770113009500800000) else (0x1abcba05550e2058027411807002000f405002480f807803b01c00dc05402000f00700320120088028011c407f83e01c80e0067830015a09f03c01c406002900c80478810107f83901c00cf06002b415009804802000f207101800bc04c020e203fc1c80e006783001600ae056827c132090e2033c1800be056827c042011e203fc1c80e1067830015a0a804f824010007101800bc04dc407e030015009c04c024010007903880c004c02000ef101fe0e406002b815a0a80488203ac19a0bb05682901190007903881b807c03701800bc052026010806401dc407e03841800a4050027c12208c04281c409e02f014809801fc407f83901800ae05682a013c080e201c409e02f01480800320110077020e2038418008003e81e409203001780a404c02400ef083541760ad04e8247880ff07c03d41c80d406782b7880f806002b8150080038812404001f00c805b0015a09904281c40a20118003881840bc05002480c005202601000678814009203701780a40400110076b106076b07f83f41f20e406f035019e0c9056f142000fd07a03b81c80de06a032018c0ad0488238109c507203701a80ad04f8274123fe0fd07c83901b00d406282bc15a09d0427f83f41f20e406a033c180099,0xe510d010c420b5c0ac40a6009a108ef087e0835079106c5065405e3052f04e6048203ea0394030a029b02830203015100ed00630000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1690 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<9080 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank) i else 0x80000000000000000000000000000000000000000000000000000001000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000010000000004000000010000000000000100000000000000000000000104000000000102005980040152060500
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<9081 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<9081 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<9081 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<9081 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<9081 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<9081 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<9081 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<9081 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<9081 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<9081 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<9081 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<9081 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<9081 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<9081 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<9081 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<9081 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<9081 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<9081 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<9081 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<9081 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<9081 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<9081 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<9081 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<9081 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<9081 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<9081 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 26, refAt (1664+i.val)<9081 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1690) : refAt i<9081 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<9081, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1690) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<9081, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1690
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7650092c049402df075700b7c20a402df01cb00b7c1afc02df094503614049607d2012580a4804960562012581f580496058e012586858049607c2012581ee8049617da012581ed8049607be0125821080496197a012585508049612ce012581c780496107a01258536804960596012581fa804960efa012582e1831c200530d0b0014c0f84005303dd0014c2fbc005303d90014c0f5c005306c10014c005400530b990014c2394005303ef0014c0fb4005303e90014c1534005305530014c2fb4005308130014c04940053016f0014c00a404af0d13012bc0fd404af0257013ec1afc04fb0c81013ec303404fb03e7013ec335c1461025786858095e07c2025781ee8095e17de025781ec8095e07ae025784728095e07de025781ca8095e1906025780f68095e1a2e025785498095e1052049680b7c049402df0d0b00b7c0f8402df03dd00b7c2fbc02df081300b7c0f6402df03d700b7c1b0402df001500b7c2e6402df08e500b7c0fbc02df03ed00b7c0fa402df054d00b7c154c02df06c300b7c072c02df0c0500b7c044c02df063500b74072e197e0ca280b7c005402df03e700b7c15ac02df0b9900b7c342c02df03e100b7c0f7402df0bef00b7c0f6402df03d700b7c1b0c02df01ef00b7c0fb402df093b00b7c00ec02df025700b7c239402df055300b7c0fa402df033300b7c169c02df0c8300b7c2fb402df03db00b7c0f7c02df0bd900b7c125c02df009f00b7c315402df072b00b7c1c8402df02a900b7c11dc02df006300b7c019402df008f00b7c05bc0397053100e5c108c0397063902a3404961a16012581f08049607ba012585f78049610260125800a8049617320125812b804960562012581ec8049607ae012584728049607de012581ca8049607d2012582d3804960a9a012583aa804961056012582258049607da012581f580496058e012582a9804961906012585f68049607b6012581ef80496057e0125865e8049612ca012585508049612ce0125815b80496071e0125841e80496092e01258536804961276012580da8049607ea0125804f8049618aa012581c6804960e5601258160804960e4201258650804960c4a012584b08049603020125803e80496011e012580b780496056a012580e0804960396012582dc8049612ee0125842b8049608d201258238804960ad6012583ef8049605ba0125816d804961a32012582d6804960d6e0125809282efa013f050f004fc0e74013f039f0238400561a16001581f08005607ba001585f78005607d2001582d3800560a9a001583aa8005607da001581ec800560aa6001581eb800561906001585f68005607b6001581ef80056084200158366800561a3a001586928005617f6001583b880056091e0015800a8027e0812009f800f8027e013e027d85fb809f60dda027d847f809f6021a027d85f0809f601be027d8109809f6000a027d838a809f60e8e027d8033831e204270c830109c342c042703e10109c0f7404270bef0109c1534042706cd0109c2fdc04270bed0109c0f6c042703df0109c1084042703d90109c0f5c042706ed0109c23fc0427010d0109c2f84042700df0109c007c042702bd0109c1d54042703e90109c2f3404270b2d0109c339c042706bf0109c2e8c04270c770109c2e8404270b6d0109c054c042701690109c0b140427083905ac40436057a010d81f5804361a16010d81f08043607ba010d85f78043607b2010d81eb804361182010d851d8043610ee0c5e804fc342c013f03e1004fc0f74013f0bfb004fc2fbc013f054d004fc007c013f06cd004fc0fbc013f0395004fc1d54013f03d9004fc0f5c013f00e1004fc2b84013f0a1d004fc0b9c013f0075004fc04f4013f0073004fc346c013f04bf004fc1b0c013f02ad004fc1f94013f045b004fc0dec19c500738685801ce07c2007381ee801ce17de007382a6801ce17f6007380398027e01c2009f80958027e0d56009f83aa8027e07d6009f81ec8027e07ae009f85f68027e07b6009f81ef8027e0842009f85b58027e115a009f847f8027e17a2009f85ef8027e171a009f85ed8027e10c60cf08039c007c00e703eb0039c342c00e703e10039c0f7400e70bef0039c0f6400e703d70039c298400e70a3b0039c346c0d8500158641800561a4a00158247800560ee2001586858005607c2001581ee8005617f60015868e800560d9a001581798005607de001581ca8005617de001581f4800560b4e001582a6800560eaa001581f68005607b2001582a98005607ae001585f680056129e0015842f8005604fa0015869580056002a007385fb801ce00e6009f85f08027e1a5a009f83618027e126e009f804f8043617aa010d84538043619da010d828b8043607ea010d810980436052a010d8075804360a82010d831880436141a010d82f38043600c2063e804fc342c013f0c83004fc2fb4013f03db004fc0bb4013f0c75004fc1274013f0037004fc3394013f0b7901fe401ce190600738376801ce17da007381ed801ce07be007383fd801ce17ee0073815e801ce07d200738199801ce109a00738415801ce07da007381f5801ce1a16007381f0801ce07ba007385f7801ce07b2007381eb801ce084200738601801ce11ca00738460801ce147600738518801ce14ee0073833a801ce0d86007381ad801ce158e007382f0801ce18e6007382ac801ce00d20073845e801ce181204f4800ac1b34002b0d1d000ac342c002b03e1000ac0f74002b0d25000ac2fec002b0d2b000ac09f4002b085f000ac253c002b0c83000ac123c002b0771000ac0af4002b0bef000ac0f64002b0553000ac0fa4002b0333000ac169c002b054d000ac1d54002b082b000ac0fb4002b03d7000ac2fb4002b03db000ac0f7c002b0d29000ac34b4002b06c3000ac24dc002b0d2f000ac34c4002b0ceb000ac33b4002b0517000ac127c002b03f5000ac0bbc002b02bb000ac03a4002b0d0d000ac18ac002b0619000ac005400e700610039c027c00e7010d0039c01cc148f0a7d0523c34cc148d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x2981ec800a607ae0029800a800a6173200298472800a607d2002982d3800a60a9a002983aa800a607da00298163800a60aa600298641800a617da002981ed800a607be00298210800a60b0e00298360800a60052016f8204805be004a016f8092805be0c12016f83b2805be0206016f8096805be186a016f83a1805be0596016f80bf805be0306016f80c7805be18a2016f83a6805be123e016f865e805be1542016f8034805be14de016f8305805be0baa06288092c342c024b03e10092c0f74024b0bef0092c0f64024b03d70092c1b04024b054d0092c0094024b08e50092c1d54024b03ef0092c0fb4024b03eb0092c0fa4024b05530092c2fb4024b03db0092c0f7c024b04210092c161c024b08130092c1e34024b00770092c01ec024b01830092c04f4024b007d0092c056c024b012500b7c314402df060100b7c23c402df076700b7c19dc02df08f30501404961a16012581f08049607ba012585f78049607b2012581eb804960d82012581588049607da012581f580496058e012585f68049607b6012581ef80496197a012585508049612ce012581c7804960a3a012585368049607ce0125832980fd200530d0b0014c0f84005303dd0014c2fbc005303d90014c0f5c005306c10014c005400530b990014c2394005303ef0014c0e54005303e90014c169c0053054d0014c154c00530c830014c2fb4005303db0014c0f7c005304210014c161c005300290092c2ff4024b06090092c1fec024b) (ReplayFast.packedGroup 0 0xa6056200298685800a607c2002981ee800a617de))))
def a0 : List (Nat × Nat) := [(10,0xe203fc1c80c005702b4150080), (20,0x1c4072030015c0ad0540278122080), (57,0x38817006002f815c0ad04f824010007102780c0052021), (79,0x8003f01f00f507203841a00a0), (134,0x15503880e106002f813e04f01780a4040011), (146,0xe203f81c20c005702b415009e04882000e204f), (229,0x3880fe07e83901c20cf0568278132091), (265,0x7101fe0e406002c015c0ad04f81c009e0300148098030011)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x161810b80586105e051080acc342c02b303e100acc0f7402b30bef00acc204c02b30bf300acc2fb402b3067300acc218402b3068700acc1cac02b3054d00acc320c02b30beb00acc263c02b303d900acc154c02b30c5700acc262402b301ef00acc0a8c02b3072100acc270c02b302a900acc068402b3013b00acc0fd402b30115023b400a61a16002985f6800a617d600298347800a607c2002981ee800a617de00298409800a60a9a002981ec800a607ae00298360800a6004a00298641800a6131e00298348800a60d0e00298339800a60aa6002981ed800a607be00298616800a60b4e002983c6800a60bfa0029809e800a6099600298316800a605c60029808a800a60b2a0029840c800a6023e0029838d800a6191e002981f2815e2002b0d0b000ac0f84002b03dd000ac2fbc002b054d000ac0f64002b0553000ac0f5c002b0c83000ac2fb4002b03db000ac0f7c002b03e9000ac0fac002b05a7000ac0ccc002b00150014c2e64005308e50014c00a402b30bfb00acc1dc402b3093900acc02d402b302bd00acc1b3c02b30a3b00acc21dc02b308c100acc24dc02b3012d00acc03b402b30bf700acc1bb402b30c6500acc2ea402b3015902e9404b61a16012d81f0804b607ba012d85f7804b607b2012d81eb804b60d86012d818a804b611ca012d81f4804b60666012d81f7804b607da012d85f6804b607b6012d81ef804b61462012d85df804b60ad6012d8606804b60b4a012d85d2804b618ca012d8033804b60126012d85d38174a01db0d0b0076c0f8401db03dd0076c2fbc01db03d90076c24dc01db03d70076c1b0c01db0c830076c1dc401db0bfb0076c154c01db03e90076c0ccc01db05a70076c153401db07550076c0fbc01db03ed0076c2fb401db03db0076c0f7c01db01130076c18d401db06b90076c1b6c01db03e70076c060401db007d0076c2c5c01db0c0d05d4402d61a1600b581f0802d607ba00b585f7802d607b200b581eb802d6127200b58641802d60ee200b58472802d607d200b582d3802d60a9a00b582a9802d601da00b58449802d6016a012d85fb8318201db0d0b0076c0f8401db03dd0076c2fbc01db03d90076c0f5c01db06c10076c24e401db0bfb0076c239401db05530076c0fa401db03330076c1d5401db0bed0076c0f6c01db03df0076c1b0c01db080b0076c24dc01db07850076c1ea401db077f0076c318c01db09770076c2dbc01db0bff0076c303401db0bab03e2402d61a1600b581f0802d607ba00b585f7802d607b200b581eb802d6127200b585fd802d611ca00b581f7802d607da00b581f4802d60a9a00b585d6802d6112600b5831a802d618c200b581f38303200530d0b0014c0f84005303dd0014c2fbc005303d90014c0f5c005300150014c2e64005308e50014c154c005303e90014c0ccc005305a70014c1534005307550014c0fb400530c830014c2fb4005303db0014c0f7c005304210014c161c005302b10014c00a4016b09dd005ac079c016b0b75005ac1024016b0033005ac2ff4016b0609005ac1d94016b012d005ac0524016b008f005ac0b2c016b0a7b005ac0fd4016b0009005ac045c016b00ed005ac11d4016b018f005ac0564016b05e9005ac0f3c016b0441005ac02d40c91008f85f68023e07b6008f86858023e0812008f81ef8023e0842008f82c38023e1906008f83048023e025a008f81f08023e07ba008f85f78023e07b2008f81eb8023e11ca008f83b28023e0dda008f85fb8023e057a008f84608023e062a008f83aa8023e109a008f84158023e07da008f81f58023e07d2008f833a8023e02c2008f82778023e0306008f80ad8023e10060b4c8019c342c006703e10019c0f7400670bef0019c0f64006703d70019c0ac400670b750019c0af4006708c10019c0c5400670bed0019c0f6c006709dd0019c1024006706cf0019c0fa4006705a70019c1534006707550019c21340067082b0019c0fbc006703ed0019c0fac006705530019c0f7c006704210019c204c0067012b0019c023c006701130019c18d4006706750019c00cc02df03e700b7c25b402df07df00b7c303402df03f500b7c05bc02e30a1d00b8c257402e3013d00b8c01f402e300a100b8c056c02e305b500b8c133402e3074b00b8c00f402e308530220405be04b6016f80f3805be1a16016f81f0805be07ba016f85f7805be0a9a016f81ec805be0aa6016f8641805be055e016f8337805be0e42016f83bf805be0e76016f815a805be03a204aa8047c2fb4011f03db0047c342c011f09dd0047c1024011f012b0047c0f84011f03dd0047c2fbc011f03d90047c0f5c011f02b10047c2dd4011f01e70047c1b3c011f03eb0047c28ec011f08e50047c1d54011f03ef0047c0fb4011f03e90047c0f7c011f02fb0047c0fc4011f0bbf0047c15ac011f07df0047c3034011f008f00b7c2f4c02df016100b7c287402df018300b7c04f402df07b100b7c1ecc02df081900b7c151402df03fd00b7c21a402df01ad00b7c096402df028100b7c09ac02df0c5d00b7c155c02df048d00b7c1e0402df022b00b7c31fc08f5016183aa8058607be01618157805860046016180108058612fa016183218058605aa016180c0805860b5605c48047c04ac011f0d0b0047c0f84011f03dd0047c2fbc011f03d90047c0f5c011f02bd0047c2304011f03e90047c0ccc011f07550047c20ac011f03ed0047c2fb4011f03db0047c0f7c011f01610047c17ec011f008f00b7c287402df018300b7c05c402df0611051b4023e0eaa008f81f68023e1906008f85f68023e07b6008f81ef8023e055e008f80118023e0042008f84be8023e0c86008f816a8023e03020b188019c04ac006703e90019c0ccc006707550019c21340067082b0019c0fbc006703ed0019c0fac00670bed0019c0f6c006703df0019c1084006701130019c18d4006706750019c3484006703e70019c008c006700210019c1f7c00670c0d0019c190c0067007d0019c023c006701590019c206c006700890019c00cc08e9) (ReplayFast.packedGroup 3 0x171835f805c61386017181f9805c6062a017184f1805c6026e0171809a805c6027a0171819d805c615e20171829e805c6060e04d280b7c15ac02df002500b7c029c02df06d500b7c01ec16350161819a805861a16016185f68058617d6016183478058607c2016181ee8058617de016181ec8058607ae0161836080586004a016183438058617e6016183958058605f20161833980586118a016184ad805861906016184c780586150201618089805860d56016181fa805860b2a01618381805860de60161809e805860782016182ff8058605d6016181608058609a60161816680586014e0161844d80586058a016184de8058617d20161814a80586052e016181ca80586162a016181be8058608ba))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1718339805c610c20171842f805c60d0e01718395805c605f201718462805c612b601718641805c6131e01718348805c60cfa01718344805c607c2017181ee805c617de017181ec805c607ae017181ed805c607be01718210805c60b0e01718425805c607e2017185e7805c6181a017180b7805c617d201718551805c6162a0171810d805c60542) (ReplayFast.packedGroup 0 0x5c617d601718012805c617e601718685805c617da))))
def a1 : List (Nat × Nat) := [(10,0x7101c80c005702b4150080), (20,0x38a0ff070830015c0a804f02000e2037), (25,0x7101fc0e106002b815a0a804f8244100071), (71,0x3880fe07083381800a004f82000e003001780a404c019), (90,0x1c407f03841800ae0540278120080), (118,0x1c407f030015c0a804e026012008003c81c404001d), (150,0x7101fc0e1060027013007801800bc0520260100074022008), (172,0xe283fc1c20d006002b815009904882000e2026), (176,0x1c507f83901c20c005b82b413c09104001e40e203001780a404c019), (183,0xed46af2aa01c80c805402780ec06002f010007c032004), (184,0x38a0ff07c03901c20c005b82b412208003c01c406002f014809803e019)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x161012bc23b404af09e7012bc2fa404af03d3012bc2c5404af021b012bc0df404af0493012bc1e4c04af0721012bc215404af0367012bc0a240dc101c786858071e17da01c785f58071e0d1e01c786418071e131e01c7852f8071e0d2201c7833e8071e0d1201c783438071e0ce601c785f98071e07c201c781ed8071e07be01c784ea8071e077a01c783558071e022a01c780e38095e07ea025782ca8095e0722025781418095e0b92025784e48095e0e36025781f2815e203030bed00c0c342c0303067d00c0c2fac030303e100c0c0f7403030bef00c0c0f64030303d700c0c1b04030303db00c0c0f7c030309ab00c0c1a1c03030bf300c0c1cac0303095b00c0c153403030c8300c0c263c0303068900c0c19cc03030bf100c0c085c0303038f00c0c2fa40303016100c0c2754030303bd00c0c0454030303f500c0c16540303091d00c0c2064030309c900c0c0f4c0303028300c0c172417f10161805380586004a0161809c80586027a01618476805860e5209da80acc00a402b30d0b00acc0f8402b303dd00acc2fbc02b3081300acc0f6402b303d700acc1b0402b3001500acc2fcc02b30bed00acc19cc02b3086100acc217c02b3068700acc1cac02b302f900acc231402b3095b00acc153402b3055300acc058402b3054f00acc0564030306c300c0c060404af0be9012bc0e5404af0b15012bc086c04af037d012bc124c04af0793012bc2afc04af0855012bc06d404af0ad3012bc274404af0253012bc2c1c04af0373012bc244c13ad018185f6806061a160181833e8060617d6018181ed8060607be018184d580606004a0181864180606131e018183448060607c2018181ee8060617de018181ec8060607ae0181805380606143a0181832c8060600f60181808780606061e01818013806060f22018184f3810da02b30d0b00acc0f8402b303dd00acc2fbc02b3054d00acc2fac02b30bed00acc320c02b3098f00acc2fcc02b3085f00acc19cc02b3086100acc1a3c02b3015900c0c19f4030303db00c0c0f7c030309ab00c0c0094030302f900c0c1a1c030308c500c0c256c030303d900c0c0f5c0303021700c0c2fa4030300a700c0c28740303065900c0c01ec0303013d00c0c0c3c030309a500c0c275403030181012bc1afc04af03f1012bc07a404af0c0f04c34085e17e60217842f8085e0e560217817c8085e118a0217858a8085e04360217857b830f203030c0d00c0c2fb4030303db00c0c0f7c030307df00c0c342c0303067d00c0c2fac030309ab00c0c0f84030303dd00c0c2fbc0303054d00c0c009403030c8300c0c263c0303069100c0c1a240303042100c0c029c030309c500c0c19640303007b00c0c035c030309f903504058617da01618685805860cfa016185f58058607c2016181ee8058617de016181ec8058607ae016183608058607b6016181ef80586135601618347805861026016182a680586004a0161864180586131e0161817b805860aa60161822780586185a016183c6805861892016182fe80586027a016184ea80586077a016181dc80586022a016180618165202b3002500acc342c02b303e100acc0f7402b30bef00acc320c02b302ed00acc044c02b306ab00acc1c0c02b3013d00acc0bac02b3078d00acc287402b3054f00acc0b3402b300a700acc2cfc17d100298685800a607c2002981ee800a617de00298409800a6002a002985f5800a60a9a002981ec800a607ae00298360800a6004a002985f9800a610be0029817c800a617da00298339800a60d0e00298462800a612b600298641800a6131e0029852f800a60d220029833e800a60d12002982a9800a607b6002981ef800a60052015982a78056602b20161816180586063e0161802a8058600a60161835d8058607aa016180b0806060d86018180c08085e038e021781518085e112a021786448085e14b6021784c58085e059a0217835f8085e05de021785f48085e0076021786128085e00d2021780338085e1216043680e3c342c038f03e100e3c0f74038f0bef00e3c153c038f0bed00e3c0f6c038f03df00e3c2f2c038f03f100e3c2f3c038f072900e3c1f7c038f016f00e3c0f4c038f02fd00e3c2fa4038f040700e3c086c038f028900e3c2b14038f06e100e3c071c10ad018186858060607c2018181ee8060617de018181ec8060607ae0181836180606066a018185f68060617d6018183478060617e6018183398060610c20181842f806060d0e018183958060605f2018184628060612b60181864180606131e01818540806060226018183558060607ea0181809c80606027a018180af8060607820181828c8060602e2018185f48060615460181810d8060606fa01818150806060f260181842a8060608ba0181814480606158a01818569806060e3e0181812980606070a0181820c8060606e6082e80b8c2fac02e30d0b00b8c0f8402e303dd00b8c2fbc02e303d900b8c0f5c02e306c100b8c009402e30bed00b8c029c02e3056100b8c24b402e305df0481405861a16016181f08058607ba016185f7805861026016185f98058617da016183398058610c201618343805860e56016182a6805861906016185f580586131e01618348805860d12016181ec8058607ae016181ed8058607be0161862b805861312016180f7805860546016184e1805860e42016180ba805860342016184a3805860d2e016186068058617f2016184858058615ee016181f88058619c20be880acc342c02b303e100acc0f7402b30bef00acc005402b3002900acc153c02b3081300acc2fac02b3054d00acc0f6402b303d700acc1b0402b3002500acc2fcc02b3085f00acc0be402b30bed00acc19cc02b3068700acc231402b3095b00acc320c02b3098f00acc1a2402b3055300acc056402c306c300b0c058402e3017100c0c0a8c0303089500c0c322403030a5b00c0c262c030302cd00c0c1afc030302ef00c0c2fa403030a1d00c0c0ce40303003b00c0c107c0303007b00c0c0f1c0303006700c0c158415dd) (ReplayFast.packedGroup 3 0x15983448056607c2015981ee8056617de015981ec8056607ae0159821080566014e015984d38056600f6015983ea805660ac2015982f1805661636015982a78056608020159835f80566179a015983d682bb2005300150014c2fac00530d0b0014c0f84005303dd0014c2fbc0053054d0014c0f64005303d70014c1b04005300250014c2fb4005306870014c2fcc0053072b0014c0be4005306730014c23140053095b0014c320c0053098f0014c19f4005306890014c154c005303db0014c0f7c00530bf10014c204c0053002900acc26ac02b3015900b0c0b0c02c3031f00b0c199402c305a700b0c015402c3005300b0c1aec02c303d500b0c060402c306c300b0c071c02c3013900b0c051c02c3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1ef00b0c20f402c3072100b0c06d402c301a100b0c257c02c30ca100b0c1a5c02c3023d00b0c215c02c3060d00b0c094c02c30231042a4056617da015981ed8056607be01598685805660cfa015985f580566190601598376805660d46015985fe8056617ee01598012805660d0e015985f9805660e56015983398056607fe015984c7805660d22) (ReplayFast.packedGroup 1 0xb0c2fcc02c30d0b00b0c2fb402c3067300b0c218402c3085f00b0c1a1c02c3072b00b0c0be402c308c500b0c320c02c3))))
def a2 : List (Nat × Nat) := [(20,0x1fe0e406002b815a0a804f0244100071), (172,0x7141c20d006002440e003b01800bc04001f), (176,0x7141fe0e407083001760ae05682a0132091), (184,0x38a12e08f030013c09803901c40cc03b01800bc044020), (267,0x7141fe0e407003501760b70568264122084)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9782a98025e1906009781ed8025e07be009781138025e102e009784d98025e187e009785f48025e0672009780e38025e1256009784ef8025e140e009784758025e10c60097810d8025e00da0097818f8025e00aa0097835d8025e10e6009781ea8025e05ca009780348025e0e520097842a8025e0622009781898025e0ade009781448025e0f9e0097844d8025e0282009781778025a04370d0b010dc2fb404370beb010dc1a3c04370bf3010dc0bdc043700cb010dc033c04370217010dc165404370115010dc03ac0ce1021782848085e15f2021780a38085e018e03c280e3c342c038f03e100e3c0f74038f0c8300e3c0054038f002900e3c01bc038f022700e3c26cc038f0be900e3c2fbc038f03d900e3c0f5c038f02bd00e3c2fcc038f0bed00e3c1a1c038f067300e3c205c038f0c3f00e3c077c038f085f00e3c2ac4038f044f00e3c2fac038f02f900e3c2314038f016100e3c1b0c038f081300e3c2184038f072b00e3c256c038f068900e3c1534038f055300e3c19bc038f006d00e3c0b0c038f005300e3c10dc038f03d300e3c0aac038f075900e3c2044038f028300e3c0a74038f028900e3c1b9c038f091b00e3c1274038f088b00e3c094c038f039900e3c11fc038f022f00e3c0e1c038f03830620401b60672006d810b801b617da006d8641801b617d6006d84c7801b6038e006d80368134a042f0315010bc2fac042f02f7010bc342c042f0bed010bc01e4042f0077010bc04f4042f09d5010bc0f0c042f076d010bc268c0b2901c7818a8071e1a1601c785f68071e17d601c783478071e190601c784c78071e05ee01c7850e8071e0bfa01c7803c8071e00ee01c7809e8071e13aa01c783b68071e1346059480b0c342c02c303e100b0c0f7402c30bef00b0c204c02c3072b00b0c153402c303d900b0c154c02c30c8300b0c2fb402c301e300b0c205c02c3072100b0c199402c302a900b0c068402c303f500b0c045402c303bf00b0c04ec08ed006f8685801be07c2006f81ee801be17de006f8409801be17e6006f842f801be05f2006f85f6801be0ce6006f8343801be118a006f82a6801be1906006f85f5801be131e006f817b801be07b2006f82a9801be03ce006f840b801be1156006f84e0801be1982006f82a7801be059a006f84e1801be0666006f809d801be027a006f809f82c7a00530d0b0014c2fb4005300150014c1a1c00530bf30014c1cac005302f90014c19cc005308c50014c256c005303e10014c0f7400530bef0014c153400530c830014c2fac0053098f0014c19f4005306890014c0f64005305530014c0f5c005303db0014c0f7c005306c10014c0094005300290037c2fdc00df06ed0037c01bc02c30be100b0c1a0402c3016100e3c0b2c038f0abf00e3c0604038f06c300e3c124c038f09b100e3c042c038f09d900e3c1f34038f00a700e3c153c038f0b1505e1406061a16018181f08060607ba018185f78060607b2018181eb806060d82018185f6806060d0e018185f9806060e56018184ad806060d12018185f5806061246018180d1806060d7e0181820e8060613d20181815680606034a018185598060601ea018181fb8060602120181801c819fa02c30d0b00b0c2fac02c30bed00b0c320c02c30be100b0c1a0402c303db00b0c0f7c02c3067d00b0c1bb402c306a300b0c2ff402c30bf700b0c009402c30bf300b0c19cc02c3086100b0c217c02c3068700b0c1cac02c302f900b0c231402c3095b00b0c263c02c3069100b0c1a2402c303e100b0c0f7402c30bef00b0c0f6402c303d700b0c108402c3058700b0c035c02c30bc300b0c047402c3054f00b0c2a8c02c30b1500b0c086c02c3037d00b0c085c02c306bf00b0c1e4c02c306c300b0c0c5402c309e300b0c215402c30af500b0c0a2402c3060500b0c0a7c167d011d82ee8047600f607cc806bc2fac01af0025006bc0f6c01af03df006bc108401af00a7006bc269c01af007b006bc035c023b05d7008ec2c44149d006f85f6801be07b6006f81ef801be1a16006f800a801be0cfa006f85f5801be07c2006f81ee801be17de006f81ec801be07ae006f8360801be1906006f8014801be0dda006f8351801be17ee006f82a6801be004a006f84ad801be131e006f8344801be0ce6006f85f9801be05f2006f82a9801be02c2006f8165801be1986006f841e801be0d7e006f8361801be066a006f8037804761782011d861680476185e011d81938266200df0c830037c2fdc00df0bed0037c0f6c00df03df0037c342c00df067d0037c2fac00df06ed0037c1a8c00df016b0037c2f0c00df03e10037c0f7400df0bef0037c0f6400df03d70037c1afc00df03150037c1fec00df0bfd0037c2fcc00df06730037c218400df085f0037c0ffc00df098f0037c297c00df06890037c1a1c00df0aa30037c086c00df037d0037c278c00df02a10037c0a8c00df07930037c2f7400df03f10037c215400df03f90037c0cec00df0c3b0037c0a2400df0ac50037c30bc00df05950037c226c00df04010037c01bc023b011d00c0c03ec030300bb00c0c0bbc0cad016b8685805ae07c2016b81ee805ae17de016b81ec805ae07ae016b835f805ae17da016b8641805ae17d6016b84c7805ae0d12016b8053805ae06720c2e80b0c2fb402c303db00b0c0f7c02c30d0b00b0c005402c3067d00b0c2fac02c303e100b0c0f7402c30bef00b0c0f6402c303d700b0c1b0402c30c8300b0c00a402c306ed00b0c1a8c02c307fb00b0c2ff402c30bf700b0c153402c3002500b0c2fcc02c3067300b0c218402c3085f00b0c1a1c02c3072b00b0c0be402c308c500b0c256c02c303ff00b0c263c02c30a5f00b0c1a2402c3055300b0c056402c30bc300b0c058402d706c300b5c1f2402d7054f00b5c2a8c02d70b1500b5c086c02d7037d00b5c0a8402d702a300b5c1afc02d7079300b5c2f7402d703f100b5c0c5402d709e300b5c215402d703f900b5c0cec02d70a8100b5c2b1402d7059500b5c100402d7052700b5c05ac0ef1) (ReplayFast.packedGroup 3 0x13f8641804fe131e013f8344804fe05ee013f81ed804fe07be013f8210804fe0146013f8192804fe1892013f84fb804fe0c06013f82b5804fe038e013f84d0804fe0042013f8067804fe0e7a013f8687804fe188a013f8043804fe07ea013f82ca804fe1a12013f809f82062038f0d0b00e3c0f84038f03dd00e3c2fbc038f054f00e3c2fb4038f0c8300e3c2fac038f098f00e3c16dc038f07ef00e3c04f4038f035700e3c218c0f9d009786858025e07c2009781ee8025e17de009781ec8025e07ae0097800a8025e17d6009785f98025e17da009783398025e0d0e0097817c8025e118a009780148025e02c2009783618025e00de009784098025e057a009784ad8025e0d22009783448025e0a9a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9d5008dc0f0c023704cb008dc18b4023702e7008dc045402370595008dc047c0237011b00e3c2004038f057900e3c2d4407c9013f8685804fe07c2013f81ee804fe17de013f8332804fe0a9e013f81ec804fe0aa6013f81eb804fe0d86013f819a804fe002a013f85f6804fe17d6013f8347804fe1026013f85f9804fe0ce6013f8430804fe0a9a) (ReplayFast.packedGroup 1 0x8dc342c02370bed008dc2fac0237068f008dc320c0237098f008dc1a44023703db008dc0f7c0237))))
def a3 : List (Nat × Nat) := [(20,0xff072030015c0ad0540278122080), (54,0x38a0e006002000e203b01800bc052026010007403200e), (55,0x7141fe0e4070830015c0a804f8244100071), (75,0x1fe0e406002dc15c0ad0540244100071), (107,0x3a01c08cba5540e283800dc06402f0140076030017808003e004), (141,0x7142e00ff070030017608003880c005e029), (142,0xe046af2aa01b80c205401b80c005e029010007c01c004), (159,0xff07203801800b605702b415009804001c4076020), (176,0x1fe0d4068033c1800ae054027c13209104202000e204f), (181,0x155038a0c004e017807602f014808003e019), (192,0x5540e283801a00c005802b414209e04c8244100061), (267,0x10007103081780a004f0268114078030017808003a019)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1c1825c8070615e201c181838134a02eb031500bac0cd402eb0d0b00bac2fb402eb0beb00bac1a3c02eb063b00bac044c02eb06ab00bac165402eb06f300bac04dc02eb032902934058617d601618012805861a16016181f08058607ba016185f78058607b2016181eb8058617da0161850e8058600f6099a804bc342c012f03e1004bc0f74012f0bef004bc0f64012f0553004bc0cd4012f0bed004bc0054012f0673004bc2fcc012f0867004bc2fac012f054d004bc0094012f0029004bc2784012f068f004bc204c012f0687004bc1cac012f02f9004bc2314012f095b004bc320c012f098f004bc1a24012f03db004bc0f7c012f0421004bc1c84012f02a9004bc025c02c30cad00b0c0f9c02c307df00b0c03bc02c30bbf00b0c232c02c30bd900b0c199c02c306a500b0c04ec02c3013d00b0c05d402c3070700b0c139c02c304d300b0c0ca402c3032f034c4047e062a011f84f18047e067605268077c044c01df06ab0077c04ec08ed009781548025e1a16009781f08025e17da0097832c8025e12ba009780138025e022a009781e98025e033a03f48037c342c00df03e10037c0f7400df0bef0037c0f6400df03d70037c00fc00df06c30037c005400df0beb0037c153400df00250037c00a400df0bed0037c278400df068f0037c204c00df095b0037c1a4400df06890037c0f6c00df03df0037c029c00df006f004bc3034012f09df004bc281c012f08eb004bc0f9c012f05f5004bc025c01df031f0077c21cc01df01630077c1c3401df018302ef4025e014e009785f58025e004a009785f68025e1906009784c78025e1a16009783448025e07c2009781ee8025e17de009781ec8025e07ae0097832c8025e143a009785778025e00f605608037c342c00df03e10037c0f7400df0bef0037c153400df00a70037c0f6400df03d70037c1b0c00df0bed0037c19cc00df0bf30037c219c00df0beb0037c009400df09e10037c1a1c00df072b0037c0be400df08c50037c256c00df0c830037c263c00df06890037c154c00df016b0037c07b400df0cab0037c1c8400df051b0037c228400df026d0037c1a5c00df019d0037c170400df03d30037c0ad400df0053032c400fe1a16003f85f6800fe002a003f8339800fe17e6003f8433800fe07c2003f81ee800fe17de003f8409800fe0052003f8343800fe0e56003f817c800fe118a003f85f5800fe0a9a003f81ec800fe0aa6003f8641800fe03de003f81c7800fe0e42003f8154800fe1996003f80d0800fe0a36003f81fa800fe0d2e003f808a800fe04c6003f8440800fe077e003f843c800fe0382003f8143800fe0276003f81c0800fe0dde003f8161811da005300150014c256c005302b10014c2fb400530d0b0014c19f4005306890014c19cc00530bf30014c2fac005302f90014c0f84005303dd0014c2fbc005303d90014c154c005303d70014c320c005303db0014c0f7c00530029001fc0af4007f006f001fc2fdc007f06ed001fc025c007f02cb001fc1f9c007f0cdf001fc325c007f09ef001fc2afc007f03fd001fc2f84007f011f001fc04fc007f01e3001fc0364007f055f001fc2f04007f0109001fc041c007f06c3001fc2b3c007f0b0d001fc151c007f003f06664025e1a16009781f08025e07ba009785f78025e0a9a009785f58025e17da009783448025e1906009785fb8025e0cde009783768025e057a009785f98025e10be0097817c8025e0ce6009783438025e118a009781ed8025e07be0097833e8025e07fe009784c78025e05ee009781ec8025e0aa6009781eb8025e012e00ef85f0803be023e00ef85e0803be0cca00ef809f803be021200ef8083803be021e00ef8624803be09a600ef8166803be014600ef8162803be137600ef85e1803be0ede00ef80ef803be187e00ef80f1803be080200ef8586803be01de0161801f80586060e067e809fc2fb4027f0d0b009fc19f4027f0beb009fc0f6c027f03df009fc320c027f06ed009fc2f84027f055f009fc1a04027f0673009fc2fcc027f0421009fc161c027f09f7009fc292c027f07c7009fc2f34027f0bd5009fc34040c09011f85f68047e1a16011f833e8047e17d6011f81ed8047e07be011f86418047e0dda011f85f08047e0abe011f83408047e17ee011f815e8047e0d0e011f83398047e17e6011f817b8047e07c2011f81ee8047e17de011f81ec8047e07ae011f81138047e102e011f84d98047e1252011f861f8047e1786011f83618047e062a011f819c8047e1616011f83878047e066a011f80848047e020e011f84d48047e0eda011f833d8047e133a0594804bc342c012f03e1004bc0f74012f0bef004bc1534012f0beb004bc2fb4012f0689004bc320c012f0bf7004bc19bc012f0bf3004bc217c012f0687004bc1cac012f02f9004bc19cc012f08c5004bc263c012f0691004bc0f64012f0553004bc0f6c012f03df004bc1084012f0abd004bc079c012f0bc3004bc205c012f08ab004bc1c84012f09c1004bc3304012f0bc1004bc1994012f02cd004bc0aa4012f0bdd004bc13bc012f0933004bc2b6c1811006f8014801be057a006f800a801be05f2006f8685801be17da006f8339801be17e6006f8343801be118a006f84ad801be07c2006f81ee801be17de006f82a6801be1906006f85f5801be131e006f8344801be07b2006f82a9801be07ae006f81ed801be07be006f8210801be1026006f80378025e02c2009783618025e012e011f82a78047e0cca011f809f8047e17d2011f81108047e136a011f80ef8047e187e011f818a8047e0236011f809b8047e026a011f809d8047e027a011f80a38047e02be011f84fb8047e0ad6011f808f8071e125601c784f38071e15c601c781888071e179601c783ca8071e16a60bf8808fc342c023f03e1008fc0f74023f0bef008fc0f64023f03d7008fc1b0c023f0bed008fc0f6c023f03df008fc19bc023f0b0d008fc134c023f099f008fc01ac023f0329008fc0cec023f03e5008fc189c023f0533008fc2d4c1171) (ReplayFast.packedGroup 3 0x13500e0c04ec0383014500e0c13a40383032900e0c0cb4038304bd00e0c0b5c0383090900e0c11ac0383030b00e0c0c240383026d00e0c14f40d7d009786858025e07c2009781ee8025e00de009785f48025e17de009781ec8025e07ae0097801f8025e0d86009785f68025e002a009783398025e17e6009784338025e17d6009782a68025e004a009780148025e13c2009783478025e10260097817c8025e0d0e009784628025e12b6009786418025e131e009783448025e0aa6009781ed8025e07be0097804b8070603da01c1835f80706062a01c180b080706059a01c186568070613c601c181f38070602ea01c185df80706156a01c185ec807060cce01c1819d80706026e01c1809a80706027a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x55300e0c0cd403830bed00e0c00540383067300e0c2fcc0383086700e0c2fac0383054d00e0c00940383002900e0c27840383081300e0c1a1c0383072b00e0c0be4038308c500e0c256c03830c8300e0c263c038302f700e0c0f5c03830abf00e0c1c84038301b500e0c0aa40383019d00e0c2c1c038303f500e0c0454038303bf00e0c04dc0383) (ReplayFast.packedGroup 0 0x38302ab00e0c342c038303e100e0c0f7403830bef00e0c0f640383))))
def a4 : List (Nat × Nat) := [(20,0x7f83901800ae05682a0122080), (31,0x3901c20c005b82b815a0a804c8244100071), (55,0x7203841800b705702b415009104001c407601f), (75,0x55407203841800b705702b415009104001c404c01f), (119,0x8003c81c40dc05001800a404c008), (143,0x155038a11c05f02ec16e0ad04201f409a02000f8074032004), (159,0x1c50b003fc1c80e006002000e0020), (176,0xe2830013807102f00f806002f013008003e019), (186,0x1c506002000f207103700c00520260100074034019), (224,0x1c80e106002b815a0a8050024410e080038807c03200b)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7186678332a007f0015001fc0be4007f0d0b001fc2fb4007f0673001fc2fcc007f0687001fc2314007f072b001fc320c007f000d001fc079c007f0721001fc2164007f03e1001fc0f74007f0bef001fc204c007f0691001fc19f4007f0689001fc2fac007f054d001fc3174007f003f0038c1bec00e30c390038c299400e3051b0038c246c00e309270038c0d8c00e306150223400361a16000d81f08003607ba000d85f7800361026000d801480036002a000d817c8003617da000d83398003617e6000d834380036118a000d84ad8003617d6000d82a68003607b2000d82a98003607ae000d83608003613c2000d801280036001a007180388025e188600978332801ba00e30d0b0038c2fb400e30beb0038c1a3c00e30c830038c263c00e30a5f0038c0f8400e303dd0038c2fbc00e303d90038c0f5c00e303db0038c0f7c00e304210038c01c4012f06c3004bc025c018302c30060c0154018300c100e0c0b34038300b300e0c029c038303e700e0c2f140383056b00e0c1f7c0383037d00e0c27dc038302fd00e0c051c0383040700e0c1aac03830a8905df403061a1600c181f08030607ba00c185f78030607b200c181eb80306063e00c1835d8030607aa00c1802a8030617da00c185f58030613c200c18347803060d2200c181ed8030607be00c1806080706181a01c1839480706121601c181f380706062201c182f681e6a018300530060c0b0c01830beb0060c009401830bed0060c278401830c830060c263c01830d0b0060c1a24018306870060c0f4c018300c100e0c04e40383013d00e0c29440e2d00c185f580306004a00c186858030617da00c18347803060d0e00c185f9803060e5600c1864180306131e00c1833e803060ce600c1817b8030607c200c181ed8030607be00c184ea80306078600c1826580306022a00c181fa803060b2a00c180ce80306018600c1827d80306128200c1815a80306021606de804bc2fac012f0025004bc2fb4012f09e1004bc342c012f068f004bc320c012f098f004bc0f6c012f03df004bc1084012f006f004bc02cc012f03e7004bc2f5c012f056b004bc1f7c012f0d0f004bc2c24012f0595004bc051c012f04cb004bc1c6c0e0d00718227801c617da00718685801c60d1200718343801c6071e007180388025e0586009780298025e012e00c1816680306016600c180538030607ce00c185e280306181a00c181be8030607a600c180df80832012f0d0b004bc0f84012f03dd004bc2fbc012f03d9004bc0f5c012f0071004bc0c7c012f06bb004bc0f54012f0053004bc0154012f02c3004bc2fb4012f0beb004bc2784012f068f004bc1a44012f03db004bc0f7c012f00970060c3034018307290060c242c018303e70060c0c44018305ed03cd4025e1a16009785f68025e0d0e009785f98025e0e56009783448025e17d6009781f08025e07ba009785f78025e07b2009781eb8025e086e009781e98025e128e009780df8025e11ae009783da8025e07ea0097835f8025e022a0097801c8025e077e0097809c8293a00e30beb0038c009400e30bed0038c278400e30d0b0038c1a3c00e30c830038c263c00e306730038c0f8400e303dd0038c2fbc00e303d90038c0f5c00e303db0038c0f7c00e304210038c01bc00e300b30038c029c00e303e70038c2f1400e30bd70038c15ac00e307df0038c227c00e306bf0038c28bc00e301470038c043c00e303c30038c132c00e304d30038c0d4c0e0d006f8685801be17da006f85f5801be0d1e006f8641801be131e006f817b801be143a006f82fe801be027a006f8087801be13aa006f8265801be0772006f808a801be018605948006c0054001b0beb0006c342c001b03e10006c0f74001b0bef0006c1534001b03d90006c0f5c001b06c10006c0094001b00290006c2fb4001b09e10006c1a3c001b08130006c256c001b0c830006c263c001b05530006c003400df0c430037c153c00df06650037c16dc00df07c90037c196400df013d0037c1b0c00df02b50037c132c00df08050037c045407e9000d800a8003617d6000d86858003607c2000d81ee8003617de000d82a680036004a000d80148003617da000d84f0800360d1e000d84098003605f2000d83398003617e6000d834380036118a000d84ad800360d22000d83448003607b2000d82a98003607ae000d81ed8003607be000d801f800360d86000d8006801be181a006f84ef801be140e006f8475801be07ce006f8059801be0bea006f8037801c6063e0071835d801c610e6007181ea801c60bda00718394801c60622079a8037c02cc00df0d0b0037c2fb400df06730037c2fcc00df08670037c2fac00df00250037c1a3c00df0c830037c263c00df06890037c0f8400df03dd0037c2fbc00df03d90037c0f5c00df06590037c287400df01610037c2bbc00df01830037c04f400df01ed0037c162400df06ab04e3400361a16000d81f08003607ba000d80378003617d2000d81be8003617de000d81ec8003607ae000d801f800360d86000d800a8003617d6000d82a680036004a000d80148003617da000d84f0800360d1e000d84098003605f2000d83398003617e6000d834380036118a000d84ad800361906000d84c78003614be000d8348800360d12000d82a98003607b6000d81ef800360842000d82c380036012e000d81618003600aa000d802980036086e000d81e9800360382000d80f6800360d7e000d801c80036038e000d816680036195a000d80388003607ce000d83ef800360af2000d817e800360182000d8203800361512000d83b3800360c76000d8355800360b2a000d800681492038f0d0b00e3c0f84038f03dd00e3c2fbc038f03d900e3c0f5c038f06bf00e3c0c54038f033500e3c2fb4038f067300e3c2fcc038f086700e3c2fac038f002500e3c1a3c038f0c8300e3c263c038f069100e3c1a24038f03db00e3c0f7c038f099b00e3c30bc038f004d00e3c04e4038f033b00e3c132c038f0b4900e3c15e4038f08b900e3c2ad407c9) (ReplayFast.packedGroup 3 0x72b0051c320c014701e70051c1c84014700710051c1b0c014702a90051c2fac0147068f0051c204c0147095b0051c15340147098f0051c1a24014705530051c03bc0147003f0051c153c014701c10051c3034014700970051c0b3401470cad0051c028c038f0aa705e24070603ce01c186858070617da01c183398070617e601c1842c8070617d601c181f080706138e01c181f880706156e01c185328070607ea00c181e0827d2012f02a9004bc342c012f03e1004bc2fb4012f066f004bc2574012f0a1d004bc0454012f0077004bc01f4012f03f5004bc233c012f02ab039d401c603ce00718158801c61a16007181f0801c607ba0071866f801c617da00718339801c617e60071842c801c60d0e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3f84ad800fe07b2003f82a9800fe07ae003f8641800fe03ce003f8390800fe00e2003f8361800fe0146003f8332800fe007e01c18176807060c7601c1865580706018203f48051c342c014703e10051c0f7401470bef0051c0f64014703d70051c0054014700290051c0034014702f90051c2fb4014706730051c2fcc014706870051c23140147) (ReplayFast.packedGroup 1 0xfe001a003f8685800fe07c2003f81ee800fe17de003f8409800fe0052003f85f6800fe002a003f8343800fe17e6003f8395800fe05f2003f8339800fe118a))))
def a5 : List (Nat × Nat) := [(6,0xe406002b815a0a804f0244100071), (31,0xe4070830015c0ad0540244100071), (55,0x1c5070030010007102f00f806002f014809804000e), (75,0x2aa030012208903881b809e03e01b80c005e0290130080032004), (96,0x1c5070835019e0c904f8270130091)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc830051c2fdc0147066f0051c263c014700710051c1f6c0147070b0051c1c5c014704370051c01ac0fb100718685801c617da00718339801c617e60071842c801c607b6007181ef801c60cfa007185f5801c6190600718376801c60ac6007183fd801c617fa00718348801c6030600718087801c609ba00718331801c609b6007185b1801c600e200a385f08028e0d0207ca8038c079c138d006d85f5801b617da006d8685801b60d12006d8641801b617ee006d8337801b60dda006d817c801b60ce6006d85f9801b60d0e006d8462801b612b6006d84c7801b60cfa006d81f0801b607ba006d85f7801b607b2006d81eb801b60d82006d8059801b60086006d8165801b6157e006d8036801c617c200718340801c60302007184ec801c6136206c28036c256c00db00430036c0b2c00db00b30036c2fb400db03db0036c0f7c00db0d0b0036c19f400db0beb0036c320c00db06ed0036c158c00db06890036c2fdc00db066f0036c2ff400db02f90036c19cc00db0bf30036c1a1c00db08c50036c263c00db06910036c0f8400db03dd0036c2fbc00db03d90036c0f5c00db04210036c161c00db08670036c330c00db083d0036c1afc00db06c30036c0cd400db016b0036c31ac00db0b1b0036c2f0c00db03270036c0cec00db017f0036c266400db06050036c2d8c00db0ab505ea4010e0166004385f68010e07b6004381ef8010e1a160043833e8010e17d6004386418010e0dda004382b18010e0d12004385fb8010e0cde004384c78010e007e0043802a8010e00a6004383ec8010e086e004380358010e0a76004383cd8010e00f6004380c18010e0086006d826b801b609ba006d81a382022007f00b3001fc158c007f04ef001fc2b34007f0659001fc01ec007f0183001fc0d1c007f09b7001fc136c007f034b02a3400360052000d86858003617da000d800a800360d0e000d85f9800360e56000d817c800360ce6000d84628003612b6000d81f08003607ba000d85f7800360a9a000d86418003617d6000d84c7800360cfa000d83448003607b2000d82a98003607ae000d81ed8003607be000d840980036001a003f815e800fe10b2003f801f801b600e2006d8361801b6066a006d80368028e058600a3818f8028e0cca00a3802a8028e00a600a3835d8028e07aa00a380a08028e07a600a38051805d6038601758166805d6015e01758407805d6111a017581fa805d6187e0175847e805d6022a0175818a805d6077e0175809a805d60a0a01758345805d60eda017581a2805d617a2017582a8805d6050e040c80a0c0cd402830d0b00a0c2fb402830beb00a0c1a3c0283069100a0c19f402830bf300a0c0f84028303dd00a0c2fbc028303d900a0c0f5c028303db00a0c0f7c0283092b00a0c3034028309df00a0c1ca40283077700a0c218c0283030f00a0c0c340283056f00a0c2d540283057700a0c1f3c0283065d00a0c0fc4028302d700a0c03ac0283013500a0c0fd40283058500a0c0aa409f900a386858028e07c200a381ee8028e17de00a381ec8028e0aa600a3819a8028e057a00a384098028e0e5600a382a68028e07ae00a385f68028e0cde00a381e98028e086e00a380e18028e01460141861f80506015e014181fa8050600120141808a80506077e0141809b8050602760141809e8050609d20141838b805060652099e8057c067409f500a386858028e07c200a381ee8028e17de00a384098028e0e5600a382a68028e07b200a382a98028e190600a385f68028e0e4200a383c78028e033a00a385f48028e07ea00a380338028e022a00a382628028e027a03be8036c342c00db0bed0036c19cc00db0bf30036c216400db02bd0036c256c00db03e10036c0f7400db0bef0036c153400db0c830036c2fac00db098f0036c1a1c00db03d90036c0f5c00db00a30036c0b3400db01410036c1ab400db00af0036c02a400db088d0036c01b402eb0be900bac30fc02eb0c0d00bac27cc02eb02b900bac074c02eb017500d0c215c0343061301f8405061a16014185f68050617d601418347805060cfa014181ed8050607be014182108050607ce014185eb805060ad6014183ef805060eee014186878050613ee014182ca80506028e01418265805060e3607068036c2fac00db0bed0036c342c00db06890036c19bc00db06730036c2fcc00db08590036c0af400db068f0036c256c00db03db0036c0f7c00db067d0036c0ffc00db0c830036c263c00db06870036c0f8400db03dd0036c2fbc00db03d90036c0f5c00db04210036c161c00db044f0036c223400db0c3f0036c01b402830be900a0c27cc028302b900a0c074c028301d100a0c05d40283085700a0c0fdc0283061300a0c1d9c028303f100a0c2f44028305a100a0c15ac02830d0f00a0c27dc0283040100a0c16540283010906664028e1a1600a385f68028e17d600a383478028e12b600a383488028e0d1200a383398028e17e600a381f08028e07ba00a385f78028e07b200a381eb8028e07b600a381ef8028e00de00a384d08028e004600a380108028e019e00a383378028e1a1e00a384ef8028e0b2a00a38051805060772014182848050605b60141868281afa014701470051c043c0147062d0051c1c6c014709e50439401be17da006f8685801be0cfa006f85f5801be07b6006f81ef801be143a006f80378028e027a00a383bb8275200e30d0b0038c0f8400e303dd0038c2fbc00e308130038c2fb400e306870038c2fcc00e3072b0038c153400e30c830038c2fac00e3098f0038c1a4400e306890038c19cc00e303d90038c154c00e303d70038c0f6c00e303df0038c078c00e308a30038c1d1400e307210038c0b3400e301b50038c0aa400e301a10038c257c00e303f50038c1a5c00e302ab0038c08f400e301150038c1f8c00e307230038c0efc00e306bf0038c2fa400e3013b0038c04f400e301410038c0ce400e304770038c1f6c00e309e50038c015400e309470038c303400e309df0038c24bc00e303e70038c058c10e5) (ReplayFast.packedGroup 3 0x6c300bac2c2c02eb018b00bac2d3402eb04dd00bac136c02eb0b6300bac2f0c02eb035500bac2f5402eb07d900bac0fe402eb014f00bac1cdc0a9d010f86858043e17da010f83398043e17e6010f81f08043e07ba010f85f78043e0a9a010f80368043e10b2010f815e8043e1906010f83768043e17ee010f84ad8043e07b6010f81ef8043e0cfa010f81ff8043e0d12010f83438043e17d6010f81ec8043e07ae010f81668043e195a010f83568043e0152010f84948043e111a010f85f08043e1786010f83618043e187e010f84f98043e1362010f815c8043e03a2010f80e98043e0212010f80838043e07ee010f82008043e0eda010f86668165201470beb0051c2fb401470d0b0051c1a240147))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5530006c0f5c001b03db0006c0f7c001b04210006c161c001b02b10006c256c001b08c50006c00a4001b000d0036c2fdc00db0bfd0036c182400db06ed0036c19bc00db05630036c01b400e302bd0038c043c00e300710051c028c01b30717006cc0b2c01b307e7006cc337c01b30c97006cc2afc01b303fd006cc2f8401b301e3006cc036402eb) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x3e10006c0f74001b0bef0006c1534001b0c830006c2fac001b098f0006c297c001b06910006c19f4001b06890006c1a1c001b06730006c2fcc001b02f90006c0f64001b) (ReplayFast.packedGroup 0 0x6c0054001b0bed0006c342c001b))))))
def a6 : List (Nat × Nat) := [(6,0x3901800ae05682a0122080), (31,0x70235782000fe06e02a013c06002f013008003e00e), (33,0x38a0c004001fc0e003001780a404001f), (55,0x1c507f038018008003880f806002f014809804000e), (87,0x33c1920a604b024411c087), (160,0x15f8aaa1c507f03901c00d006002000e206601800a4040019)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x54d0059c007c016703d90059c0f5c01670c830059c2abc01670b310059c322c016706bf0059c125c016707d70059c0fd4016701150059c306c0167013301df401b61a16006d85f6801b6002a006d8339801b617e6006d81f0801b607ba006d85f7801b607b2006d82a9801b6001a006d8641801b60ee2006d8014801b610b2006d815e801b617d6006d82a6801b617f6006d800f801b6101a006d8343801b607ae006d81ed801b607be006d8036802ce059a00b38051802ce016600d98099803660bb600d98261803660dea00d982ca80366126e00d984518036618260a1e8059c2fb401670beb0059c320c0167080d0059c263c01670d0b0059c1a44016706730059c2fcc016703e10059c0f6c016703df0059c132c0167062d0059c0454016703f50059c1654016704290059c164c016708190059c15e401670d0901f24028e057e00a384518028e10d606b48036c005400db0bf30036c217c00db0d0b0036c0f8400db03dd0036c2fbc00db03d90036c154c00db000d0036c320c00db07710036c00a400db0beb0036c153400db0bfb0036c007c00db0bed0036c203400db098f0036c1a4400db06890036c1a1c00db06730036c0f5c00db03db0036c0f7c00db006d0051c089c014708170051c2ac4014700a30059c3034016709df0059c281c016708eb0059c02cc01b3092b006cc26cc01b30be9006cc0364021f031f0087c0154021f06bb0087c21cc021f03d50087c1efc021f00690087c1ca4021f0311061240366057e00d986858036617da00d983398036617e600d9842c8036617d600d981f08036607ba00d985fd80366003e00d9864180366101a00d984c7803660d0e00d985f78036607b200d982a98036607ae00d982e6803660c3200d9849b80366182605948059c2fac01670d0b0059c0f84016703dd0059c2fbc0167054d0059c007c01670bed0059c320c0167080d0059c263c016706870059c19cc01670bf30059c322c016709bd0059c3244016703f10059c3324137d00a385f98028e1a1600a385f68028e0d0e00a383398028e102e00a3815f8028e044e00a382278028e17d600a3800f8028e190600a384068028e131e00a383448028e07b600a381ef8028e0dea00a3803a8028e026600a3855c8028e102a00a3850e8028e0fb600a382658028e099200a381a98028e058600a381e98028e117200a3814181d6200db0d0b0036c2fb400db00150036c19cc00db0bf30036c0f8400db03dd0036c2fbc00db03d90036c154c00db000d0036c320c00db07710036c00a400db08590036c2fac00db054d0036c2fec00db001f0036c203400db098f0036c1a4400db03db0036c0f7c00db054f0036c199400db05b70036c186400db013d0036c0fd400db05950036c18b400db04290036c164c00db08190036c15e400db0d0901f2400a617da002985f5800a6190600298685800a607c2002981ee800a617f600298406800a617de002982a6800a6131e002981ec800a607ae002981ed800a607be00298210800a60d8200298014801b600da00a380598028e07ce00a383ef8028e181a00a380388028e0dea00a380998028e099600a3808a8028e0e0e00a382148165200e30d0b0038c0f8400e303dd0038c2fbc00e303d90038c0f5c00e306c10038c2fec00e30bed0038c1a1c00e306730038c33dc00e307f90038c331417ad006d8685801b607c2006d81ee801b617de006d81ec801b607ae006d8360801b617da006d85f5801b613c2006d85fd801b6003e006d8641801b6131e006d8344801b600da007180388028e0dea00a380258028e00ea00a3840a8028e14a20a1c8038c2fb400e30beb0038c278400e3001f0038c320c00e3080d0038c263c00e30d0b0038c1a4400e3067d0038c0f8400e303dd0038c2fbc00e303d90038c0f5c00e303db0038c0f7c00e30c0d0038c277c00e303e70038c32c400e30bbd0038c00fc00e303d50038c0c7c0d75006d8685801b607c2006d81ee801b617de006d81ec801b607ae006d8360801b617da006d85f5801b613c2006d8641801b617f6006d8406801b60d22006d8343801b60ce6006d81ed801b607be006d8210801b619ee006d83fc801b6198a006d8207801b617ae006d85ef82c7200530d0b0014c0f84005303dd0014c2fbc005303d90014c0f5c005306c10014c2fac0053054d0014c2fec0053001f0014c2fb400530c830014c263c005306730014c2fcc005300290036c0b3400db00ad0036c029c00db054f0036c2fa400db037d0036c1e4c00db08550036c0a2400db0ac50036c226c00db08570036c0a4400db0a7f0036c1fe400db06c30036c23dc00db01330036c046c00db089504e1400a617e60029842f800a61a16002981f0800a607ba002985f7800a607b2002981eb800a60d82002985f5800a60a9a002985fd800a6003e002985f6800a6190600298406800a6131e0029817b800a60052006d8036801c613be00718431801c600e200a383948028e07aa00a3835d8028e063e00a381908028e15c200a3830c8028e100e00a380638165200e30beb0038c342c00e30bed0038c0f6c00e303df0038c15bc00e3069d0038c04e40f9d006d85f9801b61a16006d85f6801b60ce6006d8430801b607c2006d81ee801b617de006d81ec801b607ae006d8360801b617d6006d82a6801b6003e006d8641801b6101a006d84c7801b60d12006d81ed801b607be006d85f8801b6189a006d837a801b60a9e006d8025801b600ea006d8099801b61572006d840a801b6143a006d83ed801b613b6006d8265801b60992006d8528801b617d2006d81a9801b6132e006d8551801b6191608b88014c342c005303e10014c0f7400530bef0014c0f64005303d70014c1b0400530bfb0014c2fb400530c830014c2fac0053098f0014c1a44005306890014c1a1c005306730014c2fcc005302f90014c0f6c005303df0014c1084005302bf0014c33dc005307f90014c0144005306bf0014c32bc0053040f0014c275400530bdf0014c24ac0053013d0014c218c0ebd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x3d9006cc0f5c01b30bf3006cc2fb401b30673006cc1a1c01b30bfb006cc028c01b302bf006cc216401b30beb006cc320c01b3080d006cc1dc401b3054d006cc263c01b30691006cc19f401b30689006cc0be401b30553006cc230c01b300b3006cc24dc01b306b5006cc299401b3097f006cc0bc401b300d90087c1994021f00530087c0864021f0c390087c10dc021f0be90087c1aac021f00670087c04f4102900d985f580366003e00d985f680366190600d9840680366131e00d986858036607b600d981ef80366143a00d9830c8036601de00d9809e803660b2a00d985df80366138e06508059c342c01670bed0059c19cc01670bf30059c216401670beb0059c0f84016703dd0059c2fbc0167) (ReplayFast.packedGroup 2 0x43e057e010f86858043e17da010f83438043e17e6010f83988043e0ce6010f842c8043e17d6010f81f08043e07ba010f85fd8043e003e010f86418043e131e010f85f78043e07b2010f81eb8043e143a010f830c8043e027a010f81fa8043e13aa010f867e833fa01b30d0b006cc0f8401b303dd006cc2fbc01b3))))
def a7 : List (Nat × Nat) := [(20,0x7141c80c005702b413c09004001c4060029), (54,0x7f83901800ae05682a0100071), (56,0x1c507f03901800ad04f02400fc021), (81,0x2e8035019e0be04f8210042011), (89,0x1c507f03841a00c0057027c13208003880c0052011), (108,0xaa81c507f03901c20c005702a013e09004001c407c021), (135,0x7141c00c0056827c13209004001c407c03001780a404c021)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3d70053c0f6c014f03df0053c1084014f05870053c01bc014f06f50053c01d4014f01050053c04fc014f006b0053c0b34014f0c910053c2c8c014f09bd0053c2254014f06c30053c1afc014f0bdd0053c308c0ec9006b8641801ae17ee006b85f6801ae17d6006b84c7801ae1a16006b8344801ae1572006b840a801ae0fb6006b83ec801ae00d604368037c342c00df0bed0037c1a1c00df0bf30037c1cc400df06730037c216400df0c830037c1bb400df03e30037c2ff400df0bf70037c2fac00df03e10037c0f7400df0bef0037c153400df001f0037c263c00df06910037c19f400df06890037c0f6400df05530037c0f5c00df03db0037c0f7c00df04210037c0afc00df00a30037c26d400df08170037c0b3400df0bc30037c2f0400df06650037c0c9400df08b30037c0ccc00df07ef0037c01f400df00910037c021c00df02b50037c0d1c00df04630037c151c00df040d0037c0ae400df006d0037c1f6400df0c090037c15d400df0c9b01fa401b600d2006d80b28309200ab0d0b002ac0f8400ab03dd002ac2fec00ab0bed002ac1a1c00ab0673002ac2fbc00ab03d9002ac0f5c00ab0c83002ac0f6c00ab03df002ac108400ab0587002ac1b0400ab00550036c182400db00430036c33dc00db07f90036c331417c1005585f68015607b6005581ef801561a160055833e8015617d600558641801560dda005581f08015607ba005585f78015607b2005581eb801560d82005583518015617ca0055835d8015607aa005585fe8015617ee005585fd801560ce6005581ff80156131e0055852f8015617e600558210801560b0e0055842f8015600a60055837a80156177a005580828015602d20055816680156015a0055805380156027e005584de801560a9e005585e180156112a005585ee8015606fa005583b2801560f260055842a8015607f2005585628015610ae005582008015614fe005583bc801560d86005585408165200a70d0b0029c0f8400a703dd0029c2fbc00a703d90029c0f5c00a706c10029c2fec00a70bed0029c1a1c00a706730029c2fcc00a702f90029c320c00a702bf0029c33dc00a707f90029c014400a70be10029c32bc0d7d0029800a800a617d600298685800a607c2002981ee800a617de002982a6800a6001a002985fd800a6003e002985f6800a6190600298406800a60ee200298343800a60ce6002985f9800a607b2002982a9800a607ae002980148014e10b2005380368014e00a6005581668015601460055802a801be0bb6006f8261801be0b2a006f849b801be16ca0c7a802ac2fb400ab0beb002ac320c00ab080d002ac342c00ab03e1002ac0f7400ab0bef002ac153400ab098f002ac1a4400ab0687002ac19cc00ab0bf3002ac0be400ab02f7002ac0f6c00ab03df002ac041400ab0133002ac132c00ab04c9002ac18b400ab0115002ac0fd400ab0595002ac10a400ab0593002ac206400ab00c3002ac15e400ab03e5002ac250400ab03e7002ac275400ab06ad002ac230c00ab025d05194014e00da005386858014e07c2005381ee8014e17de005381ec8014e0aa60053800a8014e001a005386418014e0ee2005380148014e17d6005382a68014e17f60053800f8014e17da005384068014e091e005383488014e0cfa005381eb8014e07b6005381ef8014e00a60055806c80156181a005584ef80156140e005584758015607ce0055802a801be021e006f80378046e0b42011b818f8046e163a011b835d8046e0ade011b81ea81ca2021f0d0b0087c2fb4021f06870087c19cc021f0bf30087c0be4021f08c300594015617d6005586858015607c2005581ee8015617f60055800f8015617da0055864180156101a005584c7801560d22005583448015617de005581ec801560aa6005581eb8015607b6005581ef801560d860055849b8015611ee005583ce801560b9a005580998015606420055802a8043e0992010f81a9821ca01b30bed006cc2fac01b30c83006cc342c01b303e1006cc0f7401b30bfb006cc203401b3098f006cc1a2401b30687006cc19cc01b30bf3006cc2fbc01b30c4d006cc1bd401b3054f006cc01d401b30133006cc205401b307db006cc132c01b304c9006cc0b1401b303d3006cc10dc01b30115006cc0b9c01b307e5006cc0d8c01b301c3006cc019c01b303f5006cc2fa401b303c1006cc086401b30a4d021d4014e00da005386858014e07c2005381ee8014e17de005381ec8014e0aa60053800a8014e001a005386418014e0ee2005380148014e17da005385f58014e17f6005384068014e0d220053833e8014e0a9a005381eb8014e07b6005381ef8014e00a600d986068036613be00d981f38036601b2010f84958043e0b42010f867d8043e163a010f80878046e0ade011b818f8046e0e52011b835d80f5201b302bf006cc342c01b30bed006cc19cc01b30bf3006cc216401b30beb006cc320c01b303e1006cc0f7401b30bfb006cc203401b30771006cc2fbc01b3054d006cc263c01b30687006cc0be401b303d9006cc154c01b303d7006cc230c01b300b3006cc1b0c01b30937006cc1ad401b30335006cc299401b3097f006cc0fc401b30557006cc044c01b306ab006cc0b5c01b3013b006cc1f0c01b3032f02744014e00da005386858014e07c2005381ee8014e17de005381ec8014e0aa60053800a8014e001a005386418014e0ee2005380148014e17da005385f58014e17f6005384068014e0d220053833e8014e0a9a005381eb8014e07b6005381ef8014e08420053806c8014e00a6011b867d8046e17ae011b85ef8046e081e011b82d082c7200a70d0b0029c0f8400a703dd0029c2fbc00a703d90029c0f5c00a70bf30029c2fb400a706730029c1a1c00a70bfb0029c028c00a707310029c320c00a707710029c153400a70beb0029c263c00a706890029c154c00a7010f0029c0b0c00a706650029c014c02370219008dc0f4c02370437008dc2fa40237091d008dc019c023703f5008dc205402370115008dc04f4077d) (ReplayFast.packedGroup 3 0x3f7006cc215c01b30401006cc28a401b30ccd006cc184c01b30aa5006cc165401b30765006cc23f40d8500ad85f6802b607b600ad81ef802b6084200ad82c3802b6190600ad8304802b61a1600ad8339802b617e600ad842c802b60dda00ad85fe802b617d600ad84c7802b60d2200ad833e802b60d0e00ad817c802b607c200ad81ee802b617de00ad81ec802b607ae00ad815f802b6014600ad8166802b600d600ad80c1802b6137200ad85a6802b616c600ad85e1802b617aa00ad864f802b617c200ad8461802b614c605568053c320c014f0bf70053c2fac014f0d0b0053c0f84014f03dd0053c2fbc014f054d0053c007c014f0bed0053c1a1c014f06730053c2fcc014f03d90053c154c014f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6870006c1a24001b067d0006c0ffc001b000d0014c2fec005307710014c00a400ab0bf7002ac1bb400ab00550053c2164014f00a70054c1824015300ad0054c1bd4015300470054c01d4015301050054c1e240153006b0054c153c015302cd0054c02a401b3088d006cc2f0c01b309f3006cc0ae401b301d5006cc074401b301d3006cc1afc01b3) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xbef0006c0f64001b05530006c0f5c001b0c830006c2fb4001b03db0006c0f7c001b04210006c161c001b054d0006c0054001b02f90006c2fac001b0bf30006c19cc001b) (ReplayFast.packedGroup 0 0x6c342c001b03e10006c0f74001b))))))
def a8 : List (Nat × Nat) := [(6,0x1c80c005702b4150080), (41,0x1c507703901800ad04f02400e0021), (53,0x1c509703000e003e01800bc052011), (54,0x17406e035816c07c03b01800bc03400e), (55,0x38a0ff06002b815009f03800c0042011)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3d70014c0f6c005303df0014c1b04005300290053c2784014f06610053c029c015300a9006cc303401b3092b006cc0f9c01b3010f006cc1b0c01b30493006cc30cc01b300d900bac0e5c02eb01ab00bac046c02eb03f500bac165402eb073b00bac08dc02eb023500bac19b402eb01fb00bac137402eb042d00bac10bc02eb02eb00bac0e2c0905011b808a8046e0a0e011b80a38132a021f0d0b0087c0f84021f03dd0087c2fbc021f03d90087c0f5c021f00a90087c277c021f08630087c2fb4021f03db0087c0f7c021f092b0087c3034021f087f0087c1b04021f0beb0087c00a4021f09e10087c19cc021f067d0087c0ffc021f0bf30087c06dc021f085b0087c1a1c021f02f90087c2314021f02050087c2afc021f068f0087c256c021f01e90087c068c021f00550087c1afc021f041d0087c27a4021f0be90087c0ab4021f07330087c2acc021f00f50087c07e4021f03d10087c1e8c021f01f50087c051c021f07510087c0f94021f08550087c1f3c021f08cd0087c222c021f06f90087c08fc080100a9843f802a61a1600a981f0802a607ba00a985f7802a607b200a981eb802a60d8200a985f6802a617d600a98014802a613c200a985f9802a6040a00a98515802a6059a00a980db802a610b600a98339802a60d0e00a9817c802a6118a00a9855f802a60d1200a984ad802a6116200a980548043e0d86010f82498043e1866010f819a8043e0356010f81548043e021e011b82a78046e094e011b84058046e07a2011b82d48046e09ae011b81618046e0582011b80328139a021f0bed0087c342c021f087f0087c1a24021f0beb0087c0f84021f03dd0087c2fbc021f03d90087c0f5c021f06c10087c22c4021f03db0087c0f7c021f06910087c00a4021f06610087c2784021f0bf30087c0814021f0a2b0087c0b34021f085b0087c1a3c021f06870087c0be4021f095b0087c1ce4021f01f70087c2fa4021f08910087c0fdc021f073b0087c0104021f03f50087c1354021f01150087c04e4099500d9843f80366040a00d986858036617da00d983398036617e600d983438036605f200d9846280366186600d981f08036607ba00d985f78036607b200d981eb803660d8600d98014803660d8200d9851580366059a00d985f5803660d1e00d984ad8036607b600d981ef80366185600d984f68036607e200d982a7803660c7600d980fb8036607ea00d9844881cea01530bed0054c342c015306890054c2fac015303e10054c0f7401530bef0054c0f64015303d70054c1b04015308b10054c2784015306730054c2fcc015306870054c0be4015308c50054c2afc015306910054c19f40153095b0054c0f6c015303df0054c1084015301810054c07a401530bd70054c275401530bdf0054c103c015301390054c0634015308630054c1d84015304d50054c23340ae500a785f68029e07b600a781ef8029e001a00a7843f8029e17d600a786858029e0d2200a781f08029e07ba00a785f78029e07b200a782a98029e005200a783308029e07ae00a783608029e13c200a785f98029e040a00a785158029e059a00a780db8029e10b600a783398029e0d0e00a7817c8029e118a00a784ad8029e198600a7841e8029e0d7e00a783618029e066a00a78053802a6181a00a984ef802a607ce00a980548036607e200d98056803660a9e00d9825380366101600d981e880366058600d983a780366188e00d9839480366029e00d980a88036607aa00d9835d80366069a00d984c680366120600d9804680366119a050c8056c342c015b0bed0056c21fc015b06730056c2fcc015b08670056c216c015b06870056c0be4015b08c50056c0814015b0a2b0056c0f84015b01f70056c305c015b08910056c07f4015b07250056c2154015b05970056c0a14015b02330056c0fd4015b06970056c21b4015b03b50056c08e4015b09e90056c215c015b085d0056c0d9c094900a985f6802a617e600a98685802a6145600a98166802a617d600a98347802a605f200a981f0802a607ba00a985f7802a607b200a982a9802a60c7600a98355802a60fa200a982ca802a6026e00a9839c802a614ea0be88053c342c014f03e10053c0f74014f0bef0053c0f64014f03d70053c1afc014f087f0053c2fcc014f02050053c20f4014f06c30053c0c54014f03350053c2fb4014f0a2b0053c0b34014f0beb0053c1a3c014f06890053c1a1c014f02f90053c256c014f03db0053c0f7c014f08b10053c266c014f004d0053c04e4014f0af10053c132c014f0b490053c0c0c014f02e30053c0454014f01110053c22e4014f03d30053c0fd4014f025d0053c1e64014f019d0237400a61a16002981f0800a607ba002985f7800a607b2002981eb800a60d820029843f800a617e6002980db800a610b6002985f6800a60ce600298343800a605f200298462800a6040a0029855f800a617d600298347800a60cfa002984ad800a607b6002981ef800a612ae002984d6800a617d2002982a7800a6002a002984d5800a6005200a784958029e00aa00a783618029e186600a781548029e13e200a781fa8029e0a0e00a780758029e020e052a802ac2fb400ab0d0b002ac19f400ab0beb002ac0f8400ab03dd002ac2fbc00ab03d9002ac0f5c00ab06c1002ac0f6c00ab03df002ac26ac00ab0bf3002ac256c00ab01e9002ac068c00ab06bf002ac107400ab09e9002ac00ec00ab02ad002ac03d40ea1002985f6800a61a160029843f800a60cfa002985f5800a607c2002981ee800a617de002981ec800a607ae00298360800a607b6002981ef800a6040a0029817c800a617e600298339800a610b6002984ab800a60d0e002984d6800a6002a002984d5800a60a9e002985f4800a6118a0029855f800a60d1e00298344800a612b600298592800a602160029809c800a613aa002980c0800a6139a00298361800a609260029864983112002b0d0b000ac0f84002b03dd000ac2fbc002b03d9000ac0f5c002b0cc3000ac20f4002b06bf000ac32640d85) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x29843f800a617e600298685800a6040a00298515800a6059a0029817c800a60ce60029855f800a617d600298347800a60d2200298343800a605ee002984ad800a60562002981f0800a607ba002985f7800a607b2002982a9800a607ae002981ed800a607be00298014802a6057a00a98114802a619be00a984f7802a6115200a984d7802a603c600a9864b802a60cc200a985f4802a60a9e00a98361802a6062a00a9806c802a60152010f86068043e1256010f81f38043e0b62010f808d8043e0e1e010f82ca8043e1012010f833682c0a01b30bed006cc342c01b3067d006cc2fac01b303db006cc0f7c01b30777006cc168417ad00a98685802a607c200a981ee802a617de00a981ec802a607ae00a98361802a617da00a981ed802a607be00a985f5802a60d2200a98330802a60d1e00a98210802a6015200d982ca80366022a00d9808d80366099600d985eb80366081e00d980c682c0a015303390054c342c015303e10054c0f7401530bef0054c0f64015303d70054c1b0c015303150054c2fb401530beb0054c1a3c015306890054c0bdc015300a70054c2754015304c90054c031c0af500a783618029e026e00a7809a8029e0c3a0b0c8014c003400530bed0014c21fc00530bf30014c342c005302050014c28ac005302cd0014c19cc005306870014c0be4005308c50014c2afc00530beb0014c1a3c005306910014c0bdc0053095b0014c0f84005303dd0014c2fbc005303d90014c154c0053) (ReplayFast.packedGroup 0 0x298006800a617da))))
def a9 : List (Nat × Nat) := [(10,0xe4070835019e0c506002e816c0b0056824409e01f), (20,0x72030015a0a804882000e2030), (42,0x7141c00d006002c015a0a104f026412208e04001840a003b), (83,0x2e815502e209c04c0134076037014808003a004), (86,0x7c83901c20c005b82bc15a091), (108,0x1c507f038018005f), (141,0x4001c40dc06102f014009e04901800a4040019)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x37f0056c051c015b09cf0056c0b9c099d005586858015607c2005581ee8015617de005581ec8015607ae005585f68015607b6005581ef8015612560055843f8015617e6005580db8015610b600558339801560d0e0055817c80156118a0055810280156157e005585f5801560d1e005584ad8015603d2005580d18015600aa00ad835f802b6083a00ad84f4802b617d200ad8156802b60e6600ad807a802b60c6600ad80fc802b607a200ad80fa802b60ea200ad85fc802b610aa00ad815c802b6111600ad84c881be201530bed0054c0f6c015303df0054c21fc01530beb0054c342c015306910054c1984015303e10054c0f7401530bef0054c0f64015303d70054c1b04015309e10054c2fcc015302050054c28ac015302cd0054c06dc0153085b0054c19cc015306870054c0be4015308c50054c2afc0153067d0054c1a240153095b0054c22c4015300a90056c1b0c015b04930056c30cc015b03350056c06ac015b02a90056c02b401d7054f0075c129c01d7080b0075c0f4401d705a90075c1b7c01d702c30075c0b0401d700650275402b617da00ad8685802b610fe00ad8344802b617d600ad8458802b617e600ad8102802b6145600ad8166802b610b600ad8347802b60d0e00ad817c802b612b600ad81f0802b607ba00ad839c802b603ee00ad860b802b617d200ad8448802b6058a00ad80fe802b607ee00ad839d802b610aa00ad8020802b607ea00ad8170802b609aa00ad804e802b6021600ad809c802b6088a00ad8283802b6099e00ad81a881f7201530bed0054c342c0153087f0054c1a2401530beb0054c0f84015303dd0054c2fbc015303d90054c0f5c015306c10054c22c4015309e10054c2fcc015302050054c28ac015302cd0054c06dc0153085b0054c19cc015306870054c0be4015308c50054c2afc015306910054c256c015303db0054c0f7c015304210054c0604015301e90054c2f5c01530bdf0054c103c015306bf0054c1074015308630054c06b4015307330054c0694015306970054c0fdc01530a6b0054c00e40153054f0054c129c0153075d0054c0f440153017f0054c07d4015305bf032e4016617da005981ed8016607be005980068016610fe005985f5801661a160059834880166010a005983308016607c2005981ee8016617de005981ec8016607ae005983608016613c2005980148016617e6005981028016614560059816680166036e0059842d801660ce60059817c8016612b6005982a98016619860059841e801660d860059819a8016600b200a98606802a613be00a981f3802a6010e00a982a7802a6094e00a98405802a607a200a98161802a60e9e00a98623802a60e5200a980a7802a602a200a981ea802a60d7600a981a6802a6131a00a98481802a6011a00a9846680f1a010f0d0b0043c0f84010f03dd0043c2fbc010f03d90043c0f5c010f087f0043c2fcc010f02050043c20f4010f06c30043c2fb4010f06730043c0be4010f0cc30043c1afc010f08670043c28ac010f02cd0043c06dc010f085b0043c1a1c010f08c50043c320c010f07390043c07dc010f0c170043c02b4010f0be90043c2244010f01fd0043c1c94010f08550043c08cc010f086d0043c021c015302cf0054c1a5c015304610054c08e4015307f3042b4021e17e6008785f58021e1a16008781f08021e17da008781fa8021e0b2a008780578021e056a07aa802cc342c00b303e1002cc0f7400b30bef002cc0f6400b303d7002cc21fc00b30bf3002cc081400b3083d002cc1b0c00b30335002cc2fb400b30673002cc0be400b30cc3002cc1afc00b30315002cc1b0400b3005d002cc28ac00b302cd002cc2fac00b3068f002cc1a2400b3095b002cc237c00b308b1002cc266c00b3004f002cc013400b3008d002cc027400b30139002cc2bc400b304cf002cc00e400b300a9002cc153c00b3080b002cc29e400b308e7002cc165400b300590043c149c010f03270043402a61a1600a981f0802a607ba00a985f7802a607b200a981eb802a610fe00a985f9802a6040a00a9841e802a60d8600a985f6802a60ce600a9817c802a6198600a9835f802a605be00a98515802a6059a00a9842d802a60d2200a9833e802a60d0e00a9839c802a6182e00a985f4802a6058a00a980fe802a60ee600a9853a802a6088a00a9842a802a6069200a980b3802a6084a00a981ac802a606a200a981708105a010b0d0b0042c0f84010b03dd0042c2fbc010b03d90042c0f5c010b06c10042c0034010b087f0042c2fcc010b01b70042c216c010b0bed0042c19cc010b06870042c0be4010b08c50042c0814010b0abf0042c2fac010b068f0042c19f4010b095b0042c0f6c010b03df0042c255c010b09ad0042c2fa4010b054f0042c0054010b09ab0042c02140153092b0054c0154015306c30054c30cc015302a90054c27c4015303f50054c141c015300eb0054c041c0a55008585f6802161a16008580068021610fe0085833e8021617d6008581f08021607ba008585f78021607b2008581eb802160d82008581ed8021607be008581028021605f2008585f9802160ce60085842d8021612ae0085834380216135a0085800a802161356008582a9802160a9e008581998021617d2008581928021610c2008580148021600ba0085851580216059a008580db80216118a0085855f802160d12008584ad8021611620085859280216009e0085804680216027200858054802160d860085861980216101600858565802160552008584f8802160c8e008580428043e07a6010f81fa8043e116e010f816b8043e01d6010f81a18043e05d6010f81b58043e0aa2010f82528103201530d0b0054c0f84015303dd0054c2fbc015303d90054c0f5c015306c10054c2fb4015306910054c2fcc01530beb0054c0bdc0153095b0054c0f6c015303df0054c1084015301810054c07a4015301a30054c2f7c0153040f0054c1afc0153041d0054c27a4015308630054c109c0153003b0054c0ab4015306af0054c030c0cfd) (ReplayFast.packedGroup 3 0x558347801560d22005584ad8015607ae005581ed8015607be0055836080156010a005584f0801560cc20055802c801560152005586068015612560055802a802b60d8600ad8249802b6186600ad815d802b6035600ad8154802b60f7200ad81f8802b6015a00eb8253803ae03f200eb81e8803ae0b5200eb8216803ae06d200eb83f0803ae071600eb8388803ae0e3200eb811a8120a015b087f0056c2fcc015b085b0056c2fb4015b0d0b0056c0814015b0a2b0056c2fac015b068f0056c1a1c015b095b0056c0b1c015b03e10056c0f74015b0bef0056c0f64015b044f0056c07dc015b0c170056c2244015b01fd0056c1c94015b073b0056c2154015b03670056c0fd4015b05690056c141c015b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3db002cc0f7c00b30421002cc031c00b300c3002cc2be400b304b5002cc2f5c00b3040f002cc05f41605005586858015607c2005581ee8015617de005581ec801560aa6005580148015600ba005580068015610fe005585f980156036e0055842d8015617da00558339801560d0e0055817c80156118a0055810280156157e005585158015617d6) (ReplayFast.packedGroup 0 0x2cc0ce400b30315002cc2fb400b3))))
def a10 : List (Nat × Nat) := [(42,0x72030015a0a804f0244100071), (44,0xfe070030010006e03681900bc050026811407c03b01b808003a019), (67,0xe4070830016e0af05682a012201f)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbed0053c0f6c014f03df0053c1084014f05870053c2a3c014f0bff0053c3294014f0b3d0053c0de4014f01af0053c0a9c014f05350053c1154014f02b90053c1b74014f07f10053c0194014f00e70053c2384014f03fd0053c2e1c15ad008585f68021607b600858685802160812008581f4802160666008584158021607d6008581f08021607ba008585f78021607b2008581eb8021607be0085844980216071e0085835f80216010a00a78053802b6181a00ad8518802b60eae00ad81f3802b6022600ad85c3802b6172200ad80a4802b607fa00ad8174802b609c600ad8008802b602aa00ad80ab802b6031e00ad80ae802b60f420a108053c0fb4014f003b0053c342c014f03e10053c0f74014f0bef0053c0f64014f03d70053c2394014f06e50053c20ac014f03e90053c01fc014f0bed0053c0f6c014f03df0053c1084014f05870053c029c015b02a70056c1154015b00a90056c011c015b004b0056c05e4015b005f0056c054c015b04c70056c2824015b08f30056c1554015b0a310056c1d9c015b09730056c15ac175d00a98261802a6097e00a9800082dca014f06e50053c0fbc014f01f90053c1b8c014f03ed0053c0fac014f03e90053c01fc014f0bed0053c0f6c014f03df0053c1084014f05870053c2e3c014f08870053c2b5c014f02c30053c07c4014f01130053c1c94014f02ab0053c168c014f04770053c018c014f006505044021617da008581ed802161a16008582048021607de008580fc802160dc6008581f58021607c2008580748021601ce008586888021607ea008581fe80216110e00858535802161232008580f9802160e5a008581338021610ca087a802cc342c00b303e1002cc0f7400b30bef002cc0f6400b303d7002cc00a400b30939002cc1b0400b306e5002cc0fb400b303eb002cc0fa400b30553002cc2fec00b3007f002cc003400b30bed002cc0f6c00b303df002cc25ac00b30041002cc303400b309df002cc282c00b30a07002cc2fe400b30a31002cc218c00b3035b002cc044c00b300590042c1024010b00e10042c0074010b0aff0042c1b0c010b08930042c1afc010b003b0042c0214014f03c70053c25d4014f00810053c020c014f03d50053c1934014f031d035d402160226008581f4802160666008581f680216009e0085809c8021602ae0085830f802160a6200858678802160d360546802cc342c00b303e1002cc0f7400b30bef002cc0f6400b30553002cc0f5c00b30029002cc24e400b3000d002cc010400b30c0d002cc28c400b30113002cc277c00b30863002cc25ac00b30bf9002cc21bc00b306c1002cc0fbc00b301f9002cc0e5400b303e9002cc0ccc00b306e3002cc0fb400b303eb002cc2fec00b3007f002cc09cc00b30055002cc0abc00b30727002cc0164010b06c30042c24dc010b06db0042c1e2c010b0a9b0042c2ffc010b02eb0042c0de4010b01af0042c1204010b0215029a4016607d2005981f58016607de005983718016603f2005981398016600aa005980dc801660e4e005981578016610de0059854b8016606b6005984b5801661a16005981f08016607ba005985f78016607b2005981eb8016611ca00598360801660dca005981ca801661056005981f68016617da005981ed8016607be005984498016618aa0059835f801660a1e005981cd8016605aa005982888016610a20059837e8016610aa0059817780166053a005981708016603e6005984b880166104a005980ab8016602da0059830f801660d36005983658151a00830d0b0020c0f84008303dd0020c2fbc008303d90020c0f5c008309390020c1b04008306e50020c0fbc008301f90020c0fb4008303e90020c154c00830bfb0020c01fc00830bed0020c0f6c008300590020c1024008300e10020c00740083005d0020c1b0c008309370020c202c008306830020c1fc400830041063c401761a16005d81f08017607ba005d85fd8017617de005d81ec8017607ae005d83608017617da005d81ed801760812005d800e801761272005d8372801760dc6005d84158017607de005d81f68017607d6005d81f4801761126005d835f801760076005d82f58017600ba008580238021600960085850480216148a008581e3802160556008582aa8021605ba0085815a8021605660085802a802160eb6008581b280f2200bb056d002ec2dcc097d00598437801661a16005981f08016607ba005985f78016607b2005981eb80166127200598360801660dca005981f78016603f2005981ca801660dc6005981f68016607d6005981f4801660aa6005985fd8016600fe005985f68016607b6005981398016600aa00598157801660e4e0059802c80176126e005d8547801761016005d85ff8017606f2005d80d7801760a6a005d815c80176042a005d83f8801760902005d807380176142a03fc802cc0fa400b303eb002cc0fbc00b306e3002cc07e400b30273002cc015400b301b9002cc1c9c00b302af002cc21bc00b30a97002cc25ac00b30d0b002cc0f8400b303dd002cc2fbc00b303d9002cc0f5c00b308e5002cc1b0400b306e5002cc0e5400b303ed002cc01fc00b30893002cc1afc00b3003b002cc315400b30d11002cc143c00b3039b002cc144400b30851002cc1bf400b30855002cc0a7400b301f3002cc25c400b307f1002cc209400b30001002cc012c00b30b73025f4015610de005585648015616ce0055814a812020053000d0014c342c005303e10014c0f7400530bef0014c0f64005305530014c0f5c00530bed0014c0f6c005303df0014c0ac40053087f0014c256c005302050014c0bdc005302f90014c2fac00530bf30014c19cc005306870014c1a24005306910014c1a3c00530a2b0014c2afc005302cd0014c00a400ab005d002ac015400b302bd002cc08a400b30cdf002cc27bc00b308a9002cc26bc00b301e3002cc1f9c00b30c97002cc198400b300d9002cc2fa400b3054f002cc1b0c00b303fd002cc0164010b06af0042c051c010b00a70042c14241255) (ReplayFast.packedGroup 3 0xad8094802b6020600ad8542802b602fe05e48053c1b94014f004b0053c017c014f01530053c142c014f03c70053c23cc177d0085802c802161a16008581f08021607ba008585f78021607b2008581eb8021600520085849c8021611ca008583608021607d2008582a98021617f60085803f80216001a008585f68021607b60085820480216010a00a783618029e126e00a784058029e014e00ad8606802b6146200ad81f3802b6022600ad80a4802b60db600ad84fe802b60be200ad8198802b600c20a9c8053c342c014f03e10053c0f74014f0bef0053c0f64014f03d70053c1b0c014f09390053c1b94014f03ef0053c0e54014f03e90053c0ccc014f06e30053c0fac014f0bfb0053c01fc014f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3db002cc0f7c00b30939002cc0164010b00850056c0384015b00a70056c2ffc015b08930056c1b0c015b0b010056c23e4015b097304784029e003a00a780708029e1a1600a781f08029e07ba00a785f78029e07b200a781eb8029e11ca00a783728029e07da00a781f48029e00fe00a7801d8029e014e00ad8054802b6181a00ad8518802b607ce) (ReplayFast.packedGroup 1 0xb30d0b002cc0f8400b303dd002cc2fbc00b303d9002cc0f5c00b306c1002cc1b9400b303e9002cc154c00b30029002cc2fec00b3007f002cc2fb400b3))))
def a11 : List (Nat × Nat) := [(20,0x3901800ad0540244100071), (32,0x2aa07101fe0e4070830015e0ad0540278120071), (42,0x1fe0e406f02f81760b705782a811c037), (44,0x1c407203841800ad0540278100071), (46,0x15503880ff072038419c0c005782a813c0990480140060029), (83,0xe203f81c20c004001c409e029010007c03a011), (84,0x5540880140060029010007402200e)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x151813f82d9a027300fd009cc0afc027302bb009cc0adc0273001d009cc0384027303e9009cc0ccc027303eb009cc01fc02730d0b009cc0f8402730bed009cc0f6c027303df009cc053c0273004b009cc01940273010b009cc04e402a3015700a8c176c02a30a9100a8c283c02a303f500a8c0ff402a30b3b01f84053e01fa014f815f8053e003a014f83728053e1056014f81f78053e07da014f81f48053e1a16014f81f08053e07ba014f85f68053e07b6014f81ef8053e14ae014f83508053e1802014f804a8053e0c06014f857d8053e1686014f80b9816ca026f0107009bc0afc026f03ef009bc07e4026f0395009bc20b4026f0b5f009bc342c026f03e1009bc0f74026f0bfb009bc2fbc026f03d9009bc0f5c026f06c1009bc2fb4026f03db009bc1024026f001d009bc1b8c026f03eb009bc053c026f037b009bc23a4026f01af009bc2d84026f0b67009bc09fc026f0d23009bc04dc02a303fd00a8c012c14a9014f85af8053e06ea014f800e8053e07de014f80fc8053e072a014f81f58053e17da014f81ed8053e07be014f817d8053e029e0151802580546021e0151809b8054611a20151856f815aa029f038f00a7c342c029f03e100a7c2fb4029f05db00a7c130c029f056d00a7c15c4029f03f500a7c0aa4029f03d300a7c207c029f01bf0236404de10de01378372804de0dc6013781f7804de07da013781f5804de07d201378641804de17da013781ed804de07be01378418804de021e0137816e804de01fa01378538804de152e0137802a804de0a960137816a804de093a01378101804de0b3204428087c0074021f06e50087c0fa4021f03330087c0fb4021f03eb0087c2c94021f05670087c0c04021f03230087c15c4021f00810087c017c0c9d010781ba8041e07d6010781c78041e07de010780fc8041e072a010783718041e07d2010783fa8041e11d2010780d78041e00aa0107824c8041e148608708056c342c015b03e10056c0f74015b0bfb0056c2fbc015b03d90056c0f5c015b06c10056c0074015b06e50056c0fb4015b0bed0056c0f6c015b03df0056c1afc015b07ff0056c119c015b003b0056c0214015b092b0056c03f4015b06a10056c0f34015b004b0056c042c015b02d70056c130c015b03b90056c0aa4015b00f70056c258c17f1008581f68021600760085800e802160dca008584158021607d20085805480216008e008580258021611de0085850480216063605548027c0034009f00590027c2e64009f086f0027c0fbc009f03950027c1b8c009f044b0027c0fb4009f03eb0027c0fa4009f00290027c342c009f03e10027c0f74009f0bef0027c0f64009f05530027c320c009f004f0042c1254010b00850056c33cc015b0b690056c2cf4015b049d0056c0de4015b01af0056c1cbc015b04990056c126c015b02150056c0e7c015b047d0056c08241689008586858021607c2008581ee8021617de008581ec8021607ae008581f48021610160085836180216010a00ad8360802b60aa600ad8199802b607da00ad85fd802b617da00ad81ed802b607be00ad835f802b619de00ad848a802b6151e00ad818a802b6007600ad85fc802b6009200ad83ca824aa009f0b990027c21bc009f03ef0027c0e54009f06e30027c20ac009f044b0027c0fb4009f03eb0027c342c009f03e10027c0f74009f0bfb0027c01fc009f0bef0027c0f64009f03d70027c320c009f0bed0027c0f6c009f03df0027c0e3c009f00ad0027c03d4009f0c0d0027c24ac009f004f0083c33cc020f0b690083c2cf4020f0b410083c2924020f0bf90083c1274020f03f10083c0ba4020f02150083c044c020f047d0083c2aec020f0a1501fe4013e1a16004f81f08013e07ba004f85f78013e07b2004f81eb8013e17da004f81ed8013e07be004f85fd8013e00fe004f85cc8013e015a004f807a8013e1256004f84758013e140e004f85058013e13be004f815b8013e010a004f84378013e0d82004f81f78013e03f2004f81ca8013e07d2004f81998013e0dc6004f84158013e07da004f81f58013e0d7e004f82338013e19de004f85fc8013e01d6004f807b8013e06c2004f862a8013e06ee004f80838013e055e004f80878013e009e01378032804de02160137809c804de02ae013780b6804de0c3e0137821a804de0caa01378482804de09da01378281804de141e0137820a804de0c5e04f28087c0fac021f038f0087c1b94021f03ef0087c0fb4021f0c830087c2094021f05e30087c0ad4021f02dd0087c1134021f0a970087c0a2c0939010783718041e07de010781f58041e07d2010785b38041e00aa0107828a8214201eb0085007ac21bc01eb0d0b007ac0f8401eb03dd007ac2fbc01eb03d9007ac0f5c01eb06c1007ac1b8c01eb044b007ac0fbc01eb03ed007ac0fac01eb03e9007ac2fec01eb0c83007ac03d4020f0cf30083c0dd4020f0b690083c2cf4020f0b410083c1274020f0d150083c0a9c020f037b0083c06bc020f0a970083c0e84020f04550083c0b74020f04910083c2914020f02a90083c012c098500f581f5803d6071e00f58042803d610de00f58685803d607c200f581ee803d617de00f581ec803d607ae00f58360803d60dca00f581f7803d603f200f58371803d607da00f581f4803d617f600f58641803d60d7e00f58233803d619de00f58075803d6054e00f581bb803d608aa00f58054803d6009600f58522803d6104a00f5816e803d6056a00f5854b803d612aa00f58226803d6093a00f5814b821d201d7086f0075c320c01d707270075c284c01d70ac90075c2d9c01d700550075c082c01d702950075c218401d7047d0075c181c093900ad81f7802b603f200ad8371802b607d600ad8685802b617da00ad81ed802b601ce00ad8688802b607fa00ad8393802b60c1a0b668042c1b8c010b044b0042c0fbc010b03eb0042c342c010b03e10042c0f74010b02bf0042c1ffc010b07f90042c33cc010b07f50042c2da4010b0b410042c143c010b01af0042c0e7c0891) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x5981ee8016617de005981ec801660052005980278016611320059849b8016607ae005983618016612720059815e8016611820059843b8016607da005981f58016607d2005982a98016617f60059803f80166001a005985f68016607b6005982048016610b60059866a8016603760059813a801660586005981058016603e600598669801660db20059842a8016605720059802c8041e020e013985c3804e607fa01398378804e6002201398023812ca020f0d0b0083c0f84020f03dd0083c2fbc020f03d90083c154c020f0bfb0083c01fc020f0bed0083c0f6c020f03df0083c1084020f05870083c349c15ad005985f68016607b600598685801660812005981698016601ce0059812780166047603fc8027c0fa4009f0d0b0027c0f84009f03dd0027c2fbc009f03d90027c154c009f00290027c2fec009f007f0027c0034009f03d70027c2fb4009f03db0027c0f7c009f06c10027c1b94009f00590027c013c020f04090083c0384020f0107009cc1fe4027306c3009cc2c04027308f9009cc0c6414e1010786858041e07c2010781ee8041e17f6010785f68041e07b6010782048041e01c2010785cc8041e17de010781ec8041e07ae010783608041e07de010780fc8041e072a010783718041e07d60107803f8041e07be010780568041e020e0139809b804e6181a013984ef804e6141601398503804e611d601398495804e60272015185fc8054615be015181bd8054611d2015180d78054616c2) (ReplayFast.packedGroup 0 0x5986858016607c2))))
def a12 : List (Nat × Nat) := [(39,0xe203901800ad0540278100071), (44,0x1c407203841800ad05402000e204e), (66,0x35795503880e0028013c060029010007c03a011), (86,0x1c4070030015a09e04e0264120080028013c060029), (117,0x3fc1f80e4070033c1800be05d82dc15e0aa0500264108037), (122,0x15503880ff072038019e0c005782b413c0990480140060029), (135,0x155038811e02f014009e030014808003e011), (155,0x2aa07101fe0e407003381800af056827813a0990480140060029), (167,0x38811e060028410007d030814009e01f00e0060022004)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbeb00bec1a3c02fb068900bec01fc02fb03d700bec320c02fb022900bec336c02fb089500bec26f402fb0b2300bec080402fb06bf00bec29cc02fb02c300bec05d402fb068d00bec017c02fb013300bec1ae402fb03f1051f405d600fe01758068805d60afa01758077805d607e20c0c80a1c342c02870bed00a1c19cc02870bf300a1c219c02870beb00a1c1a3c0287068700a1c01fc028703e100a1c0f7402870bef00a1c0f64028703d700a1c320c02870a2300a1c2abc028701e500a1c2bac0287016900a1c322c0287049700a1c1afc0287013300a1c050c02eb07d700bac155c02eb03f500bac0b5c02eb000700bac045402eb0c1b00bac032c09ed00998006802660032009985f98026610b6009986858026617da009985f5802660d1e00998348802660d1200998343802660ce60099817c8026607c2009981ee8026617de009981ec802660aa6009980148026617f60099803f8026607ae009981ed8026607be0099836080266193a0099804c805d60cc2017580ba805f60ff2017d8361805f6198e017d8341805f60266017d8265805f61032017d808a8165202eb0d0b00bac2fb402eb068700bac19cc02eb0bf300bac0be402eb007f00bac0f8402eb03dd00bac2fbc02eb03d900bac0f5c02eb0cc500bac05a402eb013300bac060c02eb01eb0657405a617da016981ed805a607be016985f5805a61a1601698348805a60cc201698347805a600fe016981f0805a6099601698355805a605c60169808a805a607ea016982ca805a614420169835e805a6072605ba804cc2fb401330d0b004cc006401330689004cc00a401330beb004cc3274013303e1004cc0f7401330bef004cc0f64013303d7004cc1b0401330673004cc2fcc01330867004cc1a1c013302f9004cc230c0133068f004cc1a4401330553004cc2fec0133007f004cc0034013303db004cc0f7c01330169004cc1fe4013306c3004cc24dc01330683004cc026402eb003700bac017c02eb013300bac05d402fb054f00bec2bfc02fb052b00bec044c02fb011500bec0b5c02fb059500bec1d8c02fb0c8b0510405d61a16017585f6805d6003201758339805d617e601758433805d6001a0175842d805d60d0e017585f5805d607c2017581ee805d617de017581ec805d60aa601758014805d617f60175803f805d6190601758112805d6135a0175844a805d6146a01758100805d6147e017581f8805d6110e0175816181ae202d30d0b00b4c0f8402d303dd00b4c2fbc02d303d900b4c0f5c02d306c100b4c2fcc02d3085b00b4c2fb402d3068700b4c19cc02d302f900b4c2fec02d3004f00b4c026402d301eb06574026617da00998685802660d12009985f580266193a009981f08026607ba009985f78026607b2009981eb802660d820099833e8026617f60099803f8026607b6009981ef802660d7e009980ba802660a9e009980c18026600960099802f802660136009980998026602d2009980be80266059a0099810f80266147a009985f4802661852009981928026606720099801d802660f9e0099804c8067606b2086280bec342c02fb0bed00bec1a1c02fb067300bec2fcc02fb007f00bec28ac02fb089500bec26f402fb020100bec221c02fb02c300bec05f4033b0c0d00cec2fe4033b03f100cec0d6c033b011300cec1594033b0ca902ca4060e17d6018386858060e17da018382ed8060e18f6059480bec2fac02fb007f00bec342c02fb0c8300bec2fb402fb06f500bec012c02fb013300bec28fc02fb0a4100bec0fc402fb075d00bec044c02fb003900b9405d61a16017581f0805d607ba017585f7805d607b2017581eb805d60d82017585f6805d60ce6017585f9805d610ce01758343805d60e4e0175842d805d617d6017585fd805d600fe017581ed805d607be01758112805d6135a0175844a805d6146a01758100805d616ce01758443805d605ca01758161805d603e201758392805d60556017580ae805d617d2017580b3805d602e6017585fc805d618fa017582ca805d60c8a0175802f8159202e70beb00b9c342c02e70bed00b9c1bd402e705a300b9c017c08ed01678088822e202bb037d03c94013e057e004f80288013e195e06be800cc342c003303e1000cc0f7400330029000cc2fec0033000d000cc2fbc003303d9000cc320c00330bed000cc0f6c003303eb000cc0fbc003306e3000cc0e54003301f9000cc013c0033001900aec2e6402bb086f00aec237402bb005900aec24dc02bb010700aec102402bb012900aec054402bb0bff00aec2e4c02bb058100aec073402bb0a1700aec214402bb0b6700aec076c02bb01d900aec213c167d01518070805461a16015181f08054607ba015185f78054607b2015181eb805460d86015181bd80546054e015181f78054603f2015182a98054607d201518199805460dc6015181f58054600fe0151816480546058e015185f68054607b6015181ef8054617020151804080546125601518157805461706015185b38054603620d228094c0fbc02530d0b0094c0f84025303dd0094c0afc0253058105bb4041e10de010786438321200b3086f002cc1b8c00b3044b002cc0fbc00b303eb002cc320c00b30897002cc072400b3038f002cc2cdc00b30a17002cc083c00b301f3002cc215400b30851002cc0a5400b301d704aa40066009e0019815e80066001a001981f78006603f2001983718006607d6001981f4800661a16001981f08006607ba001985f78006607b2001982a9800660052001985fd8006600fe001981eb800661132001984608006612720019836180066126e0019802c8006601c20019804080066055e0019800c8041e002e01078083804a6027201298606804a61462012981f3804a60226012980948054602920151836d8054609960151809d817c202730b73009cc31e409650107813b80152010303d70040c1b0c010303150040c154c010303e90040c0ccc010303ed0040c0fac010307a70040c1a34010305af0040c00dc0103005f0040c02041299) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x19d8532806760a9e019d85878067617d2019d84bf806760e12019d81928067604de019d82ab80676002e019d80ba80676055a019d81238067609be019d81fe806760266081880bac0e5c02eb02f900bac342c02eb0bed00bac126c02eb043300bac0e2402eb01cf00bac2d8402eb093500bac09140d2d001786858005e07c2001781ee8005e17de001782a78005e07b2001781eb8005e0d860017819a8005e019e0017800b805d60afa017580ba80676181a019d818f806760e7a08b480bec342c02fb03e100bec0f7402fb0bef00bec0f6402fb002900bec154c02fb000d00bec2fec02fb001900bec2fcc02fb0bed00bec1a1c02fb067300bec0be402fb08c300bec026402fb014300bec24dc02fb) (ReplayFast.packedGroup 2 0x67617da019d81ed8067607be019d85f5806761a16019d8348806760cc2019d80a1806760ce6019d85f98067610ce019d8343806760e4e019d8347806760d12019d817c8067600fe019d81f08067607ba019d85f78067607b2019d81eb806761906019d815f806760146019d835a80676059a019d811180676043a))))
def a13 : List (Nat × Nat) := [(11,0x1fc0f8067830016c09804001c40dc05002780f8064029008803c010004), (12,0x7101c80c005682a0100071), (39,0x5d007703901c20d4067831415a099042008403e011), (44,0x1c407f83901c00c005e02bc13e099), (64,0x17e03880a804c014006002000e804401c008), (76,0x7203841800ad0540278100071), (131,0x1c407f83901c00cf06002bc13e090), (148,0x7101800ad04f8214042011), (156,0x2aa07100a0030014808003a0190088028010006), (161,0x7141c20d006002bc13e09904001c4052011), (168,0xe203fc1c80e006002bc15a0a804c02140e204f0100074022008), (174,0x7141fe0eb05f02ec16e0ad), (179,0xd5e0f803881a80d2029), (180,0x38a17007f038418009904001c4052011), (185,0xaa81c506001a0060029013008002200a), (186,0xe283841b80d9065830015e0ad050027c13a08c), (190,0x7f83901c20c005682a0100071), (193,0x1c50880300138030014808002200e), (206,0x7141fc0ee07083401800af056827c1000710148084022008)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3750000c000401e703d50079c2f4401e706bd0079c0e4c01e700cb0079c1a5c01e702610079c303c01e705370079c153c01e709070079c0fdc01e70b030079c160c17d100cb81388260a017b0019005ec2fac017b0017005ec2fb4017b0d0b005ec19f4017b03db005ec0f7c017b03e1005ec0f74017b0bef005ec0f64017b03d7005ec1b04017b09ab005ec1a24017b0029005ec3274017b000d005ec2fcc017b085b005ec1a3c017b0691005ec19cc017b02f7005ec154c017b0bfb005ec01fc017b00bd0065c02fc019703750065c032c01e703930079c340401e700d30079c012c01e7005f0079c041401e701330079c275401e703b90079c0b6c01e700f70079c03cc024700c30091c1c6c024703e50091c25bc0af100f781cb803de17d600f7803f803de1a1600f781f0803de07ba00f785f7803de17da00f781ed803de0b2a00f781fe803de022a00f782b2803de036600f783ba803de0e9200f78161803de057200f78173803de0d4200f783ae803de09b200f785b0803de059a00f782a7803de056a00f781bf8083201a703930069c2fcc01a70d0b0069c2fb401a706730069c218401a70beb0069c19f401a703db0069c0f7c01a709ab0069c1a3c01a7007f0069c0f8401a703dd0069c2fbc01a703d90069c0f5c01a706450069c130c01a706f50069c0fd401a705950069c0aa401a7092b0069c2fe401a702610069c11b401a70a910069c297401a702b50069c042c01a702ef0069c186c01a702cd038e4032e17d600cb85f68032e1a1600cb833e8032e07b600cb81ef8032e135600cb83478032e0d2200cb817b8032e00fe00cb80658034e020a00d380998034e02a600d384ea8034e077200d38069803de19ea00f781fe803de144200f7806181e1a01a70d0b0069c2fb401a70beb0069c1a3c01a706910069c320c01a703db0069c0f7c01a709c30069c28fc01a70b9b0069c048c01a701270069c0fc401a701670069c1ba401a70337028c4032e1a1600cb85f68032e17d600cb83478032e05ee00cb803f8032e07c200cb81ee8032e17de00cb81ec8032e07ae00cb81ed8032e07be00cb83228032e0dea00cb825f8032e0b2a00cb86068032e125600cb80638032e018a00cb81f88032e078a00cb80a381e1a017f0d0b005fc2fb4017f0beb005fc1a3c017f0673005fc2fcc017f007f005fc0f84017f03dd005fc2fbc017f03d9005fc0f5c017f06bf005fc060c017f0105005fc04cc017f0a29005fc2754017f056b005fc0ee4017f0a2d005fc03dc017f03f1005fc340407c900bd815b802f6003200bd85f5802f6002e00bd85f6802f61a1600bd833e802f607b600bd81ef802f607c200bd81ee802f617de00bd81ec802f607ae00bd8360802f6135600bd8344802f6005200bd864e802f60d0e00bd8339802f617e600bd85fd802f6001a00bd82a9802f6057e00bd867b802f600a200bd835f802f6072e00bd81ba802f6000200bd85e8802f6072600bd8680802f6013200bd80d3802f6036600bd839f802f617ce0696804cc0e4c01330375004cc173c013306ff004cc21d401330473004cc0f040ba1000185f68000607b6000181ef80006084200018207800061a16000183488000617d6000185ef8000610c6000182138000600fe000184ea8000602be000180a28000607c2000181ee8000617de000181ec8000607ae00018495800060d1e0001833e800060d1200018343800060ce6000180898000601320001800380006000200bd82d1802f607ea00bd82ca802f607a600bd805e802fe181e00bf84c2802fe01a600bf82a7802fe05b200bf82b9802fe029a00bf81a0811d201330113004cc0cdc01330bed004cc0f6c013303df004cc10840133040f004cc342c01330691004cc2fac01330bdf004cc218c01330427004cc0dd401330397004cc01fc013309d5004cc057c01330145004cc04ec01330133004cc0f84013303dd004cc2fbc013303d9004cc0f5c0133092b004cc19cc0133067d004cc0ffc0133068f004cc0be4013304df004cc17c4013300ef004cc13a4013302ad004cc0d3c013302c1004cc173c013306ff004cc1f7401330b61004cc152c013300bf004cc0924013300d3004cc0ff40133030502c54005e0032001785f98005e001a001786858005e17da001783438005e0e4e0017842d8005e17d6001783478005e0d22001783448005e0ce60017817c8005e07c2001781ee8005e17de001781ec8005e0aa6001780148005e17f60017803f8005e07ae001786418005e07b6001781ef8005e1186001784338005e0132001780a18005e0d860017849b8005e02fa001783308005e033a001780658005e0576001785328005e03c2001782c68005e16460017852c8005e12fe001785f48005e059a001782a78005e161e001781378005e0aae001781928005e0e120017816b8005e02ea0017800b8068615b201a1847d80686048e01a1808980686026601a1851080ff201970bed0065c0f6c019703df0065c2fac01970d0b0065c1a44019706610065c0f84019703dd0065c2fbc019703d90065c154c019703d70065c1b0c019703350065c1a3c019702f70065c01fc019706bf0065c0c54019700cb00d0c1a340343004700d0c00dc0343013300d0c132c03430b4900d0c1c4c0343011500d0c04440343016700d0c15e40343059500d0c1af4034306d100d0c0f9c034300c300d0c2d3c03430a8705f44032e1a1600cb81f08032e07ba00cb85f78032e07b200cb81eb8032e0d7e00cb82a98032e0d8600cb819a8032e17da00cb85f58032e0d1e00cb83448032e00fe00cb82be8032e019601a1800880686121a01a1825980686061e01a1802f806860e5201a182c7806860d7603d48065c2fac01970bed0065c342c019706890065c15f401970c0d0065c2fcc019700cb00d0c19cc0343086700d0c1a3c034303e100d0c0f7403430bef00d0c0f640343055300d0c01fc034303db00d0c1654034303fd00d0c23f40343011500d0c0fc40343067100d0c1af403430c8b00d0c0b5c0a71) (ReplayFast.packedGroup 3 0xbef0062c0f64018b03d70062c1914018b06f50062c12fc018b05950062c24ac018b00c70062c031401e703b70079c051c128100718685801c617da007185f5801c60d1e0071803f801c607c2007181ee801c617de007181ec801c607ae0071835f801c6030600718099801c613aa00718265801c6118e0071808a8165200030bed0000c0f6c000303df0000c2fac00030d0b0000c1a44000306610000c19f4000303e10000c0f7400030bef0000c0f64000303d70000c1b04000309ab0000c1a2400030c9d0000c1a1c000306730000c0be400030bfb0000c01fc000304210000c0afc00030cf70000c0144000300710000c27540003092b0000c103c00030be30000c1afc0003018d0000c1aec0003))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x18347800060d220001817b800060aa6000185fd8000600fe0001800680006017a0001833080006000200c58062803ce020a00f38099803ce13aa00f38265803ce0e2600f381dc803ce022a00f3806181652018b0bed0062c0f6c018b03df0062c2fac018b0d0b0062c1a44018b06610062c1a3c018b02f70062c01fc018b03e10062c0f74018b) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1800b8000617da00018685800060cfa000181ed8000607be000181f08000607ba000185f78000607b2000181eb800060d82000184d5800060d120001801480006193a) (ReplayFast.packedGroup 0 0x1800c8000617d6))))))
def a14 : List (Nat × Nat) := [(0,0x72030015a0a804f0264100071), (11,0x3901c20c005682a0100071), (56,0xe2838018009c04001c40dc05e014808002200e), (76,0x1c507e03e41c00d405e02a014009d04c8240118084), (95,0x38a0ff072038018009c04c82000e205e014808002200e), (101,0x1fa0cd056828013a094), (105,0xe284401fe0fc07c83b81c00c004c82500e2029010007c02200e)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1785f78005e07b2001781eb8005e0d82001781f68005e11260017835f8005e0076001781ad8005e11ca001784378005e07de001780fc8005e072a001783728005e0dc6001784158005e07d6001781f48005e1906001785f68005e07b6001781ef8005e0842001781398005e00aa001784a88005e055e001783938005e0372001781bd8005e18aa0017868a8005e0736001782888005e10a20017837e8005e10aa001782a08005e05de0017814e8005e05c2001780f98005e0596001784b88005e104a001780328005e013a001780ab8005e02da001782f78005e0796001782788005e06a604408000c003400030d0b0000c0f84000303dd0000c2fbc000303d90000c154c000303d70000c2fb4000303db0000c0f7c000300290000c2fec0003007f0000c0064000302f70000c2fac000306910000c1a3c000300170000c000400e30071005ec1b0c017b0937005ec02f4017f0661005fc0364017f00bf0061c03340187011b0061c1654018700c70061c1bd4018701050061c04cc0187069f0061c030c0e2500c786858031e17da00c781ed8031e07be00c785f58031e0d2200c783308031e0d1e00c7803f8031e01b200c780668031e023600c782ca8031e07c200c781ee8031e17de00c781ec8031e07ae00c786068031e13be00c781f38031e10c600c7806380346026a00d180a38034614fa09e68063c342c018f0bed0063c2fac018f068f0063c0bdc018f007f0063c0f6c018f03df0063c1084018f059d0063c1f3c018f00c70068c27dc01a3010502594033617d600cd803f803361a1600cd81f08033607ba00cd85f78033607b200cd81eb8033617da00cd81ed8033607be00cd84ea80336125600cd809981bd2017f00d9005fc2fb4017f03db005fc0f7c017f0beb005fc342c017f0691005fc1984017f0687005fc19cc017f0bf3005fc0f84017f03dd005fc2fec017f007f005fc2fbc017f03d9005fc0f5c017f0421005fc028c017f0cfb005fc0b34017f0223005fc0874017f09d5005fc103c017f0bd7005fc153c017f0be9005fc0634160500bd8685802f607c200bd81ee802f617de00bd81ec802f6005200bd82a9802f6001a00bd800c802f6002e00bd8000802f600e200bd849b802f617da00bd8339802f617e600bd842c802f60d0e00bd8393802f617d600bd8164802f6045200bd866d802f6040200bd8539802f6058600bd805e802fe057600bf8435802fe0d9200bf80ea802fe06e200bf822f802fe0e4a00bf80d3802fe12f200bf8120802fe16e200bf8126802fe049600bf8121802fe10ae00bf834b802fe10aa00bf81d1802fe0756046e805ec342c017b03e1005ec0f74017b0bef005ec0f64017b03d7005ec2fcc017b0bed005ec19cc017b0687005ec2fec017b00a3005ec1b0c017b0335005ec2164017b0727005ec2fac017b068f005ec1afc017b049f005ec2c4c017b0b7d005ec00dc017b02b9005ec02f40d05007185f6801c61a1600718348801c60d12007185f5801c607c2007181ee801c617f6007185f7801c607b2007181eb801c607b6007181ef801c6017e00718330801c601b200718066801c601e60071835f801c600e200d182be80346181a00d184ef80346125600d184318034201e70d0b0079c2fb401e706730079c2fcc01e708590079c1a1c01e707270079c0be401e701dd0079c0dd401e70ad10079c33f401e709110079c1a5c01e7098104c14034607ce00d185f68034607b600d181ef8034617d600d18685803460d2200d183308034617e600d18343803460e4e00d183478034605ee00d1803f80346019e00d181f8803460d7a00d181d780346073200d18068803ce031a00f380a3803ce128200f38284803ce05b600f382ca803ce07fa00f3830c803ce106a00f38161803ce05de00f3826d803ce059a00f38515803ce040208848068c0e4c01a30d0b0068c2fb401a306730068c2fcc01a308590068c2fac01a3068f0068c1a1c01a3007f0068c0f8401a303dd0068c2fbc01a303d90068c0f5c01a304cb0068c1f3c01a302e30068c045401a30a190068c0fd401a305950068c042401a3018b0068c098401a304830068c0bac01a304dd0068c0b3401a30c1504514033e1a1600cf85f68033e17d600cf83478033e022600cf85168033e028e03ba8066c342c019b03e10066c0f74019b0bfb0066c02fc019b0bed0066c19cc019b0bf30066c2164019b06870066c1c9c019b02f90066c01fc019b0bef0066c0f64019b03d70066c0afc019b00a30066c2aac019b02cd0066c088c019b0be90066c153c019b00c50066c33fc019b03750066c2b44019b0cfd0066c2444019b06970066c2604130500c5806c8031617da00c581ed8031607be00c585f5803161a1600c58348803160cc200c582108031613aa00c582078031617ae00c580c682c0a017f02b7005fc342c017f0bed005fc19cc017f0bf3005fc2164017f0687005fc1c9c017f0beb005fc01fc017f03e1005fc0f74017f0bef005fc0f64017f03d7005fc08a4017f0cdb005fc2a7c017f0c11005fc228c017f00a3005fc0804017f01c9005fc29cc017f04f9005fc0b0c017f02b9005fc02f4017f0183005fc02fc018b01330062c0334018b09d50062c1864018b0c1302ca402f61a1600bd85f6802f617d600bd8347802f60d1200bd85f9802f607c200bd81ee802f617de00bd81ec802f607ae00bd81ed802f607be00bd8068802f6019e00bd82be802f60c3200bd8495802f6158205948000c005c00030d0b0000c2fb4000300190000c2fac0003068f0000c1a440003067d0000c1a24000306870000c19cc000302f90000c0bdc000303e10000c0f7400030bef0000c0f64000305530000c00a400030bfb0000c01fc0003000d0000c0f5c000303db0000c0f7c000306c10000c3274000309ab0000c0004017b07f9005ec1b0c017b08f7005ec0414017b0133005ec2754017b0c45005ec2734017b0a99005ec0ee4017b06c5005ec1654017b02d7005ec231c017b00c3005ec1afc017b03b7005ec340c0cc1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x893000bc28c4002f0bdd000bc1afc002f00170014c10240053001d0014c0064005302cb0014c2e5c005308370014c2124005308e90014c0dbc005308550014c1c9400530295036b4006607da0019801d80066109a001984158006607d6001981f4800661a16001981f08006607ba001985f78006607b2001981eb8006617da001981ed8006607be0019821080066003200298351800a612e600298229800a60c1e0029831b800a60cea002981a8800a600c6002980aa800a60e960440800cc0fb40033003b000cc0d6c003303e9000cc0ccc003306e5000cc0fac0033075d000cc316c00330065000cc02740033016d000cc1d2c003305ef000cc11040033085302944005e1a16001781f08005e07ba) (ReplayFast.packedGroup 2 0xbc21bc002f02f3000bc0fbc002f0395000bc2fb4002f03db000bc0f7c002f0421000bc0b1c002f0d0b000bc0f84002f03dd000bc0b24002f0c07000bc2fbc002f03d9000bc0f5c002f0c83000bc1bb4002f08ff000bc1b8c002f0921000bc0fac002f06c1000bc1fec002f0bfd000bc2fdc002f0587000bc2b54002f))))
def a15 : List (Nat × Nat) := [(0,0x1c80c005682a0100071), (11,0xe203fc1c80e106002bc15a09e04c82000e0029), (12,0x3a01c08aa81c4070830010007d03c813c060029010007c03a00e), (98,0xe283f81c00c004001c40c003e01d80dc060029), (103,0xe2830010007903881b80c205e01800a404001d), (121,0xe283901800af056827c13a099)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbf81ee802fe17e600bf8031802fe17f600bf8406802fe17de00bf81ec802fe07ae00bf817c802fe0ce600bf8343802fe10b600bf803f802fe0d7e00bf8029802fe0d2200bf81ed802fe07be00bf85e3802fe10c600bf8210802fe0b0e00bf805e802fe0c1200bf8363802fe0d8200bf8376802fe0cfa00bf8351802fe0d1200bf85fb802fe116200bf837a802fe008e00bf8025802fe02f200bf802f802fe150a00bf85e1802fe03f200bf805f8030e002200c3806180336018e00cd848780336191a00cd842a80336059a00cd80f98221a018f00d50063c012c018f0beb0063c1354018f0b1102b34030e17da00c386858030e0d2200c386418030e17d600c381ed8030e07be00c385e38030e10c600c382108030e0b0e00c383048030e0d8e00c383448030e0d0e00c381f08030e07ba00c385f78030e07b200c381eb8030e0d8200c385fb8030e17ba00c384dc8030e01f600c381668030e121e00c384f1819fa017f0d0b005fc2fb4017f0673005fc2fcc017f0867005fc1a1c017f02f9005fc230c017f03db005fc0f7c017f0421005fc161c017f0c83005fc1824017f0691005fc19f4017f0beb005fc1bb4017f0bfd005fc1654017f03fd005fc02fc0187089d0061c1d94018700710061c2d8c018702c30061c0b34110d00bf85f6802fe1a1600bf8348802fe190600bf85f5802fe07b600bf81ef802fe178e00bf8431802fe084200bf82c3802fe0c1200bf8363802fe0d0e00bf8339802fe07c200bf81ee802fe17de00bf835e802fe137200bf8166802fe121e00bf81c7802fe06fa0c26805ec2fb4017b03db005ec0f7c017b0017005ec2fac017b0d0b005ec0f84017b03dd005ec2fbc017b03d9005ec0f5c017b06c1005ec320c017b06ed005ec19f4017b06a3005ec2fcc017b085b005ec1a1c017b0bf7005ec00e4017b0be1005ec33dc017b013f005ec042c017b0105005ec02dc017b0bfb005ec1bd4017b02cb005ec26b4017b0b9d05e0402de1a1600b785f6802de0d0e00b78339802de17e600b7817c802de040a00b783a2802de118a0180801cc2fcc0073085b001cc2fb400730d0b001cc1a24007303e1001cc0f7400730bef001cc0f64007303d7001cc1b0400730c83001cc2fdc00730beb001cc22c400730691001cc19f400730687001cc19cc007302f9001cc2f94007306bb001cc0f54007306ed001cc2f2400730bc7001cc0f6c007303df001cc018c00730bfb001cc014c0073080d001cc01fc007306bf001cc00e4016f02cb005bc002c016f0a2b005bc274c016f09ad005bc0b34016f0bc3005bc2f04016f0a27005bc012c016f009d005bc3074016f04e1005bc1764016f0797005bc1654016f0b73005bc25d4016f0451005bc02dc0a3d007f80f5832ba00730d0b001cc2fb400730c83001cc2fdc00730beb001cc1bd40073004b001cc0f6c007303df001cc1bb40073067d001cc1a8c00730689001cc22c400730673001cc2fcc007303e1001cc0f7400730421001cc161c00730039003fc181400ff02a1003fc26f400ff02cd065d400e61a16003985f6800e61906003985fb800e617d60039837a800e600be00398023800e607b6003981ef800e60dda0039833e800e60d4600398344800e60d0e00398339800e617e600398210800e60b0e0039860c800e6059a00398515800e6112a00398100800e60eca00398443800e6066e00398161800e600e2003982ca800e601f600398008800e60c460039833f800e6065a0039801c8193a00e3011702b24018e040a083c800bc342c002f03e1000bc0f74002f0bef000bc0f64002f03d7000bc1b04002f0c83000bc2f1c002f0863000bc1bb4002f0bed000bc0f6c002f03df000bc1fec002f0bf7000bc0b24002f02c7000bc1084002f0587000bc0fa4002f03ed000bc301c002f08ff000bc1b94002f00170031c2e6400c706090031c1d5c00c708930031c28c400c706bf0031c052400c7003b0031c018c00e3050b0038c040c00e301570038c05fc00e304dd0038c247c0d8d006381f68018e1a16006381f08018e07ba006385f78018e07b2006381eb8018e11260063835f8018e0076006381f48018e0292006381f78018e03f2006381ca8018e07d6006381c78018e0666006385f68018e07b6006381ef8018e0842006381638018e0592006386038018e11fe006384158018e08120063842d8018e171e006385c38018e108a006385c88018e054e006381fe8018e05960063822a8018e0022006380148018e0152006380258018e02f20063832d82eba00530bed0014c0f6c00530d0b0014c1024005303b30014c219c005303eb0014c0e3c005303ef0014c0f84005302d30014c038c005303f50014c097c00530b5b0014c1644005302650014c0a4c005309fb0014c307c005302510014c0a640053022d0014c1be410a9001781f78005e03f2001781ca8005e17da001781ed8005e07be001782108005e058e001786858005e07c2001781ee8005e0592001786038005e17de001781ec8005e07ae001786418005e0dda0017847f8005e1242001783608005e0ff6001785fb8005e002e002985f0800a60052006382048018e003a0063806f8018e17160063846c8018e00c600718165801c6105a007184a481afa00c70bed0031c0f6c00c70d0b0031c102400c703e10031c0f7400c70bef0031c0b2400c702c70031c248400c701370056400a61a16002981f0800a607ba002985f7800a6059200298163800a6124200298603800a607de002981f6800a607b2002981eb800a60d82002985f6800a607b6002980148018e01ea006381658018e1516006385ca8018e16ba0063841f8018e1082006381bd8018e18aa006381fe8018e0d7e006383bd8018e05d20063817382b720053086f0014c0fbc005301f90014c1b8c00530d0b0014c0f84005303dd0014c2fbc005302c90014c0b1c005309210014c301c005303eb0014c0fa400530c830014c2fb4005303db0014c039400530b890014c0ff40053059b0014c2e1c00530b390014c119c01d5) (ReplayFast.packedGroup 3 0xab8058802ae015600bf8487802fe0d7a00bf81d7802fe0d7e00bf859782f0a00170bed0005c342c001700170005c1a4400170c830005c2fac001703db0005c0f7c00170bc70005c218c001704210005c161c001700bd0005c1824001706c70005c0f84001703dd0005c2fbc001703d90005c0f5c001706c10005c1bb40017067d0005c1a8c00170bf30005c216c001706890005c2fdc001708b10005c1a1c001706730005c0be4001700630005c01fc00170bfb0005c014c001706bf0005c2034001700bf0005c0b2c0017000b0061c28ac018702cd0061c2d5c018709b90061c031c01870b4d0061c138401870bc30061c07e4107100bf85f6802fe002e00bf85f5802fe190600bf8685802fe07c2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xab8348802ae07b600ab81ef802ae178e00ab8431802ae084200ab82c3802ae0c1200ab8363802ae07c200ab81ee802ae17de00ab81ec802ae07ae00ab8360802ae0dda00ab833e802ae0d4600ab8344802ae17ee00ab8458802ae0d0e00ab817b802ae0dea00ab85dc802ae020a00ab83e9802ae018e00ab85ea802ae145200ab81fe802ae059a) (ReplayFast.packedGroup 0 0xab8685802ae17d600ab85f6802ae190600ab85f0802ae0d02))))
def a16 : List (Nat × Nat) := [(5,0x1c80e106002bc15a09e04c82000e0029), (11,0x3880e406002bc15a09e04c82000e0029), (20,0x7101fa0f507703901c20c005e02a8132085028813809a011), (28,0x7141fe0e4070830015e0ad04f02640e0029), (49,0x1c20cf05782b4132091), (56,0x4a00f204901800a404c011), (63,0x1dc0e4070835019e0c50568274132084), (85,0x1c507f03901c00c004f026410007001800a4040011), (91,0x2aa07141c80e006002bc15a09e04c8244100061), (94,0x1fe0e406002bc15a09e04c82000e0029), (99,0x70232e955038a11103701780a003e010007c02200e)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x57801b8015e020a005782c08015e18ea005783348015e142e005785ea8015e0a5e06048024c0af40093084d0024c20ac009303ef0024c0fb4009303eb0024c0fa400930c830024c1bb400930bed0024c0f6c009303df0024c1fec00930d0b0024c0f84009303dd0024c2fbc009303d90024c0f5c00930c030024c230400930a310024c25ac00930bdd0024c0d6c009306b30024c1784009305590024c151c009304bd0024c1bdc009300f90024c184400930049002bc0254096d001780068005e07de001780fc8005e072a001786858005e07c2001781ee8005e17de001781648005e058e001784908005e180e001781f48005e07b2001782a98005e0002001780058005e1906001785fb8005e07ae001783608005e151e001783728005e17fe0017800b8015e1732005785f08015e00ae006585c2801960596082c802bc320c00af0017002bc2f8400af0b99002bc342c00af03e1002bc0f7400af000b002bc0b1c00af02c9002bc301c00af0bf7002bc2fbc00af03d9002bc0f5c00af06c1002bc2a3c00af0bff002bc1b9400af06c3002bc001400af0bed002bc0f6c00af03df002bc108400af06ed002bc23fc00af06e3002bc248400af03ef002bc0fac00af0bfd002bc161c00af0b3d002bc004c00af0b69002bc210400af0bdd002bc1d9400af02cb002bc2b0c16f5001786858005e07c2001781ee8005e17de001781ec8005e07ae001783608005e0dca001780058005e07d2001784058005e0d86001781638005e0592001786038005e000a001785f68005e07b6001781ef8005e0842001786418005e0dda0017847f8005e07da001783fd8005e17ee001782c38005e14620017800b8015e0c12005783ab8015e0026005782048015e003a005780818015e0c96005782eb8015e0ab2005780bf81eba00270d0b0009c2fb4002703db0009c0f84002703dd0009c0b1c002702c90009c301c00270bef0009c0f64002703d70009c1b0400270a8f0009c2ffc00270b2b0009c0ff4002706e50009c0fa40027080b0009c0fbc002703950009c1b8c002709210009c0fac00270b3d0009c2114002702a70009c0de4002701af0009c0b2c002704550009c208c002702b90009c1b74002707f10009c012c0027001302604005e17da001781ed8005e07be001782108005e058e001786858005e07c2001781ee8005e0592001786038005e17de001781ec8005e07ae001786418005e0dda0017847f8005e0ff6001785188005e0016001785fb8005e0d82001785478005e17fe001781f48005e1016001781f78005e03f2001781ca8005e0dc6001784908005e07d6001783618005e17fa001784b58005e17ba0017800b8015e167a005782048015e105a0057800e8015e05960057802b801960096006583c1831e200af001d002bc0d6c00af06e5002bc001400af0bed002bc0f6c00af03df002bc108400af0d0b002bc0f8400af03dd002bc2fbc00af03d9002bc0f5c00af08ff002bc213400af082b002bc0fb400af03e9002bc0cd400af04c3002bc130400af0063002bc03fc00af00c9002bc1a8c00af0559002bc25cc00af0677002bc1c1400af004d002bc018400af0411002bc015c00cb07830032c174c00cb0521021b4018e000a0063819a8018e0c96006383548018e0bae006382ac8018e065a0063818b8018e00ca0063804e8018e10660063818382bca002f0d0b000bc0f84002f03dd000bc2fbc002f03d9000bc0f5c002f06c1000bc1b94002f03e9000bc202c002f035b000bc18f4002f02c7000bc0b24002f0c07000bc2a3c002f0bff000bc0fbc002f01f9000bc0e54002f0921000bc0fb4002f03eb000bc1b0c002f0335000bc2fb4002f03db000bc0f7c002f0421000bc0a9c002f037b000bc0de4002f0841000bc06bc002f0459000bc0b2c002f0823000bc0b9c002f0ca5000bc329c002f06dd000bc14a4002f0065000bc17bc0881000b86418002e178e000b84318002e0dda000b85fe8002e17ee000b86858002e07c2000b81ee8002e17de000b81ec8002e07ae000b85f68002e07b6000b81ef8002e0842000b82c38002e00160017800b8018e17d6006385f98018e0d0e006383448018e0cfa006383488018e01e60063842d8018e0d7e00638031802c617c200b182af802c6016200b78304802de0d8e00b7805b802f617f600bd867c802f60afa00bd8514802f6031600bd8082802f6030600bd8165802f6145600bd854a802f6059a00bd833582f0a016f0bf3005bc342c016f0bed005bc0814016f01e303a2402c61a1600b181f0802c607ba00b185f7802c607b200b181eb802c60d7e00b185f6802c60d0e00b185f9802c617d600b183f4802c619b600b185fd802c619f200b18165802c6145200b1808281bd200c70d0b0031c0f8400c703dd0031c2fbc00c703d90031c0f5c00c7000b0031c005c00c700f30031c1afc00c70bed0031c1a4400c7067d0031c1a2400c706870031c19cc00c70bf30031c2fac00c70c830031c2f1c00c708630031c1bb400c703db0031c0f7c00c707fb0031c2ff400c70bf70031c108400c705870031c299c00c70a230031c079400c70c910031c316400c700630058c2f04016306090058c2aac016302cd0058c2fec016303330058c158c016306c70058c2f0c01630a250058c19ac0163080d0058c15f401630c8b0058c0c94016302cb0058c05e4016308b50058c0ad41841001781f78005e1132001781ca8005e00b20b988005c320c00170bc70005c218c001706ed0005c2fdc00170d0b0005c0f84001703dd0005c2fbc001703d90005c0f5c00170bed0005c0f6c001703df0005c1084001705870005c1b04001700170005c0be400170beb0005c2fcc001706890005c19f4001706910005c22c40017085b0005c1a8c001700bd0005c1824001706c70005c002c01630be10058c1a0401630cf70058c02dc01630bfb0058c02ac016302cb0058c28ac016302cd0058c2d5c016304dd0058c136c01630b4d0058c1f2c01630bc30058c042c016307390058c2e741781) (ReplayFast.packedGroup 3 0x395002bc2fb400af03db002bc0f7c00af0421002bc320c00af06ed002bc23fc00af0921002bc0cd400af07fb002bc2fdc00af08dd002bc012400af0be1002bc041c00af0409002bc037c00af00570032c0b2c00cb0a8b0032c210400cb0bdd0032c1afc00cb083b03344015e07de005781ca8015e03f20057846e8015e054e005786418015e17ee005781638015e1a16005781f08015e07ba005781648015e180e005785f68015e07b6005785f78015e1242005781ec8015e07ae005780058015e0d860057819a8015e07be005782108015e0dda0057847f8015e000a005780248015e020e005782048015e0afa005785f08015e01be005784378015e0dc6005782c38015e1702005782618015e17fe))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6581ca801960896006581f58019607d2006586858019617da006581ed8019608120065842d8019603760065866a80196171e0065813a8019604aa0065844780196040e006581d98236a00af0d0b002bc0f8400af03dd002bc2fbc00af03d9002bc0f5c00af000b002bc1b0c00af02c7002bc0b2400af0c07002bc001400af03ef002bc07e400af) (ReplayFast.packedGroup 0 0x19607de))))
def a17 : List (Nat × Nat) := [(5,0x72030015e0ad04c82000e0029), (9,0x2aa07101fa0e4067830015e0ad04f0260040008), (11,0x7101c80c005682a013c080), (36,0xe203fc1c20c0056827c10007001c0080032008), (43,0x3880ff072030015e0ad04f82000e0029), (49,0xe046af2aa01f40f205e01f00ec06e030014808003e01900b004401c00d), (50,0x3880fd07203841920c005782b413e04e)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9581928025602f6009580bc80256030a009580c3802560312009585658025609c20095821b802560b1600958369802560612009582ca8025606560095848481a2a006f0d0b001bc0f84006f03dd001bc2fbc006f03d9001bc154c006f000d001bc0004006f0005001bc005c006f004d001bc002c006f03d7001bc1b0c006f0057001bc24dc006f005b001bc2fac006f0c83001bc2fdc006f0bed001bc1a24006f0bfb001bc15f4006f0687001bc2fcc006f0727001bc0bdc006f0335001bc2ccc006f0047001bc00dc012b0179004ac017c012b008d004ac0b34012b0a2b004ac2c8c012b0201004ac1afc012b0915004ac221c012b0315004ac0ad4012b02c3004ac12f4012b04ab004ac11dc012b04e7004ac0ae4012b00b9004ac0ca4012b052702ca4023617da008d8685802360d22008d86418023617d6008d81ed8023607be008d85e38023610c6008d8210802360b0e008d8304802360d8e008d833e802360dda008d82b1802360d0e008d83398023617e6008d85fe802361372008d85a68023616c6008d826d802361786008d85ea8023605de008d80fc80236043a008d864580236075e008d853180236110e008d85a5824c200b70beb002dc320c00b70bf7002dc2fb400b70d0b002dc1a2400b703e1002dc0f7400b70bef002dc0f6400b703d7002dc002c00b706c3002dc015c00b70bfb002dc15f400b7080d002dc0f6c00b703df002dc108400b70587002dc182400b70673002dc2fcc00b70859002dc1a1c00b70727002dc216c00b70691002dc19f400b702f9002dc0cd400b702bf002dc028c00b70cfb002dc1ad400b702cd002dc088c00b7021d002dc2f8400b70a65002dc2f0400b70b0f002dc2f0c00b708c3002dc25fc00b70765002dc1c2400b70b4d002dc155c00b7026f002dc052400b70179002dc061400b7018f002dc0b5c00b70175002dc1a5400b70475002dc0ab400b7005b026f4015e17e60057842d8015e17da005786858015e0d220057833e8015e0d0e005783398015e17d60057817c8015e1906005781ed8015e07be005782108015e0b0e005784ad8015e040a005784628015e13260057866c8015e152a005781668015e1362005785e18015e03160b4c8026c005c009b0bed0026c342c009b00050026c1a24009b06870026c19cc009b0bf30026c2fac009b03e10026c0f74009b0bef0026c0f64009b05530026c0f5c009b000d0026c0004009b000b0026c1b0c009b03350026c320c009b06ed0026c2fdc009b03db0026c0f7c009b04210026c161c009b07e90026c08a4009b0cdb0026c2fec009b09370026c028c009b02cb0026c0804009b080d0026c15f4009b0b470026c2ccc009b0a730026c2f84009b00470026c017c009b02c30026c2c8c009b08950026c139c009b06bf0026c1d94009b0329051c4005e001a001780028005e17e60017842d8005e17da001786858005e0d220017833e8005e0d12001783438005e0ce6001785f58005e05f2001781f08005e07ba001785f78005e07b2001781eb8005e0aa6001780008005e0016001783618005e1906001785e38005e10c6001783768005e17fa001785fb8005e07b6001781ef8005e0842001782c38005e0d82001784588005e0d460017800b801360c12004d836380136009a005785fd8015e00a6005784068015e004e005781658015e1456005781668015e1636005785ab8015e0216005785b18015e13ee0057866382f52009b0bed0026c342c009b06910026c320c009b0beb0026c0f6c009b03df0026c2f1c009b08630026c1084009b05870026c1824009b06c70026c1a24009b0bf70026c0f84009b03dd0026c2fbc009b03d90026c0f5c009b06c10026c22c4009b067d0026c1a1c009b06730026c2fcc009b02f90026c1b0c009b06ed0026c2ff4009b095b0026c2314009b09cb0026c264c009b02cd0026c2c6c009b010b0026c05fc009b09f70026c26e4009b0b630026c2f54009b02a5065a4005e000a001785f58005e17da001786858005e0d12001786418005e0002001785fb8005e07c2001781ee8005e17de001781ec8005e07ae001783608005e1162001780068005e17e60017842d8005e0cfa001783438005e0aa6001780058005e0d860017819a8005e0dda001781ed8005e07be0017800b8013617f6004d802980136126e004d840680136004e004d8165801361456004d84e980136135a004d8166801361786004d85e0801361636004d8192801361016004d80268015e0096005780468015e013a0057825d8015e09c2005785658015e065600578369810da004f0beb0013c2fb4004f0d0b0013c1a24004f08b10013c19f4004f06870013c2fcc004f03e10013c0f74004f0bef0013c0f6c004f03df0013c2ccc004f00370013c012c004f005f0013c2c6c004f02cd0013c28ac004f02010013c221c004f02c30013c1f04004f07b70013c153c004f0027002bc07c407a5001785f58005e17da001786858005e0d12001786418005e17ee001784588005e0cfa001783438005e0ce6001785f98005e05f2001783768005e07b6001781ef8005e12b6001781028005e118a001784c98005e13a6001784d68005e059a0017800a8005e163600178085826c2000b0d0b0002c0f84000b03dd0002c2fbc000b03d90002c0f5c000b05530002c0034000b00010002c002c000b06c30002c320c000b06ed0002c2fb4000b03db0002c0f7c000b07fb0002c2fdc000b02c90002c0b1c000b04210002c161c000b03e90002c0fb4000b03ef0002c301c000b08ff0002c0e54000b01f90002c0014002f0017002bc0af400af0057004ac2e64012b0609004ac1d5c012b08e5004ac300c012b08c1004ac28c4012b00a5004ac25b4012b03f5004ac0194012b002b004ac2dcc012b008b004ac0b2c012b094b004ac0a9c012b037b004ac10c4012b057d004ac167c012b076b004ac0ff4012b0047060e4022e000a008b81f68022e0aba008b80238022e0ed60c788015c0fa4005709430015c00ac011705010045c022c12ed) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xbfb001bc24dc006f080d001bc016c006f00370046c2f84011b09b10046c2d1c011b018b0046c0b2c011b0a2b0046c2a54011b02cd0046c2d34178500378685800de07c2003781ee800de17de003781ec800de0aa600378006800de000200378002800de002e00378026800de0016003781eb800de0d860037802b800de126e0037802d800de17d600378641800de17ee003785f6800de0d12003785fd800de0afa00378406800de0d22003781ed800de07be003785e3800de10c600378210800de0b0e00378304800de0d8e0037833e800de0dda003782b1800de17e60037842d800de0d0e0037817b800de006e008d8165802361456008d84d780236152a008d8166802361782008d85e180236011a) (ReplayFast.packedGroup 2 0xc342c000303e10000c0f7400030bef0000c0f64000305530000c0f5c00030c830000c2fb4000303db0000c0f7c000304210000c161c0003000d0000c0004000b0bf70002c1bb4000b000b0002c1b0c000b0005000bc2fac002f0bf3000bc1a1c002f067d000bc1a44002f085b000bc005c006f004d001bc015c006f))))
def a18 : List (Nat × Nat) := [(0,0xe406002b4150080), (19,0x7022aa07141c80c005782b4060029010007c032011), (21,0x3b598d03880fe07c00f805802000c8050022007), (69,0xaa81c402780c005202000e806402200c)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x95d005cc34340173012f005cc24f417ad00b78685802de07c200b781ee802de17f600b785f7802de07b200b781eb802de0d8200b78163802de108e00b781f4802de17da00b781ed802de11ca00b7849c802de00b600b78046802de181a00b78058802de0d8600b78547802de0a9200b78541802de17fe00b7863c802de165200b7859580ff201630d0b0058c0f84016303dd0058c2fbc016303d90058c0f5c016309390058c2394016308930630402361462008d80c980f9a01070d0b0041c0f84010703dd0041c2fbc010703d90041c0f5c010706c10041c1d54010703ef0041c0e54010703e90041c0ccc010703ed0041c0fac01070bed0041c0f6c010703df0041c1084010705870041c171c010700370041c01340107005b0041c0294010708290041c0234010706bf0041c10240107003b0041c00940107078d0041c01e40107007b0041c056c01070c510041c185c010708250041c2654010708f10041c2efc010700830058c25cc0163035f0058c0464016304e50058c0cf4140100a585f68029607b600a581ef80296084200a582c380296012a00a583b380296032a0bd0804ac066c012b019305eb402360b8e008d85f68023607b6008d81ef802360842008d82c380236006e008d80268023600b6008d86858023607c2008d81ee8023617de008d81ec8023607ae008d83608023607de008d81ca80236058e008d8423802361052008d80e5802360d7e008d8361802361902008d8606802361462008d80c980f9a00b70bed002dc0f6c00b703df002dc108400b70587002dc00dc00b70c05002dc064c17b1004d82e3801361a16004d81f08013607ba004d85f78013607b2004d81eb801360d82004d864180136127a004d855080136115e0bd6801bc065c006f019103b34002e1a16000b81f08002e07ba000b85f78002e07b2000b81eb8002e0d82000b82a68002e0eaa000b81f48002e0b4e000b81638002e108e000b81f58002e0002000b817a8002e0aa6000b86418002e17da000b8005800de05620037800d800de091e0037800b800de025600378070800de0f1a0037803a800de027a0037803e800de0d0a00378315800de0d86003781fa800de071e0037801b80136097e004d815680136009a005b802b8016e00b6008d8413802360506008d813080236095e008d832f802360fee087c802dc0fc400b70bd1002dc303400b700fd06294015e07de005781ca8015e058e005784238015e07d2005785568015e12a6005781608015e05ce045a8026c0b1c009b08470026c342c009b03e10026c0f74009b0bef0026c0f64009b03d70026c2394009b096b0026c224c009b09250026c1afc009b0c0d0054400de0562003781f7800de072a003781f5800de1a16003781f0800de07ba003785f7800de07b2003781eb800de17da003781ed800de07be00378210800de057e003783ff800de11fe003785bf800de06ea003782b5800de0b0600378392800de19d2003781bd800de18aa003780d7800de124a0037822d800de05360448800bc0fbc002f03eb000bc0fa4002f02f5000bc342c002f03e1000bc0f74002f0bef000bc0f64002f03d7000bc2fb4002f03db000bc1024002f085f000bc262c002f000d000bc2a5c002f08e3000bc209c002f03b1000bc0a0c002f02dd000bc1214002f06c3000bc0b5c0c95000b83668002e1a16000b81f08002e07ba000b85f78002e07b2000b81eb8002e0d82000b83aa8002e07da000b81f58002e07d2000b85f68002e07b6000b81ef8002e17f6000b82e38002e0016001780068005e0812001780128005e0f1a0017803c8005e00ee0017803d8005e18a20017807e8005e002e003785e8800de14e20037833b800de0d86003781c7800de1042003785fa82812002f0d0b000bc0f84002f03dd000bc2fbc002f03d9000bc0f5c002f06c1000bc0094002f0bfb000bc0fa4002f078d000bc01ec002f0c51000bc0b74002f015b000bc01f4002f0077000bc01e4002f05c7000bc1d54002f02c7000bc211c002f02f5000bc2fb4002f03db000bc0f7c002f096b000bc2494002f056b000bc3034002f06a3000bc005c006f06c3001bc152415d1001786858005e07c2001781ee8005e17de001781ec8005e07ae001784b98005e17f6001782e38005e0d82001781f48005e0666001781f68005e07d6001785f68005e07b6001781ef8005e0842001782c38005e10960017815b8005e0872001786058005e1406001785008005e07ea001782988005e01060017819f8005e067a0017808a8005e09ca03f28006c1b34001b03ef0006c0fac001b02f50006c2fb4001b03db0006c0f7c001b04210006c217c001b00050006c29a4001b08430006c0a44001b09310006c0a2408f9000b86858002e07c2000b81ee8002e17f6000b82e38002e0d9a000b85f78002e07b2000b81eb8002e0d82000b83aa8002e07de000b81ca8002e07d2000b81998002e058e000b84238002e07da000b817a8002e17da000b81ed8002e07be000b82108002e057e000b849e8002e000a000b82048002e0256000b80128002e0f1a000b803d8002e027a000b803e8002e02b6000b82968002e0016000d82078003612d2000d8495800360ad6000d808c80036155a000d84928003612ba000d8197800360552000d80068005e0d86001786378005e0b6a001786348005e11ea001783c88005e10ae0017816e81baa001b0d0b0006c0f84001b03dd0006c2fbc001b03d90006c0f5c001b06c10006c0b1c001b08470006c0fac001b03e90006c2fb4001b03db0006c0f7c001b038f0006c2084001b0bf50006c258c001b03fd0006c0b5c001b0aa90006c14fc001b014b03804002e1a16000b81f08002e07ba000b85fd8002e058e000b84238002e07d6000b85f68002e197a000b85508002e12ce000b81c78002e0242000b85368002e07ea000b808a8172a000b06cd0002c0fbc000b03eb0002c0bd4000b085f0002c2a5c000b02730002c103c000b056b0002c2494000b08430002c0a44000b047d0002c0a241261) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4a3001ac11a4006b03f5001ac0ff4006b0263049a4006e0eaa001b81f68006e07d2001b817a8006e0232001b85568006e12ba001b81978006e006a001b82da8006e0a7e001b80338006e007a001b81758006e1762001b81778119200170d0b0005c0f84001703dd0005c2fbc001703e90005c169c0017054d0005c0b1c001708470005c0fbc001703eb0005c0004001702f50005c0f64001705530005c0f5c001706c10005c002c00370083000dc2fec003700b7000dc029400370c6d000dc0ebc003704b1000dc215400370285000dc0e44003700a5000dc006c01730755005cc0fa4017302f5005cc342c017303e1005cc2fb4017304af005cc121c017303f5005cc0b8c017300e9005cc001c0173) (ReplayFast.packedGroup 2 0x8380958020e1a16008381f08020e17da008381ed8020e07be008383108020e022a008380888020e02ce008381fa8020e080e008385db8020e033e0083812d8020e075a008381fe8020e0456048a801ac342c006b03e1001ac2fb4006b03db001ac0b4c006b00dd001ac036c006b))))
def a19 : List (Nat × Nat) := [(2,0xdda1c407f83e01c80cf05682040e2060), (5,0xe203901800ae05682a013c071), (6,0x1c407f83e01c80cf06002b4102071), (11,0x1c407f83901800ad04081c409c03e014807c02200e), (13,0x155038817809403fc1bc0be04081e40e206e01800bc052026010807403200e), (26,0x8003841bc0c005001c40a204f), (27,0xe7e0fe07c02040fa071), (38,0x3880fe06002b413c09104081f0052021), (43,0xe205c02500b005682300f2071037014005e029), (45,0xe203f81f80f806002040e2020), (65,0x3961c5c2e00f807783a01c20c004882140fa071028013c07c03b01800bc05200e), (70,0x1dac3880fe07082040e2020), (74,0x1fc0e006002040f2071), (82,0x1fc0f80700300102071), (88,0xaa81c407f038418009e04c824005e029), (91,0x7101fc0e106002b413c09004081c405e029)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4210004c161c001300370004c2fbc001303d90004c0f5c001302bd0004c222400130bb50004c1d54001303e90004c0ccc001302c70004c211c0013084d0004c20ac001303ed0004c0bd400130009000fc0fc4003f0767000fc2f4c003f0c0d000fc006c003f0a1d000fc01f4003f0091000fc007c0043095d0010c1ef4004301310010c0454004301630010c01a4004305230010c0fd4004302d10010c02ec00430a7b0010c096c004303fd0010c06d40043026b0010c0a040911001f81998007e0062001f82da8007e0112001f80338007e007a001f80bb817da0037012b000dc0b1c00370847000dc0fbc00370d0b000dc2fb4003703db000dc0f7c003702af000dc008c00370021000dc25f400370643000dc0ecc00370269000dc04ec0037007d000dc32dc003704ad000dc1da4003703fd000dc0b9c00370167000dc036c09a1000985f68002607b6000986858002607c2000981ee8002617f6000982e380026014a000984ee800260812000980958002603ce000981ef800260842000982c380026006e000985f78002607b2000981eb80026057a0009844480026176a0009818a800260eaa000981f48002606660009816380026108e00098426800261056000981f68002605ea000980c9800260232000981f38002617b2000983ef80026181a000980048006e143a001b84ae8006e027a001b803e8006e0122001b80508006e0062001b82da8006e0a5a001b85d98006e0112001b80338006e007a001b80a58006e0bee001b82bc8006e0b7a001b84298006e05aa001b84a98006e10d200348004c2fb4001303db0004c342c001309dd0004c1024001301e70004c0fa4001303330004c0b1c001308470004c21340013082b0004c0fbc001303e10004c0f7400130bef0004c0f64001303df0004c1084001302af0004c008c001300210004c19bc0013097d0004c190c001307530004c0ecc0013007d0004c104c001304b10004c1da40013035d0004c0fe40805000380058000e057a000386858000e07c2000381ee8000e17de000382a68000e0eaa000381638000e108e000381f48000e00020003817a8000e07b2000382a98000e07ae000386418000e17da000381ed8000e129e000382048000e0256000380018002605620009800f8002601c20009832080026091e0009803a80026027a0009803e800260012001b83418006e097e001b83618006e165a001b81568006e19ce001b835f8006e00ae001b80548006e07e20c0c8004c2fb400130d0b0004c0f84001300030004c0f7400130bef0004c0f64001305530004c0fa40013054d0004c1d54001303db0004c0004001302f50004c002c0013094f0004c10240013012b0004c19040013007d0004c18ac001303f50004c01d400130c830004c0ac40013048f0004c03840013001f0004c1b3c001305a70004c0fbc001303950004c0b1c001308470004c0fac001303d70004c0f7c001304210004c0afc00130b770004c23fc001308970004c15ac001309370004c1ae40013095d0004c137c00130a0d0004c0fc4001302e30004c0ab40013042f0004c116c001308a70004c24fc001301ff0004c207408b9000386858000e07c2000381ee8000e17de000382a68000e17da000381ed8000e00020003817a8000e0016000384a78000e0812000380958000e057a000383aa8000e07d2000382d38000e058e000384238000e07de000381ec8000e0aa6000381eb8000e07be000385fd8000e176a000384418000e1112000384528000e0b8e000380048000e00360003805c8000e0522000380018020e07e2008385e88020e0ad6008386068020e15ce008383b48020e0fb60083827f8020e02ce008382da8020e0c86008383cf8020e00c20afc8001c171c000700b90001c0c540007012b0001c1d54000702c70001c211c000703ed0001c0bd400070d0b0001c0f84000703dd0001c2fbc000703d90001c0f5c00070bed0001c0f6c000703df0001c066c000701190001c24ac000700830001c28740007095d0001c01e400070003005ec16d4017b0c67005ec1874017b02db005ec0ff4017b0281022b402e617da00b981ed802e607be00b98210802e614d200b98492802e60ad6040e800dc0c54003705c7000dc04ac003706cf000dc1d54003703e9000dc0ccc003702c7000dc211c0037084d000dc20ac003703ef000dc0fb4003702f5000dc342c003703e1000dc0f7400370bef000dc0f64003703d7000dc320c00370bed000dc0f6c003703df000dc1084003702fb000dc313c0037040f000dc24ac00370bd1000dc15ac00370119000dc249400370291000dc020c00370a1d000dc25740037007d000dc02440037015b000dc16d400370031000dc2ecc0037001b005cc019c0173003d005cc17e401730279005cc09ec017305f7005cc25ec0173040b005cc05940a95008382e38020e17a2008386858020e07c2008381ee8020e17de008381ec8020e07ae008385f68020e07b6008381ef8020e1256008381f48020e0666008381638020e108e008384268020e1056008380118020e0042008383378020e0c86008383a98020e00fa008382098020e0ed2008381748020e06ba008383808020e05c209308004c342c001303e10004c0f7400130bef0004c0f64001303d70004c002c001302bd0004c222400130bb50004c0c5400130bfb0004c171c001308a50004c220c0013054d0004c2fb4001303db0004c0004001302f50004c253c001304090004c04ac001306cf0004c1d54001303e90004c169c001305530004c0ccc001302c70004c211c001303ef0004c0fb4001303eb0004c320c001303df0004c1084001302770004c25ac001301e70004c317400130a970004c2494001302a70004c0dec001301a90004c245c001307df0004c303400130d1f0004c0bf4001307a50004c01dc0013013d0004c01f40013015b0004c14b4001304030004c00d4001300830004c2f4c001301190004c006c001305f30004c319c00130009005cc0b6c017303f5005cc096c0945) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x12d000dc2b9400370ac7000dc1ae400370ba5000dc179c0037009305d340026057a000983aa8002607d20009819980026058e00098423800261056000981f68002605ea000986858002607c2000981ee8002617de000981ec8002607ae000985f68002607b6000985fd80026176a00098441800261112000982e380026014a000984ee8002603ce00098204800260012001b802d8006e011a001b86068006e0036001f850e8007e00f2001f803b8007e00fa001f85748007e1642001f830e8007e007a001f81fe8007e0bee001f81408007e05de06788004c2fb4001303db0004c342c001303e10004c0f7400130bfb0004c171c001300a50004c2774001304090004c04ac001301e70004c0f7c0013) (ReplayFast.packedGroup 2 0xdc0ac4003706cf000dc0af400370755000dc2134003703ef000dc0fb4003703eb000dc0fa400370d0b000dc0f84003703dd000dc2fbc003703d9000dc154c003703d7000dc2fb4003703db000dc0f7c00370939000dc28ec003708c1000dc21dc0037008d000dc1b0c00370937000dc15ac00370c0d000dc0c540037))))
def a20 : List (Nat × Nat) := [(1,0xe203fc1c80c005702b4150071), (4,0xe203f81c80c0056827c10207101780a404c010), (13,0xe203f81c20c0054027c10207101800bc04c011), (92,0x1f80f80700300102071)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1b84758006e0022001b82a78006e1546001b852d8006e17d2001b81778006e051a001b801d8006e184a001b842a8006e0642001b80348006e05c208728008c342c002303e10008c0f7400230bef0008c153400230bf30008c2fb4002306730008c2184002303d90008c0f5c002306c10008c2fac002305530008c113c002305a70008c1e340023080b0008c30c4002300910008c0bac0d25000f86858003e17da000f85f98003e1436000f81668003e07c2000f81ee8003e17de000f81ec8003e07ae000f83398003e10c2000f862b8003e0d86000f819a8003e0d0e000f817c8003e13d6000f835f8003e12b6000f83608003e17d6000f82a68003e004a000f86418003e131e000f842f8003e0cfa000f83448003e11be000f835d8003e07aa000f86598003e1336000f807f8003e0016000f82a78003e1546000f852d8003e17d2000f81778003e0076000f84128003e184a000f803382bba001706c30005c0cd4001706c10005c2fac001700250005c113c0017078d0005c27fc0017007704ac4001e17d6000780128001e17da000786418001e131e000785f98001e1a16000783398001e10c2000783488001e0cfa000783448001e07c2000781ee8001e17de000781ed8001e07be0007817f8001e0ad6000786068001e1202000783518001e02de000783e48001e17d2000785518153a000700010001c0bd4000703eb0001c0fbc0007044b0001c000c000f06e30003c21fc000f01f90003c001c0017000b0007c003c002300a50008c31b4002303af0008c0e44002304b10008c2154002301f30008c0a140023020f0008c1ac4002304af0008c121c002301bd0008c0714002303a90008c11e40023043d0008c33440e69000f80058003e057a000f80038003e058e000f86858003e07c2000f81ee8003e0006000f81648003e180e000f843f8003e17de000f81ec8003e0aa6000f81f48003e0666000f84238003e07d6000f80008003e07ae000f84728003e1272000f85338003e1182000f802d8003e011a000f83618003e126e000f86068003e0022000f80708003e0116000f800782e02002302bd0008c342c002303e10008c0f7400230bef0008c0f64002303d70008c23040023087f0008c24e4002302c70008c0b2400230c070008c211c00230bed0008c0f6c002304090008c019400230cd50008c2e1c002303f50008c0b0c002303fd0008c03a4002301150008c159400230011000dc017c0965000b80038002e07de000b80018002e03f2000b843f8002e0dc6000b81ca8002e0896000b81f58002e0002000b817a8002e0016001b80528006e18da001b81d78006e0722001b82588006e10aa001b80f98006e050a001b81078006e0d62001b82438006e0746001b81d48006e087a001b81b68006e087e001b843a8006e0e82001b859381bf2001700070005c1ff400170d0b0005c0f84001703dd0005c2fbc001703d90005c0f5c001706c10005c0b1c001700030005c0b2400170c070005c21fc001708470005c0fa4001700010005c154c00170bed0005c0f6c001703df0005c24e40017008d0005c15ac00170c0d0005c002c00370409000dc038400370017000dc2ffc00370893000dc1b0c00370937000dc2c04003707bb000dc25cc11e10017800e8005e1056001781f68005e07d2001786858005e07c2001781ee8005e17de001781ec8005e07ae001785f68005e07b6001781ef8005e0076001780548005e008e001780258005e144e001785048005e12e605548005c0004001700070005c342c001703e10005c0f7400170bef0005c0f64001703d70005c000c0017087f0005c24e40017008d0005c30340017056b0005c23940017005b0005c1ff4001706c10005c0b1c001702c90005c301c001703ef0005c0e54001708470005c154c00170bed0005c0f6c00170b8f0005c2e1c001702a70005c0dec001703fd0005c1154001700e70005c2954001700470005c012c001700090005c24dc0025000981f1800261a16000981f08002607ba000985f78002607b2000981eb800260d82000982258002607da000981f58002607d2000985f68002607b6000981ef80026071e000984498002608560009835f8002611aa0009841280026151a000984b980026005e00098078800260a86040c8003c0b1c000f0d0b0003c0f84000f03dd0003c000c000f02c90003c301c000f03ef0003c07e4000f087f0003c0e54000f03eb0003c0004000f02f50003c2fbc000f03d90003c2fb4000f03db0003c21bc000f0a970003c001c001308dd0004c253c00130ab10004c09dc001301290004c102400130b9f0004c3344001300590004c0544001300b90004c2ffc0013029104694001e07de000781f58001e00020007817a8001e0006000784378001e152e0007816e8001e058e000786858001e07c2000781ee8001e0592000786038001e03f20007843f8001e0dc6000781f48001e17de000781ec8001e0aa6000781eb8001e0d82000783728001e000e000980048002e0506000b84138002e08fa000b83618002e0ff2000b814a8002e1602000b85b38002e055e00168004c0fbc001303eb0004c0bd40013086f0004c2a5c001306e30004c0034001300b90004c0a44001306fd0004c11f4001303a70004c0e940835000780018001e10fe000780008001e1a16000781f08001e07ba000785f78001e07b2000781eb8001e11ca000784b58001e0082000784928303200070d0b0001c0f84000703dd0001c2fbc000703d90001c154c000703e90001c0ccc000702c70001c211c0007044b0001c0fbc000703eb0001c0004000702f50001c0f5c00070bed0001c1534000705a70001c002c000706cf0001c000c000f00090003c0ac4000f001b0003c0294000f0c6d0003c0ebc000f03910003c12c4000f08550003c0a14000f06b10003c12bc000f04870003c0b5c000f03f50003c0eac000f0007000fc18ac003f020f000fc0184003f02b5000fc06f4003f01c5000fc2454003f06c3000fc11e4003f04a1000fc0afc18d1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xf818a8003e000e000f80078007607ca001d8492800760676001d844a80076059a001d8008800760a9e001d85518007614b6001d85f48007605de001d801d80076184a001d81908007600ce001d835d8007607aa001d800d80076125e001d839480076013a069c800dc2bc400370437000dc01dc0fb5000f86858003e07c2000f81ee8003e17de000f81ec8003e07ae000f80008003e05ea000f85f68003e0006000f83438003e17e6000f83398003e05f2000f84f58003e0d7e000f84308003e18ae000f83608003e17d6000f82a68003e004a000f86418003e131e000f84098003e10be000f83488003e0d12000f82a98003e07b6000f81ef8003e1436000f81668003e001e001b84ef8006e140e) (ReplayFast.packedGroup 2 0xf80018003e12b6000f86858003e07c2000f81ee8003e17de000f81ec8003e07ae000f83608003e17d6000f82a68003e004a000f85f68003e1906000f84c78003e1026000f85f98003e0ce6000f84308003e10be000f83448003e0d0e000f817c8003e0002000f817a8003e0aa6000f84f58003e18ae000f835f8003e0d86))))
def a21 : List (Nat × Nat) := [(1,0x3880e406002b4150071), (3,0x3b507142000ff077030006002f014808003e019), (4,0x381071023c11c07e83841800bc052027813204d01f008002200e), (5,0xba05540e2847813c098038815007c03701780a404001d), (7,0x1fe0e4070830015c0ad0540278122071), (8,0xe284001fe0ee06002b815009e04c01c407c037), (11,0xe045540e2038418005002780f8060029010007c03a011), (13,0x554037013c07c03001780a404001f00c8050014004)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0xbef0007c1534001f098f0007c204c001f0bf30007c19cc001f08610007c217c001f03d90007c0f5c001f06c10007c1a44001f067d0007c1a24001f06870007c0004001f02f50007c154c001f095b0007c1cac001f000f000fc007c005f0c4b0017c0b34005f002d0017c1b0c005f00110017c001c005f054f0017c2a8c005f03910017c2fa4005f002f0018c34240063055b0018c0ebc006304790018c23241a0d002f8685800be07c2002f81ee800be17de002f81ec800be07ae002f8360800be004a002f85f6800be07b6002f81ef800be0842002f8011800be07ca002f846f800be0332002f8207800be17be002f8431800be0afe002f803d800be125a002f82b0815ca005b0bf30016c217c005b0d0b0016c2fb4005b06730016c0bd4005b0c4b0016c0b34005b03e10016c0f74005b0bef0016c0f64005b03d70016c1b04005b0beb0016c265c005b02f90016c1a1c005b08c50016c1534005b00250016c320c005b098f0016c204c005b08610016c1a24005b05530016c2fc4005b0c950016c3404005b06bf0016c008c005b001d0016c32ec005b054f0016c01ec005b0aa30016c1a9c005b09db05f44008e1a16002381f08008e07ba002385f78008e07b2002381eb8008e17da002381ed8008e07be002384958008e03320bf8800fc003c003f0003000fc256c003f0d0b000fc0f84003f03dd000fc2fbc003f03d9000fc0f5c003f06c1000fc2fac003f054d000fc0094003f0bed000fc320c003f098f000fc204c003f0bf3000fc19cc003f0861000fc217c003f03db000fc0f7c003f067d000fc0ffc003f0691000fc0004003f02f5000fc154c003f0421000fc02e4003f0a1b000fc0b34003f001f0011c1b0c004700110011c001c0047054f0011c0fc400470aa30011c296c0047019b0011c2fa40047028d0011c0a3c0047040f0011c2f7c0047054b0011c1014004708630011c01140047006d01fd4007e0002001f80108007e1a16001f817a8007e17da001f80018007e17e6001f805c8007e1436001f81668007e05f2001f83398007e0d0e001f84628007e12b6001f81f08007e07ba001f85f78007e003e0023800e8153a00430d0b0010c0f84004303dd0010c2fbc004303d90010c0f5c00430bed0010c0f6c004303df0010c30340043092b0010c066c07e1001f86858007e17da001f85f98007e1436001f81cc8007e0d0e001f83958007e05f2001f83398007e118a001f84308007e10be001f85518007e14b6001f81088007e051a001f81478007e10aa001f842b8007e14a6001f81188007e0d2e001f86838007e04a6001f80d68007e0502001f811e8007e0716001f828981162003b0bed000ec2fac003b0997000ec342c003b0687000ec2fcc003b072b000ec0f84003b03dd000ec2fbc003b054d000ec0094003b0c83000ec263c003b0813000ec1a24003b03d9000ec154c003b03d7000ec169c003b078d000ec1964003b007b000ec00b4003b0c37000ec251c003b06bf000ec07a40e41) (ReplayFast.packedGroup 4 0x1a7001ac06cc006b073f001ac09840d2d003181ba800c6072e003185ef800c610c600318685800c607c2003181ee800c617de003181ec800c607ae003185f6800c607b6003181ef800c6125600318210800c6081e00318360800c617d6003182a6800c6004a00318641800c6131e00318348800c60d1200318343800c60ce6003185f9800c605ea0031805c800c617a20031850d800c601960031808c800c6059a0031834b800c60afe00318607800c600fa003182a7800c609520031845d800c611ea003184c280f4a005f0d0b0017c0f84005f03dd0017c2fec005f0bef0017c0f64005f03d70017c1b04005f0beb0017c1534005f00250017c2fcc005f0bed0017c19cc005f08610017c217c005f02f30017c1a3c005f06870017c0be4005f02f50017c2eec005f08c30017c007c005f0b050017c1d8c005f06c30017c0b5c005f00070017c2b64005f01190017c0fc4005f07eb0017c2cd41971001f85f58007e004a001f85f68007e1906001f84c78007e17e6001f86858007e0ce6001f84308007e10be001f833e8007e0d12001f81f08007e07ba001f85f78007e07b2001f81eb8007e0d7e001f80c18007e0096001f803a8007e0136001f83c68007e0a9e001f85518007e0e5e001f852d8007e17d2001f81668007e05de001f801d8007e0672001f82f18007e1062001f845f8007e0d4e001f866e8007e020207ec8007c000c001f0bed0007c2fac001f0c830007c342c001f03e10007c0f74001f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x35850e800d614a207168018c342c006303e10018c0f7400630bef0018c0f64006305530018c0004006300030018c204c0063000f0018c00bc00630bfb0018c0f5c006306c10018c2fb4006306870018c19cc00630bf30018c0afc00630cf70018c1fe4006300510018c1afc006303970018c0dd400630031001ac0e4c006b0d01001ac0264006b) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x2585f580096132e00258012800d61906003584c7800d61a1600358344800d617e60035817a800d6017200358010800d614360035837a800d6059a00358025800d600ea) (ReplayFast.packedGroup 0 0x1ac034c006b0023001ac012c006b0075001ac2874006b0a51038b4009617da))))))
def a22 : List (Nat × Nat) := [(7,0xff072030015c0ad0540278122071), (14,0xaa81c507003401800ae054026412207101f00dc04001f), (15,0x1c508003fc1c80c004e01c406002f014808003e011), (16,0xaaa0f80700300102071), (17,0xaaa0fc0700300102071), (18,0x1c507f83e01c00c004081c406002f014808003e011), (22,0x38a0ff07c83901c00c005702a013c09904882040e2020), (23,0x1c507f83901c20c005702b413c09004081c4060029), (24,0xff072030015c0ad05402780e2021), (26,0x7141fe0fc07c83b81c00c004c8250102071037017809e03e01800bc05202000f804401c004)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1690 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1690 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1690 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1690 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1690 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1690 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1690 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1690 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1690 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1690 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1690 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1690 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1690 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1690 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1690 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1690 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1690 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1690 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1690 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1690 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1690 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1690 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1690 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1690 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1690 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1690 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1690 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1690 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1690 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1690 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1690 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1690 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1690 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1690 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1690 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1690 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1690 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1690 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1690 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1690 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1690 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1690 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1690 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1690 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1690 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1690 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1690 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1690 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1690 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1690 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1690 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1690 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1690 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1690 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1690 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1690 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1690 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1690 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1690 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1690 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1690 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1690 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1690 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1690 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1690 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1690 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1690 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1690 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1690 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1690 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1690 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1690 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1690 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1690 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1690 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1690 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1690 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1690 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1690 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1690 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1690 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1690 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1690 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1690 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1690 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1690 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1690 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1690 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1690 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1690 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1690 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1690 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1690 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1690 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1690 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1690 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1690 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1690 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1690 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1690 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1690 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1690 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1690 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1690 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1690 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1690 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1690 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1690 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1690 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1690 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1690 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1690 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1690 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1690 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1690 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1690 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1690 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1690 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1690 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1690 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1690 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1690 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1690 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1690 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1690 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1690 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1690 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1690 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1690 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1690 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1690 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1690 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1690 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1690 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1690 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1690 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1690 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<1690 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<1690 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<1690 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<1690 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 40, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<1690 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<9064) : outRef i%2≠0 → outRef i/2<1690 ∧ newAt (outRef i/2)=i := by
  by_cases he0_71 : i<4544
  · by_cases he0_35 : i<2240
    · by_cases he0_17 : i<1088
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
              · by_cases he15_16 : i<1024
                · have h := routePg15 ⟨i-960,by omega⟩
                  rw [show 960+(i-960)=i by omega] at h
                  exact h
                · have h := routePg16 ⟨i-1024,by omega⟩
                  rw [show 1024+(i-1024)=i by omega] at h
                  exact h
      · by_cases he17_26 : i<1664
        · by_cases he17_21 : i<1344
          · by_cases he17_19 : i<1216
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
              · have h := routePg20 ⟨i-1280,by omega⟩
                rw [show 1280+(i-1280)=i by omega] at h
                exact h
          · by_cases he21_23 : i<1472
            · by_cases he21_22 : i<1408
              · have h := routePg21 ⟨i-1344,by omega⟩
                rw [show 1344+(i-1344)=i by omega] at h
                exact h
              · have h := routePg22 ⟨i-1408,by omega⟩
                rw [show 1408+(i-1408)=i by omega] at h
                exact h
            · by_cases he23_24 : i<1536
              · have h := routePg23 ⟨i-1472,by omega⟩
                rw [show 1472+(i-1472)=i by omega] at h
                exact h
              · by_cases he24_25 : i<1600
                · have h := routePg24 ⟨i-1536,by omega⟩
                  rw [show 1536+(i-1536)=i by omega] at h
                  exact h
                · have h := routePg25 ⟨i-1600,by omega⟩
                  rw [show 1600+(i-1600)=i by omega] at h
                  exact h
        · by_cases he26_30 : i<1920
          · by_cases he26_28 : i<1792
            · by_cases he26_27 : i<1728
              · have h := routePg26 ⟨i-1664,by omega⟩
                rw [show 1664+(i-1664)=i by omega] at h
                exact h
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
    · by_cases he35_53 : i<3392
      · by_cases he35_44 : i<2816
        · by_cases he35_39 : i<2496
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
              · have h := routePg38 ⟨i-2432,by omega⟩
                rw [show 2432+(i-2432)=i by omega] at h
                exact h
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
        · by_cases he44_48 : i<3072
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
              · have h := routePg47 ⟨i-3008,by omega⟩
                rw [show 3008+(i-3008)=i by omega] at h
                exact h
          · by_cases he48_50 : i<3200
            · by_cases he48_49 : i<3136
              · have h := routePg48 ⟨i-3072,by omega⟩
                rw [show 3072+(i-3072)=i by omega] at h
                exact h
              · have h := routePg49 ⟨i-3136,by omega⟩
                rw [show 3136+(i-3136)=i by omega] at h
                exact h
            · by_cases he50_51 : i<3264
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
      · by_cases he53_62 : i<3968
        · by_cases he53_57 : i<3648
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
              · by_cases he60_61 : i<3904
                · have h := routePg60 ⟨i-3840,by omega⟩
                  rw [show 3840+(i-3840)=i by omega] at h
                  exact h
                · have h := routePg61 ⟨i-3904,by omega⟩
                  rw [show 3904+(i-3904)=i by omega] at h
                  exact h
        · by_cases he62_66 : i<4224
          · by_cases he62_64 : i<4096
            · by_cases he62_63 : i<4032
              · have h := routePg62 ⟨i-3968,by omega⟩
                rw [show 3968+(i-3968)=i by omega] at h
                exact h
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
  · by_cases he71_106 : i<6784
    · by_cases he71_88 : i<5632
      · by_cases he71_79 : i<5056
        · by_cases he71_75 : i<4800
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
              · have h := routePg78 ⟨i-4992,by omega⟩
                rw [show 4992+(i-4992)=i by omega] at h
                exact h
        · by_cases he79_83 : i<5312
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
              · have h := routePg82 ⟨i-5248,by omega⟩
                rw [show 5248+(i-5248)=i by omega] at h
                exact h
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
              · by_cases he86_87 : i<5568
                · have h := routePg86 ⟨i-5504,by omega⟩
                  rw [show 5504+(i-5504)=i by omega] at h
                  exact h
                · have h := routePg87 ⟨i-5568,by omega⟩
                  rw [show 5568+(i-5568)=i by omega] at h
                  exact h
      · by_cases he88_97 : i<6208
        · by_cases he88_92 : i<5888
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
              · have h := routePg91 ⟨i-5824,by omega⟩
                rw [show 5824+(i-5824)=i by omega] at h
                exact h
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
              · by_cases he95_96 : i<6144
                · have h := routePg95 ⟨i-6080,by omega⟩
                  rw [show 6080+(i-6080)=i by omega] at h
                  exact h
                · have h := routePg96 ⟨i-6144,by omega⟩
                  rw [show 6144+(i-6144)=i by omega] at h
                  exact h
        · by_cases he97_101 : i<6464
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
              · have h := routePg100 ⟨i-6400,by omega⟩
                rw [show 6400+(i-6400)=i by omega] at h
                exact h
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
    · by_cases he106_124 : i<7936
      · by_cases he106_115 : i<7360
        · by_cases he106_110 : i<7040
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
              · have h := routePg109 ⟨i-6976,by omega⟩
                rw [show 6976+(i-6976)=i by omega] at h
                exact h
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
              · by_cases he122_123 : i<7872
                · have h := routePg122 ⟨i-7808,by omega⟩
                  rw [show 7808+(i-7808)=i by omega] at h
                  exact h
                · have h := routePg123 ⟨i-7872,by omega⟩
                  rw [show 7872+(i-7872)=i by omega] at h
                  exact h
      · by_cases he124_133 : i<8512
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<9064 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<9064 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<9064 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<9064 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<9064 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<9064 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<9064 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<9064 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<9064 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<9064 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<9064 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<9064 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<9064 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<9064 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<9064 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<9064 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<9064 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<9064 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<9064 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<9064 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<9064 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<9064 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<9064 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<9064 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<9064 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<9064 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 26, newAt (1664+i.val)<9064 → wantedMask (newAt (1664+i.val))=get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1690) : newAt i<9064 → wantedMask (newAt i)=get4 s23 i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
