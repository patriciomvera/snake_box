import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
  let v : Nat := (if page < 15 then (if page < 7 then (if page < 3 then (if page < 1 then 0xd643580d5d1d90d591d70d551d6a13681741c01db41981d941901d8418c6ae1b88a911c04abc322283fa0ae81614bc529a0aa81510148e20d1c3462e94ba22e86814072c95b25682ac14c85221468519102c10904183fe0fe03f704043130c4430c0c2c2cb0af42b80adc0f60664192 else (if page < 2 then 0x6722846105c41661803630d7d8e963a02d56231883620814a052586b6194145617d85d0511858615e891a22a880a1d6866a14a845a0c681c38c942d3bcd5aa3bd56ab3be56f5a1d2851a1111be2ec0baf2eb6873a14092225e107425bc7611ddc77da1ca863a13e842a06453aa18a818 else 0x7ea1e9380e203280c5dea7c15d427be5ef67bd1eab7a85e9c7a6dd3674d5dd75f317db5f897e5a286897a242887a1b684ca0e28246b35b8f6b3db905975aaa5549a844d8537367cd37567d52994a68de1677e8ba3368cdb2cd07a61e9c7aa631e89ca22e882a1a2855a07c515144450e)) else (if page < 5 then (if page < 4 then 0x59b566759bd66959b166b86dd4ee5579561556d55d5582419557d562853a11791b6131936244b84f2512916e4cd812e04f8f864a87ce24a08f75e1e904de1c902240783e624582a60a88ba20c7831a2128cee0d8835e22f82562ce8b360bc8a9229c8919ea5864de09875a1cc8725e9d else 0x9e023688c563258c527269d923218c8278e9c8e2778a022769be27619bd627d9dd26f485aa1639bc61669c7a1689cd26ee80ad9ad684dfc37f0a6c17f026bc7d0a7067cfa7037ae5eb89aee6b39ac9e257891e219b3e6ce61d987d61f187a8dd582c60be3488d26354947659b8a2d66a) else (if page < 6 then 0x6a1da6868c1941638d5b4520d4684dfd2ad47b51ae420501e3cfcdfb33a4bbc26008f61f0454e10743640b781e80542799987a62a9e1a5ae96da77a95a256995b275295be52f94d27459d1e4f393ca5029cc27be9cbe4fe9cba7d3920e48e9bfe4899bea7bb923248b9bf67c68ede3ba else 0x281ca0427ec9f627b09d8275499e219485620d081620287fd1fe8644190863e18f463718d863518d06281890620187461b17cc5f217bc5e517905e017585d517485d0173c5bf16c4598160057f15f055c5e9a6ae6145c0d7029bef6f51bd06e49b806dddb6b6d75b446b49aba6ab9a9b))) else (if page < 11 then (if page < 9 then (if page < 8 then 0x492524348f523848d523248c121747fd1fc445910e442d109441910243e50f543ad0cc42ed0b73ebcf7d3dc4f6435f8d7835ccd713580d5f355cd5234a4d1a3464d0833e4c6f31a4c61314cc523120c4730c4c17302cbfb2fe8be92f38a5c2964a552944a502934a412900a3d28e8a33 else 0xc281de07341ad06601950644138048c10a041c10403fc19b04000e8a48e920a4629126f05b9d6bb1aeb6b95960654594f647991b6459910643d90e62f18b462cd89f627989757694ac52a94a652953114c393074c0d3014bf52ed4bb12ea4b9d2e64b812cb4aed2574955251493124b) else (if page < 10 then 0x95e1d878f79d8475921947be9ef77bc5dd97619d667529d487511d3d74e1d3477891ec63e91ea63e107b41fd01861bdb366cd0fb23eb4fac2edcbb862408f2219c0e333552915864b2b462550823a48ef403c137402d0093da4f5d3d708e6048812123788021fd47f40d6c3220c78312 else 0x632a7699f067e89c367d592c270b9f4a41d90727c9906e7c79f163e99b2a7bc9eea7c89ef67b99c2a2b49c2278d87961e49de61e39b6677386966c79b1a7609dda7639d7dd278c264e1992a30897f62fd898e477979e26291da59589664709652188869a3eb86725ea8f9a5e395fe3e5)) else (if page < 13 then (if page < 12 then 0x584db0968f9a7b6700c772991b516d49b316cc1aa06a7da56648dbb56dbdb6e6db405b05a58c46fa267897e561796455016ffe91fa466911a44290fa43690ca42e90aa426908a41e906a41403e970a70e98962552de64be805a7339cb66fc94c49082d926ec03d490a40ed6e0642e1af else 0x559616c17ede89960167012edf7b74a5c1293e26c45aa44d5852248564ec1596c829168689d2f4494c782994a5e6bd1bdf87b81a100dc2027dbe3f505a1f477141c48470d40b18cd90c6c84a726428f81492291367ba7007b9e7a51f6002100708c323088c122f48c653e1316497511b) else (if page < 14 then 0x93ba6237f95f5b94161c18e8e74a941e64479964017ba606b81a25e1976e5d9991e64587d02f80a162bf78a60118fda74b0f7e39f7a29e397d21e2f8e86558957255a9761e508169fe17045dce798e3be90a5c0f81ba07092f1f847e023c970f5c51796e79596fc552767808483c4fdf else 0x786261575858007c41f5084da618847e3900f6e6987b42590900e5f37b3dccb68502015028dfd1b1d620224487006c81c0330c3537a3230398e83ed1348fc43f843ca09f827a0f504831270479139021c07d837109048720e3c3970811fdc8515d4d84824dd98a655f98b25cf7932622)))) else (if page < 23 then (if page < 19 then (if page < 17 then (if page < 16 then 0x97520d278a8aba0ae9da56d1da433801ad69d65b326491925497d11d6709a5858554fa4c618c668fd0a46b65a9c1ae230268d9a70690a0f398703a1138e7167d71da1448649d61124e60d322696b4c8980a0411c3f0011329c436f03b50574724ffb03b889f950e47f93da5e08e8a11a else 0x6c7e4b30a9e9173ee886c0829522692907741d82a277dd1e71925a3b6c1c2a46764deb1b782a362958a621a44361cfc6a5143c16c2004fbba46c2391aa4071021838a6c780a567c475f01d008568c437d3ee41bb40f086b6f1691e38cc66b1d750d51d79b1a89e99da12c0203243e05e) else (if page < 18 then 0x3f343292d88a8012543cd2d7de718420c65444a54a23f1135799c13329b5e77166e20516d058327289cb294cbd726aa1ad4bc13146e9de5e9caa0ba51d0fbd0eac36609643520f5c492121446b057045572306084d999dc05002131a9011085ad36e86f89290cec34e6ec41292c5cac4 else 0x5495ff768dec60ed5a6b0f65d240712729094936c5ea51ee855c4ce2349b40055276b024a0da52d9fdb0f719fb4208ded801615460940c86c902830dd46921dbc2e801c0e052a551200ddc3ae12b048804c01661c5c7101d6445714702441a503283234c8607486e91d4833246ecfce)) else (if page < 21 then (if page < 20 then 0x948844e9f08112863e52a7f9c7967c34398035a35a0b9881a12e84a8839011b167591a192925a35d510d2999a353620c791f184973d68f5b33b25388f5235f8d0233691d51526cfa5dc141844b11d94458bdda742075a0678c25421ede76d6c88e2d9b82545411da6d6d147b69f10886 else 0x7205c141bbe1ae79619fc9a0253f92004731440a6772584da8409d2d973a2789d7963c925501f23d48e76b547489909d623c54f071304ff3861c218925e3cb1c566a129aa1b960de6356ece559052c1c1117e582603269b6e046a791d007b05aca7b2db073b12406ec98e073e4938077) else (if page < 22 then 0x51e9aee9ede31b0190499804de3b138850704e81e07b15438923d43c04b5e3291547431d09d4c3c88f253c5dbfe3c81c283c8e7253c687c28291c2e3c64f14820d84736b24eb89022649da9b9e01651196bd4d820161fd98350bdc3564a584c1524f7219db17201c8772d1c821fcdc89 else 0x6b8c2a80d506cd44b448f10f02e982180c41a3467f12304d7089c7500cb838070960871b40174122c37414083780f581a829a0b5c06b031d331012797be68a1c281b611343818c9c2b40cfe0801a60e4a2a051338c6615b837a10360d832b1b51aea5125ba186ea2096e88d7b31b1ae9))) else (if page < 27 then (if page < 25 then (if page < 24 then 0x40f512b2b541c51a240b13c594671784bd29df983325e9a720db143789803ba81fd0ee77e85b01a29bb26ec011408f01658c2e14a98d14358531a694309be0158486e9ac1e7672b544a09356b8a451adb9ee0f1f077db487bf623901b61eb154c4c60179d2a030443b1a884650114755 else 0x88f5c749f2e577748e54d8e71f9594c9d1e8daa737878a40b9d0dbbe6ef676f9dfe4af8d967589ed4fed047648d1a794848f3d81485725b5846e14621b4cc81b907034f14f27090c6c50bd544d482d1bd919d6c008a108d83324918636111916441e11f631a14958207a6045e1da2094) else (if page < 26 then 0x191e38d8e3d9e8020049302adafb985023040727657285cfa9c71c4b8261d2074426e88e0a53e9c5e53c1f0269398f24d3706627989b64d4743a6271f123e288ea2db1f0e22971e5c7571ce35d8e2a3926bfa4fd9f8858886edb009ec05b5833e1449c8a31f7de000184ae2da89fe399 else 0x607a53b85420f872f544279158127f7a0af50cdd2e60554442f8076da41064f42b690306f403425cd1380cd4e0383566831b9cf28754ddb0860a02f716e2e413640813c24091716806f7565cc87f51cc795ea2e73c1a2e11f4008b6c063613c7257475ce38c8b627189844e01803408e)) else (if page < 29 then (if page < 28 then 0x1b98fb81920b815ffe5b31d5e11450f8e1b05c08b33ba21858c1e0ef05440616d0d9db4ed013f228038c0df867279fc1fe0bb54089b14bbb65960c5129e5a8983409b8e924e2854638485497f809d180960117fd98a261b760d8019521d1f602e5c59a0654b17e97af9a3122f6f6d823 else 0xf06746b6a52369aa5040f85afc0f256b190a9cc41bca5261081ff68dce2929575d0c11b97f25afdcd97a2dc2c0180b5b8c10bda42487b452454938b7e2fc0391093147c46d0a9846201d5ec0043451213f009015326325fddcff72f82768b28b1619c667d510508442d90c166a1bc8) else (if page < 30 then 0x480db4294e60b5228ce670a200a002884b96bc668601cca63161006720022b931d845a21ec17b721027775f61e08ac9cdf604c0d7454e26a94915ad0da66e219b5da261b544867c050a0ab822398da306203148e5038d861b28a892248aa56b45bc61151f691948650195464d6e51c65 else 0xa49139f4e31b0550b97ea5fad7ec851e12351016c65fa57e86f857f07401b0690e1cfe8ac60b3)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 15 then (if page < 7 then (if page < 3 then (if page < 1 then 0xa5f889d3985fa20c0697ea5fa97e01c84738cd297e906697e07c4089a5f8f331be501703b58563cc93bc01de97e3d1213c5aa297e706c4a351ed6a184a009d3c3d8e160a04875c1297e39ee97e14d147885152434f6d29894d00641af80633d0c1520ae9829119182b60a86f760b182d else (if page < 2 then 0xa5f8098a5f9b2663817159d3e97e74083cb74a297e134a97ea5f8144a5fa97ea5fa29f7419ce712e8062022297ea5fa97e02700b1035e97ea5fa97e11e697e11ea97e752297e62b55a302147ba5a89026a5f8f4b8e204a0392102795984c19062107a5fa97e860c09fa5f8cc69c3297e else 0xa5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5f9cdea5fa97ea5fa97ea5fa97ea5fa97ea5f87b75c0697ea5fa97ea5fa97ea5fa97ea5fa97e932e97ea5fa97ea5fa97ea5fa97ea5fa97e090a97ea5fa97ea5fa97ea5f8166a5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97e)) else (if page < 5 then (if page < 4 then 0xa5fa97ea5fa97ea5fa97ea5fa97e3d41477a5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97e167697ea5f8ca034d06e6a5fa97ea5f8aa8a5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5f8dda0b3a97ea5f8da7a5fa97e else 0xa5f8124a5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5f86bfa5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5f8769a5fa97ea5fa97ea5fa97ea5fa97ea5f80d4a5fa97ea5fa97ea5fa97ea5fa97ea5f8654a5fa97ea5fa97ea5fa97e4a3c5d0a5fa97ea5fa97ea5fa97e) else (if page < 6 then 0xa5fa97ea5fa97ea5fa97e328a97ea5fa97ea5f873aa5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97e708297ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97e1ce697ea5fa97ea5fa97ea5fa97e3aee97e014e97ea5fa97e1c2e97e else 0xa5fa97ea5fa97ea5fa97ea5fa97e6fa297ea5fa97e324e97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5f9d73a5fa97ea5fa97ea5f8a81a5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97e))) else (if page < 11 then (if page < 9 then (if page < 8 then 0xa5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97e620a97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa34d else 0xa5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97e) else (if page < 10 then 0x742e97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa784a5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97e else 0xa5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa0cfa5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5f86faa5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97e)) else (if page < 13 then (if page < 12 then 0xa5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5f9805a5fa97ea5fa97ea5fa97ea5fa97e else 0xa5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97e) else (if page < 14 then 0xa5fa97ea5fa81ca5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa2c2a5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97e else 0xa5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97e8cae97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97e)))) else (if page < 23 then (if page < 19 then (if page < 17 then (if page < 16 then 0xa5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97e8f1e97ea5fa97ea5fa97ea5f9d0fa5fa97ea5fa97ea5fa97e else 0xa5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa2c9) else (if page < 18 then 0xa5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97e else 0xa5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97e)) else (if page < 21 then (if page < 20 then 0xa5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97e else 0xa5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97e) else (if page < 22 then 0xa5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97e else 0xa5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97e))) else (if page < 27 then (if page < 25 then (if page < 24 then 0xa5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97e else 0xa5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97e) else (if page < 26 then 0xa5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97e else 0xa5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97e)) else (if page < 29 then (if page < 28 then 0xa5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97e else 0xa5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97e) else (if page < 30 then 0xa5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97e else 0x297ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97ea5fa97e)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 15 then (if page < 7 then (if page < 3 then (if page < 1 then (0x1ac05e02b005f602f015802f580b405600bd603b01680afb01680ac017ac05e02d015de02d015802fb01780b40572908fca42239c06e02f013ee02f013801f380dc052027dc052027003e701780a404f780a404e007dc05e029013c101080640230404201d008c101080740330404201f008c1010807c0330404201f00ec7c23b1f08cc7c2237c03e01b007c201f00b803e3a1198e8446100e805401b08074036015b601f00d802fb00f806c0176c07601d00ddb00f8074037d807c03a01b8c8447700f805c00f5c03e01900bee01f00c805e8804401a0099e02f00f803e780bc02200f9e01f008803ef00f804401f3405a01d006cd016803400b3403a00d002cd016804401b3403a011006da01d0088037a0110068016680b401a00b9a01d006802ed0088034017d008803401724052019004c9014804401324032011004d2019008802720110048016480a4012007c8044012007,0xaa50a770a4a0a1c09ee09c10993096609390923090d08df08b208840857082907fc07cf07a107730745071706e906bb06a5068f0679064b061e060805f205c50598056a053d050f04e104b4049e04710443041603e803ba038c035e0331030302d502a70279024b021e01f201c401960169013d010f00e100b30086005a002c0000) else (if page < 2 then (0x67817c0a204fa684768813408a00d9a04b0228036e8134096045d604f025802e7813409600bd604f026812ed813c09a04b9204702280273815c09e047ce04f024811eb813c092047c5032811400b8a0550228017140ca055022e2815409a045c5024811400b8a0650248117140aa049022cd024811400b9409a049022d5026812408b4109dd0426f41097d0425b41094d0423f4108ed0423341088d0018004101f00f00700300106082040820318102080c40438208102080e604082039010e0820408203d8102080f40430207f02080fe7612d9d847e7611d9d02e80f403e01e00ec06402abb01d80ac037ec07602b00df6033015806e6e12d9b847e6c07601f00e006e032013005adc0ee03700bdb81dc06e027b701b809c02f04062029008c101880b40230406202f008cbc25b2f094cbc23f2f08ecbc223880bc05600f9684a65a111,0xa2309f409de09b009820954092608f808ca089c086e0840081207e407b507860757072806f906ca069b066d063f061105fb05e505cf05b905a3058d05770561054b04e704b80489045a042b03fc03cd039e03880372035c02f802c9029b026e0258024201de01af01800151012300f500c700b1009b0085006f0059002c00160000) else (0xb1050824411b6209104682273c15e091047e7827c12208faf04f824411f5e091047821ebc12208f045d6824411a085cd04e82341179a091046822eb412208d045e482a4132089c90548244113920990488226a4132091044d4824411208599048822410b52091044821e040fe061020c081fc0e20418103f81e40830207f03e8106fe141bf84eefe137bf84befe129bf8476fe119bf8446040fe06f02fc081fc0ee06f8103f81ec0bf0207f03d81bff81ec0d603bfe07b035816ff81dc0ce037fe077033815ff81bc09e02ffe06f03380bff81bc0ce04ffe06f03580bff81bc0d604fda06502680b7681ac09a02dfe05f027807ff817c0ae04fae852ee815409a01dba05b0268076c815c092019a204d02480468813c092011a204f02680468813c09a049a785069e137a784be9e129a7847e9e111a703380dc05e028013c09400ea703380dc05e028013c08c00ea703380dc05e027812808c00e,0xad40aa50a760a470a1809e909ba098b095c092d08fe08cf08a008710842081307e407b507860757072806f906ca06b4069e06880672065c06460630061a05eb05bc058d055e0530050204d404a60478044a041c03ee03c0039203640336030802f202c402960268023a020c01de01b0019a0184016e01580142012c00c800640000))) else (if page < 5 then (if page < 4 then (0x3ec1760ab01ddd82ac13603bfb05f82ec0777e0bb04d80eefc1760ab01dde82ec15603bf605f02e016e0b2053025bd817c0b805b82c814c036f705b825c06fee0b705380dedc14e09701bdf82dc12e037bf05b829c06fee0bf05b829ee416e0a701bdf82e416e037f106082c4123e20b10548247c41820b1054f882c415a091f106082c415be20b105682a7c41620af048f883041620aff105882bc153e20b105782b7bc15e0a7047f782bc15608fed05882b414bd60bb05782aeec15e0ab045dd82bc15a0abe905882a414bce0b7053821f9c16e0af053db82bc14e087e705782a414f6e0af054829f841820a1048f08304142099e10508264123820a104c8247841820a104ef0828413a091c10508274123c20a104e8267841820a104ff0828413e091c1050827c123c20a104f82668413e099048f0828413e09dc1050827c13b4209f04e8246fc17609f04ddd827c13a09be106c8284133b209904a82276413209704aeb82dc12e087d705b827c12fae0b704c825f5c13e09904bd88284122089,0xc0e0bdf0bb00b810b520b230af40a9e0a480a1909ea09bb098c095d092e08ff08d008a108720843081407e507b607870758072906fa06cb069c066d063e060f05e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x1c20df06e8367841be0cf04ffe837419a09dfd070837413bc20dd0668277f41c20dd066fe83841ba0d5fd06e836c13bc20dd06d8277f41c20dd06df083741b60cdf906c8324133f20e106c8267841b20c904cfc83841b20c9f907083641abf20d906b8327841b20d704cfc83841b20d7e106c835c193e20e10688247c41a20c9048f883841a20c9f10688334123e20e10688337c41a20cf048f883841a20cff1068833c193dc0de068033c1940c60477703781a00cf065031809dde0df067813fb419a0c5046ee833418a08ded06e833418b9a0cb06282377419a0cb062f5833c19608beb06d833c1979e0cd065822fac19e0cd065f4832418a089d90648314113d20d90648317a41920c7062ec832418e0c5e7067831c10fae0cf063821f3c1920c7043f3833c1920c7d7067832418fca0c50428117941aa0c5022ea833418a045d5064831408b0006082f81780b80580283041620a1020e082fc142041bf05d82bc13f820bf057827f0417e0bb04fe082fc1760afc105f82ec16ff40be05e02ec1640aa04d7d82ec13603b,0xc5d0c2e0bff0bd00ba10b720b430b140ae50ab60a870a580a2909fa09cb099c096d093e090f08e008b108820853082407f507c607970768073906e3068d065e062f060005d105a205730544051504e604b704880459042a03fb03cc039d036e033f031002e102b202830254022501ce019f01700141011200e300b40085002f0000)) else (if page < 6 then (0x35c0afaa055d1028e681372409372039b3019d880c6bc05f5a02dab015d480a69c04f4a025a1010cf807e7403b3601b9700bca8056440231e00f8d006c5802e240130e00785002fe83ec1da0ddfd07d836c177fa0fb07582efe41ee0e906cfc83dc1ae0b7f907b839c16ff20f7073835fc41d20d1058f883b41a20b1f107683a4163e20ed0748347c41de0ed058f883bc19e0aff1077839c15fe20ef073833fc41de0eb067fe83b419a0adf1076833415bfa0f107682b7f41e20ed066fe83c41da0e5fd07683ac19be20ed07582b7c41da0eb066fe83c41da0ebf10748324153f20f107482a7e41e20e9064f883a41ca0a9f10748394193f20f10748397e41d20e7054f883a41ce0a9f1074839c193f20f1074839f841ba0d9050f0837c1ba0a1,0x90208ed08d808c308ae08990884086f085a08450830081b080607f107dc07c707b2079d07880773075e07490734071f070a06f506e006cb069c066d063e060f05e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x3e015c09803c00b8031c00ae04c018005c018fc05602600f802c00c7002b01300600160063f015009803e00a0031f009803c008c03198098026008c031f009c04c01e0038018fc07801f00e0013f806401e0090013f805601e0058013f804f01e003c013f804e01e0038013f804c01e0030013cc04c0130030013fc07c02400f80780087e02400f80730087e03c012007c0380043e01e009003c01c0021f80e004801f00c0010f807002400f00600087002400e60600087803801200700300043e019809003c0130021c00cc0480180098010f806402400f00480087003201200600240043301900900260120021f80ae04801f005c010f805702400f002e0087002b81200600170043f015809003e00b0021f00ac04801e0058010e005602400c002c0087e02a012007c0140043e015009003c00a0021c00a80480180050010cc05402400980280086402a01200480140043801200600118043e013c09003c0078021f809c04801f0038010fc04c02400f80180087c026012007800c0043801300900300060021c0090030004c0219e0c5060813c08a041e283138a044808207fc0fff607bf703bfa81d7bc0dfda06deb035f481a79c0cfca065df02fee81776c0b7b2059,0xe260ddd0d940d4b0d020cb90c7d0c410bf80bbc0b800b440b080acc0a900a540a0b09cf0986093d08f408ab086f082607dd0794074b070206b90670062705de0595054c050304ba0471042803df0396035a031102c8027f023601ed01b101680152013c0126011100fc00e700d200bd00a80093007e00690054003f002a00150000)))) else (if page < 11 then (if page < 9 then (if page < 8 then (0x1e00e005601c00c002cf806702b00f004e0167c033015807802600b3801980ac0300130059f00c805601e009002ce006402b00c004801666032015804c02400b38016c0ac03000d8059f00ae05601e005c02ce005702b00c002e0167e03e015007c03c00a3e01e00a803c01c0051f80e005401f00c0028f807002a00f006001478038015007003000a3e019c0a803c0138051c00cc0540180098028f806402a00f004801466032015004c02400a33016c0a802600d8051f00ae05401e005c028e005702a00c002e0147e03c00f8070011fc02b80f002e011fc02b00f002c011fc02a00f0028011fe03e013c07c03c007be01e009e03c01c003df80e004f01f00c001ef807002780f006000f7e033013c07c026007be019809e03c013003df80c804f01f009001ecc064027809804800f7c02b813c078017007bf015809e03e00b003df00ac04f01e005801ef805402780f002800f7c02780f002300f7e03e013807c03c0073e01e009c03c01c0039f00e004e01e00c001cfc06602700f804c00e7c03301380780260073f019009c03e0120039f00c804e01e009001cf805d02700f003a00e7c02b81380780170073e015809c03c00b0039f80a804e01f005001cf805402700f002800e7c02700f002300e7c027813807800f0073f01f009803e01e0031f009803c01cc031f00f004c01e00e0018fc07002600f806000c7c03801300780300063c01c00980380180031f80cc04c01f0098018f806602600f004c00c7003301300600260063f019009803e0120031980c804c0130090018,0x11e5119c1153110a10c11078102f0fe60f9d0f540f0b0ec20e790e300de70d9e0d550d0c0cc30c7a0c310be80b9f0b630b270aeb0aaf0a660a1d09d4098b094208f908b00867081e07d5078c0743070706be0675062c05e3059a0551050804bf0476042d03e4039b035f031602cd0291024801ff01b6016d012400db009200490000) else (0x1e00d005c7013801e700b801e7007801e7004801ee009003f802400f1404a0058a015002c5006801650068016a00d002c50048016c00f6005e005ed4757e8072ddd86d9d846affc07c01f00f0073fc07c03c00f80780387e03800f80730307c03800f00730307e03c01c007c0380183f01f00ce03e01e009df00e006701e00c004ef007003380e00600277e03e019807c03c0133e01980780398133e01e00cc03c01c0099f00e006601e00c004ce006601cc0c004cf007003300e00600267c03200f00730247e038019007c0300123e01c00c803c0180091f80cc06401f0098048f806603200f004c0247003301900600260123f01c00ba03e0180075f00cc05b01e0098036e006602d80c004c01b70032016c06002400db301900b6026012006df80f805701f00f002ef805701e00e602ef807802b80f00700177e038015c07c03000bbe01c00ae03c018005de00e005701c00c002efc06602b80f804c0177c033015c07802600bb801980ae030013005df80c805701f009002ef806402b80f004801766032015c04c02400bbe01740ae03c00e805dc00b6057018006c02efc07c02b00f80780167c02b00f00730167c03c015807803800b3f01c00ac03e0180059f00e005601e00c002c,0xe550e370e160df60dd60db60d970d790d580d370d160cf60cd70cb60ca50c940c840c6c0c540c3c0c240be80b9f0b630b270ade0a950a4c0a0309ba097e093508ec08b00867082b07e207990750070706be0675062c05e3059a0551050804cc0483043a03f103a8035f031602cd0284023b01f201a90160011700db009200490000)) else (if page < 10 then (0x1760b7059f2829410bca0a9052d4829410b32095042ce826412b5608d045cd82341171e08d045cb822410f8a0a5042e2825410b8a08d042d2823410b2a08d042e2822410b2a089042c6822410b16087f606b015fb035812f681ac057b40d604bce047013f7033809f2811404ba40ca045ea069032ed03481979808f5808f3808ed812c037740b601bee057023d902a80579804e8806402a01300900450024101e8076080f405b0407a03b8203900cc101c80a6080e406f28057d00ae50168096d0128017280a404b680a404b5808e7011ca023aa01d00af402a005c805400bd00c80576013b804ea0139602b005d600f005ec01e00bac01a00b,0x7c907a7078507630741071f06fd06db06b90697067506530631060f05ed05cb05a9058705650550052f050e04ed04cc04ab048a046904480427040603f203de03ca03a9038803670346033202db02ba02990278025702360215020201ef01ce01ae018d016d015a01470134011300f400d500b600a400920080005f003f00200000) else (0x1c50268127f41ea0d5fd07a8397f41f20f5fb075832fec1de0ebed07582afb41d60cbef07683afdc1ce0a7ef073829fdc1de0e7e9073829fdc1d20e7ef074839fa41ca0a5e90728317d41d20e5ed0748397ac1cfd60e5e7072fd836c197ba0db04dee836c197be0dd06dfb835c12fbe0d704bfb837c1afb20d704bec835c18fbe0d906bee835412bba0d5062ec835418bba0d906aed835f6c1abae0d5e406a03301900c50427e82f413bfa0bd056fe830417b820bd04efe82f41777a0bb04efc82e4133f20b9054fc8304173820b904ce082e4153f20b905bdc82dc133720b7054e082e416fe80bc05c02c8148094f504afa82969412bea0b9b9052de82e7d4167660a5,0x81907f607d407b20790076e074c072a070806e606c406a20680065e063c061a05f805d605b40592057d056805530531050f04ed04cb04a9048704650443042103ff03dd03bb039903770362034d033802ef02cd02ab0289026702450223020101df01bd019b017901570135011300f100a80093007e00690054003f002a00150000))) else (if page < 13 then (if page < 12 then (0x1978c6a0ba01d70237683800c1b68d5e0d606a01580a9b60d860d602b6b0343833809d6a0afe09c00e5a82bf8260031cf8e2a0e603372c38b83980cdcb0e060e403271637683900c9c08db20da02d6ec36183680b5b60d5e0d402a6b03438330099d58e820f003875639683a80d5d00e2e0ea03573e38a83a80d55501140840050012aa022810c00a00368832e8320091dac1f0078e28338181c405d710075c405b71006ddac1f807ce7c717e046dbd60689d5c687d1065fd0c65dcbc637cb8635c6c5fbc685f9bf45d3bf05d1ba05a9b4c57faa808604200180090007c83941b00c505c4001f80e106f03681b00d40680332000fd07d03e41b80bbf1070830417c0bc05802667407a01f00f007602a00d7e03b41ce0cc0567702f81600af053023bf81e00ef075039819dc507283378a0e5064c001e20ec074034015f1e02780f804001f00d005a3c05902b80f804001f00d71419a0c9c1008803c0120058f017807c02000f806802d2e03700f806002f015009afc07f03d01d80dc05e01f7c03c01d40c806002e8168099bc0be050027c134096,0xca10c6f0c3d0bf10bbf0b8d0b5b0b290af70ac50a930a610a2f09fd09cb099909670935090308d108920853082107fc07d907c307ad07970781075c0744072c071406fc06e406cc06b4069c0684066c0654063c0624060c05cd0583051204c80472041b03df0396034d032a030702bd0266020f01ec01b00159010200ab00490000) else (0xe282dc06fb00b8050026412c094b604800d8021f20e8070833c1920c6044710167c505d80ef0008203e01e00e006002f015009804000ef506e028013a08cfd07a83301900c50426402a01300890430212000fd07a03c41b80ad8003841bc0d50680317801740ac030010407b2e01f00dc06002f01500a401d0007883b81d00e10578246000f107703b01a00a9e2819409bc507c02400f0010005001ba01bb40d4066032702358f203301900c504af883901a80d106783141092e03700f806e03001780a805369813801cb4c09800c7141f00cc06402600f0018e283f01c00cc06401f00c1c507e03e01980c803e01e2000f807083701a80d006402801312e01f00dc06002f015003800f55001400600271009e041018008002200c0046e02f014009d04d02333c17c0b005782a814d55010a00a0036482c014009104702333015809c0478234109a00c805802a014009804882301092f03f81b80d806b02500ec055e00e806002e015c0ac0548298148030e004801a80cc06403000438019806a03301900c004ceac70303501980c9c408f017808201f00d0066b807c03001740b40540264b80dc03e01800bc047c80e005601a80cc06403000b3761abfab1c0c1c807f037819009fd40da0670330197d40da066032c115f80fb077837f901a80cc06402d01580a802200957404401200500180094501100480140060024bc0e803c01c00c80480149681d007803801900900292903a00f007003201200522207401e00e006402400a5040e803c01c00c8048014c6c5f905b00db1b17e415c02ebf45d105600b2fd1744150028,0x1268124511fc11cd11771161113e10b41078102f0fe60f9c0f520f090ea50e4e0e040de10d8a0d4b0d330cf70ca10c3d0c180bf30b9c0b450aee0a7d0a1909e70983093a08f108bf0876082d07bd075906dc0686063005f1059a054304f90496047e042503e903ad037e030f02c5027b022401cd0176011f00c80096006400320000)) else (if page < 14 then (0x2000fd07a037019a0ad8003f41f40f406e02ef8417c09f04d025811db80bc04e826812808cfe06002fc1740b60577b03781b00d7063025a000e106f03701a00a08003841bc0dc06c0343f81de0ea073033815d0007e83d01d80dc05e7402e01520a60520223d81dc0e8073831814d940aa04d023811808bf006002c41580a80486002c415c0ac0540242000f907b03d01d00b88003e41ec0f406c02e2000f907b03a01b00b88003f41f40f407602f2000fd07d03d01b80bcf806c83581a80c804c5280d405a026012c0152803400c00520260047e03741b40d40660273401600910470230111dc0b005782a814c08eee05f02c015e0aa0534001e20ee07603a01a12c03600c005a02a0064001c20dc06c0340141d00d8068032418c088d0058028012208e0446802c01400910470233401600a004882301110007083781b00d00504001e20ec07403401610007883b81d80d00584001e20ee07403401610007c83d01d00d805c6c02e014009904a02230014209e04e0260121bc0a004f826812c08ec8054024011208604263029812c08e044021ee01600a90530290111d00b805802a414c0a4f807483981c80c80545402601200890430213801a20ce0660320121e00e00688330190090fc07683a81c80cc0567602f01600ad0520233b01780ad0550290119d80bc05802b41540a4cc056027011a08a0426602b013809004682136018209d04c8222000fd07d03b01b90007c83a01aa0c505c57e07883341600ad0500238024010e2832410b55003e0110078012000f107083701b00a0048cb009a03c01800b4054024,0x1252120811be1175112c10e3109a105010060fbd0f730f2a0ee10e980e4f0e060dbc0d720d280cde0c940c4b0c010bb70b6e0b250adc0a930a4909ff09b5096c092308da0891084707fd07b30769071f06d6068d064405fb05b20569052004d7048e044503fc03b3036a032102d8028f0246020a01cd0183011000ed00ae00570000) else (0xe805c02c01520a4043fe83d01e20e106682efc41c20c5060824410bfc0fc07c0380102041d00580280136091045e803041520990488232000f1077033415a0918003f41f40f906682efc41ca0bc05682a812300070836c19e0cd0504b007602f01680a4019fa0f90740360183be09e04e026c115fc0f807b839816dcc0b605702a014ffc0fb0750368175b409e04e026c115a809c04c0254109c4067813f000a004101f00f007003001000440180088003c41dc0e8068030015c0a804800c3000d804101d80e005e02d01200823c07f02780f804001f00d0046fc07f03b01b80b604f01f00ee30069024811407002000c80523004901c008003201600a46006e02000c805002200797010406e02f015004400f2c02680ec05e02d01480765c06e01f00c005e026005fc839c1b00d006783241110007e83d01d80e105d8276000fd07a03c41b80cd05e5300b8050026812808800c9701b807c030017809801d2803400e006002901300925806c01e00c005a02a0124b007803001680a804800c9401a007003001480900112801c00c005202601200225806c01e00c005a0240064780bc03e010007c02c00e8f017807c02000f806801d1e01f008003e01a00b003a5c06e01f00c005e02a0074400a0030010004401c0088800c004001100700300111002800c004001100700323005801c00800320140044600b0038010006402c0148e00f004001d00d00500191c02e00f004001d00a003220050018008002200c00476833418a0b0050024411d0007883b019e0af048e803141400910470217c419a0c105682a81230007e83d01d60bb056c001fa0f407883ac1770007b83c41d80e70584001fa0fa07a03b01770007c83d81e80c905c7082e013209604a0222000fd07a03b01b80bb,0x144c140313ba1371132812df1296124c120211b9116f112510e910ad107110350ff90fbd0f810f5e0ed40e560de60d820d1e0cba0c630c0c0bb50b5e0b070ab10a5a0a0309ac095508fe08a7085007f907a2074b06f4069d064605ef0598054104ea0493043c03e5038e033702e10297024e020501bb0171012700dd0093004a0000))))) else (if page < 23 then (if page < 19 then (if page < 17 then (if page < 16 then (0x1f20f607a03c41c20d805c7e83c41c20d804e8247841600910470230111c408f01fc0b602000f8066fc03c41b00d00648318032011004eae0e282175707140cbac41ae05a02a63406002b815806c02080ec07002401074007001a80cc0640306ec06d03581a9c501c8064d120cc0266ae0660132fc02b00597e0150028d5c0ce0276c206a01532e02e80758d016c036c680ae01768606401235883581a805602a5fa05602a0058028e2c0e407001900c1b641c00da030016b8812808c016008202900c8046000fd07a036c17609de046af02d01580a9c08d860d502d015b811abc1ae05a02a7e83c41c20de06e02801230007e83d01c20db05dc7007802000e806803200c9701fc0d603e01800bc05400e8003f41c20de06c033c19bc20bc04e826812808ce2833410b2c02680f005e02d01500a72c15c0ac055f101820418003c41dc0d0066830415b4101d80c005a02000e802e000e106f03401920c104cfc03800f006a03301900c11c02680f004001d00d00525003701800b40520260044b007803001680a802200594012407003001480980491c01e008003a01a00880163c04f02080dc03e01a00cc40092030010004401c00c968110048014006002000b2f03b01b80d0067023009a5e07a03701b00d604a0154b40e806c0340194088024a08110048014006002000b1c02e00ec04001f00e8052000f1072833c18a0b08003e41e80d806482a6000f107703a01a00adfd07c83d81e20e805c7c83841bc0dc0680282000f10770324152091,0x1171111b10d2108910320fbf0f9a0f750f430ec30e770e450e200dfb0dd60db10d8c0d670d420d1d0cf80cd30cae0c6f0c300bf10bb20b4e0b040ac50a860a4709f109a7095008ec0895084c082907d207a30780072906d2067b062505ce0577052004c90472041b03c4036d031602bf0268021101ba0170012600dc0093004a0000) else (0x35881a80cc0648003f81f80f1074034019c0cc05802b81595500520190050027ab9ac758808f58804e800e006002000c80580280110070022fc07f03d01b80ae04f01f00df811a1c19c07f02f81531a02b8150037013e362e882b8150037013d540138034014009d805b8280132091043e3405702b007602bafc0900086da35783841b209902b01535883800c155005201100500275783800fe05f02a013f811abc0fe05f02a007eaa044009e049018008003a011aa80190088028013ac0cba1c50260123570714098048aa8013aa8110028013406002000c804401d2c0360134078030016809002355022004f02680c0040019008d3819c07f02d814009e04d023003aaa013402200d0034600b00380100064027d00dda023e7c6ed8c00e004001900980223005502480e0040019008f56381955025c06e03200f806002f014803800955009e0110078012aa04400a004f02280c004001100676a35781a80cc064aa8110027813408a0300148080022004e806ed03f81bc0c804f9401dc0ce04901800a4023d58e0655409701b80c803e01800bc05a00e002554017804401e004d5e0e003001680ac054b004f01800a404001900a0044019da8d5e02388013c092030010004400f2e02780f807603001780b404dc08d5e013e046af039f6a381d0018007f02080f00700300104780bc04f01f008003e016008ca00ce04901b80c0052011c680f907883b81a00af01b00a25006502480e0060029008f6a35781c80d40660324001f20e106f03701a0099e046af03f817c0a804f8f016c09e03e01d808003e00e88013c06002000880300111e02f00f807602000f807402d0007083781b00d00600278130090,0x135e132c12a11262124a1232121a119e113a10ee10af106310240fdb0f9c0f770f1e0ef90eba0e6e0e220dbc0d7d0d3e0d0c0cf40c810c1d0bb70b460b070abd0a980a800a3609df094509060893085407d40788073106970658060c059d0578052104bd04980473045b03f70393033c02d6027f023301dc0190012c00d500710000)) else (if page < 18 then (0x25004901b80c005e02901247007602000e805002200b8f01fc0ae037010007c0351c02e010407601f00e80663c05e02080dc03e0190074b00d804101780b404800c8f01fc09e02f010007c035f20f105802a4148088f106782ec15e0a6048da82aa838013806000e5fa2d383c01500700147c83c41dc0e106482c23005802080740320169401a006e02f01680a7e41920a905302901112c01800b405401d002c700b804100e8068033f20e5054829811174813809000e00432416e09f04e8266e9027812001e0085d204c0240030010aaa09e04c007803174813c09800f0062aa838013006000c5d204f027003c01cba409c04c0070031f20d5050026412d69c1980ae02600baaa83f015c07c01773f07e03c00f8070f90708274132088fd07d03c41c20cdfd06a8274134091ba05b02cc065c0c047e807c03b01800b405402000e806801940078030010007403401400880380192808c02dc0d003701800a40400190044e825807a01f00ec06002d012002f400f007003001680a80520260064780ae04f01f008003e0190074780bc05b02080ec03e0160074b80dc04101f00bc054011007720350198052025009002800d100278124060029010004401db00c805c02a014009904a0240109f809c048010407a010e800e003f81bc0c8060017eec03f817c0a804f9601b008a03c01800b400bb80a003e01800bc04c020008803801110027812406002f01000640231801c00800320160088017880f9048f4037681fc0de064017fc83781ae0cf06482dc12dc409b01fc0ce03e01c00a402d1c01d80b404001d00c802e5803b01800b404801d005eb107801c25011c01e00e0060029013008003a01a002f6a35785040d406602d015807803801900b403355038804101780b403e019,0x144a13f3139c134512ee1297124011e911a01157110b10bf1076102c0fe20f990f4f0f050ec90e8a0e4e0e0f0dd00d910d520d130cd40c950c590c1a0bdb0b9c0b600b240ae80ab90aa10a2509a9092b08ba084b07e70783071f06bd065905e905a00547050804b1043503d1037a0357030b02b5025101fa01a3017e00f300590000) else (0x6b032e871400bf40be05d82a813403ad6065d0e28217b81d20e705802bc15808e0454700b802000e8068019ac0cba1c502aee01f00f006e02f01680a805200c8003f41d80e4066032018a0bc0424600b003801000640280078003f41f40ec0708337000b004101f00c003a01900468706701fc0de064017e4030413e09104781300839701740ae05600aff41e20e806683041232e01f00ec06002f016809801d410368194078038019005358071410a065d5c1c5002eb032e87141ab55009e02f0078012000c105f02e015a09f048f2038016c06a03301900c0036d906483141600a0048823a5806c01e00c005a02900673e38a81fc0de04fc680b605702a004fbb00fe05f02a007f641ae0be050027c11d0007083781b00c90608247f01f20e10660324182099020d5409701b807c02f01680a403e004eac70307303900cc0649b04a016c07601f00dc0600290130022f017007c03c010007c03a01a0070032d80ec05e02780f806e02900f806402355038812e096019408202f0168046aa04a0070030014809804801100555409701b807c02f01680a401c004e204001e20d002080bc05a0290106001d008203e01900c004801d00cee03600f807803701780b4054029dc03e01d80c005e02d01200380192c08e00c005a02a010007403400cb702f010406e030017808003e00eb803e01e00dc03e01d00d006401dc4096047006002d010007400b550250030014809803200a003554088013c092030016808002355022005002780b4052020008cb80dc04f01f00dc05e029008c4009e04902080a4040011007554088013c08a030010004401f8004101f00c003a01900b00222004f02480c003e019008c7007801f00e805002200be205040aa041012007c03bc408f01fc0ae02000f80765003701800a4048019003cb00d8030016809003a0119601b009a03c01680a40232c01e00bc05a024008802e5c07f03380dc06002f0154a00d003701800bc052024,0x166f163d15f415c2155f151514e31474140313ac136212ff12b3125d121e11d51171111a10e810c3109110520ffb0f980f420eeb0eac0e6d0e2e0de50d8e0d2b0cb80c6c0bee0b720af50a820a0f099c092b08bb084c07dd076c06fc068d062905c3055d04f70493042f03c90366030f02b80261020a01b3015c010500ae00570000))) else (if page < 21 then (if page < 20 then (0x1c405f82bf581974aa81c5088013c08203000e804401dac0cba1c5072ca02300b701b80c005202000c804400bfa0ed07282f01700b204a7e83c41d80e8070832415fc406f027c1340960475fa05602a0082031008f101f40be05e023c1171c02e010404001d00a0033ab1c0caa812e032013c07c02f01680a4009c405f827eaa02100b0050027811406e030010006402200ac0027810407c03c01c00c004001f009e0010407c03c01c00c005e023010003b5884780ac05402780f804001f00e803b8a0e106a827c1232c01e00bc05a02a0088016e804001820be05c02b4038010aaa0f006601c0099740120010aaa0fc05601f00595541c009e030007aaa83801500600145d004c0063b5169c0b405602a5d004f007ae80270039fc0fc07c830002374023c09e02b813c07c022010006401d740b4e022ba45a90115d22d3827804401e8003e41e20e806c03401700b0d906a82f01700b205270835418209ff107083041760a904fc001820bb05c02c014009f8003e41e80f106c02e01532e03f81ac07603701800bc053c507e033019007c032c001fa0f907b036017197025c0ba05702b00dc03e018003a2004f02680c004001d008803af017007c03b010007c03a0140075f805602a00820318003f41e80cd05682777607140b40568f017807c02000f804e000e106a833c18a0a0027f883401820a004882301110007883b81d80c906282c35707140a204f008eae0e283579f01a80cc064a0030008203e01e00dc060020d6065d0e283301910007883941a00c50584d816c07601f00ec0700370136ae0e2815758197438a065d6065d0e2814409e011d5c1c5072c600b00490148080032014,0x133513121285125311d5117f112910df109310490ff20f650f420ea80e2b0dae0d2e0cf10c9a0c340bf50bd00b910b520b130aee0aaf0a8a0a650a2909a90984095f092008bc0873084407fb07a4074d06e9069f065505e2057e050f04d004860454040a03b3035d030602c702a20270020c01cd0183011f00fa00c8007c00570000) else (0xaf048823c1091408604250018007f02080e006001d008fb03781ae0cf064826412db00a004c82581119e0ca064831c15409a046021009ffa0f9068832418a0c1f1076039c1c20d006082c2000f907a03841920a9bc04901b80bc04001f00c805001d4e06701b80bc04f026811801d1e02f00f806e01f00e8068033c507f03f41f20f107703a01c20d406782401092e033813c07c03001780a401df20f107203501980c50548290123f20f107483501980c50427e83e41e20e106482e2000f907a03c4192099d841c506a5d008e027813809802e0104077d20e705f02dc1600af0555fa2e882b0150025fc07c027013007c03c0056e9027813809800f00575783800d406603201825c06e01f00bc054026008c001fa0f907583701798a0bc05d028013c09d04a0216e9027813009002080878a0e006a827013006002080865c03e01800bc04600ec6812805401a00820370178093f41f20bb05c02c8148094c003f814008203c01c00c00400110070023f41dc0ec07583281760aaec06082c015a0aa0526b032e955038a11002780c0052020008fe83e41ec0e8060c7009a03b0100074034019e283d81700b7059029812dc507c83c41d80e4068033c1600418003f41ca0dc06282f38183c00e1fa0f107703a01a00b0e2813400bc4097010405e02d008801e2005002680c005a020008803a000fe07c83d01d00e605c02dbb583f81f8081020fe83e81e20ec06e03075703381740ae056027012006ed5c5540e2844009e0300100064023f20f106a83141820b8054f6a357955025c072037019007c03b01800bc01c004aa804500e804401a0069e04902080ec06e01f00e8066740ba01f00f007602300d4b00d803c01680a80480118f017806e02f010007c03200e96010405a02a01480740230007e83d01d60cb05e4b00d604d01e00c005a024008f002fc1620ac03000b3ab1c0caa812e037019007c03701800bc01c004,0x15f815c915a7154314ed14b1144113f813a2135812e9128512211189112510b5105f10160fcc0fa70f410eeb0eac0e560e0a0dbe0d670d1d0cba0c6e0c0a0bc00b5a0b040a7a0a2409db095b091f08c80871080007b607910748072506ce066a060605c7057e051804a5044f03a8035c02fa02a3024c01e80191014700e3009a0000)) else (if page < 22 then (0x57416403a01b00cf5783800e6060fb07b83bc1c90007083781b00d004ecb80e406e03200f806e03001780b402400e0024780bc037010007c03400ef105f02bc1540a60476002dc13c09c04c82581280900444b80fe04f01f00c005e02a0076340e204b81e20ae03700f806000ebf05540e2024404a005e204b80dc04f01800bc00fdc0ea05802bc1580a6047022afc02b0120041018fe83e41ec0f1054e340570240082031ba011c056824411a03c010006800be20cf0578244118088e203c415a0a9aa81c409604a005a0290130046aa04b025003b01c00b4052026008e802c01400910470216e80278130041010dd004f0270082021ba00980480104043dac1f20c105f02c014007cba009c04c0104043a00cc05802801380970488220109fa0f904e02640820218003f41d60db066fc8270120041010ff03e41c20d606002d81320118003e41e20c90500264123c80cc06403141700a004c822010974813c09c04801040437481380980480104043ac0d0058028013c09804b82472f8714083ac425c06e032013c07c03001780b405201ffd07c83c41dc0d006482b7e41e20e106f0340140099fd07d83e41b20bb04cf6a2aa87141abac438807c03c01c2e8026006e02200b80280095541f80a803e00a2aa83f01c007c03055507e02780f801eafc03700c805c014004d006482c015a0a0048823bc419a0a9050027c1237401820a100f0072aa832013c04800f5d22aa83c013007000c55507002b80c002eaaa0e005601800595e09f0478212b412208d0434f824411e084cf04f823c109e20cf06682a414009104267824411e084afc5550096782bc11e084,0x12d7129a1268123911ef1157110010b710470fe30f700f240ecd0e6a0e2b0def0db00d3d0cf40cc40c5e0beb0ba20b630b240ae50a8c0a4d09dd09940957091b08b8086107f107a5075906f606d1064405ee0598054f051d04de04850446040703c8037c032602dd029e025f021301d4019501660137010800d900830054002f0000) else (0x3f81fa0f907883841920b604801e00e0060aa814e06701b80bc050027803801a009fe076033815c09203e01800bc05200bbc04f02680f8076030010007c03a011d6065d0e281b807c03b01b80bc05a029dc05e01b80c005e029010007c03200ec002c014009204101f00c0032011007554094021406e030014809002200ae2838419a0b005682a0140098048d540e20504078030017808003e00494046006e030014809803e019008d802801240820300168074032011b0057027810407c01f00e806401d9407803b01b80c005e02d014803a8013c06e03000f80640280110045540a081a007603801b80b4052011dc05001f00c005e02d01000440178005002080f807802900c8044019a00b704e826412208e04402138a0dd06682c01500a004c02463c07f02780ec04001f00e8046aa071025c12801780a4022006bc05c01f00ec03e01d00c803be01e008003e01d009803801955038812e04281b806002f0076e01f00ec05e02d0148038019fc0d604f02680ec05a02400660010407c03000e806401e0079e04d02080dc03e01d00d0067f813c06002f015008003e01a9400dc060029012003c00f1c01d808003a014007802e5806c02680c005a02900ec6006e029010007c032005fe07e83e41b80da06082ea000fd07c83bc1c80c9060db8178082037017807c023c408f008003e01d008801e2005002080b403a0110074400a0041014806402200c8003f81c20d5062828013d55038811e00f8064022009e2047805e02000f8064017c20cf05d827c12c0918c015c09201f00c80478814002080f00600208e017007601f00e80665004901b80bc05a0298003f41e80f10668277c41c20dc06c0304123f20e1066830413e091fd07882b41540a4048fd03041760b705501063803b00e806402200be200bc05a01f00e8047a083c01c00700306340e202a0082031aaa0f807801e00e1c407b02bc152096fd06d827c13a099e7e0f807801e00e15541e009e038007aaa83c013807000e55507803800e0060,0x1706167c15fc1580150414841408138b131812a7123411c3115410e5107610070f940f250eb50e520dee0d8a0d240cc20c610bfb0b990b370ad40a720a1009b90962090b08b4085e080707b1075a070306ac065505fc05a5055c051204c8047e043403ea03a10358030f02c6027c023201f301b40175013800fc00bd007e003f0000)))) else (if page < 27 then (if page < 25 then (if page < 24 then (0xe204b80dc03001780b404dc403701a006002f01680a6e8155038812808e046013809801e00e006002b014808003355025011801b80c005202000c805800f5f8aa81c4094047823003e01800a404001f00c8046aa04b80e406e032013c07c03701800bc05a0120025d20e283941c009804801040439701800ae05600c7880f005601e00e002c0085d006a033c17c0a004200780390007c83d81d00d8c105682a408374013c09801b805f81197438a05a02b5001f00c005e02a013008002200e00663605702b0120041018c001fa0f907b03ac19a0b804cf100b804101800b404001d006708324132096048fc03b81d00b005401f00f00700300120051700b705802a4148091043f101f809e03e01e003c0108c0154070037014808003e019008f6a37683c00e1da8d5e0f003847007602000f80740220058c00e006e02000f8064028008aa81c40940460070030014808003200a0037e83e81e20cd0608276000fd07883b81c80c906282c01230007e83e81aa0c505e5f805402400820318003c41dc0e706482c012397438a0e502ae36078830416202e01476b0e203c40f8078ba409c04c024002a010bc05801f00e004001f00d006402c0148003e41e80e7070033c1900c7062f402c01520a60447883901a00c105802bc13e0910426362e882b8158041018dd008c027013003801000580119781740ac02080f7b51d04d5f97438a0e003501980c1c58d6065d0e28392e9027813809802080865c06e02780f806002f014801f2e87141e0070035019b781ac0a004f827413008e045fe83841bc0d0064827c13355023c05e01d80dc04001f00700138a10007c03841a80d0066830413a098b505550480048021ab838a0b605701b809803e01800bc05202400755402f017007c03c00f807403200e0060013f41f20f107703a01a80d0067832018a084aa8111037017807c030017808003e0190026002400b004f024810407c03000c804401d550220084028013c08a0300168080032011ce03701a40bc04f0248114060020008803aaa01b80d003e01c00bc05a029007002000955025c12803280f807603701800bc052011,0x1864180d17b616f5167515ce152714c11482142b13c513881359131a12db125f121311af114b110f1085102f0fd80f670f350f030eac0e480dbb0d720d010cb70c780c210bef0ba30b640b180a9c0a2b09ef097f093308cd088e0869081d07de0792072e06e2067f062905b6053804f9045f03d2034802bb023101a4011a008d0000) else (0x4001f20e106803341700a004cf8839017c0af0548238109f20f107503a6e816c0b38003c41d00d406783141600848003e41e20ee072034019a0b0e283c41c20dc06c03501a00a08003c41c80d0066830415a08cf1077839015fc80de068033c1940c60578213841be0d404ff0837c1a80cfdf06e835012fd40e405b82a414fe20ef072033fab81cbb51d040e5fa0e106e835be41c20da06cf783a41c80abdf06a033c13fb40d606a7503981c974825809c04801b009a03c01800b404955025806c01d80c005a011002fc83a81d20a9e205041f20f607a00c005202000c804788033fd07303901760b00568292000f107203401980c806082bc1500910420107c41d80e80708304123fa0f907883b41d00e405bc001f20f10770340152091fd07c83c419e0af048eec009f1027407f02d80a803b2c01e00c005a02300e80465c03e01800bc04601f008dd00e205001800410185d00e203000820219400dc06002f0148054011740aa811e08c027813003e01b808003e01a008dd02bf155023009e04c02400b00370056362e887101e20ae02080c71b17443880f101700b2fd17442580ac05401340780300157101e20af054f1007b1801c00dc03e01900a00440118d038802e01600a3880fd07082f015a09d048fe83a81cc0bc05802b4155f20e505e02e01640ad04a71015a0a9048f101600af054dd208f027813809001f00ec040016008003a3c03e01d808003e01d00b003a000fc07b83841ba0d4068027757033813c011007dd00e2030013c09c04c0240083c407d03d017c0bc05c029011e08988013c09a030016808002200e9701b809e03701800bc054011e20274132091,0x130b12a7125112221200119c113810d4107010410fde0faf0f800f510f150ee60ece0ea90e7a0e4b0e1c0ded0dcb0da90d290cc30c940c160c000baa0b120ac90a730a1c09d309bb0971091a08c30877083807e1074706c7066e062205af057f0569050504c6046f041903c30393036302d60272020e01cf016900f8009400300000)) else (if page < 26 then (0x6b12e91554120010fd07883841bc0d70648282000f907883841bc0c90507c03800fe07803781900c004fe807172aa053825c0ce03f81780a004f01f00c005e00e0026ec2aa071423c05e01f008003e01900755403901b80c805e02780f806e03001780b404001f00c8048009f00f0070030010207f0307e83c41cc0e106682ef4014007003001680a404001d0088022fc07101e2065012fe83e41da0dd06af141fc0f907203781ae0d0066830014009f04e0244109c80cf05d82c015e09f0427e83e41e20ee075033c19bc80de068033c1940c905782a813408c04271018009f04c8246000f9078835019e0c906282c01090007883b81a80d006283041520848003f01c20de06d03501a00cc064c001fa0e106a033c1920c50507d83c41d80e407083401820b0fd07c83841bc0da0678337e41e20ee072034019a0c10587e83e41e20e406a033c18a0c00580210023fa0f9070837c1a80c18003f41e80df06b03501790007883b01c80d005782b7681a80cf04f827413208e0430213f41f20e106a033c19a099f9070834019a0c104cf101e20af056c001e20ee06a034018a0b00548212000fd07d03d01e20e605df101f20f10600046000fd07a03981760ad052f101c209f04cf101c209f04ef101f20e10600047880e104e8267b81c80be05d82c015e08e0427703901820be05782b411c084ee072030417c0af0548238109f20e106a034019a0c104fc001c20d806a033c1920a08003e41c20cf0668283e41c20cd06082c014009e04e82440c1fa0ed07302b7880fd07c83c6e8071003c01c0087101f20ea07202f8152096f9070837819a0c10488183880fd07c8386e8071013a01e0084001c20cd05d8274123f20f1070833415e091e106e835819bc20dd06b02777c1b80d605e028013a08c8003e41e20cf0568247880af0568247880e104f8277e41b40d904cc001f20e106e034019e0a0,0x15a31564150e14b7145413931313124511ef11a6112a10eb10af0ffd0fa70f510ec70e8a0e190da80d370cd30c700c1a0bb70b2d0ae40a8d0a3609c60970092708f70886082f07f2079b076b073b06fe06ce066b060805a5054f04f804ae0431040203d20393033c02e602b60277022d01e401b50186013000e600b6008600570000) else (0x8003c41c80c9062830415e0910470107e41e20ee06803241820b0f107083301900c50608246000f907a03a01a80c80608284123f20f1072032018a0c105802a4122084c6c0ae05602a0082031d0062830416009f0488223c41c80d406683141820b005702b413c0910420107c41da0e9070834018a0c1058024411d0006082f815a099048dfa05602a0120041018f203841a80d10678314109e20e406a03141820af0548244108041bf45d105602a0082031ba01c40708078039d00dda5540e204b825803001780b4023ac4ba05558f00f805e02000f804c0237e8ba21c407880b0051da8d5e5d02aaca00d003701800a4022007ed455503501980c802200500180097e8ba21c409402e01580a8050026412803000bf1025804d01780b40532c01d80c005a029008802f880cc05401e00e004c0140083781ba0d906a033c17c0a004f8247e41e20e706a83141832c035810406002d012007402382041010f141900bc05c028013a09904882171413a091046821b7c1b60bc0500274129a00c906082b414009d048823fc41c80d4062830414009d04882381090007083501a00cf064828013bac425c06e03200f806002f01680a401dd58e065fa2aa04b81580a8037019007c03001780380096a0aaa0e004f02700c0041010f002780c004f017803c009e20e406a03141820a004c824411c084d5e12e03901b80c803e01800bc05a02901100380099c0c505802b814009e0488217c41c80d40688314122084e406a034018a0b0050027412208ee407083501a20c50488212000f906c035c1740b8059c001e20e106f033414009db5055507002601200600208087c41c20de06a03241820a004eda82aa8260120041010804ad4024009e02f009003c00997438a0d5060827c0c1c20df060827ee80278120041010fa03901a80cc06403141780b80597c836018a0a004c8216000f9070835019e0c90504001f20f1070837819e09f04efe83e41e20e406d833c19bfa0f9078839019e0cd05dd0018004101f00c004a0208003c41c80d006082c015e09f047554027807c01e004,0x17c8174a16f4169e162d15b01564150e146a13ed13a3135713011284123811f91179115410fd10b1107f10280fb50f1b0ed10e7a0e160da60d5d0cf90cd70c660c2a0be10b7e0b010a9d0a1d0969090308ad08300789072606d00660060a05b3055c04f60493043a03e103950366032702b7026e021701b3015d010700b0003f0000))) else (if page < 29 then (if page < 28 then (0x71025802f016809003a011aa8023ed455504800438813a03f81ac05a01adda1c40788380102041fd07b83d41d40da05bf400e204b82500e003000c005e029008f1015e0a9048e5c0e202b8122041018eaf2fd07101f00af04802040e004101880b0041ac0aa81c407f03e81c20c0057028413c09802700f806e02e007801ae8047013c09c02680ec040014cb81c408003c41a00c005702b0150020e203ec1ce0dc06b83341780bb05c02c813a0948003f41f40d505e0277e41e20c105f02f0140091d601c5066032000b5500bc03e01e00e004001f00e806402200e00265d0e28330190065d6207f02f815009fdac1c80d5066032018a0c105d82100f807802080c38a0cc06402b0058005cbc5f905d02b80bc05c027808003e01d00a47007802000e804c019fc09e03b00f807403201100665c07803301820be05c02040fe050027811405201f00e8064023ca0c505c02c01520888800c005e02000f8044018008aa812808c00dc060029013008003200ac6c5d109402d815c0ac05401a00610007883b81ca0d0062dd004f02700b601be2820409d0007e83c41c20df06a02f014009d048f0235797402000fd070837c1a80d0064828012205402080f804001f00e803a000fd07c83c41d00e407083441820b78003f41f20f10708304177740aa80e106082840a003c01c00c00320110027e83e41c20de0680282000f107703901a00c9062830415b0007e83c41dc0e406483141820918003f41e20e106f032418a0a0fd07883841bc0cc0628304123dac1fc0e50708314182081020dd004f027013005c02080ec07003701000239f83f81f80f804081077683f81f80e004081077683f81e00e00408106000fd07c83c41d20bb8003f41f20e106c82ef8a10007f03f41f20e406a03301820bf05b82c0140085dda0fe07c0380102041e284001fa0f1072035019e0c90584001fa0f1072035019e0c906282c0109dac1fc0f80408106000f907a035c18e0b88003f41f20ef072033418a0c18003f41e20e40678334161ec0be05d82e012c09001b0043f81f00f0067020409c041e284001fa0f1070833819a0c1fe07e038015808103e0104059dac1de0e406483040f80788003f41ca0e006a033018a0c105c02bc122041,0x198b1934191c18ea18a01854180b178b175b170f1675159a153414b4141c13d2137c133d12a312641225117e113410a7105d0ffb0f2d0ee40e800e000d8d0d430d040ce10c630b6e0af00a9909ff09b6094508d40870080d07a7071a06ce0682063605ec05a204f004a4043303b50376032c02c80271020e01b8015400f100980000) else (0x5d006c0314182088011007803001200300126811408203001680a404001d00c80478a0e006603200ca0608003f41f20f106803141820afd601c50728156000fe078839418a0b00574b00d803b01800bc05a00ce283f81e20e4066032018209f0488214102060cb80ba05702b013c09c01f00c004000cbf40ac04e010407bf00ef07483901900a88003f41e20ee072035019a0c505802441097e02000f107703501a00cd0628304108068028012408203000e8047f41e20e807383401820afa0813408a041018008003a014008803b8a0c105b828013e0990477883841820be05e02e015e0a0e283e81820bb05b826a000fd07c83c41dc0d00584001e20e4070835018a0c105782a41097e0ba0110064830414009d028013c09a041018004401dbb41fc0e00668274102041ce01ef2037c1a80c5060828013a0990427883a01c20d70648318111e20e406a03141820ad04e8244110084ba012e037010407c030017806c02e0120088038009cf8d861c5035013c07c03001780a404001f00d4001fa0e106f03501980c506082f013b74038a0e106082f01760a000f0072fd174418204101600a32e87141c005102780472e03d818209601d00db2e037c1a80c105e02740740368003f41be0d906a02f014009de283f41e20e106a03381820bc05d8277c01c00d206602a01300900450025f80608104058028aa81c409704a005e029008803f2e17e025c0ba05702b00dc03e017804401d55008a017005002757155038a11002780c005a020008803aaa04b80dc06701f00c005e02d00700133018a0ac04802341151002280c00400110070017b51abc29c0ce03701900bc054028013c09200eeac70308883380c805e028013c07c030017803ad4038012006002780bc01e004d5c5d20e2833815c09e048021009e00f8003f41f20f1068833418a0bcd5c0f907883301820bf0408106000f907883901c20de06a03141400848003c41d80e406a03141600ab04882131a02d815c09e04e02600bc04f01c0080011ac0cba1c506782f814009f04ee342e8155038814104e024408202b00cd540e2050404001d00d00640237403880f907083031b174438809102080c71a071015809101580a3880f807002440f006001700a31b17443880b001700a3f417a04edd8073,0x1a07197a18fe18b41850181e17c7177016d81658161915d01545146a14141396133f12dc1292123b11bd110910b0109b102b0fd50f580eb10e170d990d260cda0c8e0c420bdc0b780afa0a8b0a4c09e60959091a089a081a07d1077a06e0064605e0056004fc04960418039a030d02a7022701c10182013600ea0086003a00180000)) else (if page < 30 then (0x31a071012202e0167101fa0f1070837813e091032fe83c41d80e106803341760b08003f41c20de06802641232c08e013408a04101800b405402000e8052e8044013c09c048013c09a0300105fa2e884a01580a801c00c004c008aa8111037017808203e01800bc04001f0088012fc15502200c1028012408203000f8044009bb0ba055408f03901a80c102f010407c01f0075d02aa83e01c00780304001fa0f9072838418a0c1ed46af2aa04b80dc06401f00c005e02d0070013b51abcba455504c0062e9155028209c04800f807603801800bc05a02000c8043811abcaa814102f015009203e010007c03200e00246009203801000640270007e83d01e20eb07303801a80cc062830417809cd625d22aa827003955025c110037011408203e01b80c005e02d010004401d55028203e01d80e006002f016808003a01900a5540a080ec06002d015008003a006c104e826411e084ba011806f035017c0a004f826011c08401c00800118a0c10500274134085e6064031c12fd40cc065826f5019e0c704f8274136084e407083781a80c5060827c122084020d5409b04b82500b603700f807003701800bc052004c6813609704a016c0ae05401b808a03e01c00c005e029f107083781920c104cfc83c41c80d0066830415f7e815009802080e6e8037817c0a004f826007803801800a404001d0088038019ab838a0cc0645d008c02701300380148058023c506a82172e83301900c502a8116000fd07c83c41720a802080c75881fc0de064027d380dc05e02c813c094049022803a9c06e02f013c0940490228038013780b005701f008003e0190070022000fd07a03981b80c505e7e83841a80d006082f013b1c02e00f004001d009e5c07d03d818208401d00db8a0f9078038419c0cd0187141f20e1067033413c01ed5e1c507e039019c0c804f01fc0f805e02780f805e01e00e8046aa044418a05502280f007002000e80663005702380e004001900a4700b604b0208074033c507c838419c0cd02ff5635781cf6014009a03c01800b4052020008803be41a80bc05b828013a09904671005a013008f101e20c003c00b8050013008c6006e029010007c032014008f101c20c003c0078030013008f410e201f00f00720386f03501820be04f826411c084,0x19fa19bb195718f4189d1812179f172c16921605156b151f14c8142e13e2132e1287123d1198115910a5100b0f980f5c0eb50e6c0e3d0e0e0db80d3b0c940be00b970b410b020a410a0f09a90986093a08d60897082607b5074606ef0699064f05f6059f0548047a03fa03a30359030f02ea026e020b01db0177011300af00630000) else (0x5fa2e8155438a10007e83e41e20e4070834019e0c506002b812204f02080f8061740aaa10007e83e41c20de068030015c0ac054024409e04101f00c2e8155438a0e106002b81580a8050824409e04101f00e0061abcba055507001838a0fd07c83c41c80d00408104063ab8ba055507e83c415c09104081fc083ab8ba055507e83c418209104081fc083740aaa0f804882040fe041e204001fa0f106782bc1230007e83c41c80d005f02dc15e0aa048e5c0e203c4122041018f6a3581744aaa1c408003f41e20e106c828013809103f810407d5541f80e106c828013809104081fc083970aaa0d905d027013009104081fc083740aaa0fc07c01f00f1ab838a0fd07883841b20c10500270122081020f142000fd07c83901c20d40680280109da8ba05550700183c41dc0e706803301600ac054c001f20e4070835019e0c50500213741ac0c504dc001fa0e106f033c132091,0xa93099108b607f507b6074506c5064505ec0595051704cb03fd037d02fd02b102170199015a00f7008600570000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1942 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<10532 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank) i else 0x40000000001000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000012202001200018021000040000002000000000000000080024001000000000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<10533 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<10533 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<10533 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<10533 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<10533 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<10533 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<10533 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<10533 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<10533 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<10533 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<10533 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<10533 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<10533 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<10533 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<10533 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<10533 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<10533 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<10533 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<10533 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<10533 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<10533 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<10533 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<10533 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<10533 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<10533 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<10533 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<10533 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val)<10533 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val)<10533 ∧ rawSeed (1792+i.val)=rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val)<10533 ∧ rawSeed (1856+i.val)=rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg30 : ∀ i : Fin 22, refAt (1920+i.val)<10533 ∧ rawSeed (1920+i.val)=rootMask (refAt (1920+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1942) : refAt i<10533 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<10533, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1942) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<10533, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1942
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4ff8631813fe18d204ff84c3813fe12fe04ff84bd813fe064204ff802a813fe095a04ff82e0813fe0b7a04ff82dc813fe0b6a04ff812b813fe0b7604ff82df813fe096604ff8247813fe017e04ff8061813fe019a04ff81b9813fe1b2a04ff83c0813fe03b204ff80e9813fe0c0204ff8301813fe0c0a04ff8015834b206e705af01b9c16cc06e705b701b9c27ec06e70c6301b9c170406e705bd01b9c16e406e705b501b9c263c06e705d501b9c0a8c06e707b901b9c198406e7030101b9c26040c010363826280d8e04ae036381e980d8e0b5e036382d980d8e0b6e0363805880d8e063a0363844980d8e063e0363819080d8e156a036386df80d8e0b720363879680d8e0b6a036382e880d8e0b620363864480d8e187a036385d680d8e0c060363830280d8e09620363809980d8e06c60373863480dce04860373813e80dce042e0373810a80dce12b2037384ce80dce187e037386ed80dce10ea0373843b80dce05c6037380d780dce0c020373875e80dce15060373805f80dce0b560373806680dce156609be81b1c224c06c70ab501b1c16e406c705b501b1c3cb406c705d101b1c322406c7060301b1c12c406c705af01b1c30f406c7060501b1c2eb406c705b101b1c095c06c705b301b1c36cc06c70f0101b1c0b8c06c701a901b1c068406c7036301b9c0c0406e70d9d01b9c098c06e705ff01b9c01c406e70373027fc00ac09ff0b45027fc2bbc09ff0037027fc033409ff08cb027fc12b4102d0373844980dce156a037382dc80dce0b6a037382d880dce0ba20373819080dce119a0373846980dce152e037384b580dce059e0373800680dce0c020373829080dce187e037380ee80dce1b960c6281b1c36cc06c702e301b1c04cc06c704b101b1c2ad406c705b901b1c16d406c705b101b1c174406c706f101b1c1ee406c7030501b1c317406c7036301b9c233406e708d301b9c12b406e700bf01b9c031406e700cd01b9c3a8c06e7062501b9c2a0c06e709bf02d540d8e02660363825880d8e156a036382dc80d8e0b6a036382d880d8e024a0363801580d8e09fe0363846580d8e06e6036384e080d8e0be60363854180d8e06c60591801182d4206e7049701b9c126c06e70a4301b9c0dcc0b23008f0340413fe005604ff855a813fe0b7204ff82da813fe0b6204ff82d9813fe095a04ff84f2813fe017e04ff84f1813fe150604ff8062813fe018e04ff8066813fe138204ff82fa813fe164604ff8505813fe0e5a04ff839d813fe0bfe04ff8303813fe05b604ff8173813fe09fe0591828c8164605820a308262c0f4c098b05af0262c16cc098b05b70262c16ec098b05bf0262c1884098b083f0262c0554098b015b0262c055c098b01590262c02c4098b031d0262c28ac098b08870262c2c1c098b0b010262c230c098b05c30262c1704098b08930262c16f4098b03210262c36fc098b09fb0262c25ec098b09590262c25d4098b05b90262c3494098b08090262c16d4098b0f0b0262c16c4098b02e30262c06a4098b01af0262c06cc098b01a10262c2c0c098b0a950262c1744098b0b050262c12cc098b048f0262c12b4098b0c690262c13140b2306f102c8c1ee40b230c5d02c8c27640b23098f02c8c1f0c0b23003902c8c1e940b230b4702c8c01440b23060702c8c1644111f02db044741316091e04c582db813160b7604c582df81316060204c586ce8131604b604c582ff813160bf604c5801b8131600620bb481e9c055407a7015b01e9c056407a700b101e9c0c7407a70f1d01e9c224c07a7032101e9c36fc07a70f1f01e9c28ac07a70b0101e9c0dbc07a703d30262c2a0c098b05ab0262c270c098b04c10262c130c098b04c5046fc2e7411bf0c61046fc16dc11bf05e1046fc210411bf0621046fc1fd411bf0983046fc265411bf0d25046fc3c2c11bf01a9046fc06bc11bf01b3046fc068411bf09c9046fc273c11bf05d1046fc272c11bf08df04cfc36741e2108df83108237e132a08df86348237e0fea08df84c18237e1e1608df81718237e14b608df83788237e0f7208df81828237e18ba08df81368237e1d7208df83f28237e0bce08df801c8237e11be099f85a38267e00a2099f83ec8267e0b22099f816d8223a07a7089301e9c0c8407a7048b01e9c122407a7048d01e9c207407a707f501e9c260c07a7099501e9c349407a70f0b01e9c0b8c07a701a901e9c06bc07a701b301e9c068407a709c901e9c273c07a705d101e9c272c07a704ad01e9c31a407a7012501e9c267c07a70bb501e9c014407a7030101e9c237c07a70305037840dbe06de03d381e983c8615060f2184e1816aa1e3f0f1d078fc224c1e3f0dbf078fc0c841e3f0155078fc056c1e3f00b1078fc0c741e3f0f1f0790c171c1e430aa30790c35641e430aab0790c1fd41e4309830790c3c841e4f0f2b0793c0bc41e4f01df0793c07741e4f01d90793c17441e4f0aa50793c3c141e4f04ab079343cae11260f2b84c183cae0fea0f2b80aa83cae02b60f2b855183cae04ae0f2b82e383cae15560f2b819083cae063a0f2b879483cae0b1a0f2b863a83cae18c60f2b82e883cae03660f2b858d83cae19860f2b86bb83cae19460f2b85ac83cae1e260b1c8794c1fd41e5303210794c3ae41e530a610794c33741e5302630794c17441e53051f04de43c8611260f2184c183c8603a60f21864883c8618de0f21847483ae21e3f0f1d078fc224c1e3f0dbf078fc056c1e3f031d078fc3c841e3f0c3d078fc17441e3f0f1f0794c3cb41e490f21878e83c8611260f2186df83c8606420f21818f83c8602b60f21805883c8606360f21818e83c861e420f29879283ca61e5a0f29812b83ca60ba20f29879583ca619120f29810c83ca61cea0f29863483ca605e20f2980ee83ca21e5702570795c0c741e5708930795c36fc1e570f2d0795c3c8c1e550f2d844983cb606420f2d818f83cb606460f2d828f83cb61b0e0f2d852f835ea1e5708930795c0c841e570d5f0795c17041e5705bd0795c16e41e5705b50795c3cac0ba1) (ReplayFast.packedGroup 3 0x4ff82de813fe0b7204ff82da813fe0b6204ff84e0813fe103a04ff8541813fe04ae04ff8256813fe00aa04ff827f816461ca6059182e881646017e059182e4816460b9a059182e781646018e05918017816460f36059182938164610060591816e816460bea0591845e8164604f2059180d4816461b7a06f2827fc16bc09ff05b3027fc16dc09ff05bb027fc16fc09ff0823027fc206409ff0659027fc170409ff05bd027fc16e409ff05b5027fc16c409ff09c1027fc207409ff0a83027fc117c09ff0e91027fc2e9c09ff0257027fc188409ff075b027fc2aac09ff0987027fc31a409ff082f027fc13fc0b2305f502c8c09e40b2301a90379413fe0b5e04ff82d9813fe0b6e04ff83ad813fe13f6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5b502c8c16c40b2309c102c8c20740b230a8302c8c394c0b2305d102c8c172c0b2305cd02c8c32c40b23051702c8c17d40b230f1502c8c014c0b23068302c8c2c940b23030502c8c09cc0b230c6702c8c03140b23078d02c8c0b640cf904ff8092813fe0b5e04ff82d9813fe0b6e04ff82dd813fe0b7e04ff8411813fe103204ff832c813fe0b82) (ReplayFast.packedGroup 1 0xb2301af02c8c095c0b230ef902c8c16bc0b2305b302c8c16dc0b2305bb02c8c16fc0b23082302c8c20640b23065902c8c17040b2305bd02c8c16e40b23))))
def a0 : List (Nat × Nat) := [(433,0x2aa83f41f20e104882040fe041), (439,0xba055507e03c00f8070), (441,0x1ac0ba21c508c04001fa0f107083781a00cf0640080032014), (489,0xba055504882040fe041), (610,0xaaa0f004882040fe041), (639,0x3b51744aaa10007e83c41c20c004881fc09e04101f00c003e019), (712,0x3b51744aaa10007e83c41c20ce060026412207f02080f806001f), (1940,0xd5c1c508003e41e20e106a03401980b0)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x36385d380d8e0b8a0363841780d8e1b4a036384e380d8e017a0363828f80d8e0646036381b180f4e131e03d3853080f4e04a603d3813180f4e0dba03d384de80f4e042203d3870c80f4e18e603d382a380f4e0a9a0c5481b1c171c06c705bb01b1c16fc06c7082301b1c270406c7081901b1c207406c70dfb01b1c261406c7098701b1c25d406c7097f01b1c27ec06c70aab01b1c0be406c7024f01b1c3afc06c70cc301b1c32a406c7085301b1c231406c70ee501b1c2a8406c7091301b1c346406c7010707124014e02aa005380ad8014e01620053818d8014e063a005381e98014e0b5e005382d98014e0b6e005382dd8014e0b7e005383108014e107e005382628014e00a6036382e380d8e1546036386d280d8e1032036385d380d8e04ae0363844980d8e0cb20363819080d8e1b7e0363855580d8e13f6036384bd80d8e130e0363841780d8e06c6079b82e881e6e03be079b80d981e6e0b22079b83c681e6e0b1a079b865181e6e1986079b86bb81e6e1e26079b85ac82c720f1b01df03c6c147c0f1b089303c6c0c840f1b025703c6c35ec0f1b0a6103c6c098c137904ff8449813fe064204ff8648813fe18de04ff85308198a06c7089301b1c2ad406c705b901b1c16d406c705c701b1c206406c7065901b1c16bc06c705b301b1c16dc06c7098701b1c25fc06c7097b01b1c27ec06c70aab01b1c0c8406c7031f01b1c16ec06c705bf01b1c117c06c70e9101b1c095c06c7082301b1c0c8c06c70c8901b1c318c06c70f0501b1c275406c70c3f01b1c0b8c06c701af01b1c068406c704b101b1c2a9406c70d6501b1c3af406c70aa101b1c02fc06c700cd01b1c08c406c708c501b1c074c06c70c9101b1c3374131d02318015834b200a704c50029c0f4c00a705af0029c16cc00a705b70029c16ec00a705bf0029c188400a701550029c056c00a701570029c02c400a7031b0029c0c7400a700530118c36640463085f0118c2bf4046305fd0118c37dc046305790118c3184046308190118c0c8404630ab50118c36fc046309fb0118c25ec046309590118c261c046305b90118c34a40463061f0118c17b4046305b50118c13fc046305d10118c322404630c3d0118c318c04630a850118c180c046306050118c30fc046304b10118c1804046303630118c274c04630c570118c1e3404630d9f0118c31ec04630a610118c17fc04630ac50118c08c40f370b7703cdc31540f37024703cdc181c0f37051906c841e360d92078d818881e360532078d862081e360bbe078d830381e3600ea092c81b1c0f4c06c705af01b1c16cc06c705b701b1c16ec06c705bf01b1c188406c704c501b1c014c06c70df701b1c2ad406c705b901b1c16d406c7031d01b1c0c6c06c70d9901b1c055c06c7015501b1c056c06c7085f01b1c17f406c7081901b1c13fc06c705d101b1c322406c7060301b1c12c406c708b901b1c16c406c709c101b1c27ec06c7032101b1c256406c7097b01b1c34a406c70f2301b1c2bf406c70c6101b1c36fc06c7098701b1c187c06c7097f01b1c0c7c06c7057901b1c02c406c702e101b1c0d8c0f1b0d3303c6c01540f1b0e5503c6c233c0f1b0a5d04c7413fe064204ff84ac813fe12f604ff84fd813fe1a5204ff80ef813fe1cb604ff86c1813fe1b1e098e81b1c16d406c705af01b1c16cc06c705b701b1c16ec06c705bf01b1c0c8c06c70c8901b1c30f406c70c6301b1c180c06c7060501b1c30fc06c7002b01b1c180406c704ab01b1c34b406c700cd005f4014e098a005381e98014e0b5e005382d98014e0b6e005382dd8014e0b7e005380ad8014e02ae005380588014e063a0053812b8014e06c6005382e98014e1032005384118014e0cb20053840e8014e0b82005385418014e0b7a005382d58014e0b72005382da8014e0b62005384e08014e0f1a005384df8014e09fe005386df8014e0bee005387018014e0b92005382e68014e0b9e005386108014e1c160053878d8014e0c0a0053802981e6e18d2079b878081e6e1dca079b802a81e6e005e079b859281e6e018a079b806181e6e0f36080381828200e04f20803847c817d20f3706f303cdc1bc40f3701a903cdc0c040f3708e702fa4014e0b82005382de8014e0b72005382da8014e0b5e005382d98014e0b6e005382dd8014e0afa005381398014e0efa0053836c8014e0cd6005382f18014e0632005381008014e0c060053845e8014e00e2005382fa8014e00a6079b801b81e6e004608b683c6c20640f1b065903c6c095c0f1b05af03c6c16cc0f1b05b703c6c06840f1b059103c6c1d6c0f1b0c8503c6c3c540f1b06bb03c6c1a0c0f1b0273063541d6e1032075b832c81d6e0642075b855581d6e0ba2075b862b81d6e19ae075b837981d6e04ea098e82c8c1ebc0b230d1702c8c34540b23032102c8c27ec0b23097b0763413fe07a604ff82d7813fe0b6604ff82db813fe0b7604ff82df813fe02ae04ff81b1813fe0ba604ff8411813fe103204ff832c813fe0b8204ff82de813fe0b7204ff82da813fe0b6204ff84e0813fe103a04ff8541813fe0b8604ff8262813fe04ae04ff8058813fe063a04ff827f816461a8a059183d7816460a560591805a8164603be059180d981646063e05918190816461556059184fd8164612f6059184ba816461d4a05918191816460bea059186c3816461af6059182f1816461b5e05918637816460c0a059180158164602ca0591877281646091e059182c881d6e0f86075b801c81d6e11e6075b802881e920b230c5d02c8c17ec0b230b1d02c8c0c0416cd054982a482ada02cb016502c8c2b2417b504ff840c813fe0cb204ff82e0813fe0b7a04ff82dc813fe0b5e04ff82d9813fe0b6e04ff827f8164605e205918705816461556059184fd816460ba2059186cb816461b1a098e827fc206409ff0659027fc170409ff05bd027fc16e409ff05b5027fc16c409ff0257027fc16bc09ff05b3027fc16dc09ff05bb027fc16fc09ff04ff02c8c3b940b230ef902c8c16440eb7075b03c6c2aac18d1) (ReplayFast.packedGroup 3 0x4c5817c81316049e04c5875f81316198604c58654813161d2604c5842881316118a04c584e781316139604c5870f81316122604c5800481316026604c5801a81316009a04c5804381316107a04c5840a813161c96075281e9c147c07a7098301e9c1fd407a7032101e9c3ae407a70a6101e9c094c07a7026301e9c1b7407a70f2901e9c084407a70e1901e9c31cc07a7054701e9c153418a9036380aa80d8e0b8e0363855580d8e00a6036386fd80d8e1032036380ad80d8e15460363855a80d8e0b72036382da80d8e0b62036386df80d8e06420363818f80d8e02b20363818d80d8e063a036382dd80d8e13f6036384bd80d8e12ea036384c380d8e0b7e036385d180d8e10120363831080d8e179e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x36382d880d8e1b7e0363819080d8e063e0363802980d8e02aa036380ad80d8e02ae036380ac80d8e01620363818d80d8e063a036382e380d8e1546036386fd80d8e1556036381b1813160b6e04c582d9813160b5e04c587878131606de04c586ac81316138e04c583fa81316130604c584ad813161a8a04c5805e81316017204c581918131607a6) (ReplayFast.packedGroup 0 0xd8e156a036382dc80d8e0b6a))))
def a1 : List (Nat × Nat) := [(41,0x55504882040fe041), (178,0x1c20d006603241600a004e0264122084), (280,0xd5e12e03901b80c804f01f00c005e02d014808803e004), (433,0x1ac0aaa1c507e02040fe041), (489,0xd5c1c508003e41e20e106a0330182041), (639,0x10007c83c41c80e106a02bc122084), (676,0x6f83401600a004f026012e091), (712,0x35819741c20c104f82440c0041), (941,0x1da8cba5550e284001fa0e1068030014009f), (966,0x10007c83c41c20d40660304122084)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x21d875c808760fca021d84e48087618ba021d86ca808760036021d825980876043a05c58178817160fee07588106c1744041b024b0106c2aac041b0c690106c1be4041b05330106c37ec041b08190106c2ad4041b05b90106c16d4041b05b10106c0c84041b0d590106c208c041b081d0106c3b94041b05af0106c2704041b0a830106c346c041b04ad0106c16cc041b05b70106c16ec041b097b0106c1d6c041b01990106c17d4041b04b30106c123c041b020d02e2c0c040b8b07b902e2c1bc40b8b053102e2c178c0b8b030502e2c36540b8b001b02e2c0bc40b8b071902e2c031414f5020d82e8808360b5e020d82d9808360b6e020d84bd808361512020d855a808360b72020d82da808360b8a020d8014808360c0a020d810681cfe19ca073f863e81cfe05e2073f830081cfe000e096a82e2c123c0b8b097b02e2c12b40b8b05d102e2c0c840b8b031f02e2c17140e7f02f7039fc36540e7f0853039fc0bc40e7f0e63053d41be6130606f984fd81be61ab206f982db81be60b6605ae8299c17440a67024b0299c2aac0a670c690299c20040a6703010299c2ad40a6705b90299c16d40a6705b10299c291c0a6708190299c170c0a670dfb0299c0c840a670c630299c14cc0df305af037cc16cc0df305b7037cc16ec0df3097b037cc25d40df305bf037cc208c0df3081d037cc3b940df30a83037cc16ac0df309bf037cc009c0df305c5037cc0bdc0df30d95037cc08ac0df30259037cc214c0df302f1037cc1e1c0df305fb037cc180c0df308ad037cc0134180905c582e8817160b8205c584c7817160baa05c586c68171605e20b888299c17440a67024b0299c2aac0a670c690299c20040a6703010299c2ad40a6705b90299c16d40a6705b10299c291c0a670dfb0299c35640a6709cf0299c272c0a6705bf0299c26240a6704ad0299c009c0a67053302e2c00d40b8b004d02e2c210c0b8b08ad02e2c2a0c0b8b05ab02e2c27340b8b030302e2c31540b8b025902e2c3ae40b8b07d502e2c36340b8b02f105c4414ce004e053384cb814ce0a6605c5817c817161b1a05c584288171605e209128299c16fc0a6705bb0299c16dc0a6705b30299c1fd40a670c630299c0c840a670eb90299c1f940a670d950299c08ac0a6702f10299c1e1c0a670a2303f140aee06c602bb86df80aee064202bb818f80aee00a602bb80aa80aee02ae02bb805880aee063a02bb82bc80aee098a02bb815d814ce1d6a05338130814ce12b205338139814ce15560533810a814ce0432053382db814ce0cd6053382d9814ce15ca053382d7814ce13ae05338299817161bae05c586cf817160e0205c582e8817160d1605c585f581716188205c58125817160a4605c5829081716062e05c583ec817160cd205c584e7817160fc205c581838171604fa05c5849c8272a0a6709590299c16dc0a6705b30299c16bc0a6709d70299c15e40a6702730299c19ac0a6707e30299c2b940a67031f0299c0c840a6702190299c08540a6705350299c14cc0b8b04c502e2c0c6c0b8b07db02e2c2cec0b8b05d102e2c092c0b8b099d02e2c318c0b8b066902e2c0b8c0b8b030702e2c09f40b8b09cb02e2c009c0b8b038102e2c27240b8b06af02e2c00640b8b0b5702e2c2de40b8b0ac102e2c39bc0b8b004d02e2c178c0b8b067f02e2c20440b8b091903ea40e060a6a0381829780e061bc60381852581d820577031d015dc0d8c057704c5015dc15e405770dbf015dc0c8405770053015dc0554057700b1015dc0c6c057705c5015dc3514057700bd015dc147c0577052b015dc36dc05770ee9015dc0f4c05770ccd015dc297c05770d11015dc391c0577098f015dc14c405770501015dc0bcc057708bb015dc16dc057707db015dc1384057705b3015dc16bc057709d7015dc3564057709c9015dc0aec070308f101c0c1f840703065701c0c068c070309cb01c0c009c0703012501c0c2d5c07030b7901c0c0134070306f901c0c06c40703091901c041be6024a06f9801381be61b9e06f985a981be6003206f9818281be60cd607e2832bc366c159902bb810880aee1b6602bb815d836e20b8b031d02e2c0d8c0b8b04c502e2c15e40b8b0dbf02e2c0c840b8b005302e2c02c40b8b05d102e2c31a40b8b024b02e2c36cc0b8b02e302e2c17140caf0595032bc0a840caf09fb032bc1e2c0caf0dc3032bc16dc0caf0313032bc0ac40caf05b3032bc16bc0caf09d7032bc1b740caf09cf032bc195c0df309c9037cc14bc0df3027903764195e095a065782db8195e0fae065780148195e0b66065781788195e09660657832b81be6017e06f9818281be6019a06f9833581be60e020e30836ec099c0dbb052302d34171606c605c582e881716049605c58634817161b6605c5817181716063a05c58262817160af205c586df8171600a605c5805881716063605c587918171618c605c5872d817160b8a06dd818281b7604f206dd862e81b76050606dd837c81b7612f606dd836e81cfe0b6e073f84eb81cfe0b6605ae837cc0c840df30a61053341b76064206dd834381b7609c206dd827481b7612f606dd82db81b760b6606dd82d781b76139206dd832b81b76139e06dd829181b760e0606dd82a581b7a0caf04b3032bc16cc0caf04ad032bc123c0caf00bf032bc03140caf00c1032bc1c640caf0019032bc006c0caf07e3032bc178c0caf01cd032bc1f540caf089703eb417160ba205c581258171618d205c586d98171605c605c58262817160af205c5855a81716064205c58335817160de205c5840581716060205c586ce8171604c605c585d481716131e05c58298817160cae05c582db817160fb605c58273817160b6605c582d7817160fc605c584eb81716139e05c5825681716017e05c5806181716019605c5806881716108605c58541817160b5605c584e181716186e05c5850781716139205c5816e817160a5e06f88262c15e4098b03210262c0c7c098b05970262c085c098b02750262c1cfc098b052b0262c1744098b0c690262c342419a5) (ReplayFast.packedGroup 3 0x20d837c808361556020d86fd808360ba2020d82998083618d2020d812580836041a079b82df81e6e0fea079b84cb81e6e0b76079b82db81e6e0b66079b82d781e6e159e079b84e781e6e043a079b818081e6e0e7e079b84e481e6e0eb6079b817881e6e19ca0ae083adc16fc0eb705d103adc25ac0eb705c503adc00240eb70d9703ea41cfe0332073f813c81bca0b8b04ad02e2c16fc0b8b05bb02e2c16dc0b8b05b302e2c0c7c0b8b048f02e2c29ec0b8b096b02e2c00240b8b000702e2c21440b8b07e102e2c398c0b8b01cf02e2c00a40fad021d8256808760b7e021d82dd808760b6e021d82d9808760b5e021d83fa808760ba2021d81258087618d2021d8190808760f72021d857c808760de2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x79b82d981e6e0f36080183f08200616620801873e82006008a080183f1820060e320801815282006060a0801850e8200603ae0cd483cdc16fc0f3705bb03cdc16dc0f37001b03cdc35140f370cdb03cdc26dc0f370e5903cdc0c4c0f3709cb03cdc302c0f370ef503cdc1f5c0f37012503cdc22d40f370b5103cdc01340f37008703cdc392c0e59) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x79b871c81e6e1a8a079b86fd81e6e1ab2079b84e781e6e0b7e079b83fa81e6e12b6079b84cb81e6e1d72079b83f281e6e091e079b82dd81e6e04a6079b800d81e6e0b6e) (ReplayFast.packedGroup 0 0x79b818f81e6e0642079b819181e6e1b0e079b855581e6e0a4e))))))
def a2 : List (Nat × Nat) := [(262,0x3b51ac0aaa1c508003f41e20e106002ec13009003f813c08203e), (270,0x35707142000fd07883901c20d806a03000a004101f0080032011), (349,0x6b02aa87141f20f107082040fe041), (448,0x8003f81fa0f906e035417409d), (610,0x7142000fd07c83c41c20cd), (665,0x3b51ac0aaa1c508003f41e20e4070830013c098048013c08203e), (738,0x1ab838a0f106002c40fe058027810407c0300100074032011), (811,0x1dac38a10007f03f41f20e406a03301820b7058028010a07c), (878,0x2000f9072838418a099), (892,0x76a358155438a0e5), (927,0x4001fa0e106f034013e09d), (941,0xd5c1c508003f41e20e406a03000fe058027810407c0300100074032011), (973,0x3b51740aaa1c508003f41e20e4070830417609804801fc09e04101f00f006001d)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x21d8541808760bc2021d82d5808761082021d84e1808761382021d82d7808761726021d82d980876022a021d82db8087612b2021d84c780876199a021d81318087614e6021d8537808760e0a021d8723808760f52021d835d808760de2021d8475808761606021d854a808760346021d862e80876000e021d824780876160a021d81608087616c606068107c0564041f01570107c2c34041f05d10107c02f4041f0e9f0107c2764041f052b0107c147c041f05790107c2ad4041f05b90107c16d4041f05b10107c36fc041f03210107c0c7c041f00530107c0c74041f05bf0107c2654041f0eb90107c16ec041f0ccd0107c098c041f0a730107c29bc041f05b70107c391c041f07a90107c1aec041f05b30107c2c0c041f0a950107c083c043b01a3010ec16bc043b07e1010ec2c14043b09d7010ec04541b99020d81b180836156a020d82dc808360b6a020d82d8808361b7e020d81908083600a6020d80ab808360162020d818e808360576020d82e9808361bf6020d855580836041a021d810e80dce1ca6037382e880dce1b0e037386a280dce017a0373829580dce06e6039982df80e661d72039983f280e660b760399812980e660b6e039983ed80e661d4a039982d980e6606ce039982d780e660a3a0399800d80e66139e039986e780e6613960399863580e6603460dac81b9c174406e7052b01b9c361c06e705d301b9c2aac06e7081901b9c16e406e705b501b9c16c406e7032101b9c356406e7082301b9c207406e705af01b9c2a0c06e705b301b9c16ac06e705b701b9c17fc06e705bb01b9c25d406e7098f01b9c21bc06e705e301b9c094c06e70ea501b9c0d9c06e70b7901b9c26fc06e70c6b01b9c068c1b59021d82e9808760df2021d8555808761bf6021d855a808760b72021d82da808760b62021d819080876063e021d81918087618d2021d81258087618c6021d81cc808760a66021d839f808761572021d81b3808760966021d810e80dce1ab20373877280dce0b5e0373825680dce091e037382d980dce0b6e037384bd80dce130a0373840180dce14f60373806180dce06e60811817b820461b2a08118429820460036081187318204616ba08118014820460c02081180e78181210070ab50401c16e4100705b50401c0c84100702f10401c025410070cbf0300408760642021d82df808760fea021d84cb808760b76021d82db808760b66021d82d780876139e021d810e8200e0602080383ad8200e05e20803865f82f020733024b01ccc174c07330aab01ccc31a4073306f901ccc2ad4073305b901ccc16d4073305b101ccc0c840733080101ccc200c073305bf01ccc1fd407330eb901ccc1f94073305bb01ccc365407330cd701ccc2e64073305b701ccc1f6c073302f101ccc0b8c073301a501ccc16cc0733036701ccc16bc073309cb01ccc049416f1020d80ab808360576020d82e9808361556020d8029808361bf6020d81b180836156a020d82dc808360b6a020d82d8808361b7e020d8190808360162020d818e80836041a039981cc820460ba20811863482046049608118400820461006081182df8204613120811875c820460fca081182dd8204619ae081185cc8204604ca081182db8204605c6081180d2820460de2081182d98204606ce081181828204618ba081182d78204609660811800d8204605fe081184e582046004e081180928204616a20811849d820461506081186e082046139a05aa8401c174c10070aab0401c31a4100708010401c206410070ab50401c16e4100705b50401c16c4100703210401c3564100708230401c2074100705af0401c2a0c100705b30401c16ac100705b70401c25d4100708090401c263c10070cd70401c0b8c100701a50401c0d9c100704b303dd4200604ea080183dc82006031e06f283ddc25d40f7705bb03ddc263c0f7705e303ddc2e640f77026503ddc006c0f7709bf03ddc1bc40f77002703ddc0c140f770c5d03ddc24ec0f77003903e140e66041a039981b180e660a4e039980ab80e660576039982e980e6615560399802980e661bf60399840c80e66156a039982dc80e660b6a039982d880e661b7e0399819080e66063e0399805880e66063a039986a280e66017a0399805a80e6606460399871c80e661b0e039981b380e660a3a0399841180e66103a039981cc81eee0b560a82828ec14740f7701b103ddc265c0f770eb903ddc1f940f77025303ddc1ea40f77026503ddc006c0f770d1503ddc31cc0f770c0b03ddc0c140f770c6703ddc1c840f77067d03ddc01140f7702d9038c41e6e040e0e5e81ccc361c073301b101ccc270c073305af01ccc16cc073305b701ccc16ec0733097501ccc263c073305bf01ccc21bc073305e301ccc094c073307a901ccc09940733001b01ccc345407330c7301ccc26fc0733030501ccc31740733002701ccc24ec0733003903e140d9e06ce039981cc81e6e1506079b84e0817d2041b03630106c149c041b01570106c0aec041b05d30106c2aac041b0ab50106c16e4041b05b50106c16c4041b0dbf0106c0c84041b031f0106c014c041b00b10106c0c74041b020d03cdc02f40f3700b503cdc0c8c0f370e3903cdc1e6c0f77036703ddc0e640f770a8303ddc27040be9079b810681e6e063e079b819081e6e0646079b86c381e6e1a8a079b837c81e6e1556079b86fd81e6e1032079b855a81e6e0b72079b82da81e6e0b62079b83cd81eee0b5e07bb82d981eee0b6e07bb82dd81eee12f607bb84c281eee174607bb84c781eee0b7e07bb82f181eee04a607bb841181eee174e07bb840e81eee1dca07bb800d81eee150607bb82d581eee100207bb830081eee1c8607bb80ed81eee136e07bb872c81eee052e07bb84df81eee0c0a07bb835c81eee004e07bb814c81eee0e4207bb82ee81eee010e07bb803a81eea1003048f0400c006c10030d450400c2ad4100305b90400c16d41003031f0400c2cc410030e7d0400c0114100306030400c1c64100302a50400c075c100303050400c33541439) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2bb82ea80aee04ea02bb837f80aee0f7202bb866280aee0c0602bb818080aee152a02bb804982da2043b04b3010ec28ac043b081d010ec2a0c043b05ab010ec1884043b081b010ec3184043b05e1010ec2104043b09c3010ec16bc043b05b3010ec16dc043b0985010ec15e4043b0ab5010ec16e4043b05b5010ec16c4043b02f7010ec1634043b0a6f010ec214c043b07bb010ec23ac043b001b010ec2d741529020f81b18083e02b2020f80ab8083e041a020f85868083e0af2020f85158083e156a020f82dc8083e0b6a020f82d88083e1b7e020f81908083e00a6020f818e8083e0ba2020f805e8083e0a3e020f82958083e1d3e020f84ec8083e041e021d8310808761036021d840e8087618c2) (ReplayFast.packedGroup 2 0x21d8190808761456021d840e808761506021d82d5808760c42021d840d8087618c2021d82f0808761082021d84e1808760b5e021d82d9808760b6e021d84ac8087613f6021d84bd808761e0a021d81718087618d2021d86b480876130a021d818f808760646021d82bc808760b82021d855a808760b72021d82da808760b62021d810e80aee131e))))
def a3 : List (Nat × Nat) := [(262,0x358155438a0f107082040fe041), (263,0x358155438a0e106702040fe041), (270,0x6b0357955438a10007e83e41e00e106781c00bc04f02080f803a011), (435,0xba455507c02700f001c), (654,0x35707142000f1070835019c0cc060826409e03c018008003a011), (973,0x7883841820bc05d82e015e0a0), (1024,0x8003f41c20de068033c19a099)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xed83fa803b6130600ed84ad803b6131200ed84ca803b6132e00ed8198803b61cf200ed8549803b61c4200ed81b9803b6026600ed8541803b60b5600ed84e1803b6093200ed824d803b6117200ed8312803b6113200ed85f1803b60bfa00ed8086803b6113a00ed8081803b6020a00ed8076803e601f2085081b9c36fc06e7020d01b9c014c06e7015b01b9c0c9406e705b701b9c16cc06e705af01b9c3c9406e7095b01b9c0c7406e7015701b9c3bac06e7036301b9c0c8406e7020f01b9c174406e7015901b9c2c0406e707f501b9c260c06e7099501b9c0cc406e70e7901b9c2a4c06e70e2101b9c2ad406e705b901b9c16d406e705b101b9c087406e7099701b9c1fcc06e700b901b9c02f406e70d4501b9c0c6c06e704b701b9c30ec06e70c6101b9c17f406e7061f01b9c0dcc07330eb901ccc0a8c07330e5501ccc363c073307ad01ccc1b2407330d9f050d40dce09120373824580dce0662037382bc80dce16720373852e80dce19b60373846780dce13a203738003821ca0663052b0198c387406630a73029840c9606c60325810780c960ba20325829580c96017a032580ad80c9602b20325810680c961602032586df80c9606420325802980c9602aa032580ab80c9601620325818d80c96063a032582dd80c9612ea032582df80c9610b60325831080c961b32032582fe80c9610320325815d80c96064a0331870e80cc614e6098e8192c16ec064b05bf0192c2bf4064b0c610192c1884064b05fd0192c2ad4064b05b90192c16d4064b05b10192c0874064b0e410192c261c064b097f0192c2564064b097b0192c1744064b0d450192c0c84064b0e790192c336c064b0e5b0192c2a4c064b09d10192c075c064b0e210192c2a44064b0e230192c3014064b0919042940aee13f602bb819080aee1b0602bb86c78263a043b0331010ec0c94043b09c105c94083e041a020f855a8083e0b72020f82da8083e0b62020f80298083e02b6020f8107808760c42021d82fe808761172021d84e080876043a02bb819282e4a043b031b010ec0834043b020f010ec1884043b0d99010ec056c043b0159010ec2c04043b0363010ec3c94043b05af010ec16cc043b05b7010ec27ec043b0321010ec2564043b097b010ec1954043b0f23010ec2bf4043b0c61010ec36fc043b05fd010ec261c043b061f010ec25d4043b05e5010ec318c043b0ab5010ec16e4043b05b5010ec16c4043b08b9010ec2704043b031f010ec0c8c043b0053010ec02c4043b031d010ec0874057702f9015dc0a8c05770e55015dc341c05770d09015dc338c05770853015dc1984057708ed015dc17fc057707cd015dc1564057709d1015dc24fc057704ab015dc29ec057700c9015dc054c0577082d03a8408760b5e021d82d9808760b6e021d8720808761cb6021d82dd808760af2021d855a808760b72021d82da80876131e021d82f18087614ba021d855880876119e021d868f808761522021d8256808760962021d800e80876017e021d85ae808760182021d8300808760e42021d80e78087600520a928107c0c7c041f03210107c36fc041f03230107c056c041f01590107c0834041f0b010107c0d8c041f00530107c055c041f00b10107c0c74041f05bf0107c1fd4041f09830107c2654041f05bb0107c1954041f0c630107c16dc041f05b30107c16bc041f09d70107c3bac041f09970107c333c041f05790107c3c8c041f020f010ec2724043b0b1f010ec14c4043b07e5010ec2974043b0ab1010ec233c043b0acf010ec2a44043b04ad010ec12c4043b001d010ec02fc043b0b5d010ec0304043b07e1010ec1c84043b01cf010ec00a41525020f84cb8083e0b7e020f82dd8083e0b6e020f82d98083e1306020f86318083e0642020f84ca8083e0fea020f832a8083e063e020f81918083e0966020f802d8083e041e021d875c808760faa021d85c6808760546021d818680876052a021d84e8808760956021d800580876147a021d8676808760052021d83f180876199207d68107c016c041f04b30107c15e4041f09970107c16fc041f05bb0107c16dc041f05b30107c260c041f0c630107c0c84041f09950107c1fd4041f06550107c0c7c041f03230107c0bdc041f02930107c2974041f08510107c1b24041f08cf0107c006c041f02990107c12b4041f075b0107c1d64041f0c530107c0c04041f021f03fb4083606c6020d86df808360642020d818f8083600a6020d80ab8083602b2020d805880836063a020d81068083e161a020f82bc8083e041e021d819180876043a02bb82df80aee0fea02bb84c180aee132a02bb82dd80aee1e0a02bb86b480aee18d202bb82db80aee05c602bb82d980aee0b5e02bb84eb80aee132e02bb815d80dce16060373825980dce06e60399817b80e6614de0399842880e661782039983f080e6600360399825580e6616ba0399853d80e66139e0399806080e6617320ef481b9c16fc06e705bb01b9c16dc06e705b301b9c16bc06e709d701b9c265406e70c6901b9c15e406e70ab501b9c16e406e705b501b9c16c406e70eb901b9c1f5406e7027501b9c1bfc06e707b901b9c331406e70ae501b9c1f8c06e7030101b9c2da4152902bb82df80aee0b7602bb82db80aee0b6602bb82d780aee13ae02bb84cb80aee0af202bb855a80aee0b7202bb82da80aee0b6202bb80cc80aee034a02bb857c80aee160a02bb854a80aee060202bb813180aee004e02bb875c80aee0faa02bb85b980aee13460ae4810ec28ac043b05c3010ec1704043b0ab5010ec16e4043b05b5010ec16c4043b0321010ec1884043b081b010ec2074043b0c61010ec2a0c043b05e1010ec16ac043b0841010ec270c043b09c1010ec16bc043b0b93010ec16cc043b05b7010ec27ec043b097b010ec2564043b0975010ec3c14043b0d69010ec31a4043b0809010ec0b8c043b021d015dc2c0c05770199015dc069405770af9015dc2c1405770a95015dc0c0405770263015dc096c05770027015dc1754057705fb015dc00241d51) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x20d854180836156a020d82dc808360b6a020d82d88083610ee020d84e0808360a46020d82f98083619fe020d86af808360a42020d830080836000e020d8443808360a3e020d82e8808360496020d8758808361a36020d82d7808360a32020d83038083605ea020d82d9808360b6e020d8262808361bb6020d843f80836061e020d863d808361d5e020d818f808360642020d8759808360b56020d863480836041a020f81658083e0436020f86318083e0d92020f83c38083e0622020f83018083e14aa020f82588083e1322020f80608083e0192020f80658083e0e66020f85028083e1212020f871b8083e1db6020f84898083e1a1609be8106c1484041b0eb10106c147c041b05d10106c2ad4041b05b90106c16bc041b05190106c181c041b02f50106c1414041b04c50106c0c84041b031b0106c14c4041b0a670106c28b4041b02b10106c09e4041b06050106c21ac041b05f50106c00a4041b073b0106c033414f500f9852f803e60a320b7e8076c2ad401db05b90076c16d401db05b10076c056c01db020d0076c03b401f305ad007cc270401f305af007cc130401f304c3007cc16cc01f30ba502db403b602b600ed8029803b6156a00ed82dc803b60b6a00ed82d8803b6041a00ed810e803b6041e00ed82e8803b6017a00ed86a2803b602b200ed8580803b606c600ed86df803b6064200ed818f803b602ae00ed8058803b6063a00ed8192803b60b6e00ed82d9803b60b5e00ed8775803b61e4a) (ReplayFast.packedGroup 0 0x83610ea))))
def a4 : List (Nat × Nat) := [(118,0xd605550e282040fe041), (124,0x1fc0fd07c83c41c20c904801e00e0060), (262,0xd625550e284001fa0f907083501900b904801fc0f0070033013c08203e), (270,0xba455507002400c0010), (349,0x1dacd6065d0e284001fa0f907783040f8078), (408,0x2000fd07c83c41c80d40688314182084)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x12786ff8049e00e2012787398049e144a012785898049e0b76012782ea8049e09460127861c8049e12060127830a8049e137e012782df8049e1aaa0127865b8049e1dca0127809380a0e107606268130c033404c300c70130c030c04c305bd0130c16e404c305b50130c16c404c303670130c32d404c30cb10130c0984050705af0141c16cc050705b70141c16ec050705d50141c16fc050708230141c3b94050709bf0141c20ec050707f90141c2c9c1399026186b18098613860261861a80f42041f06030107c0f3c041f036b0107c270c041f05ab0541408360f5e020d86fd808361966020d82da808360b62020d8610808360b9a020d82e480836060a020d813c8083618ba020d813a8083606ce020d817f8083600b6020d81068083e1846020f856d8083e17c2020f84c88083e000a020f80628083e07f6020f800d803b2041b0dfb0106c016c041b05b50106c1ebc041b0c210106c1734041b05c90106c0834041f0cc10107c27c4041f09910107c0014041f00c50107c0fec041f001b0076408361bf6020d802d808360b92020d8254808360f5e020d8610808360b9a020d80a8808361322020d8062808360192020d8066808361d46020d8076808361506020d800d808360b56020d83f2808360866020d86a680836118e020d831080836174e020d840980836101e020d84d88196a02a30bc100a8c02440c0900ed8751803b613da00ed84bb803b6150600ed824a803b6007600ed84e6816aa015305cf0054c149c015307af0054c37ec01530cb30054c1704015305bd0054c16e4015305b50054c16c401530c210054c1734015305cb0054c1724015305070054c1424015305150054c145c0153077d0054c0294015302a50054c19ac015307070054c1d04015303050054c3174015301ff0054c2ae4015303670054c0bfc015306950054c1a5c015302f10054c0b4c015309910054c031401530ea30054c27b4015309770054c2a0c015304950054c00ec015309cd02d5402960b8200a582de802960b7200a582da802960b9200a58254802960f5e00a586108029613e200a58052802a6186200a986ac802a6139e00a982df802a60fca00a982dd802a60faa00a982db802a6023200a98004802a60b6600a983ac802a6003a07e28052c1704014b05bd0052c16e4014b05b50052c16c4014b05af0052c1804014b06030052c16cc014b05b70052c16ec014b05d50052c16fc014b05e30052c0464014b0ee50052c007416b90005800c82f72000300530000c056c000301570000c0564000300b10000c0c6c0003031d0000c0c8400030ab50000c16e4000305b50000c16c4000300ed0000c1964000308750000c21dc000308870000c357c0003085f0000c33fc000308190000c2a0c000309c10000c16bc00030a1f0000c364c000305790000c03e4000300a90000c0c2c000300010002c1414000b02f50002c1464000b051f0002c148c000b05210002c3a9c000b06070002c17cc000b06010002c3ac4000b02790002c04dc000b00670002c001c000b05f50002c29ec000b00c90002c033c12790001818580006063e0001818e8000606360001832c8000610320001850f8000602b60001842f8000602b200018443800061b2600018262800060b5e000182d9800060b6e00018190800061d66000186ed800060af2000182d580006156a000182dc800060b6a000182d88000610ee000184e0800061b7e000180588000602a2000182e8800060496000180008001604c2000581398001604320005834580016133a0005833480016136600058335800161d4e00058791800161b3e000581718001604fa0005830080016175200058297800160bfe000584df800160956000582fa8001616ae00058063802fa0003024b0000c0c2c00030dd90000c3abc000305790000c16bc000305b30000c16e4000305b50000c16c4000308770000c2704000308750000c31a400030db30000c0b8c0003014f0000c0c0400030d9d0000c096c000302670000c0a0c000305ff0000c1f4c000305f30000c19ac00030ea70000c12bc000301350000c12b4000306030000c14bc000300930000c17d4000300bf0000c25ac0003048f0000c0064000300c50000c032c000301530000c1eac000300050000c0024000300010052c1c6c014b05850052c184c014b00a50106c3bdc0969014f82bc8053e0b5e014f82d98053e0b72014f82da8053e0de2014f83598053e0ffe014f84d98053e18ba014f86cf8053e062e014f81608053e0c02014f83f88053e0bfe014f83038053e0956014f83a88053e00ce014f80a78262a02a30a1f00a8c364c02a3057900a8c0c7402a3052b00a8c36dc02a30da900a8c3a9c02a3027300a8c317402a30d1100a8c096c1a4500a98076802a61b7e00a9818f802a6063a00a9818d802a60cb200a9840c802a6143e00a980ad802a610be00a980ac802a6110e00a986c9802a6098a00a986af802a60b5e00a982d9802a60b6e00a98190802a602ae00a98029802a601f200a98759802a61bb200a986ed802a61d5e00a982bc802a6156a00a982dc802a60b6a00a982d8802a610ee00a984e0802a610ea00a98541802a619fe00a98058802a610fe00a98187802a618f600a98106802a60d1600a98359802a60f0a00a986ce802a604b600a98133802a6062e00a982ff802a618ba00a982f9802a61a3600a98257802a6027600a98335802a6095a00a982c2802a60c0600a980a9802a602a200a98049802a600f200a9805f802a60152020f82958083e1b52020f817983442041b08870106c357c041b05af0106c16cc041b05b70106c1314041b0ddb0106c21fc041b030f0106c31ec041b031f0106c0c84041b0eb30106c3764041b08750106c2a0c041b05ab0106c2ad4041b05b90106c16d4041b05b10106c21dc041b09c10106c33fc041b05190106c147c041b05230106c1484041b06070106c1744041b05f30106c1804041b024b0106c0834041f02610107c19a4041f0beb0107c09f4041f03170107c24e4137d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xa581b380296196200a5805280bce117e02f383be80bce19de02f3816380bce0a1e02f382be80bce1bca0c548141c16f4050705b90141c16d4050709f10141c12a405070c370141c270c050705af0141c180405070a550141c16cc05070d470141c16dc050705bb0141c1754050705bf0141c204c0507080f04194049e01a2012780668049e0196012780618049e018a012783d78049e1772012786fd8049e1966012782de8049e0b72012782da8049e0b62012782e48049e0952012786108049e0b9a012786118049e15b6012785f08049e041e012787458049e1506012782d58049e04c2012784918049e0032012783d58049e186e012780028049e1386012782d78049e0b66012783028049e0b6e) (ReplayFast.packedGroup 2 0x130c030c04c305bd0130c16e404c305b50130c16c404c303670130c098405e70cb10179c16ac05e7064f0179c2a0c05e70edf01b6402960b9e00a58293802960f5e00a58659802960b8200a582de802960b7200a582da802960b6200a58610802960cee00a582e480296041e00a5874580296150600a582d5802960506))))
def a5 : List (Nat × Nat) := [(0,0x5550e282040fe041), (2,0xe20170082030016808003a011), (82,0xed46b02aa871025812807e83c41c20dc06402e01580a803c010407c011), (84,0xed46b02aa87102000fd07883841900b904801e008203e), (118,0x1da8aaa11c02e015808203c01d808003a00c), (147,0x344155438814107883841900a904801fc0f8078030010407c020), (167,0x1ac4cbc5d108003f41f20f107083781b00d005c01fc0dc06702a013c08203e), (168,0x18d815c0a80480104062011), (262,0x1da8c6c5550e203f41e20e106e832012007f03c01c008203e), (263,0xbf455507c02b00f002c), (304,0x76a344155438814107c03841900ae03f81e007c0380180080038011), (321,0xed46882d384b02500c805602a008203c01b80b403a011)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5382d98014e0b5e005382e48014e0952005383d78014e1842005382e68014e05ae0053865d8014e004a005386198014e0192005380658014e019a005380298025e083a009786f98025e0fc20097856d8025e0fc6009784328025e126e009784ee8025e113e0097841482bb200a700cb0029c032400a70c210029c173400a705c90029c308c00a70cc10029c0f9400a707e30029c353c00a7049d0029c24d400a70b610029c019400a700670029c190c00a70c4f0029c1e8400a704d50029c131c0f4d0025817880096161e0025860982b82000301550000c056c000301570000c0564000300010012c009400a70b010029c37dc00a70bb90029c188400a70f090029c16fc00a705af0029c16ec00a705b702d9400960002002583d78009600a6002580aa8009602ae002580ac80096004a009785868025e192e0097865980d72004b00010012c1ebc004b00530012c0554004b01570012c0c6c004b0bb90012c37ec004b0cb30012c0094012f0f0f004bc3694012f05af004bc20fc012f05b3004bc1884012f05b7004bc16fc0b750025805880096000200258610800960b92002580ab8009602aa002580ac800961552002582e0800960b7a002582dc80096177200258029800961bf600258054800960f5e002582da800960b620025809380096132200258062800961966002582e68009602b60025818e80096014a002580128025e06ce0097804b806f6060a01bd862e806f604ea01bd817f806f601da01bd800d806f60bc601bd83f2806f60b7601bd86ac806f60b6e01bd82d9816ba012f05c1004bc16f4012f05b9004bc16d4012f05b1004bc1ebc012f0dfb004bc32cc012f0367004bc094c012f0c21004bc1724012f00a9004bc049c012f0991004bc0344012f00c9004bc031c012f00c5004bc2064012f04a9004bc1734012f05cb004bc06f4012f0a83004bc16ac012f020d004bc129c012f02d9004bc1254012f048f004bc0c94012f0cb7004bc0994012f0185004bc1bc4012f0037004bc2434012f0307004bc2734012f0589004bc30e4012f02db004bc025c04c3049b0130c2bc404c309c30130c0b3c04c301690130c1cc40c01020d8610808360b92020d83d7808361322020d8066808360196020d8062808360b82020d82de808360b72020d82da808360952020d82e7808360b9a020d81068098600320261861b809860e36026184e180986014e026182d780986141202618363809860b6602618300809860622026182db80986184602618380809860cc2026182dd809860c0a026182bd8098606260261863180986180605f68106c173c041b05270106c0334041b00c50106c16d4041b0c490106c3084041b05cd0106c1724041b020f0106c3304041b02a50106c2b6c041b066b0106c1a34041b050d0106c0c54041b057b0106c07fc041b02c50106c1824041b0c530106c1a5c041b04970106c0a1c041b02d30106c270c041b07870106c1c6c041b0c270106c21ac041b03130106c029c149901bd82e7806f60a4e01bd8610806f60b9a01bd8244806f6091a01bd8745806f6103a01bd86e8806f60f4a01bd81b5806f605a601bd83f2806f6054a01bd8335806f6117e01bd8286806f603fe06968012c0c74004b00b10012c0564004b01570012c056c004b01550012c014c004b00010012c0294004b0c210012c1724004b0aa90012c1704004b05bd0012c16e4004b0bb90012c37ec004b00a90012c1ebc004b05b50012c16c4004b01270012c2644004b00c70012c030c004b0cb30012c32d4004b0cb10012c0094037b0a8300dec1224037b036500dec0da4037b0e8700dec35741d110025865880096196a00258058800961842002582e4800960f5e002584c880096019a0025806580096019200258063800960186002586598009602aa002580ab800961772002580ac800961552002582e0800960b7a002582dc800960b6a002582d8800960952002582e7800960b9a002582e5800960b560025819280096030a002583fc80096037a002584e180096004a020d8174808360f96020d8003808361d0e020d85b58083617a6020d845980836094e020d86178083610d6020d84e680836061a020d8613808360b1e020d84fa80836014e020d818882832004b05af0012c055c004b01550012c0564004b0aa90012c1704004b05bd0012c16e4004b05b50012c1734004b05c90012c02c4004b06010012c356c004b0c230012c1814004b00710012c0094041b0a0b0106c050c115101bd82e4806f6093201bd861a806f607a201bd85b5806f6184603cc80c2c0ecc137d00a58554802960b8200a582de802960b7200a582da802960b6200a585dc802961bf600a5809380296041a00a48093c1ebc024f0cb30093c015c024f005b0093c0174024f0e850093c0d9c024f0a830093c32c4064900a582e0802960b7a00a582dc80296177200a586fd80296015200a583d780296184200a582e480296014a09908054c0bc4015300910054c0254015300930054c381401530c1d0054c3564015305b70054c16fc0b7500a585dc80296015200a582e7802960a4e00a583d7802961bf600a58659802960b8200a582de802960b7200a582da802960b6200a582e480296095200a58610802960cee00a582e6802960b9600a5806280296018600a5806480296019600a5806680296024e00a5805280616198201858152806160cd6018580a8806160d1a01858286806160a1e0185818a806160af6018582be8061603f6018580ff80616058a01858163806160d2e018586298061618aa018586fa8061605a6018581858061605fe018581308061605be018586e8806161506018582d58061605e60185819280616196e018580c2806f615e201bd80f9806f609ba01bd80de81aaa05e70c210179c374405e705c90179c12a405e707af0179c312405e705cd0179c123c05e70b150179c24bc05e702f301b1c1d2c06c7043b01b1c0f7406c7041101b1c26c4114d032581ba80c96138205f28179c1ef405e7083b0179c00ec1399) (ReplayFast.packedGroup 3 0x893004bc1724012f0931004bc2c84012f0255021b4012e0b66004b82d78012e00a6004b84eb8012e1126004b820e8012e0f5e004b86198012e019a004b80658012e1862004b82e48012e0952004b86248012e1842004b82e68012e05d2004b856d8012e03ba004b87048012e0fc6004b80258025e0612009782518025e0fde0097839a8025e0d02009784af8025e0882009782348025e1b1a009782258025e12ae0aee8025c1724009700cd0025c2b6c009705b30025c16bc009709d70025c0ba400970e090025c240c009707e30025c054c009700d10025c1734009705cb0025c227c009707ed0025c2bb400970bff0025c37e40097013b0025c01a4009700990025c3b54009705850025c012c1939))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5b30025c16bc009707af0025c30cc009700cd0025c0324009705cf0025c149c009700530025c275c009708930025c30c4009705c90025c10740097004b004bc0f94012f0097004cc1004013302a5004cc0764013300990052c23fc014b09010052c10dc014b030d0052c09540d710099817280266093e0099834a80266113e009981758194a012f) (ReplayFast.packedGroup 0 0x97))))
def a6 : List (Nat × Nat) := [(0,0x2aa82040fe041), (18,0x6340e20240082031), (37,0x1d00c685540e204001fa0f107002b80fe078030010407c030), (41,0x3a018d0aa81c407883800fe078030010407c011), (84,0x1da8c6c5550e20104062011), (194,0xba45a707c02780f001e), (402,0xba457f07c02600f0018)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5381748014e1862005386108014e0b9e005382e68014e0002005380588014e183a00538029806d6014e01b580c6806d61c1e01b583ce806d6072201b585b6806d6196e03c880c6c174c031b0bcf00c6c16fc031b05bb00c6c16dc031b05b300c6c16bc031b05c900c6c0ebc031b0d6300c6c32d4031b0cb106164014e02b2005380ab8014e00960053864b8014e0ba6005385e78014e0b7e005382dd8014e0b6e005381748014e183a005382d98014e0b5e005383d78014e004a005386198014e01a2005380668014e018a005381ad8014e1862005386108014e0b9a005382e58014e0b92005380008014e0162005383a48014e00a6018d82cf80636027e018d809e80636166e018d8454806361ac6018d83ce820a200a701590029c055c00a7004b0029c325c00a705d30029c2f3c00a705bf0029c16ec00a705b70029c16cc00a705af0029c1ebc00a700250029c30cc00a700c70029c031400a7035b0029c173400a700010029c0b7400a7005300c6c062c031b039100c6c32dc031b0cb100c6c272c031b003704e44062e0b9a018b842a8062e165a018b858a8358a00a701590029c055c00a7004b0029c325c00a705d30029c2f3c00a705bf0029c16ec00a705b70029c0ba400a70c1d0029c16cc00a705af0029c1ebc00a700250029c30cc00a700c30029c030400a7035b0029c30c400a705c90029c12a400a700010029c0c6c00a7031d0029c014c0317044300c5c21140317072300c5c190403170dc900c5c0b5403170d8900c5c0f240317027d00c5c32dc03170c8500c5c27cc031702db05d54014e192e005382e98014e179e005382df8014e0b76005382db8014e05d20053860e8014e080a005382e58014e0a2a005382e78014e04ea005381548014e12da005383808014e058a005382bd8014e18ca0052808cc211402330119038b4049e0036012783ce8049e105207228029c15f400a7050d0029c174c00a70bd10029c173c00a705270029c19dc00a705cd0029c172c00a701fb0029c07fc00a702c70029c1a5c00a70df50029c1fac00a702d30029c07cc00a70dc90029c061c0791004b82e48012e0952004b83d78012e0cee004b82e78012e0b96004b80008012e02aa004b80ad8012e02b2004b818d8012e063a004b80258014e19e2005385888014e1b42005382278014e1126005382bc8014e0a32005383108014e0a4e005381a98014e0b7e005382dd8014e0b6e005382d98014e004a005382d78014e1866005386188014e0192005380658014e019a005380298049e0836012786f98049e07c60127809d8049e024e018b86268062e18a6018b83598062e0dc2018b827d8062e0582018b80f68062e0c62018b84dd8062e18aa018b86508062e058e07068093c16cc024f08930093c0d4c024f05790093c173c024f05cd0093c0b14024f070d0093c1dc4024f07070093c1f8c024f08650093c10f4024f03110093c00740d8d005380658014e0192005383108014e0b7e005382dd8014e0b6e005382d98014e1126005381a98014e0b9e005382938014e0b960053828c8014e0af2005380298049e024e018b83838062e0dda018b81628062e058e018b80c580636189a018d81f1806360dca018d80c6806d60dbe01b58625806d6155a038a80c6c172c031b051900c6c19dc031b056500c6c0b04031b0c5300c6c3154031b053f060b4062e0a32018b83598062e0dc2018b829c8062e058207ea8093c27fc024f02ef0093c030c024f00c10093c1884024f05bf0093c16ec024f05b70093c173c024f05270093c172c024f05190093c15e4024f06770093c1724024f012700c5c0f8c03170c1d00c5c06d40317018b00c6c0b04031b01ef00c6c06f4031b0c9b00c6c3134031b09f700c6c2374031b06b300c6c0b64031b02cf00c6c0634037f030100dfc1c7c071501bd84ff806f60b9e01bd8293806f60cee01bd8525806f6058a01bd80e2806f619d201bd8101806f60aa207ea80c5c172c0317057900c5c04ec0317089300c5c0d4c031705cf00c5c149c0317051900c5c19dc0317070500c5c1b7c031706e100c5c2c2c031707d500c5c3134031701bf00c5c3b340317091f00c5c15bc0317029f00c5c292c03170a0700c5c26ec0317044900c5c1a7403170c670122404ee0a32013b815f804ee051606e08093c27fc024f08930093c0d4c024f05cb0093c1464024f05790093c19dc024f05cf0093c0ba4024f06e50093c3284024f01c70093c0afc024f01bb0093c28fc024f06df0093c07cc024f0c4b0093c062c0715005384ff8014e1126005381a98014e0b960053828c8014e0af2005386108014e0b9e005386098014e07c6005380298049e0ee2012783838049e087a012781888049e120e012781ff8049e1942012780e08049e057e0127852b81b8200a709ff0029c172c00a705190029c15e400a705cf0029c173400a701ff0029c014c024f02bf0093c295c0dc1005382e78014e058a005382e68014e03fe005384ff8014e0a4e0053860c8014e0fc60053856c8014e05ce0053831e8014e0b3206ca8025c1724009704a90025c1ebc00970c210025c173c009705cd0025c0004009701550025c056c009701570025c0564009700b10025c0c6c0097031d0025c37dc009706210025c3804009705bf0025c3a0c009705bb0025c16dc009705b30025c16bc009700530025c275c009708930025c3c5c009707790025c30cc009700c90025c032c009700d10025c012c024f02ef0093c074c024f09ff0093c381c024f0eff0093c1274024f00990093c10dc024f079f0093c0b9c024f00650093c0294024f0127009dc31bc027702af009dc15ec02770cbd009dc0c64027701ff009dc22c402770af3009dc18ec14fd012780e98049e0d6e012783658049e04a2012781758049e0d0207e48052c0c44014b02a10052c1cdc014b0c6f0052c0bac0d95009984ff8026603a600998610802660b960099812a80266012e009981888026605420099839b8026605d60f18804bc164c012f06b7004bc0a3c18dd) (ReplayFast.packedGroup 3 0x2e100c6c06f4031b03af00c6c0634037f0cb100dfc029c037f003d00dfc0e44037f07a100dfc30ac037f085500dfc2f2c037f068500dfc12e4037f0949047b406f6019601bd8063806f6018a01bd82e6806f60f5601bd8491806f6166a064280dac174c036b0bcf00dac16fc036b05bb00dac16dc036b05b300dac16bc036b07af00dac30cc036b00cb00dac0314036b0c3100dac1734036b05c900dac37f4036b03c900dac358c036b0cb700dac1eac036b092300dac0e44036b0aa700dac21541229005380ac8014e02ae005380258014e192e005382e98014e179e005382df8014e0b76005382db8014e0b66005382d78014e0f5e005380128014e1866005380638014e0186005380628014e06b6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x10029c37f400a701590029c055c00a7004b0029c325c00a705d30029c2f3c00a705bf0029c16ec00a705b70029c16cc00a705af0029c270c00a705ab0029c1ebc00a70c310029c2f4400a705c90029c12a400a70c210029c173c00a705cd0029c02c400a7035b0029c009400a70c330029c030c00a700c70029c032c00a7005300c6c06d4031b) (ReplayFast.packedGroup 0 0xa7))))
def a7 : List (Nat × Nat) := [(37,0x1c407002040fe041), (41,0xe203f41e00a904802040fe041), (75,0x4001e20ec06803241600af), (76,0x71025810007e83c41920af04880c005a024), (82,0x9603f41e20ed05f02c015e0a601e00c005a024), (140,0x55408801340920300100044010006), (147,0x2aa047022004d01e00c005e02000e8068022008), (157,0x2000f907a039c16e0a9), (197,0x5d02aa071023c11c0708064022009), (222,0x5540e2050406002d010007c03a011)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ef0147c32dc051f020d0147c2ee4051f05c90147c12a4051f07af0147c3084051f05cd0147c2644051f00c50147c0324051f00cb0147c0334051f00170147c0e4c051f09cf0147c0dc4051f0e830147c0914051f027d0147c0a2c051f04650147c353c051f0b55061340a2e0b5e028b82d980a2e0b6e028b82dd80a2e0b7e028b831080a2e048a028b82e680a2e0b92028b832180a2e00ca028b856c80a2e126a028b861380a2e093e028b871980a2e11220a14813ec118404fb0923013ec2d54184d001780668005e0196001780648005e018e001780618005e0182001780628005e13d20017865b8005e0b9a001782e48005e1bfa001781308005e1386001784e48005e0316001782d58005e1c1e0017858a8005e17560017816e8005e05b60017854f8005e0df60017800b809f605aa07228130c173404c305af0130c16cc04c305b70130c16ec04c305bf0130c2e9c04c302450130c01dc04c304650130c353c04c30b550613409160b5e024582d9809160b6e024582dd809160b7e02458310809160b6a02458300809161ab602458611809161ac206048106c16d4041b05b10106c1724041b04a90106c1ebc041b0c210106c1734041b09d70106c236c041b03290106c2edc041b01ed0106c2644041b00c50106c030c041b00c90106c0334041b007d0106c0ce4041b0d5b0106c308c041b0ee301a2407be03de020d855d80836196e0ab880f7c32d403df0cb10523400be0b6a002f82d8800be005e01ef8561807be196a01ef86588291a005f07af0017c3834005f01ed0017c32ec005f0c9f0017c2ee4005f05b50017c16c4005f05c90017c12a4005f0c210017c1734005f09910017c00bc03df060100f7c356c03df0c2300f7c0d1c03df01ef0106c0cac041b08810106c3b8c041b0cb505ea407be019601ef8062807be184201ef865b807be196201ef846b807be065a01ef849182db2005f0c210017c1724005f07af0017c3834005f01ed0017c2644005f00cb0017c0324005f00c70017c0314005f05af0017c16cc005f05b70017c16ec005f05bf0017c32ec005f08630017c16ac005f0c9f0017c2064005f05b50017c16c4005f04a90017c1734005f002f00f7c235403df0cb700f7c32c403df08d700f7c0cb403df090d00f7c070403df0c2700f7c127403df07ab00f7c248c03df090f00f7c190c03df09cd00f7c216403df0b4300f7c00cc1155002f8610800be0b92002f83d7800be1c1a002f80f6800be1322002f8068800be019e002f8064800be018e002f8061800be0b5e002f82d9800be0b6e002f82dd800be0b7e002f865d800be193e002f82da800be0b62002f8254800be1892002f82e6800be00ee002f80e3800be11b6002f865a800be11ae002f8017807be0ff201ef8595807be007a01ef8446807be184e01ef847d807be1bf2088280e3c123c038d01ed82da807b6185201ed8611807b619820d6a80e3c16d4038f05c900e3c12a4038f07af00e3c3084038f05cd00e3c2644038f00c500e3c030c038f00c900e3c0334038f007d00e3c1804038f0d5b00e3c308c038f0ed701a3401f60b9a007d82e4801f600ee007d85a0801f61116007d8613801f600fa0664803bc172400ef0bc9003bc01941b8d005380258014e0f5e005380aa8014e02ae005380ac8014e00a60077822a801de11260077865980d7200a7004b0029c172400a704a90029c1ebc00a705cd0029c172c00a700010029c37f400a701570029c056400a700b10029c0c7400a70c970029c174c00a70bcf0029c16fc00a705bb0029c16dc00a705b30029c16bc00a70c310029c270c00a705ab0029c014c00ef03e9003bc2c3c00ef0c33003bc031400ef00c3003bc031c00ef00c9003bc01dc038f035b00e3c071c03db03c900f6c358c03db0cb700f6c321403db039100f6c3adc03db09f900f6c2c54153d01c786fe8071e0ba601c785e78071e0b7e01c782dd8071e0b6e01c782d98071e0b5e01c784e18071e0b5601c785e88071e184201c782e68071e0b9201c785fb8071e072201c786588071e139201c7801b8071e179a01c7859a8071e0d0a01c783218071e15ea01c784888071e092a0948803bc325c00ef05d3003bc2f3c00ef05bf003bc16ec00ef05b7003bc16cc00ef05af003bc1ebc00ef0c33003bc032c00ef00c9003bc030c00ef0c31003bc2f4400ef05cf003bc149c00ef0c21003bc173400ef05c9003bc0b5c00ef01bf003bc0b8400ef01c7003bc0ebc00ef0c01003bc306c00ef0c93003bc0e4400ef0be7003bc2fbc00ef0443003bc2cf400ef0bf9003bc127400ef0681003bc01dc0c8501c782d98071e0b5e01c783d78071e186601c780658071e019201c780638071e018a01c786188071e0b9201c782548071e0b9a01c7801b8071e038201c7877f8071e093a01c783d58071e124601c784878071e0c8601c784a48071e1686072a80e0c17340383003700e0c0324038300c500e0c3084038305c900e0c017c0383088505b6406fe05ae01bf82e9806fe179e01bf82df806fe0b7601bf82db806fe0b6601bf82d7806fe0f5e01bf8619806fe019a01bf8064806fe018601bf8062806fe186201bf82e6806fe0b9201bf81e4806fe193a01bf864a806fe19be01bf81c8806fe1c2201bf8247806fe036a01bf877f806fe00be01bf8332806fe16820dc680dac0324036b05cd00dac1724036b049d00dac242c1da9005383d78014e02b2005380ab8014e00960053864b8014e0ba6005385e78014e0b7e005382dd8014e0b6e005382d98014e0b5e005386188014e0b9a005382e48014e0002005380588014e05d200538029806d605ae01b586f8806d6182a01b58704806d6084201b586f7806d617de01b58619806d6019a01b580c6806d6079201b5864e806d619be01b5876a806d6072201b585a481912031b05d300c6c2f3c031b05bf00c6c16ec031b05b700c6c16cc031b05af00c6c1ebc031b0c3300c6c032c031b00c500c6c30c4031b0c2100c6c2204031b0b6d00c6c0e44031b092300c6c32c4075d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x29f82dd80a7e0626029f84b480a7e061a029f812581d5a051f05b50147c16c4051f05c90147c12a4051f07af0147c3084051f05cd0147c3024051f020d0147c07b4051f09910147c0314051f00c30147c0324051f00cb0147c0334051f02610147c2344051f03710147c06f4051f0bcd0147c2db4184d009580ab8025602aa009580ac802561552009582e0802560b7a009582dc802560b6a009582d8802560096009580f7802560162009580008025600a60095801780256196e0095810680256051e0095804880256012a029f804980a7e004a029f82db80a7e0b76029f82df80a7e1bda029f81eb80a7e15b603ee8147c2aa4051f05c10147c16f4051f05b90147c00bc051f05b50147c16c4051f) (ReplayFast.packedGroup 2 0x55300cd0154c0324055300c50154c3084055305cd0154c0a7c055309c90154c272c05530bcd05b640a7e05de029f82e680a7e0b92029f82d780a7e0c06029f86ad80a7e0b66029f856d80a7e1c66029f85aa80a7e00be029f85c080a7e0b6e029f839d80a7e1aae))))
def a8 : List (Nat × Nat) := [(11,0xed46362aa07102820f1070827c1380380180080032011), (23,0x31b15503880f9078838412007f03e01e008203e), (41,0x1c407802040fe041), (59,0xaa81c40940460070030014808003200a), (62,0x6362e8955038812e09404702300f101f00e00600290100074032014), (74,0x71013e09c04802040fe041), (198,0x2aa07101f00f007081e00e004101800bc05a01f), (218,0xaa81c40a080c005a02a014808003a019), (223,0x2aa07101f00f004881e00e004101f00c005201e), (224,0xaa81c40a080e006002f014808003e01d), (227,0x18d8ba25540e203f01e209003e010407c0300100074032010), (246,0x18d8ba21c40788240082031), (247,0xba41c40708240082021), (262,0x6362aa07101f00f104e026012007802080f8040010), (290,0x1d00c6c5d12aa071025c12c07880c0050011), (304,0x1da8c6c5d12aa071025c12c09404601e20380180080032011), (318,0x18d8ba25540e204b825812808e03c40600290100074022005), (325,0xed474031b1744aa81c409704b02500f103f81c807c0380180044014004), (327,0xed46362aa07101f00f104f027013009003c010407c020), (335,0x5fa2e8955038812e09404001e20e106002400fe03e01800bc058011), (340,0xbf45540e205042000f1070830013c09c04801fc07c03001780b0040011)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5270049c0bc4012702570049c19dc012705cb0049c080c012702eb0049c024c012b0281004ac09fc012b0c67004ac31ac012b0067004ac145c012b067d004ac219c012b0a77004ac142c012b050f004ac137c012b0c07004ac29f4012b04f3035f4024e0066009384498024e0636009380298024e1e2e009382dd8024e0b7e009383108024e107e009386d28024e00960093862e8024e060a0093818e8024e0162009380008024e02ae009380aa8024e02b2009385548024e17720093840c8024e0176009385d38024e00260093812b8024e0b960093877c8024e00ce009380d08024e030e05808033c055c00cf01550033c056400cf0aa90033c170400cf05bd0033c16e400cf00330033c382c00cf09cf0033c0c7400cf05cd0033c173c00cf004b0033c014c00cf08930033c0c6c00cf0f170033c16ec00cf05bf0033c188400cf083f0033c369400cf003d0033c272400cf0c210033c172400cf00b10033c272c00cf0a590033c00dc00cf00510033c02ac00cf059f0033c04fc14d1001382e08004e0b7a001382dc8004e1c16001382e68004e0b9e0013801e8004e1392001382938004e1e2e001381788004e04ae001382e48004e0952001382e58004e0402001380fc8004e03fa001380338004e060a001381398004e0122001381368004e1df2001384e78004e0026009380d08024e0ebe009386d38024e13de009382788024e059e07fa8009c16ec002705cf0009c1734002702010009c22fc002705e30009c0b7400270a330009c0524002700fd0009c011c0027048f0009c09b4002702570009c00f4002702730009c024400270c5d0009c0bfc002703050009c07e4002705bf0009c1884002705c10009c172c002705c90009c1ddc00270cfd0009c1aec0027075f0009c1754002703010009c251c00270d4b0009c3bf40027074d0009c25bc00270a8b0009c17dc0027009b0009c18ec0027082f0009c1d44002701130009c03cc002700130049c1f1c012700d3039e40246050200918635802460eee07668033c0bc400cf068d0033c1bf400cf02990033c0a8400cf02a50033c143400cf05090033c314c00cf0f190033c35d400cf0c650033c0a240d49003d8293800f60ffa003d80d4800f604f2003d83e0800f61c76003d86f1800f6040208bc8019c014c0067004b0019c055c006701550019c056400670aa90019c1704006705bd0019c16e4006705b50019c16c4006700010019c02c40067031d0019c00bc006701ef0019c00cc007b003d0033c019c012300910049c024c012b0025004ac16dc012b05bb004ac16fc012b0ded004ac0fbc012b0adb00a84019e19620067865a8019e05be006785548019e0b82006782de8019e0b72006782da8019e0b62006780f78019e005e006785dc8019e0b92006782548019e0f5e006786108019e0b9a006784c88019e018a006780608019e0186006780638019e0192006780658019e019a0067814f8019e0b5e006781308019e0b66006781c98019e0b6e006787418019e0b76006781228019e0b7e0067804a8019e15b2006786a78019e16c20067803380aa6051602a9862780aa60f4202a9826a80aa6098e080c804ac16d4012b0095061340a7e0b9e029f829280a7e1962029f865a80a7e05be029f82e480a7e1ac6029f84e780a7e17ce029f80c580a7e185a029f860f80a7e112a029f816e80a7e05b2029f834280a7e0f6e029f816981c8a012b00cd004ac0324012b00c3004ac3084012b05c9004ac0a7c012b0d63004ac273c012b0be7004ac225416d9003d8025800f60066003d8658800f6196a003d80ab800f602aa003d80ac800f61552003d82e0800f60b7a003d82dc800f60b6a003d82d8800f603de003d8058800f60002003d8029800f6005e003d82e4800f60952003d83d7800f61842003d84eb800f6065e003d8194800f603da003d84c8800f60186003d8063800f60192003d801e80256184e009586ad8025616560076801ec02c4007b0c21001ec1724007b0157001ec0554007b0159001ec2aa4007b05c1001ec16f4007b05b9001ec16d4007b05b1001ec012c007b01ef001ec1ebc007b0053001ec275c007b01ed001ec2644007b00d1001ec032c007b00c9001ec031c007b00c3001ec0004007b002f001ec00cc007b0cb1001ec0ca4007b0cb5001ec0cbc007b04a9001ec1734007b02ed001ec2204007b0345001ec308c007b0339001ec2954007b0077001ec22c4007b003d004ac04fc0c51003380ab800ce02aa003380ac800ce1552003382e0800ce0b7a003382dc800ce0b6a003382d8800ce0096003380f7800ce016200338000800ce00a600338017800ce0b9200338254800ce0f5e00338610800ce0b9a0033804a800ce0552003384eb800ce065e0033846d800ce03da003384c8800ce018a00338063800ce019200338065800ce05e600338176800ce0f5600338491800ce16da00338321800ce068a0033801980d4e18460353860880d4e06720353852a82d0a05e705b50179c309c05e701c106ad40aa6016202a980ab80aa6000202a980aa80aa602b202a9855480aa60b8202a982de80aa60b7202a9802980aa6177202a9802580aa6005e02a982da80aa60b6202a980f780aa6012a02a9814780aa6063a02a9815480bce012202f3804980bce004a02f382db80bce0b7602f382df80bce1bda02f381f780bce15b601508154c16d4055305b10154c07bc0553045f0154c1724055304a90154c1ebc05530c210154c1734055309910154c0314055300c10154c031c055300c90154c032c055300cd0154c0ba4055305af0154c16cc055305b70154c16ec055305bf0154c2e9c05530e910154c0914055302a90179c2b6405e70d4f0179c2d8405e700670179c0a2c05e70c4f0179c1e8405e704d50179c131c101902a982da80aa605520c268174c172c05d305170174c173405d309c90174c272c05d30bcd0174c00dc05d30b350174c1a1405d306430174c1ca405d3000f0174c23f405d302db0174c1c8c05d302d90174c0b3c0e05) (ReplayFast.packedGroup 3 0xb10033c0c1400cf00930033c27a400cf09ff0033c07a400cf01e10033c07dc00cf09cb0033c00dc00cf00950033c3be400cf09cf0033c019c010b0da70042c2494010b0b470042c0214015702cf0055c0b54015704730055c37ac0d8100958139802560b82009582de802560b72009581408025604fe00958634802560bee009585a3802560c9e0095833e8025614ee009582858025602c60095858c835d2012700330049c224c0127031b0049c014c01270f170049c16ec012705bf0049c18840127083f0049c36940127004b0049c09cc012703050049c0c74012700b10049c0004012701570049c0554012701590049c2aa401270bb90049c2064012700bb0049c2e9c012700130049c173c0127))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x530033c3c5c00cf05bb0033c224c00cf031b0033c16fc00cf06210033c20fc00cf0da50033c012c00cf08bf0033c178c00cf05c10033c16f400cf05b90033c382c00cf031d0033c173400cf05cf0033c00f400cf09c90033c000400cf0dfd0033c270c00cf00bb0033c0bc400cf02570033c172400cf04a90033c1ebc00cf0c210033c172c00cf) (ReplayFast.packedGroup 0 0x33c055c00cf01550033c056400cf0aa90033c00cc00cf))))
def a9 : List (Nat × Nat) := [(9,0x3a01c08d605540e204001fa0f1070826c12207f02080f8062020), (25,0x1c404802040fe041), (30,0x8003f41e20e105d827412203b), (51,0x7101f40dd04081fc082031), (72,0xe106f83741a80d00580270136091), (335,0xba05540e20478238118088038413a03e01c00c0040011), (372,0xba05540e20478238110070827813809901f00c0040011), (377,0x31b1744aa81c40a083c4070030016008003e01d)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6781698019e00ce00858204802160af60cbc8033c1b1c00cf07350033c0c4400cf049d0033c164c00cf03eb0033c157419790051835f801460d9e005180d480146035e005180d080146059e005184e480146139e005185f382452008f05cf0023c000c008f01c30023c1734008f01ff0023c0bac008f00530023c00cc008f08ef0023c321c008f0df10023c074c008f02ef0023c004c008f004b0023c095c008f08930023c0554008f01570023c2ee4008f01590023c2aa4008f05c10023c16f4008f05b90023c16d4008f0c210023c02c4008f031b0023c0c74008f05af0023c309c008f0a550023c16cc008f05b70023c16ec008f05bf0023c17dc008f06210023c20fc008f0da50023c00f4008f08bf0023c178c008f06810023c032c008f0b250023c0b8c008f00470028c1afc00a30ad503494011e1842004782de8011e0b72004781778011e184e004786f88011e0b6a004786438011e14aa004781758011e0d02004780658011e164a004781718011e0142004780418011e08be004782d78011e0b66004782db8011e0b76004782df8011e1d22004780e98011e1c0a004782e78011e0b9a004780fa8011e04ae004782d88011e0b92004782548011e0cee004782e58011e02ee004780e48011e14fe004785d08011e0cc60047835b8011e0a2e0047827b8011e02be004781868011e0622004786a98011e0d7a004783588011e111a004781698011e09ca004781328011e1696004782888011e0baa004784068011e062a0047806a81e42000705cf0001c014c000700330001c23bc000709ff0001c321c00070df10001c074c000702ef0001c004c0007004b0001c095c000708930001c055c000701550001c056400070aa90001c1704000705bd0001c16e4000705b50001c16c4000705c90001c12a400070c210001c19dc000705cd0001c172c000700010001c02c40007031b0001c0c74000706cb0001c2bcc00070c6f0001c0abc000701770001c05d4000701730001c29fc000704fd0001c00ec000705af0001c309c00070e050001c2954000705b30001c16dc000705bb0001c16fc000706210001c20fc00070da50001c149c0007003d0001c15ec000702a10001c32f4000705930001c025c000703190001c0c34000705d50001c000c008f0b250023c2e84008f05170023c13dc0a21000380648000e0196000380688000e0e66000384588000e000605d6801dc29fc007702cb001dc05dc007702d5001dc321c00770df1001dc224c00770bb9001dc2064007707af001dc173c007705cd001dc172400770c31001dc30cc007709cb001dc031c00770b97001dc0494007703fd001dc0f84007707df001dc11340077049d001dc21640077003d001dc243c1391001380258004e00a6001380198004e04ae001384498004e02aa001380ab8004e17720013840c8004e02b2001385548004e0b82001382de8004e0b72001382e78004e0b9a001382e58004e0b92001380008004e01620013818d8004e063a0013805d8004e1c160013878b8004e0b76001382df8004e0c42001385d38004e107e001386d28004e007a001384e48004e0026003b8033800ee03f6003b80ff800ee0076004782838011e0a120047828a8011e0a2e004780f18011e1632004784e78011e1aea004782478011e1e360047878c8011e15e6004782fb8011e0542004780428011e060a0700801dc173c007702c5001dc1734007701ff001dc07ec00770319001dc1704007705bd001dc16e400770e0b001dc00f4007709c9001dc149c00770f17001dc16ec007702f1001dc095c00770893001dc308400770677001dc172c007705c9001dc00dc00770051001dc00ec008f06b90023c1adc008f05630023c314c008f0c190023c0a441ae9003b818c800ee0b76003b82df800ee08b2003b8178800ee04ae003b82e0800ee0b7a003b82dc800ee0952003b8151800ee0542003b8152800ee0592003b82f1800ee18a6003b86ba800ee0512003b8783800ee1762003b8189800ee15f6003b8631800ee02ce003b80b1800ee03e6003b82fb800ee0baa003b84e7800ee05b6003b8247800ee1422003b83a6800ee1396003b8023800ee028e003b80d0800ee0f4a003b8438800ee0c8e003b801d81f1200a302f10028c0144012b06b9004ac1ad4012b02a1004ac15ac18a500518178801460ace0051862980146183200518148835d2006f05cd001bc173c006f003d001bc2724006f0527001bc16fc006f0621001bc095c006f0677001bc172c006f05c9001bc3c6c006f0f19001bc17dc006f0555001bc0c24006f057b001bc0a84006f0cef001bc20bc006f0593001bc1c04006f05e3001bc1584006f0305001bc1444006f02d9001bc0214006f0af3001bc07ac006f06fb001bc272c006f0de9001bc00dc00a301250028c0144012b0149004ac1624012b009b02c24021605aa008580bb802161396008580928269a00cf031d0033c02c400cf00010033c055c00cf01550033c056400cf0aa90033c012c00cf00530033c2ee400cf08190033c00cc00cf00bb0033c3c5c00cf05bb0033c16fc00cf0ba70033c224c00cf031b0033c188400cf083f0033c369400cf00130033c170400cf05bd0033c16e400cf0e0b0033c173400cf05cf0033c00f400cf09c90033c149c00cf0dfd0033c270c00cf02f10033c095c00cf05c30033c308400cf06770033c172c00cf05c90033c22fc00cf05e30033c019c010b068d0042c1bf4010b02990042c0a84010b02a50042c1434010b05090042c314c010b0085004ac080c012b02eb004ac024c012b0d75004ac3c6c012b0c6f004ac06ec012b05f7004ac2efc012b059b004ac1754012b02d5004ac05dc012b09cb004ac00dc012b0b47004ac0494012b0af5004ac193c012b0051004ac02b4012b0109004ac06bc012b07a5004ac167c012b06c5004ac1254012b013d004ac2184012b00e705354024e18a6009386328024e051206a48042c0bc4010b05cb0042c1724010b09ff0042c079c010b0d750042c0a240d49) (ReplayFast.packedGroup 4 0x798169801e60b96007980dd801e60b92007980f1801e605ce007984ff801e6190e007986f8801e603a600798177801e604ae007982da801e6095200798610801e60cee007982e7801e60b9a00798293801e6007a0079878c801e60612007982bd801e605420079865e801e60e02007982c9801e60d6e0079818c801e6060a00798139801e6061a007982b0801e60626007980e5801e60a2200798271801e60eba007980d7801e61df200798360801e6060e00798167801e600ce007982d7801e61c0a00798779801e60b6600798457801e60296007982db801e600f2008582c2802160b760085809b80216106605be8033c1ebc00cf0c310033c2f741391003784ff800de190e00378177800de04ae00378449800de1552003782e0800de0b7a003782dc800de0b6a003783d7800de0b9e003782e6800de0b9600378301800de1dfe00378204800de080e00378618800de0b6e00378741800de0b7600378023800de1e32003782bd800de197a0037818c800de040200368023c07fc008f01c50023c32f4008f057b06294000e0066000386438000e1be2000380298000e03a6000380098000e00960003812b8000e1126000383d78000e1842000382e78000e0b9a000382e48000e0002000380aa8000e02ae000380588000e063a000384778000e0006004781758011e03fe004780e18011e038a004780238019e18660067801d8019e0196006785738019e18de006781578019e00a2))
def a10 : List (Nat × Nat) := [(1,0x3880af05302040fe041), (9,0x1c404081fc082031), (27,0x7102000f107303841700af04881fc0f8078038010407c02c), (29,0x1740aa81c408003c41c20ce057824411e07f03e01e0082030), (35,0x8003f41e20e605d82bc15603b), (40,0x2e803841a00c0058024411c08c02080f806e030), (51,0x2e8071013805c02080c005a00c), (60,0x76a31b07102000fd078838415e0aa053824411a07f02080f806002d), (73,0x7883a81c80b805b82c01520a4)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f84498007e0b82001f82de8007e0b72001f82da8007e0952001f86248007e0b96001f818d8007e0156001f800f8017e0d72005f835b8017e1df6005f81868017e0ac6005f82f18017e00be00a78053802b618c600ad862c802b618a600ad8385802b60a1200ad8056803460bee00d1828680346062a00d184808034615d200d18623803460c1200d183e880346073e00d182498034617ae00d184ab80346169e05a88056c173c015b0c530056c0b14015b05270056c3084015b06770056c1734015b02e50056c129c015b0c470056c180c015b039f0056c37a4015b07a50056c27a4015b02dd01014029e0ac600a782e68029e0b9e00a7801e8029e0a4e00a786108029e0b9200a782ab8029e052200a782bd8029e0dde00a7865e8029e0e0200a780ff8029e04e600a783b78029e18d200a783018029e0fa200a787808029e0ca600a785fd8273a00bf00cd002fc032c00bf0c21002fc173400bf05c9002fc24c400bf0bff002fc01c400bf0069002fc01ac00bf0681002fc3b5400bf05ef002fc128c00bf039b002fc0a440bd5001f82dd8007e1842001f82e48007e0f5e001f84c88007e019a001f80658007e0b82001f82548007e0b9a001f81888007e0546001f814c8007e0542001f81528007e0bc6001f800f8017e17fe005f80388017e1ce6005f83aa8017e00d2005f83938017e08d6005f823f8190a003f0c53000fc0334003f00c9000fc0314003f0257000fc224c003f05bd000fc16e4003f05b5000fc3084003f05cf000fc1734003f05cb000fc1724003f0603000fc0e7c003f00a7000fc007c00bf07d1002fc017c015b01c10056c1cc4015b073b0056c272c015b02cf0056c0b54015b01a103604007e0b7a001f82dc8007e0b6a001f83018007e18a6001f80668007e1126001f82e58007e0a2a001f87838007e0512001f86328007e0126001f81568007e1762001f827c8007e07fa001f81678007e02ce001f80b18007e02ba001f853e8007e15d2001f82ea8007e139e001f81688007e0c86001f82478007e003e00ad806b81e3a014f02e50053c129c014f07a50053c029c015b05870056c194c015b02e70056c1f44015b05150056c0a240d4900ab82e4802ae062600ab8448802ae145200ab835b802ae061200ab8186802ae062200ab814c802ae054a00ab8629802ae051200ab804d802ae0fa200ab824f82402013705c9004dc12a4013707af004dc1734013704a303aa4025604ae009582d9802560fae0095804a8026e0626009b85148026e0d6e009b82ad8026e0532009b81528026e18a6009b83f18026e0512009b849881f82012b05cd004ac173c012b003d004ac16cc012b05af004ac2724012b07d7004ac3084012b05c9004ac1ebc012b0991004ac0334012b00c9004ac095c012b0aed004ac0b54012b0051004ac0214012b0c15004ac0a94012b0a8d004ac21b4012b06b9004ac0b34012b0745004ac0c34012b0643004ac2bac1481008583eb802160b66008580668021610ca008583f1802160b0e0085803483b5200770003001dc004c0077004b001dc014c00770033001dc095c00770893001dc1ebc00770c21001dc173c007705cd001dc172400770001001dc055400770157001dc02c40077031b001dc0c7400770da5001dc10940077083f001dc1884007705bf001dc16ec007705b7001dc16cc007705af001dc30c400770c33001dc0314007700c9001dc032c007700cd001dc00dc0077003b0042c0144010b02d30042c0214012b0095004dc0fac01370de7004dc21b401370653004dc05c40137016b004dc1d14013700a7004dc2b7c0bb10095844980256084a00958610802560b9a009582e5802560b920095856d802560a2a009582048025610ca009585ff802560e6a009581738025600d200958172802560942009583538025617ae009580b0816a2010b07af0042c20fc010b06210042c16fc010b05bb0042c16dc010b05b30042c16bc010b0c310042c1724010b04a90042c1734010b03130042c04b4010b01310042c1adc010b06b50042c264c010b03110042c0c34010b0ceb0042c2904010b0adb03f7400ee0026003b83d7800ee0066003b8449800ee0636003b86d2800ee107e003b8310800ee0b7e003b82dd800ee0b6e003b82d9800ee0b5e003b8619800ee019a003b8618800ee0006003b80aa800ee02ae003b8212800ee05ae003b8029800ee0b96003b82e4800ee0162003b816a800ee15da003b8099800ee0286003b83ef800ee124e003b80bc82f52006f01dd001bc07641bcd000380098000e0096000380298000e00660003812b8000e1126000383d78000e0b92000380008000e02aa000380ab8000e01620003818d8000e063a000380e98000e00060037801b800ee00f2003b86d2800ee107e003b8310800ee0b7e003b82dd800ee0b6e003b82d9800ee0b5e003b8028800ee02f6003a803cc172c00f301bb003cc172400f301e3003cc06e400f309ff003cc074c00f30257003cc19dc00f305cf003cc173400f30527003cc3c6c00f30cef003cc011c00f30f19003cc155c00f3057b003cc0a8400f30cbd003cc1efc00f30593003cc1adc00f30201003cc187400f30561003cc072c00f30511003cc1b9c00f306cf003cc137c14f90037818e800de0162003780ac800de02ae003780aa800de009600378029800de0066003782e4800de0b9600378001800de03c6003780dd800de006e00798009801e6177200798554801e60b82007982de801e60b72007982e7801e60b9a00798169801e6010a00798023801e2010b031d0042c02c4010b01590042c055c010b01550042c012c010b00530042c00cc010b05c90042c172c010b00030042c078c010b01bb0042c00dc010b02e70042c37c4010b00130042c095c010b08930042c12a4010b07af0042c3084010b031b0042c3694010b03eb0042c20fc010b049d0042c1884010b05bf0042c16ec010b05b70042c16cc010b05af0042c30cc010b00c90042c032c010b07390042c253c010b030d0042c0c440b25) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xab8151802ae053200ab8150802ae054a00ab820b802ae07de00ab8011802ae129e00ab8397802ae07ae00ab8172802ae0a2a00928033c224c00cf05cd0033c173c00cf003d0033c0e8400cf05270033c095c00cf06b90033c1adc00cf0efb0033c158c00cf04170033c029c00cf03ef0033c008c00cf00670055c0c140157011f0055c04740157068d0055c1bb4015707c30055c0b1c0157057d062a4029e0a4e00a7802f8029e0af600a783b78029e03fe0cbc802fc314c00bf0c47002fc14340e15001f822e8007e012a001f82db8007e0b76001f82df8007e0c42001f86108007e0b92001f83d78007e1322001f80668007e0192001f80618007e018a001f82e68007e0b9e001f801e8007e04ae) (ReplayFast.packedGroup 2 0x7e0b9a001f82e78007e007a001f84498007e1032001f82e08007e0b7a001f82dc8007e0f5e001f86108007e0b96001f82e48007e1322001f80658007e012a001f82db8007e0b76001f82df8007e174e001f800f8019e0742006783028019e0b5e00678033802ae0622))))
def a11 : List (Nat × Nat) := [(1,0x1c405782040fe041), (15,0x76a358155038810007e83c41c20b005702440fe07802080f8060020), (27,0xcb81c408003c41a00c005882b8122020), (29,0x1c407e02040fe041), (47,0x8003f41e20e607202ec1600ad), (60,0x1c408003f41e20e1057829c12208c), (66,0x31a15502820ae05601b807c03b01b80c004001d), (77,0x7100d806502080bc05a020), (83,0x10007e83c41cc0bb05802b412203b)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6b86a2801ae0ba2006b8126801ae0176006b805b801ae05c6006b8190801ae0002006b80ad801ae0162006b818d801ae1b46006b83bc801ae0c42006b8644801ae0b7e006b83fa801ae1306006b84ca801ae0b76006b8542801ae18c6006b82db801ae0b66006b82d7801ae00c2006b8325801ae14c2006b855f801ae0d92006b8565801ae15a6006b834d801ae18ae006b82b8801ae0ae6006b8123801ae0442006b8764801ae1a820a748030c322400c304030030c093400c309830030c318c00c30c3f0030c0f9c00c3049d0030c1fcc00c307cf0030c256c00c307f50030c171c00c304530030c317c00c3045d0030c0be400c30c750030c214400c301d30030c107c00c301330030c255c00c309330030c2e4400c3008d0030c1e7c00c302e70030c018400d700630035c16a400d705ef0035c089400d702850035c0afc0dd1005386a28014e0ba2005381268014e05c6005381908014e133a005386348014e0de60053835d8014e0026005380258014e0b2e005383da8014e191e0053811c8014e18c6005385428014e0a8602468025c3514009705d10025c31a4009702e30025c010c0097003b0025c0164009700410025c0bdc0097057f0025c192400970aaf01c4400ee0756003b82bf800ea00870c690021c1aec008706f30021c34e400870c8d0021c096c0c9100418634801060d76004180208010e0c920043813280e5200830c690020c2abc00830d0d01c1400ee0762003b868680e9a002702e30009c3514002705d10009c31a4002706f30009c0c8400270cd70009c3c0400270db30009c09e4002702750009c1934002700590009c0e940027057f01d44000e0002000380aa8000e02ae000380ac8000e01620003818e8000e0b92000382e68000e0b9e000383d78000e1552000382548000e0b82000382de8000e0b72000382da8000e0096000380298000e1772000380198000e002600038001800ee00760041801e80106003e004180ee8010603b2004180108010600d600418171801061862004182d7801060c02004184358010614aa004182d9801060c0a004182db801060b76004182df80106174e004180208010e0092004382f18010e1aa2004380478010e008609608024c095c009302750024c22fc0093077d0024c1f04009306c50024c0b1c0093057d0024c150418a9004384498010e1892004382e78010e0b9a004382e48010e011e004380508010e17fe0043840f8010e0282004382fb8010e013a0043816d8010e00920043859480e5a008305bf0020c1884008305cd0020c01c400830c490020c3084008305cf0020c1724008300950020c010c008300830020c023c008300af0020c239400830bff0020c04f4008308910020c167c008304c90020c01040c1d004380388010e0e8e004383b58010e11c2004384448010e0bc600438021802ae0c8600ab83be802ae168600ab818a81832012b05bf004ac1884012b0071004ac2d94012b0665004ac2244012b008f004ac25cc012b0747004ac010c012b05e3004ac1844012b031503be401ae04ae006b82da801ae00d6009582d7802560c02009584988181200d70c210035c172400d707af0035c264400d700cb0035c032400d700c70035c030c00d700c50035c095c00d708930035c12a400d705cd0035c272400d707ab0035c248c00d706430035c01ac012b03d7004ac1274012b0065004ac01dc012b0731004ac2d0c012b09cf004ac11d4012b0cb7004ac303c1395006b8610801ae0b92006b83d7801ae1322006b8062801ae0196006b8491801ae0b9a006b83d5801ae0c86006b8449801ae0952006b8038801ae1262006b85b6801ae00d2006b8339801ae076a006b85a4801ae19be09ce8010c224c004305c90010c12a4004307af0010c3084004305cd0010c0fbc004306030010c1f440043039f0010c30c400430c330010c0704004300c50010c030c004300c90010c0334004309cb0010c337c004309cf0010c123c004300770010c2fec00430b4103324007e04ae001f82e08007e0b7a001f82dc8007e0b6a001f82e48007e0952001f83d78007e0b9e001f82e68007e003e0021817180086186200218010801ae0c06006b8152801ae014e006b835c801ae0ac606b68010c117c004305af0010c16cc004305b70010c16ec004305bf0010c3a44004305c10010c16f4004305b90010c1814004305cd0010c173c0043003d0010c095c004308930010c16d400430c210010c172c004305c90010c01c4004300210035c1ae400d706b70035c3bec00d7030d0035c0c4c00d705630035c178c00d70bfd0035c180400d702970035c0a4400d705d50035c314c00d70c630035c0c3c00d7070b0035c17dc00d703150035c01ac012b0681004ac023c012b0903004ac2034012b00d5004ac04a40f21006b822f801ae1d22006b8427801ae0946006b8250801ae1066006b85fa801ae026e006b8074801ae00d607948010c1704004305bd0010c16e4004305af0010c1814004300710010c0bb4004305b50010c0c44004302a30010c0a64004302a10010c02ac00430021004ac0b94012b0067052a4008618a6002182d7800860b66002182db800860b76002182f18008605da002182e0800860b7a002182dc800860c0a0021834080086011e0021804a800861e0e002181448008618ca0021818980086055a002185d8800860e4e002182fb80086059e002180b38008602c6002184ab800860baa002181b880086004200ad806b802b6092207968055c314c015705af0055c16cc015705b70055c16ec015705e30055c1704015705bd0055c16e4015706050055c01c4015702ed0055c008c01570e730055c023c015700950055c3c1c015702890055c3194015700670055c0c4c015702ad0055c2ec4015702e50055c1c9c015705f70055c0b3c015701670055c255c015705d50055c124c015700d703cb40256011e00958041802560b5e00958302802560b6a009583008025610d600958779802560cca009581678025605aa06c08033c14540125) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x530050c02cc014300010050c056c014300b10050c0c6c014305d30050c3664014304510050c110401430c5f0050c18840143065f0050c289c014305bf0050c265401430eb90050c33e4014307cf0050c16ec01430d950050c1e04014305b70050c0764014301d30050c0f94014307d70050c1004014309570050c24cc0143008f0050c1ecc014302eb0050c2594014300730050c01d4014305d90050c1774014302370050c0a641475009d8190802761b86009d86a2802760ba2009d8171802760af2009d80418027618a6009d814c802760d92009d81498027614c2009d87668027612e2009d8464802760a5e0a448041c087c1765006b818e801ae02ae006b80aa801ae0006006b86df801ae00a6) (ReplayFast.packedGroup 2 0xab82df802ae12b600ab82dd802ae0b6e00ab82d9802ae0fae00ab83ec802ae129600ab82d7802ae0fc200ab83f1802ae026600ab84ab802ae125a00ab839d802ae139e00ab824e802ae00e600ab8046802ae121609208050c000c01430d450050c17440143024d0050c0c840143031d0050c370c0143006b0050c055c014301550050c36fc0143))))
def a12 : List (Nat × Nat) := [(1,0xe202040fe041), (9,0x38a10007e83841a80d004881e0082021), (15,0x3b51ac0aa81c408003f41e20e105802b812207f03c010407c030), (16,0x5fa2aa071015c0ac054027012207802080f806002c), (29,0xe284001f80e106a033c1980a004e01f00f001c), (32,0x38a10007e03c41c20d4068033c1980a003e01e0090018), (33,0xe284001f80e106a034019e0cc05002740f8078), (36,0x8003f41e20e106682ec140091), (37,0xe284001f80f107083501a00cc03e01e0082021), (41,0x38a100078838412207c03c013c082021), (48,0xd5c5540e284001f80f9078838019e0cd04881fc0f806002780f8070030), (51,0x3c41d40e405b82c01520a4), (53,0x3f01e209104081fc082021), (65,0x8003e41e80e7070033c18e0c5), (74,0xe806b034383f41e20e105d81fc07c03c01d80e006e03201800bc05a029012008403a00e), (78,0x38a10007e83e41e20ee07003401980c70420180082021), (80,0x1f00f1077033012208404081fc082021), (85,0xd5c5540e282d815c0ac05402600fe06c02780f8078030)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5582dd801560b6e005584ca801561306005583fa8015606420055818f801560646005586318015618d2005583b6801560de60055835d801561a42005583f58015604720055811e801560602005582a18015607620055812e8015618da0055835b80156072a0055857081712009700030025c36fc009703210025c05540097015b0025c055c0097031b0025c0c74009702e30025c3514009705d10025c0154009700570025c0274009707790025c0d840097024b0025c26740097005b0025c31a40097004b0055c34840761009d86a2802760ba2009d8171802760642009d84e3802761586009d81ac802760496009d84ce80276194a0042802bc015400af0003002bc351400af05d1002bc0b8c00af0ab5002bc16e400af05b5002bc16c400af0dbf002bc0c8400af015b002bc0c7400af005d002bc217c00af0057004ec15e4013b0ac3004ec2c7c013b00a1004ec291c013b0acf004ec2fcc013b05af004ec318c013b05b3004ec16dc013b097b004ec2564013b098f004ec2984013b0c57004ec1954013b0ab1004ec1b24013b009d0055c0a6401570c530055c2a240157052f0055c15e4015702470055c3b2c015706ad0055c02ac015f025f0057c3154015f0b9b0057c09c4015f0e29031f402ae0f1200ab83a1802ae09da06a08050c2b0c014305790050c2c7c014302e30050c0c84014305230050c2974014304f50050c263c014305b70050c16cc014305af0050c344c01430b090050c320c01430d0f0050c26cc1145005d8171801760496005d84ce8017618d2005d8379801760d76005d813c8017618ba005d812e82ae200af0055002bc000c00af0d45002bc174400af02e3002bc0c8400af015b002bc055c00af031b002bc0c7400af0357002bc366400af0057002ec016c00bb005d0050c1884014303c50050c0eb40143038d0050c1fd4014309830050c265401430b090050c315c01430a890050c318c014306550050c315401430cc70050c060c014304db0050c088c014302470050c01ac01430eb90050c186c014308d90050c29e40143055903b2401ae04f6006b858f801ae04760670802ac000c00ab0d45002ac174400ab00b3002ac02ec00ab00b7002ac0b8c00ab0dbf002ac0c8400ab031f002ac000400ab0155002ac056c00ab0157002ac02c400ab031b002ac0c7400ab024d002ac014c00ab006b002ac028400ab00550055c1634015705970055c0a8c01570a870055c363401570c630055c1c4c015706c90055c07640157030d0055c02ac015f0d990057c10dc015f06a30057c1074015f03e50057c1004015f00d90057c0374015f00db0057c0c2c015f01330057c255c015f049d0057c2274015f07a70057c24cc015f0b830057c01d4015f008f0057c0434015f07370057c134c1d5500ab818f802ae064200ab810b802ae0b2e00ab86a2802ae0ba200ab8126802ae05c600ab855a802ae0b7200ab82da802ae0b6200ab82bc802ae1a1200ab858f802ae18aa00ab8563802ae174200ab862b8339a00ab0003002ac351400ab05d1002ac093400ab031d002ac055c00ab0155002ac36fc00ab0053002ac01ac00ab00a1002ac2a1400ab015b002ac217c00ab02e3002ac0c8400ab031f002ac000400ab00b1002ac0c6c00ab00550055c0c4c015702b10055c0ab401570c630055c090c015702ab0055c0c24015705950055c260c015709fb0055c39dc01570e750055c157c0157057b0055c0a84015702190055c377c015706210055c2bf4015705b70055c216c015701dd0055c076401570d990055c17f401570c610055c16cc015707d70055c16bc015707e10055c1f8c015709eb0055c0534015700ab0057c2b2c015f0ad30057c14bc015f06ed0057c1b6c015f02710057c0c64015f07610057c3154015f05850057c0644015f03170057c1ab4015f054505f5402ae05c600ab8291802ae158e00ab8510802ae0a5e00ab8746802ae02fa0b5a8050c056c0143085f0050c000c01430d450050c1744014302e30050c0c840143031b0050c1fd4014306870050c25ec014307110050c1884014305b70050c05e401430d990050c16cc014305af0050c2b4401430ad30050c14bc0143052306a1401560006005586a2801560ba2005581268015606420055818e801561b86005580358015602b6005580ab8015602aa005586df8015600a60055842f8015601660055805d80156016e005580008015601620055818d801560142005582bc8015619120055861e80156187e0055802a802ae1bbe00ab875c802ae131e00ab8298802ae1cf600ab8310802ae15fa00ab82db802ae0a7a00ab82fe802ae18c200ab82d9802ae0fae00ab82f6802ae0fc200ab83f1802ae093a00ab84f5802ae011e00ab802c802ae0e0200ab81c0802ae158e0a44802cc0c4400b30299002cc1cdc00b3007502ef401561a8a005582e880156049a0055872d80156187e0055861e801561912005582bc80156150a00558190801561b860055842f8015605c60055855a801560b72005582da80156063e0055818d8015605ee0055814980156157e0055810a801560d9200558188801560532005586208015618a600558185801560156005583108015615fa005582fe8015618c200558056801560b6e005584bf8015612ea005584c38015610a6005585d2801560bca0055830f8015600aa00598057801660c06005985018016615960059870982b4a00ab0579002ac351400ab02e3002ac181400ab037d002ac16bc00ab0055002cc016401a30acb0068c2b4c01a30bed0068c315c01a306f70068c064c01a307c90068c1ab401a30c550068c152c01a3025f05f5402be01e200af82dc802be0b6a00af84ab802be00ea00af869a802be0c6600af83c9802be011e00af82ff802be063200af809c802be184a00af837e802be0f9a00af813882b2a015b05b30056c1f5c015b07d90056c16bc015b07e10056c1f8c015b01330056c24b4015b09cf0056c01cc015b00750056c21ec015b062b0056c132c015b00e50056c255c1705) (ReplayFast.packedGroup 3 0xd1d002bc013400af0d15002bc3bb4079500558000801560006005586df801560636005586d280156107e005583108015612b6005580ab8015602aa005581b080156106e005584cb801560b7e005582dd801560b6e005582d9801561306005583f9801560fd2005584a68015613120055844e80156132a005583fa801560ef2005580258015606420055818f8015601620055818e8015605f2005581278015610a20055802a8015e0ba20057805e8015e170a0057802b8016e0762005b85ca8016e1ca20d20802bc20dc00af0e67002bc215c00af0c6f002bc021c00af0107002bc109400af073b002bc2bbc00af0103002bc041400af047d002bc121c0c85005581278015606c200558310801560b7e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1b83f98006e0fd2001b84a68006e1312001b844e8006e132a001b83bc8006e0096001b818f8006e0162001b818e8006e1ca6001b82e88006e017a001b802b8006e0762001b84d48006e0036005b828e8016e008a005b80838016e14a6005b80828016e01ee0718802bc188400af05bf002bc16ec00af05b7002bc16cc00af05af002bc395c00af) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1b80aa8006e00aa001b82238006e0006001b83248006e0002001b86df8006e0636001b86d28006e107e001b83108006e12b6001b81b08006e106e001b84cb8006e1306) (ReplayFast.packedGroup 0 0x6e02ae))))))
def a13 : List (Nat × Nat) := [(13,0xfc07c03c419c0a004802040fe041), (37,0xf104081fc082021), (42,0xfc07c03c419a0a004802040fe041), (44,0x1d58e5a12c07e83c41da03c01800bc05a024), (46,0x17482000fd078838419e0c5048013c082021), (53,0x8003f41e20cd065831414009d), (80,0xd601c508003f41f20f104c8240082021), (86,0xeac70331a155018a0b605702b015009803f81b00cc04f02280f8078038)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5783218015e039a0057823f8015e090a005782418015e12520340802ac12b400ab074d002ac275c00ab05af002ac16cc00ab05b7002ac16ec00ab05bf002ac171c00ab035f002ac317c00ab0819002ac010400ab0981002ac25ac00ab033b002ac3aac00ab0e2f002ac198400ab00f5002ac0a6c0bb90041808d801061d5a0041874a81f1a007f09d7001fc16c4007f019d001fc202c007f08d7001fc08f4007f026b001fc3404007f0661001fc17a4007f0601001fc00e4007f04ab001fc1cac007f00c7005f4006e0096001b80018006e1b7e001b81908006e0002001b80aa8006e02ae001b80588006e0636001b818e8006e0ef2001b86d28006e107e001b83108006e0b7e001b83fa8006e1306001b84ad8006e132a001b82dd8006e0b6e001b82d98006e0036003f801f8010606c2004184cb80106106e0041802b801060ba20041802a801060496004186318010618d20041817c801060082009d842880276013a00ab81d8802ae00b600ab8255802ae095a00ab81f5802ae072a00ab8330802ae031e00ab811e81bc2013b01a5004ec2be4013b0395004ec0c0416e5005b842b8016e01820a7a802bc000c00af0dbf002bc0c6c00af0da5002bc20fc00af0621002bc265c00af05bf002bc16ec00af05b7002bc16cc00af05af002bc256c00af0779002bc000400af0155002bc055c00af00bd002bc02d400af00b9002bc06c400af0db501ca401560c920055812980156088e0055841f801560c42005584ad80156007e005581b080156106e005582df801560b76005582db801560b66005582d7801561306005583f9801560fd2005584a680156132a005583fa8015606420055818f801560ba2005586318015618d20055866c801560606005584d08015600820055802a8015e00ae005b81f58016e039e005b83308016e03aa005b82128016e0812005b82ce8016e180a005b82f88016e010e0e2a802bc20dc00af0dfd002bc12ac00af0831002bc030400af004d002bc29ec00af03b1002bc066400af01a5002bc27140729005586348015604a60055863b80156197e005581158015607d60055857c8015609560055841880156076200558060829ea008302f10020c32fc1781003f8310800fe0b7e003f82dd800fe0b6e003f82d9800fe1312003f844e800fe132a003f84ad800fe1306003f83fa800fe0642003f812b800fe0352003f80d7800fe0366003f80d0800fe0762003f81ca800fe0ba2003f81e5800fe0966003f8256800fe18c6003f8680800fe19ea003f8063800fe102e003f8178800fe0d6e003f865f800fe134a003f83b9800fe053a003f8324800fe177e0c52800dc000c0037031b000dc36940037083f000dc188400370995000dc1fd400370779000dc0c840037031d000dc006c007f0257001fc00fc008300550020c010400af05d1002bc31a400af076d002bc2a1400af06f3002bc1aec00af07eb002bc08e400af054301234010600aa0041800180106007e004182c6801060636004183bc8010600360041812b801061b4a0041841f801061b7e004183108010613120041844e801061306004183f9801060fd2004184ca801060fea00418190801060002004180aa8010602ae0041805880106063a0041805e8010603be0041835b801060e2a0041816a8010614fe004180208109200ab0003002ac00fc00ab058d002ac0c6c00ab0779002ac006c00ab0257002ac369400ab083f002ac188400ab05bf002ac16ec00ab05b7002ac16cc00ab05af002ac36fc00ab0983002ac1fcc00ab07e9002ac253400ab0989002ac227400ab0995002ac256c00ab07f5002ac0c8400ab0001002ac055400ab0157002ac02c400ab031d002ac31bc00ab0c63002ac109400ab05d1002ac255c00ab00bd002ac077c00ab0041002ac310c00ab0a71002ac385c00ab0e6b002ac17c400ab070f002ac2a6c00ab0409002ac0f2c00ab0e2b002ac022c1dd9004180ef8010605f20041841f801060c42004182df801060b76004182db801060b66004182d780106054e0041838a801060536004182048010612ce004182ed8010607960041803a801061dda0041804582bba007f031b001fc1de4007f001b001fc095c007f0da5001fc000c007f0dbf001fc20fc007f0621001fc260c007f07f3001fc1fa4007f094d001fc2624007f089d001fc2654007f07dd001fc256c007f07f5001fc116c007f004b001fc0c84007f0001001fc0554007f0157001fc02c4007f031d001fc1924007f003b001fc1744007f00bd001fc077c007f003f0020c31bc008304250020c255c00830041002ac0c0400ab022d002ac096400ab022b002ac099400ab0d73002ac17e400ab087d002ac0e5400ab03cb002ac393400ab0b6701d84010618de004182128010603be0041801d8010604ae00418310801060b7e004182dd801060b6e004182d9801060b5e0041822b80106109e0041858e80106128a004182a6801061a2a0041830c801060da2004181e5801061a7600418776801061a7a004180458010608120041843e8010613560041857b8010618b20041858b81f62007f0321001fc20fc007f0621001fc1fd4007f0983001fc2654007f0649001fc00ec007f05d1001fc077c007f0257001fc2624007f07dd001fc256c007f0db1001fc336c007f0999001fc1ad4007f03eb001fc1a6c007f022f001fc08ac007f0d6f001fc0c3c007f099b001fc35cc007f0b1d001fc29fc007f04ef001fc18dc007f03cb001fc09bc007f0425001fc1764007f0e49001fc00fc0bcd003b812b800ee18c6003b8634800ee194e003b8542800ee0de6003b866c800ee044e003b82a78091a00370003000dc0c6c00370da5000dc20fc00370621000dc265400370983000dc1de40037004b000dc36fc00370321000dc0c7c00370155000dc055c003700b1000dc0c7400370361000dc015400370649000dc0bdc00370253000dc006c00770323001dc318c00770d39001dc329c00770041001dc00ec00af0301002bc08ac00af06b5002bc0bc40b89) (ReplayFast.packedGroup 4 0xfe0b8e003f840c800fe0cb2003f8190800fe0636003f82e8800fe138e003f84eb800fe06b2003f81af800fe0b5e003f8125800fe18be003f82d9800fe0b6e003f82dd800fe13f6003f84bd800fe12b2003f84ba800fe130e003f82df800fe18c6003f8782800fe18d2003f8404800fe0c42003f8417800fe007e0055817c8015614c2005582988015619b2005583c3801560d9200558131801560a6e0055834d801560de20055857c801560ae2005582b9801561e06005583488015614ea00558670801560cf200558123801560eae005580b480156151206ae801fc275c007f05af001fc16cc007f05b7001fc16ec007f05bf001fc171c007f0819001fc1964007f0959001fc25d4007f05e5001fc1744007f0c69001fc27ec007f097b001fc0c84007f0f05001fc318c007f0ba3001fc25fc007f024b001fc170c007f0ab5001fc16e4007f05b5001fc16c4007f031f001fc178c007f0853001fc31d4007f003f002ac066400ab01a5002ac2be400ab08d7002ac0cac00ab025b002ac340400ab0ee1002ac12b400ab05fb002ac02fc00ab0031002ac22b400ab04a5002ac013c0e99003f84eb800fe0b5e003f82e3800fe1032003f86fe800fe0b6a003f82d8800fe1382003f8427800fe1142003f8196800fe007e0055819580156176e0055825680156017e00558062801560186005580658015602220055802a8015e1a32005785a48015e0c0a))
def a14 : List (Nat × Nat) := [(13,0x1f80f807882040fe041), (29,0x10007e03c41c80e106a033c1980c90628280122084), (31,0x2aa07142000fc07c83c418009003f81f00c004f02080f8060020), (32,0x1c08d5e14e08e01b80bc05902a013c092045020807403200e), (45,0x155018007f0278124082038018008003a011)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8c10004c273c001300090062c2134086900bb8026802ee021200bb8392802ee16fa0834805bc021c016f010d005bc1c94016f0b7d041a402be01be00af806c810d2013f020b072f401be00c6006f817d801be0a52006f800d801be0a3e006f8025801be0006006f86df801be0002006f80aa801be02b6006f8058801be0636006f818e801be1b46006f8310801be0b7e006f84c4801be0b76006f844e801be0b6e006f80378027e078e009f80cb8027e013e00af83eb802be03a200af81058084a013f0197004fc0c6c013f0da3004fc1884013f05bf004fc16ec013f05b7004fc16cc013f0003004fc36fc013f0989004fc2274013f0001004fc256c013f0837004fc1fcc013f015b004fc260c013f07cf004fc1fd4013f0155004fc171c013f0453004fc317c013f031f004fc0c84013f0323004fc02e4013f00b1004fc0bbc013f0133004fc02ac013f0a19004fc1c94013f0835004fc38b4013f038f004fc2df4013f0d85004fc38d4013f0ed3004fc3984013f010b004fc0434013f010f004fc2fa41d850063816f8018e00060063818f8018e0642006386df8018e06460063805c8018e0036006380aa8018e0b8e006380258018e0002006380ad8018e01620063818d8018e063a006380318027e08a6009f86d18027e18be009f83108027e0b7e009f83f98027e0fea009f84c18027e12b6009f84c48027e132e009f82dd8027e0f9e009f841b8027e113a009f82db8027e0b66009f82d78027e00de009f81e38027e0166009f854c8027e083e009f804f802be015600ae8059c074401670a8f0681402be000200af8001802be1b7e00af818d802be1b4600af8310802be12b600af841b802be132e00af84c1802be0fea00af800d802be0a3e00af8025802be064200af818f802be02aa00af80ad802be063a00af850c802be0e4a00af841a802be1c5a00af81c7802be059e00af8169802be1b0a00af8134802be18e20abc804fc16fc013f05bb004fc16dc013f05b3004fc16bc013f095b004fc20dc013f07f3004fc260c013f07cf004fc265c013f05c7004fc114c013f0c5f004fc0c7c013f0321004fc0c8c013f0dfd004fc213c013f009f0057c192c015f04390057c3afc015f041f0057c02ac015f0a190057c1c94015f08210057c0b3c1cfd00ab8043802ae020e0cf6804fc16fc013f05bb004fc16dc013f05b3004fc16bc013f095b004fc20dc013f07f3004fc260c013f07cf004fc265c013f05c7004fc114c013f0c5f004fc147c013f031f004fc0c84013f0323004fc0bdc013f0293004fc2144013f09bd004fc395c013f01d1004fc021c013f0107004fc33dc083d006f8310801be0b7e006f82dd801be0b6e006f82d9801be0b5e006f84ad801be106e006f84cb801be132a006f84c1801be1dda006f8026801be1432006f8392801be1dde006f81c7801be059e006f821c801be04d2068e8031c0c8400c7031b0031c06ac00c700630037c26e4165d006380d58018e0a520063828f8018e063e006381908018e0646006382e38018e10320063832c8018e00c6006f82d3801be18e6006f857c801be04ee006f8606801be060e006f868a801be07a6006f802a801be17d6006f8310801be174e006f8165801be0d0e006f84bd801be12ba006f8767801be09d2006f8524801be052a006f8417801be106e006f8027801be0b6e006f816e801be0cea006f83cd801be0b66006f8395801be1c7a006f83eb801be0fc2006f80378027e0116009f804f802ae0cfe0ec48031c06ac00c705290031c0c7c00c703210031c0c8c00c703010031c098c00c7025b0031c316c00c702670031c323400c707830031c322c00c703070031c345400c70d3f0031c0b4c00c7050b0031c0b6400c7004f0031c009c00c700ab0031c018c015f05bf0057c260c015f095b0057c0f4c015f09970057c16ec015f0ebf0057c1c84015f05b70057c1f5c015f01330778402ae064200ab8273802ae05a600ab828f802ae0b8e00ab840c802ae0cb200ab818f802ae12ea00ab806f802ae01b200ab82db802ae086a00ab81c1802ae0b6600ab80b7802ae104a00ab83f0802ae14fa00ab80ed802ae052a077e8031c171c00c70ba70031c188400c700270031c206400c705c30031c17ec00c700310031c0e0c00c700db0031c045c00c707990031c20bc00c7010707124013e1d3a004f81e18013e0afe03be8018c00c4009f08ad0027c013c0e390057801f8015e0b8e0057840c8015e0cb2005782e18015e156a005782dc8015e0b6a005782d88015e13ae005781ac8015e0b5e005782d98015e0b6e005782dd8015e13f6005784bd8015e12b2005784bf8015e12ea005782df8015e10120057802a8015e05f2005781278015e1986005786548015e10a6005781958015e11ae005786808015e00ae006382948018e0356006386908018e04ee006383628018e04b60063862d8018e0bf60063869f8018e0062006384568018e05b20063802781d3200af05c7002bc206400af0659002bc275c00af05af002bc16cc00af05b7002bc27ec00af097b002bc256400af0055002bc093c00af0ebf002bc0d1c00af0ab5002bc16e400af05b5002bc16c400af0ca9002bc235c00af0cc3002bc0cac00af02f9002bc214c00af0ba3002bc16ec00af05bf002bc25d400af035f002bc317c00af045d002bc147c00af05c3002bc0cb400af0bb7002bc29b400af009d002bc015c00c702110031c31d400c709bd0031c0c3400c702950031c158c00c706010031c17bc00c7000d0031c299400c700630055c02340da5005782dc8015e0b6a005782d88015e049e005786548015e11ae0057875f8015e0a3e005781908015e1c320057802b831ca013b0301004ec096c013b0b6702fd4015e0b72005784eb8015e0b5e005783038015e060a005786478015e18ce005786e98015e0a8e005781028362a00ab051f002ac0c8400ab0a61002ac14c400ab0253002ac098c00ab09bd002ac2fac00ab0211002ac386400ab0c73002ac151c00ab054d002ac32340da1) (ReplayFast.packedGroup 3 0x5c70031c206400c703210031c0c7c00c7024f0031c094c00c709af0031c3ae400c700af0031c188400c70ba70031c202400c7082f0031c041400c701030031c389400c704350031c03c400c700ef0031c20cc00c700eb03e34002600060009818f800260642000986df8002606460009800d8002602aa000982e38002610320009832c800260096000980008002600c60009817d8002600de000981278002604a6000984c780026135e000986ef800261d72000982db80026106e0009831080026174e000982d980026105e000982d780026015e0009840480026001200c58083803161c4a00c5808280316020600c5821a8031601e200c5807780316106600c5807581f1a001307250004c0b3c0013))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6f86d1801be18be006f8310801be0b7e006f83f9801be0fea006f84c1801be1312006f84ca801be0b76006f83e7801be113a006f82db801be0156006f82d9801be0fae006f82d7801be03a2006f8637801be1dda006f81e3801be0416006f8547801be195e006f8655801be0b36006f8656801be085e006f81f3801be05ce006f856b8100a00c7) (ReplayFast.packedGroup 1 0x6f8040801be00da006f8026801be0006006f818f801be0642006f86df801be0646006f805c801be02aa006f82e3801be0002006f80ad801be0162006f818d801be08a6))))
def a15 : List (Nat × Nat) := [(4,0xfc078830413a08103f8104060011), (24,0xb005702780f807002000f806402800e), (39,0x1c507e03e41c20ce06402780f801e), (42,0xe284001f80f907883901c20d40660304108041), (43,0x5540e284001f80f907882400fe07c030013c08203e01c00c0040010), (49,0xe285381f80f1070834419c07f03e014009e00e), (55,0x11107e03c41c00c104081fc0a0041018004401c004), (78,0xdb46af07c83841b20d402a013c08203e00f807403200e), (79,0x7883841820bc05c02bc14009f), (85,0xe807172aa044419c07f02f014009e03e01800bc01c004), (87,0x3f01980c806281f00aa045), (89,0x8003c41c80d006082bc13e084), (91,0x2aa04bc19c06e02f014009e045018008002200e), (93,0x2aa047c19c06e02f014009e045018008002200e)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d3002bc30fc00af031f002bc0c8400af0217002bc1ed400af058d002bc171c00af0819002bc196400af003f002bc322400af031b002bc16bc00af07e3002bc1f8400af04b1002bc12ac00af00bf002bc030c00af00c7002bc032400af00cd002bc015c00c30da30030c188400c10057824e8015e0b8e0057840c8015e06420057818f8015e1e0a005780d48015e035e005780d08015e1392005784e78015e091e0057802b801be0826006f8006801be0e9e0732802bc272c00af0321002bc0c7c00af0dfd002bc04cc00af0941002bc23cc00af002b002bc256c00af00e3002bc370400af09c503e3400ee0b8e003b840c800ee0cb2003b82e8800ee007e003b8644800ee049a003b855a800ee0b72003b82da800ee0642003b801d8015e0612005782ca8015e1306005784fd8015e0f16005786e18015e0c96005786ef8015e0b6e005780ee8015e03a6005781898015e0dba005782d98015e0fae0057875e8015e0fc6005784ab8015e0962005787738015e019a00be801dc171c00770819001dc1964007705d1001dc00fc00770c89001dc093400770321001dc0c7c00770c63001dc30fc00770057001dc1a1c00770293001dc085400770a85001dc1ad4007706c9001dc074c00770311001dc1a6c00770571001dc15cc0077006f001dc16cc007705b7001dc16ec007705bf001dc1884007705fd001dc098c0077003b0062c31a4018b05a50062c05fc018b06f10062c091c018b0551053a401be1bfa006f82d7801be0fc6006f83f0801be1386006f8258801be093a006f8255801be017e006f8065801be019a006f84a7801be1136006f839b801be0902006f8321801be00c6006f820c801be083e006f859f801be04c6006f8634801be15f206508031c04cc173d005782e88015e049a005786318015e187e005782e38015e10320057832c8015e007e005786448015e131e005784d78015e1bbe0057875c8015e0b6e005783108015e174e005782d98015e105e005783f18015e0fc2005782588015e09560057805f8015e0192005780658015e019a0057802b8018e03a6006383eb8018e12ae0ee6802bc12ac00af049d002bc12c400af0c63002bc28bc00af06b5002bc0c4400af030d002bc1cbc00af0737002bc1ccc00af0739002bc120410d1003f8644800fe049a003f8190800fe05e2003f83c5800fe18c6003f861f800fe18ea003f835a800fe134a003f8149800fe0b66003f84c7816da0013001b0004c0554001305c70004c2064001306590004c000c001303210004c056c0013031b0004c0c7400130009001fc0bc4007f00bd001fc1744007f09c7001fc1e2c007f09d7001fc0d64007f0c63001fc16bc007f024b001fc31d4007f08e9001fc16cc007f098f02db400260036000980aa800260b8e0009840c800260cb200098025800260006000986df8002606420009818f800260002000980ad8002601620009818d80026063a0009801f80026016a0009805c8002606460009802b800260012006380138018e00c6006f817d801be132e006f808a801be130a006f808b801be0c42006f82db801be0bfa006f82d9801be0b5e006f84e4801be006a006f83eb801be00de00c582c6803160b2e00c5874980316042e00c5866180316195200c5874d80316139e00c58068803161c4e00c586fe80316009a00c583a980316007200c5874c80316138a07c68037c0c8400df031f0037c10d400df05950037c1a1c00df0215002a400d603a2003584c6800d618de0035875f800d61afa04348013c1964004f031f0013c0b54004f00290013c20dc004f0027001ac245c006b02cb001ac162c006b095b001ac25fc006b00350037c188400df05b70037c17f400df05b30037c1f5c00df05af0037c272c00df0d150037c068c00df09b90037c082c00df0e8107684018e0012006380aa8018e0b8e0063840c8018e0cb2006380258018e00060063855a8018e0b72006382da8018e1b7e0063818f8018e000200638031801be0e4a006f841a801be001e006f82d9801be0b6e006f84fe801be146e006f84e4801be1c86006f848f801be003a08528007c16bc001f09c90007c2ccc001f000f0037c21741c69006380048018e00060063818f8018e0642006386df8018e06460063805a8018e02aa006382e38018e10320063832c8018e0096006380ad8018e0162006380228018e028a006380838018e00c6006f8231801be12b6006f84bf801be144e006f8236801be08de006f8072801be01c6006f8310801be174e006f82db801be105e006f8404801be0b66006f8082801be0206006f82d7801be1392006f83ce801be0e32006f825f801be0c4e006f83e3801be0242006f825d801be0daa006f826b8161200c701070031c002400c700030031c0c7c00c703210031c36fc00c703230031c02e400c700b50031c006c00c701550031c171c00c708190031c196400c7004b0031c000400c700b10031c0c7400c7006f0031c018c018b00c50069c034c01ab0307006ac3a4c01ab0809006ac19a401ab0e77006ac02bc01ab0687002a4034e0b8e00d3818f8034e064200d381918034e020e00d380318034e018a00d385d38034e103200d3832c8034e156a00d382dc8034e01a600d582d7803560b6600d582db8035613f600d584bd8035612b200d585d18035600aa00d58055803561d7e06048069c171c01a70ba70069c188401a7031f0069c0c8401a703230069c041c01a700630069c00d401a708190069c170c01a7031b0069c272401a700d10069c272c01a70d150069c068c01a709b90069c32a401a706bb0069c33ec01a70aaf0069c096c01a709af0069c02bc01a709cf0069c17ec01a7082f0069c123c01a70e970081403460a3e00d18170803461bba00d184e78034604ce00d180d88034618fe00d1836e803461a1e00d1859780346128605308062c0c7c018b03210062c0c8c018b05bf0062c260c018b09950062c0f4c018b05bb0062c3a4c018b0ca90062c3afc018b0e9d0062c16dc018b07d70062c04cc1de1) (ReplayFast.packedGroup 4 0xaf031f002bc0c8400af0323002bc077c00af05c7002bc206400af0659002bc170c00af0ab5002bc16e400af05b3002bc16dc00af05bb002bc27ec00af097b002bc256400af097f002bc25d400af0ba3002bc16fc00af0d29002bc188400af0ba7002bc17f400af045d002bc015400af04ff002bc330c00af0ca9002bc06cc00af02f9002bc163400af0605002bc013c00af0ca3002bc214c00af0d77002bc255c00af0635002bc2d6400af0241002bc05b400af0b1d002bc29c400af05d9002bc096c00af05ef002bc17ec00af0135002bc2dec00af039d002bc027406ed003b8004800ee0036003b80aa800ee0b8e003b840c800ee0cb2003b8025800ee0006003b855a800ee0b72003b82da800ee1b7e003b8190800ee063e003b8000800ee02b6003b8058800ee063a003b82e8800ee049a003b8644800ee007e003b801d8015e05f2005782cb8015e0f6a0057810b8015e18c60057861f8015e18ea005780e98015e00ae006182d9801860c0a006182db801860266006182dd8018612fe006184ba80186130e00618429801860b7e006184ab801860c4200618404801860bfa00618782801860352006180d780186034200618736801861d7a0061805f80186019a006187738018607720061877080dea00af0009002bc0c7400af0003002bc02c400af015b002bc055400af0001002bc36fc00af004b002bc006c00af003b002bc165c00af05d1002bc093400af0c63002bc31d400af))
def a16 : List (Nat × Nat) := [(4,0x1f80f104802040fe041), (7,0x17e0aa811006082700a0041008803801a009), (19,0x1c08aa81c5060818009e038018008002200f), (26,0x4001f80f9078834018a0c105781f0098048), (29,0x1f80f106002040fe041), (31,0x6b00e284001f20f10678244082031), (43,0x2fc955038a10007e03e41e20c104881fc0f8060027810407c030), (49,0x9701fc09e03e01800bc052007), (104,0x5d02aa04001fc0fc07c83841a00c5060817808203e01e00e004001f00e804401c004)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x89804481c62011708190045c3174011707c30045c0c1c0117052b0045c3a94011701b30045c16d40117084f0045c0314011705af0045c034c011703710045c180c01170ee70045c33cc0117008b0073c181c01cf08070073c144c01cf03a30073c0814042500d780ef8035e0a5600d781528035e19aa00d7870b8035e0db600d7828682c6201ab0255006ac077c01ab0951006ac08b401ab022b006ac266c01ab06b9006ac0a940c6d00d381828034e18ba00d383e18034e01de00d3801c8034e127600d384798034e01f600d3808480412018b0dbb04e4401be0006006f818f801be0642006f806f801be0036006f812a801be00c2006f80d9801be03be006f8004801be001a006f86d5801be1a2a006f8295801be042a006f8752801be02ca006f82a4801be060e006f80aa801be02ae006f82ca801be063a006f85e2801be1b06006f840c801be0626006f805a801be017a006f8025801be0002006f8058801be0b6e006f82d9801be0b5e006f84e4801be139e006f84e5801be091e006f86dd801be1e1a006f858e801be060a006f862e801be134e006f85c7801be0a8e006f871f801be0046006f85ba838d200c300090030c006c00c300030030c165400c3031d0030c0c8400c301df0030c2f1400c30b390030c055400c301570030c360c00c30c6f0030c0c4c00c3031f0030c085400c302550030c003400c30dbf0030c0c8c00c300bd0030c000400c3015b0030c02c400c3031b0030c107400c30d990030c114400c304410030c188400c30c5f0030c197c00c30a270030c037c00c305bf0030c255c00c3089d0030c16ec00c305b70030c16cc00c305af0030c015c00c30eed0030c0f1400c3019f0030c35cc00c30a8b0030c059c00c3022f0030c2a7400c30d270030c1f8400c306b90030c100400c303ad0030c24cc00c303110030c023c167d005784ab8015e0116005780848015e0e76005785778015e14d60057823e8015e09a2005783218015e00fe07ec8027c38ac009f007503f6400ee033e09b4800dc0034003700bd000dc002400370003000dc0c840037031f000dc05540037015b000dc055c0037031b000dc0c7400370d7b000dc3ae400370621000dc3664003705fd000dc147c00370819000dc006c00770531001dc14d40077053d001dc375c1675001b80ef8006e0432001b86c0839d2001b00030006c0c7c001b03210006c36fc001b03230006c077c001b00bd0006c0024001b00010006c056c001b01570006c02c4001b031b0006c0c74001b058d0006c165c001b07b50006c0a8c001b02510006c085c001b0d870006c258c001b0e690006c385c001b0a5b0006c158c001b03130006c31bc001b0d8f0006c1c3c001b0c530006c1074001b0d990006c10dc001b0e6b0006c1004001b030f0006c2b14001b05750006c0364001b00dd0006c036c001b07a70006c179c001b0a1d0006c2f1c001b089d0006c255c001b00e90006c38ac001b023f0006c0eb4001b00890006c0434001b07750006c0404001b0e9501c64002600060009819080026003600098004800360076000d80ef80036001a004f80278015e0b1a005782cb8015e0f6a0d768027c00ec009f00090027c000c009f03210027c0554009f015b0027c013c00af0687002bc1dec0c95004f80018013e0642004f800d8013e0076004f828f8013e001a004f850b8013e0012004f80aa8013e02b6004f818e8013e0f1a004f80278015e0c96005782ca8359a001b00090006c00ec001b01df0006c006c001b01550006c171c001b08190006c000c001b03210006c056c001b031b0006c0c74001b000d002bc015c00c306210030c17f400c302570030c324400c301b30030c1dec00c3098d0030c2ebc00c30b2f002a4015e0642005783fa8015e1306005784ca8015e1a520057853f8015e1d7e005786bf83112001b031d0006c02c4001b015b0006c0554001b00010006c000c001b0dbf0006c006c001b00090006c00ec001b00bd0006c015c001b07e10006c16bc001b051f0006c077c001b004b0006c0c84001b031b0006c39d4001b000d0030c368c00c3041f0030c188400c301330030c1fd400c3095b0030c262400c309950030c255c00c3089d0030c013c00c302f90030c163400c300610037c06b400df0d2f0037c259c00df03c70037c35c400df0eed0037c1f8c00df008b0499401860b1a0061817c801860c42006184ca801860642006183fa801861a520061820f801860fc2006186fe801860b5e006184e1801860b56006180ef8018605ae0061842780186071e00618030801be033e006f84b3801be136a006f831a801be0d12006f8217801be05a6006f85a681f8a00c306210030c265400c3095b0030c1fd400c3041f0030c077c00c303210030c0f1c00c30d710030c33d400c307e30030c022c1265004f80018013e0636004f86d18013e0c42004f84ca8013e1312004f83ee8013e02aa004f80ad8013e083e004f80008013e1b7e004f84ad8013e12ae004f818e8013e0642004f80048013e0076004f80ef8013e1cea004f83fa8013e1a52004f822d8013e0162004f800d8013e017a004f802b8013e0b5e004f828f8013e063e004f81918013e05ae004f82988013e14c2004f870d8013e10fa004f84de8013e12aa004f86b68013e13b6004f81808013e04be004f81e38013e071e004f85b3817e2001b03210006c0c7c001b077b0006c0034009f0d7b0027c085400a9000d8190800360ef6000d80d98003604ae000d83f0800360b5e000d818f800360646000d80ef800360b8e000d840c800360b1a000d87498003619a2000d858d800361932000d86618003616de000d86518003616b2000d8189800360c32000d802780036139e000d831a800360fc6000d84e480036163a000d8169800360482000d81808003618b6000d8621800360606000d81618003600c2000d83eb800360826000d82db8003601ba000d8006801be17ca006f868083aa200c3049d0030c00ac00c3092b0030c2dd400c30b670030c2f941d41) (ReplayFast.packedGroup 3 0x6f8000801be109e006f8058801be00de008981fd80226088a00898429802260752008981c3802260782008986798022616a60e3e8037c0c7400df00030037c0c8400df00090037c006c00df05950037c095400df031f0037c085400df00610037c035c00df000d0037c06cc00df052b0037c3a9400df00d50037c2c7400df03050037c36ac00df0d150037c077c00df01650037c055400df01570037c2f1400df0d830037c117c00df0b390037c0c4c00df0dbf0037c0c8c00df00b50037c02f400df004b0037c2ad400df05b90037c16d400df05b10037c000400df00b10037c037c00df006f0044c16ec011305bf0044c022401170e91004540226072e008981db8022614a200898773802260046))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6f812a801be063e006f810a801be00c2006f806b801be001a006f86d5801be0366006f8295801be1d4a006f806a801be163a006f862e801be0a8e006f8182801be03be006f868a801be02ca006f82a4801be060e006f80aa801be02ae006f85e2801be1b06006f840c801be0cb2006f859c801be0626006f817b801be017a006f8025801be1b7e) (ReplayFast.packedGroup 0 0x6f818e801be0006006f8190801be0012006f800d801be0b2a))))
def a17 : List (Nat × Nat) := [(4,0xfc07882040fe041), (6,0x3c419a0c104882040fe041), (13,0x78832018209104202040fe041), (29,0x4001820bb05c02c013e091), (39,0xe8055409703800dc06403000f806002f01680ac01c004), (43,0x3a0155023e0e006701fc0dc064030017809e04d01f00c005e004), (48,0x78838018209104202040fe041), (55,0x3c418209104202040fe06402080bc01c004), (105,0x3811abc1fa0e106e83380fe06e02f015009e04d02280f807802f010007c03a00e), (106,0x8003f41e20d9066032418a0c10500270122084), (107,0x8003f41e20e407083501a00c506082b4122084)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf582a981b6201e7025f0079c0af417d500ef82bc803be061600ef8070803be0b6e00ef82dd803be0b7e00ef855a803be0b7200ef82da803be14be00ef83c2803be10be00ef85d2803be062e00ef815e803be12ea00ef82f1803be18aa00ef842d803be01de00f3840b803ce1cda00f383e48199a01df012b0077c032c01df01530077c033c01df05850077c1f8c01df07e10077c136401df04b10077c12740d0100eb8291803ae14ba00eb8345814c2019f00cf0075c033401d700c90075c16d401d706050075c181c01d701330075c2bbc01d7073b0075c12a401d70ec50075c01a401d707d10075c01cc0c8500e98004803a6054200e9814c803a618a600e98185803a6018a00e9815b803a6054600e98058803a6000200e98001803a61b7e00e98025803a6001a00e9818e803a6064200e982e8803a6011600e98178803a603ba00e98070803a60b6e00e982dd803a60b7e00e98310803a6156a00e982dc803a60b6a00e986fe803a602ae00e9818d803a60ba600e9840c803a60b8600e9832c803a612b200e984ba803a6130e00e984c7803a6106600e9810f803a6025600e986cc803a618d200e9866b803a61e0200e980d0803a6030200e980d4803a61d7a00e98727803a61cda00e982fd803a6017e00e98063803a6019a00e98073803a60b5e00e98301803a61dce06048073c2714139d00e182d98038600c200e183f1803860fc200e1806680386096200e182558205a018b031d0062c000c018b03210062c0024018b000d0062c1744018b008b0062c006c018b024d0062c012c018b0ab50062c16e4018b05b50062c36fc018b00010062c055c018b00b10062c0c6c018b078b0062c318c018b0d8d0062c2f14018b0a290062c1adc018b0e5b0062c3ae4018b05310062c0a64018b05d30062c1884018b053b0062c14f4018b0c530062c2064018b0d990062c1ff4018b06830062c0a24018b06590062c06bc018b0e6d0062c35d4018b0ebd0062c263c018b00bf0062c16dc018b00cd00304022e049a008b80ec8022e054a008b83c58022e18c606b6800dc000c0037000d000dc174400370009000dc012c00370dbf000dc0c8400370001000dc055c003700b1000dc0c6c0037031d000dc0b2c003707f5000dc1ed400370687000dc3ad4003704e7000dc13ac003704e1000dc188400370add000dc006c011705d30045c3664011708190045c2e9c01170c690045c3c04011706590045c19340117098f0045c2574011704ad0045c16dc0117082f0045c1f5c011709570045c01bc011701d90045c0a940117052d034c401be0b6e006f83eb801be0b66006f85f8801be0fc6006f8258801be1dce006f8066802fa00370003000dc0c84003704e7000dc0034003705d1000dc138400370add000dc13ac0037031f000dc086c00370eb5000dc1a1c003707b5000dc0b2c0037024d000dc00240037004b000dc2ad4003705b9000dc16d400370dbf000dc00040037015b000dc02c40037031d000dc298c00370c89000dc3c8c0037001b0037c05e400df07110037c068400df019b0037c065400df085f0037c3af400df0e6d0037c263c00df00bf0037c16dc00df00cd0037c1f5c00df095700304006e063e001b81908006e0436001b875a8006e0d0e001b83da8006e0fea001b81658006e0ba2001b855a8006e0b72001b82da8006e0036006f8634801be1e02006f86d9801be1d7a006f80d4801be1cda006f805f801be018e006f8066801be0112006f8030801be00de008b82db8022e0cb2097a8044c255c01130d010044c1814011305af04e5401be0d0e006f83da801be0596006f82da801be0642006f818f801be1bfa006f8030801be0b6e006f84bd801be1bb6006f8759801be10f2006f8757801be1a6a006f8302801be0b5e006f84e5801be139e006f84e4801be138a09e08030c16cc00c307d70030c1f8400c307e30030c04cc1265001b83108006e10be001b857e8006e1cf6001b82fe8006e131e001b86308006e0c3e001b82db8006e0b66001b83eb8006e0fc2001b83f18006e1a62001b841c8006e0956001b82588006e019a00be8006c0024001b00030006c36fc001b03210006c0c7c001b01550006c056c001b031b0006c0c74001b052b0006c077c001b03230006c00340037001b0030c1fd400c306870030c3ad400c3077b0030c086c00c306210030c39c400c30d990030c17f400c305790030c147c00c308190030c344400c300230030c34ac00c30de10030c195c00c30207063c4008e0af2002382958008e1af2002380d38008e050a0023876e831ea0037000d000dc077c003700b9000dc00240037052b000dc02f40037004b000dc000c00370dbf000dc0c840037031f000dc000400370155000dc055c003700b1000dc0c740037001b0011c1654004702550011c085400470bc50011c31bc00470d830011c2ce4004708190011c1964004700610011c06cc00470ea50011c36ac004701650011c0c1c00470d150011c035400470b1d0011c0244004700d70011c008c00df02d50037c18e400df06c10037c0b4c00df02cf0037c08bc00df06b90037c0b2400df00390037c25fc00df05b70037c39bc00df0e5d070a400e612ae0039868080eea0047031d0011c000c004703210011c00240047001b0011c1654004702550011c0c7c004702150011c0184004700d70011c0034004701b30011c14ac00470ea50011c035400470b1d0011c3174004703050011c36ac00470d150011c0c1c004701df0011c0594004701550011c055c00470bc50011c360c004708190011c2ce400470c6f0011c02d40047004b0011c0004004700b10011c0224004700390011c01bc004703a10011c105c004703bb0011c0dfc004703ef0011c008c171d00398190800e6063e003984ad800e6144e00398236800e601c6003981d4800e607820039849d800e6007207c28044c1964011303210044c0c7c011302150044c197c011307f30044c261c011300e10044c0ea4011303c10044c16dc01130dbb0044c16cc0b5d) (ReplayFast.packedGroup 3 0x3210074c002401d305d10074c022c01d300c50074c0bc401d301dd0074c038401d305b70074c006c01d30a850074c093401d30ab50074c16e401d305b50074c0c7c01d3015b0074c0a8c01d302990074c0a8401d302b30074c0adc01d30c530074c03a401df05790077c310401df00eb0077c3af401df00ef007ac0bf401eb053b007ac085401eb068b007ac256401eb0beb007ac376c01eb0505007ac217c01eb0dd9007ac3abc01eb0317007ac2f0c01eb07fd007ac0c6401eb0e6d007ac161401eb0153005f403be156a00ef82dc803be0b6a00ef8190803be0af200ef8075803be1d7a00ef82e8803be0a6200ef810f803be01de00f58282803d601e600f5862a803d6199600f58123803d60a9e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xef8189803be18c600ef8121803be061200ef84fd803be177a00ef832c803be10f200ef842f803be1e0200ef86d9803be1d7a00ef80d0803be035200ef8736803be017e00ef8063803be019a00ef869a803be0c0a00ef82d7803be139600ef84e4803be01ce09e08074c02c401d300010074c000c01d30dbf0074c012c01d3000d0074c0c7401d3) (ReplayFast.packedGroup 0 0xef8190803be0ba200ef8045803be049a00ef855a803be0b7200ef82da803be1bfa))))
def a18 : List (Nat × Nat) := [(6,0x1e20c104882040fe041), (13,0x1e209104282040fe041), (17,0x8003f41f20f107003501980c80628304142091), (28,0x2aa03e015c09e03c013c01e004), (48,0x18d0aa812e05702b015007f02780f801c004), (55,0x1da8d5e65c2aa030015c0ac037019008203e01c008001c004), (68,0x18d8aa80ae04f013c01e004), (69,0x4001fa0f1067831415a091), (98,0xf105802b812208103f810401c004), (103,0x18d8bf25540a082d815c0ac05401fc09e04101f00c001c004), (112,0xc6855406002b81580a803f813c08203e018008001c004), (115,0xba011e04f02600ae04f01f008804000e), (116,0xf107682b812208103f810401c004), (117,0x2000f907a03c41d00e40660314132084), (119,0x32e955038a10007e83e41e20ef06002b8150091030013c08203e018008001c004), (121,0x2000f9074039c1ae0c9)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe98001803a61b7e00e98015803a612ae00e983eb803a60b6e00e9855a803a60b7200e98044803a6001a00e982e8803a6049a00e98004803a602b600e9818d803a618c600e98121803a613f600e9832c803a610be00e9840c803a6034200e986d98364a018b04b10062c157c018b0c630062c1adc018b06610062c0bc4018b07e10062c12ac018b049d0062c02fc018b00c50074c032c01d304730074c190c01d3047f0074c12140e69002b8038800ae063a002b8001800ae0642002b8004800ae001a002b82e8800ae0116002b800d800ae049a002b8025800ae1b7e002b818f800ae02b6002b8058800ae0636002b8513800ae01ba002b8236800ae01d2002b8070800ae0cb2002b842f800ae1032002b86c9800ae098a002b83f3800ae005600fd86e1803f60d9200fd8791803f614c200fd8149803f61b3e00fd829e803f613be00fd82ea803f607020e6e8015c093400570c630015c090c005705950015c36cc0057040f0015c06840057002b01de403a6000600e984ad803a60c4200e98190803a6063e00e98072803a601ba00e98513803a600e200e9800d803a6001a00e982e8803a6049a00e98004803a6009600e986df803a602b600e980ab803a6016200e9818d803a6063a00e98151803a6053200e98150803a618a600e98631803a601ee00e9835a803a603ba00e9807e803a6042a00e98080803a61b3200e9820b803a619ae00e98015803a6034203c08038c0c7400e300030038c0c8400e300090038c003400e305d10038c022c00e3001b0038c093400e3004b0038c36fc00e3031f0038c056c00e301570038c02c400e300710074c256c01d30a270074c037401d3046d0074c11c401d300e50074c03a4020703110081c0a8c020702990081c0a8402070c530081c318c0207030b0081c03dc020706b50081c0bc4020701dd0081c03f4020702150081c0404020705d30081c105c020703fb0081c20cc020700750081c12c40207072f0081c023c15dd010181508040605320101862980406043e010181268040618c60101835a8040603ba010181858040605460101818880406011601018620804060202010383168040e07f2010381ef8040e082a010382158040e0256010382588040e00ea092c8080c335c02030181033c403f6144e00fd818f803f6064200fd806e803f6054600fd8150803f6053200fd8629803f601ee00fd83f3803f601c600fd8233803f60cde00fd82ea803f60a6200fd86ef803f6086600fd81ed803f6086200fd82db803f60a7600fd84ef803f61bb200fd8620803f601d600fd8255803f60ffa0e14807bc0a1401ef02870219403a6000600e98190803a6063e00e98038803a601ca00e98238803a608da00e9806e803a6144e00e9818e803a6001200e98006803a60ba200e98045803a6049a00e98025803a61b7e00e980ad803a6016200e9818d803a601c200e9832c803a610be00e98757803a6103200e986c9803a6098a00e983f3803a601d200f78149803de051a00f786cf803de0baa00f786ea803de081e00f78791803de125607da8074c174401d3024d0074c038401d303210074c0c7c01d300e50074c037401d30a270074c2ad401d305b90074c16d401d306b90074c1b2401d302f10074c077401d30c630074c165401d306dd0074c375401d303db0074c103c01d30ebd0074c12c401d30d370074c0334017d00e1818f8038608e200e18233803860ba200e181908038612fe00e182db8038617e200e182d9803860fc600e1825880386018a00e183648038618c600e182ca803860b2e0dde8062c0c34018b055f0062c318c018b06610062c1f84018b04ab0062c1ccc018b00c9005f401c6063a00718001801c6064200718004801c6001a007182e8801c601160071800d801c6150a00718126801c600960071855a801c60b72007182da801c61b7e00718000801c602b6007180ab801c601620071818d801c6018a00718178801c603ba00718070801c60b6e007182dd801c60b7e00718310801c601d200718038803de0ba600f786cc803de103200f785d3803de0cb200f784ac803de12ea00f784c3803de13f600f78634803de0bca00f78404803de105e00f78631803de1e0200f78364803de1d7a00f78186803de01de00f78298803de19ae00f78143803de045e00f78114803de045600f780d0803de035200f78629803de048e00f78378803de1cda00f7811b803de046a00f783d8803de0aee00f7862e803de017e00f7853e803de0ebe00f782f4803de018e00f78064803de019a00f780a9803de01ee00fd816d803f6031200fd8396803f61b8a09ca807bc1aa401ef06f5007bc0b9c01ef0763007bc079401ef0317007bc1cec01ef0751007bc25f4081900ef8634803be1e0200ef8542803be0b1a00ef813a803be0f7200ef8351803be0c8e00ef836b803be0a8a00ef82a1803be0ace00ef80c0803be0d5200ef8123803be04660a7c8038c0c8400e305d10038c022c00e300e10038c16dc00e3024d0038c2ad400e305b90038c16d400e3031f0038c03bc00e30dc30038c1b2400e30d9f0038c31ec00e305ff0038c03dc00e302f50038c12a400e304ab0038c3af400e307e10038c1f4400e306050038c181c00e30071007ec2bbc01fb014d007ec03d401fb0217007ec342401fb0bdf007ec0b0418a900f7863d803de061e00f7855a803de1b3e00f785d4803de01c200f782ff803de061a00f782db803de0b7600f782df803de0c4200f782e8803de0b7200f782da803de064200f7818f803de017e00f78064803de019a00f780a9803de01ea00f7810b803de1a1200f78262803de18aa00f7842f803de15fa00f782fe803de174a00f7817f803de12ea00f784c3803de18c200f78097803de104e00f7869a803de0ea200f781f6803de07aa00f78267803de093a0738807ac0a4c01eb0321007ac0c7c01eb0a61007ac25c401eb098f007ac376c01eb0eb3007ac14ec01eb053d007ac141401eb0dd9007ac3abc01eb09ad007ac1a3401eb0317007ac0c640b09) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x7182b3801c61b3200718341801c609b600718366801c6035e00718336801c609e60adc8015c0c74005700030015c0c84005700090015c0034005705d10015c022c0057001b0015c09340057004b0015c2ad4005705b90015c36fc005700010015c02c40057031b0015c01c40057002b0062c255c018b00890062c1f5c018b06050062c16dc018b07e30062c16ec018b05bf0062c1884018b00e90062c370c018b00c50080c0c44020302a30080c03f402030bc50080c396c020305310080c277c1b3100fd8258803f605e200fd80ee803f60fc200fd8255803f6093a00fd805f803f6019200fd8065803f60e5e00fd823f803f60c8600fd8239803f608f207308062c03140d9100e98038803a60002) (ReplayFast.packedGroup 2 0x360012000d8001800360642000d818d80036063a000d80068006e0ba2001b81268006e0036002b8542800ae0116002b8015801c6187a007180e9801c60e2600718158801c60f16007186c6801c6178a00718514801c605320071875c801c60a6200718629801c60c420071829d801c60a7a007184bc801c61e0e))))
def a19 : List (Nat × Nat) := [(6,0xf104882040fe041), (112,0x6b00e284001e20ec068030015c0ac02080f8040005), (119,0xe284001fa0f807703a41c80e106a034019e0cd05882a0122084), (122,0x197438a17e08003f41f20f107603a41c80cc04201fc09e03e), (123,0x3c41d20e706601e0098048), (126,0x5f82aa03c41800b104881b008203e016808001e004)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x810008c2f640023084b0008c146c002301b70008c0b940d49000780048001e0542000786378001e0532000786298001e054a000781518001e0622000780068001e0096000780018001e1b7e000781908001e0002000780ad8001e02ae0007818e8001e000e0011805e80046016a0011805c8004603a20011873c800461cca00118783800460ba60011818680046050e0011840c800460cb2001184c7800460b6e001182d9800460b5e001183f1800460fc2001184eb80046093a001180138004600160011807b80046022a0e8e8005c22940017000b0008c01b40e65000780048001e0542000786378001e054a000781518001e0622000780068001e0096000780018001e1b7e000781908001e063e000780008001e02b6000780ab8001e02b2000780588001e063a0007800d8001e05e20007815b8001e039e000780268001e188200078003800460022001585138005601ba001582338005608da001586ea80056069200158402800560962001580408226a002305d10008c2ad4002305b90008c16d4002300c30008c12c400230011000ac15fc002b00150016c0314005b00c10016c0204005b0d050425400560962001582d88005613ae0015833d800560696001581998005614aa001584c88005601920015806580056129e0015862880056002a002d813c800b60c86002d8640800b61216002d80d282352002304b10008c0044005b09d70016c0d24005b067b0016c0cd4005b0a550016c12a4005b09910016c0324005b00cb0016c1e7c005b094f0016c1cdc005b00650016c12040c8500118258800460022002d81ec800b607b6002d84c8800b60182091e8008c12c4002304ab0008c02fc002300c10008c0324002300cb0008c247c0023091d0008c253c002304270008c00b4002300110074c1e8c01d3006503214030e156a00c382dc8030e0b6a00c381908030e063e00c383f18030e0c0600c383e88030e0b6600c384eb8030e095600c382db8030e106e00c384c78030e1bb600c387598030e10be00c386ec8030e1d5e00c3803d8030e114a00c3841880fca00f705b9003dc16d400f700c1003dc051400f70817003dc39b400f70ba9003dc09e400f70d9d003dc168c00f70beb003dc0c6400f7031702c24001e0542000786208001e0af20007814c8001e18a6000781858001e054a000781518001e06220007855a8001e0b72000782da8001e06420007818f8001e06360007810a8001e16fe000780798001e14ba0007862a8001e1d7a000780388001e00f60007819e8001e0fa2000781fc8001e06f20007841b8001e022a000780038030e147a00c387368030e0f920ba8803dc01c400f70ab5003dc16e400f705b5003dc3af400f704b1003dc02fc00f700c1003dc032400f700cb003dc030c00f7065f003dc031400f709d7003dc0cdc00f7067b003dc0c9c00f7062f003dc295400f70c25003dc242c00f7007b032140316106e0c048061c0d3c018703850061c0f7c0187042b0061c12740187094f0061c242c018700110321401c6063e00718513801c608ce00718236801c6069e007181fc801c6100a00718258801c60102089a8026c0c74009b00b10026c055c009b00010026c000c009b0dbf0026c012c009b00090026c0034009b02a10026c31bc009b001b0026c073c009b02f10026c1744009b02a50026c0a8c009b03110026c0c7c009b002b0026c1a1c009b0a810026c013400e304610038c118c00e30a270038c119c00e3046d0038c197400e303fb0038c201400e304b10038c02041135004d8001801360642004d818f801360162004d80ab801360002004d86df801360096004d8006801360012004d815180136054a004d818e801360036004d8178801360056004d810a801360ba6004d840c801360b86004d82e880136156a004d82dc801360b6a004d86fe8013602b6004d8038801360802004d819f801360fc6004d83018013607f6004d83e88013619ae004d863480136106e004d8418801360b66004d84e18013601be004d8255801360182004d80268030e0b6e00c3853d8030e0b7600c383288030e0b7e00c3839f8030e034a00c3857c8030e01ce00c3812c817ea00e300090038c0a8400e302990038c314c00e300030038c174400e300b10038c055c00e300010038c36fc00e3004b0038c003400e302a30038c0a9400e3031d0038c006c00e302f10038c00ac00e3021f0038c0c8400e3031f0038c085400e302f70038c174c00e308190038c196400e303110038c056c00e3031b0038c12c400e300710061c16cc018705b70061c16ec018708530061c16fc018706210061c366401870cd70061c31a4018702470061c3b2c018700c30062c0ce4018b08370062c0074018b0c050062c0304018b00810062c34140e5d00c382588030e156a00c382dc8030e0b6a00c382d88030e063e00c382558030e093a00c3805f8030e018200c3806180316019600c58418803160e5e00c586288031610c600c5816980316002a00c5829780316034a00c5857c803160f6e00c58192803160cba00c581808031605b2096e8038c12c400e30dfd0038c16bc00e307e10038c270c00e309d70038c12ac00e3049d0038c20dc00e300bf0038c030400e300c70038c032400e300cb0038c247400e308310038c1cbc00e309090038c03fc00e3002d0038c110400e300110038c194400e307310038c31a400e306430038c1cfc00e3047b0038c1cb41395002b82e9800ae1032002b832c800ae063e002b86ef800ae131e002b82db800ae0b66002b82d7800ae0fc6002b83f0800ae13ae002b8258800ae0956002b805f800ae0182002b848f800ae10620432800dc0a8400370299000dc314c003702a5000dc0a8c00370ab5000dc16e4003705b5000dc0c7c00370e5b000dc28a400370f07000dc174c00370287000dc35ac00370819000dc196400370ddf000dc263c003705b7000dc16cc003705af000dc1f8c003707e1000dc275c003704b1000dc12ac003700bf000dc03040037091f000dc20c401ed) (ReplayFast.packedGroup 3 0x2d8629800b60546002d8295800b60646002d8539800b60a3e002d83b4800b61a92002d834f800b61a22002d86ce831e200230a270008c15fc002302b50008c0ae4002302a10008c31bc002302990008c314c002302a50008c0a8c002303110008c0c840023031f0008c0044005b05790016c3104005b002d0026c14ac009b03230026c29cc009b051f0026c1da4009b0d490026c1a7c009b0d110026c367418f1002d8513800b60afe002d82e8800b60492002d8125800b60852002d81fa800b60952002d8258800b6018a002d8060802fa002302fb0008c0054002304b10008c0314002300110016c0304005b00810016c34141095001582008005604a603f68008c20dc002300c50008c3a3c0023))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5d30026c3664009b03510026c0fec009b08190026c2e9c009b02530026c009c009b04330026c0364009b00db0026c247c009b08090026c20bc009b010707124004606420011818f800460afe0011800880136009a006582e880196005a006581a68019604a603568026c0924009b024b01a5400b60542002d815a800b61882002d82bc800b60532) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x2fb0026c0a94009b000d0026c012c009b00030026c36fc009b03210026c0c7c009b00010026c056c009b01570026c0c6c009b031d0026c02e4009b03230026c00b4009b) (ReplayFast.packedGroup 0 0x9b00090026c0a8c009b07e50026c1884009b))))))
def a20 : List (Nat × Nat) := [(3,0x3c41da0d005782040fe041), (5,0xd004f02480e0060029012008002200e), (8,0x155038a10007e83c41da0d105782400f8078038018009e04d02080f8060020), (10,0x7c03c41a20ac03c018009002c), (13,0x2aa07142000fd07883b81da0d006002c0120078027810407c020), (21,0x155038a0f806603201800ac05402400f004f02080f8060020), (22,0x8003f41f20f1076834418a0c1048013c08a041), (38,0xf1076834418208103f8130082030), (56,0xe283801980ac04801b00c004f02080c0040005), (61,0x65e08884001fa0f907403841800ac03f81b80bc04101f00e0060020), (97,0x5540e284001fa0f907403301900c005602a012007f030013c08203e01800b0040004), (98,0x554088013c09a0300168080022004)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6585bf801961b6e0065863c8344200370009000dc0a8c003707e5000dc188400370011000dc0a9400370003000dc2ad4003705b9000dc003400370007000dc2f840037004d000dc36fc00370001000dc213c00370dfd000dc16d4003705b1000dc270400370d19000dc04cc003700b9000dc02d4003702a1000dc0a6400370c53000dc0c2c00370311000dc0c840037031f000dc056c003700b1000dc0c6c0037031d000dc217c00370d99000dc10fc003705fd000dc178c00370579000dc0a1400370c41000dc28d400370c61000dc16ec0037042b000dc15a4003705b7000dc396c003705b3000dc076c003707e1000dc02b400370061000dc12740037092d000dc03ac0037008d000dc01cc16e10011800480046054a0011800180046156a001182dc80046001a001180038004617c200118150800460532001186298004606160011815180046062200118025800460002001186fe800460b6a001182d8800461382001186df8004606420011818f8004602b6001180ab8004602b2001180588004606360011818e800460ba200118631800460022001b800d80196056e006583718019600ca007f8343801fe017e007f82bc801fe1882007f8571801fe16fe007f83c4801fe01d6007f82b6801fe00e2007f8180801fe045a007f8471801fe05ca007f8065801fe0266007f8710801fe00fe00c181fc80306069e00c1821580306096200c184c880306018200cd806683b6200ff0dfd003fc2ad400ff05b9003fc16d400ff05b1003fc270400ff0e21003fc04cc00ff031f003fc213c00ff065f003fc01fc01d3033d0074c19ec01d303550074c12c401d30bf50074c03341321007f808a801fe01ba007f8311801fe07e2007f81bc801fe13ce007f8424801fe00fe00e9804382bba01bb04b1006ec301401bb001d006ec02040e5d00cb81a18032e082a00cb81f68032e081600cb841b8032e180a00cb82588032e01820990805fc0024017f02a5005fc000c017f0ab5005fc16e4017f000d005fc001c017f0be1005fc0a8c017f0311005fc012c017f0001005fc37f4017f05b5005fc16c4017f09c1005fc36fc017f0157005fc02fc019700c70065c289c019700c9020b4031e109e00c7841b8031e1a320344805fc0024017f02a5005fc000c017f0ab5005fc16e4017f000d005fc001c017f0be1005fc0a8c017f0311005fc012c017f0dbf005fc055c017f00b1005fc031c017f00c9005fc04cc017d00c9818f8032608c200c9823180326144e00c982338032608da00c98238803260cba00c981fd80326100a00c98040823d2018f03450063c0fbc018f04170063c3014018f001d0063c12c4018f00c10063c0204018f0d050397402fe02ae00bf82e9802fe103200bf832c802fe001200bf8150802fe053200bf8629802fe000600bf82e8802fe063a00bf8058802fe000200bf86df802fe009600bf8006802fe062200bf8151802fe054a00bf8003802fe18c600bf8008802fe003600bf815b802fe0dc600bf8032802fe043e00bf8190802fe063e00bf810a802fe05ee00bf855a802fe0b7200bf85f0802fe061600bf82da802fe02b600bf818d802fe017e00c782d98031e0b6e00c782dd8031e130e00c784ba8031e10a600c782df8031e0c4200c784198031e101200c786cc8031e18d200c7806c8031e018e00c9830180326096200c987738032600ea00c9806680326011e00c9868281a02018f09d70063c273c018f04ad0063c2124018f00c10063c2e2c018f08170063c272c018f073f0736402fe156a00bf82dc802fe17c200bf82d7802fe0fc600bf84eb802fe017e00c7800e8031e018a00c780608031e010200c78682823d2017f04b1005fc174c017f0819005fc1964017f0321005fc0c7c017f0215005fc1a1c017f02f7005fc1744017f07e5005fc1104017f0853005fc31a4017f0cd7005fc0324017f00d9005fc0e1c017f04ad005fc2e1c017f006f005fc02fc018f00ff0063c1334018f00c70065c032c01bb00cd006ec242401bb0905006ec1cec01bb03a9006ec190c01bb073f006ec11ec01bb072d04e54036602d200d9813281b0a019304b10064c0304019300810064c3414019308170064c2424019304ad0064c0ea4019301a504e7401960ba20065855a801960b72006585f0801961bfa006582da801960b62006584e08019606420065818f80196109e0065875c8019600ca00c982e980326103200c9832c803261bbe00c984c7803260b6e00c982d9803260fae00c982d7803260fc600c98099803261a3200c984eb80326096200c9803680326018200c9804080326010e00c98682803261dce00c984258032601b604328036c247c00db0c050219401960a4200658571801960d16006582b680196171a006582758019609c206ea8008c000c002305d10008c0024002302a50008c2ad4002305b90008c0034002300070008c2f84002302a10008c0a6400230c530008c0c2c002302a30008c0c440023004b0008c000400230dfd0008c16d4002305b10008c270400230dbf0008c056c002300b10008c0c6c002302b50008c09240023024b0008c3ae40023085f0008c39ec002300710008c2bf400230a4f0008c18840023098f0008c31840023012b0008c3664002305fd0008c16dc00230c410008c16cc002307d70008c1f64002307e30008c38840023082b0008c12a4002304b10008c0334017d000780048001e054a000781518001e001a000780018001e02b6000780038004600220065805e8019615ca006582e8801960b6600658124801960496006582db8019610be098e8008c001c002302b50008c0024002302a50008c0a84002302a30008c00340023004b0008c000c00230dbf0008c0004002301550008c056c002301570008c0564002300b10008c0c6c0023031d0008c004400cb07e50032c188400cb004d0032c174400cb02490032c092c00cb085f0032c366400cb04310032c0fe400cb034f0032c263c00cb0c410032c247c00cb04b10032c16dc00cb07d90032c03041321) (ReplayFast.packedGroup 3 0xd19000cc04cc0033052b000cc0a8400330299000cc314c0033030b000cc0c440033004b000cc0c840033031f000cc056c00330157000cc0564003300b1000cc0c6c0033031d000cc006c00330065000cc174c00330819000cc1964003305e3000cc16ec003305b7000cc16cc003305af000cc01cc00330215000cc0a1c00330ea5000cc272400330019003fc01fc011b09090046c1b1c011b04a30046c01d41065007f8099801fe0102007f8047801fe100a007f8030801fe0e76007f8167801fe03b6007f817382ec200e705d30039c1f9400e704330039c01b400e700db0039c021c1dcd006582958019605420065814c8019618a600658151801960af2006581428019618820065828f801961a92))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x3000cc2ad4003305b9000cc003400330007000cc2f840033004d000cc0a8c003307e5000cc36fc00330001000cc213c00330dfd000cc16d4003305b1000cc27040033) (ReplayFast.packedGroup 0 0x1b81528006e0546001b81fd8006e00ca03f8800cc004400330009000cc0a940033))))
def a21 : List (Nat × Nat) := [(3,0x1e20ed05782040fe041), (8,0x1e20ed06002040fe041), (12,0x1e20ed04081fc09804101780b4022004), (13,0x10007f03f41e20ed0628304120078038018009802c), (50,0x10007f03f41f20f1076838418a0c104801e00e0060), (54,0x2aa04401f00cc06401e009e030016808002200e), (99,0x5a82aa03e015c09003c013c01e004), (100,0x1c507c033015809003c01b009e04101800bc040005), (108,0x3a01c20d00648318152099), (110,0xd804f026810406002d012008002200e)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5d3000ec2064003b0659000ec178c003b05bb000ec16dc003b05b3000ec1adc003b06b9000ec3354003b0c59000ec0c34003b0297000ec2c5c003b07e1000ec10b4003b049d04804006e03ae001b85388017a003305b7000cc16cc00330133000cc0bbc00330aef000cc1cec00330a15000cc3b9c003302eb000cc0b9c003307db000cc1f8c00330e35000cc075c00330be9000cc28e40033091b000cc252c00330501000cc141c0033050d000cc32e400330205000cc1c2403e1001582e98005610320015832c800560bc6001582dd800560b6e001582d9800560b5e00158222800560fca0015809980056063e00158043800561de20015850a800561dce001581e0800560fb6001583f1800561c6a001580d18005604120015868a800561c8a001580eb8005600c6001582d08005614260eba8008c055c002305d30008c2064002306590008c000c0023031f0008c0c8400230dbf0008c0c8c002300b90008c02d4002300090008c14ac002300bd0008c04cc002300070008c00340023004b0008c05540023015b0008c02c40023031b0008c0c74002304610008c118c0023095b0008c289c0023046d0008c11c40023046f0008c0394002300e30008c25fc0023065d0008c1884002305b70008c00a400230e270008c3664002305b30008c0114002301450008c021c00230d870008c16bc00230aef0008c377c002302530008c085400230ea50008c27240023079d0008c1c64002303050008c12f4002306270008c160c0023068d0008c1bb4002307c70008c182c002303190008c140c002300a30008c21c415fd000780068001e0012000780258001e00060007855a8001e0b72000786df8001e0642000780ad8001e02ae000780ac8001e06360007818e8001e0622000781518001e054a000780038004617c20011800880056002a001985138006600e2001980328006601920416800ac000c002b031f000ac0c84002b0dbf000ac0044002b0323000ac02d4002b0009000ac0a94002b0ab5000ac16e4002b000d000ac001c002b0be1000ac0a84002b0299000ac314c002b030b000ac0a8c002b004b000ac0004002b015b000ac055c002b0159000ac0c6c002b031d000ac0054003307d7000cc1814003305b7000cc16bc003307e3000cc16ec003309d7000cc16fc00330837000cc188400330019000dc174c00370423000dc105c00370819000dc317c0037065f000dc037c003700c5000dc04540037086f000dc196c0037082f000dc041c003700f1008240066156a001982dc800660c0a001982d78006613ae00198152800660fc6001983eb800660b6e001985f08006605420019814c8006618a6001981518006606220019819080066063e0019814280066005a0019851a8006600ca001982b4800661c820019820a800661cb60019874782eea002b0003000ac0c7c002b0321000ac36fc002b0011000ac0c8c002b0009000ac0a94002b0ab5000ac16e4002b000d000ac001c002b0be1000ac0a84002b0299000ac314c002b004b000ac0004002b0dfd000ac16d4002b05b1000ac2704002b084f000ac056c002b0157000ac0564002b00b1000ac0c6c002b031d000ac04cc002b0d19000ac0064002b065f000ac037c002b001b000ac0454002b001d000ac1f8c002b05b3000ac16dc002b05bb000ac16fc002b0621000ac0054009b02850026c3104009b00650026c181c009b0afd0026c17f4009b085b0026c3184009b00b70500400560012001581508005600060015800c800560cbe0015815280056003a001583f1800560b66001582db800560b76001582df800560c42001582f580056156a001582dc800560b6a00158301800561b7e0015800d80056022a0015818f8005606420015806f800560afe0015800080056109e001586fe800560b62001584e080056001a0015868c80056002200158191800560a56001580038005617c2001580ad8005602ae00158058800560636001582e980056002a004d81fb801361b32004d8203801361032004d862f80136042a004d832c8013610de004d8752801360156004d84fe82722003b0003000ec36fc003b0019000ec006c003b0115000ec0c7c003b0321000ec037c003b057f000ec197c003b0001000ec213c003b0dfd000ec2ad4003b05b9000ec16d4003b05b1000ec2704003b000d000ec3464003b0133000ec0044003b0323000ec02e4003b0009000ec0a94003b0007000ec2f84003b02a1000ec0a64003b0c53000ec0c2c003b0311000ec012c003b015b000ec055c003b0159000ec02c4003b031b000ec0c74003b0c05000ec0074009b00dd0026c2d7c009b00810026c021c009b01070026c129c009b06430026c1b1c009b073b0026c11ec009b04770026c01d4009b00690026c11f4009b08730026c29ac009b08470026c0c1c009b01230026c2274009b06170026c013400e70d990039c10ec00e70ec101c9401360542004d814c8013618a6004d818580136050a004d86208013600ca0952800dc000c0037031f000dc0c8400370019000dc037c0037065f000dc36fc00370001000dc213c00370dfd000dc2ad4003705b9000dc16d4003705b1000dc27040037000d000dc346400370133000dc004400370323000dc02d400370009000dc0a9400370007000dc2f84003702a1000dc0a6400370c53000dc0c2c00370311000dc056c00370157000dc0564003700b1000dc0c6c0037031d000dc275c003705af000dc180c003705b3000dc16dc003705bb000dc16fc0037001b0026c364c009b02850026c3104009b002d0026c28d4009b00650026c181c009b05690026c2bf4009b062f0026c2fd4009b0e5b0026c01d4009b008f0026c076c1849001b82df8006e0266001b840c8006e1066001b87738006e10de001b80788006e00ea001b80478006e021a001b80828006e01f606c6800cc004400330009000cc0a8c0033000d000cc000c00330321000cc056c00330157000cc05640033031b000cc0c740033001b000cc0064009b03510026c0194069d) (ReplayFast.packedGroup 0 0x3b))
def a22 : List (Nat × Nat) := [(3,0xf107682040fe041), (8,0x7c03c418208103f810405e005), (10,0x5540e284441f00f107083301820bc03f81e00c805e027813008203e01e00e006002f010004401c004), (12,0x76a3579970aa812e08003f41e20ec06081fc0e4064027810407c030017804401c004), (13,0x2000fd07883b01c80e106803041760ad), (14,0x4a02000f807883b01c80e106803301920c105d82c00f004c02080c005e02d)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1943 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1943 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1943 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1943 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1943 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1943 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1943 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1943 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1943 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1943 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1943 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1943 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1943 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1943 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1943 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1943 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1943 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1943 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1943 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1943 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1943 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1943 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1943 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1943 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1943 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1943 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1943 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1943 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1943 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1943 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1943 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1943 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1943 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1943 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1943 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1943 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1943 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1943 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1943 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1943 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1943 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1943 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1943 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1943 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1943 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1943 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1943 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1943 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1943 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1943 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1943 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1943 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1943 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1943 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1943 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1943 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1943 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1943 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1943 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1943 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1943 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1943 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1943 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1943 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1943 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1943 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1943 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1943 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1943 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1943 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1943 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1943 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1943 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1943 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1943 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1943 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1943 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1943 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1943 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1943 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1943 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1943 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1943 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1943 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1943 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1943 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1943 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1943 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1943 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1943 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1943 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1943 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1943 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1943 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1943 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1943 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1943 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1943 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1943 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1943 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1943 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1943 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1943 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1943 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1943 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1943 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1943 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1943 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1943 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1943 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1943 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1943 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1943 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1943 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1943 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1943 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1943 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1943 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1943 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1943 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1943 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1943 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1943 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1943 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1943 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1943 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1943 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1943 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1943 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1943 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1943 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1943 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1943 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1943 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1943 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1943 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1943 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<1943 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<1943 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<1943 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<1943 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<1943 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 64, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<1943 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg143 : ∀ i : Fin 64, outRef (9152+i.val)%2≠0 → outRef (9152+i.val)/2<1943 ∧ newAt (outRef (9152+i.val)/2)=(9152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg144 : ∀ i : Fin 64, outRef (9216+i.val)%2≠0 → outRef (9216+i.val)/2<1943 ∧ newAt (outRef (9216+i.val)/2)=(9216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg145 : ∀ i : Fin 64, outRef (9280+i.val)%2≠0 → outRef (9280+i.val)/2<1943 ∧ newAt (outRef (9280+i.val)/2)=(9280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg146 : ∀ i : Fin 64, outRef (9344+i.val)%2≠0 → outRef (9344+i.val)/2<1943 ∧ newAt (outRef (9344+i.val)/2)=(9344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg147 : ∀ i : Fin 64, outRef (9408+i.val)%2≠0 → outRef (9408+i.val)/2<1943 ∧ newAt (outRef (9408+i.val)/2)=(9408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg148 : ∀ i : Fin 64, outRef (9472+i.val)%2≠0 → outRef (9472+i.val)/2<1943 ∧ newAt (outRef (9472+i.val)/2)=(9472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg149 : ∀ i : Fin 64, outRef (9536+i.val)%2≠0 → outRef (9536+i.val)/2<1943 ∧ newAt (outRef (9536+i.val)/2)=(9536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg150 : ∀ i : Fin 64, outRef (9600+i.val)%2≠0 → outRef (9600+i.val)/2<1943 ∧ newAt (outRef (9600+i.val)/2)=(9600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg151 : ∀ i : Fin 64, outRef (9664+i.val)%2≠0 → outRef (9664+i.val)/2<1943 ∧ newAt (outRef (9664+i.val)/2)=(9664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg152 : ∀ i : Fin 64, outRef (9728+i.val)%2≠0 → outRef (9728+i.val)/2<1943 ∧ newAt (outRef (9728+i.val)/2)=(9728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg153 : ∀ i : Fin 64, outRef (9792+i.val)%2≠0 → outRef (9792+i.val)/2<1943 ∧ newAt (outRef (9792+i.val)/2)=(9792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg154 : ∀ i : Fin 64, outRef (9856+i.val)%2≠0 → outRef (9856+i.val)/2<1943 ∧ newAt (outRef (9856+i.val)/2)=(9856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg155 : ∀ i : Fin 64, outRef (9920+i.val)%2≠0 → outRef (9920+i.val)/2<1943 ∧ newAt (outRef (9920+i.val)/2)=(9920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg156 : ∀ i : Fin 64, outRef (9984+i.val)%2≠0 → outRef (9984+i.val)/2<1943 ∧ newAt (outRef (9984+i.val)/2)=(9984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg157 : ∀ i : Fin 64, outRef (10048+i.val)%2≠0 → outRef (10048+i.val)/2<1943 ∧ newAt (outRef (10048+i.val)/2)=(10048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg158 : ∀ i : Fin 64, outRef (10112+i.val)%2≠0 → outRef (10112+i.val)/2<1943 ∧ newAt (outRef (10112+i.val)/2)=(10112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg159 : ∀ i : Fin 64, outRef (10176+i.val)%2≠0 → outRef (10176+i.val)/2<1943 ∧ newAt (outRef (10176+i.val)/2)=(10176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg160 : ∀ i : Fin 64, outRef (10240+i.val)%2≠0 → outRef (10240+i.val)/2<1943 ∧ newAt (outRef (10240+i.val)/2)=(10240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg161 : ∀ i : Fin 64, outRef (10304+i.val)%2≠0 → outRef (10304+i.val)/2<1943 ∧ newAt (outRef (10304+i.val)/2)=(10304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg162 : ∀ i : Fin 64, outRef (10368+i.val)%2≠0 → outRef (10368+i.val)/2<1943 ∧ newAt (outRef (10368+i.val)/2)=(10368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg163 : ∀ i : Fin 64, outRef (10432+i.val)%2≠0 → outRef (10432+i.val)/2<1943 ∧ newAt (outRef (10432+i.val)/2)=(10432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg164 : ∀ i : Fin 64, outRef (10496+i.val)%2≠0 → outRef (10496+i.val)/2<1943 ∧ newAt (outRef (10496+i.val)/2)=(10496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg165 : ∀ i : Fin 62, outRef (10560+i.val)%2≠0 → outRef (10560+i.val)/2<1943 ∧ newAt (outRef (10560+i.val)/2)=(10560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<10622) : outRef i%2≠0 → outRef i/2<1943 ∧ newAt (outRef i/2)=i := by
  by_cases he0_83 : i<5312
  · by_cases he0_41 : i<2624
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
          · by_cases he35_38 : i<2432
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
    · by_cases he41_62 : i<3968
      · by_cases he41_51 : i<3264
        · by_cases he41_46 : i<2944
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
        · by_cases he51_56 : i<3584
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
          · by_cases he56_59 : i<3776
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
      · by_cases he62_72 : i<4608
        · by_cases he62_67 : i<4288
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
              · by_cases he65_66 : i<4224
                · have h := routePg65 ⟨i-4160,by omega⟩
                  rw [show 4160+(i-4160)=i by omega] at h
                  exact h
                · have h := routePg66 ⟨i-4224,by omega⟩
                  rw [show 4224+(i-4224)=i by omega] at h
                  exact h
          · by_cases he67_69 : i<4416
            · by_cases he67_68 : i<4352
              · have h := routePg67 ⟨i-4288,by omega⟩
                rw [show 4288+(i-4288)=i by omega] at h
                exact h
              · have h := routePg68 ⟨i-4352,by omega⟩
                rw [show 4352+(i-4352)=i by omega] at h
                exact h
            · by_cases he69_70 : i<4480
              · have h := routePg69 ⟨i-4416,by omega⟩
                rw [show 4416+(i-4416)=i by omega] at h
                exact h
              · by_cases he70_71 : i<4544
                · have h := routePg70 ⟨i-4480,by omega⟩
                  rw [show 4480+(i-4480)=i by omega] at h
                  exact h
                · have h := routePg71 ⟨i-4544,by omega⟩
                  rw [show 4544+(i-4544)=i by omega] at h
                  exact h
        · by_cases he72_77 : i<4928
          · by_cases he72_74 : i<4736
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
  · by_cases he83_124 : i<7936
    · by_cases he83_103 : i<6592
      · by_cases he83_93 : i<5952
        · by_cases he83_88 : i<5632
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
        · by_cases he93_98 : i<6272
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
              · by_cases he96_97 : i<6208
                · have h := routePg96 ⟨i-6144,by omega⟩
                  rw [show 6144+(i-6144)=i by omega] at h
                  exact h
                · have h := routePg97 ⟨i-6208,by omega⟩
                  rw [show 6208+(i-6208)=i by omega] at h
                  exact h
          · by_cases he98_100 : i<6400
            · by_cases he98_99 : i<6336
              · have h := routePg98 ⟨i-6272,by omega⟩
                rw [show 6272+(i-6272)=i by omega] at h
                exact h
              · have h := routePg99 ⟨i-6336,by omega⟩
                rw [show 6336+(i-6336)=i by omega] at h
                exact h
            · by_cases he100_101 : i<6464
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
      · by_cases he103_113 : i<7232
        · by_cases he103_108 : i<6912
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
              · by_cases he106_107 : i<6848
                · have h := routePg106 ⟨i-6784,by omega⟩
                  rw [show 6784+(i-6784)=i by omega] at h
                  exact h
                · have h := routePg107 ⟨i-6848,by omega⟩
                  rw [show 6848+(i-6848)=i by omega] at h
                  exact h
          · by_cases he108_110 : i<7040
            · by_cases he108_109 : i<6976
              · have h := routePg108 ⟨i-6912,by omega⟩
                rw [show 6912+(i-6912)=i by omega] at h
                exact h
              · have h := routePg109 ⟨i-6976,by omega⟩
                rw [show 6976+(i-6976)=i by omega] at h
                exact h
            · by_cases he110_111 : i<7104
              · have h := routePg110 ⟨i-7040,by omega⟩
                rw [show 7040+(i-7040)=i by omega] at h
                exact h
              · by_cases he111_112 : i<7168
                · have h := routePg111 ⟨i-7104,by omega⟩
                  rw [show 7104+(i-7104)=i by omega] at h
                  exact h
                · have h := routePg112 ⟨i-7168,by omega⟩
                  rw [show 7168+(i-7168)=i by omega] at h
                  exact h
        · by_cases he113_118 : i<7552
          · by_cases he113_115 : i<7360
            · by_cases he113_114 : i<7296
              · have h := routePg113 ⟨i-7232,by omega⟩
                rw [show 7232+(i-7232)=i by omega] at h
                exact h
              · have h := routePg114 ⟨i-7296,by omega⟩
                rw [show 7296+(i-7296)=i by omega] at h
                exact h
            · by_cases he115_116 : i<7424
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
          · by_cases he118_121 : i<7744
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
    · by_cases he124_145 : i<9280
      · by_cases he124_134 : i<8576
        · by_cases he124_129 : i<8256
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
              · by_cases he127_128 : i<8192
                · have h := routePg127 ⟨i-8128,by omega⟩
                  rw [show 8128+(i-8128)=i by omega] at h
                  exact h
                · have h := routePg128 ⟨i-8192,by omega⟩
                  rw [show 8192+(i-8192)=i by omega] at h
                  exact h
          · by_cases he129_131 : i<8384
            · by_cases he129_130 : i<8320
              · have h := routePg129 ⟨i-8256,by omega⟩
                rw [show 8256+(i-8256)=i by omega] at h
                exact h
              · have h := routePg130 ⟨i-8320,by omega⟩
                rw [show 8320+(i-8320)=i by omega] at h
                exact h
            · by_cases he131_132 : i<8448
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
        · by_cases he134_139 : i<8896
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
          · by_cases he139_142 : i<9088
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
      · by_cases he145_155 : i<9920
        · by_cases he145_150 : i<9600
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
        · by_cases he155_160 : i<10240
          · by_cases he155_157 : i<10048
            · by_cases he155_156 : i<9984
              · have h := routePg155 ⟨i-9920,by omega⟩
                rw [show 9920+(i-9920)=i by omega] at h
                exact h
              · have h := routePg156 ⟨i-9984,by omega⟩
                rw [show 9984+(i-9984)=i by omega] at h
                exact h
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
          · by_cases he160_163 : i<10432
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
            · by_cases he163_164 : i<10496
              · have h := routePg163 ⟨i-10432,by omega⟩
                rw [show 10432+(i-10432)=i by omega] at h
                exact h
              · by_cases he164_165 : i<10560
                · have h := routePg164 ⟨i-10496,by omega⟩
                  rw [show 10496+(i-10496)=i by omega] at h
                  exact h
                · have h := routePg165 ⟨i-10560,by omega⟩
                  rw [show 10560+(i-10560)=i by omega] at h
                  exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<10622 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<10622 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<10622 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<10622 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<10622 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<10622 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<10622 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<10622 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<10622 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<10622 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<10622 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<10622 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<10622 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<10622 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<10622 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<10622 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<10622 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<10622 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<10622 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<10622 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<10622 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<10622 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<10622 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<10622 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<10622 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<10622 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<10622 → wantedMask (newAt (1664+i.val))=get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val)<10622 → wantedMask (newAt (1728+i.val))=get4 s23 (1728+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val)<10622 → wantedMask (newAt (1792+i.val))=get4 s23 (1792+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val)<10622 → wantedMask (newAt (1856+i.val))=get4 s23 (1856+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 23, newAt (1920+i.val)<10622 → wantedMask (newAt (1920+i.val))=get4 s23 (1920+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1943) : newAt i<10622 → wantedMask (newAt i)=get4 s23 i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
