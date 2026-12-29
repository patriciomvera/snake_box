import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
  let v : Nat := (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then 0x7029c30384ce213848e1a387da7069adc07226488769a088b6b11b4ea861a21aa4aa8caa0aa78a9aaa59a932a29331531c32fc9f2292519c29052764a293964c4c3b84c3d30c089d1980894222463046d32d03a432c4a3e084c30011602f807b037511c845e11741410da836407801da else 0x882e0fd928a0f98dca0767f35fcb8ea62108389f0381f1ef77bd5ef4657d96c65b5972aa8aaa15f457d3aa816b75ae56c65ae16c55b26a9f6ed6ac0aaa54c46df94bf5305b7973e13e54f653e2aafd2d24b452e069e92d94b61a7572f92dc4b6da777376a9e6ea1baa7066abe3d1db67) else (if page < 3 then 0x4b891aa4508f4e3890ccd29449c4179c4830f0c32a08d019ba7029fda10e842a13a8519f567de9f527dd9f8674c9c269559c6a717a56269aa48e578a52694c91c6919a4569107d828dc921d7f35fc23965b7264d97ce18f9ade6bb84466b8843e6b5985a6237f9a61b7f9261788324a0 else (if page < 4 then 0x1a186851a0c6821a0067c19dc67619d067319c467019b4669198464e193464a1924646190863e18e861e187461c186c61a1864618185c616184c612184460a17e45f217c1da4765dd7d75e5d5c7561d447451d0373edcf17395ccd7285c59710dc377091c116fc5bbc576d4cc4f9d323 else 0x2c5cb162c48b112c40b0e2b74adc2b6cada2b60ad62b44acf2b2caca2b24ac82b0cac02afcabd2aecab92abca992a60a962a54a932a246e81b9c6e61b906e31b806df1b786d91b606d71b586d51b346cc1b2c6ca1b1c6c41b086c01afc6be1af46951a506921a446901a386891a20687))) else (if page < 8 then (if page < 6 then 0x737dcc072f1c3170b0a4e6fa09377025be66f84124382166f270d14126dd13344bc18244b509b42489b305908e823648d80df436b0d8c21707cc1ef07701d804e839308241e2058013eac4ab0fac2eb013ab8e8b3948e4f3918e402cd8b332cc8b2f2cb0b2a2c98b232c78b1d2c6cb18 else (if page < 7 then 0x6979d6c75da81c9ea5666767dd92ac26b08ac02affabfaafcabeeafaabe6af8abdeaf6abd0040618cc85879df72275cc7151ad1622af9576a796a0997f25fb92c24b1a07e6f29eb244f9a123837d265f17d225ef8dd1f237bfdef36fb1bee7315d547529d48751d31f4c85cf973d51a6 else 0x5c90562a5f58b072a2b05687124f2cf61e445e01ea00e424d36bcfc406be43a52d88671b508665a81ca94b94009283d58142bcde731898794e6eb0200196b5013a99522ed08b00488d223440260060016265d44e4e2d245724dbca7015b452cf1cd3736dc2a6f7dbde6aedd3d73d006d)) else (if page < 9 then 0x408c3b40e5a1b54da41a4487942a1ae46b86ab055f001502840c9026439842f5c51873560d57855e83d00fc496b093e221a26e89d7bae02d97a66ae88ce2350d527fea2268680b4dc1592f2010805622a86ca1ce769e02b8558fef71456975eaeb0c5b116bb694981c45dc16152d679b else (if page < 10 then 0x20cdca26f0dbd16d81b5b706116110a97d527a09df61d41f50b85bce4e31246513da5f6d19abc7249c2b474dc250ef4ed931b5bc26fedbcd677d0f80eb515f453514e0b357df438c1545c191834488ca725c185e0e010a205ca9c380e9fd887a8fd306acdce1e6171d293170f559170c else 0x711569aa0d9d39052215c290d54b9309166729d1005582b06437893b407ca075f509db736427f26e181840dd19f0bbc6eb72442f121967007ce9bd0551dcaf7f2643b9cd644046d4a3824e27f27ca21c27362b0a5a082f202a43f972980a86ef66ad437516324e9d4dac3586220c87f5)))) else (if page < 16 then (if page < 13 then (if page < 12 then 0x1e512ec26e4dc54a3107b2304d9e20211364a3c7b443bc3845ad13bc80826857ce243f7f5a6f305f5bda8105d8f9a4c6e219406202a7ce438e31a5c5131d2b4384ecc22b12950174f741bfc3e528e42685ec05163be058e069c1a625f12bb057110c4f296c7a71db5c9145f39268d86a else 0xa121cc94ed034605c4202785d3ba66c2084a59ca39cf6483838cdbf65483fc3d406a8408a5686f3289960905416dd02483950eb82b79bc12ce08a74240e2576c9574753d2ad2400fc310663639d214ba26920f4854c43f8761cae52d1cac3e69c4436d48394ef5455456041105e13ab) else (if page < 14 then 0x1f1a147841996745726b06d6a1574f7e1087f7e64e206d2915ad93a275cdd228e65d239528eaf71d927a801104d08b1297999c8117f64ff2a005ea47480eb72cb8ac1786de1c817df78235ddaa8e3469846952d49abd2dd450ca1725b9c5c205d5b16b695ae57019693e40785923235f else (if page < 15 then 0x217549d8116703810a6545205c808da448413a86dc371246f5f69164a07682586d243d51e068409f99ab56c88155ec5d3874a1d6a160e1ff570ab0317a85ef51c902b03c825b109cec45a401e64b24edc51cd2c43b941f2550896c31741fd12d9e9012e52a42200e0c261cacc278c83b else 0x7b3e714a81239a71f5ead95129d440ed039a75aa06907a47a6c980349d3e61a9c19d4695ee96ca64e749808697ba764c9d476566d3e88f651c1a48d57cab103d9a9d23f5cff09b75e9d8771f376f1e70a18f060918410f27a666f637c879742692f95bcd70a570dcab4d012ef079267a))) else (if page < 19 then (if page < 17 then 0x5c798091228a4214d9719726c7fb4a511f5375c85a6f5879943706ea32359a47f09e9c7d627d979f9f2966a03f766c19b166b169f444567b3cee6e7889dce8477cdf50fa03a2381c2043818f4d3c6d557002987806d079a02c46e972c5cb21e9ea08749a02c9ba48a5a1ee42790488a4 else (if page < 18 then 0x81fc9a295187d381020495fbc6990b6414f40e90360fd500d1e1c6553ebcdc33e586d278b27ef6c606539098de4150e9205c8d9779f48f68361815661315bc3610eb41e28cae4ae82d6371cf891f54b3b071a1075b448f075386f32461ce34fa443187bc9ee245c91e322844436e4dbd else 0x36392a33761453518dd8c36c94683bdd4d136a55115a31d24415951953553914a7d28849c57bd5715517653d14c536916927e81797ff41ff8e487f29c420225fe11684a3525037bc97922c8ddb3d4c0571eacdb403400c01fc4883911e57966888761dfa41a7a7845b05dc9de6651e2d)) else (if page < 20 then 0x500d9b378dffe5fa034179c566c5a047a408b4fb861943360e141e70cd022b66f8db643de01636a904c5b20dd63634f015681d2531f15184e90a812a00dbc0448df4324d3ac06dc5e925d09a143c529359a8c9f5184c663ddd7015145d8d3190e223630d8b3c9cc8f324149c3771669 else (if page < 21 then 0x5f087160b783351e387ac1bb91b00ced45a0ce145920c194e1e888421e8478f37091b81e8ce031c4c33a00048183ed844911209f91eb4fc12a0a61c7ab88060d003430ce48270cdc127905e64822050bb1e7c7aa1de48ab383845a1ea406b0f8c7d804fd17637a58667585a308db43e2 else 0x2b131c50715)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then 0xabeaafaabeaafaabeaafaabeaafa36caafaabea6d1abea402abeaafa189aafaabeaafaabeaafaabeaafaabeaafaabeaafa2126afa3d4eafaabe86cd908a3c149c468e1ab4000664d019510d7ad18b0875182c5e71b6926b372c81e29bc62a1c3a6cd51046291e5c69d1e6070c29c0a6e else 0x1e2aafaabe8da3abeaafaabeaafaabeaafaabeaafaabe85f418a1583abe870fabea52babeaafa31e5281abeaafa189eafa5219665abeaafaabe8f9c0842afa8212afa1c42afaabeaafa085d3b52272afaabe8dadabe9390abeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafa) else (if page < 3 then 0xabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabea42586faafaabeaafaabeaafa368aafaabeaafaabeaafaabeaafaabeaafaabe939207c2afaabe89cb86b6afaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafa8f0eafaabe8ddb else (if page < 4 then 0xabe868cabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafa900eafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafa else 0xabeaafaabeaafaabeaafaabe8711abeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafa37feafa64e6afa18aeafaabeaafaabeaafaabeaafaabeaafa))) else (if page < 8 then (if page < 6 then 0xabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafa else (if page < 7 then 0xabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafa else 0xabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafa)) else (if page < 9 then 0xabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafa else (if page < 10 then 0xabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafa else 0xabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafa)))) else (if page < 16 then (if page < 13 then (if page < 12 then 0xabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafa else 0xabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafa) else (if page < 14 then 0xabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafa else (if page < 15 then 0xabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafa else 0xabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafa))) else (if page < 19 then (if page < 17 then 0xabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafa else (if page < 18 then 0xabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafa else 0xabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafa)) else (if page < 20 then 0xabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafa else (if page < 21 then 0xabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafaabeaafa else 0xabeaafaabeaafa)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then (0x3f81840be057fe06102f816fe817409a01dfa06102e80770817409a01dc205d02a8077081740b601df206102c8127081640aa049f206102c815f881840a2011c20510248047881840a2049e20510268047881840a204de2061028813e9610dce057024811e8213ba084de8212fa084b682129a0847e8211da08446ec0f603b00ddd81ec07602bbb01d80ac0373603b00f8070037019009802d6e07701b805edc0ee037013db80dc04e0178203101680a6080c405e0298203101780b7580ec05e02bec05e02b005eb01d80b4057d80bc05a02bce037013801f380dc05e027dc05e027003ee029013801f701780a404f7403a015006db01d8074037d807403600bec03e01d00dd701b807c02fb807c02e007a201100780268804401e00d8803c01a009bc02200f003de011007802e680b403a00d9a01d0088036d00e804401bd008803400b3403a00d005f402200d005c9014802400f48044012007,0xad20aa40a760a480a1a09ec09be099009620934090608d808aa087c084e082007f207dc07ae07980782076c07560740072a071406fe06cf06a00671060d05de05af05800552052404f604c8049b046d0440041203e403b7038a035d032f030102d402a70279024c021e01f001c40197016a013c010e00e100b50087005b002d0000) else (0xa104f826c11fb60bb04d822f6c17609f04ddd827c13608bd9050826412b4209904a8226dc13e097043db826412e087b704f826412f9e0af04f823f3c15e08f045e682b411a085c90548264113920a9044821724132089042d48264112085810388184083020790388106040fa071020c081f40f2041bf8506fa141f606b02d80eff81ec0b603bbc8507b819c0ae037fe07702b80dff81dc0ce037f207702b80dfc81dc0ce037fe07903b80dee2141e206d0348146de151b78517f81c40de02ffe071037813f881bc0ce02fe206f03580bf881bc0d604ffe07103781afe81c40da02de206d03280b7881b40d602db48547c81a4092029e206902480a7c81c40d2029f20710348127c81a40ca029e206903280a7881a40ca049f20710348197c81a40ce029e206903380a7881a40ce049f2071034819ec2141c205d02c81470817c0ba051c205f02e8166be151fe06102f807ff81840be04f,0xabc0a8d0a5e0a2f0a0009d109a209730944091508e608b708880859082a07fb07cc079d076e073f071006fa06e406b6068806720644061605e805ba058c055e0548051a050404ee04c0049204640436040803da03ac037e0350033a030c02de02b002820254022601f801ca019c016e0140011200fc00ce00a00072005c002e0000)) else (if page < 3 then (0xa9014d3809e9404b3e01f9d00ecd806e5c02f2a0158f007c680362c0171200987003c28016020fd07a8376020fd07d83b7fc1f60db05dfe83ec1b60bbfd07d83ac177fe0fd07d82effc1ee0d705bff83dc1ce0b7f907b835c16ff20f707382dffc1f20f705bff83bc19e0affd076833415bfa0ed0728337f41e20ed056fe83b41d60adfd07683ac19bf20e906482a7e41d20e5064ff837c19e09ffd06e835419bfa0dd06d8337e41b20c904cfc83641aa0c9f1068833c193a20cf0668327941920c5042f283341920c5fa05f02f01760b2055026bec17609b01ddd82ac13603bf605f02e016e0b2053025bdc16e0a701bd882bc15a0a9ed05882b414b620ad0528237b41620ad055f582ec15e0abbb05782ac117d60bb05682aeec15a0ab045dd82bc15a0abb105782a414fce0b7057829edc15e0a7043f382dc1520a7b7054829c10f6e0af054829f7c13e09b047ef828413e09b,0xaa40a8f0a7a0a650a500a3b0a260a1109fc09e709d209bd09a80993097e094e091e08ef08c0089108620833080407d507a607770748071906ea06bb068c065d062e05ff05d005a105720543051404e504b604870458040203d303a4034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (if page < 4 then (0x2b01200730160043c015809003800b0021c00ac0480180058010ce056024009c02c0086402b01200480160042b815809001700b0021f80a804801f0050010f805402400f00280087802a012007001400438015009003000a0021980a80480130050010c805402400900280085702a012002e0140042b015009001600a0021e0090038008c021f809e04801f003c010f804f02400f001e00878027812007000f00438013c09003000780219009e048012003c010ae04f024005c01e00856027812002c00f00427812002300f0043f813009003f0060021f809804801f0030010f804c02400f00180084c02400e601800878026012007000c00438013009003000600219c0980480138030010cc04c024009801800864026012004800c0042b813009001700600215809804800b0030010a804c02400500180084f026012001e00c0043c012007000980427812001e009804260120018009804202081fd03efd81efe40f3ee077f503af881c7bc0dfda06deb035f481a79c0cfca065e1030ef817f740bbb605bd902ceb815f540aba2051b1018d780beb405b5602b,0xcd20c960c4d0c040bbb0b720b290ae00a970a4e0a0509bc0973092a08e108a5085c081307ca0781073806ef06a6066a062105d8058f0553050a04c10478042f03e6039d0354030b02c20286024a020e01f801e301ce01b901a4018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000) else (0x3f019809803e0130031f00cc04c01e0098018fe06402600fc04800c7e032013007c0240063e019009803c0120031c00c804c0180090018fe05702600fc02e00c7e02b813007c0170063e015c09803c00b80315c09803980b8031c00ae04c018005c018cc057026009802e00c7f02b013007e0160063e015809803c00b0031c00ac04c0180058018ce056026009c02c00c6602b013004c01600632015809802400b00315c0ac04c00b8058018fe05402600fc02800c7e02a013007c0140063e015009803c00a0031e00a804c01c0050018e005402600c002800c5702a013002e0140063f013c09803e0078031f009e04c01e003c018f004f02600e001e00c70027813006000f00633013c09802600780315809e04c00b003c018fe07e02400fc07c0087f03e012007e03c0043f01f009003e01e0021f809003e01cc021f009003c01cc021f80f004801f00e0010f807802400f00700087802400e60700087f038012007e0300043f01c009003e0180021f00e004801e00c0010e004801cc0c0010f007002400e00600087e033812007c0270043e019c09003c0138021e00ce04801c009c010e006702400c004e0087c03301200780260043801980900300130021fc0c804801f8090010f806402400f00480086402400e60480087803201200700240043801900900300120021f80ae04801f005c010f805702400f002e0087802b812007001700438015c09003000b80219c0ae048013805c010c8057024009002e0087f02b012007e0160043f015809003e00b0021f00ac04801e0058010,0x11f211a91160111710ce1085103c0ff30faa0f610f250edc0e930e4a0e010db80d6f0d260cdd0c940c4b0c020bb90b700b270ade0a950a4c0a0309ba0971092808df0896084d081107d5078c0743070706be0675062c05f005a7055e051504cc0483043a03f103a8035f032302da0291024801ff01b6016d012400db009200490000)))) else (if page < 8 then (if page < 6 then (0x1dc0d2067d6065ce065f605f02ddf02e816ec815c02fd40ba055e6013b6057b6055ae055a203100a804c02401140090407a01d8203901bf500af5012ca015ca02d012e5014809690128016d0148096b011ce023aa01d00af402a005d804ee013a804eb007802eb006802fc01a00b8e017003ce00f003dc01e007b802400fe009003ca009002cc0173003d801e6005b002f6a3abf40396f16381ec2357ff03c013c07e038007bc019009e038012003dfc0ac04f01f805801eac04f01cc05801eae056027805c02c00f7f02a013c07e014007bf81f809803f01f0031fc0f804c01f80f0018fc07c02600f807800c7c02600f007300c7e03c013007c0380063c01300730380063e01c009803c0180031e00e004c01c00c0018fc06702600f804e00c7c033813007802700638019c0980300138031fc0cc04c01f8098018,0x9dd09bc09a80994097309520931091008fc08e808d408c0086908480827081307ff07ec07cb07aa078a076a075707440723070406f206e006ce06ae068e0670064f062f061005f105d305b305a1058f057e056c055b0543052b051304fb04b20469042003e4039b0352030902c00277023b01f201b6016d012400db009200490000) else (if page < 7 then (0x1a20cba0c802476907e03e00f8078ed60f803c710175c405b71006ddac1fc07eed60fc03e714376f0236deb0344eae343e8832fe8632ee5e31be5c31ae362fde342fcdfa2e9df82e8da62bfd54043021000c004bf02000fe07a03b013c07d3a03d00f807803b015006bb817c0b0057829811d9c09e048023c1140868f013c07c02000f806802d1e02c815c07c02000f806ae008003881a00c204f01800be5c06e01f00c005e02a0135c82dc0f002800c5c010007103601a00a0030fd07a8397f41f20f5ed0728297a41ca0a5db065826f741b609bfd05e82eef41760adf905c82dee416e099b905b82a7d412b5a0a5042f282a414b520a5042d682a414baa09904acc825410b2a08d042ca822410bd40ca055f207502af903a8197e81e40ebec0e7dc0e7d40e7ac09602bde06b015fb03781af781b40d7a40ce027,0x9d509a30964093f0929091308fd08d808b3089b0883086b0853083b0823080b07f307db07c307ab0793077b073c06e5068e064505fc05a5054e04ea04930457040003de03bc039a037803560334031202f002ce02ac028a027502530231020f01ed01cb01a90187016501440123010200e100cd00b900a500840063004200210000) else (0xbc02000fa07903b01a00712e01f00dc06002f01500a401db60d5e0d606a71008203fe806ed03501980c9c08d63c406281165c06e01f00dc06002f01500a6d30260031dc0be05782a814c08ee204d80be057020809a5c03e01b80c005e02a007001eaa002800c004e2013c08203001000440180088e01840aa03b00f8076800c0038810407c03c01c0082aa0214014006fd06a82f01700b20520267ab1c0c0e206f03200bee008003881b80d604d01800478012006a03301900c0010b802000e20680328134060011bf02000fe07a038819c07c037eac70303501980c92c038819407803001680aa700b8044012008003c0140060024d80de06701f00e006e03200b5c010007503881b80ca0309701b807c030017808e8207902a80f007003201200778813608f015c070026010007c0357e04001fc0e606e01f4b00e206501d80bc05bbb0d5f30058022009004001a00a0030012f008003e81e40be05701bc3009802c0080034014004fe07c03dc1cc0d6e406a03301900b405602a00880256d03901a80cc0640117202d01580a8022009002800c004b781c80b405602a004ad207202d01580a8012b6808802400a00300121e022009002800c00484808802400a00300128207401e00e006402400a6362fc82b805d7e8ba20ac0165fa2e882a0051c08dda0e00306da35783581a805602a6d836183580adac0d0e0ce0275a82bf8260031d00e2a0ea07301a80cdcb0e2e0e603370236c83680b5b68d620d402a6d835783500a9ac0d0e0cc0267563a083c00e1d58e5a0ea0355540450210014004,0x120c11b51151111f10fc10bd10a51082101e0ff90fb00f660f020ed00e6c0e220dbe0d8c0d360cea0c860c300bcc0b680b290ad20a6309ff09a8095e08fa0889083f07f507dd076e071706c00684061505cb055c051204c8047e043403ea03930361032f02fd02cb027f024d021b01e9019d016b0139010700d500a30071003f0000))) else (if page < 9 then (0x58010006102e015c0a00209701b807c03001780980171c02e00f004001d00a002ffc19e0be04f826812c08eb601f00da06a03201300590e02700b803c00f005001ad007803481980c80480145b80fc06f035019809c02ea801c00a204e026012002150030014409c04c0240042d807c03801b40d40640264b80dc03e01800bc04c00e84012005001800480180096004001840bc0580280082c008003081780b805801058010006102e01600a00209401a007003001480980492c01e00c005a02a0120032f008003c81d00d005801c5f810007f03d01b80bc03eb802000e206e03601a00617004001c40dc06802800c2e008003881b80d80500184400a0030010004401c00c8e00f004001d00d00500191c02e00f004001d00d005220050018008002200c00470030014209c04c0242020fc07c03c01c00c08083f81f80f0070030310148094046022010bd00b80548298148088f407603a01ca0c40527d03b81d80eb06502abc01800b105602a0121e00c005882b8158090a501a809c04c025802be41ec0f40740360171fe0fa07b03b81bc0befd07d03d01d80dc05e4a00d003001480980117804001e40ec06802c7003741b40d406602736017009904b0250111b00b80500264128088e0060028413c09c0485f028013e09a04b023b7817c0a004f826811d900a8048022410c084b805802a414c0a40447602f015a0aa05202338808003f81e80dc05e02080835883540fe06102fdf810007f03d01840ae03e01bdf810007f03b01840b603e01df40381de010007903a01c40ce037bc02000f2071033816006f6803c01c00d20660320122f808003e81cc0b803ce204d80b2057020809a8207d03280f007003200a0017a01bb40e206f03200bf880b3,0x13eb1394133d12e61290123911e2118b113410dd1086102f0fd80f810f2a0ed30e7c0e250dce0d770d200cc90c720c1b0bc40b6d0b160abf0a760a2c09e209990950090708be0875082c07e207990750070706bd0673062a05e10598054f050604bd0474042b03e2037e033f02db0277025f020801b1015a011000c6006200160000) else (if page < 10 then (0x12803281240700300148047b51abc0e406a03301935881680ac054d6207f030817c0a9c08d5e07f02f815009fc08d5e06102f815009fc08d5e07903081680b36e09701f80e006a03300f806002f015009b8814104001f40c202000e8032f808003e81c40d605c01dc780c205b01f00ec04001f00b4780bc03e01d808003e01d00b5f810007f039817807dc409b01d8082029007801e5007103280e00600290046b106b81680a974c15802cba60a80145fb05700bb2f8320091a2419c04ed120cc0266db07001836d83680b57441580a801600a36c83801b406002d4e80d605b01f00f007600be205f823c08003f815c04001f8f01840ae03e01b808003e01ae046af02d01580a9c08d860d502d015b811abc1ae05a02a7101820419401c40ce03701800a40494101d80c005a02000e802e5c04f01f00c005e02a0134a00d006501c00c00520269401c40ca03801800a404d2801b80c005a0290130022f808003e81d00e206b01dca009203801800a404c0248e00f004001d00d004400b7804001e40ec07402480e28207603701a00ce0460135040e806c0340194088024a081e80bc05c02d81280351c02e00ec04001f00e8052fc07f03b01c40c204f01f6b00660240098010005cb00d803c01800b40471c016808003a01a002f101fe0fa07c83b81bdce0c905b82a4148088b705802a4148099043f702f815e0aa054823a800bb0400104076020e405a02b008803a015005001ac008003881840bc04d01000765804101680a804801d008de010007903b01c40ca038bc02000f207402b80e002f7804001e40e805f02b80e2e008003881b00d004f0185e010007903b01740aa038,0x130d12b6126a123811f911ad11611115108a10260fcf0f6b0f070ebd0e660e0f0ddd0db80d930d6e0d490d240cff0cda0cb50c760c370be00b7c0b180ad90a9a0a5b0a3809e1098a093308dc0885082e07d70780072906d2067b062405cd0576051f04d30489043f03f503ac0363031a02d0026e020a01b3015c010500ae00570000) else (0x3ab1c0c38817e04001fc0e206402f5f810007f038819c0bc03e01bfe83d01d60dc06682ef5883c00e12801c00c00520260068017880fd07a037019a0ad05202338814104001fc0e2030017805ee008003881b80ce06102480c3880ff07e83e41c009c9701c40d603e01d80c005e026d6206a033019250071033810406e0290125c0100071034019c0c204f018757358eb1011eb1009d8010007103081700b604f01071026c06702b80e005e016eac7030be02000fa0710330170077ac438811e030815004001f00d005bab1c0c0fa071036819aaa04400a0030017808003a0110047f02b013809803f00b002bda8e806af0be02000fa07103501980b803ce201fc0fa020c6c5d105702a006e027aa802700680280135f8120010d620e00305540148044014009b802000e206e0338124060011f907283341920adcd06482b4132085e046af03f81840be054b802000fa0710328140092030eac70303f81c40de064f907382f816e0b204b021f880f906b82f814c099f9073833c1920b7057f101f20c905782a41338d8ba20ec05d80b8058028e046af0b0038010007d02d015004001d00bd54009c001f20e506c0324171b00c905c026412c085de05d82dc13e09a04c823bb51abc0fa071036819b9f1bb6fc08003f81b80d605e01d80deaa012402200a004d54027804401e0048e018409a03c010007402800ced46af03501980c955005e01100780135783800c005a02b0153b81d80eb06d83341760aaed46af011cb809e03e01d80c005e02d013702357804f811abc0e7da8e077e04001fc0e604f01f4a00ce04901b80c0052011b002000fe06102b8124040011,0x12de126b120711be1199114210de107a10160fcc0f680f360edf0e7b0e630e4b0e330dcf0d780d050c920c460bd30b7d0af00ac00a740a350a1009eb09ac0948090c08d00884082007d4077e073406eb06a1064805bb05a30559051004ba046e045603f203b30374031002d10292024601f001cb01670142011d010500bb00640000))))) else (if page < 16 then (if page < 13 then (if page < 12 then (0x38814104001f409a02000e80465c07103380f806e03001780aa820bb03e81c408203b0168056f811c04001f40b603b0100076ec0fe07903880ec06e02f014fc03c01d40d40660320150045f00f007503201680ac054009710282055020809003e01d9401c409203801480900237003f81c40ca0410178096e0080038819c0a002f014d8010006102a812403a01194012406e03001780a40491c01d808003a014008802ef008003e81e40b005701bf1028208003e819406002de806c02a414c09904b0223d81dc0e7067832416e0a9f405e02c8152099042f101f20c905682a4133b00c905b8280132087ff075833c19a0bb056cb006002d015007400b6903e01e00ea06402a7c83941520a604473f07f03f00fc07cfd07283341920a9e820f004801c002174813c09000f0042e9026012001800855504f026003c018b4e0a804f00a003df20d5050026412d69c1f80c803e0122aa83f815c07e01773f07e03c00f8070e06023bf04781760b704001fc0e204f01d80dc04001fbc02000f207403401800b405402400e0030012bc04a016e08003c819406e030014f2035019006e02f0138048014004f2071027812408203e01e00bc0410004101f00e005a01d00d0050023c4092038014809004001100658010007d030815c04001d00bc400e2061018008002200e0045f810007f03b01b80d603e01dc780bc03e01d808003e01d0077101c0080038818006002f00fcb80e206b01f00ec06002f00772035019805a025009002800dc80d4066014809402400a0034700c205b01d808003a014bc02000fa07903380dc0532801c00c005202600880165807103580ec06002d0125f010007d03c81ac07602dbc02000fe07903a01a006ffc0fc07d83a81bfac40c205f02a013fe41e80e706482dc133e80bc05c02c815a099042d040d206501e00e0064014e046af0e205f810007f03701780a803e,0x1596153214ce146a140613a3134112df1288123111da1183112c10d5107e10270fd00f7a0f240edb0e910e480dff0db50d6b0d2f0cf00cb40c750c360bf70bb80b790b3d0afe0abf0a800a6809d0093808c7085807e90779071706b3064f05eb0587052304bf045d03fb03a4034d02f6029f024801f101b50176012d00d700800000) else (0x25003701780a40480110046f02dc14009f04d023b880ff07e83e413dac438807d03c01800417c04001f40e206502e00f23806102d80ec04001d00670235784780c205401f00ec03e01d00b70307801c38810007f83f41bc0d7e204b808202f016804400f4104001e40e206701b80c0053c0c0e406a0330193880bf057f101ae0b805882bc14009f04d7101f40be05e023c117c40a082000f206102a80f007002000ee002fc0c2055020c700b8041010007402800ca082000c205502800f00700320120082e9047013c09c04801840aa03b00858010006102f01540a0020e202fc13fac41f006102d01640a9c407f82ffab1c0c2f808003e81e80e807103300f30008203e01e00e006002f011808001dd58d5e0f003f81bc0c804f8801c40c203000e8044018008aaa0ac04f00b003d5541fc09e03f007aaa82b813002e00c76a2d381680ac054aaa0fe04c01f8031fc0fc07c8300023748b52022ba45a704f008803d7609f04d82181097004001c40dc06502800c35881cee008003c81c40dc05001800a63c05e01f008003e013c004001fc0ec06e02f010407c03c01c00823805c010007403400cf405e02dc1640ad05482538810007f83e81c20cf057e8706701fc0de064017d040da06501e00e0064014e203e81780af04d022eec1600ad05502901192c03600f006002d0148033641ae0be050027c11dda8d5e07f03881bc0c9abc1fc071037819005fd58e060e607201980c98007f038819c0bc05002080f8060020d621c40bf02000fe07103301900bdc40be047010007d030809404001ded46af0b802000fe07102680a4023d58e061c40a082000fa06601800b6dc10007f035810407603701800bef012804001e40ec06801800a404d2c08e00c005a02a010007403400ce204b0238030016808003a005be04b010007d03580ec06002d,0x150614af1466142913dd1386132f12af128a124011e911851146112310bf10750ff70fbb0f640ee60e730e1c0df90dad0d8a0d0a0c8d0c340bd00b910b520b130ad40a950a590a3409f509b90962094a08e6089c081207c80772071b06cf0678062e05e5058e054504f904ad046103e403710300028d021a01aa013900c800640000)) else (if page < 14 then (0x38812e03580bc05201f008f101fa0ec06e02b413608ce203e81780af04f822ef007903b01c40ca0419401c40ca041014809bfc1fa0eb0678334155abc1fc06102f815009ffa0cd05682a814808cd5e0fc03881b40cc02dcd05d82c015a0a4045f101ec0b8054827c10fc407e02e015e0ad054f1028202f01680a4023c409701c40d602f014de00fa079030815c06fc409701c40ce02f016f3f07f03e00fc078aaa0f807801e00e1c407b02bc152096e7e0f807801e00e1c407e836c15409faaa0f004f01c003dabc1c0073030756381955025812803881a80cc03c01c00b4053800b704f027013209604a0240111dac3880fe07e00838812e037013c06002f003de025008003c819c06e030014f101e20ad054d5409604a007603801680a404c011e806c034019e0c904c821f5887101020410107c83d81e80f106c02e3880ee05802bc13e084d621c403e01e00e15541f809e03e007ae915541e00980380062aa82a013002800c57827c11e084cf04f823c109920a904502273415a08d04357e2aa804a2810c084f606f035c19e0c904c825aaa82b812002e0085e0100079033816004f7004001c40dc06c02800a7e81dc0ec075833c19a0aae806ed03881a80d2029bf45d105602a004bc409b01a40ce03e01c005a3804d01d808003e01d00a6af07001a80cc0640304b80dc03e01780a804c011f005702b0120041018f8038019c0c8048014409de00ae0540240082031c6c5d105702a0082031bc02000f207303401078814002080f0060020e046af2aa047823806101f00ec03e01d008f101f40af056826bf41f20bb05c02c8148094,0x128e123711e01196114c110210b9106d10240fd80f8f0f450efb0eb10e670e1d0dd30d940d550d180cd90c9c0c5d0c2b0b910b210ae20a8b0a2709f70984092e08ef08a6085c081d07de07920753072406f506c606970672065005fa05bb0571051a04c40478043903e2038b033f02e8029f0249020001b4016a0120009300560000) else (if page < 15 then (0xb802000fe071032814005e011e2030010007f038817808202fea070834019a0c905b82b4152088e203f41f60f906c032415bf20e4067832417c0b705782a8152088e202bc15a0a9bf02000fe07a03c81c407c037017eb10e203e40f8060f907282f01700b20568252e9047813c09c04800f807602000b004001d1e01f00ec04001f00e805801dfc0f804801e00e206f0320042820b804c8258110080030816c0a003b0100077681b20c904cf0303e81ec0cc06401df1025c06e01800bc05a026ff07e83d01d80dc05e02effc1fa0f6070837817c0bbff06f02ec13e09a04b023b941920b805802b4152099e203c01800ac03c01c006202fe203c015807803800b00211002800c005a02000e8044011cfc1f80f807802040838d815c0ac04801040632803881940700290130046fc08003f81d80e206b01f00efb51abc1e0070d621c403f01f00e1dac3880f103e01e2fc12e05d82dc10007f03700f807603701800bc01d9c0ae055829c12008fc6c5d105702b0082031ed4741357d5504c02400300120085a82aa8240024010d621c40bf04b816e08003f81c40c8030017f02357858010007b03b81840bc0500105540e20504078030017808003e004c003f810407002d00e804401c008be047010007d036013404001d0067102fc11e03f81c40bc027010007efc08003f81c40ae04f01f00de2007103080c003a011006001ee00f003881b80c204902080a78817e08f02000fe05b010007f8817e09702000fe06701800bf8817803c81c40b004101f00a78813603c815c07002600fca006e030014809001e007b802000e206702781240611c03e818404001d00d00523806102a80f004001d00d4400c204d018007402200788014008202d00e804401dbc0cf05d82dc14009f0424400c204d018007402200ee202000f206502080c00536003c81840bc0490208046f807d03a01c409a04100ef100fe0790328104040014ac04c01a80cc06401600623c07f03080ec03e01d00b5c00f20710360184052011,0x16fc1698163415c4156d14f014c0144f141013ba132d12c9126611ce119f115310fc10a610500ffa0fa40f400ee90e850e390ded0d960d320d000cc10c820bdd0b940b480b230ad70a980a0b098b091808a8083707c6076206fe069a063605d2056e051704c00469041203bb0364030d02b70260020901b2015b010400ae00570000) else (0x1c80cf05f02ec1600af0427e83b41cc0ade203f41f20f1e203e41d40e405f02a412dbb43880fe07c81f80f8060e406782f815e0aa05302139019e0be05782a814c09fe203f41f20e1e203f81f207d0107101f20e103e8083880ff07c8387880ff07c83c7e41c20bb05b827c133f20da06c8267b81a80cf066832415e09f0276af03901a80cc064011002800c004ff077839015fd40e405b82a414fda0e606682b7ab81cbfc1be0d404fff83bc1c80cffd07083741adde0e406782bfa817c0b705902c01520a604b0223681ac0d4ea07303938813a03681ac07c01abf45d10e202bc058028bc02000fa079037819c070037e205c02c013a04001c40d606102d814007c0300107102c013a04001e80c205b02800f8054020e20504100071032818407003000a0047880ff07582f015e09ae200cfb41cffb587101fe0fd05680c4058020e203fc1fa0f6070f0235783000f2061027813408203e01e00832f87102c00fe05802bc15a0800388184082020e203f419e0b005782b7880b805802bc15a09f0427101700b005782b413e08ee203e01e00b005682a4132085d621c407f83f41dc0cf06682b40ac054e203fc1fa0f506782b7880b004f024005c02800f0043880e1058024005c02800f0060021c4058026012002e0140060021abc2500fe07c01f80d406401800bc052024e203fc19e0a004f8213f41f40f406e03341780ade204e80fe05b01500765803c01800b404601d008ca00f207101c00c0052023e204e80ba05b01f00ab8813603b019c0ae04701f00e3ab1ac438817c0bc04e810007903a01c00b005401c6362e887101e20ae02080c75887100f607003301931b17443880f101700b2fd17442580ac054013407803001544006002000b8044018007e203c415e0a9,0x143913e313b41384132d12d4127e122811f811bb117e114e111e10d510a610430fd00fa10f650f360f1e0eef0ec00e910e620df20dd00dae0d640d180cb40c0f0b840b060abc0aa60a8e0a2809eb095e08c4087a082307cc076806e8069e063a05c9056504d8048e043803ee0397034002f6029201eb0192014600fa008700300000)))) else (if page < 19 then (if page < 17 then (0x3ab1c0c2f00ff07b839016e08003c81c40cc038be02000fa079035817008203c8803c01c009802680c005e02000e806002200ee205e025008003c81c4052017e046af0e204780c2054010007c01d7804001e40e605801c7403811abc38817c0bc02000fa079030d8010006102f016009e020008eaf0bc04a01f80f804001f00d406401b80c00538d8ba21c405800b8051ac4388178078038010007f03c81c40a002000ec001f40f207103281840b803c0178047811abc38817c0bc02000fa07903081538812c01780b404801d008d54011f6a2aa8240021c409d01fc0d602d00d6ed0e203c41c0081020ec032417009904b025010fc407f83901780af055027c109e80d505e02e01640ad042fe83dc1ea0ea06d02df880f907202b41560990427c832417009904b02177687101f00e00408106000b804101f00e006002000e8050019dac1f80f80408107b583f81f0081020f3f07f03e01e0081020eb10bf05e01fc0f007002000f206401f00de5806f03580f006002d0126b10a081f40f206102080ec06fac40c205f02a007f880ff07e83d01bc0cf05782b7880f907803241800ae0548264121ac40f207103501a6fd17443880f101600a2f808003e81e40e206101e00b403b1003081240600290100044019c409d01f40d603e00d002ef807d03d01e40c203c00eca00d003701800a4022007eac7030be02000fa071033018407601deac7030e205f80fe071032018403f7e04001fc0e606101f007ee008003881a00ca06102680c2400d4066032008802000a00300138817e04001fc0f207103580faaa0710220071030808003a011007001a5806b02080c005a02400e8046aa013c03e00f0026b12e91554120010bf20fe05701c40de064d620fe03881bc0c91c030816c07602d00e8047880ff07e83c79f87101fc0f906001f80f8070ea06482e016e0a90530290111c407882bc15bc407c83c4180011ff07d03d81c80d406782fb880e104f82670017c0b7050027c133c407c8384180011,0x16d6163c15d8154014dc1469141f139f133b12a1125511bb113e10be1067104f101d0fd30f870f310ecd0e770e2e0dd70d8e0d420cc50c860c470bfb0b6e0b170ab10a720a0e099d095e091208a1083d07e6078f073806b8064505ee058a051a04b6043603d203930354030802c90272024201dc01790149010c00b60086003d0000) else (if page < 18 then (0x33c19a0c905d82b415209f044d04100071032814007803801900c0029fe0cf05f02bc1540a604ff6a357955038812e09403000e404101f00c005e0290100047941920b805b82a414c088ff07783241700b705782a4111fe0cf05f02ec15e0a604f8258077c407c03c412007802080bc0212803280e006e03001780a40119783880f807882400f002e0100074020005e203e41e207d01076b0e203f01e207801071023802000f807402800ce205041e00cc038013004155038814103b019c07c03801800b404001d008f102820f006601c00980200087102820f907803300e004c0180083811abc38814104001f40c205001c008003babc1e00c004001fc0da06403081780a004f02080f8060020f906602400c20510087101fa0f9078033c1920c005e02c413e0990480213880ff07c83901bc0d60678324171fe0e406a034019e0c9047013b58974838817c08f047013c09c04802000fa06101f0080021c407f83e41ae09f04ceaf0e204e80fe05602a008c03b2e06001f80e4070033019009c04101f00f007603801800bc04c0200077083681b20c9ed61c40bc03f41c208003c81d00d00388103f8106000fd07c83601ae0b7e201b00ca04101780b40418d8ba25540e205041e203801800b004001f00ee362e8955038812e09604a02380f101800a404001d00880171b15503880f9078838412007f03e01e008203ec6c5d10e203c4120041018d540e2050407003001780a404001f00edd22d383e013c07800f7100b804101800b404001d008f1028208003f81d80d601abc02000fe07903280dc0537e8ba212805602a00700300130023811abc2c007903081780a00410100077c81840bc04f024810407c03c0180082000e206e024810407c03801800a4040011ed46af2e91554130018aa814101d80c005a02a010007400dd80bc05d82c015a0a4045ff83dc1c80be05d82dc15e08e01bc700b803c0100074027d58d5e073e200b4026011d5e1c40b804e826c08003c81c40a003e01800b4027c40bc03f41c80dc06682000f2071033dc02dc08003f01c40d806a034019806002eeac7030bf04b01c80bb04001fc0e203e01e00ec06e0300168090019c407f83e41dc0de05782a411dc40a0819c07c030014809002dabc38814104001e40e205001f00e006002d009f102e013604001c40ce05001f00e0060013e205c027408003881ac0a003e01800b40352c03600ec06002f01680335883f01f00e002080f8076030015008003bac428208003e81e40d005401d80e004001d,0x1cb21c4f1bd11b7b1aba1a641a011991192d18c9183c17ff17b3175c1705166b160715961509144813ff135a12e9128611c5117b1115102f10000f800f5e0f140ebd0e230d620cc80c6f0bef0ba30b3f0ae80a910a1e099e09220898084c07d90783071306c906a4067405cd054f04c403e903850321028701fc0171011a008d0000) else (0x5041920b804c82200c205b01f00ec04001f00ed540e202000f207103501980b405602a0104060029e2050410007d02a808003bda8c6c5d10a082dc15c0a804001e40e203e01d80dc06002fd621c40780384100079038810406002fed61c4072038419e07e03e6b10e205041e00e104001e40e204100f8077a01bb42e008003881a809e04901800bf88080038813c082030017807f8185e02e00f804001c40c204901c00dc061c08d5e1c404001840a0041018007c03bc404001c40dc06c0248104061dac1fc0f806001b80bc04101e00df9f84001e00e106782f81760af03f01f00e104043dace826af31b174438817c0bc04b82500f107002dc15c0a804001e40c00410186af2e885e025c12807002b815008003c81c40c004101f00ec06e030e066b10e205041f00f1040018008203001780b7b59ac438814107082dc10007903880f8060029d621c40a082dc10007903880c005e029d621c40a082000f207002080f806002d014df810007f038816c09e04101ddd30e203c4082031ed61c40bf03c418008003f81b80bc04101865f0a0833810005e02a01075784a01e00e003501980c003801800a404dabc1fc0c004001c40d8064028013c08203e01e00e0061dac38814107f03e010006e01f00c005e026ed61c409b03f81f003e013005a3806102d80ec04001d002f101fa0e4066832415a0a90520230111100388184060027010004400fc407f833c15e0a904f825b881790208080023c407f83f41c20ade203f41b00ad05002781380990444001fa0ec06e02ec1600ad01deb10e2050410007d03c81980c803e01800bc04dac43880e106001f00f204101780a65c06e01f00dc06002f01500a78817c03e81e40c202900ef1028207d03c818407002000e80538817c03e81e40cc06403081580a802200e804b8817c08e02000fa06c02e008003bc40b004d810006102e015c08202601055409400e006e030014809002200a0026af2aa87101f009903c018408202e00e8047811abc38811c07e8368178099030815004a02000ed550e203e015c08003f81e00820290088012aa87101f00f105682640f006102a010405202000e8044009c407f83c415a09903c0104040011e202b4102041008f101ca0d505682678810007f839019e09fdda1c40780380102041e20104062011aa81c408f04700e4041010007c03a011e203f41e00b005682a413e099e202c015e0ad04f8213b59ac0d0e1c405802bc15a02000e804401bc40a081d007002000f807400b5e08f01f80c005a02b00f807602000f807402dbb43880f8078039416e081020e783241800be05d82dc15e0ac0530264120084,0x1e071d6f1cc81c711bb01b301ad71a4a19ca196618d9185917f5178216f516e115df1504146a13d0135012c3125f12201193113a10ad0ff90f6c0f060eaf0e310dcd0d760d390cfc0c8b0c270b8d0b1a0ab60a5f09ee095608e5086707e7075a06b30626056504f404b7047a043003e403b4033402d0028601f9019500fd00970000))) else (if page < 20 then (0xe046af0e202000fe065030816808203b00e8044018005d5e1c40a081e40b403c01c008c03e01dd5e1c40a081e40c205a028010404601de203f419a0c905682a4118088e203f41f00f0070037019a0c005f02e015a0a904b023007755038808003c81c4082029008802b880d4067827c13409904270235785e010007903a01840b405401c00defc08003f81e40c205b01d80deaa071008203b01780b403a0119b01e40ae03e01c00dc06402f003df82f016007f03f41800bc04001fc0f206102b80f80700370106870e205f81e209f04d026410808003e01e80f206102d01580a803eaa811e08e00f8076037010007c03a0110055540e2016808203b0178074030011005c400600270100044018007aa81c404001e40e006002b810405c02900f007402200a9b01d80ae03e01c00dc064029003c88107b59abcaa81c40a083e01e20e004001e407c03801800bc05a0260100076f012805b82000f207403400e006e0300148093681a80c905b8264128088e0465d0e2038019008002080c003e01ded61c408083c41c2020ed617807f03e010007403400df5885801f00e004001780a002000ef02357850410007d03c80f8076037010007c03bdace8070235787101c207903a810405e01fe201c4082031e7e1c407e83c01c20af03f01f00e1c409d04b00d603e01800b404801aba21c407002a00f20710350180082030d6217809603e010007903881900c205a02a00ec07003701800b6e887101f00e005401e40e206602080c005c02d00e80635787101c007903881a80cc06002080c005c02d00e80635885041f008003c81c40ce06102a00ec06e02000eeb10e2050410007903881a80cc06102a012006002e0168013ab1a24ba21c409603f41920ae05482200e206b01800b403bc40b804e810007103581a007c03000d6b10e203c01c2079038810406002de205f823c08003f81c80e206a03301900ac054017008804001f008003c00dda8e805d10e203c015008003881b80c204101800bc04401d00c0048021c40be04b023808003e81c40c2030016808003a014ed46af0e202000fe07102080c005e0149401e40e203701800bc052024e0614103c81c40d406402080dc060029d5e17807002000f2071030016809203801bf1028208003e81e40d603e00d76a357871010007f032010406002fed46af0e205040fa06402d015007c038017808003e01ad5e14107c02000f207103081240700370180082f008003c81c40aa04901c6b10bc04b816e08003c81c40c205a02b00f807603801b80c005fdac3880e507081f80f9da8d5e1c40a082000f807903901c40d406402b013806002f010007c035ac0d0e0fd07d039417806102e8077811abc2820e002d00f8076037010007c03bc08d5e141030816807c03b01b808003e01dcbe16004001c40c204f020807f8808003881ac0a004101800bc0353a035816c07c03c01d80bc035c404001fc0e206102b810405fac0d0e1c40b003fc1fa0ee06a832413208804001c40c202000ef5635785041c007d03c81c40c005a02a00ec070037,0x22c422102190211020ac1fed1f7a1f231e961e321dcc1d5b1c8f1bb41b271aa71a50199c192b1916182e1796174016c01674160e159b15011474144413d1136012e01212115e10aa10030f420e810e030d900c9d0bb50b100a900a2c09ac091f08bb0848079406fa06a305d5058904a1042e03a1031402ae023d01d9017500a70000) else (if page < 21 then (0x1ac43881780a081e40e006102080eeaa07101f009902080ec03a018008f6a35782000e206a032010407c03c01b80c0052008aa81c407e833415a0aa03c01c408202e014807803a0110055540e204b823807102780c005e02000e8047b51abcaa81c404001fc0e204101d80bc03a011d621c404001e40e20600208074024011ba21c405681c005c02c01476a3811a1caa81c407e03981920b80548220100079038816808203b017807402200aed471635784b81920b805b82a4110071033019007c03b01800bfa01bb4aa817809b04b82380e606482ec1700b70548220100079038815c07c03c01d80e006e03201800bc04001d008802b8187102fc17809702000fe07903880f8070030017d540e202b408203c01d80bc052011e045d10e205e026c0ae056826410007d03c81680a8041ed46af2aa071015e0aa04001c40c205702080a403a011ba25540e204b825812807c01e00e0041016004781955038808003c81c408203b0148074023c0ccbe1c40bc05041fa0f8056826410007903881840a804801f00ec0700300100074023a242f016007e83e81f00bc05682000f206102d01500a003801000771b174438802e01600a3811744aa81c404001e40e206102080ec05c02c00e80478814104c822010007903881840b605002080ec03bdacaa81c407e82b40f2071030816809004101d80bc05001d00c0047b59ac0ba25540e203f415a079038818409004101d80bc05001d008802aaa071015a079038018408203b0160074030011ed45d12aa071025c12c03800c0050011d5e17e0bc05801fc0fd078030017808003c81c00c205401f00ec07003701076a35784b00e4071035019807803001680325807103580ec06002d0067030e204d81f007c03800f804c016d121c407e83e01920b805802a4110071030816808202f00e80475887102fc1780b0030010007c03c81c00c203e01d80e004174038804101d8074031d40cd05e02dc15e0ad055029ffc19e0be05782a814c0849403e41ec0e005f02dc16409904b02500e206a03000e006002901200478195502f812804001f40e407101d80e0060029013004401555038812e07b03341700ad054829c13e03e01800bc02200aaa8110038812406002f010007402200aeac7032aa071025c12803880f807603001780a402355022007102480c005a02000e8044015c403e01e00c804101700a403c01d0088028010005e203f41f20ad054828413e099e203f41cc0c905882b41560a9b001c40c205e02e0104023abc38814104001840b405002080f0047bb43880fd04f826410c078030816c08203b01700a003a011e7e1c407e83c010007803801840b604101d80b803a011aa811e08e04400c203e01d80dc06002000f8074023abc38817c0b805801f808003c01c40c205a02b01500a003c01d80c004001e00e8060025abc38814107e03c017c0b804b01e00e006102d010403b5503880fd078027c132080038818408201d00d804401babcaa81c407e83c013e09903c01c00c205a02080ec05c01d008dfa2aa07102fc0fd07c835013e09a04c82000fe07a01f00b004e00a0026af2aa07101e009f04c81e00c205a02080ec05c01d00880335787102820fd07d03c01b809904001e00e006102d015009802c01000475795503880f003c01840b404101d80b803c01d008803000bc40a082000c2057028010404dabc38814107e03c00e006102d015008202600eeaf0e205f81fa0f0060027010007a03c01c00c205a02a00fbb483541780b8059029013207c03c6b032e83f41be09f04c8138098048fd06c035419a0c904a702357955038807f030816808203b016807402200c,0x295928e6287327cc270b267e25e42564250b23fc232e21aa210320901fdc1f281e8e1e011ce51c0a1bbe1b0a1a65198a18a2180817881693160615af153c146e13ad136112fe12a811c2110110400fc00f190e990df40d900d2c0cd50c550b940ae00a39091d086907b506e705ff053e045603950331029701d6016300f000a70000) else (0x15503880fd05682600f207002080ec05c02c00e80600235503880f803c81c008203b0178074030011aa81c407c02b00f204101d8074030011,0x1c1010d00800000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1347 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<11027 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank) i else 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000002000000000000000000020000100000002010000000000020800500021020000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<11028 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<11028 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<11028 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<11028 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<11028 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<11028 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<11028 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<11028 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<11028 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<11028 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<11028 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<11028 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<11028 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<11028 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<11028 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<11028 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<11028 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<11028 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<11028 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<11028 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<11028 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 3, refAt (1344+i.val)<11028 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1347) : refAt i<11028 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_11 : i<704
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
    · by_cases he5_8 : i<512
      · by_cases he5_6 : i<384
        · have h := seedPg5 ⟨i-320,by omega⟩
          rw [show 320+(i-320)=i by omega] at h
          exact h
        · by_cases he6_7 : i<448
          · have h := seedPg6 ⟨i-384,by omega⟩
            rw [show 384+(i-384)=i by omega] at h
            exact h
          · have h := seedPg7 ⟨i-448,by omega⟩
            rw [show 448+(i-448)=i by omega] at h
            exact h
      · by_cases he8_9 : i<576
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
  · by_cases he11_16 : i<1024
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
        · by_cases he14_15 : i<960
          · have h := seedPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
          · have h := seedPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
    · by_cases he16_19 : i<1216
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<11028, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1347) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<11028, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1347
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x297817380a5e12220297834380a5e01820297802b80a5e009e0297849e80a5e147e029781ac80a5e06ba029781b080a5e06ca029781b480a5e077a029781b780a5e07f2029781bc80a5e06ee029781ba80a5e052e02fb80cc80bee05f603d5817e80f56012e03d5837c80f560faa03d581ea80f66035203d982ee80f6604fe03d982ea80e42052f0403014bc0a5c07b303f701ecc023c07b3040f01ecc17f407b3002d01ecc115407b302e301ecc011c07b3046901ecc005c089d0297819080a5e0656029780cf80a5e0ada029781ec80a5e02fa0297813f80a5e11fe080c8097c0aac025f089b0097c0354025f00c10097c015c025f004f0097c0de4025f03770097c0dd4025f02970097c02cc025f03110097c25ec025f05f90097c103c025f05b30097c025c09f900e5800a8039612c600e584888039605ce00e5834380396009a00e58136803960ae600e585198039606ea00e581fc80396009e00e580288039613ca00e5802b8039614ee00e585408039614ce00e580d280396123200e5853e8039607de00e5806a80396127a00e5851f8039606b200e581ae8039606c200e581b28039605ca00e5825f8039602ee00e584ed80396032e00e5833080396089200e5822380396025e00e581b88039604ae00e5812680396050e00e582de80396064200e48097c218c025f052b0097c0dd4025f03110097c1b8c025f00790097c21a4025f040f04954039612c600e5817380396122200e5834380396009a00e58035803960aaa00e580b48039606ee00e5824b80396065600e581ba8039605ca00e583308039601aa00e5802780396127a00e581b480396077a00e58290803960a0e00e5853a8039614de00e58433803960b9a00e582cb803960cea00e583cd80396122a00e580b88039602da00e580978110a002b0573000ac09b4002b0a81000ac29f4002b00150072415ce12c605738173815ce122205738343815ce00b605738027815ce07f205738002815ce0042057384f1815ce006a057383c8818aa01cb02e70072c299c01cb0a3f0072c14ac01cb09190072c29cc01cb036b0072c0d9c01cb03630072c0d7c01cb039d0072c0d6c01cb09630072c244401cb06870072c013c01cb00570072c29dc01cb03590072c0d7401cb03610072c0d9401cb03950072c0fbc01cb00d70072c016401cb00510072c013401cb093d0072c218c01cb03750072c0b9401cb03f90072c1eec01cb03790072c279401cb0a330072c18e401cb037f0072c03940ae7093b02b9c21ec0ae7037302b9c20840ae7077302b9c030c0ae7057304a1c0c3c1287004b04a1c12241287004504a1c12b40b5d087b848c821ee12c6087b8173821ee1222087b8343821ee0182087b802b821ee009e087b849e821ee147e087b81ac821ee06ba087b81b0821ee06ca087b81b4821ee077a087b81fc821ee06f2087b81bb821ee06ea087b839e821ee14ea087b8059821ee04e2087b8201821ee07ee087b8047821ee081e087b82fe821ee005a087b822a821ee05c6087b8023821ee08d2087b800b8113a04e303210138c0ddc04e3032b0138c246404e309630138c24f404e309110138c0de404e301990138c025c04e306f90138c0f5404e301a90138c0a0404e306eb0138c23fc04e306ad04a1402ce064200b38195802ce033e00b382b6802ce0166027180be809c607b202718406809c611fe02808072c258c01cb09110072c0b9c01cb06870072c013c01cb00570072c29dc01cb052b0072c246401cb0a730072c0e5401cb01a50072c0de401cb03310072c035c01cb004d0072c24f401cb03690072c0ef401cb03750072c0b9401cb03f90072c12fc01cb04010072c0ddc01cb01770072c276c01cb04490072c0e6c01cb05070072c29a401cb03730072c1e9401cb079b0072c18a401cb01650072c039404e3031b0138c145404e309f90138c21ec070d00158173800561502001585338005604da001580d2800561232001584b180056122200158343800560182001580468005600b60015802b80056009a0015802780056127a0015851f8005606b2001581ae8005606c2001581b28005606d2001581ba8005605ca001581fc8005606f2001581bb80056032e001583308005600d6001584cd800560aaa001584ef8005604e2001581fa800560aca001584dc8005610d6001584e6800560a0e001580ca8005606e600158529800560ca2001580ac800560cea001583e180056002a0a4f82a58293e0ad60a4f82348293e03320a4f80d18293e10fe043284efc0ac413bf0011040f409c612c602718173809c6122202718343809c6009a02718035809c60aaa027180b4809c614ce027181b5809c606ce027181b1809c606be027181ce809c606ee027181ac809c606ba027181b0809c606fe02718190809c6092e027183fe809c60656027181ba809c605ca0271848c809c60cc2027181bc809c6066202718046809c600b60271802c809c600ae02718027809c6127a027181b2809c606d2027181de809c607f2027183dd809c614a202718283809c60e7a02718455809c614d602718262809c60cea0271817c809c60f82027180b6809c60302041a8136c2a0404db09190136c060c04db0a7d0136c258c04db02e70136c244404db06870136c035404db00530136c014404db004f0136c24f404db0a3f0136c0fe404db03770136c0dd404db0a4f0136c2a0c04db0a710136c16c404db06c90136c2a1404db0a870136c202c04db07870136c09b404e3027104efc0d8c13bf090f04efc25ec13bf05f904efc0d9c13bf036b04efc15ac13bf04fb04efc268413bf002104ef42a1e12c60a87817382a1e12220a87834382a1e00a60a87849e82a1e06ea0a87836482a1e06ee0a8782d882a1e01aa0a87802882a1e009e0a87851f82a1e06b20a8781ae82a1e06c20a8781b282a1e06d20a8781de82a1e07f20a87814682a1e0ce20a87814782a1e0fb20a87848782a1e12f60a8782fc82a1e070a0a87826282a1e07ee0a8784ef82a1e004209a08542c060c1509) (ReplayFast.packedGroup 3 0x13182ff804c6096201318207804c60b66013181c3804c6012e013182ea804c602620297847f80a5e0ef606948097c218c025f03ef0097c258c025f03750097c0fe4025f02e70097c2444025f06870097c013c025f00510097c15cc025f09e50097c14ac025f09190097c29cc025f036b0097c0d9c025f03630097c0d7c025f035b0097c18e4025f0a670097c28fc025f039d0097c0d64025f035d0097c0d84025f004d0097c28cc025f037f0097c015c025f0a770097c0d94025f03950097c0354025f093d0097c0da4025f02e50097c0aac025f073d0097c29d4025f089b0097c04bc052f0297017dc0c4405f7097b017dc17e405f704b1017dc103c05f705b3017dc025c09f90297848c80a5e12c6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1581ae8005606c2001581b28005606d2001581ba8005605ca001581fc8005606f2001581bb8005614ce0015853b800560ae6001584f28005614660015800a8039601ca012f8539804be06d6012f81ca804be06ce012f81bf804be06c6012f81af804be06b6012f81ce804be0c72012f8097804c606e201318366804c60622013184bd804c60bf2) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x15853e8005607de001584b18005605ce00158488800560d0e0015806a8005600ae0015802880056009a0015802780056127a00158431800560a560015851f8005606b2) (ReplayFast.packedGroup 0 0x5604da00158540800561232))))))
def a0 : List (Nat × Nat) := [(10,0xaa81c407c01e408203b0178074030011), (89,0x17009703f819e0c905d82dc15a0a904f826010007e03881ac07c03b01800bc030011), (310,0xaa81c407c01e40e004101d8074030011), (312,0x1c40b803f81fa0cf06482b415209f04c01f80f20710328104030011), (697,0x5540e2010407602f00e806002200b)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe5830180396006200e583998039607ce00e582e380396005600e581f4803960caa00e581a2803960a1a00e584ec80396057a00e580d180396072a00e5852580396008a00e5809e8039602b200e580d4810ca017b0963005ec0de4017b0491005ec0234017b005b005ec0164017b0057005ec0154017b004f005ec276c017b0549005ec0d5c017b0359005ec0d74017b0361005ec0d94017b0369005ec0ef4017b0375005ec0b94017b03f9005ec1eec017b02e7005ec141c017b0749005ec0fd4017b036b005ec0d9c017b0363005ec0d7c017b08b9005ec0d6c017b039f005ec12ec017b0603005ec00c4017b0733005ec0f9c017b05c7005ec27ac017b002b005ec0fa4017b0805005ec0d14017b050d005ec0af4017b039b005ec0f2c017b0045005ec1984017b00c3005ec1904017b0023005ec01cc017b0675005ec261c017b0351005ec003c017b04f1005ec0be4017b00bd0072c118c01cb07350072c01c408dd0015851f8005606b2001581ae8005606c2001581b28005606d2001581de8005606ea001581728005607f2001581738005612c600158488800560d0e001580278005600a60015802d8005601820015853e80056002a00e581bd803960a0e00e5839e8039607ea00e581b58039606ce00e581b18039601ca012f8097804c604ca0131848c804c60262024b852c8092e04da024b81498092e0a9e024b84bd8092e0bfe024b8125809be055a026f82f2809be000a026f8010809be05be026f8171809be0b52026f8418809be0ad2026f81fb809be0d3a026f8291809be094e026f8449809be07e6026f805d80ba204970a7d0125c0054049709630125c0b9c049709110125c1a1c0497012f0125c0994049709190125c09b4049702930125c17fc0497027d0125c153c049702950125c0de4049701310125c09bc049701110125c28fc0497037b0125c141c049703f50125c0dac049703670125c0d8c04970a590125c0cc4049700e50125c01440497004f0125c0a440497090f0125c092c04ef0655013bc035404ef0053013bc0d6404ef035d013bc0d8404ef0365013bc0da404ef0375013bc0b9404ef03f9013bc0ddc04ef0545013bc138c04ef0a7b013bc067c04ef04b1013bc28f404ef02e1013bc23ec04ef0925013bc0a1404ef000901f2409b6002a026d853e809b6025e026d8132809b606f2026d8098809b604de026d8088809b6147e026d81bd809b60a0e026d81fa809b606d6026d81b3809b606c6026d852c809b61232026d8072809b612c6026d8173809b61222026d8343809b600a2026d8027809b60522026d8487809b60496026d81f7809b601ae026d8060809b606b2026d81ae809b606c2026d81b2809b606d2026d81ba809b605ca026d836b809b600ca026d82f2809b6000a026d8010809b605be026d80b8809b605a2026d8315809b60b52026d813b809b604aa026d8145809b61276026d8464809b6052a026d8306809b604fa026d8501809b60712026d81c6809b612aa026d8068809b605ee026d8142809b60fc6026d80d18106204ab0963012ac0b9c04ab0911012ac1a1c04ab004f012ac179404ab02d1012ac001404ab0a63012ac19d40c81006584b18019605ce00658488801960d0e00658026801960a8a0065853c80196070e006580068019600ca044a8098c005402630a7d0098c04bc026302650098c246402630a3f0098c0394026309630098c0b9c026309110098c1a1c026300510098c013c026302910098c243c0263024b0098c0dec026305070098c015c0263004d0098c0d640263035d0098c0d84026303650098c0da4026303f90098c12fc026303790098c0ddc026303750098c276c02630a670098c29dc026305730098c29d4026302550098c0d0c026302850098c28cc026302950098c0c84026302770098c04c404db02930136c17fc04db027d0136c175404db08ff0136c203404db0123051a404c606f201318198804c607ea013181b4804c6077a01318200804c606ee013180bb804c61276013183d2804c60892013181cd804c60c52013183cd804c606360131818c804c607be013184fc804c60e2a03868097c28fc025f00150097c0394025f01a50097c29f4025f02910097c0dec025f09630097c0b9c025f09110097c1a1c025f00c10097c0164025f00550097c0134025f004f0097c0d64025f035d0097c0d84025f03650097c0da4025f03bd0097c1484025f03750097c0b94025f03f90097c1eec025f04bb0097c180c025f000b0097c0f9c025f0a470097c1ca4025f09e10097c1e0c025f0a490097c0a2c025f00450097c1a64025f03cb0097c06a4025f00c90097c0a54025f07b50097c0a4c025f07510097c02b408ad00e581bd803960a0e00e581fa8039606d600e581b38039606c600e584b18039605ce00e58488803960d0e00e5802b8039600aa00e5802980396009e00e581ac8039606ba00e581b08039606ca00e581b480396077a00e582908039606ea00e58172803960db200e5853080396149a00e5845e80396097600e5816b82492002b0963000ac0b9c002b0911000ac1a1c002b052b000ac28fc002b0375000ac2a04002b0183000ac2464002b026d000ac005401cb012f0072c296401cb03630072c0d9c01cb036b0072c0fd401cb0a730072c210401cb05070072c039406e1012f84b1804be05ce012f8488804be0d0e012f8029804be009e012f849e804be06ea012f8172804be06ee012f8050804be13ea012f82f2804be05be012f81718275a01cb00150072c09b401cb01a50072c0de401cb0a810072c0cc401cb09190072c060c01cb0a7d0072c258c01cb02e70072c244401cb06870072c023401cb004f0072c24f401cb0a3f0072c0dd401cb02e50072c100401cb03770072c065c01cb06610072c01ac01cb0a570072c141c01cb0a5f0072c296401cb03630072c0d9c01cb036b0072c21ac01cb09cd0072c0dcc01cb01950072c162401cb01590072c135c01cb0a5b0072c1e9401cb05970072c20f401cb01710072c18a4049d) (ReplayFast.packedGroup 3 0x13184ae804c6100a01318304804c60e46013180ea804c60ad601318399804c6059e07068097c0154025f004f0097c0d64025f035d0097c0d84025f03650097c0da4025f03750097c0b94025f03f90097c0b9c025f09db0097c258c025f035b0097c0e7c025f06030097c1ccc025f03e70097c171c025f002b0097c2014025f09d901144039606f200e5819980396035e00e584b180396092200e5806b80396019e00e580468039600b200e5802b8039600aa00e580278039606b200e581ae8039606c200e581b28039606d200e581ba8039605ca00e581fc80396097e00e583dd8039605ce00e584ed80396032e00e5833080396148200e581b58039606ce00e581b18039606be00e581ad80396073e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xc30098c0dac02630a7f0098c151c026308050098c0754026307250098c1324026304fb0098c0b4402630481025140396017a00e580d78039612c600e581bc80396092200e5806b8039600ae00e581bb8039606ea00e581738039613b600e58072804c6025e013181af804c606c6013181b3804c606d6013181fa804c60af2013182a3804c60e8e) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x4910098c035c026300cf0098c01440263004f0098c0614026303750098c0b94026309db0098c1cfc026306910098c00e4026303630098c2044026302050098c0d9c0263) (ReplayFast.packedGroup 0 0x26309630098c0de40263))))))
def a1 : List (Nat × Nat) := [(10,0x2aa07101f004101d8074030011), (50,0x3581a1caa81c407e82b4154078038810405c02900f007402200a), (94,0xed45d12aa071015809904001e40e004101d80bc03a010), (114,0x5d12aa07101fa0f805602641000790380104076030017807402000a), (151,0x1dacbf45d12aa07102820f805602641000790380180082030017807402000a), (152,0xba21c407e82b013208003c81c008203b01880bc03a010), (298,0x3b51abcb4e5540e202bc154080038818408203b014807402200b)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x131827d804c6100a0131817a804c60772013182748075201c309630070c0b9c01c303f90070c0dd401c302e50070c276c01c305490070c0d5c01c303790070c124401c300bd0070c033c01c300590070c015401c300510070c013c01c301af0070c039401c306030070c0f9c01c300e10098c0d8c026303670098c0dac026303f50098c15e402630a7f0098c151c026309570098c2014026301310125c006c0497076b0125c0afc1489013182a4804c606ae013180eb804c60f0205c08070c258c01c303790070c124401c300550070c013c01c302e70070c0fe401c303750070c0b9401c309db0070c152401c303570070c02f401c300e50070c180c01c303e70070c06bc01c300590070c014401c308630070c0d6401c3035d0070c0d8401c303650070c0da401c303bd0070c148401c307bb0070c05dc01c3035f0070c0e8401c3035b0070c03840263012f0098c1e04026302290098c2714026308050098c030c026306390098c006c0263076d0098c0afc0089012f8067804be00b6012f802c804be00aa012f8029804be0f76012f81ce804be0d36012f81e2804ba01c3035f0070c0d6c01c303590070c0e8401c309630070c0de401c304910070c015401c3004f0070c0b9c01c303f90070c0dd401c302e50070c276c01c305490070c0d5c01c300bd0070c039401c306030070c0f9c01c300cf0070c016c01c300590070c014c01c300510070c218c01c3035d0070c0d8401c303650070c0da401c306610070c04bc01c3039d0070c0384026307810098c18e4026306710098c006c0ce5012f80d7804be06b2012f81ae804be06c2012f81b2804be06d2012f81de804be0f76012f81bb804be06ea012f80bf804be05ae012f82d8804be0d92012f8014804be115a012f815d804be148a012f8022804be128e012f8063804be1022012f8262804be0b92012f8011804be138603f68070c0ddc01c300ef0070c0d6401c303a10070c0d7c01c303790070c0ccc01c3032d0070c258c01c304910070c035c01c300cf0070c023401c3035d0070c0d8401c303650070c0da401c303750070c0b9401c303f90070c12fc01c309db0070c21b401c3039d0070c043c01c307810070c19c401c30a4b0070c24fc01c301590070c088c01c306fb0070c1ecc01c304f50070c0e0401c308e10070c22a401c3031d0070c0c8c01c300e10097c0854025f04290097c23d4025f080d0097c1d94025f01190097c050c0a2100e584b18039606f200e5824880396019e00e580298039606ee00e581ba8039613b600e580fe803960f0e00e580fa80396102200e581b1803960f0200e581b98039606ce00e580f280396018600e581b5803960b6200e583648039614fe00e582a3803960ad600e5840280396116200e5800f80752017b00cf005ec016c017b0059005ec0154017b0053005ec013c017b0359005ec0d74017b0361005ec0d94017b0369005ec0ef4017b07bb005ec0ddc017b0375005ec141c017b073d005ec1d24017b03f5005ec0dac017b0367005ec0d8c017b035f005ec0e84017b0787005ec1e04017b0603005ec0e74017b069b005ec0f9c017b05b1005ec1b24017b03c5005ec00a4017b03f7005ec22b4017b09c3005ec0aec017b0023005ec0114017b00c70320400e613b60039800a800e60a92003981ab800e610c60039851f800e606b2003981ae800e606c2003981b2800e606d2003981de800e605ce003984b1800e6030a0039801c802f60d8200bd8427802f606d600bd81b3802f606c600bd81af802f60e9e00bd81ad802f6073e00bd8343802f60b8a00bd8018802f600aa00bd8402802f60ba600bd8399818e200730015001cc218c0073052b001cc28fc00730375001cc0b94007303f9001cc1eec00730379001cc276c00730963001cc12440073004f001cc015400730057001cc0164007300cf001cc0354007300e5001cc02f4007301bd001cc072c007301cf001cc00e4025f04bb0097c180c025f00310097c1784025f058f0097c25ec025f05f90097c0f9c025f05af0097c27ac025f03450097c1f14076500bd84b1802f606f200bd8248802f607f200bd8173802f613b600bd805e804be06e2012f8098804be025e024b81568092e0976024b801a8092e0e66024b81cf8092e03aa024b81af8092e100a024b81b18092e1106024b81b580d9a026309630098c0de4026304910098c013c026300d50098c17e40263097b0098c0c44026300cf0098c0144026301850098c0dd4026302e50098c0fe4026309db0098c1cfc026300390098c0d8c026303670098c0dac02630a7f0098c151c026304fb0098c2014026303b90098c121c026304e900ea404be12c6012f81bc804be0922012f8027804be01aa012f82fc804be12f6012f8188804be017a012f8067804be00a2012f81ba804be05ca012f81fc804be13b6012f8098804be025e024b81af8092e06c6024b81b38092e06d6024b81fa8092e0af2024b82a38092e09f6024b84ae8092e100a024b81dc8092e090e024b827480752026309630098c0de4026304910098c013c026300d50098c17e40263097b0098c153c026300cf0098c015c026308630098c14ac026303750098c0b94026303f90098c0b9c026300790098c1b8c0263082f0098c24b4026304090098c21f4026303ad0098c01240263048f0098c00ac026303450098c1f1409e100e584b18039606f200e582488039600b200e5802b8039600aa00e5802780396002a00e5851f8039606ea00e581728039607f200e583dd8039613b600e58072804c6037a013180e4804c600720131825d804c60c0601318018804c61022013181f3804c603a201318015804c607d201318061804c6057a00448072c06bc01cb09630072c0de401cb04910072c035c01cb00cf0072c023401cb03750072c0b9401cb03f90072c12fc01cb02e70072c276c01cb01310072c0394049702ad0125c12ec049707330125c0e7c049704df0125c171c0497035f0125c2014049703630125c07ec049703670125c290406d5) (ReplayFast.packedGroup 4 0x2f612c600bd81bc802f6092200bd806a802f6019e00bd802d802f600b200bd802a802f6009e00bd84ed802f60a9200bd81ab802f610c600bd81ac802f606ba00bd81b0802f606ca00bd81b4802f606ea00bd8172802f607f200bd8173802f6017a00e180708099606e2026581888099612f6026582fc809960262026582f0809960b1e026583018099607ce026581258099604ca026d8402809b604da026f81b1809be06ce026f81b5809be0aca026f8440809be0f1a026f827d809be0ad6026f81808101a04db00530136c014404db03590136c0d7404db03610136c0d9404db03690136c0dd404db035f0136c0e8404db035b0136c18e404db09cb0136c006c04db06710136c1dac04db07810136c0ae404db02bf04564099606ea02658289809960d2a026582f180996005e04068125c258c049703790125c12440497097b0125c0354049700cf0125c0d640497035d0125c0d84049703650125c0da404970a7f0125c24bc049708670125c0dac049706710125c0d9c049703630125c0d7c049703a10125c1e040739013184b1804c606f201318248804c6009e0131806a804c60bf2013184bd804c6062201318067804c600b601318028804c606ea01318172804c607f2013184ed804c603fa013180ff804c60f0e013180fa804c60fb2013181b1804c60f02013181b3804c603ca013181b5804c6125e013182a3804c60f1a))
def a2 : List (Nat × Nat) := [(28,0x15503880f805601e40e004101d80bc03a018), (94,0x2e895503880f805602641000790380104076030017007402000a), (114,0x3b597443880fd0560264100079038010407603001700b003a010), (151,0xed65fa2e887102820fd07c02b015009004001e40e003e01e00ec0700300168074020007), (152,0xba21c4056026410007d03c81c008203b01700b003a010), (293,0x174438808003e81e40e006102080ec05c01d)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x781b68001e06ee000780778001e0caa000784b18001e06ea000781728001e06f2000782488001e05ce000783308001e032e000781968001e019e000780278001e06620007825f8001e0802000784ed8001e0642000784868001e07ba000783eb8001e07120007808d8001e05de000782cb8001e0cea000781cc8001e02e2000780b68001e000e016383378058e0c520163824f8058e02c609f6808dc0de402370331008dc0dd4023709f1008dc0e34023702e3008dc069c023706d7008dc11ec0237011b0132c064c0ebd01fd8028807f6009e01fd81ac807f606ba01fd81b0807f606ca01fd81b4807f606ea01fd800f807f6117e01fd8263807f60e6601fd8338807f6128a04c4807bc258c01ef0375007bc0b9401ef0379007bc124401ef02e7007bc198401ef00bd007bc0d7c01ef00d7007bc033c01ef008d007bc016c01ef0057007bc014c01ef0185007bc0cc401ef0359007bc0d7401ef0361007bc0d9401ef0369007bc0ef401ef03f9007bc12fc01ef0377007bc276c01ef0655007bc03bc01ef0131007bc172401ef0a4b007bc03dc03fb039d00fec153403fb05b100fec1b2403fb03f700fec00dc03fb03fd00fec0fc403fb04b900fec05bc03fb030500fec0e5403fb035100fec05d408f100f781bc803de12c600f781ba803de097e00f781fc803de05ca00f78248803de019e00f78046803de01ae00f78198803de05ce00f78330803de149600f780ac803de0ce200f781b6803de0caa00f781bb803de100600f78196803de00b200f7802b803de009e00f78200803de13b600f78190803de07ba00f783eb803de01ee01fd8177807f60b2e01fd84a2807f6073201fd80b8807f607ce01fd80ab807f60c5201fd8219807f60f4a01fd80d1807f60d960222807bc0ddc01ef032d007bc100401ef0379007bc0cc401ef0321007bc0f7401ef0389007bc03bc01ef0185007bc1eec01ef0375007bc131401ef04f3007bc27c401ef038d007bc031c01ef09eb007bc10b401ef01a7007bc1b5c01ef00fb007bc0f7c01ef019d007bc18a401ef0525007bc27cc01ef00f5007bc03dc03fb074102ef404c606ee01318077804c6035e013181af804c6065a013184b1804c606f201318248804c601ae01318067804c6011a01318029804c6030a01318198804c6030601318431804c60a56013181ac804c606ba013181b0804c606ca013181ba804c605ca013181fc804c6097e013184ed804c60d8e0131841b804c61022013182a6804c60b6201318364804c606e6013184a4804c6018601318304804c613d2013184f7804c60c4a01318303804c60766013180ce804c6014a01318187804c6042e0131843a804c60266013180c7804c60a4e01318361804c60c6e09e6805ec0d7c017b035b005ec258c017b0379005ec1244017b00d5005ec033c017b008d005ec016c017b0059005ec015c017b0053005ec0614017b0183005ec276c017b0549005ec0d5c017b0359005ec0d74017b0361005ec0d94017b0369005ec0ef4017b0375005ec0b94017b03f9005ec0ddc017b02e7005ec141c017b0749005ec0fd4017b06c7005ec22fc017b0837005ec1534017b05c7005ec16c4017b06c9005ec1954017b0805005ec03bc017b099f005ec145c017b039b005ec00dc017b0661005ec24bc017b03fd005ec0fc4017b04b9005ec05bc017b0305005ec0e54017b0351005ec05d4017b0023005ec11e4017b0525005ec1904017b09f1005ec0904017b0927005ec0b84017b0077005ec179c1409003984ed800e6002a003982a4800e606ae00398431800e6147e003981ac800e606ba003981b0800e606ca003981b4800e6077a003984b1800e6007200bd805e804c6036201318462804c60d820131806c804c6109e013181b5804c606ce013181b1804c606be013181d0804c606b6013181cf804c60b8a01318402804c60c7201318098807f6030e01fd801e821b20263001f0098c199c0263036b0098c0d9c026303630098c0d7c0263039f0098c0d640263035d0098c0d84026303650098c0da4026303bd0098c1484026303750098c0b94026303f90098c0de4026302e70098c258c026306870098c12ec0263004f0098c0144026300530098c126c026303e70098c006c0263076b0098c0d2c026302b90098c0afc026303950098c22b40263078104b2402f6007200bd800a802f607f200bd81bc802f613b600bd84b1802f6092200bd805e804c60b8a013180de804c60392013180df804c606b6013184a9804c60f02013181af804c60376013181b1804c612ae013181b580d9a017b0963005ec0de4017b0491005ec0354017b00cf005ec016c017b0051005ec013c017b0039005ec0054017b0a3f005ec0dd4017b02e5005ec0fe4017b09db005ec02f4026301870098c0384026300e50098c0dc4026303110098c25ec026305f90098c04c403fb024b00fec00f403fb086d00fec0d8c03fb036700fec0dac03fb056500fec151c03fb078d00fec13ec03fb07a100fec007c069100e5851f8039601c200e580c38039612c600e581bc80396092200e5806b80396019e00e5802880396009e00e581ba8039605ca00e584ed80396035e00e58072807f6007a01fd8436807f606c601fd81b3807f606d601fd853f807f60a8e01fd83a3807f60f4201fd8061807f6099201fd8392807f609f601fd8168807f6090204a28072c258c01cb03790072c124401cb00d70072c033c01cb00510072c013c01cb03750072c0b9401cb09db0072c07f401cb07870072c204401cb03630072c0dcc01cb03670072c030c01cb036b0072c29fc01cb05470072c201401cb01d50072c132401cb07250072c13ec01cb02d10072c1204094500e181ac8038606ba00e181b08038606ca00e181b48038613b600e18283803860e9200e181fa80386117200e181b58038606ce0362805ec258c017b0379005ec1244017b09db005ec02f401c304bb0070c07f401c307870070c04c401c303630070c080c01c303670070c039401c3036b0070c141c07e9) (ReplayFast.packedGroup 3 0x805007bc18e401ef08bf007bc1ccc01ef0671007bc172401ef09c90483400d606b2003581ae800d606c2003581b2800d606d2003581de800d606ee003584ed800d60452003581cd800d60d8e003584b081042000f00bd0003c0d7c000f035b0003c258c000f03790003c1244000f00d70003c033c000f008d0003c016c000f00570003c014c000f03310003c060c000f03590003c0d74000f03610003c0d94000f03690003c0ef4000f03750003c0b94000f03f90003c12fc000f03770003c0b9c000f09db0003c1984000f01fd0003c171c000f01310003c03dc000f06710003c1724000f0a4b0003c0084000f00350003c0d44000f0007008dc0e74023705b1008dc1b24023703f1008dc0c1407ed))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x780298001e00ae000780678001e01aa0007805e8001e03060007807b8001e006a0007806b8001e011a000781ba8001e05ca000781fc8001e097e000780d78001e14820006807bc0d7c01ef035b007bc276c01ef0549007bc0d5c01ef0863007bc0d6401ef035d007bc0d8401ef0365007bc0da401ef0375007bc0b9401ef02e7007bc258c01ef) (ReplayFast.packedGroup 0 0x780c28001e12c6000781bc8001e0922))))
def a3 : List (Nat × Nat) := [(3,0x6362e895503880fd07c02b413208003c81c008203b01800bc03a010), (26,0xed66362e887102f817809704a01c00ae05682000f20700300104060010), (28,0xaa81c407c02b00f207002080ec03a018), (94,0x3b518d8ba25540e202b413208003c81c008203b01800bc03a010), (112,0xed45d10e201c0082031), (114,0x3880fd056026410007903801040760310170074030010), (123,0x3b598d8ba25540e205041c209903c81c008203001780b003a010)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x780c18001e000e003b804a800ee0076009d8462802760d82009d806c80276109e009d81b58027606ce009d81b1802760742009d83c380276138a0750804ac0724012b080b00df400ee12c6003b81bc800ee0922003b806b800ee019e003b8028800ee009e003b80c1800ee14e2003b81ba800ee05ca003b81fc800ee13b6003b805e800ee030e003b8070800ee0076009581b18025606ce009581b5802560af20095853f802561016009581058025613a2009584028025603ae0095800f802560236009581b88025612f600958440802560b2a009584d080256013a056a801dc02f4007700e1001dc258c00770379001dc124400770183001dc29c400770359001dc0d7400770361001dc0d9400770369001dc0fe400770375001dc276c0077035f001dc0e8400770787001dc0d6c00770671001dc00ec012b0371004ac092c012b09cb004ac08a4012b080502e3400ee13b6003b8119800ee0fb2003b82e4800ee0ce2003b80c3800ee12c6003b81bc800ee0922003b8067800ee0306003b81de800ee097e003b81ba800ee05ce003b83db800ee0076009583d78025606e60095811180256115e009583258025607ee009584b380256012a00f7827b803de062a058c805ec258c017b0379005ec1244017b00d7005ec033c017b005b005ec014c017b0183005ec29c4017b03f9005ec0ddc017b0375005ec0b9c017b09db005ec16c4017b06c9005ec02f401ef0363007bc0d9c01ef036b007bc15e401ef0a7f007bc1e2401ef056b007bc202c01ef020b007bc201401ef01d7007bc007c01ef09a1007bc0d4401ef0747007bc0c1c01ef00c302d1402f612c600bd81bc802f6092200bd8029802f6019e00bd81ba802f6030600bd8538802f60d9200bd81bb802f60b6200bd81ac802f606ba00bd81b0802f606ca00bd81b4802f6077a00bd81fc802f613b600bd81af802f6074200bd83c3802f606b600bd8338802f60e9200bd82e4802f607ee00bd801d802f606e200bd8125802f6139600bd8114802f6100a05c6801dc258c00770379001dc1244007709db001dc152400770357001dc218c007703bd001dc148400770375001dc0b94007703f9001dc12fc007702e7001dc06bc0077003b005ec08a4017b09c5005ec2014017b00c3005ec18e4017b001f0458400ee0ce2003b806b800ee019e003b8046800ee00b6003b8028800ee009e003b81bc800ee0662003b8431800ee0a56003b81ba800ee0cc2003b8525800ee007600bd831c802f6131a00bd8339802f610ee00bd84a2802f6099600bd800d802f6103603cc801dc0de400770159001dc1a0c0077019f001dc044400770667001dc0ddc0077032d001dc0cc400770401001dc200c007706d7001dc1bec00770101001dc00ec017b0945005ec132c017b0381005ec1614017b033f005ec2154017b07df0219400ee06f2003b8088800ee06ee003b8196800ee0662003b8200800ee06ea003b8260800ee13e2003b83e6800ee034e003b848b800ee10ae08588003c00e4000f01830003c0054000f0a3f0003c0d64000f035d0003c0d84000f03650003c0da4000f03bd0003c276c000f09630003c001c007706c1001dc213c0077036b001dc0d9c00770363001dc0d7c0077035b001dc17140077003b005ec0384017b084b005ec1edc1091003b8431800ee13b6003b82a4800ee06ae003b81af800ee06b6003b8402800ee0c72003b81ac800ee06ba003b81b0800ee06ca003b81b4800ee06ea003b8172800ee05ce003b84b1800ee0d0e003b845f800ee01ee07488003c00e4000f00150003c28fc000f03f90003c12fc000f03790003c0ddc000f03750003c276c000f09630003c1244000f00530003c033c000f0007001dc1714007701c9001dc0d6c00770953001dc1b1c0077035f001dc06ec00770363001dc009c007705b1001dc1b2400770367001dc0dac00770a7f001dc24d40077093300e34001e12c6000781bc8001e09220007806b8001e01aa000780678001e00b6000780288001e009e000780c28001e13b6000782a48001e06ae000781ba8001e05ca000781fc8001e000e003b80c3800ee007600bd8070802f6017a013181b1804c606ce013181b5804c60aca013182bc804c614fe01318363804c60a8e01318402804c613a2013182e0804c6003e0131808d804c606e201318188804c612f6013182fc804c60f1a013181a4813ea02370579008dc0de4023701af008dc051c02370937008dc1d1c02370193008dc1f4c02370725008dc128c023702d10270402f601c200bd80c3802f612c600bd81bc802f6092200bd806b802f601aa00bd8028802f6009e00bd8198802f6030600bd81ac802f606ba00bd81b0802f606ca00bd81b4802f606ee00bd84ed802f60f1600bd8345802f60ce200bd8190802f60f5200bd824a802f60d5200bd8089802f60dda00bd8450802f60c3e00bd8472802f6034200bd80b6802f60e5e00bd81b8802f60f6e00bd8486802f606e600bd80ee802f6099200bd8392802f60d2e00bd816881312000f09630003c0de4000f04910003c0354000f00cf0003c016c000f00590003c0144000f004f0003c276c000f05490003c0d5c000f03750003c0b94000f03f90003c001c017b0363005ec0d9c017b036b005ec1594017b0579005ec29fc017b06c7005ec151c017b0805005ec02f402370311008dc25ec023705f9008dc1e34023704fb008dc0bd4023703b9008dc101c023704e9008dc009c0b8100bd84b1802f606f200bd8248802f6019e00bd853f802f60a8e00bd8319802f607ea00bd806b802f600ae00bd825f802f606ee00bd81ba802f605ce00bd83a3802f6126600bd8304802f60e4600bd82e0802f60cd200bd8399802f6059e07068003c258c000f03790003c1244000f00d50003c033c000f00590003c015c000f00530003c013c000f01850003c060c000f03750003c0b94000f02e70003c0d7c000f00bd0003c03dc000f00350003c1984000f0007008dc0dc4023705f9008dc24bc02370a65008dc20dc0ce1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x5b001dc015c00770055001dc0144007700dd001dc271c00770359001dc0d7400770361001dc0d9400770369001dc100400770379001dc0ddc0077032d001dc00e40077035f001dc0d8c00770367001dc0dac007703f5001dc25dc00770959001dc141c00770a69001dc151c00770373001dc19840077099b001dc2104007709b9001dc1944007704d9001dc0dc400770159001dc0254007701e5001dc00ec013b00e7004ec0754013b097f004ec007c013b04c704cb402560aca009581fa80256077e009584df8025607a2009580118261a007700ef001dc1594007703f5001dc0794007700e7001dc00ec012b056b004ac20e4012b0199004ac0d1c012b087f004ac07e4012b013d004ac1f540865003b80cf800ee0ada003b80be81f3a007303f9001cc258c007302e7001cc0dd4007302e5001cc12fc007303e1001cc016400730057001cc01540073004f001cc271c00730359001cc0d7400730361001cc0d9400730369001cc1eec00730379001cc0ddc007309db001cc0d6c0073039f001cc0efc007306e1001cc00c400730603001cc228c00730733001cc00ac007303e9001cc171c0073056d001cc1d840073050d001cc05bc007302bd001cc1954007300ef001cc15ac007301a3001cc185c00730395001cc01140073013d001cc11e4007301a9001cc04a408650007800a8001e147e000781ac8001e06ba000781b08001e06ca000781b48001e077a000782908001e13b6000784b18001e0072) (ReplayFast.packedGroup 1 0x7701a5001dc12fc007709db001dc061400770439001dc0fe400770963001dc0b9c00770375001dc0b94007703e1001dc035c007700cf001dc03040077))))
def a4 : List (Nat × Nat) := [(3,0x5540e203e00f207002080ec03a018), (28,0x2fd1744aa81c405602640e204101d80bc03a010), (29,0x5d12aa07101f00ac04c81e40e204101d80bc03a010), (74,0x35885e027412c07c02000f207103301840a803e01e00ec07003701800bc05a01d)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x85832980216004609b28017c0ddc005f00ef0017c0cb4005f01050017c039c005f06db0017c23dc01b1000f801d8003e07f2000f84b18003e05ce000f81ba8003e05ca000f825f8003e000e000f81f08003e019e000f802c8003e00aa000f80278003e01ba000f84e38003e13b6000f800a8003e0a92000f81ab8003e10c6000f851f8003e06b2000f83dd8003e06be000f81d08003e06b6000f81cf8003e0976000f83018003e07ce000f80938003e001e002f8042800be0176002f8207800be018a002f80178043e0622010f80228043e045e010f800d8043e100a05c6805dc199c01770a3f005dc0e7c0177035b005dc0fe401770963005dc0b9c01770375005dc0b94017704bf005dc0f8401770059005dc015401770053005dc0144017700dd005dc271c017701a5005dc0d640177035d005dc0d8401770365005dc0da4017707bb005dc26ec01770805005dc26c401770639005dc007c0177001b005dc1dac0177034b005dc05bc017702bf005dc0ae401770395005dc0114017708ad005dc04c40177030d005dc030c01770669005dc145c017709cb005dc265412e9008581fc8021612c6008581738021606ea0085817280216097e008581f08021601ae0085806a80216019e008580608021600b60085802a8021600a20085806e80216138e008584ed802160a92008581ab802161042008582c8802160c020085817080216045e00858402802160c720085800d8021609d20085824280212001f09c70007c0fe4001f09630007c0b9c001f03750007c0b94001f04bf0007c0f84001f00550007c013c001f06030007c28fc001f03590007c0e84001f035f0007c0ddc001f032d0007c0354001f00cf0007c0304001f00dd0007c276c001f05490007c0d5c001f035d0007c0d84001f03650007c0da4001f01970007c1984001f099b0007c20d4001f011b0007c0dc4001f05bd0007c08ec001f086d0007c0e74001f05070007c039c001f010f0007c0274001f01470007c1bbc001f0a490007c145c001f000f005dc025c017706f9005dc0c4c017702dd005dc120c01770457005dc129c017700c3005dc11c4017703f3005dc02ec05d1014782068051e081e014782798051e05c605968093c001c024f09c70093c0fe4024f09630093c0b9c024f03750093c0b94024f04bf0093c0f84024f00550093c013c024f0a3f0093c0d7c024f039f0093c180c024f04bb0093c0f9c024f003b0093c0d64024f03a10093c199c024f035b0093c0304024f005b0093c0164024f00530093c0144024f00dd0093c0694024f09db0093c0054024f05490093c0d5c024f08630093c0d74024f03610093c0d94024f03690093c1eec024f01770093c049c028f063900a3c007c028f001b00a3c1db4028f04e900a3c0d2c028f016f00a3c0afc028f02b900a3c0fac028f004500a3c22b4028f00c500a3c030c028f012900a3c0214028f09bb00a3c051c02ab097300aac04c407290085800f80216069600858523802161366008584438021601a60085800780216013e0085848280216010a046c80a3c0dd4028f03f900a3c258c028f02e700a3c0b94028f04bf00a3c0f84028f005900a3c1eec028f004500a3c0314028f01a900a3c271c028f09bb00a3c145c028f07b504a3404c60332013181e7804c60fa2013180c08124a025300590094c1eec025303750094c0114025301a90094c0144025304e90094c06540253001f0094c0d2c025306670094c0de4025306610094c13ac025305590094c1904025303950094c251c0253014d0094c05640865012781bc8049e0666012780038049e138e012781fc8049e12c6012781738049e06ea012781728049e097e012781f08049e00aa012780278049e0c060127825d8049e07ce0127851f8049e06b2012781d08049e0cce012781af8049e01ae012780678049e00b20127806e8049e002a012781ae8049e06c2012781b28049e06d2012783dd8049e0802012781bb8049e13b6012784028049e1006012780778049e0236012781ce8049e0db6012780d48049e01ee01278093804a6137601298047804a6081e01298017804a6034e01298022804a60bb601298160804a60d66012981c0804a609520129808b804a6034604928093c06a4024f03790093c0ccc024f08210093c1644024f0a470093c08c4024f02e10093c003c024f00d90093c12ac024f021d0093c172c042500f78067803de06b200f781d0803de06ee00f78077803de06be00f781ce803de0db600f780d4803de091200f7802a803de009e00f78301803de01ae00f78060803de011a00f7802d803de06ba00f781b0803de06ca00f781b4803de06ea00f78330803de133600f7807b8049e137e012780118049e01a6012784dc826da01a700d30093c00cc06a100f781ac803de06ba00f781b0803de06d600f7807b80dfa023700dd008dc271c023703f9008dc258c023702e7008dc0dd4023702e5008dc12fc023703e1008dc05fc0237066b04de403de06ee00f78077803de06b200f781d0803de0cce00f78401803de06f200f78199803de06be00f78196803de06ba00f781b0803de06ca00f781ba803de10da00f781ce803de021e00f7836d803de01ce00f7847b803de035200f7804e803de01b200f7807b8046e0336011b80478046e0ace011b83e58046e072a011b808c81fca01ef0489007bc0ccc01ef0369007bc145c01ef0373007bc02f401ef04a1007bc19a401ef0395007bc139c01ef00ed007bc1fcc01ef0195007bc049c0a4900d983338036606f200d981bb8036606ea00d980aa80366113e00d983e58036601fe07bc805ec0dcc017b09e9005ec27bc0989009d80cf802760b22009d80bd82032007703f9001dc258c007702e7001dc0dd4007702e5001dc12fc00770007001dc0f8400770057001dc0154007709c7001dc005400770a3f001dc276c0077003b004ec1714013b01bd004ec0d6c013b03bf004ec1b84013b0031004ec0d7c013b08a3004ec0d8c013b002b004ec0d9c013b056d004ec15ac06d5) (ReplayFast.packedGroup 3 0x12780208049e018e012780f28049e0db6012780948049e01de01d48087c199c021f03670087c0dac021f03f50087c141c021f03750087c0fe4021f09630087c0b9c021f02e50087c12fc021f03e10087c2104021f03710087c0374021f06610087c26e4021f01970087c1594021f03770087c0cb4021f00d70087c033c021f01a50087c0de4021f09db0087c0bf4021f019f0087c2114021f01590087c0214021f01e50087c0414021f00e70087c2034021f08f70087c23d4021f03230087c21fc021f04330087c2404021f019504a74021612c6008581ba8021605ca0085806e8021607f20085817380216097e008581f0802160cc2008580678021601820085802d80216138e00858390802160142))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x10f81b58043e07ea010f82838043e06ea010f81fc8043e12c6010f81738043e05ca010f825f8043e07c2010f84208043e06e2010f84e38043e01ba010f81b48043e1336010f826c8043e0cc2010f84dc8043e0aca010f80678043e13b6010f82a48043e06ae010f81bb8043e03ea010f80878049e07a20127837c8049e0e1a012780d48049e0086) (ReplayFast.packedGroup 0 0x43e06ce))))
def a5 : List (Nat × Nat) := [(7,0x18d8aa81c407c02b013207902080ec03a018), (23,0x1c407f83241780af054828413e099), (29,0xaa81c407c02b00f204101d80bc03a018), (66,0x1ac43880f803c81c40d606102080ec05201d), (78,0x9603241700b7054829811007103580ec06002d), (93,0xbf45a70e202bc15809903c81c40d4066030010407602e0110074030007), (94,0x1dace046af0bf05e02c00fe07e830017808003c81840a803e01d80e006e020), (105,0x9d01ac0b603e01e00ec05a01a), (108,0xe203fc1ee0e405e02bc14209f), (123,0x18d8ba21c40a083f41f00c004f8264100079038818407c03c01d80e006002e01680a004001d), (135,0x1a1ccbe1c407c02b0132079038818408203b01700b003a010), (141,0x2e887101f00e003c81c408202e01680a403a018), (152,0x4b019e0be05782a411c07103280f006002d), (163,0x70235785e023808003c81c40ce06101d80dc04001d)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x36700e1c0dac038703f500e1c2564038709b900e1c03140387050700e1c29a4038701bb00e1c0dcc0387065100e1c0564038701fd00e1c20e40387056b00e1c0d1c0387082500e1c0664038706f900e1c0714038701c30109c031c042707d503d3407f6064201fd81bb807f6065601fd84ed807f60b8a01fd81ad807f606be01fd81b1807f606ce01fd81b5807f606f201fd8198807f607f201fd84b1807f605ce01fd81ba807f605ca01fd825f807f607c201fd802b807f600a201fd84e3807f6080201fd80cf807f60ada01fd80be807f6007e01fd8406807f6025201fd8357807f6037201fd8089807f601f2012a804bc258c012f0375004bc0b94012f09c7004bc0fe4012f02e7004bc12fc012f03e1004bc0374012f0359004bc0d74012f0361004bc0d94012f0369004bc266c012f0661004bc035c012f00cf004bc0304012f0057004bc0144012f09db004bc1524012f0357004bc0ddc012f009700fec0d8c03fb036700fec136403fb036b00fec0fd403fb095900fec26e403fb00c500fec141c03fb0a6900fec0dcc03fb01fd0109c20e40427056b0109c0d1c042708250109c0664042706f90109c135c042704d50109c031c042707d503d3407f60ca201fd82b2807f607ea01fd81bb807f6065a01fd8200807f606ea01fd80cf807f60b3a01fd82b6807f602de01fd80be807f6007e01fd8094807f602aa01fd82e0807f601de01fd8093807f6024a01fd848b821fa02ab0321001d4025e12c6009781ba8025e05ca009784e38025e07f2009781738025e097e009781f08025e01ba009781ac8025e06ba009781b08025e06ca009781b48025e1336009783308025e01aa009780678025e0182009780278025e06f2009781bb8025e06be009781ad8025e02aa009780fe8025e0642009781098025e011e0097810b8025e0436009780cc8025e012e022381a38088e104a022380628088e072a022381c38088e06d6022382ea8088e06fe022383ee800ea018b03f50062c2104018b037102834023e011e00c580628088e028e022381ff8088e06e20506810dc218c0437052b010dc0dd404370517010dc0dc4043706e304954085e01ba021781de8085e0a42021781ba8085e12c6021783668085e0a0e0217828b8085e10ce0217837c8085e018605cc8109c0c84042703f90109c258c042702e70109c0dd4042702e50109c12fc042703e10109c033c042700570109c01440427004f0109c0374042709c70109c276c042705490109c0d5c042708630109c0d94042703770109c084c042f0639010bc007c042f0733010bc131c042f02cf010bc241c042f0945010bc113c042f0697010bc128c042f01a7010bc265c042f016d010bc0e1c042f019302ba4084e06ee021381968084e0802021381bc8084e0662021381908084e07ba021384b18084e06ea021381728084e138e021381fc8084e05ce0213825f8084e07c20213806e8084e06ca021381b48084e1336021383308084e01ae021380678084e01820213802b8084e13b6021382a48084e06ae0213832a8084e02c60213810b8084e06fe021383ec8084e06d6021381fa8084e13720213841c8084e0a0e021385348084e07a2021381a38084e06e6021380cc8084e09ae021380ac8084e10fe080680fec0d7c03fb018500fec258c03fb037500fec0b9403fb00dd00fec0fe403fb02e700fec12fc03fb03e100fec198403fb00cf00fec016403fb005300fec013c03fb09c700fec0e7403fb054d00fec269c03fb072100fec19ac03fb040700fec0b7c03fb059704be4058e06ee016381968058e12c6016381ba8058e05ca0163806e8058e07f2016381738058e097e016381f08058e0cc2016381bc8058e06620163806b8058e019e0163802b8058e009e016384e38058e034a016382008058e0642016384868058e01ce016381ee8058e092e016383fe8058e14520163820d8058e0dae016380b68058e0f9a016384ea8058e0cea016380c68058e02e2016381948058e0c82016382628058e0cba016385348058e0326016383af80dca02ab035b00aac0ddc02ab032d00aac258c02ab037500aac0b9402ab09c700aac0fe402ab02e700aac12fc02ab03e100aac037402ab035900aac0d7402ab036100aac0d9402ab036900aac266c02ab066100aac065c02ab037900aac0cc402ab00d700aac015c02ab005100aac100402ab09db00aac067c02ab06e500aac208402ab059d00aac15b402ab003700aac0e7402ab016f00aac05f402ab003f00aac0c8402ab003b00aac0dfc02ab021b00aac0dac02ab012900aac220c02ab05c700aac0f74024d0129841f813a2024f06510093c0ddc024f032d0093c1004024f03790093c03bc024f07d70093c0494024f05250093c055c024f00fb03e6400ee065a003b807382032001f03f90007c258c001f02e70007c0dd4001f02e50007c12fc001f00070007c0f84001f00cf0007c0154001f004f0007c0374001f09c70007c0694001f00150007c28fc001f03590007c0d74001f03610007c0d94001f03690007c276c001f003b0007c003c024f05c50093c06f4024f035b0093c180c024f035f0093c0d8c024f03670093c0dac024f09b10093c071c024f06610093c266c024f09b90093c26dc024f02fd0093c1644024f09bf0093c0b7c0b2d000f801d8003e000e000f806e8003e138e000f81fc8003e12c6000f81738003e06ea000f81728003e097e000f81f08003e034a000f800a8003e13b6000f80078049e06c6012781b38049e06d6012780878049e0a8e012784028049e1362012784b980752021f03670087c0dac021f03f50087c141c021f05650087c0ddc021f032d0087c0fe4021f09630087c0b9c021f03750087c0b94021f04bf0087c0f84021f00550087c013c021f00dd0087c271c021f0a3f0087c0d64021f035d0087c0d84021f03650087c0da4021f01970087c1984021f099b0087c26e4021f08410087c1364021f03710087c043c024f06030093c26f4024f09b70093c039c024f009d0093c04141369) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x6d8173801b606ea006d8172801b6097e006d81f0801b601ae006d806e801b61042006d8330801b60306006d806a801b6019e006d8060801b600b6006d84e3801b606b2006d81bc801b60742006d852c801b60e42006d8050801b6125e006d80368070e136601c380ba8070e004601c383418070e0c8201c381b98070e02b20370804bc258c012f0375004bc0b94012f0007004bc271c012f03f9004bc0b9c012f04bf004bc0f84012f00dd004bc28fc012f0359004bc0d74012f0361004bc0d94012f0369004bc266c012f0661004bc003c012f00d7004bc033c012f00c1004bc015c012f0015004bc0de4012f0377004bc276c012f009700e1c1714038701c100e1c0d6c0387035f00e1c0d8c0387) (ReplayFast.packedGroup 2 0x20f03790083c0564020f06510083c0ddc020f032d0083c0cc4020f04010083c0c84020f00e70083c0554020f03dd0083c125c020f010700e1c1f74038707fd00e1c0cfc0387075900e1c172c0387058500e1c1d7c03870a2900e1c1aa40387042b00e1c03f40255006d81fc801b612c6))))
def a6 : List (Nat × Nat) := [(7,0x5540e203e015807902080ec03a018), (29,0x3a81920b70548298148099), (54,0x6362e8969c3880ad03c81c40d606102080ec05c01d), (71,0xd5e17808e03f0100079038819c0c203b01c00dc04001d), (75,0xaa81c407c01e40c204101d80bc03a018), (98,0x35885041f80790308104076037), (131,0x3880ff07e83a81c00c905682a4138099), (135,0xcbe1c407c02b0132079038818408203b0170074030010), (147,0x7101fe0d4053027c13208e), (148,0xd6211e030815007c03b010007c03a016), (170,0x3a81920b705682a414c099), (177,0x357969c3880fd06482b415209f04c81e40e206102080ec05e01d), (267,0x6af0e205f02f00fe07e01e40e206a03301840a8041), (269,0x6af2aa07102f817807e01e40d406603201840a801d)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x821004fc26cc013f0175004fc007c013f0683004fc171c013f0159004fc20140461002d851f800b613b6002d8063800b606d6002d81b3800b606c6002d81af800b606b6002d82e2800b6018e002d81b5800b606ce002d81b1800b606be002d81ad800b607f2002d84b1800b605ce002d81ba800b605ca002d825f800b607c2002d802c800b601ba002d84e3800b613b6002d82a4800b606ae002d8431800b606b2002d81ae800b606c2002d81b2800b606d2002d804f800b602ae002d8109800b6100a002d831c800b6003e002d84b7800b60e66002d8483800b60616002d8188800b60626002d81b8800b60a2e002d84c9800b6005a071e8109c0fe4042709630109c0b9c042703750109c0b94042704bf0109c0f84042700d50109c013c042700dd0109c276c0427022b0109c08bc042707d90109c25ec042705f904c04055e018e015781b58055e06ce015781b18055e06be015780c28055e07f2015784b18055e05ce015781ba8055e05ca0157825f8055e07c2015780678055e00ae015780298055e01ba015784e38055e06b2015781ae8055e06c2015781b28055e06d2015781bc8055e06ee015780ab8084e12be021384bc8084e073a0213849d8084e0bee037280abc031c02af036b00abc0d9c02af036300abc0d7c02af035b00abc0fe402af096300abc0b9c02af037500abc0b9402af04bf00abc0f8402af00d700abc033c02af005700abc013c02af00dd00abc271c02af09db00abc152402af035700abc218c02af036500abc0da402af032100abc084c02af037f00abc16b402af039500abc055c044706390111c007c044707330111c0b3c044709070111c113c044706970111c1134044701a70111c05b4044703870111c064c0ae9015784cc8055e06ee015781968055e0802015781bc8055e0662015781908055e07ba015781de8055e06ea015784028055e09a6015784d18055e03fa015781778055e0f4a015781cc8055e0b0a015780ab8088e13e602238375818da042703770109c0cb4042704010109c0de4042703310109c0c84042703dd0109c031c0427036b0109c0d9c042703630109c0d7c0427035b0109c0fe4042709630109c0b9c042703750109c0b94042704bf0109c0f84042700d70109c033c042700570109c013c042700dd0109c271c042701a50109c0da4042703bd0109c276c042700e70109c125c042707fd0109c084c044705c70111c1954044708050111c2434044701fd0111c28a4044701590111c106c044706d70111c04ac0447016d0111c2754044701750111c05c4089d021380278084e003e021383998084e059e021382278084e0d2e021380b68084e13f2038680fec0e6c03fb0a6901184027e06d6009f81b38027e06c6009f81af8027e06b6009f81bc8027e0662009f81fc8027e12c6009f81738027e06ea009f81728027e097e009f81f08027e019e009f802b8027e01ba009f84e38027e06b2009f81ae8027e06c2009f82008027e06ee009f80cf8027e0dca009f82b68027e073a009f80be8027e0082009f80aa8027e013e01fd81bf807f6063e01fd8255807f6034e06288063c0374018f09c70063c0694018f097702a34027e06ee009f81ba8027e07f2009f84b18027e05ce009f81728027e097e009f81f08027e00ae009f84e38027e0ada009f80208027e065a009f81bc8027e0662009f80678027e0182009f802d8027e01ba009f81b28027e0802009f84ed8027e06d6009f81bf8027e0b5a009f82558027e013e00c781ca8031e034e00c784d98031e0b0a00c780ba8031e003e00c784f98171a012f000f004bc0fe4012f0963004bc0b9c012f0375004bc0b94012f04bf004bc001c012f03e1004bc033c012f0053004bc0374012f09c7004bc0054012f0a3f004bc0ddc012f09db004bc025c018f00c700fec171403fb01bf00fec0d6c03fb077500fec0d7c03fb01bb00fec0d8c03fb066b00fec16c403fb036700fec0dac03fb008502b54031e12c600c781ba8031e05ca00c784e38031e07f200c781738031e097e00c781f08031e01ba00c781ac8031e06ba00c781b08031e06ca00c781b48031e133600c783308031e019e00c780608031e011a00c780278031e06f200c780fe8031e042600c781b18031e06ce00c7826c8031e06d600c781fa8031e137200c780628031e107200c782b58031e0a0e00c784128031e033200c7837c8031e062600c7826a8031e035200c780638088e139e0223822d8088e09f6022383288088e02b2022380c78088e00e6022382cb8088e0abe022380b88088e09ae022385018201a042709630109c0dd4042702e50109c271c042703f90109c0b9c042704bf0109c0f84042700dd0109c0d640427035d0109c0d84042703650109c0da40427099b0109c1984042703790109c0cc4042701830109c035c042700d50109c033c0427008d0109c014c042700510109c0ddc042709db0109c0d7c042703a10109c29640427035b0109c21e40427066b0109c16c40427092f0109c21bc042709a50109c15ac042705170109c02f4042706730109c0dac042705c70109c070c06fd01fd84b1807f606ea01fd8172807f6138e01fd81fc807f605ce01fd825f807f607c201fd806e807f606b201fd81ae807f606c201fd81b2807f606d201fd84cd807f60cc201fd80cb807f601ae01fd8067807f6011a01fd802d807f600a201fd8027807f6034a01fd84ed807f60a9201fd81ab807f610c601fd8295807f606f201fd80bb807f605fa01fd80cf807f600da01fd81b1807f606ce01fd826c807f606d601fd8062807f6010a01fd8422807f602b201fd8083807f609ba01fd80f3807f60d0601fd80ba807f6038601fd831c807f6131601fd8263807f6025201fd841f807f609f601fd800d807f60b4201fd84a2807f6099603cc80e1c0de40387015900e1c1a0c0387011100e1c19440387037700e1c0cb40387033100e1c200c038700ef00e1c1bec038706d700e1c03fc0387076500e1c149c0387085900e1c1aa40387091700e1c042c024d) (ReplayFast.packedGroup 3 0x5490090c0d5c024303770090c0fd4024305470090c141c024308050090c25cc0243095b0090c1e8c024305c10090c048403ad009f80c18027e07f2009f84b18027e05ce009f81ba8027e05ca009f825f8027e07c2009f806b8027e019e009f80608027e00b6009f802c8027e00a6009f80288027e01ba009f84e38027e13b6009f82a48027e06ae009f81ac8027e06ba009f81b08027e06ca009f81b48027e06ee009f80bb8027e06be009f81d08027e14b2009f81ad8027e0eea009f80508027e10f2009f83358027e0b62009f83448027e013e015784e08055e0a2e015784028055e1276015784638055e128e0157831c8055e0eda015781b98055e062a015780148055e099209ae804fc0de4013f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9f81b28027e06d2009f81bb8027e0242009f81b58027e06ce009f81b18027e06be009f852c8027e013e00a181ad802860142015782d88055e0426015784028055e0c720157800f8055e1366015784d28055e1396086e8090c0374024309c70090c0fe4024309630090c0b9c024303750090c0b94024304bf0090c0f84024301a50090c276c0243) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x9f81ba8027e05ca009f825f8027e07c2009f80678027e0182009f802d8027e00a6009f806e8027e138e009f84ed8027e0a92009f81ab8027e06b2009f81ae8027e06c2) (ReplayFast.packedGroup 0 0x9f80c18027e07f2009f84b18027e05ce))))))
def a7 : List (Nat × Nat) := [(22,0x2aa071015a079038818008203b0178074030010), (75,0x5540e203e00f206102080ec03a018), (79,0xba21c407c02b4132079038818008203b017008803a010), (99,0x1ac4388079038818008202f), (225,0x1c407f83f41920c005782b413e099), (254,0x6ed0e205f82f012e07f038012008003c81c40c003e01c00c005e010), (265,0x1abc3880fc07001e40e206002080ec03a010)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x37b004fc1cf4013f0507004fc0ef4013f09db004fc100c013f0517004fc15c4013f019b004fc17f4013f0219004fc28a4013f07fd004fc011c013f06d7004fc106c013f0717004fc1f34013f016d004fc19d40981009784e38025e0a0e0097825f8025e0efa009784d48025e05a2053c8017c0de4005f03310017c0fe4005f09630017c0b9c005f03750017c0b94005f04bf0017c0f84005f00570017c271c005f037b0017c141c005f03770017c0cb4005f04010017c276c005f019f0017c1b94005f059d0017c15b4005f06090017c07c4005f016f0017c05f4005f023f0017c0c84005f01550017c0f74005f09d30017c049c03bd002d81fc800b612c6002d8173800b606ea002d8172800b6097e002d8007800b607c2002d802a800b6009e002d84e3800b6034a002d81bd800b60a0e002d81fa800b606d6002d81b3800b606c6002d81af800b606b2002d81ae800b606c2002d81b2800b606d2002d81de800b60a42002d81bc800b606ee002d84ed800b60402002d801c800b60976002d8301800b6041e002d81f3800b60cce002d80b3800b6005a002f80d8800be109e002f8423800be1206002f83a8800be100a002f80ac800be0666002f83da800be0c4e002f844f800be0cc6034c8016c199c005b09db0016c0804005b03f90016c258c005b02e70016c0dd4005b02e50016c12fc005b03e10016c0354005b00c10016c016c005b00590016c0154005b00530016c0144005b09c70016c0dec005b05070016c0fd4005b036b0016c0d9c005b03630016c0d7c005b035b0016c1524005b03570016c0d64005b035d0016c0d84005b03650016c0da4005b07bb0016c05dc005b002d0017c08b4005f08050017c22d4005f001f0017c006c005f076d0017c0d2c005f04e90017c05bc005f02b90017c0afc005f02250017c0654005f08ad0017c0114005f01310017c06a4005f002f004bc145c012f02ff004bc0f2c012f00c9004bc115c012f023f004bc02b4012f07b5011e400be06f2002f8300800be10be002f811e800be0eba023e8016c276c005b02010016c0fe4005b09630016c0b9c005b03750016c0b94005b04bf0016c0f84005b00d50016c0154005b00530016c0144005b004f0016c271c005b03590016c0d74005b03610016c0d94005b03690016c0de4005b002d0017c00cc005f00970017c00bc013f0333004fc08f4013f05fb04d54025e06f6009782838025e07ea009781b58025e06ce009781b18025e06be009781ac8025e06ba009781b08025e06ca009781b48025e0e7a009781de8025e03e20097834d8025e0d3a009780148117a0067037b0019c141c006703f50019c0dac006703670019c0d8c0067035f0019c0d6c006705490019c0d5c006701770019c22d4006706590019c006c0ce5002f81bb800be020a002f8333800be07f2002f84b1800be05ce002f81ba800be05ca002f825f800be07c2002f806b800be00aa002f84e3800be06f6002f81bc800be13b6002f8401800be01de002f836d800be0352002f8017800ce0a2e003380cc800ce079e0033806c800ce030200338024800ce047e003383f9800ce06a602248017c0ddc005f00ef0017c1b6c005f04bf0017c199c005f08030017c0fe4005f09630017c0b9c005f03750017c0b94005f03e10017c035c005f00c10017c013c005f09c70017c0de4005f09db0017c00cc005f093f0017c00bc012f0225004bc1c6c0431003380cd800ce0352003381bd800ce0a0e00338173800ce13b6003384b1800ce047e003381da800ce0826003381e9800ce09820033802581c5a005b09db0016c0804005b03f90016c258c005b02e70016c0dd4005b02e50016c12fc005b03e10016c0154005b004f0016c271c005b037b0016c141c005b03f50016c0dac005b03670016c0d8c005b035f0016c0d64005b035d0016c0d84005b03650016c0da4005b03770016c0bf4005b019f0016c1644005b00a90016c05ec005b02df0016c1a6c005b05970016c0414005b098d0016c00ec005b01df0016c0864005b00ef0016c25a4005b00b10016c1da4005b093f01124003e06f6000f82838003e07ea000f81b58003e06ce000f81b18003e06be000f81ad8003e0a56000f81ac8003e06ba000f81b08003e06ca000f81b48003e077a000f81ba8003e05ca000f81fc8003e0f76000f81738003e02ee000f84ed8003e12c6000f811a8003e01c2000f84788003e11da000f83438003e041e000f83c38003e00a2000f80298003e00aa000f802c8003e01aa000f84058003e0f02000f825d8003e03e2000f834d8003e07ce000f80148003e0e3a000f822f8003e115a000f82578003e02d2000f815d8003e111a000f80228003e0eda000f84028003e109e000f8007800b6047a002d8300800b60bc205168007c0ddc001f09db0007c08d4001f08f10007c083c001f04010007c199c001f00ef0007c0cb4001f01a90007c0494001f010d0007c2014001f022d0007c0d64001f035d0007c0d84001f03650007c0da4001f03bd0007c213c001f02190007c1e04001f080b0007c0dec001f05070007c0fd4001f036b0007c0d9c001f03630007c1e1c001f09630007c0b9c001f00e10007c1a1c001f035f0007c1cf4001f02390007c0dbc001f03750007c0b94001f03f90007c1eec001f03790007c2044001f023f0007c032c001f000f0016c145c005b03910016c160c005b01190016c05c4005b06d70016c1d940851000f834d8003e01ae000f802d8003e00aa000f83dd8003e06ea000f817e8003e1386000f80198003e1086000f82058003e0046000f83c28003e0a3e000f80538003e0756000f80408003e08de065a8003c0054000f08630003c28fc000f03750003c0b94000f03f90003c12fc000f03770003c0b9c000f09db0003c258c000f00070007c0f84001f09c70007c0374001f000f0016c025c005b002d004fc027c014305c50050c06fc014301c70050c0d6c014307750050c0d7c014301bb0050c0d8c014303670050c0dac014303f50050c256c0a0d) (ReplayFast.packedGroup 3 0x963004fc0b9c013f0375004fc0b94013f04bf004fc0f84013f00c1004fc013c013f09c7004fc0694013f073d004fc0ddc013f032d004fc0ef4013f07bb004fc1004013f0321004fc2434013f03dd004fc027c014f00a10053c0864014f00670053c25c4014f08fd0053c0894014f01710053c1e940c5100a181bb80286065a00a182008028606f200a1819880286064200a181ee8028602b200a183288028602ee00a1807380286020e00a1808a80286028a00a1836b80286025600a1820d8028613aa00a180ba8028602da00a180b88113a013f0321004fc0de4013f0331004fc0fe4013f0963004fc0b9c013f0375004fc0b94013f04bf004fc0f84013f00c1004fc015c013f004f004fc271c013f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa780298029e138e00a780d28029e06f600a782838029e07ea00a781b58029e06ce00a781b18029e06b200a781ae8029e06c200a781b28029e06d200a7839e8029e10c600a782958029e077a00a784ed8029e03e200a782a68029e135a00a7837b8100a013f09db004fc0dec013f0097004fc08fc013f0197004fc0de4013f0331004fc0fe4013f) (ReplayFast.packedGroup 0 0xa780c28029e07f200a784b18029e05ce00a781ba8029e05ca00a7825f8029e07c2))))
def a8 : List (Nat × Nat) := [(3,0x2aa07101f007902080ec03a018), (7,0x1744aa81c407c02640f007002080ec03a010), (22,0x1744aa81c407c02b013207802080ec03a010), (23,0x32e87101fa0f807002b413208003c01c40d604101d80bc03a010), (25,0xd5e11e08e03e013c09003c018407c03b01b8074020007), (75,0xed46af0e202000fe071030810405e01d), (79,0xd5e1c407e83e015a0a904f826410007803881a80c204101d80bc03a010), (80,0x1c408e03fc1fa0e006482b415209f04c80f004001d), (83,0xba25540e203e015008003c01c40c20410178074030010)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2d80d7800b60ade002d83fd800b6101e002d8338800b60b92002d83ab800b60eaa002d8304800b60e46002d8018800b607ee002d8451800b607d2002d83cb800b61182002d8015800b6057a002d8311800b6008a002d8168800b6019604c48007c258c001f03790007c1244001f00d50007c014c001f00510007c0134001f004f0007c001c001f0a3f0007c0d64001f035d0007c0d84001f03650007c0da4001f03bd0007c1484001f03750007c0b94001f03f90007c12fc001f09110007c2024001f08010007c19c4001f05790007c0e6c001f06850007c0dac001f03670007c0d8c001f035f0007c003c005b039f0016c0054005b03a10016c2964005b002d0017c16e4005f04ef0017c183c005f00050017c00241249002d81bc800b60662002d825f800b61012002d8338800b6077a002d8400800b60736002d84b1800b60922002d8027800b607f2002d8028800b60d0a002d806b800b6011a002d802c800b606ee002d8197800b60356002d8290800b606ea002d8172800b60f76002d8200800b605ce002d80bb800b613b6002d80d7800b60ade002d819e800b6101e002d82c2800b61442002d850b800b6084a002d8016800be098a002f8504800be0a02002f8065800be0096002f8150800be13ba002f8256800be026e002f82eb80d52005b05e90016c1c5c005b02a10016c05d4005b01370016c1de40d05001581b38005606c6001581af80056097e001580038005610120015848880056147e001581ac8005606ba001581b08005605ce001584ed8005612c6001580c28005614ce001582b980056073a0015841d8005606fe00158034800560a3a05548007c12fc001f08090007c19c4001f03bd0007c2004001f039b0007c2444001f01ab0007c1484001f09630007c22cc001f000b0007c27b4001f08130007c01e4001f0a130007c2804001f05b90007c19ec05450007851f8001e06b2000781ae8001e06c2000781b28001e06d2000781de8001e0a42000784ed8001e002a000780038003e039a000f8007800b6034a002d8016800be005e00338427800ce108e0033849d81d42005f0a3f0017c0054005f00070017c276c005f01cd0017c00b4005f03f90017c258c005f02e70017c0dd4005f02e50017c12fc005f000f0017c0f84005f00d50017c0164005f00510017c013c005f037b0017c141c005f03f50017c0dac005f03670017c0d8c005f035f0017c0d6c005f05490017c0d5c005f03590017c0d74005f03610017c0d94005f03690017c0de4005f01770017c00bc0067022d0019c2014006708b50019c007c00670033004fc083c013f0667004fc0444013f009f0053c08f4014f054f0053c25ec014f05f90053c08fc014f04c50053c0f0c014f001d0053c05f4014f076d0053c0d2c014f016f0053c0894014f014d01f64027e003e009f806b8027e00a2009f80278027e06f6009f82838027e05ce009f84ed8027e12c6009f849d8027e047e009f82648027e0e4a009f82628027e05a2009f82f88027e089e009f834b8027e02f6009f80b68027e0de2021e8019c007c006703f90019c258c006702e70019c0dd4006702e50019c12fc006703e10019c03540067004f0019c271c0067037b0019c1eec006709db0019c1ccc006702cf0019c241c006709a90019c1134006702f30019c08fc0067093b0019c08f4006705f90019c10141339002f851f800be002a002f8003800be13b6002f80e6800be005a002f80c1800be07f2002f84b1800be05ce002f81ba800be05ca002f825f800be001e002f81f0800be01aa002f8029800be009e002f81bd800be0a0e002f81fa800be06d6002f81b3800be06c6002f81ac800be06ba002f81b0800be06ca002f81b4800be0e7a002f8017800ce041e0033852c800ce0066009f804f8029e047a00a7803c8029e0c1e00a782768029e0ad205508019c0fe4006709630019c0b9c006703750019c0b94006704bf0019c0f84006700510019c013c006709c70019c0dec006705070019c0fd40067036b0019c0d9c006703630019c0d7c0067035b0019c276c006705490019c0d5c006708630019c14ac006701770019c22d4006706590019c00cc014f08770053c2634014f096b0053c19d4014f09450053c018c014f02c301dd4027e06f2009f80888027e0cce009f81fc8027e12c6009f81738027e06ea009f81728027e097e009f81f08027e01ae009f80608027e00b6009f80298027e009e009f84e38027e034a009f81bb8027e13b6009f84018027e013e00a78053802b6038600ad80ac802b6043200ad8341802b60e4e00ad8080802b601fe00ad80d1802b6086600ad809180fb2014f02e50053c276c014f023f0053c029c015b01990056c12d4015b017d0056c0104015b07f30056c1284044900a784ed8029e047e00a781bd8029e0e7a00a781de8029e0d3a00a781738029e12c600a7828b8029e0ed200a7825e8029e07a600a782be8029e08aa00a7816f8029e009600a7804481132013f0379004fc0444013f06d7004fc0ddc013f00ef004fc271c013f03f9004fc12fc013f0375004fc276c013f009f0053c070c014f01590053c0864014f06830053c028c014f017504d94027e05fa009f80d28027e06f6009f82838027e054a009f84ed8027e047e009f83b48027e0e96009f80658027e0e4e009f828f8027e0352009f810c8027e032a009f80408027e00fa009f81128027e071a009f82618027e0d4e03fa8017c065c005f0a3f0017c0054005f00070017c276c005f01cd0017c00b4005f03f90017c258c005f02e70017c0dd4005f02e50017c12fc005f000f0017c0f84005f00d50017c0234005f00590017c013c005f09c70017c0d64005f035d0017c0d84005f03650017c0da4005f037b0017c1cf4005f05070017c029c005f00ad0017c077c005f002f004fc08f4013f097b004fc17e4013f0079004fc1314013f052d004fc13b4013f055d02a8400be032e002f81b2800be06d2002f80178027a015b004f0056c0dd4015b07330056c25141319) (ReplayFast.packedGroup 3 0x2f81bc800be0922002f806a800be009e002f81bb800be065e002f80d5800be13b6002f811b800be0bf20a1a8012c065c004b002d0012c258c004b03790012c1244004b008d0012c016c004b00590012c0154004b03bd0012c1484004b03750012c0b94004b04bf0012c1eec004b02e70012c276c004b07ef0012c1b34004b080f0012c080c004b05070012c267c004b00310012c2304004b02dd0012c228c004b07970012c188c004b045d0012c00ac004b02d10012c0094005f09270262400b612c6002d81bc800b60922002d806b800b600b6002d802c800b600ae002d80d5800b6077a002d8290800b606ea002d8172800b607f2002d825f800b60f76002d81bb800b605ce002d80bb800b613b6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2581b08009606ca002581b480096097e002581ba8009613b60025801680096004a00338119800ce0eae003383aa800ce046e0033825d800ce0c06003384bd800ce0bf200338300800ce0bc2003382d78282a004b01ab0012c0d64004b035d0012c0d84004b03650012c0da4004b09630012c1fa4004b08eb0012c1d14004b00e10012400be12c6) (ReplayFast.packedGroup 1 0x96032e002584b18009606f2002582488009601aa0025802a80096009e002580d5800960a56002581ac8009606ba))))
def a9 : List (Nat × Nat) := [(3,0x15503880f802080ec03a018), (7,0xaa81c404c82000e004101d8074030011), (10,0x6882aa07102200ad04c818408203b0178074030011), (18,0x5d12aa07101f20ac04001c00c204101d80bc03a010), (23,0xd5e1c407e03e41e00be04b02000e006102080ec03a010)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8330065c0e24019700770065c0dfc019701350065c280c11bd00a780048283a005f01af0017c001c005f0a3f0017c0d64005f035d0017c0d84005f03650017c0da4005f03bd0017c1484005f04bf0017c2004005f01770017c15bc005f080f0017c0cf4005f03790017c2024005f05790017c0dac005f03670017c0d8c005f035f0017c0094005f039f0017c0cc4005f000f0017c0a34005f07d90017c0e14005f02890017c19c4005f09110017c258c005f04910017c035c005f00570017c0134005f004f0017c0fe4005f04010017c0ddc005f03750017c0b9c005f0a670017c15cc005f06090017c1c8c005f02530017c0fdc005f03210017c18a4005f01710017c165c005f002f0053c1454014f03e70053c1c3c014f03e90053c059c014f08df0053c0604014f06ad0378400be001209fe8012c003c004b04bf0012c001c004b08090012c2004004b02890012c19c4004b09110012c258c004b03790012c1244004b004f0012c28fc004b03590012c0d74004b03610012c0d94004b03690012c0ef4004b05210012c05dc004b08b30012c002c004b08130012c01e4004b0a010012c0a3c004b056f04074003e12c6000f81bc8003e0922000f80298003e06ee000f80038003e065e000f80d58003e147e000f81ac8003e06ba000f81b08003e06ca000f81b48003e077a000f82908003e06ea000f81728003e097e000f83dd8003e05ce000f84ed8003e001e0025801980096004a002f8053800be013e002f832a800be01de002f80178032e0fd200cb84758032e0e8a00cb84058032e0d8e00cb84078032e0d7600cb80708032e042200cb80f98032e06d600cb84cf8032e004e00cb816d8032e11de00cb825b8032e095e00cb80b48032e0b0600cb81bf8032e02e200cb809b810a2014f03790053c0cc4014f01830053c065c014f09630053c1244014f00d70053c014c014f004f0053c0ddc014f032f0053c0d64014f035d0053c0d84014f03650053c0da4014f03bd0053c1484014f03750053c0b94014f03f90053c12fc014f04010053c0b9c014f01770053c276c014f01af0053c15bc014f033d0053c1fec014f080f0053c1614014f06710053c02b4014f01dd0053c1954014f00a70065c29c40197020d0065c0444019707ad0065c1acc019706d70065c061c019707e50065c02c40197053d0065c2484019705810065c068c019703ed0065c05f4019701230065c117c0197019d021a402c60fca00b181bc802c6022200b1819e802c6066200b181bb802c6065e00b181ba802c605ca00b181fc802c605ce00b184b1802c6031600b18168802c60e2e00b1803a802c60f9a00b180ba802c6109a00b1829a802c602a600b18461802c60d0600b180b6802c6021a00b1821a802c602b600b180b0802c6083600b1819c81f2a00ff0375003fc0b9400ff03f9003fc12fc00ff0377003fc258c00ff017d003fc010400ff0535003fc0fb400ff0397003fc068c00ff007f0316402b601ae00ad8028802b606ea00ad839282632014f01850053c06ac014f01af0053c1aec014f036b0053c0d9c014f03630053c276c014f07fb0053c1724014f03770053c0cbc014f04010053c0de4014f03310053c0cf4014f05850053c258c014f04910053c035c014f00570053c014c014f03590053c0d74014f03610053c0d94014f03690053c0ef4014f03750053c0b94014f04bf0053c1eec014f06550053c200c014f00ef0053c28ac014f01ef0053c1534014f068d0053c1824014f07230053c0fdc014f01990053c23bc014f04b70053c160c014f08530053c05a4014f01710053c1b5c014f07e50214400ce0356003381fc800ce097e003384ed800ce12c60033801e800ce006600a783f58029e0fda00a784078029e046e00a7835d8029e117600a781b58029e06ce0362801ec1fc4007b07fb0114400ce13b6003384b1800ce045200338475808ba004b01ab0012c0d64004b035d0012c0d84004b03650012c0da4004b03770012c258c004b00250019c00cc007b009f001ec1954007b00ef001ec00f4014f002f0053c0384014f08eb03a24027e12c6009f81bc8027e0922009f806a8027e009e009f81fc8027e06ea009f84ed8027e013e00a783388029e046e00a780ee8029e0bf2098c804fc258c013f0379004fc1244013f00d7004fc0144013f01ab004fc0ef4013f0521004fc0fe4013f04bf004fc0dd4013f09db004fc1fa4013f08eb004fc1d14013f080f004fc0784013f0507004fc1c941319003d84b1800f606f2003d8248800f600b2003d802a800f600a6003d8027800f606ee003d8197800f60356003d81b2800f606d2003d81ba800f605ca003d81fc800f60f76003d84ed800f60caa003d8077800f6005e003d8475800f60406003d8108800f60d76003d825d800f60c06003d83c0800f606d6003d81f3800f603e6003d816b800f60052003d8259800f6095e003d80b4800f60576003d81bf800f6008a003d809b800f60352003d8214800f6065206be8019c0094006701970019c06ac006709db0019c06bc006707fb0019c1aec006707550019c08340067036b0019c0d9c006703630019c00cc007b0187001ec00f410d9003380d5800ce035e0033835d800ce06d6003381b3800ce06c6003381af800ce0cce003383fd800ce0eaa00338338800ce067a003384b1800ce06f200338248800ce00aa00338027800ce06ee00338197800ce06b2003381ae800ce06c2003381ba800ce05ca003381fc800ce097e003383dd800ce13b60033825d800ce0c06003381f3800ce0066009f82988027e13a6009f80ee8027e005a08028019c0164006700530019c1a6c006701ef0019c00a4006704b30019c12bc0067045f0019c0aec006702150019c0674006700450019c04dc006701a9021a400b606ee002d8077800b6067a002d81bc800b60666002d8200800b60bb6002d8016800ce0702003380ad81bea005b06670016c0ddc005b032f0016c1004005b03790016c0414005b07f90016c173c005b03250016c03d40d01) (ReplayFast.packedGroup 3 0x2f825f800be000e002f8404800be0af2002f81b5800be06ce002f81b1800be06be002f8012800be073e002f8007800be1002002f8144800be12c6002f81bc800be0922002f8027800be07f2002f8028800be06b2002f81ae800be06c2002f81b2800be06d2002f8338800be0d0a002f8124800be1222002f8029800be009a002f80d5800be077a002f8290800be06ea002f8172800be005e00cb85388032e074200cb85108032e022200cb836b8032e071a00cb80538032e019600dd84928037607ce00dd80bd8037602ce00dd838a8037611be00dd835681bc2019705790065c0dac0197004d0065c013c019703650065c0da4019705e50065c0014019700210065c05c4019702d10065c18ac0197))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x70012c28fc004b03590012c0d74004b03610012c0d94004b03690012c0dd4004b02e50012c12fc004b09110012c2024004b08010012c15e4004b02890012c0dac004b03670012c0d8c004b00250017c00bc0197028f0065c25ec019705f90065c13bc0197060f0065c282c019700050065c0024019703e70065c24940197002b052c400be147e) (ReplayFast.packedGroup 0 0x12c003c004b09630012c0de4004b04910012c0354004b00530012c013c004b))))
def a10 : List (Nat × Nat) := [(7,0x5540e2026410007002080ec03a018), (18,0x5540e202000e004101d8074030011), (22,0x15503880fd07c82bc1520a104f8264014004), (25,0x39f95503880f90380180082010), (30,0x7101fa0f904801c00c0010), (63,0x1b60d861c407c82f815e0aa04c823810007f0308104078027), (79,0x35787101f80f904f02000e006102080ec03a010), (83,0xd5e5540e203c00f006102d010407602e00f0074022005), (86,0x3811abc38814104001fc0c203e01d808003e01d), (88,0x7102380fd07c836817c0af056826410006102a810406001d)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x135803b804d606be01358218804d606760135812f804d606c6013580a1804d606ce013583e5804d606d601358299804d601fe025c8090c01ac024303f90090c258c024302e70090c0dd4024302e50090c12fc024303e10090c02340243004d0090c013c024309c70090c2504024307290090c28340243000b0090c096c024302430090c0e7c024302670090c199c0243035f0090c0d8c024303670090c0dac024304fb0090c1c5c024306570090c05d4024301950090c0204024304210090c03b404c100e380658038e001e00e380358038e097e00e380038038e100200e380bb8038e0ade00e380d78038e07f200e384b18038e05ce00e381ba8038e05ca00e381f08038e01ae00e380608038e00ae00e380268038e138e00e380d58038e147e00e381ac8038e13da00e382b98038e0aaa00e385198038e02d200e382a28038e01ba00e38071804860a2a012181f3804860e1e01218228804860056012180b68048608d20121805c8048604b20121813d8048613f202808071c061401c7006b0071c030401c700570071c013c01c707bb0071c0de401c703750071c12b401c702cf0071c0adc01c700470071c1efc01c703a30071c196c01c705fd0071c205c01c705d10071c11cc08a900dd84e38037606ee00dd81ba8037604ce00dd83bf803760c1200dd839181c12019709630065c0dd4019703f90065c003c019709c70065c0b9c019702e50065c12fc019703e10065c013c0197004d0065c014401970a1f0065c001c0197033d0065c2004019701770065c15bc019703790065c0ccc0197008d0065c014c019703770065c0cbc019701ab0065c28fc019704010065c032c01bb00dd0071c161401c700e30090c0484026b0073009ac165c026b0675009ac2514026b0a27009ac0b7c026b0171009ac0014026b007d009ac2494026b0629014c4048601c6012184b18048606ea012181fc80486138e012181738048605ca0121825f8048607c20121802780486009a0121802880486143e012180d28048606b2012181ae8048606c2012181b28048606d2012181bb8048602ee012184ed80486014e01218080804860562012182f280486000a012181aa8048602e2012183248048601e2012180b481b3a020301830080c01ac020303790080c0ccc020303f90080c258c020302e70080c0dd4020302e50080c12fc020303e10080c0304020300530080c0134020309c70080c0d640203035d0080c0d84020303650080c1eec020303e70080c0e04020307150080c2504020307290080c044c02030a0d0080c05b4020300f50080c0d9c020303630080c2964020300650080c24940203074d0080c05ec020308150080c106c020301a10350403d606d600f5826a803d609f600f58378803d602f6065a8071c0fe401c709630071c0b9c01c703750071c0b9401c704bf0071c0f8401c700530071c013c01c709c70071c0d6401c7035d0071c0d8401c703650071c0da401c703bd0071c038c01eb0597007ac19d401eb0945007ac0b7c01eb0005007ac249401eb03e7007ac059c144500e380c18038e12c600e381ba8038e07f200e384e38038e05ce00e381728038e097e00e381f08038e009e00e380268038e00a200e3850f8038e034a00e381ac8038e06ba00e381b08038e06ca00e381b48038e06f200e385098038e014e00e3807a8038e001a00e380028038e06d600e381c38038e070200e381b38038e029600e380898038e06c600e38032814ba01bb0963006ec0dd401bb03f9006ec271c01bb02e7006ec0b9401bb04bf006ec0f8401bb004f006ec013401bb0051006ec287c01bb0801006ec05dc01bb056f006ec023401bb01ab006ec037401c700e30080c01cc020308130080c289c0203007d014f4038e097e00e380bb8038e13b600e384008038e035600e382b78038e01ba00e382128038e12c600e381ba8038e07f200e384e38038e05ce00e381728038e07c200e380278038e009a00e380288038e143e00e380468038e00a600e380d28038e06b200e381ae8038e06c200e381b28038e06d200e380538038e01c6010180058040609760101839480f9a01c7033d0071c0ddc01c7032f0071c0dd401c7039f0071c0a6c01c7029f0071c0a7401c7035f0071c1f6401c703630071c0d9c01c7036b0071c03fc01c704d90071c04dc01c705310071c161c01c705d70071c133c01c701010071c0ac401c705e50071c0d5401c701710071c038c084d010181b58040607ea010181f380406124a0101838a80406105a010180bd8040605b60101826a80406033a01018049804060c2a01018096804060292043e807fc17a401ff0501027d4037607f200dd84b18037605ce00dd81ba8037605ca00dd825f8037607c200dd804680376009e00dd80d28037606b200dd81ae8037606c200dd81b28037606d200dd806e803fe073e00ff81af803fe06c600ff81b3803fe06d600ff81fa803fe0a0e00ff81b9803fe01ea00ff8039803fe00fa0a26807ac01ac01eb0963007ac0dd401eb03f9007ac271c01eb02e7007ac0b9401eb04bf007ac0f8401eb004f007ac013401eb0051007ac287c01eb01a5007ac284c01eb00a7007ac001401eb0a19007ac0f9c01eb0717007ac250401eb0a0d027d40376001600dd84098284a0197000f0065c01ac019703f90065c258c019702e70065c0dd4019702e50065c12fc019703e10065c035c019700c10065c015c0197004d0065c271c019701a50065c001c01970a3f0065c0ddc019709db0065c0614019709ed0065c15cc019705550065c28cc019705450065c032c01bb0015006ec0dac01bb03f5006ec141c01bb0373006ec1dfc0e6d00cb81cf8032e099e00cb81af8032e107600cb826c80d8a001f00070007c28fc001f03590007c0d74001f03610007c0d94001f03690007c0ef4001f05210007c003c019700250065c00cc019701970017c217412250025825f800961012002584008244a001f00070007c276c001f09630007c003c004b00250017c0724005f07fb0017c23ac039d) (ReplayFast.packedGroup 3 0x4f0090c0484026b0073009ac165c026b0813009ac289c026b007d02a94048601c6012180bb8048613b60121825f80486000e01218400804860196012182248048612c6012181ba8048607f20121800780486138e012181738048605ca012181f080486009e012180268048600a20121850f80486067a012182b78048606f20121819980486011a0121802d80486034a012181bb80486065e012180d580486147e012181ac8048606ba012181b08048606ca012181b4804860802012180538048602420135840f804d607ce0135828d804d6058e013582f2804d6000a0135825d804d6004201358130804d606a2013580b8804d60aa601358315804d604b6013581cf804d6035a01358340804d60326))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x18300a1c0234028707bb00a1c0de402870a5900a1c0d8c0287036700a1c0dac028704d500a1c03d4028700ff00a1c0444028704d900a1c27e4049d01358139804d605020135808881bc2024300cb0090c12fc024300070090c2004024301770090c15bc024303f90090c258c024302e70090c0dd4024302e50090c003c024303e10090c02340243) (ReplayFast.packedGroup 0 0x287))))
def a11 : List (Nat × Nat) := [(7,0x155038807002080ec03a018), (18,0xdda1c407c8204082011), (23,0x6ed0e20380102041), (101,0x15503880fd04c82000c204101d8074030011), (110,0xe205f82e012e07f02b0130080038814008203b01780b0030011), (113,0x15503880fd040018408203b0178074030011), (122,0x34485041fa0ad055023010006102d01580a004c01e00e0064020), (127,0xd6216004001fc0c205a024808003a011), (128,0x1744aa81c407f03f415a08404001e00e206102d010405c01e00e8044014004), (144,0x15503880fd05602000c204101d8074030011), (154,0x3f81fa0bb056829013008c03f013005c018), (161,0x174438814107e82b413008c04402000fe06102d01580a004c01e00e005c0280100074030011)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x101812b804060f360101813c804060642010180a08040607be01018220804060e2a0101851a809fa002b0065000ac258c002b02e7000ac28fc002b0359000ac0d74002b0361000ac0d94002b0369000ac14ac002b0007000ac06ac002b000f000ac0fe4002b0375000ac0b94002b04bf000ac0f84002b09c7000ac013c002b004d000ac0144002b0a1f000ac01ac002b00a7000ac0dc4002b0507000ac0fd4002b036b000ac0d9c002b0363000ac0d7c002b063d000ac0354002b00c1000ac0234002b0379000ac0054020303a10080c038c02030a590080c0e7c020301110080c298c020300f30080c1794020300050080c0b4402030675050e403ce06f200f38088803ce066200f38283803ce07ea00f38328803ce07f200f384b1803ce05ce00f381ba803ce05ca00f3825f803ce07c200f38029803ce009a00f384e3803ce06d200f381bb803ce0a8a00f382d2803ce09c600f38324803ce14f600f380b7803ce145a00f38006803ce033e00f3828d803ce070e00f3851e803ce072a00f380a680fb2002b0367000ac0d8c002b035f000ac0fe4002b0963000ac0b9c002b0375000ac0b94002b04bf000ac003c002b03e1000ac0134002b0a3f000ac27b4002b001501cf4029e01aa00a780608029e011a00a780278029e12f600a782fc8029e00f200a7823f8287200cb04bf0032c001c00cb08010032c0fe400cb09630032c0b9c00cb03750032c0b9400cb000f0032c0f8400cb00510032c013c00cb09c70032c0ddc00cb032f0032c06ac00cb0a3f0032c0d6400cb035d0032c0d8400cb03650032c0da400cb03bd0032c100400cb03790032c05dc00cb09db0032c06bc00cb056f0032c029c00cb07f70032c151c00cb06d30032c0dac00cb090f0032c0d9c00cb03630032c0d7c00cb01010032c112400cb02470032c195400cb01210032c09ac00cb01350032c0e7c00cb0a590032c044400cb00650079c0ac401e702ad0079c179401e700050079c008401e701710079c18ac01e706810079c064c01e703270079c1acc01e707ad0079c0d5401e7011f0079c047401e700f300a1c1bf4084501358369804d60fb2013581de804d607360135806b804d600b20135802a804d6009a01358027804d60f76013581bc804d606ea01358005804d6097601358301804d6148e013581f3804d60f06013584f0804d6008a01358064804d60d2a013580cc804d605ba08908090c12fc024300070090c2004024303f90090c258c024302e70090c0dd4024302e50090c003c024303e10090c01440243004f0090c28fc024303590090c0d74024303610090c0d94024303690090c029c024306d30090c243c024301010090c091c024301770090c276c024304490090c15bc024301af0090c0ef4024307f70090c035c024300570090c271c024303790090c0ddc02430a770090c1df4024300b90090c0a0c024301950090c1d0c024307110090c05940a290101825f80406000e01018400804060a8e010181b58040606ce010181b18040606be010181fc8040612c6010181738040606ea0101817280406001e010181f08040600a20101802780406147e010181ac8040606ba010181b08040606ca010181b4804060da60101848780406067a010181bc8040606660101802980406138e010181bb80406065e010180d5804060802010180658040607420101807180406073e0101852c804060b0a010180888040600ca0101815880406055a010182f28040606aa0101816f8040602e201018078804060bde010181bf80406026e085a8071c0d9c01c703630071c0d7c01c700550071c014c01c7004d0071c013c01c703590071c0d7401c703610071c002c01c704bb0071c180c01c70a2f0071c0f9c01c7037f0071c278401c705310071c1b14073900cb825f8032e000e00cb84008032e0a8e00cb81b58032e06ce00cb81b18032e06be00cb851f8032e06b200cb81ae8032e06c200cb81b28032e06d200cb83698032e0fb200cb81de8032e073600cb81fc8032e12c600cb81738032e06ea00cb81728032e001e00cb81f08032e00ae00cb80298032e009a00cb84e38032e034a00cb84ed8032e030a00cb82b98032e146200cb85198032e073a00cb841d80dfa014f00070053c0cf4014f04bf0053c2004014f01770053c15bc014f03790053c0ccc014f03f90053c258c014f02e70053c0dd4014f02e50053c003c014f03e10053c0234014f005b0053c014c014f00510053c0134014f004f0053c271c014f04010053c0ddc014f0a1f0053c032c014f00e30053c0484014f01350053c029c020300730080c165c020309450080c289c020302df0080c05c40203007d0080c249402030629012c4029e12c600a781738029e07f200a780038029e001e00a781ba8029e05ca00a7825f8029e07c200a780278029e009a00a7802d8029e138e00a780288029e143e00a780658029e01c600a780908029e026a00a780d28029e035600a7851f8029e06b200a781ae8029e06c200a781b28029e06d200a7805380402026b033d009ac0de4026b0333009ac0ddc026b032f009ac1004026b02b1009ac1794026b0005009ac0084026b081f009ac05c4026b062b009ac05bc026b02c7009ac1a04026b0193009ac01dc026b0351009ac06b4026b0431009ac1e64026b011f009ac09a4026b07ab01224040602ee010184ed80406097e010184008040608920101803580406067a010182b78040606f2010181998040607f2010184b18040605ce010181ba8040605ca010181f080406011a0101802c8040600a60101802680406138e010181bb80406065e010180d580406080201018080804d607ce01358193804d610ae0135838a804d6128201358394804d60d0201358506804d602da0135818c804d6026a014380a18055e0a8a015784168055e0b4a015780ce8055e02de015782728055e03520157821a8055e031e015782328055e08c2015780ca8055e0326015780a98055e0aea024480a9c0de402a7065500a9c186c02a707cd00a9c03ec0841) (ReplayFast.packedGroup 3 0xf381d0803ce023a00f3852c803ce073e00f38088803ce04aa00f2808ec0154023b004d008ec013c023b000b008ec12ec023b0603008ec1ca407cd010184b18040606ea010181fc80406001e010184e38040605ce0101817280406097e010181f080406009e010180268040600a20101850f80406049a010180bb8040613b601018003804061002010182248040606e2010182838040607ea010181b58040606ce010181b18040606be0101851f8040606b2010181ae8040606c2010181b28040606d201018155804061136010180358040606ee0101831e80406029e0101802b8040600a6010181978040613da0101853b804060ae6010182aa8040611f2010181cf80406050e010185198040602d2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1584b18005605ce001581ba8005605ca001580078005607c20015802880056009a0015802780056138e001580d5800560a560015851f8005606b2001581ae8005606c2001581b28005606d2001581bc80056143e0015803580056014e001581b8800560a0e001581fa8005606d6001581b38005606c6001581af80056002a00f381f7803ce0202) (ReplayFast.packedGroup 0 0x56097e001580038005600ca0015831e8005607f2))))
def a12 : List (Nat × Nat) := [(10,0x5540e202000c204101d8074030011), (50,0x5540e203f410004101d8074030011), (83,0xd5e1c40a083f010007d03c01c40c205001e00ec06002000f0074030012), (101,0xaa81c404c818008203b0178074030011), (113,0x3441744aa81c40a083e415e09903880ec070030016808003a011), (169,0x7101bc0d906a028013e08e)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x72d0065c0d3c019700ed00ea402de0cce00b78200802de06f200b781bb802de020a00b782ed802de0fea00b78354802de023200b7807881fe200cb01970032c05dc00cb056f0032c005400cb03f90032c258c00cb02e70032c0dd400cb02e50032c12fc00cb03e10032c035c00cb00c10032c016400cb00550032c014c00cb00510032c013c00cb09c70032c0d6400cb0065005bc180c016f03e7005bc02dc0197036b0065c0fd4019705650065c141c019703730065c02ac019700cb0071c0b5c01c700290071c164401c705690071c1bdc07a100cb80548032e07ea00cb82838032e06e600cb81f38032e02ce00cb81bc8032e066600cb84ed8032e0a9200cb81ab8032e034a00cb81bb8032e065e00cb81fc8032e097e00cb80658038e01c600f3821d803ce0b8200f380f4803ce01de00f38428803ce070200f38359803ce0d7a00f3831b803ce0df600f38292803ce034600f380d6803ce032a04588071c14c401c7002d00ec402ae003607028054c271c015300670054c02a4015700ab0071c0264068100a984e3802a6102a00a984b4802a60ae200a98054815aa019709c70065c0694019704bf0065c276c019701e70065c20ec019702070065c019c019700cb0071c02ac01c7009901a04032e138e00cb840b8032e12d200cb82b88032e0152056a805bc0f9c016f033d005bc0ddc016f032f005bc0d64016f035d005bc0d84016f0375005bc0b94016f03f9005bc1eec016f0367005bc0d8c016f035f005bc0e84016f035b005bc02dc0197069b0065c0e74019700290065c12cc019704af0065c117c019702bb0065c0dfc0197019d0065c0114019701370065c06a4086900b781f3802de032e00b780bb802de0ade00b7825f802de06ea00b784ed802de0a6200b78016802de0b8e00b784e9802de003600b78283802de0e0603728016c199c005b03770016c00b41005006580cb8019602ee006582b78019607f2006584b18019605ce006581ba8019605ca0065825f8019607c20065806b8019601820065802980196034a006581bb80196065e006584ed80196073e006581028019603fe006580fa8019606be006583ec8019606c6006581b38019606d6006581fa80196016e006580f2801960876006580658019607ce00658014801960dee00658414801960a72006580328038e03aa00e383938038e01de00e38428807da019706670065c0fe4019709630065c0b9c019703750065c0b94019704bf0065c0f84019700c10065c271c019707bb0065c0de4019709db0065c0594019702cf0065c0194019706230065c160c019701990065c120c019707ff00fc402de0cce00b784ed802de032e00b780bb802de0ade00b78102802de067a00b781bc802de066600b781fc802de12c600b78173802de06ea00b78172802de097e00b781f0802de018200b784e3802de0f7600b78200802de06ee00b78298802de020a00b782ed802de03ee00b78033802de00ca00b780cc802de11fa00b7831a802de059e00b7805b8032e070200cb80fc8032e022e07f48032c0fd400cb09db0032c07fc00cb07d90032c0fe400cb09630032c0b9c00cb03750032c0b9400cb04bf0032c0f8400cb00d70032c013c00cb08290032c15fc00cb01d50032c020400cb04f90032c105c00cb01f90032c1c5c00cb017504f94005607f2001584b18005605ce001581ba8005605ca0015825f8005607c20015806b8005601820015802b80056138e001583dd8005606ee0015801c8005606be001581b18005606ce001581b58005607ea001582838005606e6001583be8005601720015839b8005609f2001581e4800560bda0015816880e8a001303f90004c258c001302e70004c0dd4001302e50004c12fc0013000f0004c0f84001300d50004c016c001300530004c01440013004f0004c271c001301a50004c0ddc001300070004c0cbc00130a3f0004c0d640013035d0004c0d84001303650004c0da4001303bd0004c1004001303790004c2004001300650004c18f4001306510004c0054001305470004c0e6c001306d30004c0dac001305070004c1f640013090f0004c0d9c001303710004c0d8c0013097b0004c17e4001305ff0004c144c001303870004c032c001302470004c038c001302630004c0cc4001300f30004c09ac00130a590004c0444001300090080c1794020300210080c20c4020302df0080c0b8c020301710080c15a40203064f0080c1dbc0203094d0080c06b4020307df0080c05f4020306830080c12640203010301f6403ce097e00f38003803ce100200f381fc803ce12c600f38173803ce06ea00f38172803ce001e00f381f0803ce00a200f38027803ce147e00f381ac803ce06ba00f381b0803ce06ca00f381b4803ce0da600f38487803ce048e00f383ec803ce077a00f381cd803ce06ee00f380a7803ce00ae00f38029803ce009a00f384e3803ce065e00f381bc803ce14ee00f382b9803ce146200f38141803ce146600f38128803ce0baa00f3813a803ce064200f3847f803ce146a080c8071c0dd401c7060b0071c033411c500cb851f8032e06b200cb81ae8032e06c200cb81b28032e097e00cb80038032e100200cb800a8032e0a8e00cb81fc8032e12c600cb81738032e06ea00cb81728032e001e00cb81f08032e00ca00cb81b48032e077a00cb81cd8032e0a0e00cb81b88032e0bfe00cb81c38032e06d600cb81b38032e06c600cb81af8032e0da600cb81bb8032e0c7a00cb80a78032e0ca200cb802d8032e00a600cb80278032e138e00cb82008032e06f200cb80658038e074200e38071803ce14b200f381cf803ce022200f38004803ce056200f38156803ce0bca00f38010803ce106200f3816f803ce02e200f3851c803ce0bde00f38078803ce06fe00f3829f80d52001306510004c0fe4001309630004c0b9c001303750004c0b94001304bf0004c0f84001300d50004c014c001309c70004c151400130a370004c05f4001300290004c0f9c001303df0004c002401e70a3b0079c0f940729) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x65802c80196009e0065801c8019606be006581b18019606ce006581b58019607ea006582b2801960a0e006581b88019612f6006582fc8019610560065827d801960b4e055c800ac065c002b03f9000ac258c002b02e7000ac0dd4002b02e5000ac12fc002b03e1000ac035c002b0053000ac0144002b004f000ac271c002b01a5000ac0de4002b0177000ac276c002b0333000ac15bc002b033d000ac005400cb00650065c05ac019704bb0065c00840197039f0065c0814019701ff0065c07d4019707170065c0d7c019707d90065c199c019703630065c0d9c0197036b0065c0fd4019704f90065c15fc0197094f0065c0664019707d10065c02dc019701e50065c10ec019704b50065c05f40197) (ReplayFast.packedGroup 2 0x19703770065c03bc019705070065c0fd40197036b0065c199c019703650065c0da4019705310065c1b6c0197037f0065c06a40197074b0065c1284019702270065c03b4019701310065c145c0197061902b84019607f2006584b18019605ce006581ba8019605ca0065825f8019607c20065806a80196011a))))
def a13 : List (Nat × Nat) := [(4,0x2aa071010004101d8074030011), (10,0xba25540e203f41f20ac04c82000e206102080ec03a010), (22,0x15503880fd07c830015e0a904f8264014004), (50,0xba25540e203f015809904001c40c204101d80bc03a010), (84,0xd621c40b803f8100071030812408202d), (85,0x8f01fc0c203b01b807c03a007), (91,0x3880f907a039019e0bc05782a413208a), (101,0x3b5197438817e0b804b01f80f905782a413e09904802000fe07c038818407c03c01d80c005a010)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcb82b78032e07ea00cb82838032e06e600cb825f8032e13b600cb84b18032e09b600cb80f38032e06b600cb80328032e0b8e00cb832c8032e099204fa804dc00ac01370377004dc0cbc01370401004dc0de401370015004dc0cc40137033d004dc161401370197004dc05dc0137056f004dc060c013703f9004dc258c013702e7004dc0dd4013702e5004dc12fc013703e1004dc030401370053004dc01440137004f004dc218c0137052b004dc0d640137035d004dc0d8401370365004dc0da4013709db004dc0dac01370367004dc0d8c0137035f004dc0e8401370a59004dc0d6c01370667004dc026c019700030065c1094019705c70065c1964019700cb0078c0d5401e300f1007cc042c01f30537007cc16fc01f30535007cc1ff401f307cd007cc057401f30683007cc0cd4086100cb80558032e003600cb81b98032e0a0e06728001c0de4000701110001c199c000703770001c0cbc000704010001c0cc40007033d0001c1614000709c70001c0694000700ef0001c1acc000706d70001c1f94000700030065c0ac4019703550065c042c019705350065c0fb4019707cd0065c068c0197031f0065c1c9c0197085b01bf4000e06f2000381988000e06ea000381f38000e0702000380148000e0df6000383bc8000e06fe000380518000e0006042e804dc0de401370111004dc199c0137036b004dc0d9c01370363004dc0d7c0137035b004dc0ddc0137032f004dc100401370331004dc0cf401370585004dc0fe401370963004dc0b9c01370375004dc0b94013704bf004dc0f84013700c1004dc014c01370051004dc013c013709c7004dc1eec013702cf004dc2514013702d9004dc0e8c01370569004dc032c01370199004dc1bdc0137009b007cc188c01f3017d007cc120c01f307f501ca4032e035e00cb80d58032e07f200cb81ba8032e02ee00cb84ed8032e12c600cb8065803e60b8e00f9832c803e6003e00f98263817ca019703790065c0444019706670065c06bc019703770065c0cbc019701ab0065c1004019700ef0065c1b5c019700b10065c17d4019705f30065c067c0197018d0065c1f34019709170065c1f2c0197010d0065c05440249002b80cb800ae02ee002b82b7800ae07f2002b84b1800ae05ce002b81ba800ae05ca002b825f800ae07c2002b806b800ae0182002b802b800ae138e002b83dd800ae06ee002b80158032e06d600cb81fa8032e0a0e00cb81b98032e0efa00cb805c8032e0e6e00cb827c8032e079200cb82f68032e05a203a28015c0614005701970015c05dc0057056f0015c0054005703f90015c258c005702e70015c0dd4005702e50015c12fc005703e10015c0304005700570015c014c005709c70015c218c005703590015c0d74005703610015c0d94005703690015c276c005703670015c0d8c0057035f0015c0d6c005700cb0015c1ccc005705c70015c01940057039d0015c00ac01f3054d007cc1bdc01f30617023e400ae0caa002b81bb800ae065e002b8200800ae06f2002b8198800ae067a002b82c2800ae034a002b81b2800ae06d2002b81ba800ae07ce002b81c0800ae005600f98089803e601f20103836b8040e0256010383f28040e0dee010383bc8040e0c2e0103839380dfa019703670065c0d8c0197035f0065c0614019701af0065c0fe4019709630065c0b9c019703750065c0b94019704bf0065c0f84019700570065c014c0197004f0065c271c019701ab0065c0d640197035d0065c0d84019707bb0065c0b3c019700cb0081c0e740207054d0081c1b94020702d90081c1bdc020705770081c0e8c020705690081c1974020702f302fa4032e059e00cb81b38032e06c600cb81af8032e06b600cb80c28032e032e00cb80bb8032e0ade00cb81fc8032e12c600cb81738032e06ea00cb81728032e097e00cb81f08032e018200cb84e38032e034a00cb81b28032e06d200cb83dd8032e13b600cb841d8032e06fe00cb80338032e11fa00cb830b8032e0ae200cb80328032e0b8e00cb800f8032e13a600cb84838032e131200cb8185819a200cb03770032c195400cb0a2b04014005607f2001584b18005605ce001581ba8005605ca0015825f8005607c20015802a80056009e001584e38005606ee0015819780056002a006580328032e0196010383288040e029e010380718040e0976010383018040e07ce010380808040e06e2010382838040e07ea010380818045e06d6011781b380d8a020705070081c0fd4020703f90081c258c020702e70081c0dd4020702e50081c12fc020703e10081c0154020700530081c0144020709c70081c0d640207035d0081c0d84020703650081c0da40207035f0081c0e840207035b0081c03cc0207039d0081c1a6c020700290081c15a4020705910081c1bdc0a2d010181fc8040612c6010181738040606ea0101817280406097e010181f08040601aa0101802a80406009e010184e38040606f2010182fd826aa01e703770079c053c01e703f90079c05dc01e709db0079c258c01e706db0079c05cc01e700ef0079c171c01e7076d0079c007c01e704e90079c0d2c01e7016f0079c065401e703950079c0534111d00e3806a8038e011a00e3802c8038e00a200e380278038e07f200e382008038e06ee00e380bb8038e13b600e384b18038e073e00e381018038e09be00e381af8038e12f600e382fc8038e00f200e381b18038e06ce00e381b58038e11a200e3827d8038e01de00e384938038e02fa01248065c0054019700650065c0fe4019709630065c0b9c019703750065c0b94019704bf0065c0f84019700d70065c0304019700550065c014c0197004f0065c271c019703590065c0d74019703610065c0d94019703690065c276c019707ef0065c1b34019702410065c08ec019702030065c0844019705070065c12ec019706030065c0fd4019700ad0065c0f9c0197036b0065c0784019703670065c0d8c0197035f0065c032c01c701f30071c1a6c01c700290071c15a401c705910071c1bdc09f9) (ReplayFast.packedGroup 3 0xcb81b98032e07f200cb84b18032e05ce00cb81ba8032e05ca00cb825f8032e07c200cb806b8032e011a00cb80288032e009e00cb81bc8032e13b600cb8065803c60eea00f18088803c60f6200f1826e803c601e200f9836b803e60b8e00f9832c803e6099204fa8078c1dd401e306670078c065c01e301770078c15bc01e303f50078c141c01e303730078c0cf401e303790078c0cc401e303f90078c258c01e302e70078c0dd401e302e50078c12fc01e303e10078c035c01e3008d0078c013c01e309c70078c0ddc01e3032f0078c100401e309db0078c02c401e304d10078c13ec01e304f90078c0e2c01e304150078c123401e303dd0078c06b401e301eb0078c047c01e3013b02184032e032e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xf180cb803c602ee00f182b7803c607ea00f18283803c606e600f1802f803c614b200f1806580d8a00bf008d002fc016c00bf004f002fc008c00bf0073002fc19d400bf0945002fc157c00bf007d002fc034400bf0797002fc129400bf048d002fc0b1400bf0309002fc0edc00bf005f021b4032e032e00cb80bb8032e0ade00cb81fa8032e0a0e) (ReplayFast.packedGroup 0 0xf184b1803c607f200f18173803c606ea00f18172803c6097e00f181f0803c60306))))
def a14 : List (Nat × Nat) := [(1,0x68832e955038817009403f41f20af056827c1320710308104052004), (10,0x5d12aa07101f20ac04c82000e206102080ec03a010), (21,0xba25540e203f41f209904001c40c204101d80bc03a010), (47,0xe2050410007f03881840b603b016008003a010), (50,0xe203f41f20c005682a413e099), (77,0xd605d12aa07101fa0f904c82000e206102080ec03a010), (101,0x6b132f87101fa0f90568264100071030816808203b01700a003a010), (113,0x2e887102820fc07b02f81700ac04c82000c204101d80b003a010), (120,0x35897443880fd07c82b4132080038818408203b01700a003a010), (121,0xd606872e9071023c0ff07c82bc15209902080ec03a010), (128,0x1c404001f40e206102080ec05a01d)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7ef0081c1b34020702410081c11140207023b0081c141c0207005f0081c02b4020705c70081c03bc020701170081c040c023302d1008cc1c5c02330075008cc11ec02330175008cc012c023303e7008cc1a0c023303d3008cc00a4023304b5008cc13f402330619008cc067c02330727008cc162c0233037f008cc14940233085103594040e0a0e010383338040e06d2010381fc8040e06ea0103829e8040e098a010382c08040e0e56010380818046601da0394808bc0304022f0053008bc0694022f032f008bc0d94022f0369008bc0b94022f02e7008bc0594022f02cf008bc0b64022f06b3008bc0e8c022f0569008bc069c022f0103008bc0f24022f0727008bc13f4022f037f008bc067c022f0137008bc161c022f052903e54040e03460103830c8040e07da010380be81bda01e30a3f0078c001c01e3000f0078c002401e300030078c0fe401e309630078c0b9c01e303750078c0b9401e304bf0078c0f8401e300d50078c023401e300590078c013c01e300f10081c0fd4020705650081c141c020703710081c25ec020705f90081c20ac020704fb0081c169c0ab900f1851f803c606b200f181ae803c606c200f181b2803c606d200f18003803c6001e00f18004803c6000600f18081803c6030a00f1800a803c607f200f184b1803c605ce00f181ba803c605ca00f1825f803c607c200f18060803c600ae00f18029803c6138e00f180d5803c60a5600f184ed803c606d600f181b3803c606c600f181af803c606b600f180788045e073a011782a68045e0dca0117845b8045e096a011782e38045e119e011780898045e0bd6011780538045e06e205168089c0dac022703770089c0cbc022703650089c0184022700670089c2364022703950089c0dfc022705410089c04f411a9010384ed8040e12c6010383f78040e0d9a0103804b8090201e303670078c0d8c01e3035f0078c0d6c01e301850078c28fc01e300070078c003c01e300090078c000c01e303790078c005401e303310078c0fe401e309630078c0b9c01e303750078c0b9401e304bf0078c0f8401e3008d0078c271c01e301a50078c0ddc01e3032f0078c06ac01e3052b0078c0d6401e3035d0078c0d8401e303650078c0da401e303bd0078c148401e307b90078c100401e309db0078c0c8401e3083b0078c0dfc01e300670078c01bc01e300f10081c1ccc020700a70081c171c020703710081c281c020706550081c025c020705cd0081c053c020708cf0081c00ac0207019103e6403c612c600f181fc803c605ce00f181ba803c605ca00f1825f803c6001e00f181f0803c6011a00f18033803c600de00f1851f803c6000e00f18004803c6000600f181ac803c606ba00f181b0803c606ca00f181b4803c606ee00f18167803c6004200f18328803c6029e009a8037c01d400df006f02304026e001e009b84e38026e07f2009b84b18026e05ce009b81ba8026e05ca009b825f8026e07c2009b83dd8026e059e009b847e8026e009e009b84a28026e0012009b80288026e000e009b80d58026e0a56009b84ed8026e0056009b82e38026e003e009b84838026e098e009b838c817ca00570a3f0015c001c0057000f0015c0024005700030015c0fe4005709630015c0b9c005703750015c0b94005704bf0015c0f84005700d50015c03040057008d0015c271c005703770015c0cbc005701ab0015c14ac005703590015c0d74005703610015c0d94005703690015c1004005701790015c03bc00570a1d0015c04940057017d050640086138e002184ed8008612c6002183f7800860d9a002184d480902000703790001c0054000703310001c060c000701970001c0fe4000709630001c0b9c000703750001c0b94000704bf0001c0f84000700d70001c02340007004f0001c271c000703770001c0cbc000703590001c0d74000703610001c0d94000703690001c1004000701770001c15bc0007033d0001c16140007002b0001c026c000703f50001c141c000703730001c017c000700f10001c0104000700030010c0d8c004303670010c03e40043065f0010c1c5c004301750010c0084020700b10081c05740d05002181bc8008605ce002181fc8008612c6002181ba8008605ca0021825f8008607c200218027800860e2e00218025800860042010380ba8040e0316010380cb8040e02ee010382b78040e01ae010380298040e138e010380d28040e13b60103826d8040e06b60103832c8040e13e60103850a8040e04120103825a8040e00c2010380408040e11b6094a807cc13ec01f304e1007cc13e401f30415007cc123401f301ad007cc135401f30799007cc04e401f3013b03e64000e032e000380bb8000e0ade000381fa8000e0a0e000381b98000e12c6000381fc8000e05ce000381ba8000e05ca0003825f8000e07c2000380c18000e00be000380208000e01ae000380288000e009e000381ae8000e06c2000384ed8000e06be000381d08000e06b600038001803e60b8e00f9832c803e6099204fa8001c0de4000701110001c199c000701970001c05dc0007056f0001c0fd4000705070001c0dcc0007033d0001c0cc4000703f90001c258c000702e70001c0dd4000702e50001c12fc000703e10001c035c000700c10001c0234000700530001c013c000709c70001c1b5c00070003007cc02c401f304d1007cc13ec01f304f9007cc0e2c01f30415007cc123401f301ad007cc135401f3013b03cc401060aca004181fa8010607f2004184b18010605ce004181ba8010605ca0041825f8010607c20041806b8010600a6004184e38010606ee004181678010605b2004182b48010601f2004182b5801060afe004183a58010609f2004180208040e00ea010382bb8213201f302cf007cc0fe401f30963007cc0b9c01f30375007cc0b9401f304bf007cc0f8401f307bb007cc0b6401f303a3007cc0ab401f300d7007cc014c01f3004f007cc271c01f30379007cc1bdc01f304e3007cc0c5c01f3054b007cc13ec01f3044f007cc012c0829) (ReplayFast.packedGroup 4 0xae06ee002b8003800ae147e002b81ac800ae06ba002b81b0800ae001e002b8004800ae002a002b8001800ae01e2002b81b5800ae06ce002b81b1800ae0742002b80c1800ae14b2002b8081800ae029e002b8333800ae07f2002b84b1800ae05ce002b81ba800ae05ca002b825f800ae07c2002b8060800ae011a002b802d800ae00a6002b84e3800ae065e002b80d5800ae0a56002b81b2800ae06d2002b8200800ae13b6002b80bc800ae01de002b8467800ae024a002b8089800ae02fa002b80158045e014e0117825a8045e0f86011783b38045e06e2011780b4829ea01370377004dc001c01370a3f004dc0d640137035d004dc0d840137000f004dc002401370015004dc000c013700f1004dc0dac01370367004dc0d8c013703a1004dc060c01370a59004dc040c0137014f004dc199c0137035f004dc0d6c013703f9004dc258c013702e7004dc0dd4013702e5004dc12fc013703e1004dc0d94013707bb004dc0de4013709db004dc0594013702d9004dc045c0137065b004d4045e0222011781988045e00c20117846c8045e072a011782ea8045e147a0a3a8081c0de4020701110081c199c0207036b0081c0d9c020703630081c0d7c0207035b0081c060c020701970081c0fe4020709630081c0b9c020703750081c0b94020704bf0081c0f84020700d70081c0304020700530081c013c020709c70081c0694020703770081c0cbc020703650081c0da4020707bb0081c276c0207))
def a15 : List (Nat × Nat) := [(1,0x5d12aa07101fa0f904c82000e206102080ec03a010), (16,0x1abc3880fe07e03e410007102080bc028010), (21,0x358155038809f04c82000c205402080ec03a018), (32,0x6b12aa071010007f03881840b404101d80a403a005), (55,0xb002000c2055028012404001d), (77,0x1ac0aa81c404c82000c204101d8074030005), (120,0xaa81c404c82000c204101d80bc03a018), (124,0xd626890bf05801fa0f405e02b410007f03881840b405401f00dc04001d), (129,0xd6065d2aa07101fc0fc07c82bc15a09904001c40c204101d80a403a010)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9b80778026e0cce009b83f88026e034a009b81ba8026e0a26009b82668026e0e56009b81c48026e0442009b818f8026e122e009b83f98026e11ae009b82148026e0216041e8020c05fc008309db0020c08ac008307d90020c0d640083035d0020c0d84008303650020c0da4008303bd0020c0e6c008302e50020c1a6c008301fb0020c1644008305690368400b60fe2002d84ed800b60416002d8333800b6035e002d83b8800b606d6002d81b3800b606c6002d81ac800b606ba002d81b0800b606ca002d81b4800b6077a002d80bb800b60ade002d83fb800b6067a002d81bc800b60666002d806b800b600aa002d8028800b6009e002d8152800b6097e002d8200800b606ee002d84b1800b614b2002d80f6800b60976002d8301800b6020a002d82ed800b6005a004181c0801060a6a004180ed8010609920041839280106072e004182668010602ba0041807e81882005701af0015c1dc40057036b0015c0d9c005703630015c0d7c005703590015c0d74005703610015c0d94005703690015c0ef4005707f10015c05dc0057056f0015c1fdc005703f90015c258c005702e70015c0dd4005702e50015c12fc005703e10015c035c005700570015c014c005709c70015c0694005703770015c276c005701850015c167c005700390015c1824005707230015c076c005700650015c07b40057054d04a64000e0012000381fc8000e12c6000381738000e06ea000381728000e097e000380078000e07c20003806a8000e011a0003802c8000e00a6000380278000e138e000381bb8000e000e000381978000e13b600038001800ae0b8a002b80e5800ae06b6002b83ec800ae06be002b81b1800ae06ce002b81b5800ae07ea002b801580106039e004184bd801060bf20041803c801060c1e00418080801060ab60041827d80106037a0041825e801060b4e004180dd801060aba00418374806fa005709db0015c0024005700030015c17140057035b0015c0d7c005703630015c0d9c0057036b0015c0fd4005701cb0015c1f64005701770015c065c005704bf0015c1124005703f90015c258c005702e70015c0dd4005702e50015c003c005703e10015c035c005700530015c013c005709c70015c0ddc005700070015c0cbc005703790015c15bc005701d10015c0054005701bf0015c00ac0083018b0020c0bb4008302d10020c0f8c008307170020c01d40083047b0020c06e4008301750020c012c008300470020c0f4c0083009b0020c010401d703e70075c00a401d704b50075c15fc01d701950075c020401d7067d0075c03b40389009b84ed8026e037e009b81bc8026e0666009b82e28026e06b6009b81af8026e06c6009b81b38026e06d6009b81fc8026e12c6009b81ba8026e05ca009b825f8026e07c2009b80608026e00aa009b84e38026e06ee009b80dd8026e0f3e009b83ba8026e020a009b83328026e037a009b83e68026e0152009b81e78026e02ba009b80e08026e0ad6009b837d8026e0d5e009c8015c000c005700090015c276c0057000f0015c17140057035b0015c0d7c005703630015c0d9c0057036b0015c065c005701770015c001c0057056f0015c0744005700150015c06fc0057033d0015c0de4005703330015c0fd4005701cb0015c1f64005703f90015c258c005702e70015c0dd4005702e50015c12fc005703e10015c035c0057008d0015c0154005700530015c13e40057057f0015c15f4005702fd0015c00ac013701bb004dc1b44013701bd004dc017c01f1002b81fc800ae12c6002b81ba800ae05ca002b825f800ae07c2002b806b800ae13b6002b80e8800ae0b8a002b81ad800ae06be002b81b1800ae06ce002b81b5800ae07ea002b80e5800ae0fb2002b827c800ae0afe002b80cc800ae129e002b8333800ae0182002b802a800ae138e002b81bb800ae0eea002b80de800ae0152002b81e7800ae0262002b80e0800ae0302002b8075800ae0d5e0776800ac0fe4002b0963000ac0b9c002b0375000ac0b94002b04bf000ac0f84002b00d7000ac0304002b0057000ac271c002b07bb000ac0ddc002b077d000ac1cdc002b04f9000ac17b4002b0317000ac0b440745000384ed8000e0012000382a48000e06ae000381fc8000e12c6000381738000e06ea000381728000e097e000380078000e07c20003806a8000e011a0003802c8000e00a6000380288000e009e000384e38000e06ee000380038000e065e0003851f8000e08020003800a8000e030600038001800ae01e2002b80158026e07ea009b82b28026e0a0e009b81b88026e0d9a009b84bd8026e0bf2009b803c8026e0c1e009b82ad8026e0ca2009b80a78026e09f6009b825e8026e0b4e009b823f8026e124e009b852c8026e0252009b80338026e02fa009b81b18026e09b2009b80928026e0bb2009b807781702005700f10015c28fc005700070015c003c005700090015c000c005700150015c060c005703f90015c258c005702e70015c0dd4005702e50015c12fc005703e10015c013c005703590015c0d74005703610015c0de4005701770015c276c0057036b0015c0d9c005703630015c0d7c005703a10015c29640057035b0015c040c0057002b004dc062c01370717004dc196401370175004dc233c01370683004dc057c0f99002b804d800ae06d6002b81b3800ae06c6002b81af800ae06b6002b851f800ae01e2002b8003800ae001e002b8004800ae002a002b80c1800ae14b2002b8001800ae13b6002b82a4800ae06ae002b81fc800ae12c6002b8173800ae06ea002b8172800ae097e002b81f0800ae01aa002b8046800ae00a6002b8028800ae009e002b8431800ae0a56002b81ac800ae06ba002b81b0800ae06ca002b81b4800ae0056011382e38044e0226011781b88045e0bf20117803c8045e0c1e011784c68045e0812011784948045e0ad2011783ec8155a022703750089c007c022704c70089c141c022706410089c19cc022708770089c01cc022706750089c157c0227001b0089c0b0c0799) (ReplayFast.packedGroup 3 0xd180ed80346099200d183928144a01370379004dc044401370377004dc0cbc01370401004dc0ccc0137033d004dc16140137017f004dc199c013701af004dc1dc40137036b004dc0d9401370369004dc0ef4013707f1004dc05dc0137056f004dc1fdc013703f9004dc258c013702e7004dc0dd4013702e5004dc12fc013703e1004dc035c013700c1004dc016c01370053004dc271c013701a5004dc276c0137090b004dc026c01a300230068c255401a300d10075c088401d703d30075c235c01d7037f0075c028c01d709b30075c0f5c01d7094d0075c066401d7017d03fa4026e06f2009b80888026e0dae009b83f28026e06ee009b81978026e0802009b81998026e067a009b82c28026e1216))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6670068c0de401a303770068c1acc01a306d70068c1f3401a305350068c05f401a3010b0068c12d401a306370068c15fc01a3019502924026e035e009b81b28026e06d2009b81de8026e0fe2009b80bb8026e0ade009b83fb8026e07f2009b84b18026e05ce009b81ba8026e05ca009b825f8026e07c2009b806b8026e00a2009b84ed8026e0136) (ReplayFast.packedGroup 0 0x1a3))))
def a16 : List (Nat × Nat) := [(1,0x2aa071010006102080ec03a018), (10,0x6b10e202000fe071030810405e01d), (21,0xba25540e203f41f209904001c40c004101d80bc03a010), (22,0x2e8955038814107e83e4132080030010407603001700a003a010), (32,0x2fd1744aa812c0940380158071030010407803b01b80c0052010), (77,0x32e87101fa0f905782b413208003881800a804101d80a403a010), (104,0x1d58e061c40bf04a01fa0f906a02bc15409f04c821010007f03880e0060029)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x67104f840026019e0009853f81aea000f09110003c258c000f03790003c0ef4000f01970003c00bc000f04910003c033c000f00570003c0154000f004f0003c1484000f03750003c0b94000f03770003c0b9c000f08b30003c002c000f08990003c1e54000f066d0003c2194000f08130003c12ec000f06030003c01dc000f08850003c0b84000f02dd0003c0ea4000f046b0003c1824000f06df0003c0dcc000f050704f84000e147e000381ac8000e06ba000381b08000e06ca000381b48000e077a000380038000e001e0003800180026118a0009806f8002601b600098017800260fd607f68001c003c000700070001c28fc000709db0001c258c000700090001c000c0037002d000dc0dac00370367000dc0d8c0037035f000dc0d6c003705c5000dc258c0037002d000dc0dac00370367000dc0d8c0037035f000dc0d6c003703f9000dc0b9c00370375000dc0b94003704bf000dc0f84003700d5000dc016400370051000dc013c00370359000dc0d7400370361000dc0d9400370369000dc0de400370177000dc276c0037002b000dc00e4003703a1000dc199c0037001b000ec00a4003b0111000ec0104003b05c7000ec007c003b0045000ec1fac003b022f000ec25ec003b05f9000ec144c003b001d002ec0f0c00bb076d002ec0d2c00bb017d002ec05bc00bb0221002ec053407d9004581bc801160222004581988011606d6004581fc8011612c6004581738011606ea0045817280116097e004581f08011601ae0045802880116009e004584e38011606ca004581b48011606ee004584ed801160fde0045836680116048200458283801160b6a00458264801160e4a004581ca80116098a00458168801160be20045834b8011611ce004580bd8011605b6004581c38011602da0045830c801160836004580d0801160fb6004584b4801160a66037e8020c0de4008301110020c0cc4008306670020c0fe4008309630020c0b9c008303750020c0b94008304bf0020c0f84008300d50020c0164008300530020c013c008309c70020c0ddc0083032f0020c1eec008304010020c276c008308050020c03bc0083022f0020c25ec008305f90020c1fbc008305130020c053c008301250020c042c0083010d0020c0104008b00cd0022c12f4008b09dd0022c05ec008b02e10022c0b64008b07090022c0d54008b021d0022c03a4008b07db020d4010602fa00418115801060fb2004181de801060736004180d2801060ab6004184a68010600f6004180cf80106147a021c8014c05fc005309630014c00b40053036b0014c0d9c005303630014c0d7c005303f90014c0b9c005303750014c0b94005304bf0014c0f84005300550014c014c0053004f0014c271c005303590014c0d74005303610014c0d94005303690014c0e7c005300410014c1a6c005304bb0014c180c005307eb0014c1644005305690014c0f9c005306cd0014c145c00530029037b4006e12c6001b80168006e06d6001b81b38006e06c6001b81ac8006e0072001b81d08006e0cce001b80158006e06be001b81ad8006e07f2001b81738006e06ea001b81728006e097e001b81f08006e01ae001b802d8006e00b2001b802a8006e00a2001b80278006e138e001b81ae8006e06c2001b81b28006e06d2001b83dd8006e06f2001b81bb8006e02ee001b84ed8006e14b2001b81ce8006e0976001b83018006e01e6001b81f38006e0fde001b83668006e0482001b81178006e0476001b83f38006e0b8e001b800f8006e0b6a001b800d8011610be004581ca801160eda004580b780116057e0045809880116008a005d8064813f20073002b001cc258c0073002d001cc0dac00730367001cc0d8c0073035f001cc0d6c007303f9001cc0b9c00730375001cc0b94007304bf001cc0f84007300d5001cc016400730057001cc014c0073004f001cc271c007301a5001cc0ddc0073032f001cc0d640073035d001cc0d8400730365001cc0da4007303bd001cc1004007309db001cc00e400bb0091002ec171c00bb0655002ec201400bb00ef002ec0e6c00bb022b002ec08bc00bb097b002ec1f6400bb05f9002ec1fbc00bb0513002ec053c00bb0125002ec05f400bb056d002ec0174012701ed0049c12d40127094d0049c0f6c012700cd0049c024c0133078f02544017612c6005d81fc8017605ce005d81ba8017605ca005d825f8017607c2005d84ed80176100a005d81178017612f6005d80c280176005a005d81b580176034a005d81b28017606d2005d841d8017600ba037e8048c271c012303f90048c258c012302e70048c0dd4012302e50048c12fc012303e10048c167c012307330048c1fac012302cf001040176030a005d80d28017613b6005d825f801761076005d81fc8017612c6005d81738017606ea005d81728017607c2005d806a801760182005d802b80176009e005d84e38017606ee005d8197801760802005d81bc801760caa005d84028017601de005d8117801760bf2005d83f7801760a26005d80a780176024a005d80be801760212005d82b6801760132005d8066801760122005d802e8026e016a04a8804cc08ac013307d9004cc0ef40133039b004cc0a9c013301a5004cc156c0133038f004cc1a5401330557004cc01ec01330383004cc14ec01330099004dc120c0137021d004dc17540d1d002d80d5800b60cf207708015c0fe4005709630015c0b9c005703750015c0b94005704bf0015c0f84005700d70015c0154005700530015c013c005709c70015c0ddc0057032f0015c0d640057035d0015c0d84005703650015c0da4005703bd0015c1004005703790015c05dc005709db0015c06bc005707f10015c0ccc0057056f0015c0cf4005707710015c0e6c0057022b0015c1fdc0057036b0015c1f64005703670015c0d8c0057035f0015c00ac005b020b0016c00b401370041004dc161401370111004dc026c01d7018b0075c0b4401d700d10075c076c01d705f10075c1a5c01d708e70075c05ec01d7021d0075c05b40de1) (ReplayFast.packedGroup 3 0x379000cc0ef400330197000cc00bc00330491000cc014c003300cf000cc0dd400330911000cc1b2400330377000cc16c400330027000cc0ccc003300d7000cc023400330059000cc015c003302e5000cc0fe4003304bf000cc1424003304c5000cc27c4003304f3000cc27a400330a0d000cc0fac003302e1000cc21c40033067f000cc00641195001b81bc8006e0666001b806b8006e019e001b80468006e06ea001b836e8006e0ce2001b83a48006e0cc200bc8007c06bc001f09110007c258c001f03790007c0ef4001f01970007c00bc001f04910007c033c001f00550007c013c001f03750007c0b94001f08b30007c2194001f08130007c01d4001f02e10007c001c001f08110007c1b74001f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1d81b5800760666001d81968007601ae001d80468007600b2001d81728007607f2001d825f800760032001d828380076148a001d81b9800761292001d8021800760c12001d84f4800760c4a001d8303800760cd2001d80ce80076014a001d81878007610ea001d81bf80076031e001d8293800760266001d84f3800760d860636800cc258c0033) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1d81bc8007606ca001d81b480076077a001d80cb80076005e001d82488007600a6001d80678007606ea001d8488800760d92001d82d880076004e001d80d7800760012) (ReplayFast.packedGroup 0 0x7606ee001d80778007612c6))))))
def a17 : List (Nat × Nat) := [(1,0xaa81c402080ec03a018), (3,0xd5e1c407f03e00f8070030815008203b01780b403a011), (4,0x358871028207c038018408203b), (7,0x6af2aa87101fa0f8038018408203b01780b403a011), (12,0x3811abc3880fe07e81e40e006102d015008203c01d80bc052011), (13,0xd5e5550e205041fc0fd07c03c0180080038018407c03c01d80e004001d), (14,0x19743880fe07e83e01e209f04c81e40e006102d015008203c01d80bc052011), (22,0x6b10e203e40c0020)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4f0013c0dd4004f02e50013c0b9c004f09db0013c2184004f037b0013c1984004f001f0013c22e4004f00270015c0dc4005700790015c219c0057089d0015c16dc0057063b039c4009e13b6002784b18009e06f2002781de8009e032e002780178009e0922002780148009e06d6002781b38009e06c6002781af8009e06b60027800f8009e06ea002781728009e05ce002784308009e06f6002783308009e01ae002780678009e011a0027802d8009e00b2002780278009e07f20027825f8009e0f76002780d78009e0666002784088009e06e60027805e8009e0186002784f48009e119a0027831d8009e0e72002781658009e0592002781668009e05e20027844e8009e148a002783838009e1162002783348009e0d46002781e58009e010e0950800fc06dc003f01e3000fc18ec0e71001784b18005e06f2001781ac8005e06ba001781b08005e06ca001781b48005e077a001780cb8005e005e001782488005e0052001781b58005e06ce001781b18005e06be001781ba8005e05ca001781738005e002e001f80118007e004e001f800f81e1a005300cf0014c0fd400530a7f0014c0dec0a0d0027806a8009e019e0027836e8009e0cc20028800fc0d64003f035d000fc0d84003f0365000fc0da4003f0017000fc008c003f039f000fc007c004f06510013c2444004f09630013c0de4004f03bd0013c065c004f002f0013c1244004f00d50013c033c004f005b0013c015c004f00530013c0fe4004f03770013c0dd4004f02e70013c246c004f08370013c29fc004f092f0013c16c4004f00270015c21bc005700370015c1bfc005703fd0015c24c4005704b90015c1ae40057016f0015c0c14005703950015c03bc005704790015c05d406a1002981de800a60a420029836e800a60ce200298433816e2004709110011c0ef4004701970011c00bc004705210011c1ee4004703f90011c0de4004703750011c258c004708b30011c01d4004700790011c0df4004703710011c141c0035001f80c28007e1222001f84b18007e06f2001f81ac8007e06ba001f81b08007e06ca001f81b48007e077a001f80cb8007e005e001f82488007e01aa001f80678007e00a6001f82908007e06ea001f81728007e0d9a001f82838007e0e92001f81fa8007e06d6001f81b38007e06c6001f81af8007e000e001f841b8007e004e001f82c98007e003a001f848f81b7a003b0963000ec1b34003b073d000ec141c003b03bd000ec065c003b002f000ec1484003b0377000ec0dd4003b0873000ec16c4003b099f02e64001e1222000784b18001e11660007803a8001e00f20006800bc2444002f0963000bc0de4002f0359000bc0d74002f0361000bc0d94002f0369000bc0ef4002f0197000bc00bc002f0491000bc0234002f0051000bc013c002f0375000bc0b94002f03f9000bc12fc002f02e7000bc06bc002f0009000bc0dac002f0367000bc0d8c002f035f000bc0074002f03a1000bc248c002f0661000bc0004002f0811000bc19c4002f001b000bc0e7c002f001f000bc0dfc002f01c3000bc1b54002f098d000bc25ac002f0877000bc005c0ce9001b84b18006e0922001b80678006e00aa001b80278006e05ca001b84098006e13e2001b81718006e05c2001b82d58006e008e048a8000c258c000303790000c0d640003035d0000c0d84000303650000c0da4000303bd0000c065c0003002f0000c1244000301af0000c00240003036b0000c0d9c000303630000c0e840003035f0000c2444000300cf0000c0154000300530000c013c000303750000c0b94000303f90000c12fc000303770000c0b9c0003001b0000c1e1c0003080b0000c1e04000308b30000c002c000308990000c1e54000304bb0000c180c0003039d0000c1a6c000300770000c1874000305b10000c1b240003081d0000c11ac000305170000c0ea4000303730000c00040047071d03984007612c6001d81bc8007606b2001d81ae8007606c2001d81b28007606d2001d81de80076032e001d8017800760922001d80d7800760012001d81b58007606ce001d81b18007606be001d848880076019e001d80468007600b6001d802b8007600a6001d81ba8007605ca001d81fc8007606ee001d817380076030a001d800780076073e001d800e8008e0ca2002384088008e0dba002383388008e0cc2002382848008e0fb2002381c28008e003e002381bf8008e0046002981ce800a60a9a002982d8800a60d92002981fb800a6006e0029837f800a607fa00298498800a609720029836a800a602de00298182800a6072a00298077800a608f2002980ba80d42004708110011c19c4004703770011c0cb40047004f0011c065c004703750011c0284004700e70011c1b540047097f04c64007e06f2001f80ac8007e0666001f81b48007e077a001f80cb8007e005e001f84b18007e00e2001f83858007e00d2001f827a8007e08c2001f81ca8007e0326001f803b8007e0f4a001f83cc80e1a003b0963000ec0de4003b0359000ec0d74003b0361000ec0d94003b0369000ec0ef4003b0197000ec00bc003b0491000ec06bc003b0009000ec0dac003b0367000ec0d8c003b035f000ec003c003b039f000ec0614003b0911000ec014c003b0521000ec0dd4003b02e5000ec0fe4003b04bf000ec0b9c003b001b000ec20dc003b0027000ec164c003b001d000fc1984003f091f036f4007612c6001d81bc8007606ca001d81b480076077a001d80cb80076005e001d82488007600a6001d81ba8007605ca001d848880076004e001d82c98007605ce001d825f8007607f2001d800d80076035e001d80048007606d6001d81b38007606c6001d81af8007606b6001d806b80076019e001d802d8007600b2001d80278007606ee001d848e800760b62001d836480076003e001d800c80076003a002382db8008e0a0e002385228008e06e6002381658008e0c12002383558008e0cd2002381ab8008e104e0638800fc008c003f0597000fc27bc003f0987000fc0b7c0f39) (ReplayFast.packedGroup 3 0x180cb80006005e000181bc80006092200018173800060006000180148000606d6000181b38000606c6000181af8000606b60001801380006002e000184528000606f600018330800060d6e000184888000601ae0001806780006011a0001802d8000600ae000180298000607f20001825f8000606ee000181998000610220001831f800060002000f805e8003e13d2000f84668003e001e002b8304800ae0e46002b831d800ae106e002b81c9800ae0b62002b8355800ae05e206688013c258c004f03790013c0d64004f035d0013c0d84004f03650013c0da4004f03bd0013c065c004f002f0013c1244004f00290013c0dac004f03670013c0d8c004f035f0013c0d6c004f00d50013c033c004f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3690000c0ef4000301970000c00bc000304910000c0354000300030000c00a40003036b0000c0d9c000303630000c0d7c0003035b0000c009c000300170000c2294000306b70000c0dec000300010007c008c001f03710007c24bc106d000184b18000606ea0001817280006147e000181ac8000606ba000181b08000606ca000181b480006077a) (ReplayFast.packedGroup 0 0xc258c000303790000c28fc000303590000c0d74000303610000c0d940003))))
def a18 : List (Nat × Nat) := [(0,0xe203e00e006102080ec03a018), (3,0x35787101fc0f8038018408203b01780b403a011), (13,0xe046af05d82000f206102a010407c03b01b80b403a011), (14,0x6af0e205f02f012807f03f00f206102080c005e029), (15,0xba455507802400e0010), (17,0xd5e1c407e03e00c204101d80b403a011), (19,0xba25550e203e00e006102080ec03a010), (20,0x35887102820f8038018408203b)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4384558010e017a004381b58010e0d560043829e8010e06ce004381ab8010e0b76004381b18010e00da004383e38010e0b620516800bc258c002f0375000bc0b94002f0001000bc271c002f0379000bc28fc002f0359000bc0d74002f0361000bc0d94002f0369000bc0ef4002f0197000bc00bc002f0491000bc266c002f006b000bc035c002f00cf000bc015c002f0003000bc0fe4002f0041000bc0e7c002f001b000bc00ac002f00170021c0fd4008703630021c0dac06cd004180008010600d6004184e38010612c6004181bc80106147e004181ac8010606ba004181b08010606ca004181b480106077a004180cb80106005e004182488010601820041802d8010600b20041802b8010600aa0041802680106009e004181fc8010605ce0041844b801060f2a00418336801060dce0041825d801060c06004183a980106074a0466800dc0de400370159000dc194400370963000dc0dd4003702e5000dc271c00370359000dc0d7400370361000dc0d9400370369000dc0ef400370197000dc00bc00370491000dc266c003702e7000dc198400370333000dc033c003700c1000dc02340037004f000dc12fc00370401000dc05dc003709db000dc006c008300370020c0e74008300390020c0dfc008300a10020c039c008301070020c1094008309390020c067c008301150020c05140083018f0020c1d940083012b0020c21d40083040d0020c0cdc008306690020c10f4008301a3031a400e606f2003980ac800e6066600398200800e606ee0039852d800e600e6003982cb800e60abe003980b8800e609ae003983d2818a2006f09c7001bc033c006f0057001bc014c006f0377001bc0dd4006f06e5001bc16c41349001b84b18006e06ea001b81728006e06b2001b81ae8006e06c2001b81b28006e06d2001b81de8006e032e001b80178006e06f2001b82488006e05ce001b83308006e06b6001b84e38006e011a001b802d8006e07f2001b81fa8006e0a16001b84b58006e1156001b81b58006e0d56001b827a8006e06fe001b81ab8006e072a001b800d800de0c720037816a800de13f60037817c81f0200370377000dc0cb400370401000dc0de400370333000dc1e9400370585000dc194400370963000dc0dd4003702e5000dc0d640037035d000dc0d8400370365000dc0da4003703bd000dc065c0037002f000dc1244003702e7000dc1984003709c7000dc014c0037004f000dc03bc00370163000dc1ac40037039d000dc11e4003709a7000dc03ec1241001784b18005e06ea001781728005e06b2001781ae8005e06c2001781b28005e06d2001781de8005e032e001780178005e06f2001782488005e05ce001783308005e00d6001784e38005e01ae001780678005e00ae001781fc8005e00560017800d8005e002e039e8015c141c00570a6901b94005e030a001784b18005e06ea001781728005e06b2001781ae8005e06c2001781b28005e06d2001781de8005e032e001780178005e06f2001782488005e05ce001783308005e0666001784e38005e01ae001780678005e011a001781fc8005e097e001781bb8005e07ea001782858005e12d6001784558005e017a001781b58005e0d560017829e8005e12f2001781bf8005e06ae001780b181912000309630000c0de400030a3f0000c0d640003035d0000c0d84000303650000c0da4000303bd0000c065c0003002f0000c1244000300d50000c013c000300030000c0ddc000309db0000c0004002f01ab000bc0cbc002f00170015c2184005700090015c0dc4005706cd0015c027c005708e90015c17e4005706510015c0724005700ef050d4002613b6000980d7800260ff600098004800ae003e002b81b5800ae06b6002b81b3800ae06c6035e800bc0ddc002f0001000bc0cbc002f01ab000bc258c002f0379000bc28fc002f0359000bc0d74002f0361000bc0d94002f0369000bc0ef4002f0197000bc00bc002f0491000bc0354002f004f000bc000c002f03f9000bc12fc002f0375000bc2024002f0671000bc15e4002f0749000bc0dac002f0367000bc0d8c002f035f000bc0d6c002f06b7000bc005c0057063d0015c0dc4005706510015c17e40057098f0015c286c005700ef036a4005e097e001784048005e0af2001781b58005e06ce001781b18005e06b2001781ae8005e06c2001781b28005e06d2001783388005e0a12001783ec8005e070a001782858005e1222001780d58005e12c6001781bc8005e077a001780cb8005e005e001782488005e01ae0017802a8005e009e001782908005e07f2001780bb8005e035e001782b78005e101e001780568005e0daa0017800b800ae0742002b8510800ae005600378459800de00160037803a800de141200378025800de009206048015c1954005701af0015c0d640057035d0015c0d84005703650015c0da4005703bd0015c1484005704bf0015c065c005701770015c15bc0057080f0015c0cf4005703790015c0ccc005708090015c15e40057036b0015c0d9c005703630015c0d7c005706710015c2444005703770015c0cbc005701ab0015c035c0057008d0015c01640057004f0015c00bc005702a50015c0fe4005704010015c0b9c005709630015c0e7c005701110015c1614005706d70015c1acc005700b10015c0e34005704c50015c28240057007f0015c249c005701ad0015c064c0057007705084005e06be001784888005e12c6001781bc8005e09220017806b8005e00ae0017802a8005e06b2001781ae8005e06c2001781b28005e06d2001781de8005e06ea001781728005e097e001781bb8005e05ce001783048005e0e46001781fb8005e001e001781cf8005e0cda001784328005e0976059a8007c0664001f01850007c0ddc001f00ef0007c0cf4001f03790007c0ccc001f035f0007c0cbc001f00530007c1eec001f04010007c0dd4001f05850007c0194001f08530007c0e74001f054d0007c1b5c001f08ef0007c12dc001f07e50007c05a4001f05830007c05c40851) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4583a9801160e52004581d28119a008709630021c0dd4008702e50021c271c008703790021c0d640087035d0021c0d84008703650021c0da4008703bd0021c065c0087002f0021c12440087099b0021c0b9c008706610021c01ac008700d70021c033c008703f90021c0e7c008700430022c141c008b0a5d0022c0dcc008b03630022c2084008b00c30022c2964008b048904d24010e073e004384b18010e06ea004381728010e06b2004381ae8010e06c2004381b28010e06d2004381de8010e032e004380178010e06f2004382488010e05ce004383308010e0666004384e38010e01ae004380678010e011a004380298010e009e004381fc8010e097e004381bb8010e07ea004382858010e028e) (ReplayFast.packedGroup 2 0x4584b18011606ea00458172801160002004584e38011606f20045851f8011606b2004581ae8011606c2004581b28011606d2004581de80116032e00458017801160922004584cd8011600d6004580608011600b60045802c8011600aa0045802680116009e004581fc8011605ce0045844b801160016004583ca80116097600458301801160236))))
def a19 : List (Nat × Nat) := [(0,0x7100e006102080ec03a018), (4,0xaaa1c40a083f41f20700308104076010), (7,0x18d8ba21c40a083f41f20c0056827c13206501e00e006002f), (11,0x5fa0e203f41f009903c818408203b0178074030011), (13,0x5fa2e895543880ff07e83e015a09903c81c40c205002080ec05e01d), (21,0x7030e205f82f012e07f02000f207101f00e006002f), (27,0x7030e20504100079038810405e029), (28,0x34487102f016008e03fc1fa0f805682a410007903881840a805001d80e004001d), (32,0x7100f2061024010407602f0168074030011), (33,0x5fa2e895543880fe07e83e0132079038818408203b01700b003a011), (34,0x7101f0079030810407602e0168074030011)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3690020c0ef4008301970020c00bc008303790020c12440083004f0020c033c0083008f0020c0b9c008306610020c01ac008300d50020c0104008b05b70022c141c008b03710022c0c44008b05f90022c01e4008b06e30022c21a4008b04b10022c2274008b040901d940106030a004181ba8010612c6004181bc8010606b2004181ae8010606c2004181b28010606d2004181de80106032e00418017801060922004180628010606d6004181b38010606c60041817280106009e0041806780106011e00418173801060cc2004181bb80106065a004184e38010601aa004180468010600ae004182908010607f2004184338010612d6004184558010606e20041835c801060a7a0041827a801060e7a004184bc801060b9a004181ca801060552004180738010606420041848a80106092e004180cc80106071e0a6c800bc000c002f0a3f000bc0d64002f035d000bc0d84002f0365000bc0da4002f00170020c0104008b037b0022c141c008b08a50022c0fd4008b035b0022c0dac008b035f0022c0d9c06c50041800b8010600020041803580106034a004184b18010606f20041851f8010606b2004181ae8010606c2004181b28010606d2004181de80106032e004180178010609220041806780106011a004180018010606ea004181728010605ce004183308010600820045832180116008a00718024801c606be007181b1801c606ce007181b5801c60ac2007182b1801c6139a00718435801c60d56007180ca801c60b120071831f801c607260071826b801c60c760071826f801a60f4a083c8024c01ac009309c70024c033c009300c10024c014c009303590024c0d74009303610024c0d94009303690024c0ef4009301970024c00bc009303770024c0dd40093035b0024c1f1c009300490034c16c400d306310034c1c0400d3030304d24010612c6004181ba8010605ca0041800080106138e004181bc80106147e004181ac8010606ba004181b08010606ca004181b480106077a004180cb80106005e0041824880106133600418173801060cc20041800b8010600d60041806b80106019e004180468010600ae00418027801060006004181fc8010606ee00418020801a600ba006981ad801a609be006981af801a606c6006981b3801a606d6006981fa801a612b200698015801a6007206b4802ec01ac00bb09c7002ec030400bb0059002ec0ef400bb0197002ec00bc00bb0375002ec0b9400bb03f9002ec012400bb05b7002ec18ec00bb0393002ec1aac00bb02c9002ec0acc00bb02b5002ec0abc00bb02cd002ec0bc400bb0889002ec1efc00bb098903f040126011a0049802d80126077a004980cb80126005e004981fc8012612c600498285801261156004983558012607260049831d8012605aa004984fd8012605f207c08021c0de4008703330021c0dd40087002b005e4005e0002001780358005e138e001780d28005e12c6001781bc8005e147e001781ac8005e06ba001781b08005e06ca001781b48005e077a001780cb8005e005e001782488005e019e001780608005e011a001780018005e06ea001781728005e07f2001781bb8005e05ce0017800b8010e06be004381b18010e06ce004381b58010e07ea004384e68010e0a0e004384b68010e032a004381bd8010e0cc2004384358010e14ba0043841f8010e0b12004381b98010e09ae004383288010e02b2004380218012609b60049802280126029a004983238012608660049807780126024608f28021c258c008703f90021c0dd4008702e50021c0004008709c70021c0de400870a3f0021c0d640087035d0021c0d84008703650021c0da4008703bd0021c065c0087002f0021c1244008700cf0021c005c0087035f0021c0d8c008703670021c0dac008703f50021c141c0087037b0021c03040087096d0021c0b9c008706610021c2974008704d90021c0ddc0087032d0021c01ac008701a50021c12fc008709db0021c0614008709590021c0104008704390021c133c008700e70021c29541485001780008005e00d6001784e38005e12c6001781bc8005e147e001781ac8005e06ba001781b08005e06ca001781b48005e077a001780cb8005e005e001782488005e01820017802b8005e00aa001780298005e0006001782908005e06ea001781728005e05ce001781ad8005e002e004381bd8010e1246004381558010e0a0e0043839e8010e012e0043844d8010e07ea004382858010e12d60043836f8010e0d56004381ab8010e116a004380238010e0086004981cf8012600160049837080126148e0a488023c141c008f03f50023c0dac008f03670023c0d8c008f01850023c0d64008f035d0023c0d84008f03650023c0da4008f03750023c0e74008f054d0023c1b94008f05eb0023c1d340a2d004381bb8010e01de004381b58010e065a004381bc8010e0666004384e38010e12c6004381b28010e06d2004381de8010e032e004380178010e0922004380608010e009e004381ba8010e05ca004382008010e05ce004381908010e0142004381ee8010e06fe004383eb8010e00860047817e8011e0f7e004784b88011e02e2004781ca8011e0f4a06288021c271c008709630021c0de4008704910021c03040087005b0021c015c008703f90021c100c008705430021c25a4008703f70021c1674008707c90021c05bc0087017503ad4005e0002001780358005e138e001784b18005e06f20017851f8005e06b2001781ae8005e06c2001781b28005e06d2001781de8005e032e001780178005e0922001780678005e0182001780468005e00a6001780018005e06ea001781728005e07f2001781bb8005e05ce001783308005e13360017800b8010e008a004381cf8010e0086004780238012614ba004981b18012614b2004982d8801260c620049838080126060609a48023c0d74008f03610023c0d94008f03690023c258c008f03f50023c22ac008f036b0023c0654008f04f50023c0d9c008f03950023c0d8c008f07a50023c20f40741) (ReplayFast.packedGroup 3 0x41802280106018a004180208012606d6004981b38012606c6004981af8012606b6004980248017600ba06428022c0ef4008b05210022c1ee4008b037b0022c0df4008b0507046e40106034a0041825f80106032e004182238010606b2004181ae8010606c2004181b28010606d2004180118010600d6004184e38010612c6004181bc80106077a004180178010609220041806a80106019e004180608010600a6004181ba8010605ca004181bb801061336004180628010606d6004181b38010606fe004181b18010606be004181cf8010600820045852c80116125e004582d8801160c6200458380801160606086e8020c258c008303750020c0b94008303590020c0d74008303610020c0d940083))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3f90011c12fc004702e70011c258c004707930011c1934004703c70011c0e740047016f0011c068c004700e70011c172c0047098304694005e0002001784b18005e06f20017851f8005e06b2001781ae8005e06c2001781b28005e06d2001781de8005e032e001780178005e0922001780018005e06ea001781728005e00d60017800b8008e0046) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x3590011c0d74004703610011c0d94004700610011c0e54004700630011c0e1c004701890011c271c004703690011c0ef4004701970011c00bc004703750011c0b940047) (ReplayFast.packedGroup 0 0x47))))))
def a20 : List (Nat × Nat) := [(11,0xe203e00c204101d8074030011), (17,0x1ac0bf45d10e2058025c12807f83f419209903c81c40c205102080bc04601d), (33,0x76b35787102fc1780b004b81fc0fd06002000f2071030815007c03b01c00c005e020), (35,0xed45fa2e887102e012e09402a010007102800e005e011), (52,0x7101fe0fd06f033c15e0ad)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x581728001607f2000584b1800160a1600058284800160072000581bf8001610660005828180016114e000582f78001601460005800280106015e00418416816620073033d001cc0de400730333001cc0ddc007302e7001cc258c00730137001cc1de400730587001cc1a0c007307fd001cc05d400730431001cc1c5c00730193001cc14f4144d0031819e800c60802003181bc800c60666003181bb800c6065e003182c2800c600d6003180cb800c602ee003182b7800c6138e003180d2800c606b2003181ae800c606c2003181b2800c606d2003181de800c6005e003181ba800c605ca0031825f800c613b6003184b1800c60a0e00318287800c607ea00318285800c612d6003181b5800c60d56003181b3800c606ae003181b1800c60c720031852c800c607420031832a800c60222003183d6800c60dae003183f2800c6016200318490800c60bde003181bf800c60ef2003182c3800c611ae003183fe800c6072a00318218800c60de6003180c98289a00370197000dc05dc0037056f000dc0d640037035d000dc0d8400370365000dc0da4003703bd000dc00bc0037001b0018c0d7c006303630018c0d9c0063036b0018c0fd4006300150018c0dcc0a0d001b80c28006e00d6001b80cb8006e02ee001b82b78006e06ee001b81978006e138e001b80d28006e12c6001b81bc8006e06b2001b81ae8006e06c2001b81b28006e06d2001b81de8006e005e001b82488006e00ae001b802a8006e009a001b81fc8006e097e001b84ed8006e0036003180c1800c6077e00318018800e610ca003983a9800e608720039830b800e60d26003980bd800e60d36003980b4800e602fa041c800dc01ac00370197000dc05dc0037056f000dc06bc003709c7000dc258c00370379000dc0d640037035d000dc0d8400370365000dc0da4003703bd000dc00bc00370491000dc035c003700c1000dc015c00370053000dc013c003703f9000dc12fc00370377000dc0dd4003702e7000dc0e7c0037001b001cc0dcc0073077d001cc02e40073077f001cc261400730609001cc1c8c0073007d001cc0f1c00730743001cc0f0400730453001cc0ec400730011001cc004c00730477001cc123c0073000d028c4006e00d6001b80cb8006e02ee001b82b78006e138e001b81ac8006e06ba001b81b08006e06ca001b81b48006e077a001b80178006e06ea001b81728006e097e001b82838006e012e001b80238006e12d6001b803281912002f0001000bc258c002f0379000bc28fc002f0359000bc0d74002f0361000bc0d94002f0369000bc0ef4002f0197000bc00bc002f0491000bc0354002f00cf000bc013c002f0003000bc0dd4002f02e5000bc0b9c002f09db000bc005c00370861000dc0dec00370661000dc008c0037001b001cc0dc40073008f001cc01e40073082f001cc219c0073067703b14008e0366073a800dc258c00370375000dc0b9400370001000dc271c00370379000dc28fc00370359000dc0d7400370361000dc0d9400370369000dc0ef400370197000dc00bc00370491000dc000c003709db000dc005c00370861000dc0dec0037099b000dc0b9c00370661000dc033c00370053000dc0fe4003704bf000dc0ddc0037001b0011c0d7c004703630011c0d9c004704d90011c0dac004708190011c26e400470023001cc1a940073010f001cc1dd4007304dd001cc16c40073008502b54008e06ea002381bd8008e0cc2002381b58008e13720023806b8008e019e002380468008e00b60023802b8008e00aa002380278008e032e002381bc8008e06ee002380bb8008e0086002384ac8008e012a0023826e8008e09be0023801c8008e020e002380318008e00c20023808a8008e09aa0023837a8135a00370963000dc0dd4003702e5000dc271c00370379000dc0d640037035d000dc0d8400370365000dc0da4003703bd000dc065c0037002f000dc1244003709db000dc21840037037b000dc266c00370549000dc0d5c003700c1000dc0164003703f9000dc1eec003702e7000dc0d6c00370819000dc0dac00370367000dc0dfc00370363000dc006c004700230020c18ec008307390020c0b24008302b30020c0ad4008302af0020c0104008b088b0022c2224008b08fd0022c0e7c008b006d04114010612c6004181bc8010606b2004181ae8010606c2004181b28010606d2004181de80106032e00418017801060922004180278010605ce0041844e80106138e004180678010600a2004181ba8010605ca004181fc80106097e004184ed80106011200418045801060c5e0041839080106036a0041807b82962004703770011c0cb4004709c70011c258c004703790011c0d640047035d0011c0d84004703650011c0da4004703bd0011c065c0047002f0011c1244004700530011c0dd4004702e50011c0fe4004704bf0011c0b9c004709db0011c1e4c00470a590011c0e74004700f70011c039c004701d30011c25fc13f9001b81ac8006e06ba001b81b08006e12c6001b81ba8006e05ca001b84e38006e06f2001b81b28006e06d2001b81de8006e032e001b80178006e0922001b84ed8006e10c2001b81bd8006e1336001b81ad8006e1032001b81b58006e06fe001b81738006e0cc2001b806b8006e019e001b80608006e011a001b802d8006e00b2001b802b8006e00a6001b80288006e009e001b81fc8006e097e001b80218006e0046001b800d80106073e0041844b8010600620041839c801060c76004182db8010613f6004184558010605f207c08011c0de4004701590011c1944004709db0011c0d6c004708190011c0ccc004703590011c0d74004703610011c0d94004703690011c0ef4004701970011c00bc004703750011c0b94004703f90011c0ddc004702e70011c258c004700630011c0184004703870011c0e54004700230020c18ec008307390020c0bc40083089d0020c142c008307d90020c064c008309910020c0224008308950020c21fc008307d50020c18bc008304330020c04f40369) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x584b18001606ce000581b18001614b2000581d080016022200058002800e60b6e0039801c8010606fe004184198010609fe00418453801060bde004180b680106001a0041840a8010602f60041837880e1a00730197001cc05dc0073056f001cc0dcc0073033d001cc100400730379001cc0ccc00730377001cc0cbc00730585001cc069400730369001cc12fc007302e7001cc276c00730963001cc04dc00730779001cc161c00730683001cc1ff400730175001cc10c400730717001cc064c0073089d001cc289c0073062b001cc1aac007306f3001cc13e400730083001cc242400730357001cc0e54007308d7031c40016138e000581b28001606d2000581de80016032e000580178001606ea) (ReplayFast.packedGroup 2 0x73036b001cc0de400730333001cc0fe400730375001cc258c007300f9001cc13e400730073051340016032e000580bb800160ade000580188001606e6000584e38001606b2000581ae8001606c2000581b28001606d2000581de80016005e000581ba8001605ca000581fc8001606f2))))
def a21 : List (Nat × Nat) := [(2,0x3441748ba25550e2058025011c08803f41f20ad04c81c40c204101700b003a011), (11,0x7101f006102080ec03a018), (13,0x5d12aa87101fa0f904c81c40c204101d80bc03a011), (17,0x55504c0240030010), (24,0x1da8ba45d12aa87102c012808e03f41f20ad04c81c40c204101700b003a011), (28,0x1a2438817e0b003f41e80ad04001fc0e206102a010403a011)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x2b50009c0abc002702cd0009c0bc40027050b0009c2224002707bf0009c1f84002707d90009c14e4002707c902294004602ee001184ed80046032e0011825f800460892001180008004600d6001184e38004612c6001181bc80046147e001181ac8004606ba001181b08004606ca001181b480046077a001180178004609220011806b8004601820011802b800460006001181fc8004606ee001181ba80046002a001183be800460172001183bf800460c120011839180046032a00118041800460102001181e3800460e86001181e0800460b86001181ca800460022001380098006e0e22001b80b281f82000b006b0002c0cf4000b01970002c05dc000b056f0002c271c000b09630002c0de4000b03590002c0d74000b03610002c0d94000b03690002c0ef4000b002f0002c1244000b00d70002c0234000b004f0002c0dd4000b02e50002c0fe4000b07bb0002c0ddc000b02e70002c006c000b000b0002c0014007f035f001fc136c007f0363001fc0d9c007f036b001fc0fd4007f0565001fc141c007f0373001fc00c4007f05e9001fc0b44007f0717001fc01d4007f065b001fc1364007f07bf001fc2134007f004b001fc05ec007f0587001fc0034007f03d3001fc1854007f04d5001fc04fc007f0149001fc04b4087d003981bc800e606ee0039807681492006301970018c05dc0063056f0018c0d9c0063036b0018c0fd4006305070018c0dcc0063006b0018c0cf4006309c70018c035c0063008d0018c0fe4006304bf0018c0de4006303770018c258c006304f90018c123400630a270018c253c006306130018c1844006304d50018c064c006300730018c06640063057b0018c03fc006307cb0018c14cc09b1000b80358002e138e000b84b18002e06f2000b81de8002e032e000b80178002e0922000b806b8002e00aa000b80288002e009a000b80278002e07f2000b81ba8002e05ce000b84598002e00160031844c800c60f2a00318409800c6097600318301800c60e260031803a800c6148e00318394800c60d56003181d3800c606ae00318018800e606e60039801c800fe075e003f8264800fe0e560474801cc209c00730505023a400c6138e00318060800c600b20031802a800c6077a003180cb800c6005e003181ba800c605ca003181fc800c606ee00318173800c6055600318283800c60c820031844d800c612d600318506800c614920031823a800c6007e0031834c8159a000b035b0002c006c000b006b0002c0cf4000b01970002c05dc000b056f0002c0de4000b03330002c0ddc000b032f0002c258c000b03590002c0d74000b03610002c0d94000b03690002c0ef4000b002f0002c1244000b00d70002c0234000b00530002c0134000b004f0002c1004000b02e70002c0e7c000b05850002c00c4000b03730002c00140073036b001cc158400730563001cc1aac00730357001cc00e40083018b0020c0f8c008307170020c195c008306390020c05d4008300810020c27cc09ad) (ReplayFast.packedGroup 4 0x11000ac0e7c002b069b000ac12ec002b0603000ac1644002b0569000ac0054006302d30018c1274006300bf022f4005605ce001584ed8005612c60015831d800560e720015815980056113a00158411800560326001580cc800560af607ca8008c0de4002301110008c15040023014b0008c1de4002307d10008c1a7c0f95000d84e38003612c6000d81bc800360922000d806b8003600ae000d80278003606ea000d81728003607f2000d825f800360f76000d81bb8003605ce000d84ed80036002a000d83be800360172000d8304800360e46000d81b580036078e000d81b38003606c6000d81af8003606b6000d831d800360e72000d8164800360566000d815a80036055e000d844e800361046000d8044823f2000b01970002c05dc000b00170002c15bc000b00010002c271c000b09630002c0de4000b0a3f0002c0d64000b035d0002c0d84000b03650002c0da4000b03bd0002c00bc000b04910002c000c000b03750002c0b94000b03f90002c1eec000b02e70002c01ac000b00050006c18fc001b00110006c190c001b000b0006c006c001b00130006c0d6c001b04df0006c0d7c001b01110006c0d8c001b03670006c00c4001b02eb0006c0bb4001b02d10006c01d4001b084d0006c05b4001b000d007a4006e00b6001b81de8006e032e001b80178006e05ce001b816a8006e0f2e0a248009c01ac002700c10009c016c002700590009c18ec002703930009c1aac002702c90009c0acc0027))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x365000ac0da4002b03bd000ac065c002b002f000ac05dc002b056f000ac2184002b0373000ac0034002b06a5000ac0cf4002b09c7000ac258c002b0379000ac1244002b0055000ac014c002b004f000ac0dd4002b02e5000ac0ddc002b02e7000ac0184002b0067000ac2364002b0395000ac0dfc002b0137000ac14c4002b0587000ac0e74002b) (ReplayFast.packedGroup 1 0x3183ec800c60cd20031829c800c60f920452800ac276c002b035b000ac2064002b036b000ac0d64002b035d000ac0d84002b))))
def a22 : List (Nat × Nat) := [(2,0xe203f40c204101d8074030011), (5,0x35795543880fe038818408203b01700b403a011), (6,0x155438808003f81c40c204101d80bc03a010), (8,0x3880fd07c83981b00cf066832415e0ad), (9,0x3579748aaa1c40a0826010007f038818407c0380180088030011), (10,0xbf45d12aa87101fa0f904c81c40c205102080ec03a010), (13,0x6af0e205040fe061028010404601d), (24,0xe061c40b804e810007f03901c40cc06402800f806001a), (28,0x7101bc0cf057827c134099)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1348 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1348 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1348 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1348 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1348 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1348 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1348 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1348 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1348 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1348 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1348 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1348 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1348 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1348 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1348 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1348 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1348 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1348 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1348 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1348 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1348 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1348 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1348 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1348 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1348 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1348 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1348 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1348 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1348 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1348 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1348 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1348 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1348 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1348 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1348 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1348 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1348 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1348 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1348 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1348 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1348 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1348 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1348 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1348 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1348 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1348 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1348 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1348 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1348 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1348 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1348 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1348 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1348 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1348 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1348 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1348 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1348 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1348 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1348 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1348 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1348 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1348 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1348 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1348 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1348 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1348 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1348 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1348 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1348 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1348 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1348 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1348 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1348 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1348 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1348 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1348 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1348 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1348 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1348 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1348 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1348 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1348 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1348 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1348 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1348 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1348 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1348 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1348 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1348 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1348 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1348 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1348 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1348 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1348 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1348 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1348 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1348 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1348 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1348 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1348 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1348 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1348 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1348 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1348 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1348 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1348 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1348 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1348 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1348 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1348 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1348 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1348 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1348 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1348 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1348 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1348 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1348 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1348 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1348 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1348 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1348 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1348 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1348 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1348 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1348 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1348 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1348 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1348 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1348 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1348 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1348 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1348 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1348 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1348 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1348 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1348 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1348 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<1348 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<1348 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<1348 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<1348 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<1348 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 64, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<1348 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg143 : ∀ i : Fin 64, outRef (9152+i.val)%2≠0 → outRef (9152+i.val)/2<1348 ∧ newAt (outRef (9152+i.val)/2)=(9152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg144 : ∀ i : Fin 64, outRef (9216+i.val)%2≠0 → outRef (9216+i.val)/2<1348 ∧ newAt (outRef (9216+i.val)/2)=(9216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg145 : ∀ i : Fin 64, outRef (9280+i.val)%2≠0 → outRef (9280+i.val)/2<1348 ∧ newAt (outRef (9280+i.val)/2)=(9280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg146 : ∀ i : Fin 64, outRef (9344+i.val)%2≠0 → outRef (9344+i.val)/2<1348 ∧ newAt (outRef (9344+i.val)/2)=(9344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg147 : ∀ i : Fin 64, outRef (9408+i.val)%2≠0 → outRef (9408+i.val)/2<1348 ∧ newAt (outRef (9408+i.val)/2)=(9408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg148 : ∀ i : Fin 64, outRef (9472+i.val)%2≠0 → outRef (9472+i.val)/2<1348 ∧ newAt (outRef (9472+i.val)/2)=(9472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg149 : ∀ i : Fin 64, outRef (9536+i.val)%2≠0 → outRef (9536+i.val)/2<1348 ∧ newAt (outRef (9536+i.val)/2)=(9536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg150 : ∀ i : Fin 64, outRef (9600+i.val)%2≠0 → outRef (9600+i.val)/2<1348 ∧ newAt (outRef (9600+i.val)/2)=(9600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg151 : ∀ i : Fin 64, outRef (9664+i.val)%2≠0 → outRef (9664+i.val)/2<1348 ∧ newAt (outRef (9664+i.val)/2)=(9664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg152 : ∀ i : Fin 64, outRef (9728+i.val)%2≠0 → outRef (9728+i.val)/2<1348 ∧ newAt (outRef (9728+i.val)/2)=(9728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg153 : ∀ i : Fin 64, outRef (9792+i.val)%2≠0 → outRef (9792+i.val)/2<1348 ∧ newAt (outRef (9792+i.val)/2)=(9792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg154 : ∀ i : Fin 64, outRef (9856+i.val)%2≠0 → outRef (9856+i.val)/2<1348 ∧ newAt (outRef (9856+i.val)/2)=(9856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg155 : ∀ i : Fin 64, outRef (9920+i.val)%2≠0 → outRef (9920+i.val)/2<1348 ∧ newAt (outRef (9920+i.val)/2)=(9920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg156 : ∀ i : Fin 64, outRef (9984+i.val)%2≠0 → outRef (9984+i.val)/2<1348 ∧ newAt (outRef (9984+i.val)/2)=(9984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg157 : ∀ i : Fin 64, outRef (10048+i.val)%2≠0 → outRef (10048+i.val)/2<1348 ∧ newAt (outRef (10048+i.val)/2)=(10048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg158 : ∀ i : Fin 64, outRef (10112+i.val)%2≠0 → outRef (10112+i.val)/2<1348 ∧ newAt (outRef (10112+i.val)/2)=(10112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg159 : ∀ i : Fin 64, outRef (10176+i.val)%2≠0 → outRef (10176+i.val)/2<1348 ∧ newAt (outRef (10176+i.val)/2)=(10176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg160 : ∀ i : Fin 64, outRef (10240+i.val)%2≠0 → outRef (10240+i.val)/2<1348 ∧ newAt (outRef (10240+i.val)/2)=(10240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg161 : ∀ i : Fin 64, outRef (10304+i.val)%2≠0 → outRef (10304+i.val)/2<1348 ∧ newAt (outRef (10304+i.val)/2)=(10304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg162 : ∀ i : Fin 64, outRef (10368+i.val)%2≠0 → outRef (10368+i.val)/2<1348 ∧ newAt (outRef (10368+i.val)/2)=(10368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg163 : ∀ i : Fin 64, outRef (10432+i.val)%2≠0 → outRef (10432+i.val)/2<1348 ∧ newAt (outRef (10432+i.val)/2)=(10432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg164 : ∀ i : Fin 64, outRef (10496+i.val)%2≠0 → outRef (10496+i.val)/2<1348 ∧ newAt (outRef (10496+i.val)/2)=(10496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg165 : ∀ i : Fin 64, outRef (10560+i.val)%2≠0 → outRef (10560+i.val)/2<1348 ∧ newAt (outRef (10560+i.val)/2)=(10560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg166 : ∀ i : Fin 64, outRef (10624+i.val)%2≠0 → outRef (10624+i.val)/2<1348 ∧ newAt (outRef (10624+i.val)/2)=(10624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg167 : ∀ i : Fin 64, outRef (10688+i.val)%2≠0 → outRef (10688+i.val)/2<1348 ∧ newAt (outRef (10688+i.val)/2)=(10688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg168 : ∀ i : Fin 64, outRef (10752+i.val)%2≠0 → outRef (10752+i.val)/2<1348 ∧ newAt (outRef (10752+i.val)/2)=(10752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg169 : ∀ i : Fin 64, outRef (10816+i.val)%2≠0 → outRef (10816+i.val)/2<1348 ∧ newAt (outRef (10816+i.val)/2)=(10816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg170 : ∀ i : Fin 64, outRef (10880+i.val)%2≠0 → outRef (10880+i.val)/2<1348 ∧ newAt (outRef (10880+i.val)/2)=(10880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg171 : ∀ i : Fin 58, outRef (10944+i.val)%2≠0 → outRef (10944+i.val)/2<1348 ∧ newAt (outRef (10944+i.val)/2)=(10944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<11002) : outRef i%2≠0 → outRef i/2<1348 ∧ newAt (outRef i/2)=i := by
  by_cases he0_86 : i<5504
  · by_cases he0_43 : i<2752
    · by_cases he0_21 : i<1344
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
          · by_cases he15_18 : i<1152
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
            · by_cases he18_19 : i<1216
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
      · by_cases he21_32 : i<2048
        · by_cases he21_26 : i<1664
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
          · by_cases he26_29 : i<1856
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
        · by_cases he32_37 : i<2368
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
          · by_cases he37_40 : i<2560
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
            · by_cases he40_41 : i<2624
              · have h := routePg40 ⟨i-2560,by omega⟩
                rw [show 2560+(i-2560)=i by omega] at h
                exact h
              · by_cases he41_42 : i<2688
                · have h := routePg41 ⟨i-2624,by omega⟩
                  rw [show 2624+(i-2624)=i by omega] at h
                  exact h
                · have h := routePg42 ⟨i-2688,by omega⟩
                  rw [show 2688+(i-2688)=i by omega] at h
                  exact h
    · by_cases he43_64 : i<4096
      · by_cases he43_53 : i<3392
        · by_cases he43_48 : i<3072
          · by_cases he43_45 : i<2880
            · by_cases he43_44 : i<2816
              · have h := routePg43 ⟨i-2752,by omega⟩
                rw [show 2752+(i-2752)=i by omega] at h
                exact h
              · have h := routePg44 ⟨i-2816,by omega⟩
                rw [show 2816+(i-2816)=i by omega] at h
                exact h
            · by_cases he45_46 : i<2944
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
        · by_cases he53_58 : i<3712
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
              · by_cases he56_57 : i<3648
                · have h := routePg56 ⟨i-3584,by omega⟩
                  rw [show 3584+(i-3584)=i by omega] at h
                  exact h
                · have h := routePg57 ⟨i-3648,by omega⟩
                  rw [show 3648+(i-3648)=i by omega] at h
                  exact h
          · by_cases he58_61 : i<3904
            · by_cases he58_59 : i<3776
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
      · by_cases he64_75 : i<4800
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
          · by_cases he69_72 : i<4608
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
        · by_cases he75_80 : i<5120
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
          · by_cases he80_83 : i<5312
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
  · by_cases he86_129 : i<8256
    · by_cases he86_107 : i<6848
      · by_cases he86_96 : i<6144
        · by_cases he86_91 : i<5824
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
        · by_cases he96_101 : i<6464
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
          · by_cases he101_104 : i<6656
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
      · by_cases he107_118 : i<7552
        · by_cases he107_112 : i<7168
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
          · by_cases he112_115 : i<7360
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
        · by_cases he118_123 : i<7872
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
          · by_cases he123_126 : i<8064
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
    · by_cases he129_150 : i<9600
      · by_cases he129_139 : i<8896
        · by_cases he129_134 : i<8576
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
          · by_cases he144_147 : i<9408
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
      · by_cases he150_161 : i<10304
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
        · by_cases he161_166 : i<10624
          · by_cases he161_163 : i<10432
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
          · by_cases he166_169 : i<10816
            · by_cases he166_167 : i<10688
              · have h := routePg166 ⟨i-10624,by omega⟩
                rw [show 10624+(i-10624)=i by omega] at h
                exact h
              · by_cases he167_168 : i<10752
                · have h := routePg167 ⟨i-10688,by omega⟩
                  rw [show 10688+(i-10688)=i by omega] at h
                  exact h
                · have h := routePg168 ⟨i-10752,by omega⟩
                  rw [show 10752+(i-10752)=i by omega] at h
                  exact h
            · by_cases he169_170 : i<10880
              · have h := routePg169 ⟨i-10816,by omega⟩
                rw [show 10816+(i-10816)=i by omega] at h
                exact h
              · by_cases he170_171 : i<10944
                · have h := routePg170 ⟨i-10880,by omega⟩
                  rw [show 10880+(i-10880)=i by omega] at h
                  exact h
                · have h := routePg171 ⟨i-10944,by omega⟩
                  rw [show 10944+(i-10944)=i by omega] at h
                  exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<11002 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<11002 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<11002 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<11002 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<11002 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<11002 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<11002 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<11002 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<11002 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<11002 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<11002 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<11002 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<11002 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<11002 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<11002 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<11002 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<11002 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<11002 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<11002 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<11002 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<11002 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 4, newAt (1344+i.val)<11002 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1348) : newAt i<11002 → wantedMask (newAt i)=get4 s23 i := by
  by_cases he0_11 : i<704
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
    · by_cases he5_8 : i<512
      · by_cases he5_6 : i<384
        · have h := newPg5 ⟨i-320,by omega⟩
          rw [show 320+(i-320)=i by omega] at h
          exact h
        · by_cases he6_7 : i<448
          · have h := newPg6 ⟨i-384,by omega⟩
            rw [show 384+(i-384)=i by omega] at h
            exact h
          · have h := newPg7 ⟨i-448,by omega⟩
            rw [show 448+(i-448)=i by omega] at h
            exact h
      · by_cases he8_9 : i<576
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
  · by_cases he11_16 : i<1024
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
        · by_cases he14_15 : i<960
          · have h := newPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
          · have h := newPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
    · by_cases he16_19 : i<1216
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

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
