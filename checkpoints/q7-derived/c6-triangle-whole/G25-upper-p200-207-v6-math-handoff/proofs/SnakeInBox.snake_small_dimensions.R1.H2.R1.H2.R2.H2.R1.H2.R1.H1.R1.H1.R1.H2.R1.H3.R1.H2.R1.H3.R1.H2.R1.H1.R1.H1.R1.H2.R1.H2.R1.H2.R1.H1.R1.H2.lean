import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x958655295043ef0fc50470cc904895b256095002ae3bc4efe0758ef5074cef219706a6286255f954253f953e53e0fa4b0b0c80b0894f4a8124248fb23dc7180f944e413cc4e513744dc06902f30f803ee04243e10f703db04181050ba02e50b9029d0a582a90a782990a5c10003f0198 else (if page < 2 then 0x37ecdfd5b98d4f59116d85becc3d30fd5d93118c4d31315d42a98ab62a955882ab96b556187ad1e6c79a560079e1e7557b1e8079f58b157e572c4d7141559f57391964b625702c690582c56594962a57f95be56395508c22448f01243073a1d207633eaa58995ba562954e54213e656d else 0x974e5d297425cd97165a4967659395e256b957254c5f265d1973e5cc95dd40c973a5cb968a58595da569956a54a5ead30f4c796db4c865ca966a590961257595a255995251a8469d1c159690fe43f510044255e0402d00a406d58e404d58d56410169706599963e58395d25679562548)) else (if page < 4 then 0x6b2daca6b25a397e6d41a507d4175079e7e4cc53354cb933477861917811be787da1f387c1ac6856dac4854dac2853dc627ecdbd27ee1bce7ed1bcc7ec1e9e6aa5e946a9de90733dce06a41cd57345cd06a31a8b6ec1c6367699d77169c5467559d36e89b44672d9c769fda7e69f1a7a else (if page < 5 then 0x4719110418101f3c3ceb83858d533144b222aec91a226c7c114283fd0adc1e6055a4e48dd6381933e5178c163068c3e27e947623d88f224e920224a94661d287821de913a1dd91360b9814e05d91c206181464737dfa441910de24789de299191cca58196105829c6b6fb2453914a451 else 0x3168b8c2e28b892e20b872e18b852e10b672d64b4c2ca89b826d49b426cc9b126c09af26b898c2604970253c92d207081117105c317085c117005bf16f85bd16f05a31650584157854414aa3fb540584c60c982e604980d5fe97cc5efd7b85eb97a25c7d70b5bc96c25a555a9565124e))) else (if page < 9 then (if page < 7 then 0x52e54b852dd4b452ad4a952a14a752954a352894a1527949c526d49952614974e0d13444c913144c112f44b912d44b10934249091424108f423908d423108b41a0f733dc8f713dc0f6f3db8f6d3db0f6b3d14f213950e51393ce3832accaa32a4ca8329cca63294ca43288c8331d4c63 else (if page < 8 then 0x79aa4ae92aa04388ca34c80ca22c8b65f5986fde6c84d1e638cfa12f689e12679899fb79799fa796dbd36ee5ba16a019d967299c66a0d9c15afd7830004b1e56912d52a60ffb2268eb7223ceab0508ea638dc88c04a48861fe42ea0b8819204100f1983e60253294c9531d4c052fd4be else 0x391147e437d105980d6503860de086e5a1a9141b8d90747e821e116a42e4f9e53d97545b496265e656b2572005c55dd82b53e561c8d253c78b592ce615d847980660097fe5fd97ea5f997e25f797d146a72e0ae072e48a9371149a0ddcd9079e24b494ae1ff9446163943e5107f1a4c3)) else (if page < 11 then (if page < 10 then 0x8e65aeb09ad6e27f4dc8e6b4213f81d5aec6fc9ad58a962a96bc5cfc7255c8a7291a72841616e85bdc32844850c5c6425687940874bd13e328111089830a456eae2ca70a0fed4065f955dae60566fcfa82ef09ed7309cb6622002e181a4822fa5c1a84f816b4b6438036150e3685976c else 0x8db9ab56b7c5e47e3d97b646d67a36109f319d8c0c29a536c211c1af51e143d0dc8b95370567c3730dbf0980e850eb83ac09881f407dd47551dc447113c49548bd21f48844ac08d437807f5e3d7011cf17445c09700a3c98f2dcf37ab1d0b6c25b12711a1e97429d0e6c9dc4c8cb9fa9) else (if page < 12 then 0x6f09a1d1bac0890dd83750da8830823cc187f840880479696790204f0c1c11320a81b598346131c2875122387095a6d6a75b9447f1198d8209dca3a5a914f755e162757250bb3e816f753e116c3cdd5ad4e1431933fd69a8e1918e87b4e7b3b0c24204902e0220c2da36dd4637794135 else 0x217c44d0c2931f3eb870c7d71a110945e2c2b3d4702f6848546e48d05c343174bde3685fb9c35295976a0a16606398c82b2355797210c2258430ddb2a1cb8d43ccf053c110596124a9e5d4963c0e8e1101e2a16b5a980ab5dc869a0a05aa57d062657d2d5617bb99ff3cb0417194a60a)))) else (if page < 20 then (if page < 16 then (if page < 14 then 0x1aa87551ad8a2a70643990c613140834614211473004d1d6457687b36841dc57d21ab382962ff29199d25b68ac004f98435f954c3171856914d8b3a25091375298e6633b037d12648bf13252e73b010530d7ce7c4f993e7462c30b0d0cacd0594a4811c9026058c42e4c98da2182cd8f else (if page < 15 then 0x2e38cac1f34e2d314986c42f084818ad21b6014db4118caad4d15a1e5e30159690cda10e596c50eede4c28d9b633cb51b812be4b65414d9d5dc06472f74d7b466424e112c4230eccaea2f90be240a4be55c302163f212e10b18257084813920dc36142f86f61ba01e94094a2e6fa8bd5 else 0x630d8d06cd5a5163347ed63498cc618d1f31278c4327bc85e87a82343ae488d215972270c587d702068452c5fa179247734bc4e0487a03a40e803b10904e6927c57f04bd5591370c83a11624bc89cdf930b21c9166f16c61f305bb36ecdc982c16a20c50a5417d949f3dd49ee3384bbd)) else (if page < 18 then (if page < 17 then 0x2afc31c62cd960465c8b64d8c8d62acd638700524986bddc469b1abd0c04a271a010d07a02090530973893fc09e1188df0467d36b051124a4920395342085b3f9619e29f88a738399dd6f553ff7251e72463cc144bc197364c97d50151b3463f98c60149c81381dd9744d98cf26e9a50 else 0x11ee1a41d71d358020ed216850de089160408809145b2dbd72a6d4955fb54c4383593322951da785199e5f6c891145dcce6c5e1d870e8ad208fa604657c06d129cdc52bd44201070a331b120444cf06f12f98ce708686834f652ed1ad42ee29383b708711810e702272b283903430aba) else (if page < 19 then 0x6686248949853c7a0597d8201c43520c56a77c9d7278e5f8a7f761b88a0dca37905946924d7fc89f60b7928e4fd3cf01201e461df383126436a90788855e0229fe18f6a91a22678e118287c3dd680e2302110cea40d59a441d61b41df4a7a514a2377fa0f1c8621bc58070a6d7ba1dd7 else 0x17f43c32ab248180287a74d686d8138cd4a6218c0a650c711410cf5455cd1d98afa07422cc2743984ffa6a794b064fd6cf732dddc703dbc634f8710109d1835a95cf9146e5f23d041610d94d5234b8fb605c9bf3380d7741ad0e0165a196474e97d977d61865846223663c7cb7b61f0d))) else (if page < 23 then (if page < 21 then 0x1548c9372813a246c78c2971a566a54e123829afe7961b324dbce053824e1441d85903084fbf0c3973d65b43d91b2837314702be01b968b7e49cfa15c0a47341050b4010d9448e42b88fe54f506f80aa842975085f857a593135f3ffcbb930f0a7b029dbdb185565263507fc51ecfd2 else (if page < 22 then 0x63907c302161964e81c365fb062435d09eb1a8c68e2ff1f131a80f1b35cc3ca0f208c885502c11d15545795c22d64a415c7d91f763c68f420d01d8b4ca9c4069d18785b261245bd19ac301d2ef3698c1546898022894a014d3cd3b2b14fc52b18bcb45dd9f36ad12d66985d9c75cdde3 else 0x6b692df7c49b2171ccb4261ac73d1ca4a7c2884689461057d1a14d2743c8d261a20a300a4cd4e2300d1b77cddfe3d2d1857701d748aa9d41045c11a37fc77a3edddaf288d3081ce1dca5a35a2568005c57b814a097506734f5994710bdc3440193db1c34dab5571ecf1be8dba7b8e225)) else (if page < 25 then (if page < 24 then 0xa604ba1de04cc27c12e94c14a131914695011411d4b5d0cc48681691b1c62e46ec6332874bee1d0dca1011c2190b38a6e5d787675aac38718a435e33ac23617f873264d472848886d986e81dc77740a628f132b7b5843718a86321218fd319c8a4a431d2ee4758bdb28803051830bed else 0x35715f972752cf71f5d9f3f614fa7b9dee5503d9256885eb27bae00e7fc57187fb960b8061f7735d5c3068519521c5064833f91ca194da201f160241b447c7105043239c5f4a33bc6551f086f27fa46581f11ef77e75f1a7cb8f31257a02e790c6fc1ec40cc0ebc6592f8c77b01815ff) else (if page < 26 then 0x5ba9e991dfd1b1148c17115b456e1c4864d3d60d02464065b46c0304290a28928c83601bb12315c945981c7226d3fd8552374c5370e1467b1a5c84e374439a74156aa1eb06b05a28bd62fdc39b2fe4c2e227cdd40d98dd22fc416f0ea53183754bc62f30a0c344ca95769004d75ad8ab else 0x26131e39ab232347847e502bb652922a76186d61794a37)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x1be466139105844a385791c0a0241c7c7167e4857615f8441109a0ef10dd6ce1ae042e29205811d188771fb521936d06bc1fd845b1f14a474a197a25e911bf1c0469c1b199d9836464717ba2762ae86b429352701eb87cd199461e5e8c7240a007c71fe91f51e8c7c41e3989d49e9279 else (if page < 2 then 0x9952654157265499505789952654995265499526549952654995265430ce6540e24c5699505809950dd5518602d1f3c57f1ce5dcb2b00e379952654741e65429de65499526549950e391575e0080709129951de076e874415dc71799526541f2e65400051f21c8df37199e01f302c715 else 0x9952654995265499526549952654995265499526549952654995265499526549952654995009599526549952654995265499526549952654995265499526541fbc714995265499526549952654995265444b665421e265449c66541b6c66b99526549952654995265499526542266654)) else (if page < 4 then 0x995265499526549950696995265499526545a0e6549952654183e65499526549952654995265499526541ace65420126549950d9d99506629952654995265499526547caa654995265499526549952654995265499518b1995265499504219952654995265499526549951f549952654 else (if page < 5 then 0x995265499526549952654995265499526549952654995265499526549952654995265499526549950797995199b995079899526549952654995265499526549950725995265499526549952654995265499526549952654995265499526549952654995265499526541a7e6549952654 else 0x99526549950d3b995265499526549952654995265499526549952654995265499526549952654995265499507199952654995265499526549952654995265499526549952654995265499526549952654995265499526549952654995265499526549952654995265499526549952654))) else (if page < 9 then (if page < 7 then 0x995265499526549952654995265499526549952654995265419a26549952654995265499526549952654995265499526549952654995265499526541e46654995265499526541c366549952654995265499506c499506639952654995265499526549952654995265499526549952654 else (if page < 8 then 0xd766549952654995265499526549952654995265499526549952654995265499526549952654995076299506b21b4a65499526541e6a6549952654995265499526549952654995265469da65408a6654026e65499526541c98d9f99506c599507b69952654995265419226549952654 else 0x9952654995265499526549952654995265499526541f9e65499526549952654995265499526549952654995265499526549952654995265499526549952654995265499526549952654995265499526549952654597a6549952260995265499526549952654995265499512439952654)) else (if page < 11 then (if page < 10 then 0x99526549952654995265499526549952654995265499526549952654995265499526549952654995265499526549952654995265499526549952654995265499526549952654995265499526549952654995265499526549952654995265499526549952654995265499526549952654 else 0x99526549952654995265499526549952654995265499526549952654995265499526549952654995265499526549952654995265499526549952654995265499526549952654995265499526549952654995265499526549952654995265499526549952654995265499526549952654) else (if page < 12 then 0x99526549952654995265499526549952654995265499526549952654995265499526549952654995265499526549952654995265499526549952654995265499526549952654995265499526549952654995265499526549952654995265499526549952654995265499526549952654 else 0x99526549952654995265499526549952654995265499526549952654995265499526549952654995265499526549952654995265499526549952654995265499526549952654995265499526549952654995265499526549952654995265499526549952654995265499526549952654)))) else (if page < 20 then (if page < 16 then (if page < 14 then 0x99526549952654995265499526549952654995265499526549952654995265499526549952654995265499526549952654995265499526549952654995265499526549952654995265499526549952654995265499526549952654995265499526549952654995265499526549952654 else (if page < 15 then 0x99526549952654995265499526549952654995265499526549952654995265499526549952654995265499526549952654995265499526549952654995265499526549952654995265499526549952654995265499526549952654995265499526549952654995265499526549952654 else 0x99526549952654995265499526549952654995265499526549952654995265499526549952654995265499526549952654995265499526549952654995265499526549952654995265499526549952654995265499526549952654995265499526549952654995265499526549952654)) else (if page < 18 then (if page < 17 then 0x99526549952654995265499526549952654995265499526549952654995265499526549952654995265499526549952654995265499526549952654995265499526549952654995265499526549952654995265499526549952654995265499526549952654995265499526549952654 else 0x99526549952654995265499526549952654995265499526549952654995265499526549952654995265499526549952654995265499526549952654995265499526549952654995265499526549952654995265499526549952654995265499526549952654995265499526549952654) else (if page < 19 then 0x99526549952654995265499526549952654995265499526549952654995265499526549952654995265499526549952654995265499526549952654995265499526549952654995265499526549952654995265499526549952654995265499526549952654995265499526549952654 else 0x99526549952654995265499526549952654995265499526549952654995265499526549952654995265499526549952654995265499526549952654995265499526549952654995265499526549952654995265499526549952654995265499526549952654995265499526549952654))) else (if page < 23 then (if page < 21 then 0x99526549952654995265499526549952654995265499526549952654995265499526549950d42995265499526549952654995265499526549952654995265499526549952654995265499526549952654995265499526549952654995265499526549952654995265499526549952654 else (if page < 22 then 0x99526549952654995265499526549952654995265499526549952654995265499526549952654995265499526549952654995265499526549952654995265499526549952654995265499526549952654995265499526549952654995265499526549952654995265499526549952654 else 0x99526549952654995265499526549952654995265499526549952654995265499526549952654995265499526549952654995265499526549952654995265499526549952654995265499526549952654995265499526549952654995265499526549952654995265499526549952654)) else (if page < 25 then (if page < 24 then 0x995265499526549952654995265499526549952654995265499526549952654995265499526549952654995265499526549952654995265499526549952654995265499526549952654995265499526549952654995265499526549952654995265443f6654995265499526549952654 else 0x99526549952654995265499526549952654995265499526549952654995265499526549952654995265499526549952654995265499526549952654995265499526549952654995265499526549952654995265499526549952654995265499526549952654995265499526549952654) else (if page < 26 then 0x99526549952654995265499526549952654995265499526549952654995265499526549952654995265499526549952654995265499526549952654995265499526549952654995265499526549952654995265499526549952654995265499526549952654995265499526549952654 else 0x2654995265499526549952654995265499526549952654)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then (0x4b423b2d08ccb4223880b404a00dc405a02b006e202f01680afb01680ac017d80bc05a02b94847e5211d948447480c4052009c405e029013e701b80bc04fb80bc04e007ce037014809f7014809c00fb80bc052027c202100c80470808403a011c202100e80663e11d8f84663e1118e84663a111ba01d00a8036d80ec03a01bec03a01b005f601f00e806e32111c20590108066b80dc03e017ae03700c805f700f806402f840a2021008d1018804401b880bc02200f9e02f00f803e780bc02200f9e01f008803ef00f804401f7804401e007bc02200f005e202d0088036680b403a00db403a00d002cd016804401b3403a011006da01d0088036d008803400bd008803400b6807401a00b9a011006802ed0088034017880a402200984032011004c9014806401324052011004c900c8044013480640220099201900480172011004801648064012007,0xa430a2d0a170a0109d409a7097a094d0920090a08f408de08b008830855082807fa07cd07a0077207440716070006ea06d406be06a8067a064c061f05f205dc05ae05800552052504f704c9049c046e0440041203e503b8038b035e0330030302d502a7027a024d022101f401c60199016c013f011100e300b50088005a002e0000) else (if page < 2 then (0x1840ba059010e102f8174043840be05d02cff030817c03ffc0c205f027ff030817c0affc0c205f02ddd02a813403b840ba04d00efd030817409b840ba05500efd02e816c03b840ba05b00ee102e816c09be40b204900cf90308164033840b204900cf90308164093840b205500cf903081640abe40b2057024f10308144023c40a2049008e10288124023c40c2051024f10288134023840a204d008e10288134093c40a204f008e1028813c023c40c2051027e1028813c093840a204f026d3819c06e02f014009e04a0076f028813c01fbc0a204f025e102e814409bfc07e03b017ff01f80ec06f3b08fdd81ec07601bbb03d80ec0577603b015806e6e12f9b84b66e1299b847e6e11d9b84666c07601f00e006e032013005adc0ee03700bdb81dc06e027b701b809c02f880b4052011c405e029008e202f0168047101780b40532f096cbc23f2f08ecbc2332f088e202f015803e5a11f,0xab50a870a590a2b09fd09cf09a109730945091708e908bb088d085f0831080307d507a70779074b071d06ef06c1069306650637060905db05ad057f0551052304f504c704630435040703d903ab037d03670338030902da02c402ae02980282026c025601f201c3019401650138010b00de00b1009b0085006f0059004300160000) else (0xbf85f6fe179bf85c6fe161bf853efe137bf84befe12dbf847efe11dbf8466fe111fe07b03b81befa179be85c6fa161be847ff81f40f603bbc85c6f2161bc84def2129bc847ef211dbc8466f2111f207703a81a7f81dc0ae037fe07703380dfc81dc0ce057fe07903b80dee2161b884bee212db884a6e211fb88476e2119b88447f81bc09e02fe206f02780bff81c40de02ffe071037813fe81b409a02de206d02680b7881b40ca02de206d03580b7881b40d604df206902480a7881a4092029f207103480a7c81a40ca049e206903280a7881a40ca049f20690338127881a40ce029b0853ec212fb084b6c2129b0847ec211db08466c2111,0x7c007aa0794077e07680752073c0726071006fa06e406ce06b8068a0674065e06480632060405ee05d805c205ac05960580056a0554052604f804ca049c046e04580442042c0416040003ea03d403be039003620334030602d802aa027c024e022001f201c401960168013a010c00de00b0009a0084006e00580042002c00160000))) else (if page < 4 then (0x35c19e0c7043f3832418e087cf064831c10f9a0c90628217e817c0bc05d82c815409afb05d826c077f60bb05580eeec15609b01ddf82ec15603bf605f02e016e0b2053025bdc16e09701bfb82dc14e037b7053825c06f7e0b705380dfc41620a9048f882c415a0a9f105882bc123d60bb055822fac1760af055f582ec15a0abbb05782b4157ce0b7053821f9c16e0af053db82bc14e087e705b82a414f6e0a9053821edc15e0a9053ee828413a08ddd0508274137b60bb04d822f6c17609f04ddd827c13608bdb05d82741377609d04d822eec13e09d04deb82dc13e097b704f825c10fae0b704c825edc132097043db827c132097a104f824411f9e0af04f823f3c13e08f043e782bc12208fcf04f824411f5e09f048823f3c12208f043cf824411e087af048823c1179a0ad04e82373415a08d042d6827411a085cd056824411b9a09d04882373412208d042ce824411a085ad04e8234117520990488226a4132089042cc8244112085c904c822410f52099044821f24122089043cc8244112087,0xc0e0bdf0bb00b810b520afc0acd0a9e0a6f0a4009ea09bb098c095d092e08ff08d008a108720843081407e507b607870758072906fa06cb069c066d063e060f05e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (if page < 5 then (0x15e02fad016d580aea40534e027a5012d080867c03f3a01d9b00dcc80665c02f2a01591008c7803e3401b1200987003c28016020fd07a8377f41f60db05dfe83ec1d60bbf907b83a41b30107c83dc1d3ee0e706b82dfe41ee0d705bfc83dc1ce0b7ef073833c15f0107e83c41dbfa0ed06682b7c41da0cd056fe83c41da0adfd07883b419be20ed07582b7f41e20ed075f883a41920a9f907883a4153f20e907382a7e41d20e7064f883a41ce0a9f1074839c193be0db067827ff41ba0cd04efe83741aa09dfd06e835419bfa0dd06d8277741b60cd04efe83741b60cdf906c8324133f20d906a8327e41b20d7064f88344192091f10688334123e20d10678247c41a20cf066f703781a00cf065031811ddc0d0067832818c08e0277703781a00cf065023809ddc0de068033c18c08e02766832c18a08deb066832c117d60db066832fac19e0cd065ed833c19a0cb,0xa710a5c0a470a320a1d0a0809f309de09c909b4099f098a09750960094b09360921090c08f708e208b208830854082507f507c6079707680739070906da06ab067c064d061e05ef05c0059105620533050404d504a604770448041903ea03bb038c035d032e02ff02d002a10272024301ed0197014100eb00bc008d005e002f0000) else (0xc004f010004601efe06002700fc04000e7c03001380780200073001380730200073c018009c0380100039c00c004e018008001cce060027009c04000e66030013804c02000732018009c0240100039800ae04e010005c01cc0056027008002c00e6002a013804001400730013c09c0200078039fc0c004c01f8080018f806002600f004000c6002600e604000c78030013007002000638018009803001000319c0c004c0138080018cc060026009804000c64030013004802000630015c09802000b8031800ac04c0100058018c0054026008002800c60027813004000f0063001380980200070031c00c00300100027800ac02000b0027fc0c004801f8080010fc06002400f80400087c03001200780200043001200730200043c01800900380100021c00c00480180080010ce060024009c04000866030012004c0200043201800900240100021800ae048010005c010c0056024008002c0086002a012004001400430013c09002000780218009c0480100038010c004c0240080018008714189c50227e81f7ec0f7f2079f703bfa81d7c40e3de06fed036f581afa40d3ce067df02fee8177640b3aa055d1028e5812f2409362031,0xdb00d740d2b0ce20ca60c5d0c140bcb0b820b390af00aa70a5e0a1509cc0983094708fe08b5086c082307da0791074806ff06b6066d063105f505ac0563051a04de0495044c040303ba0371032802df0296024d020401bb01a5018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000)))) else (if page < 9 then (if page < 7 then (0xfe07003000fc0600207e038018007c0300103e01c00c003c0180081e00e006001c00c0040fe06703000fc04e0207c03381800780270103c019c0c00380138081c00ce060018009c040fe06603000fc04c0207c03301800780260103c01980c00380130081c00cc0600180098040fe06403000fc0480207c03201800780240103c01900c00380120081c00c80600180090040ce064030009c04802066032018004c0240103f81800ba03f0100075fc0c005701f808002ef806002b80f00400176002b80e604001778030015c07002000bb801800ae030010005d9c0c0057013808002ecc06002b809804001764030015c04802000bbf81800ac03f0100059f80c005601f008002cf806002b00f00400166002b00e604001678030015807002000b3801800ac03001000599c0c0056013808002ccc06002b009804001664030015804802000b30015c0ac02000b8059fc0c005401f8080028fc06002a00f80400147c030015007802000a30015007302000a3c01800a80380100051c00c00540180080028ce06002a009c04001466030015004c02000a3201800a80240100051800ae054010005c028c005602a008002c0147f03000fc040011f803000e0040011f003000c0040011e002b008002c011ff030013c07e020007bf018009e03e010003df00c004f01e008001ec004f01cc08001ef006002780e004000f70030013c060020007b3818009e027010003d980c004f013008001ec8060027809004000f6002b813c040017007b0015809e02000b003d800a804f010005001e,0x11d8118f114610fd10b4106b10220fd90f900f470efe0eb50e6c0e230dda0d910d480cff0cb60c6d0c240bdb0b9f0b560b0d0ac40a7b0a3209e909a00957091b08d20889084007f707ae0765071c06d3068a064e060505bc0573052a04e10498044f041303d7039b035f031602cd0284024801ff01b6016d012400db009200490000) else (if page < 8 then (0x6c835412bb60d5d706afe82f413bfa0bd056fe82f41777a0bb04ede82ec15bf20b905bdc82dc133720b7054fa8257d414b4a095f505cdc8296b414a085ad05482975413a0959d04a8217541320959904a821674132095cb04d822f2c11e08b9b046822e9c112087a50468216541120858d04482162c10f0e085f207502af903a8197e81e40eb740b601bba05b025f901c80df901b8067901b80a7a8057a8096500ae50168096d0128016d0148096b011d500e8057a015002f4032015d804eb006802fc01a00bf004801ec00bc00bd00e5bb08d5ffc0fc06001f80f8040fe07c03000fc0780207f03000fc0730207f03c018007e0380103f01e00c003e01c0081f00f006001e00e0040,0x8470825081007fb07d907b7079507730751072f070d06eb06d606c106ac069706820660063e061c05fa05d805b6059405720550052e050c04ea04c804a60491047c045b043a041903f803d703b6039603760362034e033b031a02fa02da02c702a60287026802560236021801fa01e901d901c101a90160011700db009200490000) else (0x4b80dc03e01800bc0477e04001fc0e606e01f75638185c01c808003881b80a004901800b7ab1c0c1c8071036819805bbb0d5fd58e060e403f81bc0c804ff007203501a40cc06402400a0045c00d006002c013c09c0488238118020f1076039c1a00cf05802a77019a0bc04e826810bd40da0670330197b40ce066032c115cc0d6067032018f5d03901680ac0540095e40e803c01c00c8048014c6c5f905700bafd174415802cbf45d105400a32f18d4180040e046ed07001836d1ac41ac056d60687067013b961c5c1cc066db46b106a0153581a1c19804caa808a0420028009a20cba0c802476b07c01e38a0ce02071418004ee202eb8803ae202db88036ed60fe03f76b07e01f3581a27571a1f44197f4319771b17ef1a17e6fd174efc1746d315fefc08003f81e80ec04f01f7702ec1600af053023a7407a01f00f007602a00d7702f81600af053023ac208003c81d80b002000c805ac008003081780b805001078036418009903c01c00900408003081700b005001e008003a0140064001fc0f407603081780b005001f00837817c0a004f826812dfa0f506afe83e41ebde0eb055fb83bc1cfd20e7053fb83a41cfd60e7db065826fdc1be0d7,0xddb0d910d470cba0c610c490bf00b810b040aae0a650a2909ed09b10967091008de08ac087a0848081607e407b20780074e071c06dd06ab068606630640062a061405fe05e805c3059e0586056e0556053e0526050e04f604de04c6046f042603cf0386032202cb026801eb016e0125010300e100bf009d007b0059004400220000))) else (if page < 11 then (if page < 10 then (0xfd07d03d01d80dc05e5c028013209604a02225006801800a404c008bc02000f20760340163801ba0da06a0330139bc0be04f826812c08ed0058024411c08c0447702f81600af055029bf81c00df06d035813db00b804c8258128088d0058028012208e0466802c01400910460222000f107603a01a00b08003c41dc0ec06802c3601700a004c8250111c00c00508278138090de05f028013e0960475f028013e09a04b023b7817c0a004f826811d8c0a604b0238110087e805c02c01520a60527803a41cc0e406402a3e01d20e60720320151d80bc05802b414808cec05e02c015a0aa05257e07883341600ad0500238024010d620d503f81840bf1803a816004001900473833c17c0b705802bc15555003e0110078012fc08003f81e80c205701f00defc08003f81d80c205b01f00ef8806102a807c03a019eac70303e81b40cc02de80703fe079030814006e01f00ce502ec15a09d047022f880b3f506e028013a08ceac7030b802000e20640278134060029eac70307201e40d4069014f101f40aa052827c135d00dda06a0330193811ac7c41c80d4068833c18a0849701b807c03701800bc054029b4c09c00e5a604c0063b817c0b005782a811ddc0be05782a814c08ecc04e024011a08a042554005001800918030812407001900a0047f81c00df06d035819d1c030815407601f00eee02f014009d04d02333c17c0b005782a814d55010a00a0037f03e81e409e04d01d80def00ec06e01f00e80640190007903b01d00c205e02e0160070020b802000e206e027813406002ddc05e028013a09a042f5638181a80cc064,0x1268121f11d6118c114210f910b01067101e0fd50f8c0f430efa0eb00e660e1d0dd40d8b0d420cf90cb00c670c1e0bd50b8c0b430ad00a910a4709f109b2094e08ea08a00854083c07e7079e0788074c06cc0673062905ea05d2057c051804f304ce0485043c03f303c1036a032102d7028e0245021301be016900ec0088003f0000) else (0x8003f41f40f906682eedc1600a9052026410fe20cd056824411c088ba00e00480180021fa0d50500274135c80ac0540294109a809c04c0254109c4067813e000f207603a01840bc05802800e00411e02f00f806e02000f80680331e03f813c07c02000f80680236004001c40c205e026808003b6004001840bc04f02480800337804001e40ec07103280e23006102b80dc04001900a46006e02000c8050022007bf01fc0f4076038817807d7c04001f40f407402e00f23805c01e00740340140065700f805d02d015009801cb002000c205e02c01400416004001840bc05c02c0142c008003081780b805801058010006102e01600a00209401a007002901300900112c03600f006002d01500925806c01e00b40540240064b007803001680a804800c9401a0070030014809001110028008002200e006002220050018004401c00c0045f810007f03b01b80bc03ebf02000fe07a037017807d1e02f00f803e01a00b003a3c05e01f008003e0160074b80dc03e01780a804c00eb802000e206e03601a00617004001c40dc06802800c2e008003881b80d80500184b80dc03e01800bc05400e8c016007002000c80500111c02e00f004001d00a003220050018008002200c0046e02f014009d04d02537017809d04d0250119c00c00508270130090f0070034419c0c80486e02f014009d04a0232f014009d04d02501190107f03e01e00e00604041fc0fc07c0380181c00c00508278130090e0060028413c09c04c7803001620ae0540243a01700a90530290111d00b805802a4148088ec06803341940c40467d03b81d80eb06502abc01800b105602a0121e00c005882b8158090e8068032418c0c40447603701a00cd0650233e41ec0f40740360171f40de06e036c19409a,0x143013e6139d1354131512d9129d1261123e11c1115d10f9109510310fda0f830f2c0ed50e7e0e270dd00d790d220ccb0c740c1d0bc60b6f0b180ac10a6a0a1309bc0965090e08b70860080907b2075b070406ad065605ff05b6056d052404db0492044903ff03b5036c032302da0291024801ff01b6016d012400db009200490000)) else (if page < 12 then (0x1760ad050027412808bbb056828013e09d042d54088014009a02f014808002355009e01100780123806102680f004001d00a0032000c205e028013407802000e805001955022005002781140600200088032000c205e02c014007002000c8058029c4077033c1600af055027ec008003f81840b605801000775419a0bb050027c13b55005e01100780128012407803001680a8040011002eaf07001800b405602a6682ec14009f04e8253e41aa0cd06482762005002780c005a020008802e20050018008002200e002f02357804e2005002780c0052020008801fb51c0e3c05e02780f804001f00b0046c008003f81840ae04901000465006502480e0060029008d8010006102f0154040015b002000c205e02b8124040011d6205a02b01535881fc0c205f02a70235781e40c205a02cc780c205b01f00ec04001f0074780fe06101f008003e01a0074001e40ec06102f01540a00380104a00e206501c00c0052008e204780fe05b010007c033ac41ae05a02a63706001032f8320091a2419c04ed120cc0265f805600b2fc02a0051b6c1b405acb80c002063405700bafd02b015002c014687067033009c04cc6a0c005d0100075c401800bc05202000f8064017c40bf047810007f02b808003fc08d5e05a02b0153f81fa0fa07c03d01c00dc06002f2fc08003f81d80bc04f01b80bf2c15c0ac055ca00e206701b80c00520249401c40ca03801800a404d1802c00dc04001f00c80225803c01800b4054011002de409402a00d003801800bbc81d00b805802a81100291f02500a803400e006002ec007f03881840b004f0105f80fe076038818409e03e8003c41dc0c905482463802d0100074034005,0x134d130412bb1255121611b2113510c210450fee0f8a0f410f020e930e470dfe0dc20d5e0d070ce20c7e0c660c020b9e0b470af00a8c0a5a0a1b09cf096b09070897084007e907b70792076d0748072306fe06d906b4068f066a062b05ec05ad054904e504a6043603d203a3034c02f5029e024701f00199014200eb0094004a0000) else (0x11c030816c07602000e80523c05e01d808003e0160074b0076030016809002200bbc02000fe07903a01a006fb80d803b01b80bc05a029b002000c205e02c0124040011f907a039c1920b704cfa02f01700b2056826410b18030815407002000c8023880f9048eb10e204a410007f02a008003e01ae046af0e205f810007f03701780a803eaa81c403f818406002f016809003e01de202000fe06e02f00c005e02a00f803ba01bb40fe06f03200bf8807f03380e006002f015005bab1c0c38817e04001fc0e206402f47007602d010007403200bbf02000fe071033817807c037fd07a03ac1b80cd05deb107801c3880fd07a037019a0ad05202338812808c01840920300148080033ac40d40660325540148064014009eae6b1d62023d62013e204d80ce05701c00bc02dd58e0607d03881b40cd0006102f015c0a0037010006402955022005001800bc04001d0088023e41ce0b705802a4149c403f81f4041f40f406c02a813407803801900900339783880c004e01000397c03f81f40c204d01d80b71a02b8150037013e362e882b8150037013e3405702b007602beac7030e203e01e007f03ede00fe07d03c818406e019d620e00306af07001fc0be054027c001840aa05002480f004001d0066682f01600ad0550292e008003f81c40d804f0180046000f907a03c01c80d806402e0151c08d5e07f030817c0a955029c11004201b80bc04f02681140600200088013ab1c0c0fe0710378192aa044009e049018008003a011aa80190088028013f20e705f02dc164096043f101f20d705f0298133f20e7067832416e0afe203e41920af054826758197438a04c0247101f20c90548274133b00c905c026412c085bf40f405e02e016409904280b005155022005002680c0040019008803aaa044009e04d0180080032011e7c6ed,0x14dd1486142f13d81381132c12c8127f122911d211af113c10bc103c0fbe0f720f0e0e9b0e440de00d970d720d0e0c9d0c6b0c2c0c140bfc0be40b8d0b410ad10a5e0a1509e50969091d08c60887083b07fc07a3074c072706db066b062205be054d0501045a040e03a80369031302c90280023601f701ad016400f1007e00180000))))) else (if page < 20 then (if page < 16 then (if page < 14 then (0x25806c01800b404801d008dc01000710328134052011b002000c205502480740236004001840aa05000e8067b015a0aa050027413408c8e017007602000f80740191c02680ec04001d00c802ef008003f81e40e805801bc400a002d010004401c0088f018409e03e00f80580231802c015c06e02000c8052000e206e02480a404c011c005a02a0100074034005fd066828013a09a048df00fa07a038818409be00ce06401840a2011f405e02c8152099042f883341760ad0520247880f906482b4152099d806482dc140099043fc835c19e0c905b827fe41e80e706c032416f18030815406e01f00cdd828013e09d0460216f007f03c81a00c20578e01f40aa02000e806a5803001680a803a005e7e0fe07e01f80f9cfc1fc0f003f01c3a083c018007002065e0600240080010ba409e048007802174813009000c0042e9027813801e00e5d204e0260038018b4e0c0057010005d5541980c0026010381808efc11e05d82dc10007f038813c076037010007f6017807c03b01800b404001f00e80580190007103701a009a03e01800bc04c00eec06801f00dc06403001480980480168003f81c40ce05e02800f806002f0077f03e81e80f205c02780f80780378003881940a004d01c00c00520268003f81c40d605e02800f806002be204901c00a40480200088032000fa07903380dc0600290125f810007f03b01b40d603e01ddf810007f03b01b80d603e01ddf810007f03e819c076037017cb807c03b01800bc04c011005c400e2061018007c02200e0064001fc0f405701b808003e01ae405a02b0088032015005001afe08003c81d80c203700f80663c05e01f00ec04001f00e803afe08003e81e80d803001680ab901a80cc02d012804801400688013c092030014808002200ee805b82c01520a004c822006f6004001fc0c205802781240410006102c013407801d00a0047f81d80e206102c013c07c020,0x15da1583152c14d5147e142813d1137a132312cc1275121e11c81174112b10e11098104f10060fbc0f730f2a0ee10e970e4e0e040dba0d700d310cf20cb30c740c350bf60bb70b780b390afa0ae20a4a09c1094408c8084b07dc076c06fc069a063705d3056f050b04a7044303e0037e031a02b6025201f0018c012900c500620000) else (if page < 15 then (0xaaa0c004e010003955418009e020007bf81f80f90600046e8169c045748b4e09e011007aec13e09b0430212000fa07a03280ec06002f016c001f40f205701b8080032014aa81c409780c005a01d00c8046e008003881b80ca0500186b1039d8010006102e016009e0208f018409e03e010007c03400eb002000c205e02e01400330007d03d01e40ec06c03400f00719a0bb050027c13a085d6065d0e2819758197438a005d6065d0e28217588580100079030815009e0490104700b802000e8068019ac0cba1c502aee01f00f006e02f01680a805200cf405e02dc1640ad05482523007902a80dc04001f00cee03681a00ce066831011808abf40a504280b0051ac40fe06f03200bf8819409e03e01d80bc05a00ed6065d0e283572f8314098048022d8010006102a814008a020d0e0ce03f81c40de064e204d01e00b405202000c8047ab1c0c38807f03881840aa02900f8076000fe07a030815c0a004901f00dc041d58e0617e04001fc0ec06402f00ec05f7808c02dc10007902c00dc0400190046e02f00f806002f013008003e01600755408802100a0049018008003a0110074001c40dc06c02800f006002d0120032dc10007f03580f007603701800bc035c08d5e5540e204a40c202f00f807758955038817f03f818405a01f00ec001fc0e206702f00dc06002f015702357955038812f03080bc03e01dd621c40bf02000fe07103301900bd4006e030017807c0320140088022aa02000e206502800f007002d014c001fc0fa07403701b00bc03b01bd5409400e0060029013009002200ae205e023008003c81840400190045e02c00f804001f00c805801c008e204b0238030016808003a005c205701f00dc03e01a00c80538812406e02d014808002200ce202000fe07a03380c005e02daa8110027812406002d0100046aa04400a004f01680a4040011aa811802c00dc04001900500225e08003e81e80d803001680ab5887102fe06102a0074033fa0ee075833c1760ad045f1023c07f02b808003e01d,0x171416d51696165a163515f615ba155714f4148e1437141f13c81364130d129d1254122211f011be114b110110cf1060100a0fb30f500f110ed20e700e3e0dff0da80d5c0cfa0c7a0bfd0b7d0aff0a830a03098609090896082307b3074006cd065e05eb057b05080497042803c403620300029c023601d0016a010600ad00570000) else (0x77039c17c0bb05802bc11c084cf04f823c109920a904502273415a08d04367824411e084afc5550096782bc11e084af048823c109140860425c0100071035813c09a0309701b807c02f01500a401d6004001840bc05802800763c05e01f00dc03e01d00d0066000c205e02d814007602000e8053e81dc0ec075833c19a0aae202000f206802c00a404001900a0022fd17441580a8012dd204f027013001e00ac7009a03b010007c03a014d5e0e003501980c8060f107582f01600ad0520233a01900b8058029013009004482136c1780a004e8250119c08d5e55408f04700c203e01d807c03a011e0067030013c07f02f8103880fa05782b4135fa0f905d82e01640a404a7003201800ae028810005c011bf02000fe07a03c813c07c037ba409e04e02600c2021fd07703b01d60ca05d82aa000c205802a814007802000e80323806102d80ec04001d0064001c40d006102680f006002d01200323007902480dc04001f00c8022000e206e034014007003001480980491c02680ec04001d00d00678183c00e10007f03d01e40e805e02c00f806fac40f206a03481275885801f008003081780b4050010460092037010007c0320148f017806e02f010007c03200efe07c03dc1d20d6e202fc15fc406b82e01620af050027c13555022203e01e00dc05e02d0150044015c406f027c1340960477101c80d4066031410997c38a055fe07c83d4180011ba411c04f027012006102a80ec0216004001840bc0550280082c00fd07d03e41ec0ec07402f01700800308140041c405f827f5883e00c205a02c81523c03b017808003e016005dd004801b80a004f01f00dc05e0290100066e802400215541900c00240102aa83001500400145d004c0062e8027803d74013801c,0x141713b413851356132712f812d312a41275125311fc11a5114e10ea107a10240fa60f670f1b0ec40e780e220db20d690cdc0c860c490bf30b900b2c0ae00a8a0a1a09c3094608e20865080e07e90779073a06c70670060c05d005ad054904c9047f0435041003d40361030a0265024201f6019f011200ed00ae006f004a00250000))) else (if page < 18 then (if page < 17 then (0x4700c205501e008003a01a8f017807602f00f8064017bc0bb05b828013e08e0426f033c1760b7050027c1097e03f81f40c204f01d80be3c07f03080ec03e01d00b7100fe07d03c81b00b0038e204d80fe06701c00bc02dabc1c007902d0164033abc1fc06102f815009ffa0f105682a812208cf006002b8150090018fb039c19e0c905782a7f41e20ad0550290123e20cd05d82c015a086e203d81700a904f821e3803b00e806402200b8e01840b603b00e80678802f016807c03a011e201fc0fa07101780b7880f605782a412dc407e836c15409faaa0f006001c0081abc1c00730307d83dc1de0e4aa81100420140092030017808003a0110024780bc037010007c03400eed61c407f03f0041c401f80bef008003c81d80da06501c5f82aa0710122025002e3405702a0120031bf00ac05402400630006102f01700a002000e80680192e037013c07c02f015009803fc40b082000fa07403080e004001d00a5e025008003c819c06e030014f101e20ad054f102f011804001e40d00610100066000f206803081780a002000c805ae80278130090010e802c014009104702177019a0bc050027c13a08bed617c07e03e00fe05c01ded82f814009f04b023b601aa0b7050026412d7e04001fc0f205e02780dc05fac42c00f804001840bc0500100076fc07f03c81c40bc04f01f00df880ee05802bc13e084dc05d82dc1520a004e8264109ac438807c03c01c2e8026006e02200b80280099209104502273c1920b00568280122084e203b81600af0470212bf00dc0320170050013401920b0056828012208eba009c04c0184043e20cd054828013e091aaa0c0057010005d5e09f0478212aa830013004000c56824411a086,0x1393133c12e5128f123911e2118b113410dd109110450ffc0fb30f6a0f210ed80e8e0e440dfa0db00d660d290cec0cad0c7b0c4c0bbf0b680b290b060aaf0a630a2409e5097509110893082f07ff078e071e06df0696064005e7059e055504f1047e041a03d0036d032e02d502a60250020601ba0164012500dc009d006e002f0000) else (0x6b108f015009e03b01b808003e00ee202c015e0a99701b809e03701800bc054011e20274132091d606682ec15a0a004ef1025c06e01800bc05a026e2030015c07802000b8021d58e0617007202000e206e027812406002d88014006002d0100074022008ee07203741a80cf066831411c04ec204f01f00dc06001f00c804401174013c09801b805f81197438a05a02b6b03341760a004e822ef008003f81e40aa03700cf101fc0c004f00ffb51abc1e0070ed40f006001c008197818009e04c0240043c405782b414009d04c8212000c205e02a814007002000c805a000fe07a03881b80d805e02800f80610007883b81ce0c905802479019e0be05b82c015e084d621c403f01f00e1800ae04e026008002e00add204e02601200150086702b81560a7048023fa01600a90530223e41ec0f40740360153d80b005682a811974013809804001840bc05b02800f004001aba011804e026007002000b0023b51d04d5fa80cf05d82dc14009f04255408f0178076037010007c01c004e806ed04001c40c805002680f806e02f014803b811abc2c008003d81dc0c205e0280082000fe07602e016c09e04d01f00ec035b80a003e01d80bc05a02000e804401d840bc04d01f00ec03e01d008803a000fe07902780dc05e02000f8066aa07102c205001800bc04001f008ff03f41f40f807a038019a0c004eff03e81e40ec06e03400f8076038aa8110042014009202f0168080023c08d5e5540e205fc0c202f00f80778817e08f01fc0e205e013808003fd80e005a01f00e806402c0110045540b0817807c03b00f80740237e04001fc0e205b02780f80777e04001fc0e205702780f806f55023a06c030813406001d008d001d80c003a0190088038017ac4aa81c40bf81fc0c201f00cff035813c09a03b01680900198409e03e018007c02c0110047102fc12e04001fc0ce030017c001840b605001e007c03a00ce204f01f00bc05402000880238808003f813c05e02000f806a3e03001680a804001d00d00338813603c815c07002600fde010007903b01d00c2019,0x179b172816f816941664161b15c4156d14e0147c140c139d135e131f12d6127f1242121011d11185112e10be10410fea0f940f550eff0eb30e6a0e2e0de50da90d1c0cb60c910c3b0bc80b2e0aae0a3109b5094608d6086307f307840711069e062d05bf055904f50491042b03c903630301029f023b01d80176011200ae00570000)) else (if page < 19 then (0xe406782f81760b00578213f41da0e6056f101fa0f9078dd00e20078038010e203e41d40e405f02a412dc80cf05f02bc1540a604272033c17c0af055029813fc407e83981600ad04675734385f819c08003f80fae8071013a01e00871015e0ad048f1013e09d048fc83681a80b70500264129f20da06c8267880cd057828013e09d8003c41dc0e406803341600a9f1077839015fa80cf05f028013e09a0477203581a80c806282f014009f04e82535019e0be050027c13a084f1077839019fd5c0e5de0e406782bf7c1a80cf04fed03581a9d40e60725fa2e8871015e02c0144a006e0300148098022005e201c4062011f907503a4153c00c004f0260120021e200cec008003c81840aa05002680838807101880b3880fd06782c015e0ade2039019e0b005782478811f04001e40d00610100067880fd07c82c015a0a9e203d817c0a904b021eec1600af056827410b9c0ae04f023c10bfa0e607202ec1600ad052702357955038816103080a403a019d6068707e82c015a0aa00e804401b780b7052828013a099042fe83e81e80dc06682f015b0007f030815c0a00370100064029c404001fc0b602a010007f8813a02e816c07c02ae203b819e0b005782131b17443880f101700b3880f105782a6e008003f81c40ca050017804758858010007f03081780b405001000678803de203f41f60f906c032415bc407e83e41780ad054827c13b8d038802e01600a3880af05682a7701780bb056827412808be203f41f20e605e02b415209de046af0b002000fe0610280134040019e203f41c80b005682a413a099e202b4152091,0x1264120e11df11af1170111910c3106d10230fca0f8b0f5b0f2b0ed50ea60e5c0df80dc90d730cf60ca00c710c590c2a0bfb0bd90bb70b6b0b140ae40ab50a6c0a5609f209c20978092e08ca0880083607ed07b1075b06e80675061f05c90559050204b8046e042203f2038e030e02f802a1023d01fe01ce01780114009400300000) else (0x1c4016804c0232c03600ec06002f016803358858010007f03081580a80500268067f81c00df06a833a000fd06d82f01760a004ee5d0e283800a204f008de010007903401840aa038e202000fe07102f00bc05a01f008d540e204b825002f014804401fc08d5e0e002f815003f980a104d824011a08a0425800c205e02c014009a02000eea033c17c0a004f82681096004001840bc0580278080023c404001fc0f205d02d80ab1b17443880b001700a32f83d81e80e806d02dc0f00488003f81d80e206e03601780a003e0187e83d01d80e807303701b00d505d82e0165fc0e006f835413d0006102f01700a003e01d807c03a016ed46af0e204b825007101780a4011550047c403880c4053b00c905c026412c094043ff035418009e030817c081c407c839015a0ab04c8213811abc0fa06102e815b880ee06f034019e0c604771015e0a9048ee02ec13a09a04c82337019a0bc05d827412808be046c3070017c09e01fd6216007c02000c205e02680800230006102f013406001d008803b8807101880bf8103380fe06102f8153880f907803241800ae0548264121c406002b808002e00e0060021ac4ba0555bf45d10e203c4058028aa8110038818406001d00c8044014006880184092030014808002200ceac7030e205f80fe071032018403f7e04001fc0e606101f007f8812c02680bc05a029aa81c408801c40c202000e804401c006d405f02f014009f04e826811c08cba01c40480184043ac41fc07103781923806102d80ec05a01d008dd204f0270120061010f703501a00cf05f028013e084d406782f81760a004f8213880c004f8264123cfc3880fe07c83000fc07c0387101d80e606682c015a091fd07c839015e0ad054f703901bc0d4068033c19a08e0277101e20af056c001e20ee06a034018a0b00548213880f90788300023c404f8274133800be05b828013e099,0x157d154d14f61476143a13e31397134012cf1269121d11c71163110d10a9105210060fa00f230e990e5d0de00d6d0d550d250ccf0c790c220bd60b7f0b4f0b060ab00a6409f1098e095e091208a1083d081807cc074c06e80675061e05d4055404e404a50466040f03c30360030a02cd0267021001c70157012700b6007900490000)))) else (if page < 23 then (if page < 21 then (0x2e80710180091011005c014004ed61c409b03f81f003e013005b5887101fa0f906602000ec06e02e01500411c030816c07602000e8016e807101ec0be053027802f7004001c40d806703080c0023c404001e40920290100067b01760b0056824410d6e0a004c8250122087e041c4070030013c091010f101c00c004f02440f0021e203f41b00ad05002781380990447101fa0ad04f027013209704acc8244114089e201fc0fa07903601a007197818009c04c018404374013c09c0308086e80278138098010e340e203c405c02ccbc1c4060010005c02c00865e0e203000c202100ec001f40e806b01d80c005a029bf012c054829407602f008802fa083e01c00780307101600af056827c109dacd606870e202c015e0ad010007402200dbf45d12aa07102200af028013c092030010007c023c408e008003e01d00a00332f071018004000e0060021740aa811804e026007002000b004401555023c07f03080ec06e02000f8038009f20cc04801840a3c407e83e41aa0c905f02f013a09ae203e41e00c906002c415c0990487101980c0048018409802100870235784600c205f01b807c033c4030808403f5543880c002000700300120086b10e205f82f007f03c81c00c205e01f00a7880fe07e03e01800780200083b507101800ae04801000637e01500980480027f41d60dc068033c19a0c4ed455506001038807602c00e005e02000c805000f55022004f02680c005a0200088013c41d40e405b82c01520a4d5e5d02aa83800c1e20ee07383401980b005602a72f07101800ac02000ac050010e205f80fe079037018409fac438817804001e40e006802c00e2f008003f81e40ca037014eb12e9155413801c8003f81d80dc06102f01600a003e00eeb10b002000fe07b03081780a002000cd5403881b809a03e01b80bc0520200088013b01780bb05802b414808bba011804e026007002900b00475881fc0de064027ec032016e0a805002641280900424700b803c0100074027c40bf01fc0fa07902f00fbab1c0c1c807103681a405a029,0x1772170c16a6161915c21569150514ae1465141c13c3136c12fb12971268121111c511861147110810af106310000f9a0f5b0f110e840ddd0d860d2d0cad0c2d0bf10b800b0f0aab0a450a1509af092208be0865082607d0079e072d06ba0664062505c2055c05050492043b03fc037f02ff0272021c01b60177010700bd00660000) else (if page < 22 then (0x1f40ee07603ac1a00cf066831015809c0480213f81f20c005d82dc148094008dd204f00bc044012008803c009fa0f107603901a00cf05d82b4153fa0f107203801a80cf06002ec16e09f04e024010803afd06682b41540a904674135783c00e1c08d5e1c40b00470230080030816804001d00c8047b59c08d5e17e0bc05801fc0fd070030017808003c815007c03b01c00dc041ac4ba455504c0063811ac0cba1c50b0038010004f010007402355022005002781140600290100074023ac4d1217e0b003f41e80bc05682000fe07103081680a803e01b808003bc407e83e41800ad054827c133ac42c008003f81840b404901000740238d8ba21c401700b0051abc2fc1780b003f81fa0f006002f010007903801840a803e01d80e006e020ed46af09601c80e206a03300f006002d0064b00e206b01d80c005a00ce061c409b03e00f807001f009802dd40cd05e02dc15e0ad055029eaa04400e204901800bc04001d008802bab1c0caa81c409704a00e203e01d80c005e029008eb032e83f41be09f04c8138098048fd06c035419a0c904a5f809402b414a0370178044011c406a033c13e09a04c8212e8155400bfa0f807a03c41c00dc06b03341920c005d8267f41e80da06a8334192099c6c1c407880b8058028bf01c407880b0051740aaa00be203f41e20ec0568274123e20d005b82a414009904880df880f107703b01a00c905802b4119f00e90720320150096047022010fc408083c41dc0d006403141600990488220109ac438817807001e40ec05a02b6282b01500a5d621c40bc03801ae07903b016bf81f00f107703a01c00d4068033c18a0c0058021357997438a16007f02000f206102a013c09804901000775785f81c008003f81e40c806002f013c07c037d6065d0e28580100079030817809e04c0106b10b003e01c008002f014004001dd5e0fe037819009e02fba0555039eb108e03800ac05401d80740331803c818406e01f00e8066f008003c81a00aa04901c6c307f03800be04f00fc780bc04f01f00bc04001f00d75638185c01c808003881b80a003001680a63c06102780f805e02000f806b5784781c005402780f807602f010007c03bd58e0617004001c40d004d02480c005fe20c905b82a4122085da06a0324140099043c001fc0fa07902c013c07c03b01bf101fa0db050027c13a086e2035019e0a004f8247c419e0a90500274123e20e706482dc152091,0x1b951afe1a9b1a3519c5191418cb189917f216fd16be163115b114c9146513e5139912a4121711c0114d10ea106a0fc30f500f070ea10e4a0e250d8e0d380cec0cad0c880c310bce0b5d0aed0a5509ef09c0095a08b60802076806db0668061c05f70591053a04e30497043303a6034202b5023501ec01a3013300dc009200490000) else (0x3f419a0c905682a4118088bf01fc0f206102d80ec06fc407e82c015a0a904f8267a81d00e405b82c0152088f106782b4140099048823b880e0060027813802100e7e833c13e09d04c821810928038812407002d01480465807102680f005a024008f102c208003c8154040019e201fc0c205b0150074033740aa81c404c007c03a011e203c01800ac03c00c405fc405802bc08002c01400423805c02680ec03e01d008df80fe07a03c818406e01fbf81fc0d604f02680ec05b7e03f81e40dc06101b807e3c07f02780ec03e01d008f100fe05b015008003e019aa81c400f8074032011004f1022208003f81840b601fe201fc0e2067014809002dc407002000e2060017807fc419a0c905802b4123c408003c419a0ad048dd10e202b40e002e0146340e203c4120031017f883241700a90520247c419e0a90500274123fa0f907883b81a00b0f106682bc140099048c6006e01f00c804400b1c01d807c03a011002e002701300900308087c01800ac01880bc023c403701a005e02d014e783341600a905002463806102680b403a019bc01fc0f206102a80deaa071005e02d0148047c41920a90530247880f906601840a3b60cd05d827410bf20c904c825810b5541800900200043341920a004e82673819804e02601038b1ac0cba1c58e018409a01d00d0047b51abc2fc08003f81900a804f01f00ef8a0f107203781a80cf05802b415209f04e8212aa04400a004d01800a40400110077e83c41600ad0520232f008003c81d80c2049014f0334385f819c08003f81980c805e02780f80776004001e40c20550268080023ac42c00f804001fc0c205e02801340419741e20d10678130091800be05b827c13a099d6065d2e807142200fd04f827411804f02600c005e020008f02358197438a16004001e40c204f0107101e80a404e8267f41f00f107303901c00dc06002ec1600ad,0x157a152414cd1476142013ca1373131d12c6126f121811c11168111110ba1063100c0fb50f5e0f070eb00e570e000da90d520d090cbf0c730c270bde0b950b4c0b030ab90a6f0a2609dd0993094a090008b6086a082e07f107b50779073a06fe06c20690064605c6052e04bb0472041b0381031d029d02510208014700c7008a0000))) else (if page < 25 then (if page < 24 then (0x3b515f82200f0060013c0800300168064022009bf04b81760b704001fc0dc03b01b80c005e00ee8263407203001760b7048010006202f008f5638187100fe07d038818409e030017803b5887102f205a02c00c405202000e8068033ac42fc0e404001fc0c805402780f806fc08d5e17804001e40e806102d015006fc08d5e16004001840a004f0100074033c08d5e5540e2047823006100f80640237402c2050027811406002d010007402355022007103080c003e019008802800974038809e04c00b4052022010004400bc0c2fc08003f81b80c805e01f00ec06fd58e0617004001c40cc06402800bc05bc0c2e007f03c81c80e206a032014006155038812808c00c005202000c802800d8d0aa81c408882b00e202f010007c02355010006102a814007803700e8064023ac438817e09702dc10007f038819005fc40bc04f01f00dc05202000f8064023c08d5e5540e204702300610148074033ac4aa81c403f81c40c806102a007c03b55025c12803280ec06e03001780a4023ac0cba0fd07c83c41bc0cf04c823aaa04a006e030014809002200a00261028013407803000e8050022008aa81c409404600600290100064015ac42c008003f81840a004d0100067a01c08d5e1c40be05e00fa079030f40376955038812e09600bc05a011e046af0e205f02f007d03c81840a900079030814009a03c00e8064019c40c204d01d80c005201d00c8046aa04400e2061014808003e0110067f03c81c40c205801b80c404001ff205701f00dc06402600c80500117807c037014807c03401900a0046000e206c02780f806002f0130047b587101fa0bc05782b413a0990424001c40dc05002680f005a024008f5638185c00fe07903881b00a0030aa8110030812406002d00f8046000fd07883b81c80d005802a66c07602b80f806e032014801fc41dc0cd06482dc1600a9048d540e204780fe06100f8044009c40bc01fc0f2061010007c033e20d005b82a414009904880df5819741fa0d4066027c13a0998003881b809a02d010004401d55038812f01800a403a019008f1010007f030815c03a019008f02357871023c06102a007c01dd58e065540e205e40e202d014c001840bc0500268074034011e202000fe06102b814003e019fe07d03c81d80d603b01780b7f81f40f407902c013c07c037fe07603881b00c204f01f00c38807f03281840aa02400f8077f81840b603e01d80a803a019dc05001f00bc05a020008802e3806102680f003a014008d80100061027813403e01d,0x1cae1c141b7c1aef1a6219d5195518d5185517d5175516d5165515d5155514d5145513d5135512d5125911d9115910d910660ff30f840f110e9e0e2b0db80d450cd50c660bf30b840b150aa60a3609c3095308e0087a081607b2074f06e90685062205bc055904f3048f042903c3036002fc029a023801d60172011000ae00570000) else (0xbf01c407e83e01e20e4070035019e0c004f027012202c0107e83e01e20e407003501a00cf06603241800bb05802b413808e043813b880ee06a034019e0ae054027c13208ebc03f81f00e006002000e806002480e006fc407e83c41dc0df06d03401960c9056827c12208ee203f81fa0f807883901c00d5067830015209f048f102f012e07f03e01c00c004001980c003001780a60f101fa0f906782bc15009d04cf101fa0f906a82b015009d04cfe83d01c80cf06682f81760b705802bc13a08501df101f20e406782bc15209e04c0213880fd07c82a413a085e203e41d40e406782bc15209e04c7101f20f406782bc15209d04cf101fa0f907303341920a004ef101fa0f9078033c1920af04f82775887101ac0a004f82380fe06102ff101fa0f4078035019e0b8057827c13bc407703901bc0d0067833419208e0277e83541780b8059029013bfa0d50668324133ac42fc1780b003f81fa0c005e02000f206101f00ec0700370107602f015e0ad0520233681a80c905b826410bc407e835019e09f04e82135885801fc0e006a82000e205801000465011805b81dc06e0300148080032011d621c40bf047810007f02a008003fc0c2fc17004001fc0e2061028013c07c03b01b80c3811ac0cba5540e282000c205002780c0040019008e6832415209d042f101f20e406683241800af054827c13a011f4072033c17c0bb05c02dc1640af0568277811abc38816008f02000c2050027808003e011e203e41c80cf064830015e0a904e8046aa04400e206101800b4040019008803aaa04400e206102480c005a020008803bab1c0caa812c09401c40cc03c01d80e006002d0148093880f907a039019e0bc05782a4133abc38817e0bc04781c008003f81e40e206001f00e004001faa811807f03e41c80cd06002f81760b705902bc13e09d01c00dc040019008f101f20e4067830015e0a904f8268128011aa812c08801c40a004d01d80c005a020008f101fa0f907a039019a0c905782a413e09de0468832e85802300c8040018406e02000c8047880f9072033c1920c005e02bc134011e203b819e0cd06482bc13a099fd07582f81760b2055026b880fd07c83d01c80c9057827c133c407e83e41c80d506782bc140099bf45d107a02f016e0b204a00b005174038809d00f0063880fd06682b413bc407e837819e0cd05f027c13a094d1065d2aa07102200fd07c835413e09d028013806002f01000474419743880f906a82740c2051008d5408f017809e03b01b808003e004eac7030bf04b01c80bb04001fc0e203e01d80dc06002d0120032aa046019e0be05b827c13a09a04a80dc040019008f02357955038808003c81840b805001e00bc03e01de060e404001fc0e407103201780a004f01f00bc0235f8aa81c402800e006001d00c805002200e0027c03a41c80da068033c1980c8054023811a04e,0x20901fcf1eea1e6c1de11d3c1c971bf21beb1b871b231a7f1a0e19c4195318ef188b181a17a7172916ab16551619154b150214b9146213e2136412f1124a11a3116710dc10520fb80f3a0eba0e3a0d860d150c540b5f0ad40a4709bc092208a4084007ea0779070806950656061905a804da046703f40326027f01d8013100970000)) else (if page < 26 then (0x3f81fa0cd06002dc13209404501f80f206102cf101fa0cd057827c13a097e205e01fa0f0060027410007f03c81c00c202f008f403811abc38817e0bc02000fe07903080bf880c004e8078030010aa804d016803400d74038817e08f02740fe079030808002174038817804e81fc0f20610100042c008003f81840b004f01000478187102f00f1072030010007f03c818405c02c01000640238d03880f101700a38107102fc17807f03f41800bc04001fc0f2061010007efc08003f81d80c204f01b80bf58858010007f0308134040019008f0335887102fc17807c02000fe07903080be800ec06002f0168090040011005f0232e87101fc0f10700344122080030816007002f00f8067f81f00f107703a01c00d006002c34397402f00fe07883901c00d0058027413009104001f80f207603080f806e02f010007c03355038812c06783241800af04c814007003001680a4040011006554088018409a02f0148080023c407f03e01c80e00600270100030d5e1c40bf05e01c80e004001fc0f20710320183880e006001fc0f207103000b00219783880c004e0084023fa0ee075833c19a0bb057f030e205e01fc0f804001fc0f20720388140060029d625d00e204701fc0e0060027c100079038818405a02000e804358871023a0fe07e83001000790308082e8071018009f00c00435887102380e003f81e40c202000e8064019c08d5e5540e202000fe07103080c005a02000f807402355038817f08e01c40c2030016808003a011e046af0e202000fe06e03081680a802000c80538811d07f03c018008003f81e40e006101070235787102f011c04001e40c202000f8074019c407803b81c80cf06002bc1580a704f8243811abc38817e04001fc0dc06102a6b007e83c01c80c005f02dc15e0ad055027c0e006102880475807102f010007803901800af056827c10007f03c81c00c202900e80474407101fa0f0072033c1800ad054827c0e0061028eb10e205f823c11c04001fc0c202000f80775897403880fe060027810007903080b404001dd621c40bc03e01c008003f808003e01d0066b12e8071018009e04802000fe079038018405e02000ef100fe079030816c05401dd621c406002000f807903b01c00c203e0100074032016d621c409483f81fa0c004001e40c2020aa8110030813c0600290100044019ac438811107f03f418008003c8184041ac438817903f81e40c202b0100076aa007402200d0037100fe079030816c04001d0066b10bc03e010007f03a01840b4037d621c409783f81fa0c004001e40c2020e046af2aa07100c203e01800bc05a02000f8076e807101fc0fc07c0380180080026812405e02000f80775819742000f107703901a00a904882000f206101e00b404001d00cf1010007f02f013c06002f016807f5784bc1c008003f81e409e0370178067880f107202bc13e091d101c408c03c41800a9048809404001900a0028009c407e83e01e20e407003501800ad055027c138091e203781a80c904f826411c084,0x225221bb216420bf20321fe81fa91f291eb61e521d911d521c9e1c3a1bc71b3a1acb1a0a199a187117a3173d16cc163215c11575151f147813aa132a12de1251119d111010760feb0f510ec60e530d920caa0c030b760adc0a4f099b094408900810079d071d06aa066b060705940514047a03c602eb027a01fa01b0010900640000) else (0xed668732e87101fc0fc07c03c41c80e0060026410007d03c81800800300167101fc0fd07c03c41c80e00600200060011c905b828013a099043f101fc0f80720380180080018007b5787101c80e004001fc0f2071037018009a030008ea033c17c0af050027c13555038805001f00c005e02d010006402200c0057101fa0de06782b413e09d0427101fc0f8072038018008003080c3880fe07e83e01c00cd06002ac13a091ed46af31a155038808003f81c40c204d01800b003e011e2058023c11807f038018009d04001f80f20610087403811abc38817804001f40f206101f008003e019,0x724062f05a4055b04ea044303ed035302ef027e0200014c00a70000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1677 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<9747 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank) i else 0x8000000000000000000000000000000000000000000000000000000008000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000005102001100000001000000000200000122000001000000010001100000000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<9748 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<9748 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<9748 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<9748 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<9748 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<9748 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<9748 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<9748 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<9748 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<9748 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<9748 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<9748 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<9748 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<9748 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<9748 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<9748 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<9748 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<9748 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<9748 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<9748 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<9748 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<9748 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<9748 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<9748 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<9748 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<9748 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 13, refAt (1664+i.val)<9748 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1677) : refAt i<9748 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<9748, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1677) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<9748, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1677
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x11b82dc8046e085e011b80068046e08be011b80388046e0e1e011b83b98046e097a011b83a48046e0ca2011b83468046e0e0e011b834e8046e013208f48006c31c4001b027f0006c2614001b066d0006c25ec001b02c50006c18f4001b05b90006c10bc001b042b0006c28dc001b06c10006c1e4c001b043f0006c09cc001b09810006c0aac001b00410006c2cec001b06c30006c10cc001b04410006c003402370a41008dc16cc023700ed008dc029c023702bb008dc03dc02370555008dc05e410ed00a782218029e0bfa00a780dd8029e0f2600a7821f8029e132a00a783fe8029e07b600a7826e8029e0bfe00a780db81fba001b04430006c17f4001b01bb0006c0fcc001b07930006c10fc001b03ef0006c19b4001b04b50006c23dc001b019d0006c090c001b05eb0006c0934001b01b90006c2684001b06f70006c22ec001b08c900f64000618e20001821e800060b560001821880006086a0001823b8000619aa00018137800061a12000181bd8000608b200018428800060c56000181bf80006076a0001825d8000612aa0001821b800060286000182198000608b60001821680006085200018510800061a26000180ad800060af20001852380006007600018000800360d8a000d85a88003619a2000d81a880036138a000d82d780036074a000d808d80036172a000d85a9800360aca000d86698003608f2000d830d8003602f605368000c31c400030d130000c10f400030d090000c18ac000304370000c10cc00030cd50000c09bc0003015b0000c291c0003003b0000c116c0003042d0000c10a4000305790000c0dec0003037f0000c050c000304410000c02cc000303b50000c16ac000300a50000c0004001b03510006c33ac001b03a50006c029c001b044b0006c0034023f00e3008fc047c02ab054700aac055409f100a780ef8029e0f4e00a784af8029e128200a782218029e087a00a7810c8029e19ba00a781498029e045e00a783568029e129a00a7813b8029e03b604f08000c31c400030d090000c344c0003043d0000c18ac000304370000c10cc00030cd50000c09bc0003015b0000c291c0003003b0000c02940003045b0000c10b4000304290000c15e40003037b0000c0dfc000301430000c1104000300b30000c0ed4000309410000c16ac000304310000c10d40003027f0000c2e3c0003037d0000c0004014f02730053c027c014f044f0053c0654014f0a830053c16bc014f06350053c2694014f00a7004e4065618e201958138806560b56019582188065608aa019583e78322a013f0443004fc1104013f0195004fc08ac013f06e5004fc12cc013f01f504544000618e200018684800061a260001821e800060c560001821b8000608660001866a8000604de000180ad80006148e0001801d80006014a000182208000600e20001822d80006085a00018214800060af2000182d58000608620001821a800061442000181bd8000606fe000180a1800060166000181da8000610a20001818d80006115a000184908000606e2000184378000612ae0001810a80006013e000180f18000619ba000181498000604720001827c800060896000180a78000602a6000180be800060f5a000183dd800060002024f83c78093e0b3e0692804fc09fc013f043d004fc00ec013f042d004fc2504013f05af004fc18d4013f05a1004fc0274013f064f004fc027c0e1100a980f18288a014b0c710052c18ac014b04370052c10cc014b045b0052c10b4014b037b0052c10f4014b037f0052c050c014b04410052c02cc014b03b50052c2504014b0a5b0052c2b04014b005d0052c0274014b00a50054c02a4049f01570127c20dc18e5015b86388056e1a26015b81388056e1a12015b81bd8056e087a015b81bf8056e0286015b82d58056e0862015b821a8056e10a2015b84aa8056e08ee015b822c8056e0976015b81da8056e19aa015b83508056e0a3a015b83628056e0c5e015b85a88056e06fa015b81a88056e0ec6015b81278056e0246015b80bd8056e02b604ef82b28334a049f0c710127c09f4049f07a70127c16ac049f04310127c10d4049f04770127c1164049f04bb0127c1b14049f02650127c18ac049f04370127c10cc049f045b0127c10b4049f04290127c2884049f08510127c2554049f037f0127c110c049f04410127c10fc049f043d0127c031c049f03710127c0334049f044f0127c093c09df05af0277c142c09df011b0277c2e5409df097f0277c31ac09df029d033c4093e18e2024f80638093e06e2024f84a98093e01a6024f81b08093e050e024f81328093e0886024f81f98093e087e024f846d8093e0a32024f86208093e13ee024f86668093e0fe6024f84a68093e18b2024f84338093e049e04ee8091c255402470baf0091c04940247012305f14295608820a55821e8295601660a5581da8295602720a5580bd8295602b60c2e846dc31c411b700c7046dc034c11b70371046dc0d8411b70953061041d8e18e20763868481d8e0b560763821881d8e086a0763823b81d8e08b2076381bf81d8e10a2076384aa81d8e0d420763831781d8e06fa0763868981d8e09760763836281d8e16a20763831581d8e086e0763821981d8e08b6076381bd81d8e19aa0763819f81d8e121a0763860a81d8e089e0763806681d8e1a220763866581d8e0c36076380ad81bf20d430c710350c09940d430d130350c09c40d430d090350c18ac0d4304370350c10cc0d43045b0350c0dec0d43043d0350c0dfc0d4301430350c16ac0d4304310350c10d40d4308510350c25540d4304770350c11640d4305d70350c0ed40d4309130350c11040d430d170350c21240d4304390350c236c0d4303bb0350c05740d430d190350c2e3c0d430ceb0350c0e940d430a550350c1a840ec704af03b1c12f40ec50b8f822082e3e02ba0b8f821e82e3e02860b8f838782e3e0ee60b8f85c781f621a330c71068cc34241a33037b068cc16ac1a330431068cc10d41a330477068cc11641a3305d7068cc34640871) (ReplayFast.packedGroup 3 0x11f83f28047e0c86059c808dc31c40237066d008dc0a8402370941008dc244c02370441008dc10fc0237043d008dc16e40237042f008dc10ac02370985008dc25ec023706c3008dc1e2c023702c7008dc0b1402370433008dc18f40237015d008dc10dc02370273008dc28dc023706c1008dc1e4c02370981008dc2cec023702ab008dc0ecc0237011b008fc23cc023f091b008fc2464023f0989008fc258c023f07df008fc2904023f05b3008fc04a4023f00ed008fc18dc023f063b008fc0584023f05c903b24046e18e2011b83368046e130a011b83618046e0866011b821b8046e0952011b82208046e12f6011b81628046e02ba011b81608046e12aa011b821e8046e0166011b83c58046e087e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x15b808d8056e070a015b806a8056e0886015b83bd8056e07ea015b83cd8056e1226015b825a8056e087e015b821e8056e0b56015b82188056e086a015b83a88056e15ca015b81338056e05ca015b82928056e17ba015b808f8056e051e015b80aa8056e10da015b812d8056e10f2037680aac10f402ab03b300aac17a41805011f82208047e087a) (ReplayFast.packedGroup 1 0x15b86388056e05fa015b818f8056e0876015b82eb8056e0952015b821b8056e0866015b822d8056e085a015b82148056e0ef2015b82138056e0cda015b84cf8056e1452))))
def a0 : List (Nat × Nat) := [(0,0xe203f81f00e40700300100030), (6,0x1c407c83c41800ad04001fc0c202f), (79,0x3880fe07e83e01c00cd060028013a091), (82,0x7101fc0f8078838018008003000c0058016), (83,0x3880cf056828013e09d), (84,0x3c41d40e405b82a4148091), (141,0xe203f81f20f106002000c2030), (143,0x3811abc38808003081780a80500100074032014), (145,0x7030b801fc0f2072038814006002d), (170,0x15f8aa81c402800c005e01d00c8050022004), (173,0x7101fc0f9070030015a0a904f827010007e03080c005e011), (1322,0x1abc38817107002000fe079038818004001f), (1479,0x1abc3880e004001fc0fa07903000c005e02d)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x24381f78090e0ce2024380d88090e12260243821e8090e0b56024382188090e10a60243832b8090e086e024382198090e08b6024382168090e0142024380e78090e0f96024383128090e099e024381338090e089e0243814b8090e112e0b8280e7c0f94039f04ed00e7c097c039f064100e7c01ac159900a18638802860cae00a182d580286165600a1806880286019600a180628028606c600a181b98028615a200a18562802860ffa0c808036c31c400db004f0036c1e0400db043d0036c16ac00db04310036c10d400db05b10036c0d0400db03190036c0d0c00db02c90036c0c8400db042d0036c035400db012d0036c1de400db09550036c017400db045b0036c109c00db06e90036c10cc00db05b70036c1fd400db04370036c12a400db006d0050c0284039f078500e7c0e74003100a1863880286087e00a181f780286122600a1825a80286088600a180d8802860ce600a1859380286129a00a182ba80286033a00a183e58028604ba00a1813380286193200a185c1802860a5a00a1819d80286051a06588036c211c00db04410036c01b40143008905694013e18e2004f83c08013e04fe004f82218013e07ea004f81508013e1226004f825a8013e0882004f821f8013e087a004f82d58013e0862004f821a8013e04f2004f80e78013e0ea2004f85728013e04ce004f83c28013e0766004f80ef8013e03c6004f80968013e0032004f84d88013e1592004f85508013e157e004f821b8013e01f6004f835a8013e0ef2004f840b8013e084e004f83fa8013e0736004f83968013e009e00a1822780286170600a183418028601420243809b8090e01be024384388090e122e02438239814d2009f043d0027c0ecc009f043f0027c12d4009f04430027c0fd4009f07510027c099c009f09130027c07d4009f028d0027c089c009f0a050027c15cc009f004f0121c0f1c0487019b0121c125c04870b7f0225407d607ba01f583c9807d6088601f5821f807d60caa01f5832c807d60ff201f580db825da01f70847007dc110401f705db007dc1fd401f70427007dc1de401f703a3007dc11fc01f70b87007dc022401f70087007dc043415e10019809680066087a001983c2800660766001983c080066108e001984898006608820019821f8006613a6001985ee800660ef2001982138006602aa001981c88006607260019800c803ee000600fb84d6803ee009a00fb8021803ee02d200fb8099803ee0a5a00fb845f803ee0e1200fb865a803ee08fa00fb848b803ee013600fb807d807d612aa073680f1c31c403c7091300f1c10f403c705ab00f1c10c403c7043500f1c1ed403c7085300f1c2f7403c7061f008f4077e18e201df806a8077e018a01df832b8077e06e601df821b832ba039f0c7100e7c19b4039f091300e7c1104039f043d00e7c16e4039f042f00e7c16c4039f034100e7c0c64039f02c900e7c1424039f042d00e7c0354039f077900e7c116c039f042700e7c10cc039f07f500e7c10dc039f01cf00efc1e1403bf039d00efc2e6403bf0bdd00efc172403bf07e502e54073e04f201cf83c98073e088601cf81fa8073e087e01cf81f78073e096a01cf80d88073e0c0e01cf84bb8073e033a01cf80c28073e039a01cf84308073e0afa01cf84638073e07ca01cf8129813b2033b079300cec12d4033b044300cec1fbc033b077500cec0774183d015b86388056e108e015b813f8056e0002015b83bd8056e0236015b83368056e087a015b82d58056e0862015b821a8056e08ee015b81c28056e0876015b81a48056e01aa015b82eb8056e117a015b82548056e086e015b82198056e08b6015b82168056e0852015b84cf8056e02b6019d860a80676089e019d80ce8073e005a01cf80e78077e0b5e01df831a8077e076201df8353822da039f0c7100e7c110c039f077b00e7c0fd4039f079b00e7c10fc039f03ef00e7c12d4039f043d00e7c241c039f03dd00e7c1d44039f023500e7c073c03bf0b0300efc099c03bf051300efc0b9403bf025f03904067618e2019d821d806760bae019d8254806760b56019d8218806760ef6019d860a80676089e019d821b806760866019d822d80676085a019d8214806761452019d821a80676117a019d84238067604fe019d82218067607ea019d821e8067608ee019d818b80676182e019d8487806760766019d82d7806760c6a019d82fd806760d4e019d803580676010a019d84f7822da02b70c7100adc000402b7066d00adc10ec02b705d700adc12a402b7043700adc10cc02b7045b00adc10b402b7042900adc267c02b70a2900adc046c02b7038500adc035402b7027f00adc110c02b7077b00adc0fd402b7079b00adc10fc02b703ef00adc12d402b705ab00adc10c402b7043500adc0bf402b7015b00cec0c5c033b04e100cec2da4033b072500cec1cac033b002d00cec22ac033b067100cec0654033b036700cec26d4033b021f00cec16bc033b0a6900cec097c13a90195837d806560e620195802882e5a02b70c7100adc0bf402b7000100adc19b402b7043b00adc175c02b704a900adc10dc02b7043300adc116c02b7042d00adc10a402b7099f00adc28a402b705ab00adc10c402b7043500adc22f402b7011b00adc0e1402b700d500adc211c02b7027f00adc10f402b7047700adc056c032b05af00cac18d4032b051500cac0ec4032b019d00cac065403bf044f00efc17ec03bf06a700efc01ac03bf008500efc27bc116d019d8638806760876019d82eb806760952019d821b806760866019d822d80676085a019d82d7806761452019d82d5806760862019d821a8067605ca019d8516806761736019d83208067600d609d480cac31c4032b077b00cac0914032b043d00cac0ec4032b043b00cac175c032b04a900cac110c032b03f500cac1e6c032b043f00cac0fbc032b04b500cac16ac032b043100cac06c4032b067100cac272c032b092900cac2154032b04cf00cac230c032b096500cac0f94032b027500cac1fe4032b06a300cac273c06cd) (ReplayFast.packedGroup 3 0x391826780e4617060391814b8225a06f7001f01bdc10dc06f700d501bdc211c06f7044301bdc0fd406f7091301bdc110406f7043d01bdc190406f70bcd01bdc013406f7016901bdc040406f703a101bdc1efc15cd034384b280d0e096a0343822180d0e07ea0343821f80d0e07de0343833880d0e13960343812280d0e0c4a0343846180d0e07ca034383fc80d0e09da0343830a80d0e0796034384a680d0e0c260343832c80d0e044e094e8127c31c4049f027f0127c10fc049f03ef0127c110c049f043d0127c16ac049f04330127c116c049f042d0127c18d4049f05af0127c073c049f06e90127c24b4049f06d502254090e18e20243842a8090e12ca0243825a8090e0886024381fa8090e087e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x24301c8c04b40723034301c8c0e44073709b101cdc1e1c0737043701cdc0174073706e901cdc112c0737067301cdc24440737097101cdc07dc073701c1024d40e46025a0391806a80e46096a0391822180e4607ea0391821f80e4607de0391833880e4613960391848980e46049e039182d980e4606f60391812f80e4609da039181f280e4604ce) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x27f0121c1454048707930121c1e04048704430121c0fd40487043f0121c0fbc048704b50121c10f4048705ab0121c06c4048706710121c272c048708550121c25940487) (ReplayFast.packedGroup 0 0x4870c710121c19b40487))))))
def a1 : List (Nat × Nat) := [(12,0x3579740aa81c404e026010007f03881840a00300178080028011), (39,0x17403880fd07c83d01e00e406002a413e09c04001fc0c203001780b0040011), (54,0x17403880fd07c83d01e00e406002b013e09c04001fc0c203001780b0040011), (80,0x3880fd07c83d01e00da060027c13208403801840a2011), (125,0x1c08d5e5d02aa871010007f037018406002f0100074032011), (173,0xe203f81c80e006002000fc06101800bc058011), (202,0x3811abcaa81c40b00210100061028012406002000f807402200e), (206,0x3880fd075827c10c084), (231,0x17e0aa80d805c02b414a09904b014006e030017808003a011), (239,0x7101fa0f0072030015a0a904f81840a2011), (241,0x1c4078030010007f03801840a002000e8064028011), (250,0x3880fd07c83d01c80dc06682b415209f), (289,0x2e807101fa0f907a03c01c80c005682a013e09c04c82000fe06101800bc040011), (295,0x1a20aa81c407e83e41e80e406c03001600ad054026412c08003881b80a0030017808003a011), (417,0xe203f41f20f4072036819a0be05802b4132096), (445,0x6892aa07101fa0f405682000fe071030813406002f0100074022008)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f781ec807de07be0afc80fac31c403eb012d00fac035403eb084700fac09fc03eb066d00fac110c03eb05b100fac0c6403eb02c900fac142403eb042d00fac1de403eb045b00fac109c03eb043300fac1fd403eb043700fac03ec03eb0ce500fac16cc03eb022b00fac196403eb094d00fac07d403ef078300fbc03e403ef089300fbc28440a7d01f58638807d6045601f582d8807d6085a01f5822d807d6086601f58423807d6088601f581fa807d6087e01f581f7807d60cda01f5825a807d6087a01f580dd807d608da01f580f9807d6064201f582ba807d60f1a01f5862b807d6189a05b480f9c110c03e701bb00f9c11b403e7043f00f9c092c03e703ef00f9c18fc03e7086100f9c0f9403e709c103f74070618e201c182218070607ea01c18336807060b5601c1821880706086a01c183da8070610a601c181a080706182a01c181b580706148201c1848280706020201c184558070619ae01c183c180706121e032c8044c211c011304430044c11040113026b0044c305c011300f90044c00b40113006d0044c04b4011306650044c02b4011300ab0044c14fc0113016f02e1401b618e2006d8581801b604ea006d81e9801b6108e006d8221801b607ea006d8336801b6096a006d8220801b6087e006d821e801b610a6006d81a0801b6182a006d83a8801b606d6006d8520801b6065a006d82fd801b60762006d802e801b600d6006d8042801b60d32071a8027c0004009f066d0027c10fc009f004f0036c09cc00db00590036c2dd400db0b3b0036c1e4c1301004f86388013e02b6004f84238013e0002004f83cd8013e0ef6004f808d8013e0886004f82208013e009e006d807c801b6005a006d8036802260852008982168022608b60089821980226086e0089832b8022601aa00898096802260d5600898332802260d4a00898056802260ca20089829f8022602f6076c8036c31c400db002d0036c03e400db08470036c110c00db03f50036c10fc00db03ef0036c12d400db04410036c10f400db05ab0036c10c400db04350036c11dc00db07810036c22bc00db068f0036c015400db006f0036c022c00db016f0036c2ff400db012d0036c2bcc00db08530036c0d0400db036b0036c198c00db0b690036c2f4c00db06710036c272c00db032d0036c2bd400db07510036c098400db026705244013e18e2004f80ad8013e0002004f83cd8013e0ef6004f808d8013e0cda004f82208013e0b72004f82178013e009e006d8214801b608be006d8216801b608b6006d8219801b6086e006d832b801b601aa006d8044801b601f6006d80368070605ce01c1827080706022e01c1816780706173201c1837c82a7a022f0c71008bc0b9c022f077d008bc10a4022f042d008bc116c022f0433008bc10dc022f0657008bc0354022f00fb008bc0224022f012d008bc09fc022f0443008bc0fd4022f066d008bc10fc022f043d008bc16e4022f042f008bc045c0383045d00e0c18cc0383051500e0c1ba40383030700e0c19cc0383021f00e0c25c403830a6900e0c1b640383025f00e0c1fe40383037b01844045e08660117821b8045e096a011782208045e087e011783a88045e0db6011781338045e0b6e0117833f82b8a00db0c710036c10a400db042d0036c116c00db04330036c10dc00db00010036c046c00db06570036c035400db00fb0036c022400db012d0036c211c00db027f0036c1e6c00db077b0036c19b400db09130036c10f400db05b90036c10bc00db042b0036c070400db05250036c01b4022f045d008bc18cc022f0515008bc1ba4022f05b7008bc045c03e705b300f9c2f2403e702cd00f9c2bb403e70b8300f9c0e7c141d0117821b8045e02360117832b8045e01aa0117807d8045e0886011783bd8045e07ea0117821f8045e07de011782208045e048a0117808b807ce07ca01f38496807ce0c4a01f38125807ce046601f380f981e52022f043d008bc0ec4022f011b008bc10dc022f0657008bc04b4022f00d5008bc1dac022f04a9008bc211c022f0443008bc10fc022f0afd008bc0e44022f0275008bc16d4022f07b9008bc03dc022f01170602401b6086e006d8221801b607ea006d8489801b6096a006d821f801b60ea2006d8036807d604ce01f582d9807d6170601f585e481aea03830c7100e0c1e4c0383042900e0c10b40383045b00e0c10cc0383043700e0c195c0383044300e0c0fd40383043f00e0c0fbc0383066d00e0c12d40383043d00e0c16e40383042f00e0c2b94038301b100e0c26040383067100e0c272c0383045d00e0c18cc0383051500e0c2154038306e900e0c25940383034300e0c16dc0383091100e0c1b54038301f700e0c25c4038301c104f5403ee087e00fb80bc803ee028200fb8086803ee122e0bda8044c10fc01130089007dc04dc01f7016d007dc245c17b5006d821f801b6096a006d8221801b607ea006d83a8801b60f26006d80fa801b6044e006d8110801b60ae6006d84a7801b60336006d80dc801b615ea006d80ec825da009f0c710027c056c009f08470027c09fc009f04430027c0004009f077b0027c0fd4009f079b0027c046c009f066d0027c1104009f043d0027c16ac009f04310027c10d4009f07810027c1e0c009f004f0036c145400db006d007dc090c01f70785007dc149401f7039d007dc0ecc01f7039b007dc035401f7012d007dc006401f709b1007dc2b2401f70abf007dc1e1c01f700fb01d1c10dc0747005d01d1c2efc0747078d01d1c1ad4074706e901d1c1adc0747045501d1c205c0747044b01d1c0e4407470a0b01d1c0f940747008701d1c18940747027b025240e6e18e2039b81ce80e6e0f26039b822180e6e0ef6039b81fa80e6e0f36039b822080e6e087e039b80f180e6e1656039b806880e6e018a039b812280e6e06c6039b81b980e6e0722039b81f280e6e0c4a039b849680e6e09a2039b80f880e6e0daa039b80cd80e6e043a09e681c8c1dec0723044301c8c10fc07230afd01c8c0f7c072308bb01c8c0874159d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x12d004cc07d4013301f7004cc09ac01330783004cc23a4013300f9004cc00b401330733004cc19f401330665004cc0264059b016f0166c02b40abd026b8638809ae182a026b8096809ae01aa026b8423809ae0886026b81fa809ae0cda026b821e809ae0b56026b8218809ae0f26026b8487809ae0376026b8121809ae01f6026b8672809ae0b66026b8193809ae00ba026b83c6809ae0dd2026b82d2809ae0896026b851f8313204870c710121c110c048701bb0121c1e4c048708470121c09fc048703f50121c19b40487043d0121c16ac048704310121c10dc048704330121c116c0487042d0121c18d4048705af0121c1ba40487078d0121c112c048704550121c28fc189901f78221807de087e) (ReplayFast.packedGroup 2 0x26618e20099842380266096a0099821f80266087a009982dc80266085e009984c18026607a6009983be80266183200998507802660bf60099802e8026600d609488044c211c0113079b0044c1dec0113011b0044c110c011304410044c10fc0113043d0044c022401330785004cc07040133))))
def a2 : List (Nat × Nat) := [(39,0xe203f81c80e0060027010006101800bc058011), (54,0x7101fa0f907a03c018009d04c81c00c203001780b0040011), (68,0x17403880fe07c839018009d04001fc0c203001780b0040011), (76,0x5d10e203d01800bc04e82640e206e028013406002f016008003c011), (125,0x6b10e2058410007f038814005e011), (139,0x2e887101fa0f907a03c01800ad050027813809904001fc0c2030017808003c011), (224,0x5d00e203f41f20f0060027410007f038018406002f0160080032011), (249,0x3880f9073837019a0bc05802a413e09d), (251,0xe203f81f20c0056827410a011), (289,0xd605d00e203f41f20c0054027c13a08404001c40dc0500178080032011)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x39183c980e4608860391821f80e4605ee0391832b80e4605be039181a980e46073a039180eb80e46196601e28044c31c4011307930044c110c011303f50044c10fc011303ef0044c12d4011305ab0044c10c401130ae50044c19c4011309cb0044c06c4011308550044c2594011300a10044c0354011303910044c3074011308050044c0174011306210044c1274011306130044c07b4011309730044c0a640113084f0044c102c0113094f0044c0a7c011302510044c1f340113097d0044c0a240113008901cdc276c0737026d01cdc0a3407370a7b01cdc10dc0737045501cdc113c0737043301cdc03dc07370b93031c40e4618e20391806a80e46096a0391822180e4607ea0391821f80e4607de0391833880e4613960391842a80e4603620391857280e460f260391833680e4612260391821e80e460b520391819180e4605da0391828a80e4608b6039181d880e460686039181a680e46003e039181bd80e460b6e0391800580e460d46039181d582f3206f7079301bdc10fc06f701b101bdc12d406f7044301bdc0fd406f703ef01bdc19c406f709cb01bdc215406f7034301bdc259406f7066d01bdc19cc06f7091101bdc24b406f7097101bdc12b406f703cd024d4028618e200a1825a80286088600a181fa80286087e00a181f7802860ce200a184e58028610aa00a184b280286036200a18572802860f2600a182d580286086200a1817b802860cae00a181a9802860142037b860e80dee100a037b802e80dee0c42037b824e80dee0c26037b80f680dee12e6037b812880dee109e037b820580dee129e037b81b980dee0f9a037b804480dee01ee037b813680dee1726044e8166c31c4059b04410166c10f4059b00b30166c110c059b043f0166c16e4059b042f0166c16c4059b045f0166c0d04059b03190166c0bac059b02c90166c0cdc059b042d0166c1de4059b00d50166c116c059b04270166c10cc059b07f50166c10dc059b03210166c0b3406f7078301bdc03e406f7004501bdc227406f70b9301bdc106c06f705b301bdc0a3406f700e701bdc196406f70ae301bdc253406f70673019c40c8612260321822080c86087a032183c280c861732032185ee80c860b96032182e480c86009208c08166c31c4059b02c90166c0c64059b05b90166c10bc059b045f0166c1de4059b04270166c1fd4059b05b10166c10b4059b045b0166c10cc059b03410166c0354059b04430166c0fd4059b043f0166c10f4059b0c1d0166c06c4059b03390166c09ac059b02cd0190c0c8406f7011d01bdc1ba406f7053501bdc017c06f7013301bdc3264135502cd822080b36087a02cd805980b36186202cd842b80b360b6a02cd814f80b360c3202cd80b48161204d7066d0135c110c04d702990135c04ac04d705b50135c06b404d70cb70135c30c404d7050b0211403ee18e200fb8027803ee088600fb8000803ee0ef600fb81fa803ee0f3600fb808d803ee087e00fb81f7803ee0cda00fb825a803ee088200fb82d5803ee086200fb821a803ee071a00fb81c2803ee087600fb81a4803ee06b200fb817e803ee01aa00fb82eb803ee145200fb80eb803ee0f4e00fb8254803ee086e00fb8219803ee08b600fb8216803ee085200fb807d809ae11c2026b818b809ae09c2026b85b4809ae0ce2026b8103809ae03ea026b81b3809ae0ce6026b810f809ae129a026b84be809ae0db2026b8488809ae183e026b83f7809ae09fe026b81e8809ae051a026b8286809ae0836026b84a9809ae137e04548103c0414040f010703e8407d60df601f584f6807d6083601f582e6807d601ce059c80adc110c02b7043f00adc19cc02b7021f00adc253402b706d900adc1f0c02b7020703f7403ee18e200fb8485803ee066a00fb821d803ee0bae00fb8254803ee0f4e00fb8221803ee03ae00fb8514803ee000200fb808d803ee070a00fb806a803ee05fa00fb83cd803ee0ef600fb8336803ee122600fb821f803ee087a00fb82d5803ee086200fb821a803ee013200fb8172803ee0a4a00fb81ce803ee17ba00fb8495803ee023e00fb85f8803ee051e00fb81bb803ee035a00fb84b9803ee03ce04de804cc110c013301d7004cc215401330437004cc1e9c0133090b004cc0fd40133043f004cc0fbc013304b5004cc10c401330c1d004cc19c401330965004cc112c01330805004cc04740133005d004cc25d40133049d004cc115401330299004cc186401330133029a40226096a0089822180226048a008981138276a00bb043f002ec0fbc00bb043d002ec07a400bb01d3002ec13540a05004f86388013e0886004f80008013e0ef6004f81fa8013e0f36004f808d8013e0cda004f821e8013e0b72004f82178013e04fe004f84238013e02b6004f8027801760112005d813980176146e005d801c8017600b6005d84cf801760852005d822f80176085a005d860a8017603ee005d822d801760866005d821b801760b66005d8254801760ed6005d832b80176025a005d802e80266059e0099848780266014e0099822e802660c66009982da802660762009983538026601ee0c04802ec31c400bb05b9002ec10bc00bb045f002ec12d400bb0443002ec10fc00bb043d002ec260c00bb03d3002ec306400bb05ff002ec0174013307ef004cc1ba401330d1501834022618e2008983cd802260ef60089808d802260cda008982218022608820089821e802260b7200898217802260112009982148026608be0099821680266182a0099822d8026614820099821980266086e009982d9802660cae0099807d80266025a0099867280266013201f5807c807d6005a01f58332807d60f2e01f5820d807d6015a01f58055807d601ca01f5834a8172a01330c71004cc16e40133042f004cc117c01330c15004cc10a40133042d004cc116c01330433004cc16cc01330437004cc211c0133027f004cc110c013303f5004cc10f40133042b004cc026403eb02cf00fac2bb403eb090f00fac117403eb063300fac283c03eb05fb00fac01ac1291) (ReplayFast.packedGroup 4 0x1efc31c407bf011b01efc1dec07bf079b01efc0b3407bf044301efc022407bf039101efc035407bf039b01efc075c07bf098d01efc1e4c07bf03f501efc110407bf043d01efc16e407bf042f01efc10ac07bf03cb01efc0f3407bf00ef01efc007c07bf03d101efc0ec407bf0bbf01efc1e1407bf0aed01efc10a407bf042d01efc116c07bf043301efc11cc07bf05b501efc25cc07bf03df023ec09dc08fb02d7023ec1a9c08fb099d0374411ce003e0473807b811ce193e04738080815a207bf043f01efc06b407bf0c2301efc1b5c07bf026d01efc3174107903d1863880f460b7203d1821780f4608ba03d183c380c82079b0c7101e6c16cc079b06b701e6c10cc079b032101e6c116c079b042d021440f2e18e203cb822080f2e0b5603cb821880f2e086e03cb822780f2e086603cb822d80f2e085a03cb848680f2e085203cb85df81e12078f044301e3c075c078f085501e3c1e4c078f03f501e3c10fc078f024501e3c0eac078f024d01e3c254c078f0ccd01e3c2b5c12e503ab81ef80eae03360c5081d1c0e74074709d301d1c1de40747042701d1c17e41805024d83c980936087e024d81f780936096a024d822180936100a024d85278093610f6024d824a80936049a03a380dc80e8e0f4a03a380f680e8e03a2077481cdc31c4073705b901cdc11840737080701cdc16a4073702ed01cdc10a40737032101cdc116c07370437021940e4618e2))
def a3 : List (Nat × Nat) := [(39,0x7101fc0e4070030010006101800bc058011), (46,0x3880f907a03c01c80d806402bc1500a7), (68,0x3880fd07c83d01e00e406002b413e09c04c82000fe06101800b8040011), (76,0x6b032e95503880fd07c83d01e00e405782b413e09904001c40a0030014808003a011), (80,0x1c407e83e41e80f0072030015a09f04e026410007f038018405c011), (125,0x1c407f03901c00c004e02000fc06101800b0040011), (173,0x1c407e83e41e80ee076039019a0c90550280132084), (250,0x3811abc2c00e004001840a0049010007c03a011), (259,0xe046af2aa05840c203e01d807c03a011), (294,0x7101fc0f9070036819c0af056828013e084), (309,0x1a243880f907a03c01c80c005e02bc15809f04c81fc0e206f), (358,0x1c407e83e41e80f0072030015809c04001fc0c203001700b0040011), (400,0x6b12e8155038809c04c02000fe061028008003a011), (445,0x7101fa0f907a03901920b0056827c138099), (456,0xe203f41e00e406002b413e09c04c02000fe07003080b8040011), (461,0xe2030015c09c04c02000fe06102800b8040011), (465,0x1740aa81c4028013c07003000e8064022004), (469,0x1d80cd05e02bc15a085), (483,0x7101fc0fd07c83901c00cd05782b414009f), (485,0x35807101980c004c01c40c203001700b003a011), (486,0xd621c4066030013809804001fc0c2050026008003a011), (488,0xd621c406002a013809804001fc0c2050014008003a011), (495,0x3880fe07c83901980c0050027c13808003f818406002e016008003a011)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb0044c09cc011300590044c2dd401130b3b0044c1e4c1301000b86388002e009e000b80008002e0f36000b83bd8002e0236000b83368002e087a000b82dc8002e085e000b82158002e01f6000b81668002e0112000b800580716038a03cd806a80f36073603cd84c680f3608fa03cd820c80f36079a03d1831c80f4605d203d1817880f460d7603d1817380f46086603d181d880f46007603d185c880f4601f203d1821b80f4611ae03d182e580f46179203d18083816f2079b0c7101e6c0354079b044101e6c16e4079b042f01e6c10ac079b03cb01e6c0f3407a303d1023fc03bc08ff001f023fc2efc08ff0aed023fc0b3c08ff0bbd023fc013416c5041982218106603ae041981fa81066048a041981d58106208fb0c71023ec110408fb043d023ec02cc08fb05b9023ec10bc08fb042b023ec1f3c08fb0391023ec11f408ff02e9023fc1aec08ff02e7023fc0bcc08ff00070475411f618e2047d806a811f60882047d821e811f60166047d82dc811f6085e047d8215811f607a2047d81cb811f608e6047d8214811f6085a047d822d811f60866047d82da811f617b2047d8017811f616b6047d8576811f600a2047d82ec8268a08e709b1019040e5e18e20397848980e5e08820397821e80e5e0b720397821780e5e0856039783be80e5e059e039783ee80e5e1732039785ee80e5e0fca05ca81c8c31c4072305ab01c8c10c40723043701c8c11540723043301c8c116c0723042d01c8c10a407230a2d01c8c1e14072308eb03c14071618e201c5822080716087a01c580598071605ee01c5842980716061e01c5816f8071601f201c580228071616d201c581ce80716176e0b4a8005c31c4001700010005c19b4001700890005c13840017011b0005c1dec0017079b0005c013c001700fb0005c0b34001704410005c10f4001700b30005c110c001703f50005c10fc001703ef0005c12d4001706710005c272c0017015b0005c0354001703910005c1e9c0017098d0005c0e5c001700490005c18e4001702e90005c0bc4001702e70005c10cc001703b10005c10dc001701c50005c0bbc0017000b0239c11cc08fb0277023ec025c08fb0975023ec223c05e504738353811ce133a06e880e2c31c4038b00f900e2c12d4038b044300e2c0fd4038b043f00e2c0fbc038b067100e2c1104038b043d00e2c02cc038b067300e2c087c038b06d900e2c2444038b097d00e2c1fbc038b07cd00e2c13fc038b01c50239c09b408e7028d0239c13dc08e7041b0239c306c08e701070239c15ac05e5004986388012601aa0049822080126087a00498059801261226004981ef8012608e60049823e80126003e00498024811fe01f2047f82e4811fe0c4e03068024c31c40093001f0024c11040093043d0024c02cc009309130024c110c00930b930024c17d4009300450024c012408ff00af023fc0e8408ff0307023fc1ce40b95047d8638811f60882047d806a811f607be047d8326811f60952047d821e811f60612047d8193811f60d6e047d81ae811f6008a047d839d811f60cd6047d81d8811f60ba20bd48239c31c408e704b50239c1e6c08e704430239c1dec08e703f50239c10fc08e703ef0239c19c408e7066d0239c138408e704410239c19cc08e7021f0239c1b6408e709110239c25f408e707ef0239c1f3408e704ff0239c071408e7026d0239c0a3408e704f70239c209408e709cd0239c09a408e70b930239c275c061103df863880f7e0b5603df821880f7e086e03df822780f7e086603df822d80f7e085a03df821480f7e0f0603df807c80f7e008a0b9281cbc31c4072f02cd01cbc056c072f00d501cbc0e44072f04b501cbc110c072f03f501cbc10fc072f03ef01cbc19c4072f09cb01cbc19b4072f04e101cbc1104072f043d01cbc02cc072f039701efc10dc07bf04a901efc106407bf07cf01efc16d407bf03df0239c04ac08e701790239c050408e7076d05f3410660f4e041982218106607ea0419821f8106612a6041986668106615ae097481cbc31c4072f02cd01cbc12d4072f044301cbc0fd4072f043f01cbc0fbc072f067101cbc0354072f039101cbc0e5c083305ab020cc10cc0833045b020cc10b40833090d020cc10a408330783020cc03e40833044b020cc002c0833011d020cc0f7c08330107020cc05e408330109020cc228409f503df825a80f7e088603df81fa80f7e087e03df81f780f7e0ce203df81cb80f7e131a03df83d380f7e0cda03df820d80f7e0aae03df814680f7e051603df832c80f7e140e03df802e80f7e129a03df853380f7e049601ec81cbc0914072f044301cbc0fd4072f043f01cbc087c072f0c5501cbc1b64072f091101cbc1fe4072f07ef01cbc1f34072f0c5101cbc0714072f03e504b340e4618e20391822080e46087a0391805980e460886039181fa80e46100e039182d480e4605da0391818280e4608b60391807c80e46008a0391821980e46113a039185c980e46086e0391820d80e460aae039182d980e46051a0391807380e4605160391849280e4615c603918488816da02b70c7100adc19b402b704e100adc110402b7043d00adc02cc02b7044300adc0fd402b702a100adc16ac02b7043100adc10d402b702f700adc1ed402b7085300adc0c3c02b7035300adc03e402b7004500adc081c02b7015b01c8c2e4c072301f501c8c106c0723036b01c8c0d8c0723041901c8c0a340723091104924056e18e2015b825a8056e0886015b81fa8056e087e015b81f78056e0ce2015b84e58056e1656015b80688056e018a015b81228056e06c6015b81b98056e12a6015a8044c31c4011300010044c046c0113077b0044c1e6c0113004f0044c03ec011302cd0044c19b4011305b90044c10bc0113042b0044c02240723052501c8c0e44072f00d501cbc0e6c072f098d01cbc0f1c072f03df01cbc18e4072f077f01cbc0ba4072f02f101cbc1aec072f043301cbc001c072f043701cbc2f24072f010301cbc0404072f010901cbc2f2c072f060501cbc0e5c0a55) (ReplayFast.packedGroup 4 0x22618e20089822080226087a0089808d80226000e00898059802260886008980dd80226087e008983c9802261612008983bd8022607ea008983cd8022607de0089825a802260b7200898217802260b620089822f8022606820089818c8022605920089819b8022605a600898216802260ef20089806a8022608b600898213802260866008983fa80226086e0089825480226011200fb819d803ee179200fb8081803ee02f200fb80a0803ee021200fb8622803ee0b6a00fb862f803ee18b600fb8604803ee067200fb862b803ee185600fb8329803ee0e9605748044c10dc011304a90044c10f4011303b30044c0354011304410044c02cc011304430044c06ec011307930044c1dec011303f50044c1e6c0113011b0044c19b4011304b50044c10fc01130c2d0044c08ac01130cfd0044c04d40113016b0044c19640113046d0044c25dc01130c450044c2534011308050044c142c011305b50044c09240ffd000786388001e0886000780dd8001e087e000783c98001e1612000783bd8001e07ea000783cd8001e07de0007825a8001e087a000782d58001e08620007821a8001e08ee000781c28001e0876000781a48001e06b2000781728001e117a000785148001e182a000784878001e187a000780eb8001e0766000781b78001e066a000781bb8001e183e00078003802260c06008984a68022600d600898099802260522008982df802260fda04aa8005c00040017066d0005c10fc0017))
def a4 : List (Nat × Nat) := [(3,0x7101fc0f9078039018009f04e82000fc03001700b0040011), (5,0x7101fc0e4070030013808003080c0058011), (36,0xe203f81f20e0066030015e0ad054027813809904001fc0e2061018008003a011), (68,0x7101fc0f9072030015809f04e82000c203001700b0040011), (173,0x7101fa0f907a03c01c80e006002b413c09c04c82000fe07003080b8040011), (456,0x35803381800a804f026012006101f00dc060011), (459,0x1ac43880c004f027013008003f81840bc050010007803a011), (495,0x1ac01980c004f02000fe06102800ec03a011), (524,0x7101fa0e4067833415e0ad), (569,0x358974038809c04c02000fe061028008003a011)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x43d01cac214c072b065701cac0924072b043701cac26d4072b06df01cac25dc072b043301cac0d8c072b019d01cac116c072b08a501cac15f4072b042d01cac01ec072b0a5303d14071618e201c5813e807160cda01c5813f807160a1201c582208071600e201c5842380716122601c5821e807160b7201c5821780716085601c580e280e5604920395809680e5604a20395821980e56086e0395819d80e56142a039583c380e56003a0752819dc31c406770251019dc10fc06770793019dc260406770273019dc211c06770b85019dc110406770071019dc244c0677043d019dc2cbc067707a3019dc0ba4067708ef019dc2b54067708b1019dc0e54067705b7019dc098c06770031019dc123406770c55019dc32040677095101944094618e2025182208094600e2025184238094612260251821e8094608b60251831c80946085a0251800e809460ea605ae8124c31c4049308530124c2cbc065901c5821f80716036201c583c980716088601c581fa8071607de01c5825a807160dbe01c584bb8071604aa01c580ce807160afe01c580c280716039a01c584308071604a208c68027c31c4009f043f0027c06c4009f05ab0027c0354009f0b2b0027c0344009f00cb0027c0314009f06570027c0d8c009f0ad10027c0dcc009f0c550027c2c9c009f07fd06404002e18e2000b813e8002e0cda000b813f8002e0a12000b82208002e00e2000b821f8002e0f26000b84c08002e04e6000b80d88002e0886000b83bd8002e07ea000b83cd8002e1226000b825a8002e070a000b821d8002e01aa000b82eb8002e1452000b82548002e165e000b821b8002e066a000b82198002e136a000b836f8002e12ee000b822d8002e06ce000b80ce8002e085a000b82f38002e114a000b81e18002e0afa000b82268002e00f60a528003c31c4000f00010003c19b4000f004f0003c002c000f000700e2c0714049302730124c28dc049309430124c0c0c049303050124c07dc11b101c5863880716000e01c5847080716001601c5802780716000201c583cd807160ef601c5808d80716087e01c581f7807160cda01c5825a80716088601c5821e807160b7201c5821780716085601c5812480716059a01c5860a80716148201c580e280cee046a033b83d380cee131a033b861e80cee0f9e033b81c880cee0cae033b819d80e66073203cd81e680f46136203d183c380f4615da03d1821480f4617b203d1821680f460b6a03d182198116a079b04a901e6c10f4079b03cd01e8c0ecc07a3003b01e8c224c07a30bc901e8c235c07a30107062340f3618e203cd822180f36088203cd821f80f36087a03cd816880f3605b603cd807d80f36005e03cd835980f3602d20b1681ccc31c4073302d901ccc0c9c07330bd9059040cee18e2033b83be80cee059e033b818480cee0616033b85e480cee02020602811ac31c4046b066d011ac3054046b0a41011ac110c046b03f5011ac10fc046b03ef011ac12d4046b043d011ac0c14046b02d5011ac0054046b00f9011ac0ecc046b003b011ac241c046b0751011ac08d40677024b019dc099c06770503019dc0a2c0be101c58638807160cda01c583bd80716182a01c58520807160f3601c5821f8071607de01c581ac80716131a01c48166c31c4059b043d0166c16e4059b042f0166c16c4059b045f0166c0d04059b03190166c0d24059b02c90166c0b4c059b03030166c10b4059b08e90166c1de4059b00d50166c0ecc059b0b910166c03e4059b045b0166c235c059b04270166c10cc059b07f50166c10dc059b08930166c172c059b0c470166c2d64059b0b550166c014c059b0b3f0166c1314059b0beb0166c0e640d2d02498638809260886024983bd8092607ea024983cd8092602360249821f8092607de0249833680926096a024982d58092608620249821a8092607a60249809a80926182a024980fb809260ea20249852080926038a0249812480b36176602cd82eb80b36145202cd846e80b36095202cd821b80b36089e02cd821980b3608b602cd821680b361a0a02cd821481e0a04930c710124c0d54049305a90124c0d4c049303050124c0d34049303230124c25540493045b0124c03e4049304330124c10dc049304a90124c0924059b01790166c0504059b06fd04d44092608660249821b8092607a60249822180926087e024983cb809260836024982ab80926051a0249807280926051602498484809260b96024983f7809260ba6024980d980926139e05b680e2c31c4038b04b500e2c110c038b043f00e2c16ac038b043100e2c10d4038b043b00e2c0d64038b031700e2c0dbc038b033500e2c175c038b0a2900e2c1e9c038b0c3d00e2c0ddc038b002f00e2c2c5c038b005100e2c0404187501358638804d611c2013583cd804d60ef60135808d804d6088601358220804d6087e0135821e804d60b62013581a0804d606920135819b804d6060601358216804d601aa0135807c804d608b601358219804d6086e01358254804d601120135819e804d6005e0135807d804d611fe01358359804d602f20796807dc110401f7043d007dc04e401f7016f06224022618c60c6e8003c31c4000f000b0003c013c000f00010003c1e6c000f077b0003c046c000f043f0003c0fbc000f04430003c1e4c000f0b090003c06ec000f00070044c09cc0113005b0044c15dc011302d30044c0b5401130c5b0044c07dc011301d70044c21540499000782218001e03760007821f8001e0f26000785848001e0ef6000781fa8001e0f360007808d8001e07de000783368001e096a0007800380226011200fb860a803ee03ee00fb8487803ee148200fb800a803ee187a00fb80eb803ee100a00fb842a803ee183e00fb84a6803ee08d600fb8125803ee03a600fb825b803ee03da00fb80db81fba002b0c71000ac16e4002b0461000ac201c002b05a9000ac0b54002b034d000ac0c8c002b0a2d000ac116c002b0433000ac10dc002b0bc9000ac040c002b0101000ac0424002b052b000ac00541795) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1c581d2807160e3e01c5825480716133a01c5854a8071602f601c5809e8302a0017011b0005c1dec0017004f0005c09f40017079b0005c19b4001704410005c09fc001705090005c002c038b01c501cac0e540733012d01ccc094c0733025101ccc10cc073305b301ccc00840733012701ccc27f40733013d02994094e087e025380d88094e0f26025382218094e07ea025381f78094e096a0253836f8094e12ee025380ce8094e030a025380e68094e10c2025382be8094e118e025381f28094e04a604ec81cac31c4072b027d01cac19b4072b027f01cac1424072b044101cac01c4072b084701cac10fc072b079301cac2604072b027301cac06c4072b044301cac0fd4072b091301cac12d4072b) (ReplayFast.packedGroup 2 0x71618e201c5813e807160f3601c583bd807160cda01c5848980716088601c5822080716087a01c581ac8071606aa01c58403807160b5201c581768071606a601c5828480716016601c584aa8071608b601c5800e8071604a601c5821980716064601c5821b807160762))))
def a5 : List (Nat × Nat) := [(3,0x3880fe072038018008003080c0058011), (5,0x3880fe07c839018009f04e026410006101800bc05a011), (10,0x7101980c005702a013009004001fc0c205001800b8040011), (39,0x3880fd07c83c018009f04c81840a2011), (68,0xe203f41f20f406782bc13a099), (125,0x1c0c38811f04001fc0e2061028013c07c030), (154,0x7101fc0f906002b013c09d04c82000c203001700b0040011), (226,0xe203f81f20f0072030015c09f04e026410005001800b805a011), (282,0x1c407e83e41e80c005702b413c09d04c02000fe06101800b8040011), (292,0xe203c01800a803800bc05a011), (296,0x65e0e2030015009c03700bc05a011), (297,0x1c407e83e41e80e405802a413e099), (358,0x1c407f03c01800ac04f026010006101800b0040011), (413,0x2aa07101fa0cd06002a013e09c04c81c40dc05001800bc05a011)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4410235c10fc08d7043d0235c007408d7046b024bc1e1c092f077d024bc1c44092f00f9024bc0114092f0789024bc2e4c092f083d024bc19cc092f06b7024bc0a34092f065904a6411ae003a046b808d811ae04fa046b8336811ae0a16046b83d3811ae11c2046b83cd811ae0ef6046b821f811ae07de046b825a811ae0882046b821e811ae092e046b84a6811ae0496046b80e9811ae0ce6046b80f6811ae04d2046b824d811ae01f2046b8022811ae10ea046b823581296110a04a5813d8131a09370c71024dc0c1c0937071101804125e18e20497800e8125e01aa049783d38125e11c2049784898125e096a049782218125e08820497821e8125e052a049780ed8125e183e049781368125e08fe0497807c8125e113a049785c98125e107a049783cb8125e051a0497832c8125e07be049781938125e17aa049781d881c7a08ff0c71023fc09f408ff0913023fc10f408ff05b9023fc10bc08ff0783023fc0c4408ff0301023fc10a408ff07df023fc255408ff03b1023fc10b408ff071f023fc116c08ff0433023fc10dc08ff04a9023fc267408ff0651023fc2a5408ff013b02ca411f618e2047d82d5811f60862047d821a811f60876047d817e811f6062e047d819a811f60bae047d8514811f6003a047d85de811f6009a047d802881f42080b0c710202c0e54080b00d50202c0004080b011b0202c001c080b000b0202c16e4080b042f0202c10ac080b066d0202c2664080b03cd0202c0d54080b07a70202c2384080b04430202c1dec080b03f50202c1e6c080b04410202c10fc080b043d0202c30c4080b060f0202c101408fb07cf023ec11f408ff077f023fc1e0408ff02ef023fc0bcc08ff02e7023fc292c08ff0051023fc05a40d65047d8638811f601aa047d8221811f60882047d821f811f6003a047d8235811f60efa047d8022811f61726047d841e811f60d6e047d8146811f60cb2047d84a6811f6128a047d84bb811f60496047d8134811f6118a047d843a811f60516047d808381fa208d70c710235c007408d700d50235c244c08d704410235c10f408d705ab0235c11ac08fb04a9023ec193408fb047d023fc227408ff088b023fc1ca408ff0797023fc172c08ff0ae3023fc226406bd047d8638811f6060e047d8185811f60256047d8386811f6026608f08235c007408d700d50235c244c08d704310235c10d408d704370235c115408d7044b0235c04ac08d7070d0235c189c08d701690235c04cc08d7096f0235c23c4196904058638810160b560405821881016086a0405821d8101605fa0405818b8101606ce040582eb81016145204058103807d2072b0c7101cac0004072b011b01cac001c072b000b01cac16e4072b042f01cac10ac072b066d01cac2664072b03cd01cac0d54072b08e101cac110c072b077b01cac0fd4072b079b01cac1104072b043f01cac16ac072b043101cac10d4072b047701cac1804072b02f701cac1ed4072b085301cac195c072b06c701cac0c3c072b020701cac03e4072b040501cac119c072b03df01cac106c072b03950235c0a3408d706730235c19641299046786388119e08860467821f8119e1656046780628119e026e046781b98119e0ce6046784a98119e199a094c8202c31c4080b07b50202c16ac080b04310202c10d4080b0c310202c183c080b06e10202c07d406c50355863880d5611c20355848980d5608860355822080d56087a035582d580d5608620355821a80d5606b2035581aa81016100e040582d48101605da040581a981016060a040584aa8101608b60405800e8101601aa0405807c810161982040582198101611160405844e810160f2e0405821b810160b96040585ea810160e5204058380810160752040580408302a079b0c7101e6c16e4079b042f01e6c10ac079b066d01e6c002c079b099901e6c2384079b011b01e6c244c079b044101e6c10f4079b027f01e6c01c4079b01c501e6c0e64079b012d01e6c0f0c079b043301e6c10dc079b03cd0202c26d4080b03d10202c2cbc080b07530202c0074142903d1863880f4605d203d1842d80c02079b0c7101e6c10cc079b043701e6c1934079b064b01e6c12a4079b012d01e6c1104079b007101e6c27fc079b091301e6c110c079b043f01e6c10f4079b05b901e6c10bc079b042b01e6c04dc079b05b701e6c179c079b047b01e6c2bec079b017b01e6c04fc17f903c3863880f0e08b603c3831c80f0e085a03c3842d80f0e0852078281ccc31c4073308e101ccc16ac0733043101ccc10d40733043b01ccc0bf40733031701ccc175c07330a2906484071618e201c582d580716086201c5821a8071605ee01c583da8071610a601c5864880c3a026f0c71009bc0354026f00d101b14002e18e2000b813e8002e0886000b83bd8002e07ea000b83cd8002e0236000b84898002e0882000b821f8002e087a000b83c98002e1302000b81398002e009e000b8005804de038a0137860e804de030a013781ca804de07320137809b80f0e076203c381d280f0e065e03c3821b80f0e04d603c3825480f0e0c9a03c3854a80f0e027603c3809e80f0e16e203c382ca80f0e0f120c328197c31c4065f043d0197c16ac065f04330197c112c065f06390197c00740e2101378638804de087e013783c9804de130201378139804de04fa01378220804de05d2013782d7804de065e01378192804de085a013784aa804de08b601378219804de086e01378135804de09520137823d804de026e03c380a080f0e13360ae281ccc31c4073302fd01ccc0d9c0733033501ccc00740e210395863880e5612260395822080e560b560395821880e56086a0395823b80e560c020395817b80e560f6a0395836380e5606c60395819680e56003a0395831380e5613560395802680e560202039584cd80e560ba6059c80c2c3074030b043f00c2c06c4030b079300c2c110c030b03f500c2c12d4030b0c3100c2c072c030b06df00c2c25dc030b061300c2c2014030b040500c2c0674030b046700c2c061409b1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x7d83b7801f603c6007d8595801f6018a007d809b801f606e6007d803e80e5606a6039584a980e560c22039586668253200fb0441003ec10f400fb00b3003ec11dc00fb0071003ec2f1400fb0b87003ec01fc00fb007d01cac042c15e102f9863880be6000e02f9800080be6023602f9833680be6122602f9822080be6087a02f982dc80be6085e02f9821580be6001602f9847080be6133202f981e680be606aa02f981ca80be601aa02f9820280be608fa02f9823580be60c7202f9817c8125e0efe049781748125e05ce049782198125e12aa049781d88125e01f20497821b8125e0e3e049782548125e0cbe0497830d8125e02f60a948235c31c408d700d50235c1e6c08d7077b0235c110c08d7) (ReplayFast.packedGroup 2 0x14c31c4005308470014c11040053043b0014c0bf4005302e50014c28a40053001d0014c343400530029044a401f618e2007d8336801f61676007d83bd801f60236007d8221801f6087e007d82d5801f60862007d821a801f608ee007d8300801f605ee007d83da801f615e6007d8429801f60d8e007d816f801f6073a))))
def a6 : List (Nat × Nat) := [(5,0x1c407f03e41c80c004f827013208003080c005a011), (20,0xe203f818009c04c01f80a003001780b4040011), (62,0x1c407f03e41c80c004e026010007003080c005a011), (155,0x1e00c806001840a2011), (194,0x1c407e83e41e80e405782a413e099), (226,0xe203c018009e04e01c00c203e01800bc05a020), (380,0x7101fc0e407003001380990400184060011), (407,0xd101c4064030013807101680a4040011), (426,0x7101fc0f0072030015c09e04e02000c203001700b4040011), (460,0x7101fc0c004f02700fc06101800bc05a020), (481,0x32f071018009e04e00bc05a011), (488,0x1c406002a013c09c01780b4050011), (563,0x1c407e83e41e80f0072030015e09903801840a2011), (575,0xaa81c407f03901800a804f02000e206a02800c005a01e)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc7101cbc16a4072f030501cbc0d2c072f045b01cbc2eb4072f043301cbc0be4086d0355822180d56087e0355830580d5618da035582ba80d56189e035581e480d56044a035580df8270a05f300f9017cc014405f30169017cc040405f30797062340b9e18e202e7806a80b9e130602e7833680b9e122602e7822080b9e087a02e7813f80b9e00e202e7859780b9e19c202e783d180b9e00fe02e7818080b9e18ce02e784da80b9e114a0306803fc03e413e1007d8638801f61606007d813a801f61306007d82d5801f60862007d821a801f60f6a007d8429801f6061e007d803e801fe00fe02e781a980b9e011202e781b980b9e00e602e785d680b9e0e1602e781b180b9e0c16032c803fc31c400ff0853003fc19b400ff0913003fc110400ff043d003fc09fc00ff0071003fc092400ff0ce1003fc319c00ff09b5003fc1e8c00ff08a501b1401f618e2007d832b801f6086e007d8219801f608b6007d809b801f608ce007d8305801f6049205a88015c31c4005709830015c1e6c0057077b0015c046c005705ab0015c10c4005704350015c0e140057043b0015c0c5c005700d50015c175c00570a290015c28dc0057002b003ec0d6400fb0089003ec0ddc00fb0073003ec2eb400fb070b003ec0d9c00fb060b019a401ce146e00738028801ce02020c3a8015c31c40057043b0015c175c005704a90015c10dc005704330015c116c00570a370015c28a4005703850015c09f40057066d0015c09fc00570b2f0015c00b400570bdf0015c0cd400570c350015c26d406cd00298638800a6000e00298000800a60cda00298220800a6087a002982dc800a6085e00298215800a605f20029859d800a60a4a0029803e800a601aa00298014800ae00560073803f801ce0c72007383bf801ce05ce0073835d801ce08660073807c801ce0076007381d9801ce17220073821b801ce11ae007382e5801ce112600738623801ce16b2007385aa801ce00a60073803980d56167e0bea803fc31c400ff002b003fc110400ff043d003fc007400ff007f01aac200c06ab077d01aac03e40911007f8336801fe1676007f803e801fe0056007f803f80d56003a0355847080d5601aa035583bd80d5602360355848980d5608820355821e80d5608d6035581aa80e5e08fa039785ee80e5e07be039782e480e5e0912039681efc31c407bf095301efc035407bf066d01efc2cec07bf044301efc110407bf043f01efc10dc07bf03df024bc10cc092f0ccd024bc116c092f094d024bc3194092f042d024bc1844092f032f02d7411f618e2047d81e6811f601aa047d81ca811f6003a047d8489811f60882047d821e811f60f0a047d8170811f6059e047d8214811f612aa047d807c811f61116047d84d4811f6085a047d844e811f6024a047d822d811f60f2e047d8358811f60866047d801f811f60b9604368235c31c408d7001d0235c04b408d7085b0235c2e1408d70d0d0167400ae18e2002b8220800ae087a002b821d800ae05fa002b8172800ae062e002b8514800ae0766002b85ab800ae0076089e8014c31c40053007d0014c03540053066d0014c2cec0053027d0014c1e6c0053011b0014c16e40053042f0014c10ac005300290015c00ac08d7039b0235c072c08d7007f0235c0bcc08d706390235c1dfc08d706bb0235c10cc08d704370235c12a408d704050235c30dc08d703ff0235c006c0bf10405822081016087a040580598101602d2040580998311207ff052b01ffc177c0c2d01eb8220807ae087a01eb8059807ae113601eb844c8172a00ff0c71003fc110400ff043d003fc02cc00ff00d5003fc27fc00ff0913003fc16ac00ff0431003fc10d400ff001d003fc01fc03d7080300f5c1fd403d70b9900f5c036c03d7042700f5c07ac07ff06b501ffc1de407ff042901ffc10b407ff045b01ffc10cc07ff043701ffc16d407ff070501ffc226c0b9501eb81ce807ae136e011e80e5c1e4c0397066d00e5c06b40397095300e5c072c03d70cb700f5c142c083d01cb80d68072e0f2601cb821f8072e07de01cb82218072e088201cb821e8072e039601eb84b9807ae03e201eb80ed807ae185601eb8687807ae09ba01eb84a2807ae07fe01eb80f58140a00ff0c71003fc035400ff0913003fc10f400ff05ab003fc10c400ff007f0202c03dc080b00f50202c03cc080b04550202c0b6c080b0bdd02e5401fe18e2007f81e6801fe0882007f821e801fe0166007f82d5801fe0862007f84b7801fe01aa007f81ca801fe003a007f8489801fe0cb6007f832f801fe08f2007f81d4801fe0dfe007f8397801fe00fe04058085810160256040584cd8101608aa0405848a80b6a079b016d065f40e5618e20395848980e56087a039582d580e5608620395821a80e5609520395821b80e5608660395822d80e56085a0395821480e560f0a039581ce80e5617ba0395830f8047a00570c710015c1e4c00570b3b0015c244c005704430015c11040057043d0015c16ac005704310015c10d40057043b0015c0d64005702fd0015c0b94005705d70015c28a40057039d0015c2f740057011f0015c0a3c0057086d0015c0ddc005701ad0015c254c005704db0015c32dc005701f1024e400a618e20029806a800a6122600298220800a6087a002982dc800a6085e00298215800a6108e00298038800a60052002b8096800ae170a002b801580e560efe0395835d80e560f460395868680e56186e0395800d817a200570c710015c1104005700710015c27fc005709130015c16ac005704310015c10d40057001d0015c00ac072b080301cac1fd4072b039d01cac2e64072b0b6b01cac109c072b00db01cac172c072b0cbd01cac10dc072b06b501cac10cc072b077901cac116c072b042d02144036e01b607c08015c31c4005708470015c1104005708b10015c00ac072b003101cac0074072b0b8501cac01c4072b044301cac10fc072b0d0d01cac17a4072b048d01cac0b6c072b06cb01cac1b9c072b087901cac05c4072b00af01cac0a3c0a7d) (ReplayFast.packedGroup 3 0x115808a81cfa03670c6700d9c0f4c0367044300d9c0fd40367043f00d9c08ac036709c100d9c1964036707ef00d9c06cc12ed02e7863880b9e01aa02e7858180b9e04ea02e784c180b9e04de02e784ff80b9e054a02e7848980b9e05ce039781cb811960112046583e78119607be046582358119600a2046580b48119600f6046580808119616aa046584d3811960b3e046585b7811960f2e0465820d8119608ca05588235c31c408d700d50235c16ac08d70bad0235c0d7c08d7044b0235c00bc08d704370235c177408d704a90235c03ec174903df863880f7e01aa03df82d580f7e086203df821a80f7e060e03df818580f7e025603df838680f7e080a03df80b480f7e020203df83cb832d2072f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x355003ec09d400fb03d3003ec260c00fb0443003ec0fd400fb066d003ec244c00fb05ab003ec10c400fb007d008ac0b9c022b077d008ac1e24022b007f008ac201c022b07a7008ac0224022b0523008ac0454072f06b701cbc08ac072f09c101cbc06cc072f0ab101cbc15d4072f03c901cbc2ca40e990115806a804560042011585d8804560f7a) (ReplayFast.packedGroup 0 0x3ec31c400fb027d003ec2c0c00fb))))
def a7 : List (Nat × Nat) := [(20,0x3880fe072038018009c0400184060011), (21,0xe203f81f20c004e826410007e03080c005a011), (57,0xe046af0e20444100061028013c03e011), (62,0x3880fd07c83d01e00e4070030013a09904001fc0c203e01800b4040011), (63,0x1c404001fc0e206101780b403e011), (109,0x8003081540a003c010007403200c), (217,0x3880fd07c83d01c80cd05f02a413a099), (229,0xe203e41e80f0072033c1800af056028013e011), (245,0x35887102fc08003f81c40a804f), (380,0x6b10e2044410007f030814004001f), (458,0x38115503880c004c02000fe061028008003a011), (486,0xaa81c40bf81c40c2030016808003a011), (495,0x2aa071019c0c8060027810007f03881840bc030016808003c011), (511,0xaa8110028013c06002d010006402200c), (514,0xe061c408882000fe071030814009e030), (565,0x2aa07102200ce064030010007f038818407c030016808003e011)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4310173c0b9c06ab039701aac0d54074f036301d3c08ac074f0cfd01d3c1964074f094d01d3c092c074f01d300f640d8e01aa0363822080d8e086a0363800d80d8e02d20363808080d8e06c603a7807b80e9e025603a7820280e9e0f2e0cb481b1c115406c70ce502d24006e01aa001b861b8006e06c6001b81ff8006e003605f881b1c035406c7045501b1c169406c70bc901b1c042c18510355863880d5601aa0355848980d560f0a0355816d80d5608520355809580d56085a0355822d80d5608660355821b80d5609520355820280d560e1a0355838580d5605ae0355816880d56187e0355816c80d56144a035581d382ec205cf0c710173c000405cf00070173c00a405cf002b0173c04bc05cf008b0173c035405cf02e701aac0d5406c7031d01b1c16a406c7034f01b1c116c06c7043301b1c10dc06c704a901b1c101406c70c3701b1c0ffc06c7001b02fc40d5618e20355806a80d5608820355821e80d560166035582d580d5608620355821a80d5605c20355816a80d5605b60355803880d56025a0355807b80d560062035583a380d5611f60355860280d5602e60355808680d560f2e0cb48173c31c405cf07930173c035405cf077b0173c10fc05cf03ef0173c19b405cf02e701aac0c7406ab05a901aac116c06ab043301aac10dc06ab035501b1c16dc06c7000901b1c037c06c70363020fc3134083f0951020fc0f64083f0c67020fc304c00290363822180d8e07ea0363825a80d8e08820363821e80d8e18ae0363862580d8e04ea0363808180d8e02160363833d81c2206ab044301aac06ec06ab079301aac0fd406ab066d01aac10fc06ab0a3f01aac1b5c06ab0c4d01aac253c06ab0c6701aac2ca40029031d822080c76087a031d805980c761226031d803880c76025a031d85c280c760c2e031d83d180c761a1a031d837780c76003605e88173c31c405cf04430173c06ec05cf07930173c110405cf043d0173c02cc05cf03f50173c244c05cf02d50173c01c405cf012d0173c2cbc05cf0b850173c0b4405cf07a30173c319c05cf08a50173c313405cf0a3f016b4022e18e2008b82208022e087a008b80598022e0886008b83bd8022e07ea008b808d8022e0b56008b82188022e086a008b83da8022e10a6008b832b8022e05be008b821b8022e0866008b822d8022e085a008b82148022e05ce008b83c18022e01f2008b81c38022e06c6008b80378022e06e6008b80628022e11d6008b80398022e0bbe06168037c31c400df05ab0037c10c400df04350037c11dc00df0af30037c214c00df02df0037c195c00df04370037c10cc00df045b0037c10b400df04290037c1e0c00df002d0037c0d4c00df031d0037c110400df043d0037c308c00df0c390037c09b400df032d0037c15b400df03a50037c2fa400df006f0045c02040117067b05e7400b6087a002d80168022e0f56008b80408022e01160bc48173c31c405cf043d0173c0ecc05cf011b0173c214c05cf07b50173c09f405cf079b0173c1dec05cf04b50173c110c05cf043f0173c16ac05cf04310173c10d405cf07930173c021c05cf03970173c0dcc05cf00c50173c045405cf036b0173c08ac05cf0cfd0173c30b405cf06590173c010c05cf070b0173c25dc06590115806280456120a011580808180a010f0c710043c195c010f04370043c10cc010f045b0043c10f4010f03b30043c214c010f07b50043c1104010f00b30043c09f4010f05ab0043c10c4010f04350043c16a4010f06310043c0924010f0c670043c0454010f03730043c0314010f01310043c23ec010f0b850043c021c05cf01730173c185c05cf066f065a404560ae20115862680456181e01148097c31c4025f002b0097c00a4025f00070097c0004025f011b0097c19b4025f043d0097c16ac025f04310097c10d4025f03850097c10ec025f031f0097c0b94025f00d50097c175c025f0a290097c12a4025f04370097c10cc025f045b0097c10b4025f04290097c1de4025f04270097c04bc05cf03590173c0b9c06ab08e101aac146406ab031701aac0e1c06ab036701aac0d54083f0377020fc23ac083f007305ff40e1e00120387806f80e1e175a038780218164206ab0c7101aac1dec06ab091301aac10fc06ab061101aac30e406ab0c6101aac0cd406ab073d01b740b9e18e202e7809780b9e06b202e783d380b9e087a02e781d980b9e087602e7851480b9e070e02e7808d80b9e070a02e7813e80b9e0f3602e783bd80b9e096a02e7822180b9e087e02e782d580b9e086202e7821a80b9e06aa02e781b380b9e072e02e781bb80b9e0e1a02e781738107e0086041f861680dba072f044301cbc06ec072f07a701cbc10fc072f03ef01cbc19b4072f0c5b01cbc254c072f01ad01cbc0f6c072f0cb701cbc30ac072f050b020f40d5618e20355809780d5606b2035583d380d56087a035581d980d5608760355851480d560236035581c280d5601aa035581c380d560f36035583bd80d56096a0355822180d56087e035582d580d5608620355821a80d5618be035581bb80d5605ce035581b780d56185a0355861380d5600860355838580cd205cf09130173c110405cf00210173c049c05cf06030173c01ec05cf01330173c2b6c05cf0a75056e404be18e2012f821d804be0bae012f8254804be086e012f8219804be08b6012f8514804be0236012f81c2804be01aa012f813e804be0ef6012f8220804be0b56012f8423804be00e2012f8597804be066a012f8633804be00fa012f81bb804be022a012f818b804be005a012f85ef830da022b04a9008ac10dc022b0443008ac0fd4022b043d008ac1e4c022b01bb008ac3134022b0c11008ac28fc022b0043008ac04041849007d8097801f61112007d85c28185a005700290015c001c0057027d0015c110c005700010015c1dec005703f50015c1e6c0057011b0015c10fc005709830015c0f4c00570b030015c23840057002b003ec01f4022b0273008ac249c022b0575008ac206c022b0229008ac089412cd) (ReplayFast.packedGroup 3 0x984038002600e200098221800260376000983c98002604fa0009821f8002607de000984898002606aa000983c4800260012041f81d38107e189a041f84a88107e07b2041f86338107e1826041f83c38107e0e7a06b681d3c110c074f03f501d3c244c074f04b501d3c0f6c074f022901d3c315c074f052701d3c09d4074f026101d3c14ac074f007b02a440d560886035580dd80d560f26035581fa80d56087e0355851f80d560dae035584a880d56129e0355811280d5610aa0355812b80d560b2e05008173c31c405cf07930173c000405cf00070173c00a405cf002b0173c04bc05cf008b0173c09f405cf079b0173c1dec05cf011b0173c10fc05cf03ef0173c12d405cf04430173c16ac05cf))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9822080026087a00098059800260b560009821880026086a000984038002600e2000980968002600120465820f8119601ee04658018811960e8e0465847d811960e4e046580b981196021a04658588811960f2e0668820fc31c4083f05ab020fc10c4083f05b5020fc1154083f0433020fc26c4083f045b020fc10b4085100098638800260882) (ReplayFast.packedGroup 0 0x986388002601aa))))
def a8 : List (Nat × Nat) := [(4,0x5550e203f41f20c0057027c13a08003f81c40c20300168080032011), (13,0x1a1caa8110067033010007f03881840760300168080032011), (21,0x3880fe07203801800990400184060011), (22,0x1d00dda5540e2017805e02d010007c032011), (55,0x3880f9078039019e0c906002f013c09d04c01c00bc03e01800b4040011), (62,0x15500e205002780f805e02d0150080032011), (67,0x1c407e83e41e00c0057027c13a08003f81c00c20300168080032011), (69,0x7101fc0f9072030013a09804001fc0e006101800b4040011), (138,0x3811abcaa808003f818409e04d0180080032011), (151,0x7101fc0e4070030010007e03080c0040011), (371,0x2aa07101fc0e4070030013e08003080c0040011), (398,0x155038807f038814006002f0168080032011), (426,0x1c407e83e419e0c905702b013e09d), (433,0xd0e5540e2033819808003f81c40c20300168080032011), (451,0xaa806102480dc06002d010007c032011), (459,0x1c407e83e41e80f0072033c1800af056027c13a011), (467,0x1c407e835417009d04d014006002d0150080022008), (527,0x2aa833818004e)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2bf002ec10fc00bb0b2b002ec033c00bb0245002ec0adc00bb0a3d002ec087c00bb08c3002ec1b640ff100218638800860002002183368008600120021815980086055a002183618008608660021821b800860952002182eb80086164a002181638008602360021815f800860f1600218150800860882002182dc80086085e00218215800860042005d859d801761196005d8292801760556005d8424801760056005d80288017611e6005d857080176078e005d815c801761792005d8082801760206005d8084801760de60bca8015c31c40057066d0015c030c0057002b015d4014608820051821e8014612460051801c801460df2005182e4801460fca05ca801cc04b40073043f001cc05e400730141001cc04340073076d05ed400ae18e2002b8336800ae0886002b821f800ae1656002b8067800ae056e002b836b800ae0052002b84a7800ae12a2002b80e1800ae04ae002b8100800ae044205008014c09140053040f0014c110c005303f10014c0874005302270014c244409fd00218638800860f26002182218008607e200218336800860d860021821980086086e00218254800860bae0021822080086087a002181638008601660021808d80086057e0021821f8008607de0021825a800860362002184c08008604e60021842480086081e00218572800860ce2002181588008613960021842a8008612ca00218010800a6183a00298402800a6056e0029802e800a6019e0029808e800a612e6002980f6800a6093a0029815d800a6053e0029814c800a60b0a002980bd814d200430c710010c12d4004304430010c0fc40043043f0010c0fbc0043040f0010c19c4004309cb0010c21540043043d0010c19b400430ae50010c0ac4004303b10010c06c4004307930010c1b0c004304330010c10dc004304a90010c0b04004309550010c0afc0043078b0010c0a84004305b90010c23cc004305150010c18cc0043037b0010c0d0c004302b70010c2904004302b90010c0474004306a70010c2a3c0043017b0010c04fc17b5000986388002600020009808d800260cda000984898002608860009822080026087a000983bd800260f36000980038002604fa00098014800260056000980048008604e60021801c8008600b6002184cf800861286002181728008605be002182148008603760021805980086085a002182bb8008608b60021821980086086e002182548008600420051816a80146072e005184b18014605b60051816c8014601ee0051809580146024e00518242801461762005185c58014602f6005181d480146028e07228010c31c4004304410010c10f4004300b30010c200c004302e10010c2cbc004302d10010c319c00430c4d0010c0b6c004300f70010c00c40043074706024002618e20009801580026005200098003800260002000983cd800260ef60009808d8002608820009821e800260b560009821880026086a00098097800260166000980458002601aa000980048008605ce00218010801461006005183be8014607660051807c8014600760051846b8014600a201bf820f806fe025601bf8376806fe02de01bf807d819a200a30c710028c200c00a307a70028c09f400a3066d0028c244c00a304430028c110400a3043f0028c0a5400a3050b0028c1e1c00a308d10028c1cf400a30c6b035b4008618e2002180038008600560021809780086000200218014800860116002180048008605ce002183d3800860cda0021828c8008601aa0021822080086087a00218059800860886002183bd8008607ea002183cd80086087e002181f780086096a002182d58008608620021821a80086004200518028806fe0f9e01bf81b1806fe045601bf832c806fe129a01bf8125806fe03a601bf80f6806fe04d201bf80df80b3e07be02cf81c380b3e08d602cf81af80b3e080a007280dfc10f4037f03b300dfc110c037f043f00dfc1784037f06d500dfc0a2c037f021b00dfc17c4037f094f00dfc099c037f01bf0294401460ef60051804580146004200518173801460f4e0051806a8014604fa005182218014607ea005183cd801460236005183368014608820051821f8014612a60051802880b3e052a02cf828580b3e11a202cf81ec80b3e15fa02cf81e480b3e0a4202cf828f80b3e051a02cf80f880b3e091e02cf824f80b3e00ba02cf813180b3e051602cf861b80b3e02020550814ac319c18d1005184a9801460f4e0051806a8014608820051821e8014601660051813e801460886005183bd8014607ea0051808d801460cda0051821f8014618460051861c801460c22005181368014603e20051828580146129a0051824f80146052a005181318014608fe0051861b8014600a205c28010c31c4004302e70010c0354004304410010c10f4004300b30010c1e14004302cf0010c10a40043042d0010c116c004304330010c10dc004304a90010c0be400430bad0010c0b5c004300210232c16d408cb002f0232c03ec08cb05dd05d24008618e20021821f800861872002183088008605a20021863080086177a0021801080b6205cf02e70232c31c408cb0465023ec1df408fb007f04034119618e20465821e8119607660465806a81196063a04658182811960b520465807c8119600760465822d8119611ae0465821981196086e046584498119605f20465862381196186e0465802981196167e04c48173c31c405cf02cf0173c01fc05a900098638800260002000980038002600520009801580026025e000980458002604fa000983cd800260ef60009808d80026087e000981f780026096a00098221800260b5600098218800260f26000981738002610060009800481196072e0465820f8119608ca047d835b811f60456047d867e811f60cb2047d84a6811f60496047d80e9807b208cb012b0232c03dc08cb00d50232c110408cb043d0232c02cc08cb09130232c10d408cb01270232c121408cb0bb10232c2e2c08cb08d50232c05ec08cb01410232c0ea408cb08b50232c25bc0cbd) (ReplayFast.packedGroup 3 0x443002ec0acc00bb03f1002ec1b0c00bb0433002ec10dc00bb04a9002ec0b0400bb0955002ec2c9400bb02bf002ec1e2c00bb043f002ec0fbc00bb04b5002ec10f400bb0671002ec272c00bb005d006ac1e9c01ab094b006ac0ec401ab073b006ac2f5401ab066b006ac16fc01ab0593006ac097c01ab0277006ac025c01ab0a69006ac25d401ab0875006ac0a2c01ab02bb006ac041c0b0d005d863880176081e005d807c801760886005d81f8801760cda005d8361801760866005d821b801760882005d821e801760166005d859280176057e005d81508017611e6005d80968017600ba00d5801c803560f2e00d5820d8035617aa00d58073803560eda00d580bd82b9a00bb0c71002ec19b400bb))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2181638008601660021808d800860b720021821780086085600218010801761332005d81578017609c2005d84248017601f2005d80228017600ba00d5846580356055600d5838980356097e00d583f38035600aa0a9e802ec31c400bb040f002ec110400bb066d002ec0ab400bb02af002ec011400bb05b9002ec10bc00bb042b002ec266400bb) (ReplayFast.packedGroup 1 0x2186388008600020021833680086001200218156800860d860021821980086086e00218254800860bae0021822080086087a))))
def a9 : List (Nat × Nat) := [(4,0x1c407f03901c00c00400184060011), (16,0x3880fe072038018009c040018406002c), (20,0x7101fa0f906a83341920ad), (21,0x3880fd07c830015a09f03881840a2010), (28,0x6b10e2058410007f038814006002f), (40,0x6b10e202000fe071030814006002f0100074032014), (330,0x3880fd07c839019e0af054827813a098)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x11d84b1804761482011d851d8047601da011d83718047602fe011d80b18047602c2011d8622804760eca011d815d8047609960d0e8061c31c4018704410061c05740187043d0061c09c401870cf70061c0ecc018704430061c06ec018707930061c1b0c018704330061c10dc018704a90061c0b04018709550061c02cc0187012d0061c2164018702b30061c029c018702bb0061c03dc018700c3008ec2fe4023b0877008ec2354023b0263008ec05d4023b0645008ec1374023b026904384020618e200818000802060012008180108020600ba00818139802060886008180dd802060f260081833680206058e0081808d80206057e0081821f802060aee008180858020612b20081804080476100a011d826e8047609b6011d80dc80476036e011d85438125201030c710040c19b4010304430040c06ec010302730040c15dc010307930040c042c010309590040c0aec010300f70040c09c401030cf70040c0fcc010306c30040c10cc010304370040c12a4010302c10040c25540103078b0040c0a84010304410040c10f4010305b90040c10bc010308f30040c04b4010300d50040c117c01030081008ec01c4023b0039008ec1d94023b0727008ec0a34023b0479008ec1244023b0533008ec0984023b013d04fe4042e087e010b81f78042e096a010b82218042e07b2010b83688042e079207ca806ac31c401ab0273006ac10f401ab0271006ac33dc01ab03b3006ac110c01ab03f3006ac19b401ab06c3006ac10cc01ab0437006ac12a401ab02c1006ac255401ab078b006ac16e401ab0c15006ac00ac01ab090f006ac029c01ab0a3b006ac0ac401ab0633006ac0aec01ab06a7006ac03dc01ab04b1006ac05ec0cbd005d86388017604e2005d867b801760cda005d8361801760866005d821b801760952005d82eb80176058e005d808d80176057e005d83c5801760b72005d8217801761092005d802e8035608be00d5806a8042e0212010b8085804760576011d809580476021a011d815c80476090a011d80a082f22021b040f0086c1e4c021b043f0086c0fbc021b04b50086c110c021b022b0086c33f4021b06590086c2534021b024b0086c074c03d9010b86388042e0cda010b815f8042e01aa010b80848042e0f16010b82dc8042e085e010b802e8042e08be010b82078042e04e2010b867b8042e0886010b80dd8042e07e6010b83618042e0866010b821b8042e0952010b81608042e12aa010b82208042e087a010b80598042e087e010b81f78042e096a010b862f8042e18b6010b815b8042e07b6010b81148042e18ae010b82658042e01be010b82938042e04ea010b82ab8042e04c2010b80bc8042e02160c0a806ac31c401ab066d006ac1e2c01ab05b9006ac10bc01ab02bf006ac017401ab045f006ac103c01ab0271006ac33dc01ab0443006ac0fcc01ab06c3006ac10cc01ab0437006ac12a401ab02c1006ac255401ab02a1006ac110401ab043d006ac23cc01ab0509006ac04b401ab0081006ac00e401ab0bc9006ac0ae401ab022b006ac196401ab094d006ac0a4401ab01f3006ac11e401ab067701584020618e20081833680206019e0081806180206056e008181aa80aea00bb0c71002ec103c00bb0271002ec33dc00bb0793002ec19b400bb06c3002ec10cc00bb0437002ec12a400bb0441002ec10f400bb00b3002ec10fc00bb03ef002ec0a8400bb04b5002ec110c00bb0c15002ec00ac00bb02b9002ec2f2400bb0179002ec050400bb0039002ec311400bb08f3002ec30f405750021863880086000200218336800860012002183618008608660021821b800860952002182eb800860582002184aa80086164a002181638008602360021815f800860542002184898008608860021822080086087a002182dc80086085e0021821580086055a002180108017600ba008184cc80206055e008184248020601f200818022802060e52008184d480206024a008181d48020617120081833380206188e0081847980206010200d5808380356021200d582a680356083600d580568035601ce00d5834a8172a00bb0c71002ec008400bb027d002ec000400bb066d002ec002400bb02ad002ec1b0c00bb0433002ec10dc00bb04a9002ec175c00bb0441002ec10f400bb02c7002ec02cc00bb011b002ec0afc00bb02a1002ec16e400bb042f002ec10ac00bb005d006ac2cec01ab08cb006ac149401ab02ab006ac212401ab00d50086c23cc021b01090086c248c021b010d008ec0aec023b00f7008ec1f94023b0915008ec05e4023b01410622404360f26010d8221804360882010d84a980436035a010d865b8043612e6010d813d8043603e2010d85b58043612ba010d81448172a02130c710084c19b4021304430084c10fc02130b2b0084c033c021300c30084c0adc021302bb0084c1844021309530084c3334129900d58638803560cda00d5836180356086600d5821b80356088200d5821e80356016600d5822180356087e00d5803880356025a00d580288035616d600d5859580356019e00d5806180356056e00d5815d803560dae00d5803080356051200d58265803560e0a00d582e580356029205408030c254400c3094f0030c070c00c302570030c080400c3022102804017618e2005d83c98017604fa005d8336801760d86005d821980176086e005d8254801760bae005d81608017612aa005d859280176058e005d808d80176057e005d83c5801761226005d8221801760882005d821f80176087a005d82dc80176085e005d84c08017604e6005d84248017607ea005d82078017600ba0061813580186183a006180c280186056e00618158801860fbe006180678018608f60061808e801860762006183dc8018602760061809e8018600c20c32802ec31c400bb040f002ec09f400bb066d002ec1b0c00bb0433002ec10dc00bb04a9002ec0b0400bb0955002ec0afc00bb02a1002ec110400bb043d002ec23cc00bb0509002ec04b400bb0253002ec0ac400bb0677002ec2804166d) (ReplayFast.packedGroup 3 0x40f0040c19b4010306c30040c10cc010304370040c12a4010302c10040c2554010302bf0040c1e2c010304430040c11040103043f0040c10f4010305b90040c10bc01030b2b0040c033c0103022b0040c3054010306590040c0adc0103045f0040c14240103094d0040c0a44010306730040c1b54010302330040c11e4010305190040c086c010306770040c2394010302b10040c1fec16f1005d8638801760042005d8000801760cda005d8004801760d86005d821980176086e005d8254801760882005d821e80176058e005d8059801760236005d815f801760542005d82218017604e2005d83c9801760376005d867b8017600ba0081813980206010200c381628030e02ba00c380618047611e6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9d821980276086e009d822080276087a009d8059802760f16009d84a080276096a009d821f802760b72009d8217802760856009d815980276182a009d815c802761792009d8072802760d7e009d82e58027607a6009d80a480276007e009d83a8802761832009d82a0802760c66009d81d88027602ea009c8040c31c4010302a10040c23cc0103) (ReplayFast.packedGroup 0 0x9d863880276146e009d807c802760f2e009d820d802760886009d81f9802760d86))))
def a10 : List (Nat × Nat) := [(16,0x1c407f03901c00c004e02000c2030), (46,0x1c407f03901c00c004f82000c2030), (48,0x3f41ac0d4067833417609f), (64,0x3880fd07c83c01c80e006002b813c09d03701840a2010), (78,0xe205801fa0f406002b813a09004001fc0dc06102800b003e010), (106,0x7101fa0f906002b815a09f04e82000fe07103080c0042010), (132,0x3880fd07c83901800af03881840a2010), (133,0x7101fa0f9050027c13a085), (134,0xe203f41f20e406682bc13e09d)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x13825d8004e0d8a001380958004e087a001381388004e0c560013821b8004e08660013822d8004e085a001382148004e182e001381d98004e0636001383bc8004e084e001382208004e0166001384288004e12aa001384898004e06a2001380188004e009a001382d88004e0c62001383a38004e0a62001380428004e027e001380468004e0a86001385f28004e0b1e00138009801ae101e06608026c31c4009b066d0026c0af4009b03510026c00c4009b043d0026c09c4009b062b0026c10dc009b04330026c116c009b042d0026c10a4009b0c170026c0ecc009b04430026c0fd4009b09850026c16ac009b04310026c10d4009b04770026c1164009b04bb0026c1b14009b0c150026c243c009b03690026c0cac009b06350026c1abc009b0bb50026c1a9c009b01110026c04840fb1004386388010e04e2004380108010e0c560043821b8010e08660043822d8010e085a004382148010e00060043860b8010e0886004380dd8010e0002004383368010e057a004383bd8010e0f360043802e8010e0f26004382d58010e08620043821a8010e1442004384c28010e08ee0043822c8010e0976004383628010e06fe0043821f8010e07de004380268010e06a2004380868010e06d200438021801ae04fa006b81cb801ae06e2006b8095801ae0c06006b80998121200870c710021c0d44008705ab0021c10c4008704350021c18ac008704370021c10cc0087045b0021c10b4008704290021c2884008704410021c10f4008700b30021c12d4008704430021c10fc0087033f0021c243400870c3d0021c1f34008703710021c0a8c008706030021c010c00d701690035c01ac00e30c4902124013618e2004d8138801360c56004d821b801360866004d822d80136085a004d821480136182e004d82d5801360862004d821a801361442004d8221801360cda004d815e801360ef6004d81fa80136130a004d823b8013608b2004d825d801360d8a004d81bf80136025a004d818e80136067e004d80fb80136121e02428001c31c4000700010001c00840007066d0001c0af40007077b0001c1e6c0007005d0001c16ac000704310001c10d40007062b0001c10dc000704330001c116c0007042d0001c10a400070a210001c26140007037f0001c10f4000702f50001c333c000700030026c01c4009b027d0026c0074009b00810026c0b74009b05250026c0ecc009b01cb0026c0dc4009b03a30026c0ffc009b004d003dc01ec0e2900818638802060cda0081815e802060c560081821b8020608660081866780206130a008182d58020608620081821a8020608ee0081822c8020609760081836280206183a008180c280206065e032a8038c31c400e300010038c008400e3037f0038c19b400e302bd0038c1dec00e3079b0038c000c00e3027f0038c18ac00e304370038c10cc00e30ccf0038c0bd400e3005d0038c16ac00e304310038c10d400e3045b0038c10b400e304290038c288400e309850038c11dc00e304590038c12ec00e306c50038c110400e3043d0038c0cfc00e3090d0038c263400e300990038c28b400e302dd0038c149400e3039d0038c0f1c00e303690038c007c00e3052b0038c013400e300430038c01ac00e3085f0038c158417c1000386388000e0cda0003815e8000e0c560003821b8000e0866000386678000e05ea0003802e8000e0b56000382188000e086a0003822d8000e085a000382148000e1442000384c28000e08ee0003822c8000e0976000383628000e06a2000380968000e000600718038802060b62008182848020604a602508001c31c40007012d0001c18ac000704370001c10cc00070ccf0001c0bd40007031b0001c116c0007042d0001c10a4000707790001c109c000705ab0001c10c4000704350001c2884000704410001c10f4000700b30001c10fc000702dd0001c0e74000703b30001c0554000703930001c000c010306410040c010c010301690040c0214010301330040c2914010309170040c2234010305330040c026c0103069f03ec401c60886007181fa801c6130a0071821f801c607de00718336801c6096a007180d8801c615ca00718338801c613960071828a801c610aa007184b28093a00bb0c71002ec19b400bb02bd002ec261400bb05ab002ec10c400bb0435002ec11dc00bb0459002ec12ec00bb06c5002ec110c00bb043f002ec033400bb00c7002ec034c00bb0369002ec0dc400bb0361002ec1b5c00bb0061002ec087400bb0227002ec1b5400bb065904a64008618e20021821f800860002002181f7800860cda002182218008608820021821e800860b72002182178008608560021808d8008600120021836180086057e0021816380086058200218592800860866002180598008612aa0021821b800860952002182eb800860042005d802e801c6055e0071851b801c6109200718207801c600e2008183d38020602120081804080276013a00c3815d8030e025600c3807d8030e0d6600c380bd8030e112600c3854a8030e090a00c3835f8030e056200c380d980ae2013b0c71004ec0424013b040f004ec19b4013b02af004ec1b0c013b0433004ec10dc013b04a9004ec0b04013b0955004ec2c94013b0913004ec10f4013b0089004ec0aac013b0295004ec0ecc013b0893004ec0ac4013b071f04d44020618e2008183d380206146e008183618020608660081821b802060952008181608020612aa0081822080206087a00818059802060f160081825a8020608860081821f802060b7200818217802060566008184a580206182a0081861e8020605720081815d8020602560081807d802060d66008180bd802060eda04b08038c31c400e3040f0038c19b400e302af0038c03e400e30a370038c1b0c00e304330038c10dc00e304a90038c0b0400e309550038c110400e3043d0038c02cc00e302bf0038c0a8400e308f30038c04b400e300810038c00e400e307970038c027400e300710061c2484018707270061c172c018704790061c052413b9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xf84c28003e0b56000f82188003e086a000f823b8003e08b2000f825d8003e0d8a000f82218003e087e000f80668003e018e000f80698003e06d2000f81b88003e06c2000f84a98003e0c22000f86668253200070c710001c00840007062b0001c10dc000704330001c116c0007042d0001c10a4000700010001c19b4000702bd0001c1e6c0007077b0001c0dfc000704430001c10fc000702710001c1e4c0007005d0001c000c001f01bb0007c305c001f00430007c09cc001f000f0018c042c006305770018c3134006303710018c004c006308050018c1374006301b90018c06dc00630a8704a74004e18e2001383368004e057a001384c28004e0b56001382188004e086a0013823b8004e08b2) (ReplayFast.packedGroup 2 0x10e18e2004381868010e0b56004382188010e086a004384288010e12aa0043823b8010e08b2004382208010e06e2004383e78010e0256004385ad8010e0272004380b78010e0eda065e8018c110c006301d70018c1e9c0063043f0018c254c006309750018c074c006301d10018c25340063070303f74003e18e2000f83368003e057a))))
def a11 : List (Nat × Nat) := [(1,0xe203f81c80e0060027c100030), (7,0x1c407e83e41c80e006002bc0c0051), (9,0x7101fa0f9070030015c09f04e82000fe060028013c060008), (16,0xe203f81c80e006002000c2030), (24,0x7101fa0e406782bc15a084), (33,0x1c4070033818009e04001fc0e206002800c003a011), (38,0xe203f41f20e006002b815a09f04e82000dc060028013c07c030), (46,0x3880fd07c83d01c80e0060027c0c0051)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x81807982b8a00f70273003dc26041675001f86388007e0882001f821e8007e04ca001f80018007e145e001f821d8007e0166001f82248007e128e001f82218007e087e001f82dc8007e003e007b8021801ee018a007b807b801ee006a007b81a9801ee05da007b82d4801ee1586007b822d801ee0866007b821b801ee1042007b80bc801ee02b20a32801ac31c4006b00f7001ac0314006b0143001ac0994006b05ab001ac10c4006b0435001ac00d400f70ce7003dc04c400f70177003dc05e400f700bd003dc33bc00f7041b003dc0edc00f705c7003dc1ebc00f704bb003dc10dc00f70bfb003dc10cc08b5004386388010e128e004381328010e06e6004381a78010e0b6a004385a48010e0866045a800fc31c4003f0265000fc000c003f0a2f000fc1124003f043d000fc10ec003f0143000fc1104003f00b3000fc110c003f03f5000fc251c003f0281000fc244c003f04b5000fc10fc003f001d000fc010c003f0337000fc0d4c003f039b000fc0bb4003f05a9000fc20d4003f03ed000fc19c4003f045b000fc1ff4003f0433000fc10dc003f0cc7000fc01c4003f034d000fc007c00f705f7003dc2c7400f70c97003dc0e8400f700af003dc1e4400f705c9020a401c6087e007180d8801c607da007184ab801c60f260071825a801c604260071866e801c618f6007181fd801c618aa007183d4801c609a600718204807b200870c710021c000c0087001d0021c099400870a2f0021c10ec008709470021c0a04008700430038c01c400f707b5003dc214c00f70869003dc0bdc00f70b7b01ca401c618e200718001801c604ca00718517801c6003a00718021801c601260071801a801c608920071821e801c60876007180a1801c6088200718059801c60886007181fa801c6050200718489801c6096a0071821f801c60b7200718217801c616920071841a801c6135e0071822d801c60f0e00718174801c608660071821b801c6193a00718663801c60642007181f6801c60c0e007183fe801c600e2007b82d9801ee003e007b82fb801ee163a007b864b801ee0742007b8057801ee0f22007b82e48105200e3043f0038c06c400e308350038c255c00e304430038c218c00e302130038c097400e30cdd0038c31ec00e30c990038c315400e305450038c097c156d004386388010e0126004382b88010e08920043821e8010e0876004380a18010e0882004380598010e0886004381fa8010e04ca004381408010e12260043825a8010e087e004382dc8010e085e004382d88010e16720043822f8010e0632004381648010e05d6004382d38010e085a004383bc8010e07d60043822d8010e084e004382198010e0fea0043821b8010e198e004381908010e0c0e004383fe8010e0086007182d9801c6003e007182fb801c6163a0071864b801c6074200718057801c60f22007182e481052008709570021c08fc008702130021c11bc0087094d0021c0954008706590021c2bfc0087022704764007618e2001d84a3800760502001d822180076050e001d806580076003a0043819b8010e06a6004383e48010e069a004384ab8010e19ba004381208010e045e004384a68010e03b20043810181f0a003b00cb000ec0344003b0287000ec0994003b0281000ec024c003b000f000ec0074008701df04344007618e2001d82218007612ae001d866e80076106a001d812080076064a001d819380076045e001d84a68007603b2001d810181f0a001f0c710007c024c001f02810007c16e4001f042f0007c2ce4001f03390007c169c001f09570007c08e419b9000386388000e1226000382218000e087e000382d58000e08620003821a8000e08ee000380008000e0cda000380108000e08b2000381bf8000e057a0003825d8000e0ef6000383cd8000e130a000383628000e07ea000380018003e061a000f85a88003e06a2000f83d38003e001e001d800e8010e00860071813e801c600e2007b8139801ee1286007b8581801ee0112007b813a801ee124e007b81b8801ee0aea007b8095801ee0366007b85d880da200e30c710038c007400e3066d0038c0af400e309850038c16ac00e304310038c10d400e304770038c116400e304bb0038c1b1400e3030d0038c2d4400e303510038c1e9c00e3062b0038c10dc00e304330038c116c00e3042d0038c10a400e304410038c10f400e300b30038c214400e309550038c110c00e3043f0038c01c400f70371003dc1f3c00f7012b003dc00bc00f70b9d003dc0da400f7022b003dc196400f7094d003dc0a4400f7024b003dc074c00f70479003dc29dc00f70623003dc04e40ba900718638801c604fa007183d3801c60cda0071815e801c6130a007182d5801c608620071821a801c608ee0071822c801c6097600718362801c6122600718221801c608820071821f801c60112007184a9801c605ba0071814a801c6065600718285801c60e7a0071848e801c618d603688021c31c4008703510021c1e9c0087030d0021c18ac008704370021c10cc0087045b0021c10b4008704290021c110c0087066d0021c0af40087077b0021c0fd4008709850021c16ac008704310021c10d4008704770021c1164008704bb0021c1b140087079b0021c11040087043d0021c0dfc008700b30021c175c0087043f0021c0fbc008704b50021c0cfc0087090d0021c07dc00870c3d0021c2ecc008703710021c1f3c008702dd0021c20bc17b1001d8638800760cda001d815e80076130a001d82d5800760862001d821a8007608ee001d822c800760976001d836280076061a001d85a88007606a2001d8007800760c56001d821b800760866001d822d80076085a001d8214800761442001d82218007607ea001d84288007612aa001d821f8007607de001d848980076087a001d817a80076199e001d85b4800760086001d8618800760656001d81d88007600d6001d82d880076003a00718197801c60e3e0071866c801c60c360071809e82a5200d704430035c0fd400d704b50035c19c40061) (ReplayFast.packedGroup 3 0x85817b802160682008585bd80e5201030c710040c024c0103043f0040c0994010307930040c01ec0103043b0040c1124010304430040c0fd4010309470040c0a04010304410040c10f4010305b90040c10bc01030b490040c26bc0103045b0040c1e04010304330040c10dc01030cc70040c11cc010300810042c0904010b0b150042c133c010b02610042c07c4010b07bf0042c2b2c010b0c950042c066c010b01590042c16cc010b0b0f0042c172410410081863880206087e008180d880206087a008180a180206076a008182dc80206085e008182d3802061446008182be80206033a008180c58020609da00818288802060516008181498020604720081850c802060ade0081819c8020602b2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5b90040c0074010309510040c0214010300810046c0cdc011b039b0046c16a4011b0ac30046c0904011b0b150046c06c4011b045b0046c0044011b04cf0046c0984011b04330046c07c4011b04370046c1e84011b0c9d0046c098c0a890085863880216087e00858132802160f260085803d80216128e00858140802160f6a008584298021610d2) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x7930040c01ec0103001f0040c10440103029d0040c0fa4010303e30040c0f9c010300030040c28bc0103043b0040c1124010304430040c0fd4010302810040c11040103) (ReplayFast.packedGroup 0 0x40c31c40103043f0040c09940103))))))
def a12 : List (Nat × Nat) := [(1,0x7101fc0e40700300100030), (7,0xfe07c03901c00d0067830015804801880bc058011), (14,0x7101fc0fd07c03901c00cf06002b813e06102880c4058011), (15,0xe203f81fa0f807a03901c00c0057027c13808003080b0040011), (26,0x7c039019c0c005d82dc10007f03c818409e03701880bc040011), (33,0x71019c0c00570138062011), (53,0x1c407e83d01c80cf05c02bc15a099), (56,0xe203f81fa0f807883901c00cf06683001600ae054027c13208e), (61,0x6002f816e09f04e02400c2021), (64,0x7101fc0fd07c03901c00cf06002b813e09c0400184058011), (66,0x3880fd078030015c09f04e02000fe06102800c4058011)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf821e8003e145e000f82248003e0876000f81da8003e0166000f80a18003e003a000f8007800be060a002f82d4800be146e002f807c800be08b6002f8219800be086e002f8040800be0086002f8062800be005e008582e08021611fe008580838021602a6008580b78314a01030c710040c0994010300030040c16e40103000f0040c1184010306b90040c28bc0103043b0040c201c0103001d0040c0c14010305a90040c116c010304330040c10dc01030a370040c112401030cc70040c00d4010304a30040c00dc010305b30040c30540103083f0040c03e4010309470040c0d4c0103043d0040c050c010303b50040c0a04010304430040c255c010302130040c0214010300810066c3374019b029d0066c08e4019b056f0066c037406950037807c800de146e0037821e800de0286003781da800de0196003784de800de0b8200378083800de02f20c46801ac03e4006b0a37001ac1104006b043d001ac02cc006b089d001ac2cf4006b0821001ac2e94006b0037001ac054c1951000f86388003e003a000f81328003e0006000f85178003e0876000f82248003e0b72000f82178003e0126000f80488003e003e000f801a8003e135e000f84cf8003a006b0c71001ac0244006b0947001ac0994006b0281001ac16ac006b0431001ac10d4006b07b5001ac214c006b0869001ac0d04006b0cfb001ac0c3c006b0903001ac053c006b0153001ac2fbc05bd000f86388003e0006000f81328003e145e000f821d8003e0892000f800e8003e003e000f801a8003e0122000f80498003e0b72000f82178003e0b56000f85a48003e135e000f822d8003e0f06000f82198003e01f2000f821b8003e011a000f84de8003e018e000f82d98003e1616000f860a8003a006b0c71001ac0244006b0265001ac28bc006b0449001ac00d4008500c7806e819d2003f0c71000fc1104003f043d000fc02cc003f03b5000fc110c003f03f5000fc251c003f0265000fc16e4003f042f000fc10ac003f05ab000fc10c4003f0435000fc2664003f001f0063c1ed4018f08530063c0bdc018f0cbb0063c0c3c018f02070063c228c018f07d10063c124c018f0153056f4007e18e2001f82dc8007e085e001f82158007e04ca001f84cc8007e0122001f80498007e128e001f85a48007e135e001f822d8007e0f02001f82198007e194e0436800ec31c4003b0265000ec000c003b0a2f000ec10ec003b0449000ec251c003b0281000ec10fc003b05b9000ec1e4c003b001f000ec2c24003b001d0063c0254018f00910063c0c8c018f09e10063c0d4c018f05a90063c0b54018f099f0063c116c018f00e10063c10cc018f04370063c030c018f0cef0063c3394018f034f0063c02f40b6500c380708030e087a00c380a18030e088200c380bc8030e02b200c3820e8030e16fa00c3801e82aca017b0443005ec06ec017b03f5005ec08ac017b0085005ec11b4017b041106264007618e2001d821f800760f26001d800f800761612001d8132800760006001d8517800760892001d821e800760876001d80a180076076a001d84a3800760b72001d800e802f6008600bd8062802f601ee00bd801a802f6066e00bd81a9802f608c200bd848d802f605aa00bd841a802f6133e00bd8070802f6145a00bd84f2802f60ade00bd808181322006b0c71001ac10f4006b0143001ac251c006b0265001ac110c006b043f001ac16e4006b042f001ac024c006b0ce7001ac00d4017b017d005ec267c017b09af067d4007618e2001d821f800760f26001d800f800761612001d8132800760006001d8517800760876001d822480076128e001d800e802f6013a00bd804c802f6066e00bd81a9802f60b5200bd816a802f6182a00bd822d802f6069a00bd8219802f6086e00bd8254802f619ca00bd80ac833b2013b0c71004ec10fc013b0793004ec2c24013b0273004ec016c013b00a701694026618e20099821f802660f260099858480266128e009982d58026608620099821a802660132009d83da802760682009d867d8027605be009d860a8027602b2009d848280daa01330c71004cc024c01330443004cc06ec01330271004cc0fd401330265004cc16e40133042f004cc2d24013309af004cc116c01330c17004cc10cc013300e1004cc10dc0133008d004cc154401330557004cc33940133028d004cc132c013305b3004cc11b41899008d82548023602f2008d80ac8338a010b022b0042c08fc010b02130042c1964010b046f04a64007e18e2001f83c98007e04ca001f80018007e145e001f82248007e087a001f821d8007e0286001f82208007e0166001f81da8007e087e001f803d8007e003e0085804a8021601220085801380216064600858176802160b520085864b8021608b60085821980216086e0085866380216010a008d802180236018a008d807b802360b82008d83d7802360f22008d80bc802360ade008d81de82fd2010b0c710042c000c010b09470042c0994010b0a2f0042c1124010b043b0042c325c010b008d0042c16a4010b045b0042c10cc010b04370042c0d4c010b043d0042c050c010b02810042c255c010b00810042c3374010b0085004cc084c0b65008d8638802360b52008d822d802360866008d821b8023606a6008d821e80236076a008d8149802360472008d81a58023601ba008d85718023602b20a188042c1104010b043d0042c02cc010b09130042c110c010b05f70042c2c74010b03a10042c02bc010b05c90042c1e4408290081863880206050e008183e48020604720cdc800fc31c4003f043f000fc0994003f0793000fc01ec003f0003000fc28bc003f0449000fc10f4003f043b000fc050c003f03b5000fc110c003f03f5000fc0a04003f001f0040c0f9c010303e30040c0fa40103029d0040c0204010b00430042c0314010b00f70042c00d4010b00850046c15bc011b03370046c0e6c011b028b0046c0374011b02410046c2c54011b01b10046c13b4011b034b0046c2834011b03c50046c061c0fdd) (ReplayFast.packedGroup 3 0x27813f8009e128e002781328009e12be002784c48009e107e002782168009e08b6002782198009e086e0027840c8009e076a002780a18009e005e002780408009e0b6a0027804a8009e004e008580628021601ee0085817480216192e00858552802160b82008583c88021602f2008582b780216077a0bf48040c31c4010304410040c10f4010300b30040c16e401030ac30040c0bac0103033d0040c0314010300f70040c2a94010301790040c05641465002f8221800be087e002f80d6800be0bde002f8211800be03b6002f80e982532003b0c71000ec0a04003b08fd000ec251c003b0385000ec0cd4003b0989000ec02540691000f86388003e0886000f81fa8003e04ca000f80018003e0882))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4430008c10fc002305ab0008c10c4002304350008c009c0023051d0008c0e04002308df0008c214c002306570008c0bdc0023032d0008c0044010b00950042c0d04010b01d70042c293c010b093b0042c32cc010b0cb10042c2934010b025b0042c1154010b014d0042c17e40a89002786388009e08820027821e8009e0166002781408009e11fa) (ReplayFast.packedGroup 1 0x8c31c4002300030008c003c0023001d0008c0a04002308fd0008c1e9c002302a50008c251c0023))))
def a13 : List (Nat × Nat) := [(7,0x7101fc0fd07c03901c00c005702000c2011), (8,0x1c407f03f41f00e4070030013e09c0400184040011), (14,0x7101fc0c005781f8062011), (15,0x1c407f03f418009e04e02000fe07903080c405e011), (23,0x7101dc0e406782c015e09f), (26,0x6b12aa07102380f807002000fe061018807c03a011), (27,0xd621c407c02000fe079030813403e011), (64,0xd621c407c03c41c00ce06002b013808003f81e40e006101700b0040011), (70,0x6b10e205841f008003f81e40c202f), (76,0x1c407e83e019e0c004f827410007f03c81840a003101780b0040011), (78,0x1c4067830013e09d03080b0042011), (94,0x3880fd078839019e0cd05802a413e09d), (97,0xd621c40b0838010007f03c8184040019), (99,0xb002000f206102f0124040011)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x59d0062c0dbc018b00e70062c2d3c018b0c070062c030406cd00958221802560482009585388025615820095813c802560ae20095863f80256042a009584ab802560346009581fe8025613b2009582388025619ba009584e380256032e009580fd83002010b0c710042c0a6c010b02a50042c233c010b04370042c10cc010b045b0042c10b4010b04290042c10ec010b05d70042c003c010b02c70042c0e24010b00030042c0a04010b05ab0042c10c4010b04350042c3314010b039d0042c0214012b008f004ac0cd4012b00950062c0ddc018b00a10062c0d9c018b00c10062c2fc4018b0b6d0062c21b4023d00a1821f80286150200a1854680286165a00a184a680286039a019c804ac31c4012b000f004ac0a6c012b02a5004ac233c012b0437004ac10cc012b045b004ac10b4012b0429004ac3314012b02c7004ac0e24012b0003004ac0a04012b0913004ac15c4012b01a7004ac0854012b0957004ac31d4012b0cdd004ac2544012b098b004ac08e4012b036f004ac0d9c012b0025004ac03241781008586388021601c20085814d80216054a0085846780216086e008582198021608b60085821680216087600858514802160bae00858221802160b560085821880216086a0085856080216069200858539802161256008581208021606ce00858538802160432008585a7802160342008581b78021601de008582a9802160ed2008581478021606ee008584ab8021603f609c68007c31c4001f00030007c110c001f043f0007c16ac001f04310007c10d4001f04770007c0994001f09470007c003c010b04590042c18ac010b03790042c12ec010b04370042c10cc010b045b0042c2fec010b0a5b0042c025419d5000f86388003e0006000f84a38003e04ca000f81408003e0886000f82208003e087a000f82d58003e0862000f821a8003e08ee000f83008003e0022000f81528003e07ea000f800780216132200858150802160f36008584c28021601660085840c802160f6a0085846f80216086e008582198021608b600858216802160852008584cf8021601960085813f8021611fa0085841f802161276008581b980216018a0085805080216010a00d3860a8034e03ee00d381878034e06d600d385d98034e11d200d383c28034e0dda00d380838241201430c710050c0994014302a50050c0a84014308190050c10dc014304330050c116c0143042d0050c10a40143099f0050c2614014308530050c1ed4014306390050c0e54014300a100ad4032e18e200cb84c28032e054200cb84a38032e04ca00cb81408032e10d200cb81a98032e126a0b668008c31c4002309470008c0994002302810008c110c002305b90008c00440197027f0065c0074019700930065c18f401970a370065c01640197099f0065c2784019700950065c246c019703410065c0bdc0197030f0065c24c4149d009386388024e05020093847e8024e128e009381c18024e0666009384c48024e012a03468008c31c4002309470008c0994002305b90008c10bc00230a2f0008c21240023099f0008c10a40023042d0008c11840023045b0008c024c002300910008c10cc002309af0008c195c086d000f86388003e0006000f81408003e054a000f80078004611fa0011800e80046002200cb80428032e019600d384c48034e01a600e5851b80396060600e5804a80c0201970c710065c0a04019708fd0065c110c019703f50065c251c0197043d0065c16ac019704310065c10d4019703810065c237c019706570065c0cb40197030f0065c10dc019700950065c10cc019703410065c116c01970c150065c24c40197042d0065c0dac01970bb30065c10a4019700cb0072c12e40f0900d386388034e088200d3821e8034e003a00d380598034e050200d3847e8034e0f4e00d381528034e128e00d381328034e088600d3821f8034e12be00d384c48034e107e00d382168034e08b600d382198034e086e00d3840c8034e076a00d380a18034e01a200d3806980396012a00e583c380396060200e5807c80396006e00e585d2803960b6600e5812d80396019e00e58408803960b6a00e5813180396018a00e582e0823fa01a70c710069c10f401a701430069c0ed401a704370069c262401a7095f0069c1e9c01a7027f0069c110c01a704410069c10fc01a705b90069c246c01a703030069c26c401a700f90069c00dc01a70ba50069c16cc01a7025b0069c033c01a708110069c16d401a702630069c031401a705c1047f40346087a00d181da80346088600d181fa80346088200d180838034602a600d180b78314a019f022b0067c0fd4019f08d10067c3334019f046d0067c2534019f01f102634021618e2008581408021611fa008583d380216128e0085813280216087e0085858480216019a0085841f80216085a0085822d8021608660085821b802160cae008580428033e00b600cf81698033e012a02d08066c110c019b093105274021618e2008581408021611fa008584a38021604ca008584af8021613120085801780216107e008582168021608b60085821980216086e008582da802161032008580628021601ee008580138021605a60085804a80b42004f043d0013c050c004f04410013c02cc004f00e10013c030c004f0a11020a40046001e001183d38004604ca0011821f8004600220027802c8009e00f60b748008c31c4002304410008c10f4002300030008c003c0023001d0008c02cc002304430008c0fd4002309470008c16ac002304310008c10d4002300110013c009c010b03810042c1ed4010b08530042c0bdc010b0cbb0042c0c3c010b03b50042c081c010b07d10042c124c010b01530042c05bc15bd002786388009e003a002781408009e11fa0027813f8009e054a002784a38009e04ca002782dc8009e13120027841f8009e085a0027822d8009e08660027821b8009e1032002786638009e004e0085804a8021613c20085865580ba2004f0c710013c16e4004f091b0013c0bac004f03030013c26c40069) (ReplayFast.packedGroup 3 0x2030069c1f8c01a705170069c07bc01a701dd0069c063401a700d30072c088401cb02270072c096401cb094f0072c1b7c01cb01b50072c1fbc01cb07f70072c083401cb040104994034e040600d381238034e042a00d385158034e0a0a00d380c982ad2018b0c710062c1104018b029b0062c0a94018b08cf0062c10dc018b04330062c18e4018b00850062c0c5c018b00450062c116c018b042d0062c211c018b043b0062c28a4018b05d70062c10f4018b03890062c0ed4018b000f0062c0b1c018b00030062c0a04018b09130062c16ac018b04310062c10d4018b0ac10062c0d24018b00670062c0254018b03770062c2a4c018b00550062c028c018b01070062c124c018b08830062c2e04018b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xe5800780396058e00e581c480396000600e5814080396122600e582d580396086200e5821a80396042a00e584ab80396175600e5866e80396047200e581188039606ce00e584a68039601a600e581b78039601de00e580648301a01a704430069c095401a702470069c085401a705710069c0fd401a704b50069c110401a7043f0069c2cd401a7) (ReplayFast.packedGroup 1 0x39618e200e5818b80396053600e5815280396119e00e5821b80396086600e5831c80396087600e58514803960bae))))
def a14 : List (Nat × Nat) := [(7,0x7101fc0e40700300100011), (8,0x7101fc0fc0600184062011), (19,0x1ac43880e004001fc0f206102f0140040019), (66,0x7101fc0fd07c03c41c80e0060027c10007e03080bc04001d), (73,0x7101f80c005781f0062011), (74,0x5f80e203f81fa0f807883901c00cf06002c015a09e04e0244058020), (80,0xe203f41e20e406482a413e091), (98,0x7101fc0fd07c03c41c80e0060027010007e03080bc058020), (101,0x7101fa0f906002b8062011), (102,0x3880b005782b413e09d), (103,0x7e83b81c80cf06682f81760b705802bc13a03b), (104,0x1ac438811f07f03f418008003c818407c020), (105,0xe204041fa0f107703ac1c00cf06683201800b00548278138091), (114,0xe203f81fa0f807883901c00cf06002a413c09c04001f80c202f)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1030085c16cc021700c90085c0424021704290085c10b40217045b0085c16dc021701fb0085c31f40217020b0085c083c021703fd063b40426088201098662804261362010981ce8042601c2010983f0804260de6064e8081c1b740207057b0081c09d40207025f02a7403ee18e200fb8220803ee0b7200fb8217803ee08be00fb8169803ee136200fb81ce803ee01c200fb83f0803ee10ba00fb8327803ee09f200fb802382fda01e70c710079c085401e701a70079c15c401e704430079c16ac01e704330079c116c01e7042d0079c10a401e705b10079c331401e702410079c29cc01e70a710079c112c01e701fb0079c082c01e7020f0079c08b418ed00798638801e6087a007980a1801e6076a007982dc801e6085e007984d7801e6158200798662801e6085a007981ce801e601c20079822d801e609f200798219801e602a2007980a7801e6086e00798661801e60a5e00798130801e604be04f28038c31c400e304410038c10f400e300850038c02cc00e3000f0038c000c00e304430038c16e400e3042f0038c10ac00e302c30038c1b0c00e302b50038c0ab400e301430038c10cc00e304370038c023400e300d10038c331c00e300d90038c03d400e30071003cc023c00f30075003cc0ac400f30ca5003cc01e401e702bb0079c339c01e700bf0079c030401e7017d0079c0ae401e702b70079c2cc401e70aaf0079c325401e707050079c1e4401e7029d0079c1afc01e707690079c0a34158d00798638801e6001e00798161801e60d8600798219801e6086e0079806c801e6050e00798663801e6087a007981da801e6053600798001801e60502007984a0801e6122600798221801e612ae0079866e801e605260079811c801e604620079815b801e6129a0079806e801e601920079812a801e614320079815c801e601e6007981df801e6074200798075801e60a5a0079803c8118a01e703f50079c172401e705bb0079c154c01e700610079c0a3401e7041102cd401c618e200718001801c6001e00718042801c6056a00718220801c6087a00718059801c6058600718361801c608660071821b801c601a200718663801c601ea00718156801c6011a0071806c801c60f1600718140801c60b7200718217801c60566007184d7801c600e200f38033803ce01e602ba807ac31c401eb06c3007ac10cc01eb0437007ac0ab401eb0441007ac10f401eb00b3007ac16e401eb042f007ac10ac01eb02af007ac1e6401eb00f9007ac1c0401eb068f007ac172c01eb00830490403ce18e200f38161803ce0d8600f38219803ce086e00f38046803ce095200f3821e803ce028600f38220803ce016600f3814d803ce054a00f38221803ce087e00f382dc803ce085e00f38215803ce19ce00f3805f803ce018200f380ba803ce02fa00f3815c803ce056e00f3856c803ce166200f38431803ce04d200f38382803ce0d7e00f381f6803ce18aa00f38228803ce01e600f58145803d60f2200f584e7803d604ce067e8079c110c01e703f50079c10f401e705ed0079c1da401e706f10079c16b401e7028d0079c0a7401e70257049240366087a00d980a180366154a00d9807a8036601e600d982e480366156600d981df8036601b200fb81d0803ee01d600fb83a08162a00e30c710038c255c00e302410038c003c00e302c30038c1b0c00e304330038c10dc00e30cc70038c0ab400e300030038c0a0400e304430038c0a1c00e30cdd0038c01c401f702b9007dc03bc01f700c9007dc0adc01f70ab9007dc08bc01f70261007dc253401f7092d007dc1d5c01f701d9007dc095401f7026d0256401c618e2007184ab801c60f260071841a801c6001e00718161801c60d8600718219801c6086e00718663801c6010a0071821e801c6028600718156801c6088200718059801c6053600718152801c6000600718140801c608860071821f801c60b7200718217801c6085600718431801c60782007180db801c6035600718038803ee119600fb8292803ee055600fb833f803ee132e00fb8413803ee194600fb82d6803ee07f600fb801e8115a010b0c710042c0a6c010b02a50042c003c010b00030042c0a04010b04410042c10f4010b05ab0042c10c4010b04350042c0e34010b03890042c10ec010b02c70042c233c010b03590042c0ed4010b05d70042c10dc010b08470042c10cc010b045b0042c10b4010b04290042c021401f7026f007dc23e401f7096d007dc291c01f700e1007dc337c01f700c5007dc0d2401f70631007dc023c01f70335007dc03ec020703770081c2a64020700330081c1eac020700530081c02c4020701070081c054c020709370081c1b4c020707690081c336c0207014b0081c247c17e500fb8638803ee001e00fb8163803ee12d200fb821e803ee053600fb8152803ee119e00fb821b803ee086600fb822d803ee085a00fb8214803ee11f200fb8474803ee04de00fb8523803ee12da00fb821d803ee0bae00fb81c4803ee076a00fb8001803ee050200fb82d5803ee086200fb821a803ee12ae00fb85d5803ee19ba00fb8123803ee052600fb811c803ee046200fb81b3803ee129a00fb8072803ee06de00fb8064803ee106200fb851c803ee13da00fb80a7827ca01cb04430072c095401cb0d0703f14031604820abc8042c31c4010b029b0042c0a94010b08cf0042c10dc010b04330042c0d64010b08470042c10ec010b0a290042c175c010b000f0042c0b1c010b03890042c000c010b02810042c1104010b043f0042c10f4010b05ab0042c10c4010b04350042c18e4010b00850062c0c5c018b00450062c1c94018b00c50072c023c01cb00750072c0cd401cb00e5007dc0ddc01f70033007dc2a4c01f70055007dc014c01f70107007dc054c01f70581007dc2a7401f70b81007dc32e401f702e5007dc0dbc01f70261007dc005c01f7018d007dc08fc01f70217007dc11c401f70499007dc24bc01f70063007dc113401f70539007dc0f3c01f70299007dc143c01f70bab007dc2e9c1569) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x11185388044605de011185a78044603f60111863e804460416011181078044607fa0c768086c31c4021b09570086c0854021b01a70086c15c4021b07930086c110c021b043f0086c0d14021b02410086c29c4021b01b70086c042c021b036d0086c0324021b03650086c07ec021b0c7d0086c082c021b020f0086c0ff418ed010b82218042e14e2010b825a8042e087e010b836e8042e131e010b81f08042e03aa010b8203807b201f70c71007dc085401f70003007dc0a0401f70957007dc337401f70293007dc069c01f70571007dc264c01f7000f007dc110c01f7043d007dc0ed401f70143007dc01e401f70067007dc03cc01f70437007dc328401f70cc7007dc03ec021702410085c29c40217) (ReplayFast.packedGroup 2 0x3cc085400f301a7003cc01e4021b00f30086c10dc021b008d006c403ee18e200fb810a803ee000600fb8140803ee12ae00fb866e803ee034e00fb82b8803ee132600fb8221803ee0b7200fb8217803ee085600fb8086803ee01f6011183c08044605d60111835d80446135e011181208044614e6))))
def a15 : List (Nat × Nat) := [(56,0x3880fe07e83e01e20e4070030015c09c04802000c2020), (60,0x3880fd07c03c41dc0e0067830016009f04882000fe07903401840a002f016008003a010), (66,0x1c407f03f41f00f107203801800ae04001f80c2020), (98,0x3880fd07882b413a091), (108,0x35887102c00f807002000fe079030814004001d), (114,0x1c407f03f41f00ee07603ac1c00cf066830013a091), (121,0x34407101fa0f1077033c1800b004f824410007901600a4040010), (122,0x38811e08e030013c09c04802000fe06101880bc040010), (125,0x7101fc0fd07c03c41c80e0067830013e09c04882000fe06102880bc058020), (129,0x4a01e20cd05d82b412208e03400e0052026), (132,0x1ac4ba01c408e030013e08003c81a00c204d014808003a010), (133,0x3880f107603a419a0be05802b412c091)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xab8662802ae194600ab8661802ae0cba00ab8011829fa00f30c71003cc085400f30003003cc0a0400f30957003cc337400f30293003cc069c00f30571003cc003c00f305ab003cc10c400f30437003cc10cc00f3045b003cc10b400f30429003cc16bc00f30cc5003cc31d400f300e1003cc254400f3098b003cc13e400f3044f003cc05441665004786388011e00e2004782208011e087a004780428011e0166004780078011e0006004782218011e0b72004782178011e08560047803c8011e008e00ab83e7802ae020600ab83c0802ae05da00ab817d802ae0d7a00ab8179802ae135e00ab8098802ae104600ab8443802ae006600ab80b9802ae015607ea8081c31c4020704410081c040c021308f30084c0dd4021303130084c0114110d010386388040e0f9e010382208040e087a010380598040e0212010380818042e01a2010b86638042e0216010d840380436069e010d818280436181a010d8380804360926010d853c8172a02170c710085c1f3c021702810085c0234021700d90085c020c0217030b0085c02fc021700c10085c0c2402170b4f01834020e08820083821e8020e0166008383808020e0d1e008382498020e0106010b86528172a02070c710081c11040207043d0081c02cc020705ab0081c10c4020704370081c1154020704330081c116c02070a590081c10b4020708230081c10a40207016f0081c1e0c02070045054b4011e18e20047803c8011e00e2004780428011e0006004781408011e08860047821e8011e0b72004782178011e0856004782b88011e042a004784ab8011e19ba004781498011e0216004781da8011e008e010383c08040e05da0103831c8040e0d7a010381758040e135e010382198040e01f2010381208040e00ce0103821b8040e14e2010380468040e1942010380d18040e0206010d817880436161a010d80648043605de010d80fd8043618fa010d84ec8082a02170c710085c0a6c021702a50085c2064021703450085c10dc021700950085c10cc0217045b02164011e18e2004780388011e042a0047803c8011e010a004780018011e0502004784898011e0886004782208011e0212004781208011e012a004785388011e085a0047812e8011e03460047822d8011e08e2004782198011e04c2004780cb8011e086e004782d98011e198e004780778011e0bee0047837a8011e0eae004781cf8011e0efa004780238126202130c710084c11040213043d0084c02cc021303370084c16c4021303030084c10b4021300f90084c116c021304330084c10dc021300d10084c331c021307010084c1a3c021304930084c020c02130ca502e5401e618e200798038801e6010a00798007801e6000600798140801e60b7200798217801e60856007984c9801e600f2010980848042e0f02010b81768042e05f6010b831c8042e05d6010b835d8042e05e6010b84d78042e0866010b807b8042e0222010b85398042e004e010b81778042e017e010b85a7816ca02130c710084c264c021302810084c16ac021304310084c10d4021301090085c1124021703450085c0b8c021703750085c175c02170a290085c2404021700f70085c0cc40217092b0085c159c02170bf10085c0d94021700bf0085c2d3c06d90109863880426132601098140804260b720109807d8042614b20109819b8042615860109816a80426069e010982198042614e60109807b80426086e010981a580426004e010985a780426017e034c807dc264c01f70793007dc0a0401f70443007dc10fc01f700fb0084c2404021302410084c29c4021301b70084c0434021301110084c023402130cc70084c0364021302870084c04240217010b008ec0474024305b50090c02fc0b65011d8638804760342011d82d5804760866011d822d80476085a011d821480476198a011d8539804761986011d82258047604c2011d80c1813ca021704430085c29c4021704b50085c10fc021706dd0085c263c021703e10085c07540217040b00f64042618e20109814380426087e010982218042614e2010980db804260f260109866e80426052601098085804260212011d821480476085a011d822d804760866011d82da80476017e05b28084c31c402130cc50084c0424023b0a73008ec330c023b035d008ec098415710111863880446087a011180a1804460b560111821880446086e0111822a804460866011186738044608b6011180b58044602fa01118216804460852011186628044610660111803481c62021b0c710086c10f4021b01430086c1104021b0ac10086c0ca4021b02d10086c10b4021b0ce70086c0e74021b00e10086c116c021b016d0086c05ac021b017d0086c10cc021b085d0086c1bac021b0b310086c172c086d00fb8638803ee087a00fb80a1803ee088200fb82d8803ee05a600fb819e803ee085a00fb81ce803ee01c200fb8673803ee08b600fb80b6803ee02d600fb80be803ee086600fb842e803ee0dd600fb8598803ee0b960436803cc31c400f30071003cc264c00f30085003cc003c00f30003003cc0a0400f30441003cc16e400f30215003cc255c00f30cdd003cc0a4c00f30079007dc0d5c01f70a59007dc201c01f702ed007dc0cdc01f70ac3007dc0b5401f708cd007dc10cc01f70a73007dc038401f707e1007dc10dc01f7034b007dc193c01f70cc7007dc2d3c01f706f301a6401e618e20079810a801e6000600798140801e612ae0079866e801e6034e007982b8801e6132600798007801e60886007982dc801e6085e00798215801e601f60079803c804360f02010d817d804360c72010d8175804360d76010d84d7804360866010d81208043614e6010d821b8043614e2010d817780436004e010d85a78043609960c7c803cc31c400f30293003cc264c00f30793003cc110c00f3043f003cc16ac00f30431003cc10d400f300790086c1124021b03450086c0b8c021b05d70086c28a4021b09010086c0904021b03310086c29c4021b092b0086c06dc021b09050086c042c06d9) (ReplayFast.packedGroup 3 0x798638801e6010a0079821e801e6028600798038801e6132600798023801e6053600798152801e6001e00798001801e60502007982dc801e6042a007984ab801e619ba00798149801e600f2010382308040e0b520103816a8040e08520103822d8040e01c2010382198040e09f20103821b8040e02a200aa803cc31c400f30957003cc085400f301a7003cc15c400f3043d003cc050c00f3029b003cc0a9400f3000f003cc000c00f305b9003cc10bc00f3008f003cc01e402070cc70081c0234020700d90081c02ac020704290081c11740207042d0081c028402070c750081c116c020705b70081c25440207098b0081c10cc020700c902d9402ae0c9600ab821e802ae028600ab8220802ae0166))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x10380478040e02060109866380426011a010980558042601b2010982148042608ba010982168042601420109822d804260b6e0109821980426018205b48081c31c40207043d0081c16ac020704310081c10dc020704550081c10cc020700f70081c208c0207045b0081c05e40207042d0081c10a4020705af0081c3314020700a10081c159c0895) (ReplayFast.packedGroup 0 0x40e18e20103814d8040e054a010380078040e0006010382dc8040e085e))))
def a16 : List (Nat × Nat) := [(35,0x3880fe07e83e01e20e4070030015c09c0400184058020), (60,0x1c407f03f41f00f1072038019e0c0057027c13808003c818404001d), (65,0x6b10e2047823807f03c81840bc031017808003e01d), (85,0xd625d00e204701c00c004f824410007f03e01e40e0061016808003a010), (125,0xe203f81fa0f8078838019c0c004f824410007f03c818406202f016008003a010), (129,0x7101fc0fd07c03c41c80e0067030013e09104001fc0f206101780b404001d)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x798047801e600ea0079821b801e6056200798068801e6011a0079803c802de055e00b7807c802de124200b783d7802de050e00b7805b802f619ba00bd814c802f612ae00bd85ae802f6057600bd80be802f6006600bd8598823fa016f0c71005bc003c016f0003005bc01d4016f008f005bc0ac4016f0079005bc0abc016f00f9005bc1b0c016f0433005bc10dc016f008d005bc2484016f07af005bc1104016f043d005bc02cc016f00d1005bc12a4016f02c1005bc2554016f0143005bc0ed4016f0941005bc244c016f0443005bc0a4c016f0239005bc08c4016f02b7005bc2534016f00dd005bc0324016f0255005bc13e4016f02b9005bc05f4016f08a9005bc311c016f0737005bc0a74016f05cf005bc0ea408c500798638801e6001e00798361801e608660079821b801e6011a0079821e801e6028600798138801e619ee00798070801e600f200b7815d802de01ee00b78411802de0ed200b780b5802de02fa00b784f1802de192a00b78559802de075e0562803cc31c400f3000f003cc09c400f30cf7003cc1b0c00f30433003cc10dc00f30003003cc0a0400f30957003cc02f400f302b9003cc2f2400f30287003cc032400f30cdd003cc08e4056d00718638801c6008e00718007801c600e200798161801e6018a03448038c31c400e300030038c0a0400e3000f0038c021400e300470038c01c400f3009b003cc1b0c00f302b5003cc0acc00f302af003cc01e4016f0433005bc3054016f00f9005bc255c016f0437005bc0ae4016f02bb005bc0234016f00bf05864026e18e2009b821e8026e0286009b82dc8026e085e009b847c8026e018a009b81698026e08be009b81818026e1746009b83488026e02a60cf2803cc31c400f30003003cc0a0400f3000f003cc021400f30047003cc01c400f30443003cc16e400f3042f003cc10ac00f306c3003cc0ad400f302b3003cc0abc00f30433003cc090400f30c15003cc03e400f30437003cc0ae400f3008d003cc2c3400f30287003cc02dc00f300c9003cc337400f30553003cc0adc00f3022f003cc038400f30ab9003cc2c0400f306bf003cc066400f3018f003cc08a400f30225003cc072400f30a8b03f7401c618e2007182dc801c6085e00718138801c612d2007184b6801c619ee00718161801c60d860071815a801c60566007184d7801c601c200718219801c604820071860a801c614e60071821b801c605720071815b801c6011a007185e4801c6050e0071805f801c6016e0071815d801c60aa6007184ab801c6051e0071855c801c603320d0a8023c31c4008f04410023c10f4008f00850023c02cc008f00030023c0a04008f043f0023c16e4008f042f0023c10ac008f00710023c011c00f30079004dc026c018302ed0060c0bec018306390060c1af40183008f0060c01d4018304330060c03e4018302e90060c2484018304370060c324c018300d10060c0234018307af0060c0304021b02f30086c04c4021b00330086c20ec021b0097029d4030618e200c181438030612ae00c1866e80306175600c1811c80306046200c1817780306129a00c180648030601a602f0804dc31c401370079004dc011c01370071004dc02140137000f004dc000c01370281004dc11040137009b0060c23cc018303130060c023c018300f90060c0114018303310060c221c018303750060c0854018309570060c337401830bab0060c08e4018302310060c0d940183094d0060c034c0183036d0060c03bc018300250060c03241079009b86388026e00f2009b80238026e00e2009b82208026e087a009b80428026e0166009b80018026e0886009b821f8026e0b72009b82178026e01be009b80478026e00ea009b804d80306194a00c183e780306021600c1806880306198e00c1804680306195600c180418030601b200c1822e80306061600c1805f803060182010d81f5804361046010d818480436060e010d80be80436168e010d8540804361662010d81f380436129a010d83c8804360cb2010d814681da202170c710085c1f3c021704410085c10f4021700b30085c16ac021704310085c10d4021704370085c1154021704330085c208c0217045b0085c05bc0217017d0085c10b402170b310085c10a402170a9103c14037e18e200df82dc8037e08c200df82d48037e085200df822d8037e195600df821b810ca01370c71004dc085401370003004dc0a0401370957004dc3374013705b9004dc10bc0137008f004dc026c01bf008d006fc32ac01bf00d9006fc10a401bf045d006fc10b401bf0239006fc2eac01bf0231006fc116c01bf05b7006fc253401bf0433006fc032401bf00d302d94026e18e2009b81498026e12ae009b810a8026e087a009b80a18026e0b56009b82188026e086e009b82198026e08b6009b82168026e0852009b82d78026e0f06009b811c8026e1756009b81188026e01f2009b82258026e129a009b806e8026e01a6009b827c8026e089e009b80ac8026e019209e8803cc31c400f30047003cc01c400f30085003cc000c00f305b9003cc10bc00f3042b003cc264c00f30079004dc0bb4013702fb004dc18e4013706bb004dc023c01370433004dc0384013702e9004dc10dc013700a1004dc0234013702ef004dc1a14013702f3004dc0424013702f1004dc0324179100798638801e600e2007984c9801e6008e00798220801e6087a00798042801e6016600798007801e6000600798489801e6087e0079803c8026e11e6009b81718026e011e009b81ce8026e0766009b81988026e0142009b81b28026e01be009b80818026e06da009b80848026e06ea009b807b8026e0262009b80608026e0be2009b804d8284a021308090084c06bc021302170084c15c4021309570084c31d40213095104c54040e01de010380128040e01920416803cc31c400f30047003cc01c400f30085003cc0a6c00f302a5003cc003c00f305b9003cc01e4020701030084c1184021305a90084c10a40213045b0084c10cc021304370084c331c0155) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xb30060c003c018302150060c000c018302810060c255c01830cdd0060c0a4c018300b70060c10cc018304370060c0344018309690060c23e40183008f0060c0234018300bd0060c2eac018302390060c08c4018302470060c16dc0183094d0060c0374018300e50060c16cc018300c90060c155c0183093f02e4402f618e200bd821e802f6028600bd82dc802f6085e00bd8180802f608ba00bd8168802f60d220cf2805bc31c4016f043d005bc050c016f026f005bc116c016f0a47005bc10b4016f00e1005bc24dc016f0429005bc13e4016f017d0679401e618e200798038801e6008e00798220801e6087a00798042801e6016600798007801e6000600798140801e60d860079815a801e60866) (ReplayFast.packedGroup 2 0xb78638802de008e00b7803c802de12d200b78042802de087a00b780a1802de00e200b78137802de088200b78059802de001e00b78001802de050200b782dc802de12ae00b7810a802de19ba00b78149802de016e00c1821980306086e00c18068803060182010d823080436060a010d84d9804360852010d8348833ca018304410060c10f40183))))
def a17 : List (Nat × Nat) := [(35,0x1c407f03f41f00f107203801800ae04e02000c2020), (56,0x1c407f03f41f00f107203801800ae0400184058020), (60,0x3880fe07e83e01e20e4070030015c09004001e40c2020), (77,0x3880fd078830013c09d04882000fe07903080b0040010), (91,0x3880fe07e83e01e20e4070033c1800ae04001e40c2020), (94,0x38811e06002a013c09d04c02000fe07903080a0040010), (111,0xe203f81800ae04f02000f206101700b404001d), (129,0x10006102c013409203c016808003a014), (132,0x1c407f03f41f00f1072038019e0cd06002a413e091), (133,0x6b00e2038019c0c004f02000fe07903080bc04001d)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x853002bc1ed400af0443002bc0fd400af0441002bc24ac00af0bd7002bc053c00af016b002bc2cc415bd004786388011e056a004784dc80afa007b0c71001ec0a94007b000f001ec000c007b0441001ec10f4007b05b9001ec10bc007b029b001ec011c007b0273001ec28dc007b0057001ec25b4007b0cf7001ec10a4007b03b3001ec10b4007b0461001ec116c007b0433001ec10dc007b08cf001ec2064007b008d001ec050c007b0075001ec25a4007b00c5001ec027c007b045f001ec16cc007b008f001ec1174007b0b45001ec16d4007b07cf001ec208c007b00bf001ec2d7c007b0175001ec05f4007b0b31001ec2204007b09fb001ec0ef4007b003d0042c191c0ca100758638801d6054a0075814d801d6146e007584b6801d6085200758216801d608b600758219801d6086e0075840c801d6087a00758467801d602860075867b801d6076600758139801d6050200758221801d608820075821f801d60b7200758217801d6085600758360801d600e20075815d801d601ee00758411801d602ea007580be801d6166200758440801d6053a007581de801d600ce00758047801d605620075803a8021614760085805f8021616be008584fd802160ca20085801e8191a00eb022b003ac178c00eb0659003ac0f941445006786388019e054a0067814d8019e146e006784b68019e0852006782168019e08b6006782198019e086e0067840c8019e087a006784678019e02860067867b8019e04e6006782dc8019e085e006782158019e0d82006780388019e05760067807b8019e1046006780be8019e1102006781d78019e00820067827c8019e1662006784238019e1282006781598019e135e0067860a8019e00ce00758034801d61476007585dc801d6017e09fa8038c110c00e301bb0038c15dc00e307930038c10fc00e309950038c254400e303c10038c104c00e30a870038c06e4129d005786388015e008e0057814d8015e054a005780078015e0006005780388015e00f2005780648015e010a0057803a8015e14d60057817d8015e13260057802b80b8a00eb0c71003ac28dc00eb0273003ac0a0400eb043f003ac10f400eb05b9003ac10bc00eb042b003ac050c00eb00e5003ac023c00eb00750088c0444023b0b75008ec1f14023b07cf008ec0c2c023b0301008ec295c023b0ca5008ec0634023b0687008ec208c023b0433008ec0a4c023b017d008ec10dc023b06cf05594044618e20111821e80446028601118139804460882011182dc80446085e011184c98044614c2011184058044608660111822e80446086e011182da804460142011184048044601ee01118411804460b6e011182d98044602fa0111806e8044616be011183d8813e201cb0c710072c10f401cb01430072c28dc01cb02730072c110c01cb043f0072c16e401cb042f0072c10ac01cb00c10072c297c01cb0b750072c0c0c01cb07c50072c1f3c01cb030b0072c26bc01cb0a570072c090401cb08230072c29c401cb017d0072c0f0401cb01810072c29bc01cb0b130072c0f9401cb03d70072c16dc01cb06dd0072c24b401cb079f0072c086401cb022f0072c07f40a0d00c1863880306087a00c180a18030604e600c18221803060b7200c1821780306132600c1853080306101600c182198030608be00c184d7803060b6a00c181208030601ee00c184118030614e200c180be80306034200c18589803060b6e00c1810c82032010b02810042c02140183008f00604032618e200c9851b803260b7200c982308032605da00c9818280326085200c9802b8331201830c710060c085401830a370060c09cc0183043f0060c10f4018305b90060c10bc0183042b0060c0304019307c50064c2e84060100c186388030604e600c182dc80306085e00c184c980306150a00c184058030618ea045c8042c31c4010b0a370042c09cc010b04430042c16e4010b042f0042c10ac010b00850060c0c0c018307c50060c090401830b770060c068c14e10085863880216042a008584ab8021619ba008582b88021604e6008582dc80216085e008584c980216034e00858542802161016008584168021609d6008581fe8021618ea0085822f80216032e008584098300200f30c71003cc28dc00f3043f003cc16e400f3042f003cc10ac00f306c1003cc1e4c00f500718638801c6119e0071817e801c6086e007182198295a008f0c710023c003c008f00030023c0a04008f04430023c1104008f043d0023c16ac008f04310023c10d4008f00850023c02cc008f00470038c01c400f300790060c1124018308f30060c0b0c018305d70060c023c018300750060c23e4018309690060c0cc4018302e30060c0c4c018300f90060c2484018300b70060c0304019303750064c04c4019308870064c00cc019300af0064c1eac0193016f029f4030618e200c181438030612ae00c1866e80306175600c1811c80306046200c181238030606ca00c184a680306019200c1807280db2016f043d005bc00ec016f00f9005bc0ecc016f0b91005bc235c0b3900798638801e600e200798023801e604de00798042801e6001e0079821e801e60b72007980a1801e600f200b784b4802de016e00c180608044608c20111818280446136601118214804460d22011185d18044602a60cf28060c31c4018309690060c1f3c018308f90060c11040183043d0060c02cc0183000f0060c000c018302810060c12d4018304430060c10fc0183008f0060c0304022300d10088c0234022300bd0088c0434022304330088c16d4022308230088c05f402230b310088c1d64022305b70088c086402230a810088c2a3402230b2d0088c08e40223094d0088c0794022301cd0088c33740223040d0088c1fbc022301bd060f4043618e2010d821e804360286010d81378043608b6010d852380436085a010d82148043612f2010d8348833ca01830c710060c10f4018305ab0060c10c4018304370060c1154018304330060c208c0183045b0060c05f40183042d0060c10a419e1) (ReplayFast.packedGroup 3 0x42d003ac10a400eb0023003ac331400eb030f003ac228c00eb0493003ac2df400eb0cf9003ac167400eb015303804008e18e20023832b8008e086e002382198008e08b6002382168008e087a002382d58008e08620023821a8008e08ee002383008008e0d8e002380a18008e1976002381da8008e10a6002385798008e0f6a002384238008e1226002382218008e0882002381ce8008e01c20023842e8008e144e0023802b8008e065a002384808008e0b620023832e8008e093200238011801d60b0200758296801d6015e00758075801d6197a0075830f801d60cc6007581de81eca00af0c71002bc16ac00af0431002bc10d400af0477002bc180400af06c7002bc32ec00af043d002bc0ed400af))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8581a98021608c2008582d48021605da0085849e8021608520085822d8021601be0085821980216086e008586638332200eb0c71003ac110400eb043d003ac16ac00eb0431003ac10d400eb0477003ac180400eb09b9003ac0e0400eb07b5003ac2bcc00eb0853003ac195c00eb06c7003ac0bdc00eb0cbb003ac10dc00eb0433003ac116c00eb) (ReplayFast.packedGroup 0 0x21618e200858023802160b720085803a8021606ae))))
def a18 : List (Nat × Nat) := [(17,0x3880fe07e83c018009104001e40e0061017808003a019), (30,0x7101fc0fd07c03c41c80e006002b8100061), (35,0x7101e00c00570240062010), (43,0x3880fe07e83c018008003c81c00c203e014808003a019), (51,0x38816007e83c418009d04802000c203101780b0042010), (56,0x3880fd067828013e09d), (58,0x3880fe07e83e01e00c004e024410006101880bc040010), (60,0x71018009c0480184042010), (66,0x3880fe07e83e01e00e006002b813808003080c4040010), (91,0x1c08d5e1c404001fc0c205a028008003e019), (96,0xe203f41e20ce06002c013e09c04882000fe07903080bc058021), (100,0xe2030015c09c03080b8042010), (134,0x197838811e060027410007f03c8184040010)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4b81bb8012e05ca004b85148012e1532004b80708012e0076004b845c8012e0e2e004b8034824da002f0c71000bc00fc002f003d000bc10fc002f0443000bc000c002f0281000bc1e9c002f095f000bc02ec002f01a5000bc2384002f01a9000bc067c002f07f1000bc098c002f0989000bc25ec002f08fd000bc244c002f0441000bc10f4002f05ab000bc10c4002f0435000bc014c002f07cf000bc012c002f0449000bc0cc4002f0345000bc0c4c002f0375000bc0bec002f05d7000bc28a4002f068f000bc0114002f0055000bc02c4002f0107000bc05bc002f087f000bc2e04002f0cb5000bc0db4002f023f000bc085c002f0193000bc005c00bf0149002fc059c00bf059d002fc108400bf007703df4005e00aa001784898005e0882001780228005e10fe001780b78005e0146001784a08005e08860017821e8005e084a001782608005e015a001782ce8005e1752001782468005e002e005f82c48017e0dea005f81428017e051a05048025c31c40097003f0025c00f40097043f0025c110c009700030025c0a04009707a70025c257c009700bb0025c0694009701a90025c23f40097097b0025c2624009702630025c1fc40097019f0025c014c009707cf0025c23840097025b0025c09fc009704410025c10f4009705b90025c10bc0097042b0025c012c00bf005f0042c0344010b0a430042c1a3c1429005f86388017e0886005f81fa8017e0882005f821e8017e0b56005f82188017e086e005f822a8017e0866005f822d8017e0c72005f86758017e0d1e005f80a98017e02de005f850b8017e1436005f84b78017e08ea0ce88025c31c4009700030025c0a040097003d0025c23f40097097b0025c26240097043f0025c110c009707a70025c257c009700bb0025c098c0097003f0025c1fc40097019f0025c0694009701a90025c014c0097043d0025c050c009707cf0025c23840097029b0025c16e40097042f0025c10ac009707830025c1df4009702ff0025c0c040097030b0025c1af4009704290025c1f7c009707770025c10b40097045b0025c10cc009704370025c331c0097004b002fc2cc400bf0a33002fc2c4c00bf0179002fc1c1400bf05b7002fc036400bf04a1002fc086400bf00bf002fc337400bf05b3002fc08bc00bf023f002fc064c00bf0c55002fc07e400bf094d002fc313c00bf020502874014e18e2005384708014e04b6005382208014e087e0053821e8014e0b56005382188014e086a005381c48014e08760053818b8014e05fa0053819a8014e0692005381bb8014e076a005382eb8014e1452005380228014e0ece0053802a8014e00a6005f80518017e020e005f80a98017e0926005f854e8017e1702005f865c8017e05ca005f81b78017e002e005f81ea8017e0932005f867f8017e00be008583b48021611060085807381672007f0c71001fc00f4007f0989001fc257c007f097b001fc000c007f0281001fc23f4007f0443001fc0fd4007f000f001fc1104007f043d001fc16e4007f042f001fc10ac007f02c3001fc1b0c007f078b001fc0b1c007f02c1001fc0ac4007f02b3001fc10cc007f07df001fc050c007f0955001fc10dc007f04a9001fc00fc010b02730042c28dc010b00790042c1b04010b0cf70042c06ec010b081d0042c00bc010b09630042c0104010b04830042c1b44010b02bb0042c28ec010b028d0042c0984010b00f70042c02fc010b08910042c1554010b04af0042c056409f1003f8638800fe001e003f8361800fe0866003f821b800fe12f6003f8161800fe087a003f8163800fe0286003f8220800fe0166003f821f800fe0886003f8001800fe0502003f801e800fe0f4e003f84af800fe0176003f8131800fe07ea003f8068800fe198e003f8042800fe055a003f805c800fe055e003f807c800fe0b8a003f8425800fe0a76003f8057800fe007e011185b08044602fa0ab2805dc108c0177049f005dc074c017701db04a6402e618e200b98361802e6086600b9821b802e6088600b98138802e6037600b9840e802e6005e00b9867b802e6057600b98070802e6018600b9807b802e60aae00b983b4802e6017e00b98146802e608da02b88042c31c4010b000f0042c1b0c010b04330042c10dc010b09890042c0acc010b0b250042c0b1c010b0085005cc0abc0173072906564021618e200858007802160d860085821980216086e0085822080216087a00858163802160166008582dc80216085e008584c4802160006008581408021611fa008583c5802160fbe0085815880216164a008581618021612be0085814d80216087e0085821580216103a008580178021605760085807b8021600960085859880216146600858382802160d7e008580d880212009700f70025c10f4009701430025c1104009700b30025c0ed4009709410025c244c009704430025c05f4009701590025c055c00970c9b0025c2df4009707c70025c286c009700d90025c02bc009700bb0025c2824009700b90025c21fc009703bd0025c1e44009705cb0025c118c009704870025c2ea40097004b0088c163409190085863880216087e008581f6802160d860085821980216086e0085816180216087a00858163802160286008582208021601660085814d802161466008585898021602f20085815b8021601b20085830480216050e008581458021619ba00858149813e2007b000f001ec000c007b003d0042c19b4010b097b0023400f618e2003d8007800f60006003d801e80216008e0085804280446146e011180758044612d20111818780446137203048075c31c401d700c90075c26e401d706570075c0bdc01d704370075c10cc14ad0085863880216008e0085821e80216010a00eb8137803ae11f200eb84b4803ae01ca00eb84dc803ae06ae00eb81ac803ae136600eb8182803ae01c20bba8072c31c401cb05ab0072c10c401cb04350072c11dc01cb06010072c0e0401cb06570072c1b1c01cb02df0072c0c3c01cb04370072c2e8c01cb04330072c054c0219) (ReplayFast.packedGroup 3 0xcf08029c31c400a7003f0029c00f400a7043f0029c110c00a700030029c0a0400a707a70029c257c00a700bb0029c069400a701a90029c23f400a7097b0029c098c00a707f10029c096c00a700170029c23e400a7004b0029c1f3c00a701910029c067c00a7000f0029c33dc00a707830029c0c0400a7030b0029c038400a70a730029c10a400a703070029c10b400a702190029c116c00a70cdd0029c10cc00a7022f0029c10dc00a7094d0029c030c00a700270029c076c00a7023b0029c1da400a700bf0029c1f0c00a7028d0029c16cc00a702050029c07e40e99004b86388012e11c2004b82208012e087a004b82d58012e0862004b821a8012e071a004b81c48012e0876004b818b8012e066a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3b812d800ee002e003b847c800ee0096003b83e7800ee04de003b8470800ee001e003b8220800ee087a003b8029800ee00d2003b8219800ee086e003b8324800ee01a2003b8521800ee0a76003b801d828d200d30c710034c09bc00d30a470034c043400d3015305d14017e18e2005f847e8017e04fe005f82dc8017e13c2005f805e8017e02a6) (ReplayFast.packedGroup 1 0x3b8638800ee007e003b801e800ee087e003b8221800ee0006003b8140800ee0f4e003b84af800ee0176003b80d2800ee0352003b847e800ee12f6003b8131800ee0fe2))))
def a19 : List (Nat × Nat) := [(11,0x7101fc0fd07883901c00c004e02000c2020), (29,0x7101fc0fd07883901c00c004001e40c2020), (30,0x1c407f03f41c80e006002b8100061), (31,0x3880fe07e83c41c80e00600240100061), (37,0xe203f81f00e0067030015009e04c02000fc061018808001c004), (47,0x3880c005802bc13c09d04c02000fe07903080a0040010), (52,0x19783880c004e82000fe079030808003e010), (93,0x77039017c0bb05b82c015e08e), (114,0x1c407f03e01e00c004f02741300800380184040010), (117,0x1c4078030015c09c03080c4042010)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xad8056802c60ec200b182f1802c607ca00b181f4802c60a2200b1826b802c60faa00b183fd802c603d200b18141802c6105600b181118277a015b0c710056c10fc015b03eb0056c10f4015b0a370056c01e4015b0cf70056c0ecc015b06c30056c10cc015b04370056c110c015b05b90056c10bc015b042b0056c1b04015b01bb0056c1e4c015b04410056c0574015b00b30056c09cc015b09410056c244c015b0a410056c28ec015b01290056c03b4015b06370056c05fc015b01610056c130c015b07650056c27ec015b028f0056c18ec015b04130056c09d4015b01e7026b402160ec2008582f58256200ab043d002ac0ecc00ab0441002ac18b400ab0873002ac05f400ab069b025e400fe18e2003f800b800fe001e003f8001800fe0b56003f8218800fe086a003f8424800fe0bae003f845e800fe145e003f8254800fe0cda003f821b800fe1462003f8219800fe08b6003f8216800fe0b52003f8214800fe108e003f801f801560f02005584bc80156148e005580348015607160055868080156029e005580a98015602b20d02801fc31c4007f0017001fc2124007f05d7001fc12a4007f0437001fc10cc007f045b001fc10b4007f0429001fc19b4007f0a31001fc146c007f000f001fc000c007f0281001fc16ac007f0431001fc00fc00ab0cc5002ac1e0c00ab00550042c255c010b02150042c0214015b0cdd0056c1394015b05af0056c023c015b05b10056c2d34015b023d0056c113c015b094d0056c323c015b022f02254015618e200558220801561092005582eb8015609520055821b8015608660055822d80156085a00558214801560f060055802280156108e005582d58015608620055821a8015608aa00558085801561526005581c58015600aa00ad80a9802b602be00ad836682f0a010b0c710042c2124010b05d70042c12a4010b04370042c10cc010b045b0042c10b4010b04290042c19b4010b051b0042c000c010b02810042c16ac010b04310042c255c010b02150042c160c010b09610042c112c010b0c8f0227400fe18e2003f8424800fe0bae003f8254800fe086e003f8219800fe08b6003f8216800fe0cda003f8518800fe1452003f8140800fe0b56003f8218800fe086a003f8070800fe007e008582d780216011e00858539802161256008582d8802160896008585a6802160432008582278021601de008583b48021608aa008584ab8021611a60085827280216047a094c801fc31c4007f039d001fc2124007f05d7001fc12a4007f0437001fc10cc007f045b001fc10b4007f066d001fc28c4007f0913001fc10f4007f05ab001fc10c4007f0435001fc11dc007f0601001fc09e4007f0835001fc2b04007f0a1d001fc00fc010b04550042c0214015b06c90056c050c015b0ca50056c04c4015b0ce70056c32f4015b017d05984021601c2008581ce80216087a008581da802160ee2008581dd8021613920085841c81da2007f0957001fc08541919001780078005e0006001781408005e007a0017813f8005e11fa0017800b800fe0076003f849c800fe007e0085851b8021600be008584b48021613260052802fc31c400bf030f002fc27440601005386388014e0502005382dc8014e14c2005384058014e0866005384f08014e086e005384e88195a007f0281001fc23f4007f003b001fc19b4007f0077001fc00fc00a70053002fc23e400bf0969002fc017c010b09d10072401de18e2007781c0801de13a203308029c31c400a704410029c10f400a702810029c23f400a7003f0029c02cc00a7003b0029c25ac00a704430029c0fd400a705ab0029c10c400a704350029c0ed400a7004b0029c264c00a707cf0029c014c00ef09d1003bc1ed400ef08df003bc214c00ef0cbb003bc0bdc00ef0373003bc0d0400ef030f003bc124c00ef0045003bc160400ef0c0d003bc041c00ef0153003bc05bc15dd005386388014e08820053821e8014e01660053847e8014e16ca005381968014e05d2005381808014e0f0e005381948014e103e005380228014e02da005380b78014e0b020c0c8025c31c40097003f0025c10f4009701430025c1104009700b30025c012c00a709d10029c0bdc00a70057016f4012e18e2004b81968012e05a2004b81948012e01c20680801fc31c4007f0385001fc27440669003b8638800ee057e003b84e880ac2002f0c71000bc000c002f0281000bc00f4002f08fd000bc1e9c002f0443000bc0fd4002f000f000bc1104002f043f000bc10f4002f05b9000bc10bc002f097b000bc257c002f0989000bc02ec002f003f000bc1fc4002f019f000bc0694002f01a9000bc2384002f0017001dc09cc00770a37001dc29ac00770783001dc0c5c00770301001dc0c2c00770143001dc10a4007707df001dc1f3c0077042d001dc116c00770433001dc10dc0077003b0025c0644009703d90025c027c00970cf70025c147c009705210025c1f4c009703090025c01040097026d0025c0a34009702290025c02fc009708b30025c253c009705550025c0564155d003b8638800ee146e003b8188800ee12aa003b821e800ee14d6003b80a1800ee1312003b8181800ee14da003b8139800ee0882003b821f800ee0b72003b8217800ee0856003b85ba800ee0f8a003b81f6800ee07aa003b8532800ee1682003b8271800ee0612003b8145800ee004a003b805f800ee1122003b83f4800ee095e003b80ac813e2002f0c71000bc00f4002f003f000bc10fc002f0443000bc000c002f0281000bc1e9c002f095f000bc02ec002f07f1000bc096c002f01a9000bc0694002f019f000bc098c002f097b000bc23f4002f04b5000bc1104002f043d000bc005c007708f9001dc06440077004b001dc1f3c0077003b0029c112400a703130029c0dd400a702e30029c28a400a70a430029c041c00a705670029c0d9400a702190029c205400a70cdd0029c13a400a7022f0029c253400a701db0029c08ec00a707c30029c307c00a704030029c071c00a704690029c07e40e99) (ReplayFast.packedGroup 3 0xff0058c03f40f6500ad8254802b60bae00ad8224802b602fe00ad80b28338a00ab0c71002ac28dc00ab0273002ac0a0400ab0441002ac10f400ab05b9002ac10bc00ab042b002ac0b1c00ab02b5002ac28bc00ab02c5002ac01e400ab06c1002ac02cc00ab015d002ac33dc00ab0041002ac0154015b02b10056c023c015b02b30056c0034015b00a70056c0b0c015b0b8d015d4015618e2005583618015608660055821b8015609520055851b8015600f20055867b8015600820055821f801560b720055821780156085600558360801560f2600558584801560886005581f9801560582005584aa801560f160055813980156087a0055813c8015607d6005584d78015600aa00ad8224802b6046e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8e10020c0c4c00830a6d0020c0c54008303170020c01040173062d005cc0eec017305d7005cc0574017307b3005cc0594017300fd0414402c618e200b18064802c6015a00b1821b802c6086600b1852b818e2015b08470056c1104015b043d0056c12a4015b05d70056c10ec015b04390056c1124015b015d0056c0eec015b00ad0058c20a40163) (ReplayFast.packedGroup 1 0x1fc31c4007f0017001fc003c007f0003001fc1104007f043d001fc00fc00830a370020c01540083066d0020c02c4008309690020c33dc0083))))
def a20 : List (Nat × Nat) := [(11,0xe203f81fa0e40700300100061), (29,0x7101e00c00540240062010), (31,0x1c407f03c41c80e006002b8100061), (37,0x3880fe07e83c019c0c0054027013008003c8184062020), (41,0x1c4078030013809803080c405c021), (42,0xe203f81f80f106002b812008003080c4042010), (47,0x7101e00c0054027806201e), (59,0x7101f00f006002a00f0031), (66,0x33c19a0be05d828013e09d), (86,0x6b10e203f81f80f8040018405e021)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc00801fc31c4007f0281001fc26e4007f09d1001fc0d44007f08fd01954001618e2000582d58001608620005821a8001600760005831580016086e000582198001608b6000582168001608520005851080016001e0005815e800160cda0005823b8001608b20005825d8001614a20005822080016087a000581bf800160166000580018001605020005822180016087e00058002800fe04fe003f83d3800fe12be003f849c800fe190e003f8675800fe0176003f81b8800fe0f9e003f8186800fe0fe2003f812d800fe181a003f80a9800fe02de003f850b82aa2000b0c710002c16ac000b04310002c10d4000b04770002c00ec000b04590002c175c000b08490002c18ac000b04370002c10cc000b045b0002c10b4000b04290002c0dfc000b043d0002c003c000b02bd0002c19b4000b04bb0002c2944000b01430002c000c000b02810002c1104000b03510002c0014007f026f001fc0314007f096d001fc291c007f0631001fc22b4007f0921001fc0dc4007f086f001fc255c007f0215001fc3374007f0293001fc13e4007f014f001fc054c007f017d001fc1d3c007f059f02f24001618e20005801d8001606a2000582d58001608620005821a8001608ee0005822c800160bae00058424800160c560005821b8001608660005822d80016085a0005800780016057a000583368001606fe00058001800160502000582208001605ea00058002800fe061a003f8022800fe110e003f81b8800fe12ae003f810a800fe19ba003f801f8011e0656004780478011e012a033e801fc31c4007f0293001fc0af4007f0215001fc255c007f030d001fc0bd4007f043d001fc19b4007f05ab001fc10c4007f0435001fc11dc007f0459001fc12ec007f0a51001fc050c007f03b5001fc18ac007f0437001fc10cc007f0279001fc20d4007f0bab001fc08c4007f0239001fc2874007f094d001fc0d84007f0921001fc034c007f0369001fc00fc008f04f90023c2a6c008f00d702f2400fe0882003f80a8800fe02a6003f83ed800fe0e02003f81d081792000b0c710002c00ec000b02f50002c0d44000b05ab0002c10c4000b04350002c11dc000b04590002c175c000b08490002c18ac000b04370002c10cc000b045b0002c10b4000b04290002c2884000b037f0002c10f4000b000f0002c0af4000b066d0002c12ec000b0a510002c050c000b00030002c0a04000b09130002c110c000b04410002c10fc000b0cc50002c0e74000b0005001fc0cac007f008f001fc29cc007f033f001fc0d84007f0241001fc0864007f0b4f001fc29c4007f0369001fc06dc007f01a1001fc060c007f04f3001fc0984007f003f0023c0dc4008f00470029c166400a7016d0029c010400a707b70029c14b400a703b904374011e18e2004783c98011e0cda004782218011e0882004782d58011e08620047821a8011e051e004783148011e09ea004781448011e03e20c828020c05b40083016b0020c05f4008306f30020c193c0e69003f84ab803ca000b0c710002c003c000b003b0002c18ac000b04370002c10cc000b045b0002c10b4000b04290002c3314000b039d0002c0d44000b05ab0002c10c4000b04350002c11dc000b04590002c175c000b08490002c2884000b037f0002c10f4000b02bd0002c19b4000b04bb0002c2944000b01430002c0ed4000b09410002c244c000b04410002c10fc000b02790002c0284000b0ac10002c0d84000b00e30002c289c000b003f0002c0dc4000b00050020c208c008306290020c0efc008308e30020c118c008301510020c053c008308430020c19741909000580718001602da000580b58001602fa0005832e800160e6a0005800281262007f0c71001fc003c007f003b001fc18ac007f0437001fc10cc007f045b001fc10b4007f0429001fc3314007f02bd001fc19b4007f05ab001fc10c4007f0435001fc11dc007f0459001fc12ec007f0a51001fc175c007f0849001fc0284007f0361001fc038c007f0835001fc1e4c007f037f001fc10f4007f0143001fc000c007f0281001fc12d4007f0443001fc1104007f0571001fc255c007f0215001fc069c007f0c75001fc0424007f0a1f001fc3374007f0951001fc0da4007f094d001fc0a4c007f020d001fc13e4007f0597001fc0544007f0c1f001fc09b40f6d003b8007800ee0006003b8140800ee002e003b801f800ee0082003b8424800ee146e003b8023800ee04fe003b847e800ee00760053802f8014e12d2005384c98014a008f0c710023c28dc008f00470058c03ac016309690058c0c14016309b901874010618e200418140801060bae0041846e801060952004184dc8010613a20041821b8010608660041822d80106085a004182d48010611fa05ae801fc31c4007f0017001fc003c007f0003001fc0a04007f0913001fc1104007f043d001fc00fc0083095f0020c2624008300410058c28dc016300b1005cc19b401730c87005cc24e4017308e1005cc0c4c01730315005cc0c5c0173030b005cc1f3c01730a89005cc280c017303bb005cc0574017300ff005cc05fc0ab900b18638802c6146e00b18139802c6088600b18220802c60b7200b18217802c6085600b18163802c6058a00b1803c802c60d8200b18159802c607e600b1867b802c6037600b184b1802c6103a00b18017802c6090600b1851d802c6057600b18146802c6017e00b1831b802c601ee00b180b081d9200830c710020c10fc008304430020c000c008302810020c00fc008307a70020c257c008300bb0020c09fc008300170020c003c008304410020c10f4008305ab0020c10c4008304350020c11dc008306010020c0e34008308490020c175c008308bd0020c28a4008304a90020c10dc008304330020c116c008306c30020c10b400830ceb0020c19b400830c870020c24e4008307f10020c10a400830a310020c2384008304550020c096c008307830020c2a6400830c0d0020c054c0083015f0020c05bc00830bc70020c1b2400830b310020c285c1635) (ReplayFast.packedGroup 3 0x5380128014e00a6005f80a88017e02fa005f84118017e0f8e005f83148017e015e005f80788156a00a70c710029c0dfc00a705ab0029c10c400a704350029c11dc00a704590029c12ec00a70a510029c050c00a703b50029c214400a709550029c13e400a70c790029c046400a701130029c0eb400a7089102404011e18e2004782d58011e08620047821a8011e08ee0047822c8011e007e004783da8011e0636004783158011e086e004782198011e08b6004782168011e0852004783bc8011e084e0047815e8011e0cda004781658011e0502004782b88011e12ae0047810a8011e034e004785428011e19ba004782758011e07fa0047863a8011e0656004780478011e067e004784068011e099a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x53822c8014e007e005383da8014e000a005381398014e008e005381b88014e0c560053821b8014e08660053822d8014e085a005382148014e198a005381ce8014e057a005383368014e0976005385288014e08820053821e8014e06fe005380598014e1226005382218014e0656005385608014e0142005384048014e06c2005381b48014e01c6) (ReplayFast.packedGroup 0 0x5386388014e0076005380018014e001e005382d58014e08620053821a8014e08ee))))
def a21 : List (Nat × Nat) := [(2,0xe203f81e20e40700300100020), (29,0x7101fc0e40700300100061), (31,0x3880e006001c40c0031), (32,0x5540bf82dc10007902c0134076037014808003a019), (35,0x1c407f03f41c80e0067830014009f03000c405e010), (41,0x7101fc0fd072038018009f04000bc05001d)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5b80808186200b30c71002cc0a0400b305ab002cc111400b309f5002cc0a9c00b304a9002cc2bac00b30437002cc183400b30101002cc2fb400b30433002cc186400b30689002cc116c00b30787002cc10b400b301e102d84011e18e2004780028011e0b56004782228011e13ea004782238011e12ae004781548011e08760047818f8011e0bae004785148011e09520047821b8011e0e8a004783ad8011e0866004784a88011e094e004783fe8011e08b6004782168011e0852004783bc8011e00a600478023801661686005985e88016605020059862181e1200a70c710029c111c00a7075b0029c1ff400a707450029c254400a702a90029c09cc00a700590029c016c00a707810029c128400a703f90029c0f4c00a70b9f0029c2c8c00a70b730029c256c00a7022b0029c07fc00a705210029c08240421004786388011e07120047821d8011e0bae004782548011e086e004782198011e08b6004782168011e0852004780028011e088a004782d58011e08620047821a8011e0eaa004784368011e088e004783a28011e12a2004781ac8011e0ebe004785518011e0eb6004785148011e13ea004785828011e0202004780878011e0066004783c08011e008e005381408014e1082005380488014e163205b08023c1d6c008f075d0023c0a9c008f05f30023c1874008f02610583400ce18e2003381c4800ce0876003382eb800ce000a003382d5800ce088a00338254800ce160a003380ac800ce021e00338080800ce020a0033821b800ce08660033822d800ce085a00338218800ce086a003383aa800ce10da003383ad800ce055200338223800ce0e8a00338253800ce06b2003383af800ce15460033858f800ce117a003381c7800ce1452003384fa800ce12ae00338012800ce050200338420800ce0122003384c3800ce155a00338118800ce0472003382d8800ce048e00338149800ce129a00338229800ce0896003381fb800ce07ba0033857c800ce0fae0033806e800ce06b600338130800ce09f2003383df800ce028a08e68012c1d6c004b075d0012c0a9c004b061d0012c21340c1900058638800160b560005821880016086a0005823b80016087a0005821f800160882000582218001600060005814080016001e0005801d8001608b2000583158001606fe0005815e800160976000582eb80016086e00058059800160cda00058528800160866000580a18001608b6000582168001608520005801f800160f6a000580028009604e6002580198009604fe002583d38009612be0025849c80096190e0025852c8009619d60025805d8009606e2002583e780096061a00258131800960fe2002580128011e11f2004780c88011e07b2004784748011e008a004781f98147a008b07a70022c110c008b04410022c09b4008b01f10022c14f4008b04f10022c028c008b0277053e4009618e2002581d280096061a00258139800960c560025821b8009608660025822d80096085a00258214800960b560025821880096086a002584288009612aa0025823b8009608b20025817a8009614ba002580228009607da002585a08009607aa002580c48009606d2002582718009609fa002580128011e1122004781458011e04d2004782578011e0a7a004780a9813e200670c710019c16ac006704310019c10d4006704770019c00ec006704590019c000c0067003f0019c1ed40067062b0019c10dc006704330019c116c0067042d0019c10a40067037f0019c10f40067000f0019c0af40067066d0019c12ec00670a510019c050c006703b50019c1104006700b30019c0a04006709130019c0d44006700330023c0df4008f051b0023c0574008f03bb0023c011c00a703710029c122c00a70a890029c1aa400a701310029c0da400a70053002fc1f3c00bf08a7002fc085c00bf071d002fc0a4c00bf029702734014e18e2005382d58014e08620053821a8014e04e2005386628014e12f200538074821ba008f043d0023c0ed4008f066d0023c255c008f02150023c1394008f0cdd0023c0a5c008f02930531400ce18e20033801d800ce06a2003382d5800ce08620033821a800ce08ee0033822c800ce00060033801f800ce0f6a00338002800ce04e600338315800ce086e00338219800ce08b600338216800ce085200338510800ce06fe0033821e800ce001e0033815e800ce0cda0033825d800ce14a2003380a1800ce076a00338220800ce016600338428800ce12aa00338165800ce122600338023800ce04de003384b4800ce018a003384b6800ce013e00338523800ce067e00338318800ce06d200338047800ce0656003385a2800ce06e2003383e7800ce0066005386448014e0262005382cc8014e0a72005380b78014e02e2005380be8014e16be005380318014e00ca0053843e8014e19ea005382408014e0d16005384228152a008f0c710023c00ec008f03510023c16ac008f04310023c10d4008f04770023c1164008f00030023c00fc008f07b50023c0014008f02730023c18ac008f04370023c10cc008f045b0023c10b4008f04290023c0dfc008f043d0023c003c008f02bd0023c19b4008f04bb0023c2944008f01430023c1104008f00b30023c110c008f043f0023c0bd4008f00470029c0c3400a70a5d0029c011400a70053002fc0dc400bf07cf002fc00cc00bf0131002fc166400bf016f002fc05cc00bf053d002fc025c00bf0539002fc09ec00bf0631002fc21ac00bf0865002fc200400bf03e505374014e18e2005381408014e042a0053855d8014e0656005380478014e067e005381208014e16ee005380d1829c2008f0c710023c00ec008f02f50023c16ac008f04310023c10d4008f04770023c1164008f00030023c00fc008f07b50023c0014008f02730023c003c008f02bd0023c19b4008f02810023c110c008f04410023c10fc008f07930023c011c00a70053002fc023c00bf033f002fc090400bf0a71002fc0f0400bf01b7002fc068400bf087b002fc137400bf09f9002fc07c41905) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7810032c26ec00cb005b0032c116c00cb042d0032c018c00cb05af0032c078400cb05b10032c2fb400cb082105534018e1376006384fa8018e054e0063802f8018e154a006384d88018e02020ae8802fc2a9c00bf060d002fc04040d11005b81548016e054e005b82188016e086a005b82198016e0f3a005b83a18016e086e005b85558016e1362) (ReplayFast.packedGroup 1 0x23e016a008f857b8168a00cb0c710032c0a0400cb05ab0032c111400cb09f50032c0a9c00cb))))
def a22 : List (Nat × Nat) := [(2,0x3880fe0720380180080), (18,0x1ac0cba5540e2853822006e02f014009e030017808003a011), (25,0x3f81fa0f807883901c00c0057024010007e030808003a011), (34,0x76b0e203f81f00ee05802bc13605e01f007c02c00e), (35,0xfe07e83c41c80e006002b813e09004001f80c2011), (41,0x6b032e9740b4c1c507e83b81c80d004f8184042011), (44,0x7022e807141e20e006002c410004c010007402200e), (45,0xcbe65d2e807141fc08003c818409e04c018008003a011), (47,0xd6065d0e282000f206102f013c098030014808002200e), (49,0x32e974038a0f807002000f206102f013c060029010007402200e), (50,0x2e807141fc0f807883801800b104e02000f206102f008002200e), (71,0x63507e83c41c80e006a033c1800b704f827012008403f810007e02f)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1677 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1677 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1677 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1677 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1677 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1677 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1677 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1677 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1677 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1677 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1677 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1677 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1677 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1677 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1677 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1677 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1677 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1677 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1677 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1677 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1677 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1677 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1677 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1677 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1677 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1677 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1677 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1677 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1677 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1677 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1677 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1677 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1677 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1677 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1677 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1677 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1677 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1677 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1677 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1677 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1677 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1677 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1677 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1677 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1677 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1677 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1677 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1677 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1677 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1677 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1677 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1677 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1677 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1677 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1677 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1677 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1677 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1677 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1677 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1677 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1677 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1677 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1677 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1677 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1677 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1677 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1677 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1677 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1677 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1677 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1677 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1677 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1677 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1677 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1677 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1677 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1677 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1677 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1677 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1677 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1677 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1677 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1677 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1677 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1677 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1677 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1677 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1677 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1677 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1677 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1677 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1677 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1677 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1677 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1677 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1677 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1677 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1677 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1677 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1677 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1677 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1677 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1677 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1677 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1677 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1677 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1677 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1677 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1677 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1677 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1677 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1677 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1677 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1677 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1677 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1677 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1677 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1677 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1677 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1677 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1677 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1677 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1677 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1677 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1677 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1677 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1677 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1677 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1677 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1677 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1677 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1677 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1677 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1677 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1677 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1677 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1677 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<1677 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<1677 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<1677 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<1677 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<1677 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 64, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<1677 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg143 : ∀ i : Fin 64, outRef (9152+i.val)%2≠0 → outRef (9152+i.val)/2<1677 ∧ newAt (outRef (9152+i.val)/2)=(9152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg144 : ∀ i : Fin 64, outRef (9216+i.val)%2≠0 → outRef (9216+i.val)/2<1677 ∧ newAt (outRef (9216+i.val)/2)=(9216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg145 : ∀ i : Fin 64, outRef (9280+i.val)%2≠0 → outRef (9280+i.val)/2<1677 ∧ newAt (outRef (9280+i.val)/2)=(9280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg146 : ∀ i : Fin 64, outRef (9344+i.val)%2≠0 → outRef (9344+i.val)/2<1677 ∧ newAt (outRef (9344+i.val)/2)=(9344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg147 : ∀ i : Fin 64, outRef (9408+i.val)%2≠0 → outRef (9408+i.val)/2<1677 ∧ newAt (outRef (9408+i.val)/2)=(9408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg148 : ∀ i : Fin 64, outRef (9472+i.val)%2≠0 → outRef (9472+i.val)/2<1677 ∧ newAt (outRef (9472+i.val)/2)=(9472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg149 : ∀ i : Fin 64, outRef (9536+i.val)%2≠0 → outRef (9536+i.val)/2<1677 ∧ newAt (outRef (9536+i.val)/2)=(9536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg150 : ∀ i : Fin 64, outRef (9600+i.val)%2≠0 → outRef (9600+i.val)/2<1677 ∧ newAt (outRef (9600+i.val)/2)=(9600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg151 : ∀ i : Fin 64, outRef (9664+i.val)%2≠0 → outRef (9664+i.val)/2<1677 ∧ newAt (outRef (9664+i.val)/2)=(9664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg152 : ∀ i : Fin 64, outRef (9728+i.val)%2≠0 → outRef (9728+i.val)/2<1677 ∧ newAt (outRef (9728+i.val)/2)=(9728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg153 : ∀ i : Fin 20, outRef (9792+i.val)%2≠0 → outRef (9792+i.val)/2<1677 ∧ newAt (outRef (9792+i.val)/2)=(9792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<9812) : outRef i%2≠0 → outRef i/2<1677 ∧ newAt (outRef i/2)=i := by
  by_cases he0_77 : i<4928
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
      · by_cases he57_67 : i<4288
        · by_cases he57_62 : i<3968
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
        · by_cases he67_72 : i<4608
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
  · by_cases he77_115 : i<7360
    · by_cases he77_96 : i<6144
      · by_cases he77_86 : i<5504
        · by_cases he77_81 : i<5184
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
              · have h := routePg80 ⟨i-5120,by omega⟩
                rw [show 5120+(i-5120)=i by omega] at h
                exact h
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
      · by_cases he96_105 : i<6720
        · by_cases he96_100 : i<6400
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
              · have h := routePg99 ⟨i-6336,by omega⟩
                rw [show 6336+(i-6336)=i by omega] at h
                exact h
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
        · by_cases he105_110 : i<7040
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
    · by_cases he115_134 : i<8576
      · by_cases he115_124 : i<7936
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
      · by_cases he134_144 : i<9216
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
        · by_cases he144_149 : i<9536
          · by_cases he144_146 : i<9344
            · by_cases he144_145 : i<9280
              · have h := routePg144 ⟨i-9216,by omega⟩
                rw [show 9216+(i-9216)=i by omega] at h
                exact h
              · have h := routePg145 ⟨i-9280,by omega⟩
                rw [show 9280+(i-9280)=i by omega] at h
                exact h
            · by_cases he146_147 : i<9408
              · have h := routePg146 ⟨i-9344,by omega⟩
                rw [show 9344+(i-9344)=i by omega] at h
                exact h
              · by_cases he147_148 : i<9472
                · have h := routePg147 ⟨i-9408,by omega⟩
                  rw [show 9408+(i-9408)=i by omega] at h
                  exact h
                · have h := routePg148 ⟨i-9472,by omega⟩
                  rw [show 9472+(i-9472)=i by omega] at h
                  exact h
          · by_cases he149_151 : i<9664
            · by_cases he149_150 : i<9600
              · have h := routePg149 ⟨i-9536,by omega⟩
                rw [show 9536+(i-9536)=i by omega] at h
                exact h
              · have h := routePg150 ⟨i-9600,by omega⟩
                rw [show 9600+(i-9600)=i by omega] at h
                exact h
            · by_cases he151_152 : i<9728
              · have h := routePg151 ⟨i-9664,by omega⟩
                rw [show 9664+(i-9664)=i by omega] at h
                exact h
              · by_cases he152_153 : i<9792
                · have h := routePg152 ⟨i-9728,by omega⟩
                  rw [show 9728+(i-9728)=i by omega] at h
                  exact h
                · have h := routePg153 ⟨i-9792,by omega⟩
                  rw [show 9792+(i-9792)=i by omega] at h
                  exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<9812 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<9812 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<9812 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<9812 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<9812 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<9812 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<9812 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<9812 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<9812 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<9812 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<9812 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<9812 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<9812 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<9812 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<9812 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<9812 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<9812 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<9812 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<9812 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<9812 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<9812 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<9812 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<9812 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<9812 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<9812 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<9812 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 13, newAt (1664+i.val)<9812 → wantedMask (newAt (1664+i.val))=get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1677) : newAt i<9812 → wantedMask (newAt i)=get4 s23 i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
