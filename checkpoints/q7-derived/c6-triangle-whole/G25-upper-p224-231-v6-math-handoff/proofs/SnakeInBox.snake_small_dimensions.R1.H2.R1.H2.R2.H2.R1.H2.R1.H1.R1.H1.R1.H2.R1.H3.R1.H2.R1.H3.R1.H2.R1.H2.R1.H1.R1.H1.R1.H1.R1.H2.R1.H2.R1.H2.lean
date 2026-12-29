import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x1f3e2ec8b822d58b262b9421434f421c34e8b7a2d38b1e2b70b28f5307acf5107a86b68b4a2c68ada2c58ad433e0ce8b7d0ce43382de83378ad02c325c01de077496425889610768530070c1be0c4430e149051c146c3090fe01240fa41210c002ff0bf02fa0aec2c70af02b704701b0 else (if page < 2 then 0x412105c41510568b9a2d98afd63436b0dab55dd62432c0cc132bd52232b960e2ce0b282cc883a209482920a0822534082c20ac823534c8275452303145453a0d4d4e953a22e336211bc36611c4361d2f646e23098c062e28b5e2bb4234b858c022ed8b862ba24c093125189773d74972 else 0x638198859e167f5c656795c6971d5d6a32b8bfe2ea8b762d15d0232c8caa3138c363078bd22e98b722d04f793ec4fae3298c4a30c8c1a2f38ba22db8b3e2c15845610584d6d05cfd32a4ca53384cf23058bf22f28b9e2da8b3a2c047611d6475d1e947ad5895b6113d45355295b39049)) else (if page < 4 then 0x4d2934473f534b4d15c6b6e71f7d6e65f537ff9ac18009abf8001abe7ffd9cb7df99c96fc9c1d6f51c386f81b9473e9b2c77c5aad77e5aa96a9ddf377c9d867301cbe73edcf166bd9ae73d59ac73c9a3a68b1b9068c5b206e39b976e3db8c6c99b2f63b5b286c898ea6a0da8068cda35 else (if page < 5 then 0x811a04a87ce1f67cb22757ba9eef7ba6226899a224883de94885223f8839e92884a2647701dbf7729dce87b5dcd7225c8b7231c888795b87551554d5695b3987ea1f86931a4b692a1bb86ea1b586d19ce873e1ce65361bc86e1ec87b11ec67b39ddd4e793ac4fe13fe4fd53fc7381347 else 0x8d5e1b151997925e1975e5d717415cf56eb5b896db5b456b25a2963c58a562058515ea57154e4518928147d51524254f663c78e953720cc42e48b3c25fc90c213054110003570b481fb05d22aa8aa613284f213184ee26884fa26a8aa20e283920ea838e0e9894e0eb8a5a077810203c))) else (if page < 9 then (if page < 7 then 0x741a24e8755ccf88fa033798a02d76a20bb7681cad7341f5d731dccb7329f58829df5564e1911731990f730990e72fd99b666998b66098ec663173a5cb5091526d6c35b0497e57f95fc32a93b83290b0d40e890b3c749013c692924a401633c44eb13aacea905248fa0c0412306d6360 else (if page < 8 then 0x3969a728736278003c01859cd5cf556d6b85a85617577d5105b4c051533174e5d661144ed20b84bb97835dde35e8d763568d563548d4a34e8d3234900a9b7665e21e438e144651392495346242891228c8a2e2a77e162957e122938a461cc8a2a2878a1a2888a15e0a899de0887edd08 else 0x8551d158775d1467ac28c784de146d51b736dd1a206751f1a840d9f16eb216f85c9b5a6d41b5165e9f906ef9b027ced7b189ac08709b03954cb01c94d351e2023214082b94015e54b5f5a44fe06c9df6c6dd5c0400901896c01c2341c1d88478d22e2514ebc47c6358476c15e2d70b56)) else (if page < 11 then (if page < 10 then 0xd28329689db5309450bf51484db391c2823b6c2834d8d36e081c20a11984641241248492c463134436409588a909408cc0e3821170b202f83e213d83f213580ea1366d55adc8139e9e8141f1c88c025a6e8e17a6b6a17b85f217e814a1536e91d096369bb9687e10985ba273854a173 else 0xa0018e8d7c24f01cc0890e2d68f221d5c60dbced3228636218b957055b0210249df172cd9ba54380fd859c92ea46816150cc0b4c57295f10e4e20830e0f3109893e823282864fa4b772348d9b77b9a994db5b1184adbc882b20b465c18a18449a60844583988e5b9156a53c22298ca6) else (if page < 12 then 0xcbc62f1eacb4b6acded14b74db53caccbb5c1d6ff21504d813688e414182662b6ceed0c8cfe60d748db12e81fe236903f0504220486dda380e1c8f4795ce640301533ce04e824d9f710a956be085cfe12344f60667908e0a886dd0ed5f3980d9f8d36e5d8b817d4b75605b5e10796bd else 0x38b4da732c44598768f3e5acd56820d821f05dd3a065515640ea15ed88540e92a816b023da2466bfcaca02443cd40c8f685a691e156020fa2ac02880d9c9332b60c4931290041a382770eccedc103812c08a471219347c188181fd24e8c6209ac2651e6c7c33d347c26bb43aa188524a)))) else (if page < 20 then (if page < 16 then (if page < 14 then 0x677d3a808604de0889ce513990590954f2d7fd44d424a563f1afdde26d98ed97fc83c21d64eda71017155a30da30632146032e06c4b4046d8a3824b09a9b570c0c8527b7e1792f7d584839820e2b24a343500c1c214cea73cedf471e448c38419ed9516903108a1f0e71e9e6777ac1e7 else (if page < 15 then 0xc503ca09a424735c5c6c2c388ce295cb4019adb185f707c5248c73d198814b0c69cdb812cb357cf9b0349f01cf7295e934518a7a7cfc31940713275d5e04c5be5ebc8a11e8c1234e63473c16640889266c1022173517b376a9a5368a80455ff99605ffd9615ff086d60057fb5e5dcd9 else 0x50a5c267fcdd4472dddd109ed3e546be1152bf102b6d4927371be2566701b5c20d497957c835f2c78e8b5185e615c48e88881585272e0ae3135dcef002d753609527e0ca1b1009757ac8d6564607c96b601b40d503b02a811e841511ac417109465f40983680a4cc4b35346291980305)) else (if page < 18 then (if page < 17 then 0x83b17dd853585b74b1d7b7589d5d620a04715b18a36c5d68e8841c6d6bd9b1678eddcf008223781e18c97bb222177ed72b8889eed88b224981d1ee788d62832dc41c88395cdd4a5e365808602042a601f81099346ffe1558079bfb29f8b230fa9f683b9988b35dc73b1cbe0d15029bae else 0x2dc9ab725397c1516020c5a3422a850c8c56ba479510600a94d7c52236f44a031b445a07f1e1f85f502082882942c3cf300ee4ed240e588e65198670d95b8866448e379e0db00ba8b9160d5f72635cbb12ce837e0cd81d0014cdc601b108a04083c46fa807a36f008e39d983d84662ab) else (if page < 19 then 0x66e5e427605d7f7b718f26db9c3601200462600ad281159636670e686c69cbc68a13ff71b822b7354e8e3a4613f7600e938334c913fddd9c766deeb62403e600ac2df0e20a4907b61ef2aedd7a359d202266ce8d0b4e1f0652828981220c883861ee7a5443d12fa1b659bd89d5c997c6 else 0x213522f39546434fec0397b2e01d13661668180c5d7de98a40b783a9002984605e82dd0d659f222ad8365fd941961b5a3000a1c1368bd82203f5d13543cebb01380da36c57332da9c415db8cc2700d35712b5c0560c9c4840280c182e6118624cb260434b477b6c48412a0dae476a0c3))) else (if page < 23 then (if page < 21 then 0x192900d1a34fe9195dc49699828772804e21a593d38315ed475e522675d20cc399c617187d05f831e0c962554502af86c93649f4b37a9f6b36546c62b346103235c3b6fe9bc366f21b304ddddc3ac01395e11d6f89f5bd58cbca4d38a044565f9da201a984a60f078674ddb610df472d else (if page < 22 then 0x798205a793597d631204f59d9d0c6049e7112d95db816df8378e4d4f357484726e9e6878100b9819a14578cc803311c06309f460e4b657cb7b1404f1998a7061d865629f0af932200400bb16811c8c0a01924376095c6c313f84191af47875c080b2566d9db5f31bfe2a11ecd0791342 else 0x4af575417f0e8c1ce87082c1951c3084c3c29c85572c1c8080d6c7571c408051a942db08d50011c3070a0295899165ca6a2981e287b098b87b686ea20f883c80988021be075b1b6037c2ac8aa31d5479257608391b38c44063420264d5baf78a9b7e76ede4e6c160f7797dda67990842)) else (if page < 25 then (if page < 24 then 0x2a5c2341b2d82655098632125c0b648c70539dc5845a24753858568848111ce2e9d9e3034131d12558697724da2087817c62f58b01ace180154933416d8e535c2c90a305d70d18157765c3221e860a181860d55e4ec14c13b3164f59596fd597d76859916f75d1d65a289089c5bcd389 else 0x1fcdbb02abc9be61a03897fc58db71d1ac90d193007ac59470cd06e3212989f166df45019e03b6f41456201c8061319bec63ec78b1e2809373b0ba86069bb485fddc5320414d2905c10757820d04bc76e0bac23a35090192da10136e259961b1178b43e1f152c300d3668179101840a6) else (if page < 26 then 0x1e2078e6f380d82a5428b01ac0ea2a64dc931fd7875c7d5926f79f1e18c875639947933158a6112205323c347045644e344131c25359891147d084063f58e763f8dd31104d8b3a1a18480dd7c91b3d9de000581539c0e733a01e5e7975c2460e9e29796de3c4c098147afd34931cdb2e else 0x8da070e3a090371c3d7275c95724353003f4c657281a9c4535c8901d4078e505c8d71b393ce665c797881954370071555309c427f0f8443c41787a92098499729d7bb111c2e0416078f087471340b46a81aa442c40d9341371d63b36cc7be)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x8b0e2c308062c31b8e2c308fd30919806218b0e2c32cf62c301622c38b0e2c38618d4a8b0cc848b0d6e40ee80d62a543c005520116d806200eb8ada037ca45033c0d50328a425b14c261a843df133dadb1df1d3d3188c613255611205cff9012cc230dcd5126ddca5c6c696e56f6def2 else (if page < 2 then 0x8b0e2c38b0d6db8b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c310f62c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0cd288b0c0508b0e2c38b0e2c3 else 0x8b0e2c35b822c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c3390e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c3466a2c3)) else (if page < 4 then 0x8b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c31e0a2c38b0e2c38b0e2c38b0e2c38b0e2c35b8a2c38b0e2c38b0e2c38b0e2c38b0e2c38b0c8328b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0dbbf8b0e2c38b0e2c38b0e2c38b0e2c3 else (if page < 5 then 0x8b0e2c38b0c4878b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0dc8b828e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c378f62c38b0dbf28b0e2c38b0e2c38b0e2c3 else 0x8b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c3))) else (if page < 9 then (if page < 7 then 0x8b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c3 else (if page < 8 then 0x8b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c3 else 0x8b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c3)) else (if page < 11 then (if page < 10 then 0x8b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c3 else 0x8b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c3) else (if page < 12 then 0x8b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c3 else 0x8b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c3)))) else (if page < 20 then (if page < 16 then (if page < 14 then 0x8b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c3 else (if page < 15 then 0x8b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c3 else 0x8b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c3)) else (if page < 18 then (if page < 17 then 0x8b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c3 else 0x8b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c3) else (if page < 19 then 0x8b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c3 else 0x8b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c3))) else (if page < 23 then (if page < 21 then 0x8b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c3 else (if page < 22 then 0x8b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c3 else 0x8b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c3)) else (if page < 25 then (if page < 24 then 0x8b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c3 else 0x8b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c3) else (if page < 26 then 0x8b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c3 else 0x8b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c38b0e2c3)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then (0x7101880a40232f094cbc23f2f08ecbc2332f088ef01880bc057ac05e02b005eb01d80bc057d80bc05600b94847e5211d94846652111d20290138027380dc052027dc052027003e701780a404f780a404e0078403e01d008c7c23b1f08cc7c2231d08cc742236c07601b005f601f00d802ed80ec03a01bb601d00d802fb00e806c017d807c03a01bf807403600b8c8446100c805c0135c06e01f00bd700f805c00fb807c02e007ae03700c805eb807c032017dc03e01900bfc032017003cf017807c01f3c05e00f003de01f007801e780bc01e00bbc03e00f005cf017804401f3c03e011007de01f008803fe011007802e680b403a00db403a00d002cd00e804401bd008803400b3403a00d005da01d006802e6804401a00be804401a00bc4052011004c9014806401324052011004d20190088026900c802400b48064012007,0x9fb09cd09b709a1098b0975095f0931090308d508a80892087c08660850082207f407c70799076c073f0729071306fd06e706d106a306760648061a05ed05c00594057e0551052304f504c8049a046c043f041303e503b7038a035c032f030102d302a6027a024c021f01f101c50197016a013c011000e300b50087005a002d0000) else (if page < 2 then (0x710348124053e40e2069014f90348194053c40d2067014d8423f6108ed842230207f030817ff817c09e01fc205f027807ff81840be04f8103e81840bbf40ba04d00efd030817403b840ba04d00efd030817409b740b604d00ec081e40c2059f206102c806708164092019c205902b8067881840a2011e205102480478814409a011c2051026804688134092011e205102681278814409e011c205102780468813c092011e205102781268813c09a011e205102781369e12fa701b80bc050027812808c00ecf027811c01f3c09a04b005eb02781340976c09e04d025d2423ffc07e02f00fff01f80dc05ffc07e03b00fff01f80ec05ff80ec05e01ffe03f01d80dff01d80dc05f3b09bcec25f3b08fcec23b3b088dd81ec07602bbb01d80ac03737097cdc2533708fcdc2233603b00f8070037019009802d3605b00f8070037019009802d3605b01d807c03801b80c802d6e07701b805edc0ee037013db80dc04e017,0xb0f0ae10ab30a850a570a410a2b0a1509e609b8098a095c092d08ff08d108a308750847081807ea07bc078e07600732070406d606a8067a064c061e05f005c205940566055004ec04bd048f04610433041d03ef03c1039303650338030a02dd02c702b1029b0285026f0240021101fb01e501cf01b9015500f1008d005e002f0000) else (0x648244112085c904c822410f0207d0388186040fa079030c081f40f20718103f81c40c30207f03c81c6040fe07d038c081fc0fa079bf85c6fe12dbf847efe11dbf8466040fe07b03bdf42f37d0b8df42777d09bdf425f7d094df423f7d08edf4233fc0f605b01dff03d81ac077f40f606b01dde42e37909dde426f79097de42537908fde423b7908cde4223020790348167c81dc0d20598103c81dc0b30207903b81a6040fe07903bff03b815c06fe40ee05701bf903b819c06ffc0f207701bdc425f71096dc42537108fdc423b7108cdc4223fc0de04f017ef035813c05fc40de04f017f1037819c05fc40de06b017f103781ac09ffc0e206f035f1036813405bf40e206d016fd03881b409b0207903881a7c81a4092029,0x8bf089008610832080307d407a5077607470718070206ec06d606c006aa067b0665064f06390623060d05f705e105cb05b505870559052b051504ff04e904d304bd04a70491047b04650436040803d903aa037b034d031f02f102c302ad02970281026b0255023f022901fb01cd019f01710143011500e700b9008b005d002e0000))) else (if page < 4 then (0xf705b829c06f6e0a704b80defc16e0a704bfb82e416e037b905b825c06f620af0568247bc1620af047f782c415e0a7b1057829c11fda0b10568296c415e0ad055dd82bc15608beb05d82b4157760ad055822fac15e0ad055d782b415608bbb05782b4157ce0b7053821f9c16e0af053db82bc14e087e10508264123c20a104e82468413a099048f0828413e091a104f8264123be09f04d823efc14209f04bee827412a08da104f8274137b60bb04d822f6c17609f04ddd827c13608bbb04e826c117b609f04e826eec13e09d04df08364142099d9050826412bb209904b8256fc16e09f04bd0827c132097d704f825c10f6e09f04b821f5c16e09904bdb826412e087b704f826412fa20b104882268412208d044e882c412208fb1048823c113a20910478236c415e091047e782bc13e08fcf057824411f9e09f048823ec415a091046e682b413a08dad04e823410b9a0ad0488236b413a091046d6824411a085ad04e82341175a091046822e84132091044e48264122089,0xbc00b910b620b330b040ad50aa60a770a480a1909ea09bb098c095d092e08ff08d008a108720843081407e507b607870758072906fa06cb069c066d063e060f05e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (if page < 5 then (0x7e83b41ca0adfd07683ac15bf20e90728327e41d20e7064c041c20d9050c041fe0e106fff837c19e09fff070837c13fc20df067827ffc1c20df067ff83841be0dbe106f836c19ffa0dd06a8337f41c20dd04efe83841ba0cdfd07083741abc20dd06a8337f41ba0db04efe83741b60cdfd07083741b7f20d90648267841b20c904cf083641aa099f906c835c133f20d906b8327841b20d704cf08344192091e10688334123c20d106782474419e0c9048f0834419e0c9ee06f034019e0ca063023b781a00cf065031811c04eee06f034019e0ca047013bbc19e0cb027ee833418a08deb06d833c197b60cf066832fa41920c5044ec832418a089d10648314113d20d10648317641a20c9062f4832418e0c5d9064831c18b9e0c9063821f9c19e0c9063eb833c1920c7e5064831410bca0d506483175419a0c9062ff82fc15e09fbf05b82bc13f7e0bb057827efc1760b704ffd02f81780bb05902a81357c0bc05d82c815409a01d7d02f81780bb05902a8075f60bb04d80efec1760ab01ddd82ac13603bbd05d82ac077ec0be05c02dc1640a604b7b82dc12e037,0xcd30ca40c750c460c170be70bb70b880b590b2a0afb0acc0a9d0a6e0a3f0a1009e109b209830954092508f608c708980869083a080b07dc07ad077e074f072006ca0674061e05ef05c0059105620533050404d504a604770448041903ea03bb038c035d032e02ff02d002a10272024301ed01970141011200e300b40085002f0000) else (0x6c2357f14189c5022404103fe07ffb03dfc81e7dc0efea075ef037f681b7ac0d7d2069e5032f081877c0bfba05ddb02dec8167540aba2051c9024df80fec40635e02fad016d580ae9c04f4a025a1010cf807e7403b3601b9900ccb805e5402b220118f007c680362c0171200987003c28016020ff07e83e6020ff07d83dffc1f60db05dff83ec1d60bbfd07d836c177fa0fb07582eff41f60eb06dff83f41f60bbff07e83ec1b70107f83e41efee0e706b82dffc1ee0d705bff83dc1ce0b7f907b835c16ff20f707382dfe41ee0e706bff83e41ee0b7ff07c83dc1cffe0ef06782bff41da0cd056f6839419a0ad,0x76b0753073d0727071106fc06e706d206bd06a80693067e06690654063f062a0615060005eb05d605c105ac05970582056d05580543052e0519050404ef04da04c504b0049b04860471045c04470432041d040803f303de03ae037e034f032002f102c2029302640235020501d601a701780149011a00eb00bc008d005e002f0000)))) else (if page < 9 then (if page < 7 then (0x6c835c12fee0d906bec835c18fba0d504aed8357f417a0adbd0568276f41760adf905c8267e41720b7b905b8267d01780b80590290129ea095f5052d28256f412b72095b9052dd82dc167ca0ad052d6829410baa095042ea827412b3a095042ea826412b32095042ce826412b8e08f043d3823c10f8e089043c7822410f2a08d042c5821fe81e40ebdc0e7b40d602bee067023f7034819f781a40cfdc0ae017ee05f02bf702c815fe80f403bf407a03bf407601de4052019e406e029ea015ea0259402be8097d019f6037019d2025002da029012d60239c0472808fa015002f4032015ac01a00ba803400b6007e2c703,0x77f075d073b071906f706e206c0069e067c065a0638061605cd05b805a3058e05790564054f052d050b04e904c704a504830461043f041d03fb03d903b703950373035e033d0329030802e702c602a50284026302420221020001e001c001a0018c017801650152013f011f00ff00df00cc00b900a6008700680048002900180000) else (if page < 8 then (0xe0068030016009e04e024411c08c0107503681980cb04573035819c0c8063fe03ec1de0dfe405a02b015004401200500180096d011004801400600270237683800c1b68d5e0d606a01580a9ac0d0e0ce02774038a83a81cc06a03371637683900c9c08db20da02d6d835783500a9ac0d0e0cc02674038b83a80d55501140840050013441974190048ed20fc07c01f00f1dac1f0078e202eb8803ae202db88036ed60fe03f76b07e01f38a1bb7811b6f581a27571a1f44197f4319771a17e6fc1746d315feaa02181080060027702ec1600af053023b981ac0c8063821b8a0cd064d800c205e02e01600a0020bf01fc0f4076037017807d7e04001fc0f407602f00fae008003881b00d005001871409a049f50728357f41ea0d5fd07a8397e41ea0e5fd07c83d7bc1ce0a7f7077839fa41ce0a7f7074839fbc1d20e7f50728317d41da0e5f50748397b41d20e5eb072f38397ec1b609bfb06f836f741b609bdd06d832fdc1ae097,0xb380abb0a7f0a430a1409a5095b092908dd08ab085f082d07fb07c907970765072606f406b50690067a0664064e0638061305ee05d605be05a6058e0576055e0546052e051604d7048e0452042f03d80381032a02d302b0028e026c024a0228020601e401c201a0017e015c013a011800f600d400bf00aa00880066004400220000) else (0x4001fa0fa07a0370179f00d906b0350190098f807003641ac0d40647003641ac0d40640262e014009904b02501112803400c00520260047003741b40d40660273f01ba0da06a0330139bc0be04f826812c08ebe05802bc1540a60477702c015e0aa053023ba01b00c90630310111a00a004882381180888003841bc0d80680282000f907a03a01b00b8d805c028013209404470030014209e04e0242000ff07b03b81bc0be8003fc1f40f606f02fb7817c0a004f825811d7c0a004f826812c08ede050027c13409604763029812c08e044021fc01d20e60720320151e00e00688338198090ec05e02b41540a40467602f01600ad05502933015809c04682281090007e83e81d80dcaa801f008803c00918030815c06e02000c80223803b00f807403200cbc02000f2071033816006f1e01f00dc04001f00d004400fc505b80dfa01bb40e206f03200beaa00bc03e00f0024001fa0fa07a033418a0bce202cf8a0bb01de402a01300890430212740ba03d00f807602a00d74037681a80cc0649701b807c03701800bc054029ea06d032c15a091046f703a01ce0d706782dc14ddc0be05782a814c08e8003841bc0c904c8246aa002800c004aa8085005001af01600ad0550290119720b005682a813a0919781fc0dc06c035812807602afd06a82f01700b20520267ab1c0c0e206f03200bee008003881b80d004d0184d80de06701f00e006e03200b4b80dc03e01800bc047d58e2e0ea07301c40de02fdd86afe80717037813c05f7903a00f0070032014807400b0007f03d01d80dc03e01e00ec05401af406e01f00f007603001780a804c01a,0x129b1251120811bf1176112d10e3109a105110080fbf0f760f2d0ee40e9a0e500e070dbe0d740d2a0ce10c980c4f0c060bbd0b740b2b0ae20a990a5c0a1d09c6097c092508c1089e0852081307bc07a60783073a06e306a4064005f705a10558050e04dc04aa0461041803b4035e031202bb0257020d01b4019c015d00f9007c0000))) else (if page < 11 then (if page < 10 then (0x9701b807c03001780980171c02e00f004001d00a002fe41ce0d8068033c192088ff06782f813e09a04b023a3005801c006402c0140045b00f806d035019009802cbf02000fe07a03b01b807d2e03700f806002f013003ac008003081780b80580104a00d003801480980480089401a007003001480980492803400e00600290120022f007903b01d00d005801c5e010007903b01d00d003888014004001100700300111002800c002200e00600223c05e01f007c0340160074780bc02000f806802c00e8f017807c02000f806801d7003881b80d806802800c2e008003881b80d005001847807c02000f806802c00e9700f806002f015009801d1002800c004001100700323005801c00800320140044600b0038010006402c0148c00e004001900b00500111c02e00f004001d00d00523805c01e008003a0140064400a003001000440180088003841bc0cd04e8246000fd07a03ac1760adf907b03941b00c905c4001fa0fa07a03b01770007c83d81e80c905c4001fa0f407603701770007e83d01b80cd056c001fa0fa07a0370177c20be04f826812c08edc05e02741340940467f030017e0ba05b02bbf81800bf05d02d813de00ef075039819c0ae8003841bc0dc0680282000e106f03701b00d08c016004001900b0023801800a104e02601210107e03e01e00e00605e028013a09a04a0232020fe07c03c01c00c08083f81f80f00700302020fe07e03e01e00c0fe07803bc1d40e60574001fa0f40760370179c00c00508278130090e0060028413c09c04c62029012808c0440217c01800b105702a0121d00d006483181880888003e41ec0f407402e3fc1f40f6077037817d0007f83e81ec0ee06f7e83e81e80ec06e02f2000ff07d03d81dc0be,0x13f4139d134612f0129a124311ec1195113e10e7109010390fe20f8b0f340edd0e860e2f0dd80d810d2a0cd30c7c0c250bce0b770b200ac90a720a1b09c4097a093008e7089d0853080907bf0775072c06e3069a0651060805be0574052a04e10497044e040403ba0370032702dd0294024b020201b90170012600dd0093004a0000) else (0x9400e00600290118022aa013402200d00373e376c6007002000c804c011d58e0655409701b80c803e01800bc05200e002554027804401e0048003081780a004d01e008003a01400676a35781a80cc0649b02d807c03801b8098027abc1c006002d01580a96009e03001480800320140088033b51abc047c08d5e013ed47038f017809e03e010007c02c011e046af03f817c0a804fe046af030817c0a804f88013c06002000880300110007d030816c0a003e01d808003e016ff07083701b00d005070235781e40b405900cc001c20de06c034018009e04c0242fc02b00597e0150028db60e003063405b00db1a02b805db641c00da030016b8803001780a404001f00c802e3c06102b80f806e02000f806b811abc0b405602a70236183540b40568e00f004001d00d00640190007e83841bc0d806783363807d02a80ec04001f00ecb809e03e01800bc0540268c016006e02000f80640117c04001f40f206c03580ee3804d01e008003a01a00a4a006e03001680a404c008be02000fa07403881ac0777f03d01780b805b025006a3805c01d808003e01d00a5f80fe07d038813c07601ffa070836c19e0cd04d5d82c015a0a4048822ef008003c81cc0d0038e506682f015a0aa0464001fe0fd07a0334177c20c905c026412c091f9073835c1920b3fe07b83981ac0b6e605702a014e086e405602a014a084fe07d83a81b40bada04f027013608afc07d83a81b40bad404e026012a084fc07c03d41c80d4df04c025c11fc4067813efc07f03b01b80b604f01f00ee3004901c008003201600a5f010007d03a016c07601d,0x1254120a11cb11b3116910cf109010130fd40f7d0f310ec20e9d0e780e600dfc0db00d640d0d0c900c470bfb0b8a0b650b400b1b0af60ad10a920a2e09ca098b094c08f5089e084707f00799074206eb0694063d05e6058f053804ef04a6045c041303c903800344030802cc02900254021801dc01a001640135011200ae00570000)) else (if page < 12 then (0x8e013407602000e80640171e030813c07c01f00b0046000e206e02480a404c0118f01fc09e02f010007c035760b0056829013a08bf906b833c1920b704ffc835c1760b704f80db811abc0c205f02a007e5007903280c0052026be02000fa07a02a80779f83f81e007e03873f07e03c00f8070bc02000f207403401800b405402400e00300128003881b80d004d01f00c005e0260074001c40dc06c02800f806002f013003ba01a007803801900c00520260120052000fa07403881ac07c03b01800bc01d2808c02dc0d003701800a40400190044001f40f406102a814007802000cc001f40f206701b80c00520249700f8076030017809802200bfa07103400ec06e02f01680a62007103080c003e0110070032000fa07402d80ec04001d00a4b80dc03701800bc05201f0074400a002000e804401c00b0044700c205b01d808003a014bc02000fa07903380dc0532801c00c005202600880177014007c03001780980400110070022e007103701b00d004f02480c3e41e80e706482dc133fa0f907283541920ade203e4123d00dda07f037819005ff20de06b833c1920b704b740376871010007f03881900bc02d014ca023803c01c00c005202601000740340059701c40d603e01d80c005e0269701c40dc03e01b80bc05200ee201fc0f4076037017807c038013005b1c15c0a8053d540148064014009eac70303e81c40da066a0038018008003201600a004401c0089701c40dc03e01b80bc0540298003e81e80e805c01d808003e01d00a63405702a006e027d805b8280132091043e3405702b007602baa802900880280130007d03881b809a03001000740230006102a814009203c01000740199a0bc05802b41540a4f907283341920ad8003e41e80f007203601900b805470235781fc0be05400ff101f20d705f0298133f20e7067832416e0afd6065d0e28130091da8d5e071037819009fbc0bb05b827c134099047554088014009a030010006402200eed46af03e81c40da066,0x16c4166d161615c01569152014d7148e144213f813ae136f13301298121b119e112210a510270fb70f540ef00e8e0e2a0dc70d630cff0ca80c510bfa0b7e0b1a0ad10a880a650a1909c3094308b8085407f007720743070406b8063c05d8055b051c04d30494045503e50375032c02f0027f023301e901a00161011500bf004c0000) else (0xb002000c205c02c013c041c08d5e05f02a013c03f7c04001f40e806c02680763c03e010007c02600ed6065d0e283301913605b01d807c03b01c00dc04dac0cba1c5032eb032e87140e2051027eb032e87140a204f008c400a003000e804401c008d6065d0e28017e817c0bb0550268075ac0cba1c5042eb032e87140c2051027c700b802000e8068019ac0cba1c502ac001fa0fa076038419b55038811e01780ac04001f0024600f205501b808003e0199f048823c0cb6e08003c819407803701900c0052014d6065d0e28356ec1600ad0550290119a00b005002481180600290100066aa013c05e00f0024b00d803c01800b405200ced46af0b802000fa0710370140060029c680b605702a004fda8d5e07f03881bc0c9abc1fc071037819005fabc1fc071037819009f0007f83e41ce0d806482e3811abcaa81c403080c005e02900f80666c12805b01d807c03701800a404c008bc05c01f00f004001f00e806801c00c8003c81d80e806801f00dc06402600b5e02300b704001e40d005801b8080033c08d5e5540e204a40c202f00f8077811abcaa81c4097818405e01f00ed5404001c40ca05001e00e005a029e046af08c01840b40370148064023c40bc04601000790308080032008b082ec10007d03080ec04001d0064001e40ec07403400c00520260125e02c00f806e02900f806402200ee0060029013008003a0110070016f016007c02000f806402c00e00444009e04901800a404001f008d5403e81c409a03000e80640232e037013c07c03701780a40230007f03841b00d5068033819b55023005801b808003200a00471010007903a019c07c02900b5f023808003e816c07602000ef102fa06801800a40400190044bc0b003001480980400190044a00e204901c00a40480119401c409203701780a40237103b01c40ce04f024809a5006802480dc05e029008f602b41540a004e82681191c02e00ec04001f00e80323807d026808003a014008dc00fa07103701a00a0030,0x16c81671162515ce1584154514e114af1463141713c0138e1345131312c7127d124b1201119b1144111510981066101d0fae0f6f0f180e980e590e0d0dc10d750d1e0c9e0c200ba40b270aa90a3609c3095008dd086c07fb078b071c06ae063f05db0575051104ad044703e3037f031b02b70260020901b2015b010500ae00570000))))) else (if page < 20 then (if page < 16 then (if page < 14 then (0x3c01a00c005702a01400910470223f41b60be05d82c813e03ab005001c00c004001900a004401c0089701b807c02f01500a401d1002800bc0520200088038011c508003e41e80e705b82c812d2e033813c07c03001780a401dd00dda07103501a4053c404001e40d005801480800320140045c410007903b01a006002901374839c17c0b705802bc1552e03880f805e02a013003a000fa074030816c07c03b010007c02dabc1c006a03301900c1c08d5e55408f04700c203e01d807c03a011e203e815e0ad04d6f02dc14009f04d023a000e206e03401340700300148098049ca0c505e02c015a0aa8003881b00d005001e00c005a0240066b032e955038a11002780c0052020008c001c40dc06802800e00600290130092000e106c033c13e091e060f003870303901a80cc064e200fc03f55008a01d008803400d0007e83d01d60cb05e6af2aa03800c005401b807c03601700271017e0aff605f02dc14c09601b6af08f03801a805402780f804001f00b003b58197438a0e5d6065d2aa071422004f0180080022008e205e40d00300148080032008e2037813e09a04b023a740ba01f00f0076032006802ff81f20f50600047880bf04ff101fe0bfc680de06782f813e0960170073ab1abc1e007f037819009f0007f83e41e80d805bc400e2061018007402200c0045d004801b80a004f01f00dc05e0290100066e8026003174013c01eba009c00e7f03f01f20c0008dd02d3808afc04a015009804801e40e20300136c83541780b80590292e80270130021008c001f40f205701b80800320148003f41f20f606c02e3f41bc0dc06d832817609fc680b605701fc07f7004001e40e206e02800c00537807c038010007c03201600a00380110007083781aa0c50507f83781a00cf065031815e0918003f41e80cd0568277f41f40de06d833c19a09a9701b807c03001780a403e007,0x157a150a14b4143813e1137d131912b5126911eb1187113110da105d10110f840f470efe0e810e380dbb0d3b0cbe0c740c4f0c100bed0ba10b570ad70ab40a6b09de09ac092c08c8087e081a07de07bb0798073206d9068f062b059e05790554052f04f304ce045b041203d30370032602d00291022d01b10167010400ba00640000) else (if page < 15 then (0x2800f006001f00e805002200bd003c01b80bc05a02a01480338811d03400c005202000c80238813c07c02f0150080022008e204d80f205701c009803f9e0c9063831415e0ad048de010007d03c81240520198e01f40c202000e8068029c403e81e40aa01f00e80663806102a80f004001d00d5540e205f40b001f00c8046000fd07603ac1600ad0466f02ec16e0a004f82381092e03f813c06e02f01480463c07f03080ec03e01d00b71025c06b01780a403e011e201d805e02900f8064023800a404c02000c805800bc408f007c032011005ff836c1760a004f825a000ff07e83d01d60add5e0e003c81680b2019ec05d82c015e0ad0527e833415a0aa0520233c01800ae05402400632803400bc052011003fe836c14009f04e8252000ff07e83d01b609dd5e0fc03881b40cc02d8c018409202900e8067f41d60b005782b41491c01d8074032011005f1025c07103580bc0537803e81e40c205701bf3f07f03e00fc078ff07e83e41d60ade7e0f807801e00e1c407e836c15409ffb07b83bc1c90007083781b00d004ec780bc037010007c03400eed61c407f03f0041c401f80befc15503880910128016f012804001e40ce03701800a6e8155427411e02d80f807803b010007c02d760b005782b414808ca003e01b80bc054029010004401c008d806a82dc14009904b6f035c14009f04e0238114084fd07d83e41b20bb04cec02e014009904a0234115920910450226bf00dc0320170050012bc13e08f04256824411a086cf04f823c1099a0ad046821b3c12208f04257e2aa804b3c15e08f04257824411e0848a0430213d81bc0d70678324132096,0x12be125c11fa1196113410dd108710300fd90f820f2b0ed20e7b0e250dce0d770d200cc90c750c2b0be20b980b4c0b030aba0a710a2709de0994094808fe08b5086b082107d70798075c071d06e006b10667061005d105ae056204fe0471042803ac0363030002b70261023201e601b701880159012a00fb00d600a7007800560000) else (0xe200f7880fd07082f015a09d048fe83a81cc0bc05802b4155c407e83341780ad04e8267e41ca0bc05c02c815a094e204001fe0f90770266e804601780a004f026813008c01c00dc040008e0607d03d81980c803be806ed0e204b80f2077037019006002fff07e83d01d80dc05e02eee807100c202100ceaf0b803e0100071037013c09a030014ff837817609f04d025811d8d015c0a803880c7880e606682c015a0918003e41ec0e806c7141ec0be05b829813e087f606f03601a80c605f02ec13e09604765d0e283c00a204f008dd004f026006e017e0465d0e281680ad4007c03001780a804c02000880380197804001fc0f205501b80672f071018009e04e0240043c407f030013c03fe203d41de0af0568277b51abc1e0070cbc0c004f0260120021fc07803bc1da0e406671015e0ad0500274132084e506282f01700b204a5800c205e02e014009202000cdb01d80dc03e01c00dc064030017809801dac0b6053826012f3a05d01680ac05401f00f007601a009002800c004ed610007703901bc0d405f01f80f1fe0e406782bc15a09f04882138a0cd04f8244063840bc05c02c014007802000e8050017d80b005682a811974023009c04c00e00400160046402a014e0980448213b51d04d5f97438a0e003501980c12e037013c07c03001780a400f97438a0f003801a80cd55023c05e01d80dc04001f0070012aa04440dc05e01f00c005e02000f8064009c08d5e55408f01840a8037017808003e004aa814e06701b80bc050027803801a009dc05e01b80c005e029010007c03200edc05001f00dc05e029010006402200e8c82ec0dc03b01800bc04001f00b003bc814009203001480800320110076102f013407c03b00f807402200e94046006e030014809803e019008fd03d01e40e206e03600f0060029bc05c01f00ec04001f00e8038019da8d5e12803881a807002f0148023811abcaa81c40bf818405e01f00ec001e40e806102e015c06e02000fca0230030014809804001900b00466e03701800a404c01f00c8046800ec06001d00c804401c00b,0x17b0179a174316ed1696164015f6155c15101490143a13fb137b132512e6129c125f1208118b113f110010c110450fee0f950f580f0e0edc0e900e470df00da70d430cb90c7d0bd80b650b020ac50a490a0d09a7095e093908ed0889083d07ca073d06b0063005b4053804ba044b03dc036b02fc028d021a01a7013700c600620000))) else (if page < 18 then (if page < 17 then (0x4001fa0f906f83501780b8de06a02f81760a004f82381090007e83dc1e80df06a02f35019e0be050027c132084e2027c13a099e2038413e099c005f02dc14009f04cf101c209d04cea033c17c0b7050027c109fa0ed07302b6e8071003c01c00872033c17c0af0550298109c407e83981600ad0467032e815540d40660327083741ac0cde202bc15a091e106b02ec14009d0467101d80e605802b4119c4070827c13bf20da06c82675781c80d406603200880140060027f83841be0d4ff077839015fc80de068033c1940c60578213841be0d404ff0837c1a80cfe203fc1be0d405c0298137d5c0e5fe0df06a033ffc1be0d404fff83bc1c80cffd07083741adde0e406782bf7c1a80cf04fed03581a9d40e607271027406d03580f8035c403b00e004c02000f8068022007ff07c83d01d00d805bf101fe0f906f02c415e09f04b710067da0e7fc407f83f41600af056f101fe0e705802bc15bc403880c4059c407e833c1600af056f101fe0fd07a833c15b760b005782b413a085e106682c015e099048fe83e81e80ec07082f3880ff06682c015e0ade106782c015a099048f02357955038816103080a403a0198003e81e40d8068030813407803800ceb034383f41600ad055007402200dee05f02ec1600af056829b5784a01fc0f803f01a80c803001780a4049c407f833c14009f0424e80fa05b01f00ec05401f9700f806002f011807c0231e02d813c07c03b010007c0230007f83e81c20d705f02def808003e81e80f204d01e7101fe0e406702f01600af055027813a090,0x11d71180111d10c61070104010100fc70f970f410f120ed30e7d0e330de70db80d880d3f0cf50cc50c960c230bf40bc50b620b330b040aad0a950a660a370a0809d909aa097b0959093708ed087c083307cf07b907a10757070d06dd06930649060005b7056e052404db046803eb037803220295024b01f4019d013900e2008b0000) else (0x1c40bf04e810007f03b01ac07c01aec05e02ec1600ad052022efc046015009c04c0240070016cc065827012008d04263405b02780fe03fba009c04c013c070030010005802200c0046af2e815f8aaa06a0330192f01600ae03e010007c03200e0044001fa0f4073037018a0bc8c015c08e0380100064029f20d405e02dc14009d04c8233811bb4ba01c4010804758197438a11002780c005202000c804401d74038812e08f00c005e026010007c022004bc02000f2068030815407155038812e09400bc052011007f0235783800be05400feaf08f03800a804f01f00ec04001f00e803ac006102f01600a004d01000763c05e010007c02600eba0555003eb032e871419e0be050027c13b7403880f907083035785e02500fc07c02000f806a03200dc060029fd07a03b01d00e606e03601aa0bb05c02cbb51abc38812e09401c405e0290045f80e205e025009004001e40e202900cf102f012804001e40ec071014809b811abc38811c03081700ac02000e8032aa008f8807101880a7880ff07202f015e0aa04f8213d01aa0bc05c02c815a085e203e41c80ad05582641097e038811005781400400110070033880ee06f034019e0c604767832414c09904b023810f74023809e04e013407602000a4001fa0fa06a82f013bc08d860e002f813c03f55025011801b80c0052026010006401574013c09c02d806f901a80d10678314122084c705b02a014fc80e106a034419e0c50425d00e2038403c01cd5e5d02aa83800f205900cc400c204901800a404001100671027407d03580f803400b9401a006e030014804400f55023c03e01d808003e016008802c009d58e061c40bf01fc0e2064030807ebf071023c02f015808003e00e0025c010007103581a006002baa817903701a007c03001780a404c0048003881b80d806801e00c005a0240067203501a00cf06282c0140099048f40376955025c06e03200f80760300178038009c08d0e0d0065031811c05f02a007eaa013c03e00f0025d00e202400c2021e203d01700a404e026c12e0848003fc1ec0e106b035017c0bbe203fc1fa0f9,0x17fd178c173616d01687164815bb156214f3149c144513e213961309127c122511bf117310e61082103810130fad0f6e0ed40e4a0dd70d570ce60c660c4e0c1e0bba0b640b0d0a9a0a4309ed0987093d08f10871083207dc07ad0757071806bf065b060405ad052d04ba044703f0037002f3028301e90176013700f8009400300000)) else (if page < 19 then (0x6d03501920a004c821f58197438a0fe07e03e01e00e106f030014009dd6065d0e284001c20de067828013300070837819e0cd0500267fc1f20ee06f036c17609fd0052828012208e042f101c20d4050027c11dc406a033c14009f048dd00e2030012202200b80280095f806e01f00b80280097403880f605f029813c017e202000f20490148080033c407f83f41c20adec05d82c015a0910435b8280132094048821f8415a09e04a8244052021ec07083581a00cd0620233880fd056827813809904b82566412208a044c001fa0ec06e02ec1600ad01dc001fa0e106682c015a091dc06801f00c005e0290130038011c20d505b8280132096e10568278130091010f1415a091010c001fa0f906e035c1920c505e4001c20de0680334140099ba009e04e0260043fe0fc07d03c01dc0e006f030017c0b7e205f00fa07903080a403b0007d03a01ac07603001680a78810007f83b81bc0ad04cf101ca0d505682678810007f839019e09fe202c015e0ad04f8213b59ac0d0e1c405802bc15a02000e804401b5501320910448018009ac0d0e554094044019e0be05e02bc15a0aa02800e0060029010007c02200ae2047004001f00e8050019c403f81e405e02900f80740338d038802c013801e000ff07c83a01ae0c9e046af08c01840be03700f8067880ff07c835c13e099e2018404201f8003e81d00e206c03401700a003c0185d00e20244038018ba01c407082400437e01500980480027841b40d9064fe83841b80d5064831010b2f05b01d807c03701800a404c0088003f41f40f407302b78a10007e83e41ce0d705d82de000fd07c83601ae0b78003e41ce0d7064c001fa0f4076038413ba009e04901c00c0052024010004401d74023c09e04c015c09e03e011008001d0007c83d01ce0e0067831c18babcba05550700182000f907203841a80cf0628280109dac1f80f804081c74016009d04c824411c084,0x15db159214f81485142e13d8138f134512fb1295124911f01199115c111310ca1074101e0fba0f8b0f270ed00e610e180dcf0d9f0d3b0ce40ca50c280bd10b6e0b170ada0a900a4609b9096d0878082107bd077e073406ce0684065405d705980559051a04eb0495042403da0376032c02ef02a5022901a901450106009500560000) else (0x3f81f20c005d82dc148094008dc0100079038819c0a004f01876b0e203840f0020d6068708e03f41c20dd01d808003a019008f101fa0fb06f035019e0af04f80eee815501c80cf05b02c015e0ad04e021007c03801b80c80400190088028009ac0cba1c508003fc1fa0cf057827f58197438a0cf05f02c015e0ad9701c409e03e01800bc04c00ed6065d0e284001fe0fd06782fa000ff07203781a80b7057f0235785e023808003c81c40ce06101d80dc04001dea06682f016e0af05682a814ffe0cf05f02bc1540a604255408801c4092030017808003a0110056af2e8155438813608e03840f205a01e00e004001f00e80335785e02e012805b82000f2072038818407003701800a402200a0030013880d4067827c1340990425d02aa8016aa047823803e01d80dc04001f00e8044015740aaa00bda06a032416e09904a0222e8071023809e048817004001800a7101fe0ee06a034019e0cd0488213880ff07703501a00cf0648238109dac2f80fc07c02000f405c01e7141bc0cf05d82dc15a09f04d0213fc1c80d4068033c1920c505b027813009104702275797401c006002b015003e01b00300133c18a0b0056827c13a091ff07203501a00cf064831412c0910470226000e4070835019e0c504e8244109da8d5e65d31b174038a11e07f02b813c09802a013c07c0200024001f00e106f03581a80d00668320131ac0cba1c506782c015a09104401325c04f01f00c005e023aa811e02f013c07c037010007c014004aa81c505f02ec16e0ad042007c03a01b00265d0e283f80be04f00fdd02aa81cf8817009d02000e206b03400f806001ae2038419e09f048f6b0e203941c207e03e6b034383f41f40e505e01840ba01de106d032416e099048de01000790340154092038e0465d2aa07142c20e006a01b80a805002780f805e02000f803a000e106a033c19a099048f2033c17c0af0568244109c80d4067831415e0ad0500247b585c01f80f8038813c05a029e806ed31a04b815c06e032013c07c03b0180048009c506f835017c0bc05d82e016f0007f83901a80cf05f02ef9019e0b705802bc13e084e046af03081680b204500cf40376955025c06e032013c07c03b01800bc0091e030813c07c02f010007c0350007f83901a80cf05d827f2e974038a11e04e017807c02000f806401d8d016c09802f00f807003201780a404001f00765d0e283800be04f00fe5d0e283c00de04f017c001fe0e406a033c1760b7,0x1c021b9f1b3b1afc1a6f19fe19091896183017cc1766170f1668160515af152f146e1386132f130a127d12581202118f111e10ad10470fd60f320eb20e5c0dd20d610c930c150ba20b580ad80a4b09ff09da095c091f08d30860081707c006f2069b064505e2057c04d50471041a03c4036b02d1026d0216018900ef00a300570000)))) else (if page < 23 then (if page < 21 then (0x2aa071025e0300148074032011eac7032aa07102f207101680a78817903c818406002900c8047881ac07c03c01b80bc05a0298c015406e029010007c032011e406a033c18a0b00568280123fe0fd05d82b414009f04e822be81c409e04901780a404c0088003e41e80c90628280132094ae03400ec06e02f01680a401d4803c819c09e04900c8046f808003e81e40d604d01dfe83e41c20de06802ec16f0007f83b81c80d405b827f5819742000e1067827c1337003c81c40d604f02680c3841ae0cf06282ec13e099e284001fe0ee06f02ec16fc20ad04f02440f8029010c6006e02900f8064028011aa81c40bf807c03a014008de010007d03c81d80e20298003fc1dc0de06a02ec16f0007f83b81c80de05d82dfb81c80bb05802bc13e084e205f80fe07903881ac07d6003e818409e04900f8066e8155038809800f80740233605b01e40ae03b01b807f8810007f83e41e80ee05276b0e203fc1fa0ad01880838a0f907382f816e0b20535f80fe079037018406e01f8f01fc09e03b00f80740230007902480c005202000cc6005202000c804c0232c038813405a02900ef083241600ad04f8247841920b00568264123c20c905c0264128091cf06482dc15e099043c001f20d7064831c18b1801b807c032011002f101ae0cf057827c1352803c81c4060029011c7007601f00e804400bf80f0070030010207fe105b82bc13e099e203fc1fa0e5070dd82dc13a099048f16358197438b7404f01d80dc03e01d00cfd03d01c40c205e0268082aa04400a004d01800a40400110076c02dc132094044021fd81bc0d7067832416e099aa811e02f00f8056027010007c01c004d406782f813e09d04c82135019e0be05d827c13a0960427023581a1cba01c40b003f41d80e5056827410007f0308080023c407a029013a099e203fc1ca0ad053027c13208e880134092030014808002200c8f015c09e03e01b808003e011,0x15ee1588152214be145c13f81395133212d0126c120911b2115b110510ae10550ffe0fa80f510efb0ea40e4b0df40d9d0d460cf00c990c420be90b920b3b0ae20a8b0a3409dd0987093d08f308aa0861081807cf0785073b06f106a7065d061405d8059b055f052d04d70482040f03c6037002f0029a02370169012c00c800640000) else (if page < 22 then (0x3880ff07e839415e0ad04ec001fe0d406782ec16e0afe506a82f01700b205202775c1920b70530238110087e203fc19e0b00578212000ff07d03d81e00e505f02bb5787102f817807e03e01e0070030f101fa0f9072835015e0ad04e0263880f907283681a80af05402801320900427e83d01d80db05d8277811974aa81c50bf81b80bc05002780f804001f0077403811abc1ae07f03d81980c8054e283f41f20f4072033c1760b7057c001f20e706c029e000fd070833c18a09f04eeaf0e205f82f011e07002000fe079038818007c038010007f811abc38817e0b0047810007f030814004001fe7e0f907203841a80d0067830017c0bb05b81f802374038809d00f0063880fd06682b413b0007e83d01b60bc04df6a357974023c09e04c015009e03e01000440090007f83901a80cf05d82be000fd07a036c1960bcd6065d0e2838419e0be04f8276e8155038811e08e04602200e104e80f8070030008f02357955038808003c81840b805001e00bc03e01de046af2aa04780a804f01f008003e0190070012e804601bc0d405f028013e08e04200e0040008ba01c4094047c0a004f01780a404001f0090046000f907b03781b40d405b82b815009901b6a033c18e0b6050027c13a0980470212000ff07203841a80d006782e815e09fba055408c02701300370148080014004aa81c408f0460220050018007c032011e046af0b002000c2050027808003a0198003fc1c80e106a033c18a0a004e82138817809e03e01b80a404001f00c8047811abcaa81c408e04600c202900e8067579740afc55508c03800f202000cc001c40dc04f02680c005a02400ed5408c00a404001f00c8050014004aa81c409404600600290100064015d00e046af0e205f02f007d03c8186bf07102f207102800bc04001f008d5408f016c07603700f8064022004e206102680ec06002900e806402355022007103080a404001f0088033c815c07c03701900980320140044001f40e806c02680ec03e01d008f140fa06e03580ec06e030017803b401600a003001480800320110075e027813407c03b018007c03a011e7e1c407f03f018007801000479f87101fa0f007082bc0fc070aa81c408f01fc0c201f0088012000e1068033c18a09d04c813f58197438a0cf0580244118088de056827c13a09a04c8238109c408003fc1c20d70568264123840bc057028013406e01d00cc001fe0f907703901a80af04fcd816c03e01b80c8052019003ff83dc1c80bb05b82bc11c037,0x1c661c0f1bb81b621b0c1ac21a5e19eb197a18ef18a617ff178c171b16de168715c6152c14851446140913bf132512ce1284121e117710d010360f9c0f020e770dfa0d7c0cfc0c7c0bfc0b7e0b020a820a0f099f092c08b9084607d3076006f1067e060f059f052e04bf045003ea0384031e02ba025401f1018d012b00c700630000) else (0x78030016c07001b7f03e018007e03c7803001200700086b032f07142000e106f030013c090010e801f00e006002f014808c03e011e0465d2aa07140dc05e02780f806002f014808003e011ed61c407f02000fa07902780bc04c019e046af0e205f010007d036015809bc08d5e1c404001f40f205402780bc04c02000f807757871010007d03c81840aa02000f80778808003e81e40c202000e8066e8071018001e00c00438813603c815c07c02600cdd02aa07102fe0e104e80f8070030008d540e204a0060029010007403201100700332f1740aa81c4070830013c09004001f40e802f01480800237e0ba05540e204b810007d03a00bc05202000f8046e8155038812f070827407c0380180046aa071018009e04e026412002f01500a404001f00e8046e8155038812904e026005202000e806802200ae046af2aa07100ac02f01500a404001d00c8044011c40bc02000fa079034019406002d014f023579740aa81c409701f80fa07803080c005e029010007c023c08d5e5d02aa071025c08003c818409c03001780a404001f008dd02aa071013809803e818406002f014808003a0110027141fa0ee07203501a00bb05b827c1099783880c004e82000fe079030808003e010e203f81fa0f00600244100079038018405e02000e8067880fe07e83c018008003c81c00c203e014808003a019e202c015e0ad04f8277880ee072033c1600af04ff101fa0e406782bc15a084fd06b035019e0cd05d827f8115503880c004c02000fe061028008003a011f006403000c2051008f101fa0f9078030013e0990308144023c407e839019e0cd05782b75803381800a804f026012006101f00dc060011d601c4066030013007103080c005c02c00e8047880fd07c83d01e00c004e82640e006101800bc058020008df82aa03601700ad052826412c05001b80c005e02000e8046aa07102fe02f014808002200ce046af0e205e0100079038818405201f00cf403811abc38817804001f40f206101f008003e019aa8110030813405e02901000472f071018009c0108047811abc38817e04001fc0dc06102a6b007e83c01c80c005f02dc15e0ad055027c0e006102880475787102f008003f81e40e206101800a404001d008f6a32f07102f00e006002000f207103080f806002c00f8076aa007402200d00371007c03001780a404c02000e804401c00c0047a03941780b8059027410bc407f83e41c80cf06002bc15a09e04e8243880ff07c839415e0ad04f8277fc1d40e405f02dc15e0aa0477101fe0fb077835019e0c904cfe83541780b8059029013bd80bc05782b414808cf907b03941ae0c905c7101fe0db05782b413bf20f60728324170099e507083341920ad04eeb032e83941c20ad04e81c40a2011,0x1f5b1f1f1ee31ea71e271db81d041c841c111b6a1aea1a861a3a19e3196318d61815176e16ee163a15a014f9147b13ad12df122b11ad1120106e0fbc0f720f1b0ec40e6e0dd40d8b0d0d0cb60c1c0b820ac30a02099c090f0868080207b60743068205db051a04db044303ed036202fe029b023701e10198014f010500bc00730000))) else (if page < 25 then (if page < 24 then (0x5540e201d807003001780a404001f00cf1005e01f00e8064022008ba05540e2027013004f01780a404001d008f083781760b704f82441090007703841bc0d4068033c14008e0277142000e4070835013e09904276b07f03f0180081008eb032e87142000e106f0264123c407a02b4132085aa81c40978178060029013008003e011cbc1c406002440c2021e045d02aa071025e0c003080a403c010ed60fe07e02040c3ac0cba5540e281b807c03701800bc052020008c001fe0f907703901a80cf05f76b07f03e0102061c6816105b02b815006e02280f8061fc0c005b027807e02fba00a10488078039ac038a0e0068030016009e04c0244111974ba05540e282700dc05e01f00f005e029010007c03a019002634057027807e037ba03d01b807c03b01800bc05401a0077142000fd07203841a80d005b82bc1320848003f41c20de06e03401339781800ba05b00fc03f10027813404001d008803801155022004f026808002200e004001b9019e0bb05b82c015e084ee072033c16e0b005782a8109ac0cba5d00e284780fe05e01f00dc04001f00e8047b515541819783880c000e0060021bb41f00f006001dc0e006a03200df2f071018002e0160043880fe07e03e018007801071025c0ff07e83bc19e0c00387101e00e1060027c0e0015cbc1c40600270039d041e00c003865e06002400215541f80c003e55507803000e1c506763706065e31a83032e03038a04ecbc0c005d00ebc01b20c004c81e00e0048f006001c0047e00e006001c00c1c00c00398183f01e00c003e01c3f01c00c003e0183f81f80c003f01f3f81c00c003f0183e01e00c003c01c3f01f00c003e01e3e01c00c003c0183c01800980380063c0180070009f803000e6070f006002e80e003a,0x142313a3134c12bf126911eb1187113b10d5109810180fcc0f4c0f0d0e730e0f0dd00d5d0d140cd50c550b870b480acb0a4009e9099d093908c60870080d0766074106f50682063605df057b052404e504b30481044f041d040703ef03ca03b2039c036a031402e502a9027a023e020201c6018a014e011200d6009a006b003c0000) else (0xeac7030b882ec10007d038813c07603701800bc023c407f83f41ca0c005702b413e09d0485540e201e40e206101800bc05201f00cdd00e203d01ca0cd05e02b413c091037017007c0300178098040018e203fc1c80ad05582641090007d03a01c409a03c00f807402800cff072833c19a0be05e02dc15e0ad0557101ca0ad04c8230110085e203f41ca0e10568247880ff072838419e0c005702b41320910470232740ba03d00f807602f00e802f1a02ec15c0a803f81e40e203b01bf101c80cf05782b414c09fe203e41aa0ad042c700b604d010007403400bba05540e205fc1bc09f04e026011c08401c008003a011fe07c83901c20d406783141800ad04f0260108011e283fc1f20e40708350140084cbc1c4070830013c09801600840210007e83d01d60e605e02c015a0a4cbc55408f04001fe0e406a033c18005e02780f804001f00e80380090007e83d01c20cd056c001fa0f907203841a80cf062830015e0ad0508278130091cbc1c507203841800ad04881fc07f740aa81c40be838413a03e01c00c0023740aa81c40bc838413a03e01c00c002374038811e04f027013003e010003bfc1c20d0066832416e0a004c8247880ff07703781a80a004c824410b7401fa0f906a027c0c2021008dd007e83e41a809f04c8184042011c004f024009e00f0027f83e41bc0d7067832412d74038a0e406a02c012201e00e7c83b81c80d4068033c18a09d04c8244109c407f83e419e0c0057827c121e20c0e5070835419a099ed60fe07e03e00fe07902780f0076037019009004201de201d0070029012008003e019002dd02aa071006002f014808003e01d00cf0835c1a80be05b827c134091e203b41ca09d04cf9027812406e02000f806402200c0047100e803001480980400110070016e8027813809003e813c09a03b018008002355038811101800a404001900571023008003c81840600290100064022008ba01c408003fc1dc0d400f5d02aa071013c09c04c01d009e03801780a6040fe07902f01700b604f02500f807602f00d65e2aa071018009e04c02400bc03001780a7701b00d006703341880b704f0264128090047ec02dc132094047821e3807d02680ec03e01d008ff03f01c00c004802072f071018009e04e024005e02d8003841bc0d50680282f012803c81d80b004901b80bc052019cbc5540e2838418009c04881fc0dc05e01e00bc05202000f8064009bc0bb05b828013e091043f6b07f03f01f0081ba05540e2027013006e02e00bc05202000a0038009abcba05540e203f81f009c04c00c005e0290100074022004,0x1d741ccd1c4f1bcf1af41a9d1a2019a3194c1902186a18061793173c16ff16a815f4155014ec14791408132d12e3122411b1113110b1103e0fce0f5d0ef70e840e3b0de50d7f0cf50c910c7c0c400b8c0b1b0a9b0a3809fb097f090e0881081b0790073706aa0613058604ef04a6044f040603a0035602d801fd01a7016800c10000)) else (if page < 26 then (0xe283fc1800ae054027c0e00300108046e8035019e0be04f8210042011e283841a80cf064827c138098048d540600244112071037013c07c03701800bc0520260100064009c506002700e205e01f00c005e026010007c0330007903881b80a00300148098011c08d5e55403701840a803701800bc05202000f8038009d00e0465d2aa07141c006e03201780a003b01800bc04001f0025540e2830013805e01d80bc05202000f80678a12e08f030013c09803901c40cc03b01800bc044020e203f81800ae054027013009004001e40e202000ef101fc0e106002b815009e0480203880fe070830015c0ad054027c122080038f101fc0e106002b815a0a804f0244100071027f101fc0fd072038419e0ad04f02641230007e03e01ea0e40708340141c407f83901800b005702b413e07002780c005202600c0046aa07101c20c005f027c09e02f0148080023c40b8030017c0ae056827c120080038813c060029010f1019e0c005f02b413e021008f101f80c0054027013009004001e40e2030013008003bc407c038018008003c01c409e02901000740330007903881b807c03701800bc052026010806401dc407e03841800a4050027c12208c04281c409e02f014809801fc409704a01f00c005702a00e2024e203e0180080030813c06002f014809804001f008f101fe0f8070830015c0ad054027813009104001c409fc407e03e01c20c005702a013c09904882000e204f0107101fe0f807083541800ae056827813009102780a7841aa0bb0568274123c4060024010002f010807f880f806002b8150080038812404001f00c805b880c005802b41500a404f0260128090017e002b41320850388144023c406a82b4132091042ea83241480910460217841aa0b704c824410bc407f830015c0ad04f026010007903801840bc02901071028012406e02f014808002200ee2038018008003000bc03fc407083101800ad04f025010a021d620c0ed60ff07e83e41c80de06a033c1920ade284001fa0f407703901bc0d4064031815a0910470212aa04400e206102780a404001d008fc83b81d80e406a033018a0bb05782b41320910470223fc1fa0f9072035019e0c004cf603301780b005682901380900425d004c02400c2021cbc0c004e02400c2021ba01c505682780c20218003f419a0af0568277fc1fa0cd05782b413bc507f83e01e00e406682bc15a09d048f101fc0fd07c83d01e00e6070035015e0ad052027c13a0950424001fa0e505f02ec16e0af056827c13bca0cd05e02b415409de203fc1f20f0072838019e0af056828013bfe0fc07c038019e0c005f02ec16e0af04f80ec06fc407c83801b40d4067830015e09f04e0240109c407f83f419e0af056827e000ff077033c17c0b705782a813e037e203fc1f20e506682bc15a09c04001840b80500100077880ff07e83d01d80af056827813808d,0x20a8202a1fc41f531e851ded1d7d1cc91bfb1b6e1abc1a1719a6191b1883180517a116e2165515a3153f148d13f5135112851214116f10bd100b0f660f1d0ec60e2e0da30d4d0d030cba0c710bbf0b500af90a880a7009f0093e08cb081a07b70747070806bc0670062605dd055f0493041503cc0341029d020501ae0130007e0000) else (0x1c507f83e41dc0e4070035019e0c004c8250102071037017809e03e01800bc05202000f804401c004e283fc1f00e006002040e203001780a404001f008ff83901800ae05682a013c071010f141fe0e4070830015c0ad04f024010207101800a78a10007f839018009c03880c005e029010007c023fe0e406002b815a0a804f02440e35541f80e006002040e35541f00e006002040e355038a0e0068030015c0a804c82440e203e01b808003f5500dc04f01f00c005e029010007c03201400500138a10007f83b81800ae054027813007101f00df880e406002b4150071e045540e2038418005002780f8060029010007c03a011e041c408f04701fa0e106002f014809e04c813407c020008803bf01f00e006002040e3c407f03841800ad04f024010207101780a6aa07101fc0e1060027813209001780a7b587101fc0e104081c4041fc0f80700300102071fe0700300102079038f101fc0fc07c03001020710107101fc0c0056827812208103e00a4043cfc1fc0f804081f40e3c80c005682a0101c08aa81c5072030015e0ad01800a404001f00c8046aa071009e030014808003a0190088033b598d03880fe07c00f805802000c8050022007e203f41c80e1064830015e0ad04f813b880ff070830015a09f04001c007002000c8022aa07101fa0e4067830015e0ad04f0260040008e046af2aa01f40f205e01f00ec06e030014808003e01900b004401c00de0465d2aa071422206e02f014007c02000f804401dc507f83901c20c005782b413c09903800a65007902480c0052026008f101fa0f507703901c20c005e02a8132085028813809a011e807022aa07101c20c004001f40f204f01800a404001f00e803bf419a0ad0500274129c507e03e41c00d405e02a014009d04c8240118084e2844018009c01800a40400110075540e283000d003001480980400110056af07c01c40d4069014f101800ad04f8214042011bf01c405402600a0030010007402200e0045540e204780bc05002780c005202000f8047880e006002b413c09c04c824010005002780c0053abcaa81c4070014009e030014808003e01d008f101fc0e106002000e204f014808003e01d008d540880140060029010007402200eaa81c407f83901c20ce06002bc15409e04c82400a0030014ff83901bc0be05d82dc15e0aa04700df901c20c005b82bc15a0a8048807f8a0fe07003000bfc80e106a033c18a0c005d02d81600ad048813c03fc509703000e003e01800bc052011,0x1c651b241a7f1a0f196a18c51855180917bd1709166215ca158014cc13fe13b5132a12aa1251120811bf115b10dd109110550fae0f2e0e940e160d7e0ce40bfc0b550aca0a7309b408e6089d07f80787070706bb066405d7054a04a5040b03730300023f01c20152011500710000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1718 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<9064 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank) i else 0x200000000000000000000000000000000000000000000000008200401100108001000000000210000200024000400080004001820180024010
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<9065 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<9065 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<9065 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<9065 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<9065 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<9065 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<9065 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<9065 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<9065 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<9065 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<9065 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<9065 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<9065 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<9065 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<9065 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<9065 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<9065 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<9065 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<9065 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<9065 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<9065 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<9065 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<9065 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<9065 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<9065 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<9065 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 54, refAt (1664+i.val)<9065 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1718) : refAt i<9065 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<9065, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1718) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<9065, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1718
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5d85d080176005a005d8192801761746005d81e180176078e005d8656801760ce6005d8321801761366005d8338801760792005d81e280176174a005d81e080176077e005d867b801761312005d81878017600ba0063802a8018e00f60063808f8018e0d3a0063837c8018e077a0063811a8018e046e006383848018e11e6006382bc8018e06720063803181362046f0ba1011bc00b4046f0ba3011bc32b4046f03c9011bc0f14046f0ba5011bc0f04046f03bf011bc2624046f007b011bc1be4046f079b011bc1534046f06a1011bc0c24046f0655011bc2ea4046f084d011bc19cc046f066b011bc0f0c046f03c7011bc33bc046f0bd7011bc3564046f0b9f011bc0cac046f0071011bc299c046f03cf02b8408d6046a023785e0808de07a2023780b980f6a046b0ba1011ac00b4046b0ba3011ac0f0c046b03c7011ac32b4046b0673011ac190c046b09b3011ac0f24046b03c5011ac2e94046b03c1011ac0efc046b0989011ac01ec046b06f9011ac01ac046b0cf7011ac0174046b06a1011ac0c24046b066b011ac2f5c046b0d59011ac0c6c046b0071011ac203c046b0571011ac05cc07b501918656806460792019181e280646174a019181e080646077e01918351806461746019186aa806460caa019185d48064617420191869e8064605f2019182a880646108e019183d08064615a6019184f5806460a9a019185e680646046a019185d78064600fe0191811b80646130a019180c880d160d4a034583e482ad203230d5500c8c32b4032303c900c8c0f1403230ba500c8c0f04032303bf00c8c1a8c03230ba300c8c2e8403230d3d00c8c0be403230ba900c8c19540323084700c8c1e8403230ad300c8c27ac0323054d00c8c2f340323023500c8c154403230baf00c8c01fc0323023700c8c26140323066b00c8c310403230b9f00c8c0644068b028701a2c3574068b0ca306af40a1e17460287865680a1e0cd6028785d080a1e0f460287802981b5a03230d3d00c8c0be403230d5500c8c2ea403230cad00c8c2e8c0323065500c8c211c032307a100c8c2b4c032303c900c8c0f1403230ba500c8c27ac0323054d00c8c0f04032303bf00c8c1a8c03230bcd00c8c08d40323055100c8c2ebc0323007f00c8c08dc0323066b00c8c2e8403230c4100c8c2e7c0323031700c8c199c032303c300c8c0f1c032302c500c8c326c0323005900c8c241c032306a100c8c0dcc0323034b00c8c00ec0323028700c8c0dbc03230ca300c8c34840323018700c8c0644068b071901a2c095c0ced028781a580a1e195a028781e480a1e078a028785d280a1e0782028781df80a1e1746028781e180a1e078e0287848380a1e1742028784c280a1e0a9a0287819180a1e0cc20287833580a1e0cce0287832a80a1e1a9e028785c480a1e1a460287833b80a1e07ca0287801b80a1e09be0287804780a1e023e0287804480a1e14c20287803081ea200770373001dc0afc0077004b001dc127c0077018701f0400de00760037801b80a1e0ada028781dd80a1e05ba097e811bc2e8c046f0cad011bc19ac046f0ba1011bc3104046f03c9011bc0f14046f0baf011bc2e94046f03c1011bc0efc046f06a3011bc199c046f0655011bc2ea4046f02fd011bc1544046f0b79011bc229c046f02370143c1a94050f091f0143c1554050f08e70143c0b6c050f003f029b408de195a023781e4808de078a023785cf808de062e023785d1808de0cc202378335808de1752023785d0808de05fa023785d2808de0782023781df808de12f602378547808de037202378350808de1a3e02378253808de008602378193808de009e02378029808de01320237816f808de087a0237833c808de100e02378500808de0c0a0237835b81eea046b0d3d011ac0be4046b0cad011ac2e8c046b0d55011ac1954046b0ba9011ac211c046b07a1011ac27ac046b0667011ac1c1c046b0ad3011ac210c046b03c9011ac0f14046b0ba5011ac0f04046b03bf011ac1a8c046b0ba1011ac0bf4046b0c37011ac07d4046b08ab011ac2674046b0d03011ac08dc046b0bd9011ac1244046b09c9011ac1eb4046b042f011ac19dc046b046b011ac0d14046b0c95011ac325c046b01e3011ac1a1c046b0839011ac08d4050f02870287c143c090902378656808de0792023781e2808de174a023781e0808de077e02378351808de1746023785d0808de0caa023785d4808de05fa023780fa808de05f202378423808de13d602378569808de1a06023784c2808de133a02378333808de1156023784a7808de179a023785cf808de0e0e023781e1808de078e02378330808de07ce02378335808de1202023780c1808de0d42023781ff808de137602378021808de064e02378159808de031a02378388808de030a0237833b808de044a02378343808de148e023781b7808de19460237812b808de1abe02378320808de11120237862b808de07c20237841c808de0c760237802b808de18c60237811b8297601c605488523c0c9c148f00430523c32b4148f03c90523c0f14148f0ba50523c1534148f02f90523c2e8c148f03c30523c0f1c148f0d5d0523c2224148f0c570523c0f84148f063b0523c015c148f008f0523c318c148f00e30523c15b4148f0a4705c441e861aaa07a185d481e86195a07a185d181e860caa07a1842381e86108607a181e481e86078a07a185d281e86078207a181df81e860d4607a185d081e860ce207a1833581e861a7a07a1817c81e860aa207a1861b81e860a9607a183f281e86130607a1801681e861ac207a185d781e861aca07a184c281e861ace07a186b481e8617c607a1816981e861ac607a186ab81e860d4a07a1848f81e860a9a07a1847381e860b8a07a1852e81e8600a607a1803a81e860f420ced8187833b600ba0ced85cf833b613620cec86b1c2ea41ac7084306b1c32b41ac70ba306b1c19541ac702f906b1c35a41ac70be306b1c0b4c1ac70d6306b5c2e841ad7098506b5c00b41ad70c3706b5c260c1ad7066b06b5c0d2c1ad5) (ReplayFast.packedGroup 3 0x1383338004e05fa001384e08004e0d42001381848004e129e001384538004e0786001381e38004e1742001383398004e0322001383218004e0d46001384d98004e0cc2001383358004e0a96001383f28004e005a001383cd8004e0a9a0013802e8004e05a6001380578004e014e001381e88004e173e001382b28004e1782001384da8004e00660013826e8004e00ae0013802a8004e155a001382668004e0a060013816d8004e0b12001382538004e00260063816f8198a006703cb0019c0d6c006703710019c0f0c006703c70019c0aec006700330031c00bc00c707d70031c0fc400c7041f0031c0eec00c702dd0031c0ac400c705110031c083c00c701e70031c20e400c701dd0031c0a540d85))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xba3002ec19ac00bb0ba9002ec2e8400bb0889002ec262400bb068b002ec015c00bb008f002ec0abc00bb05ab002ec022400bb09bb002ec010400bb031902994004e195a001381e48004e078a001385d28004e0782001382a88004e077e001385d18004e1aaa0013832a8004e1752001384268004e1a7a0013817c8004e17e2001383528004e064a) (ReplayFast.packedGroup 1 0x2ec32b400bb03c9002ec0f1400bb0ba5002ec153400bb0325002ec0f0400bb03bf002ec1a8400bb0309002ec253c00bb))))
def a0 : List (Nat × Nat) := [(9,0xe4070830015c0ad0540278122071), (25,0x3811974aa81c5072035017c0bb05b82b413c09c042015007403600f806402e004), (27,0xd5e55407003501920a004c82100c005401b807c02e004), (29,0xaa80ad050027412808401d807c036004), (46,0x155038a0c005b02c015a09c048817807c029013007c032016), (200,0x3fc1c80c005682a013c071), (323,0x2aa071418005e01d80dc060029010007c02200e)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd550081c199c020706550081c2ea40207010300f3c0b4c03cf099f00f3c152c03cf0bd500f3c02bc03cf00a700f3c2f7403cf01dd00f3c2e7c03cf037104cb4040e195a010385d18040e1aaa010383338040e1752010383858040e05fa0103832a8040e11560103869e8040e0792010381e28040e174a010381e08040e077e010383518040e0322010380098040e1a8e0103802c8040e1742010383358040e03a6010384448040e13660103861b8040e020601e7841f8079e03ea01e784cf8079e133a01e7861d8079e07fe01e780c18079e0d4201e781598079e031a01e783888079e030a01e784dd8079e0cee01e781f08079e145e01e7812b8079e008201e782568079e09f601e7826d8079e194a01e7802b8079e10da01e783318079e144601e7807382e4203a70cad00e9c0f2403a703c500e9c2e9403a703c100e9c0efc03a70ba300e9c0f0c03a703c700e9c2f0403a7090700e9c05d407a1010386568040e0792010381e28040e174a010383f28040e0a96010386aa8040e05fa010385d18040e0caa010385d48040e0cce010384558040e1a7a010381e08040e077e010383518040e0322010380098040e1a8e0103802c8040e06de010381e18040e078e010385d08040e0ce6010383218040e05f2010382a88040e1ab6010382a68040e020601d385c78074e03ba01d380bd8074e172201d381ba821fa02070cad0081c2e8c020706550081c0f24020703c50081c2e94020703c10081c0efc02070c370081c288c0207010300e9c0dd403a706a100e9c062c03a701d3047540776195a01dd81e480776078a01dd85d2807760a9a01dd83f2807760a9601dd869e807761aaa01dd81e080776077e01dd835180776032201dd8009807761a8e01dd802c80776174601dd81e180776078e01dd85d0807760ce601dd832180776136601dd8338807760cd601dd832a80776175201dd817c8077607a201dd85c7807760aca01dd83d58077602f601dd867880776172201dd85cf8077606ea01dd81d080776098201dd841c80776051a01dd82e080776158601dd833b80776054201dd856b81a0a02070ba10081c00b402070ba30081c32b4020706730081c19840207066b0081c1954020702f90081c0f24020703c50081c30dc020703c30081c0f1c020704090081c05d402070a230081c0fcc02070b970081c0e84020708490081c15dc0207007b0081c2374020706c10081c2e7c020702bb0081c0d6c020704c10081c1bd410710059817e8016605f200598656801660792005981e280166174a005981e080166077e005985d180166058a005984a780166175e00598608801660d6a0059802c8040e0d42010381a58040e0d0a01038537819da002701910009c32b4002703c90009c0f1400270ba50009c0f04002703bf0009c1a8c00270ba30009c355400270ba10009c19c4002706610009c19ac002706670009c195400270ba90009c0bf400270d3d0009c0be4002705510009c0f0c002703c70009c10240027057b0009c229c0027084d0009c004c02070baf0081c310402070b790081c01fc020701dd0081c1a9402070c5f0081c1554020708e70081c0b6c020700530081c2a640207010300f3c0f6c03cf073b00f3c159403cf0bc100f3c2b5403cf00af00f3c34ec0a9501dd865680776079201dd81e280776174a01dd81e0807760aa201dd800980776175e01dd803f807761aaa01dd869e8077605f201dd85d1807760caa01dd85d480776109a01dd85bc807760cd601dd85d080776188201dd83338077605fa01dd845380776078601dd81e3807760ce601dd80c8807760c8601dd81df807760d4601dd84d9807760cc201dd81f3807760ce201dd84bd80776151e01dd80dc807760d4201dd868f80776094e01dd80278077600a601dd80328077605be01dd80b88077605a601dd80ee8079e0a9601e784f88079e03d601e784348079e046a01e785e88079e03ce023785f982f02046b03c1011ac0efc046b06a3011ac1534046b08f7011ac22a4046b072f011ac0f44046b0851011ac22b4046b0565011ac0e0c07d101e781648079e00fe01e785d48079e195a01e785d18079e0cce01e7832a8079e05fa01e784538079e05f201e781e18079e078e01e782048079e17a201e780ed8079e03b201e785f98079e107201e783818079e0f5601e781748079e056201e783788347203bb02d300eec2ea403bb0cad00eec2e8c03bb066700eec195403bb02fd00eec229c03bb03c900eec0f1403bb0ba500eec0f0403bb03bf00eec1a8c03bb066b00eec0bec03bb03c300eec0f1c03bb040900eec15ec03bb00af00eec029c03bb0bdd00eec0f4403bb0b9f00eec2f0403bb0add00eec26d403bb0b7d00eec198c03bb010300eec1d340d95017185d0805c6175201718656805c6174601718333805c60caa0171817e805c6114e0171817c805c6151e0171868f805c600a6017181e4805c6078a017185d2805c60782017181df805c60d42017184d9805c60cd601718031805c60a96017180b880776178201dd85f98077607a201dd85e8807761786054c80b8c32b402e303c900b8c0f1402e30ba500b8c0f0402e303bf00b8c2e8402e30ba900b8c2e8c02e3066700b8c195402e302fd00b8c229c02e302f900b8c2a3c02e306a100b8c014c02e309b300b8c136c02e3004100b8c19ac02e30d2d00b8c26dc02e3056500b8c153402e30bd105f94018e00a60063846c8018e00ea006382788018e0df2006384048018e141e0063834e8018e077a07088009c32b400270ba30009c3554002706550009c2ea40027084d0009c0f24002703c50009c2e94002703c10009c0efc002706a30009c2e84002701910009c26cc002706670009c0bf400270d3d0009c0be4002705510009c1c2c002709c10009c2fc4002706a50009c004c00c7083f0031c07d400c70d070031c267c00c7099d0031c153400c70d030031c0b4c00c707d90031c0ee400c702c90031c017400c70bc10031c0f4400c701730031c05c400c703db0031c314c1759) (ReplayFast.packedGroup 3 0xba300eec195403bb037500eec21fc03bb01d300eec152c03bb0bd500eec02bc03b900398656800e61746003980e9800e617420039803f800e60dae00398029800e61a8e0039835a800e60cd600398444800e60786003981e3800e60ce600398321800e6136600398338800e60cc20039832a800e61752003981e4800e6078a003985d2800e60782003981df800e600c600398696800e60d820039826d800e60a96003982b2800e607a2003980ba800e60d8e003982a6800e615ce003985cf800e6100e00398025800e60ada0039801c8107a02070d3d0081c0644020700130081c351c0207036f0081c074c02070cad0081c0f24020703c50081c2e94020703c10081c0efc020706a30081c2e8c0207))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xab80ed802ae03b200ab85cf802ae107200ab8381802ae015600f98174803e6056200f981e8803e60ae200f9807c8347203bb0cad00eec0f2403bb03c500eec2e9403bb03c100eec154403bb0d3d00eec355403bb03bf00eec1a8c03bb019100eec004c03bb0d4700eec016403bb010300eec2ebc03bb0c1100eec00e403bb02f900eec0dbc03bb) (ReplayFast.packedGroup 1 0x2ae059200ab835a802ae00fe00ab85d1802ae195a00ab8339802ae0cce00ab85d4802ae079200ab81e2802ae078600ab81e3802ae15ce))))
def a1 : List (Nat × Nat) := [(9,0x3901c20c005682a013c071), (28,0x1c507f03f41c80e006002040e203e014808003e011), (44,0x38a0fe07c83801800ad04c820404201f), (49,0x5d008881b80bc03e01800bc05202000f804401c004), (85,0x2aa07141fc0fd07c83901800b7057829c0e203f014808003e011), (129,0x72030015a0a804f0264122071), (184,0xe283f81c80e1060026410206e02800f8060029010007c02200e), (233,0xaaa0fe0700300102071), (238,0x72030015c0ad0540278132071)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x54b0055c028c015500f9817c803e6195a00f985d1803e60caa00f985d4803e6131600f98421803e60cce00f9817e803e613e600f98542803e61a9e00f9845382afa01570cad0055c0f24015703c50055c2e9401570d3d0055c0be401570ba30055c3554015706550055c004c01570ba90055c210c01570a650055c15340157098b0055c2e7c015703170055c2e84015706710055c0f04015705510055c0efc01570c370055c0f0c015703c70055c152c015707e50055c1924015709830055c00e4015700ab007cc1a9401f300f900c8c2ebc0323091f00c8c1a9c0323002300c8c18740323095500c8c327c0323007500c8c024c032300ff00c8c241c032304e100c8c2a0c0323057d02c4403e6195a00f981e4803e6078a00f985d2803e6078200f981df803e6015600f98352803e61a7a00f9817c803e61aaa00f985d1803e6174200f98338803e6002600f9801c803e6186e00f982a5803e6130600f9832a803e6175200f98421803e614ca00f984c5803e60cce00f98387803e6107a00f98161803e60cd600f9817e803e6129e00f98455803e601f2019185e0806461aba019186af806461956019181d0806460e72019186548064612120838807cc32b401f303c9007cc0f1401f30ba5007cc192401f307e5007cc152c01f303c1007cc154401f3054d007cc0c8c01f30b9f007cc0c5c01f303bf007cc30dc01f3064f007cc33e401f305b1007cc1efc01f306ff007cc01dc01f3007d007cc027c01f302f1007cc2f6c01f308af007cc121401f302f50635402ae1a7a00ab817c802ae1aaa00ab8656802ae174600ab85d0802ae0ce200ab8009802ae007200ab861b802ae079200ab81e2802ae174a00ab82a5802ae130600ab832a802ae175200ab8421802ae14ca00ab8324802ae0fca00ab81e0802ae0aa200ab82a6802ae064600ab84c5802ae173e00ab818b802ae0cce00ab8387802ae107a00ab8330802ae059a00ab81e1802ae078e00ab8055803e6175e00f98011803e60c3a00f983df803e600ea00f9803e803e6012600f98178803e60c1a00f98044803e6090a00f981ef803e60b1200f9815d803e6066200f98380803e6107600f981f8803e6053200f981c4803e60a9e00f986af803e6151600f9864e82c9a01570ba30055c2e8401570c370055c32b4015703c90055c0f1401570ba50055c152c015709830055c1924015707e50055c0f04015705510055c1534015703230055c199c01570ba90055c1c3c015706730055c19ac015706550055c0bf4015708ab0055c073c015706ff0055c0abc015701810055c256c015703df0055c0ac4015703ab0055c03fc01570a710055c11d4015709550055c04840157007d0055c02440157002b0055c170c015709b90055c16cc0157056f0055c0fd409e9003985d1800e617420039861b800e6195a003981e4800e6078a003985d2800e60a96003984c1800e60caa003985d4800e6108600398532800e60a9a00398333800e605fa003981e0800e60aa2003981df800e614c600398352800e6007200ab85d7802ae0d4e00ab8162802ae156e0696801cc2ea400730cad001cc2e8c00730667001cc1954007302fd001cc229c00730a63001cc1c3c0073083d001cc30dc007309c1001cc0744007306d3001cc33ec00730c5d001cc1bfc0073047d001cc10bc0073033f038e4004e1746001386568004e1aaa001383358004e0cce001385d48004e17420013869e8004e05f2001381e48004e078a001385d28004e0782001382a88004e077e001383518004e032200138009800e61a8e003980e9800e611120039807c800e60d4a003980ba800e602f60039801c802ae05a600ab8081802ae0a9600ab84cf802ae13e200ab85d7802ae05a200ab80f5802ae11ce00ab8434802ae007e00ab8032802ae059200ab80558079e0f22054c8081c0b4c020703a10081c32b4020703c90081c0f1402070ba50081c0f04020703bf0081c1a8c020700a70081c2f7402070b9f0081c0db40207035b0081c1304020708390081c0a3402070a410081c0e6c09110039869e800e6032200398009800e602f6003986aa800e601f2003980ba800e61a8e00398656800e60792003981e2800e6174a003981e0800e6077e00398351800e6174600398333800e60caa003985d4800e605fa0039817c800e60aa200398081800e6007201e785d78079e115601e780fa8079e133a01e785ec8079e03ba049080bdc30dc02f70a2300bdc2e4402f7017b05c74077603ea01dd817e80776195a01dd85d180776074201dd864c807760cee01dd838b80776046601dd81188077603c201dd820c8118a02070cad0081c0f24020703c50081c2e94020703c10081c1544020707e50081405d6195a017581e4805d6078a017584a781f2202070cad0081c0f24020703c50081c2e940207054b0081c0f04020703bf0081c1a9402070ba10081c1a8c02070ba30081c19ac020701d30081c2224020708c50081c0f0c020703c70081c19cc020706430081c26cc020706610081c1954020704090081c040c02eb03d100bac05d403bb03f300eec2e5c03bb084900eec15dc03bb007b00eec1b0403bb04db00eec242c03bb002f04e34040e195a010381e48040e078a010385d28040e0a96010385d08040e0782010381df8040e0d46010385d18040e0cd6010384448040e0ce6010383308040e0786010381e38040e174e010384df8040e00f60103837c8040e0de6010383408040e0ae2010380388107a01f30d55007cc2e8401f30cad007cc0f2401f303c5007cc2e9401f303c1007cc0efc01f306a3007cc2e8c01f3066b007cc34f401f30191007cc004c01f301d3007cc222401f30d47007cc26cc01f30667007cc2ea401f302f9007cc154401f30059007cc040c01f30baf007cc304401f3007f007cc1ad401f306d7007cc014c01f30039007cc0b4c01f301dd007cc27c401f301eb007cc21a401f300ab007cc153401f30bcd007cc0a1c01f3072f007cc130401f302bf007cc20e401f30669007cc1c6c15c9) (ReplayFast.packedGroup 3 0x20d81b88083606b6020d81098083617e6020d8106808d60fbe0235839982d3203cf0ba300f3c32b403cf0ba900f3c298c03cf065500f3c20f403cf066700f3c0bf403cf03c900f3c0f1403cf0ba500f3c0f0403cf03bf00f3c30dc03cf02c500f3c1a5c03cf090500f3c2b8c12f9019185d480646195a019185d1806460cce0191832a8064605fa019184538064614c60191838780646107a0191861b806461382019180e8806460da60191867d80646120a0191837f8064608fa0191821780646067e071c8055c004c01570cad0055c2e8c01570d550055c195401570ba90055c34f4015702f90055c0f24015703c50055c2e94015708430055c262c01570a650055c2e7c0157054d0055c03e40157))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x20d82a880836077e020d853180836114e020d835280836064a020d80c880836175e020d848f808360046020d80f3808360d4e020d8473808360ef2020d82e2808360a9a020d801f8083600ca020d8165808360622020d81648083600b6020d851c808360d3a020d81de808360e12020d820f808360776020d80368083600e2020d85cf808360f16) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x20d81e3808361aaa020d85d0808360ce6020d8055808360c86020d8009808360ce2020d8335808360cce020d832a808361752020d817e808361a7a020d817c808360782) (ReplayFast.packedGroup 0 0x20d8656808360792020d81e280836174a020d83f2808360a96020d85d1808360786))))))
def a2 : List (Nat × Nat) := [(9,0x1c80c005682a013c071), (28,0x7142000ff07203841800ae054027c0a003e), (85,0x1fe0e406002b4150071), (124,0xe283fc1c80c0057827c102071), (129,0x7142000fe07e83e41c80c0056827807e02f), (186,0x38a0c00568278130021), (189,0x1fc0fc0700300102071), (200,0x1c508003901c20c005702a013e091), (238,0x38a10007e83e41800af0568274122089), (243,0x1c508003f81c80e1060027c042011), (262,0x7203841800ae05682a00e203e)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5b81698016e0366005b80e98016e0c9e005b80d88016e0d4a005b81928016e037a005b85d78016e123e005b867e8016e11ce005b801f8016e00ca005b85638016e0946005b80e38016e08de005b815d8016e0f0a005b83248016e00b6020d80d680eea037b0cad00dec0f24037b03c500dec2e94037b03c100dec0efc037b01b100dec1a94037b0d3d00dec02ac037b02f900dec3554037b001300dec02dc037b02d300dec06cc037b017b00dec351c037b03a100dec3414037b07e500dec152c037b0ba300dec199c037b0ba900dec1c3c037b065500dec20f4037b02c300dec2e84037b067100dec1984037b055100dec30dc037b03c300dec0f1c037b023700dec1534037b068f00dec1924037b00a300dec0f44037b0b8f00dec2e7c037b056500dec21f4037b04c100dec0f2c037b0bdb00dec20e4037b000900dec0f7c037b058900dec2444037b0a8701f840026001201bd807f806f60e8a01bd8033811d203630d3d00d8c02ac036302f900d8c35540363001300d8c02dc036302d300d8c06cc0363017b00d8c0dd403630d4700d8c0e84036301d300d8c32b4036303c900d8c0f1403630ba500d8c1f940363054b00d8c2e8c0363066700d8c2ea40363070f00d8c19540363083d00d8c2e840363067100d8c0f04036303bf00d8c30dc0363036f00d8c21e403630a0d00d8c0b14036301cf00d8c06c4037b06a100dec2ebc037b048d00dec11bc037b0ad700dec20ec037b085900dec244c037b069300dec1534037b028b00dec2cbc037b0c59041c406ce195a01b381e4806ce078a01b385d2806ce0fca01b382a5806ce174601b38333806ce175201b38387806ce0caa01b3841e806ce174201b38338806ce05fa01b381e0806ce0aa201b381df806ce14c601b38453806ce032201b38567806ce0d4a01b385d7806ce123e01b38350806ce0d2e01b38192806ce004601b38184806ce0cda01b3837d806ce0b4e01b38027806ce00ca01b3816d806ce057601b38253806ce08de01b3816f806ce057e01b38264806ce0cc601b3818d806ce002e01b3830781622016f0cad005bc0f24016f03c5005bc2e94016f07e5005bc152c016f0ba3005bc0f0c016f03c7005bc3554016f0ba1005bc19cc016f00ab005bc190c016f0013005bc19c4016f0661005bc19ac016f0655005bc34f4016f02f9005bc0f04016f0551005bc0efc016f020d005bc351c016f01d3005bc05ec016f064f005bc08d4016f06a5005bc02dc03670baf00d9c247c036701b300dec1534037b064900dec1a9c037b061d00dec09e4037b095500dec327c037b091900dec0f7c037b02e700dec2e3c037b054f00dec0bc4037b012d00dec1f84037b024f01f8406ce174601b38656806ce0cd601b385d0806ce0c9e01b38338806ce0caa01b381e4806ce078a01b38109806ce173e01b380d9806f60ef201bd82e2806f600da01bd802d8107a036703a100d9c32b403670ba300d9c199c03670ba900d9c1c3c0367065500d9c20f4036703c900d9c0f1403670ba500d9c0f04036703bf00d9c0b140367069700d9c33f4036706df00d9c1a14036701bd00d9c06cc052b0677014ac16e4107500b78656802de079200b781e2802de174a00b781e0802de0aa200b781df802de046a00b78352802de064a00b785d1802de1aaa00b78335802de174200b782a5802de1a7a00b78055802de041a00b780e9802de0c9e00b780bd802de1a8e00b781d0802de1a0a00b783f2802de078600b781e3802de0ce600b78321802de0cce00b785d4802de002600b78387802de058600b78338802de0cc200b7832a802de05fa00b7817d802de05f200b7861b802de129e00b78455802de046e00b782a6802de0c9200b785ef802de0b6200b7867c802de00f200b7803b802de00fa00b7805e802de0dfe00b78457802de17b600b78184802de04f200b781ef802de0b1200b782ff802de016e029585cf80a5601760295826080a5611da0295841c80a5612220295827d80a5607e20295816d80a5611b6054e813cc002404f300ff04aa408de0742023781b6808de046e0279841d809e604a20279825d809e6051a0279841c809e6053a09168128c11e40b21023781b6808de0742023785d4808de0e1e0237841e808de0bea02378147808de1226023781bd808de091202378654808de072e04508109c10ec042704310109c0d6c04270213011bc17cc046f06fd041d408d6174602358656808d61aaa02358335808d61742023581e4808d6078a023585d2808d60a960235869e808d6015602358106808d603a602358327808d602f6023586a3808d60742023583f2808d60786023581e3808d60ce602358321808d60cce023585d4808d6002602358387808d60caa0235817e808d605f2023581e0808d60aa20235861b808d606de0235811a808de175e0237811b809460dae025185f28094600ea025182a68094609e20251837c809460f4e025180d38094605920251820f8094607760251845b8094600da0251833b809460b22025185cf8094604a20b3e811bc32b4046f03c9011bc0f14046f0d55011bc0bf4046f0ba9011bc2e8c046f0655011bc199c046f066b011bc004c046f03c3011bc0f1c046f0ba1011bc19cc046f00ab011bc190c046f0d3d011bc0834046f01d3011bc2e94046f054b011bc193c046f0235011bc2ebc046f0d47011bc0dbc046f017b011bc0dd4046f03a1011bc1f94046f070f011bc0be4046f03c1011bc1544046f03bf011bc1024046f02c5011bc310c046f0cfd011bc0fcc046f0b97011bc2124046f0577011bc01f4046f0237013cc153404f304af013cc183404f304c1013cc0f7c04f30839013cc095c04f302790231408de0742023785d4808de107a0237821d808de0dbe0237856b808de10760237814782b0a046b0cad011ac0f24046b03c5011ac2e94046b07e5011ac152c046b070f011ac0f04046b0551011ac30dc046b0ba3011ac22ac046b01cf011ac1bfc046b02af011ac0604046b0937011ac0f7c046b005b011ac03fc12a9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1d104ce406c600b601b18055806c6195a01b185d1806c61aaa01b1832a806c6175201b18009806c6107a01b18333806c605fa01b1869e806c605f201b185fa806c61a8e01b180bd806c6074201b181b7806c606ea01b1805b806c604ae01b1825d806c608c601b181cc806c6045a01b18114806c6107201b1836482142016f036f005bc0e84016f0d3d005bc0be4016f0cad005bc30dc016f0ba3005bc19dc016f0591005bc12dc016f025b042c4016e0156005b86568016e1746005b86aa8016e0cce005b85d48016e0026005b83878016e0caa005b841e8016e0cd6005b85d08016e1a7a005b817c8016e0792005b81e28016e174a005b81e08016e0aa2005b81df8016e0a96005b83f28016e016e) (ReplayFast.packedGroup 2 0x5cc01fc01730325005cc32b401730ba3005cc2e8401730671005cc2ea4017303c9005cc0f7c01730677005cc03fc0173053d005cc0b6c017306fb005cc02e40ca101bd85d1806f6078601bd81e3806f6081201bd82bd806f60d3e01bd869f806f6172201bd80b982e2a0367))))
def a3 : List (Nat × Nat) := [(4,0x388184092030014809803a019), (45,0x1c80c005702b4150071), (91,0x1c507e83e41c80c806002b4150099), (92,0x38a10007e83841bc0c806001c405202000c8050022008), (216,0x1c80c005682a0132071), (217,0xe4070835019e0c505782b413e091), (222,0x1fc0fc06002040e2011), (265,0x7141fa0f906a02ec16e09f), (283,0x7142000fd07c83c01c80e006a02dc15a0a804f8260122084), (296,0x8003e41e80f007203801ac0d406402e0150098), (316,0xe206e02480f806002f014809803200e)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8d8046802ae175e00ab83a7802ae124200ab830e802ae184e00ab803d802ae16ba00ab844b802ae0d4200ab85ad83072011b03d90046c0f54011b08550046c2944011b09670046c32b4011b03c90046c0f14011b0ba50046c0f04011b03bf0046c234c011b050b0046c2e8c011b03c30046c016c011b03ef0046c1ac4011b03d30046c0c8c011b03d70046c30dc011b008d0055c30740157018b0055c0754015704c30055c217c015707c70055c2014015702090055c082c0c0d008d842a8023600b6008d83588023607b2008d81b8802360866008d81ea8023607a6008d85448023603ae008d82108023617de008d841d802361106008d863b80236054a008d81488023603fe008d8100802360422008d81fd80236038a008d81c2802360e06008d84ad802360952008d84b18023608a6008d81b1802360342008d80ce8106a00ff0cad003fc0f2400ff03c5003fc2e9400ff03c1003fc0efc00ff06a3003fc152c00ff0ba3003fc0f0c00ff0d3d003fc0be400ff005b003fc0fbc00ff002d003fc30dc00ff0013003fc0f1c00ff0409003fc15ec00ff08d3003fc1cdc00ff0967003fc2e5400ff033d003fc0f4c00ff05a1003fc1b3400ff03d7003fc2e6c00ff069d003fc0ef400ff06d1003fc2ec400ff0bab003fc154400ff02d9003fc19f400ff007f0046c2ebc011b074f0046c2484011b0bed0046c14e4011b0c270046c1d84011b06f30046c175c011b08970046c107c011b042b0046c01ac011b00fb03a6401fe06ee007f8656801fe0792007f81e2801fe174a007f81e0801fe077e007f8351801fe0a96007f8016801fe11a6007f81e9801fe0646007f8366801fe07b2007f81eb801fe07aa007f85d1801fe198a007f8663801fe0d42007f865d801fe04a6007f863b801fe06d6007f81a7801fe134e007f80eb801fe0086007f82cf801fe0e3e007f8230801fe07be007f8388801fe0576007f8157801fe0202007f826f801fe00d6007f823a801fe09da007f8168801fe058e0652802dc0f6400b703d5002dc210c00b7026d05284004e1a7a0013817c8004e195a001381e48004e078a001385d28004e0782001382a88004e077e001385d18004e0786001381e38004e1aaa0013817e8004e1742001385d48004e0caa001383338004e0cd6001383398004e0ce2001380098016e107a005b83878016e0156005b83218016e00b6007f8167801fe0362007f8352801fe0172007f86a3801fe03a6007f80bd801fe0742007f81ba801fe046a007f85d7801fe123e007f803f802360aea008d811c8023604ba008d82a680236010e008d81698023613e2008d867e8023603d6008d835e8023610d2008d801f8023600ca008d8164802360516008d83c2802360582008d815d81aba010f0cad0043c0f24010f03c50043c2e94010f02fd0043c2ea4010f0ba30043c1954010f06670043c0dd4010f02350043c0974010f054d0043c093c010f02d50043c1624010f0ba10043c19ac010f0baf0043c15d4010f0d050043c0f04010f03bf0043c1a94010f03250043c1c3c010f083d0043c0f0c010f03c70043c1984010f03e70043c053c010f06bd0043c00fc010f00650043c0234010f028b0043c0a54010f01c70043c083c010f0b9f0043c0c5c010f0a830043c0eec010f02250043c2144010f022b0043c08bc010f022d0043c1f84010f02f10043c021c042b063d010ac0aec042b02c902294083e06ea020f81d08083e1752020f82188083e03be020f810a8083e1416020f82608083e041e02e9843480ba60f7a02e9828d820e2052b0cad014ac0f24052b03c5014ac2e94052b054d014ac0f04052b03bf014ac1a94052b0325014ac2e8c052b0667014ac2ea4052b070f014ac1954052b083d014ac19ac052b02fd014ac2354052b0ac1014ac0854052b0851014ac2e7c052b022b014ac08bc052b022d014ac0c5c052b07e1014ac2a0c052b02f1014ac0eec052b0087014ac18f4052b02bb014ac0b2408a5028b865680a2e0792028b81e280a2e175e028b85d280a2e0782028b81df80a2e0d4a028b819280a2e0d42028b825180a2e157a028b856380a2e0f02028b810a82e7a029f025d00a7c093c029f0cad00a7c0f24029f03c500a7c2ebc029f03a100a7c1c3c029f083d00a7c2e94029f03c100a7c0efc029f02c500a7c327c029f069700a7c33f4029f0b8f00a7c2b04029f021500a7c2144029f0b9f00a7c08ac029f022d00a7c118c029f07e100a7c0d7c029f02f100a7c1d2c029f083b00a7c1524029f094d00a7c0e04029f014f0145c1414051700b30145c0b7c051704550145c0afc0a59025d81d080976042e025d82c5809760bea025d84378097611de025d841d8097604ba04a28127c0e84049f06c90127c2b44049f08390127c244410750239803f808e606ea02398656808e60792023981e2808e6174a023981e0808e6077e02398352808e6064a023985d0808e605fa023985d1808e607be0239833b808e601fe0239864c808e605060239825b808e60472024f834b8093e1616024f816382432046b0375011ac0e84046b0ba9011ac20fc046b0cad011ac2e8c046b0655011ac20f4046b0667011ac0bf4046b08ab011ac07d4046b0a4f011ac0834046b0677011ac1dd4046b0851011ac1b24046b0ad1011ac20e4046b0911041d4083606ea020d80c6808360506020d825b80836086a020d812d808360ed20512805cc32b4017303c9005cc0f1401730ba5005cc0f0401730551005cc0efc017301b1005cc1a9401730325005cc016c017300ab005cc2e8c01730d55005cc199c01730ba9005cc004c0173070f005cc19540173083d005cc2e8401730671005cc0bf401730d3d005cc0be4017303c3005cc229c017301b3005cc2ebc0173091f005cc01fc017301e7005cc06f401730ae3005cc1a8401730309005cc02e4041b02d50106c1624041b00170106c1314041b056b0106c23d4041b004f0106c0b6c041b02bb0106c129c041b02df0106c27e4041b06630106c2e7c041b02bf0106c08540965) (ReplayFast.packedGroup 3 0x3bf0046c234c011b07370046c0f64011b03710046c1a8c011b06cd0046c0f5c011b0a5b0046c1ff4011b06a10046c010c011b09310046c2e1c011b0ce30046c0fbc011b01170046c00b4011b00ef0046c17e4011b007b0046c05a4011b06f90046c025c0761007f861b801fe0026007f85d1801fe0786007f81e3801fe0812007f82bd801fe195a007f81e4801fe078a007f85d2801fe0782007f81df801fe11a6007f839b801fe07a6007f82d0801fe0aa2007f8191801fe0d46007f8366801fe07b2007f81ea801fe0a96007f85cd801fe0d3a007f81de801fe1756007f869e801fe05f2007f84b3801fe172a007f819e801fe00b6007f81f7801fe005a007f803f8023610aa008d85288023605da))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7f861b801fe0026007f83e5801fe1756007f869e801fe0aa2007f8204801fe0af6007f8469801fe0e6e007f803f802360bd6008d860280236025e008d80b780236011a009785d78025e1a96009783af81a92011b0ba30046c0f0c011b03c70046c1024011b057b0046c30dc011b05eb0046c32b4011b03c90046c0f14011b0ba50046c0f04011b) (ReplayFast.packedGroup 1 0x1fe195a007f81e4801fe078a007f85d2801fe0a96007f81e0801fe077e007f8351801fe1746007f81e1801fe078e))))
def a4 : List (Nat × Nat) := [(9,0xe406002b4150071), (45,0x38810007f83901c20cf), (63,0xe203901c20c005702b415009e), (67,0x2aa07142000fe07e83e41c80e0064830015e0ad04f82600dc05001f00c0052008), (167,0x36c84001fc0fd07c83901c00d4067832418a0c005e02bc13e09804802100dc05e027813407c021), (262,0x2000fe07e83d019a0c505d02c015a091), (282,0x7142000fe07e83e41c80c005782b413e091), (295,0x8003f41f20e406a032c1920bc), (302,0x8003f41f20e006a033c1920c506002f016e0af04f8260120084), (325,0x55408c03801bc0d406002bc13e09c04c024011c08402800dc0600290100038010004)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3c5004bc2e94012f03c1004bc0efc012f0c37004bc0f0c012f03c7004bc1024012f057b004bc2404012f0ca3004bc060c012f06a1004bc1cdc012f09bb004bc037411b5008d8656802361742008d85d180236186e008d85cc802360cca008d81e180236078e008d8368802360cc2008d833e80236005a008d84c1802360ce6008d8335802360caa008d85d4802361762008d85d5802360792008d81e280236174a008d86798023619e2008d82a68023613020b808020c01fc008302fd0020c32b400830ba30020c195400830ba90020c199c008308ab0020c211c008308430020c0bdc008303c90020c0f1400830ba50020c0f04008303bf0020c004c00830c370020c01c400830b990020c326c00830ba10020c1994008303c30020c0f1c008306a30020c1b44008306610020c19f40083054b0020c00b4008309830020c19cc0083066b0020c0f2c008307cb0020c2eac00830d3d0020c0be4008300e90020c05e400830b8d0020c1ee4008302d30020c268c008303b30020c0104011b0c3b0046c1a94011b0ac90046c292c011b00d70046c01ec011b03df0046c0fc4011b008d004bc24b4012f02d1004bc08cc17b10041803f80106175200418421801061746004181e180106078e0041861b801060026004183e580106195a0041832a80106108e0041869e8010605f20041817b8010600e2004185cc8010602f2004183dc8010605a600418074801060cce004183858010605fa00418455801060792004181e280106174a004181e080106077e0041864d801060d460041836880106174200418330801060cfa004182a580106005a004184c1801060ce600418335801061756004183508010618ae004181958010600f6004180468010605a2004181ff801060566004180c2801060c760041802080f82011b0cad0046c0f24011b03c50046c2e94011b054b0046c30dc011b0b850046c2ec4011b0ba30046c0f0c011b03c70046c1024011b04f10046c2664011b06490046c26041701007185d1801c60786007181e3801c6195a007181e4801c6078a007185d2801c60782007181df801c60d460071861b801c6002600718368801c600fe007185d0801c60cc20071833e801c60a96007184c1801c60caa007185d4801c617560071869e801c605f2007182a8801c60812007182bd801c6109a00718046801c60bd600718057801c600e2009785d78025e16f2009783a782dd200e300af0038c2ea400e30cad0038c2e8c00e306550038c213400e303c30038c0f1c00e30c370038c1b4400e30ba10038c198400e3067d0038c00b400e309830038c286c00e3066b0038c199c00e302fd0038c2ec400e30bab0038c0f2400e303c50038c2e9400e303c10038c0efc00e304090038c15ec00e3094f0038c2fc400e309c10038c1a9400e306a10038c262400e30cef0038c302400e303090038c015c00e300550038c01ec00e30b810038c0cac00e30aad0038c1be400e305e90038c010400e30071004bc0c1c012f03e3004bc198c012f027d004bc0a7c012f02df02234023600fe008d85d480236195a008d85d1802360caa008d8426802360786008d81e3802360792008d81e280236174a008d81e080236077e008d835180236186e008d8009802360da2008d85d0802360cc2008d833e802360a96008d84c1802361756008d869e8023605f2008d82a880236011a009785d78025e16f2009783a78025e16ea009781698025e014e009784ca82e02011b0ba90046c32b4011b0ba30046c1954011b084d0046c0f0c011b03c70046c30dc011b06d10046c2e84011b06610046c19f4011b002d0046c260c011b066b0046c199c011b02fd0046c2eac011b03c90046c0f14011b0ba50046c0f04011b03bf0046c253c011b0bf10046c2704011b06a50046c1a84011b03250046c33bc011b0b810046c2654011b09810046c0b4c011b09870046c0c6417ad007f8656801fe0792007f81e2801fe174a007f82a5801fe0782007f81df801fe0d46007f85d1801fe0786007f81e3801fe186e007f8009801fe0f96007f85d5801fe1a7a007f8166801fe0aa2007f8204801fe0af6007f81e9801fe07ae007f8366801fe0b42007f803f802361732008d849380236011a009782f58025e17ce009785f08025e01e2009782de8025e0742009785d78025e091a009783a78025e003e0097860c8025e17da009785f78025e1662009782eb8025e117a009783508025e0b360097840982c62011b00130046c30dc011b0b990046c249c011b03d90046c0dc4011b0cad0046c0f24011b03c50046c2e94011b03d30046c1684011b06cd0046c0f5c011b03d50046c152c011b06d10046c2e14011b0bab0046c34f4011b02f90046c0f04011b05510046c0efc011b0ba30046c0f0c011b03c70046c1024011b057b0046c0bfc011b008d004bc2ebc012f074f004bc007c012f0097005cc17a4017300ab005cc2604017303ef005cc22c4017300c7005cc34540173006b0562402ae053600ab8656802ae079200ab81e2802ae174a00ab81e0802ae077e00ab85d1802ae078600ab81e3802ae05b200ab81d3802ae116600ab846f802ae0a3e00ab8350802ae0f2603e4804bc30dc012f06d1004bc2eac012f0ba3004bc0f0c012f03c7004bc18fc012f0b87004bc0bdc012f0927004bc0be4012f0cad004bc0f24012f03c5004bc2e94012f03c1004bc0efc012f0179004bc2e34012f0b53004bc1fd4012f0bed004bc210c012f00ed01f7402360d62008d8493802360d9a008d81ec8023607ae008d81ea8023607a6008d861b802360da2008d85d1802360786008d81e3802360f96008d85d8802361756008d817c80236195a008d81e480236078a008d8204802360af6008d815b802360b7a008d839b8023602f2008d82f4802361486008d814d802360c7e008d85df802360c66008d831a802360bde008d81f580236011a009784118025e07de009780168025e080e05ce8046c1d5c011b09170046c0f8c011b02910046c01bc011b04810046c0bb40851) (ReplayFast.packedGroup 3 0x4180468010605a2004185d4801061086004185d080106174600418332801060786004181e3801060da200418330801060cfa0041801680106130600418335801060cce0041832a8010605fa004185d5801060812004182bd8010611560041838580106008200a782f48029e06ea00a784f68029e05a600a784d18029e14ea00a7804b8029e0d4a00a785ec8029e092200a785648029e034600a7803d8029e0df200a781658029e0f6200a7820d8029e10da00a781418029e06ca00a7833b8029e0e9200a784e48029e138600a781198029e107600a780fd81092012f0ba9004bc0bf4012f0cad004bc2e8c012f0655004bc29d4012f0667004bc1c2c012f08ab004bc2e84012f0665004bc0f24012f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4185d2801060782004181df8010600260041861b8010600e2004185cc801061936004182a5801060d460041869e8010605f2004182a880106011a004183a780106195a004181e480106078a004185d2801060782004182a8801061a7a0041817c801060026004181df801060d46004182a58010600fe0041803880106186e004185cc801061936) (ReplayFast.packedGroup 0 0x41803f80106195a004181e480106078a))))
def a5 : List (Nat × Nat) := [(32,0x3fc1c80c005702b415009e), (56,0x3901c20c005702b415009e), (63,0x7101c80c005702b415009e), (70,0xe284001fe0e407003000e003001780a404001f), (75,0x7142c00ff07e83901800b0056826412208103801840bc020), (85,0x1c082000ff07e83801aa0c005e02ec0c203e01d807c02200e)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9fb003fc01fc015f05eb0057c2fcc015f00af005cc02e401af03ef006bc008401af00ef006bc035c01db06a50076c247c01db0a490076c1f6401db06270076c2ecc01db05630076c1a2c01db01370076c2b6401db00530076c01ac01db031d0076c13b401db03e50076c24bc179100d780778035e004200d785d18035e078600d781e38035e081200d786568035e079200d781e28035e174a00d781e08035e077e00d784748035e0d9a00d781ec8035e07ae00d784388035e0d4200d7851e8035e00a600d7806b803b605a200ed8005803b6102600ed85e5803b60f1a00ed81f2803b605be00ed81418256201af0cad006bc0f2401af03c5006bc2e9401af03c1006bc0efc01af0871006bc1a8401af0ba3006bc0f0c01af03c7006bc102401af08e9006bc1b3401af03d7006bc0f5401af0a97006bc354c01af0621006bc0f9401af02d7006bc0f7c01af0263006bc0a0c01af0c55006bc2f3c01af065f006bc0d9401af0367006bc0e1c01af0751006bc275401af017d0386402e6174600b981e1802e6078e00b9861b802e6002600b983e5802e61a7a00b98166802e6195a00b981e4802e6078a00b98020802e6059e00b985dd802e600fe00b985f9802e6081200b985d2802e6078200b981df802e60da200b98474802e607b200b980ef802e610c200b985d5802e60aa200b98283802e6166e00b98412802e6107e00b985a0802e607ca00b98168802e6017200d7848f834c201730cad005cc0f24017303c5005cc2e94017303c1005cc0efc017306a3005cc0aac01730445005cc0d5c01730ba3005cc0f0c017303c7005cc1024017308e9005cc0f6401730371005cc1b3401730871005cc2fbc017306a1005cc349c01730d0d005cc013c0173005306a8402be174600af81e1802be078e00af861b802be002600af83e5802be1a7a00af8166802be195a00af81e4802be078a00af8020802be059e00af85dd802be00fe00af85f9802be081200af82bd802be0bd600af85d2802be078200af81df802be0da200af8474802be07b200af81b8802be0d4600af8366802be07ae00af81ea802be07a600af85d5802be05f200af82a8802be05b200af8130802be074e00af82c7802be096e00af823f802be092a00af81f2802be041600af8436802be03b600af8053802be07de00af8010802be018200af8057802e6149200b983ec802e6176600b982b1802e606a600b98258802e600a600b98159822ea015f02cd0057c32b4015f03c90057c0f14015f02cf0057c2eec015f00210057c2e8c015f03c30057c0f1c015f04090057c2e94015f03c10057c0efc015f0c370057c1b44015f08e90057c0f64015f03710057c1b34015f04330057c0f5c015f03d50057c1f2c015f0bab0057c21c4015f036b0057c1054015f06a10057c07b4015f0d530057c28f4015f09390057c002c015f005302714029e174600a781e18029e078e00a782048029e195a00a781e48029e078a00a785d28029e078200a781df8029e186e00a780098029e0da200a781668029e008200a781678029e177600a784748029e07b200a780ef8029e10c200a783628029e175600a784348029e17de00a7848f834c200ff0ba3003fc0f0c00ff03c7003fc30dc00ff0013003fc1f2c00ff0409003fc32b400ff03c9003fc0f1400ff0ba5003fc0f0400ff03bf003fc1b4400ff02cd003fc010400ff02cf003fc2eec00ff08e9003fc27ec00ff03d9003fc077c00ff0861003fc1b1400ff03d5003fc0f4c00ff0bab003fc34f400ff02f9003fc259c00ff005b003fc214c00ff0b95003fc294400ff02e1003fc215400ff0071003fc01fc014f02d10053c20a4014f08110053c20e4014f01ff0053c0a8c0901007f8656801fe0792007f81e2801fe174a007f81e0801fe077e007f8351801fe1746007f81e1801fe07de007f8010801fe078e007f8204801fe11d2007f8366801fe07ae007f81e9801fe0aa2007f803f8029e0d4a00a7848f8029e0fb200a786978029e0ac600a780298157200ff0ba3003fc0f0c00ff0cad003fc0fbc00ff03d7003fc0f5400ff03c9003fc0f1400ff0ba5003fc0f0400ff03bf003fc21c400ff0d0b003fc094c00ff034f003fc309400ff02d7003fc031400ff03e5003fc0f7c00ff025f003fc086c182d00718429801c6150200718588801c6054604808020c32b4008303c90020c0f1400830ba50020c0f04008303bf0020c1a8c00830ba30020c0f0c008303c70020c30dc008300130020c1f2c00830d3d0020c152c0083007f0020c01c400830b990020c326c008300410053c2f9c014f0be10053c029c015f074f0057c32b4015f03c90057c0f14015f0ba50057c0f04015f03bf0057c1a8c015f054b0057c01fc015f00710057c004c015f0c370057c2e64015f0c9b0057c2e8c015f03c30057c0f1c015f07cb0057c34f4015f00410057c2f9c015f0be10057c029c015f02d10057c0e84015f04090057c15ec015f05eb0057c02bc01730ba1005cc00b401730983005cc19840173066b005cc199c01730655005cc2ea4017302fd005cc1b4401730bab005cc0be401730551005cc22ac01730a75005cc02e401af06a5006bc2f6401af0491006bc2b2401af0685006bc01ec01af0677006bc1be401af0233006bc08c401af02cb006bc106408c500b985d4802e605fa00b98656802e6174600b9832a802e614ea00b98333802e60e1600b98455802e6074200b981ba802e61a7a00b9817c802e6120200b980c1802e6016e00b981da802e604ae00b9827d802e6107200b9848b802e611de00b9814e811ca014f03a10053c32b4014f0ba10053c2e8c014f00130053c30dc014f0b990053c1994014f03c30053c0f1c014f06d10053c1984014f067d0053c00b4014f09830053c19cc014f066b0053c1954014f0bb10053c2eac014f0d3d0053c0be4014f03c90053c0f14014f0ba50053c0f04014f05510053c33cc014f0cf10053c1534014f0b810053c0db4014f04c10053c20e4014f028d0053c2454014f04bb0053c02dc04a1) (ReplayFast.packedGroup 3 0x6e1005cc0dac109500af81ec802be07aa00af8429802be14a200af81e9802be0d8a00af80ef802be00e200af81b8802be059a00af8656802be079200af81e2802be059e00af85dd802be10c200af8219802be174a00af81e0802be077e00af8351802be0fea00af81b6802be051200af8524802be0a1200af85d9802be040600af858a802be03de0800803fc2e8c00ff03c3003fc0f1c00ff0409003fc32b400ff03c9003fc0f1400ff0ba5003fc0f0400ff03bf003fc30dc00ff0013003fc1b4400ff02cd003fc010400ff02cf003fc2eec00ff08e9003fc0f6400ff01df003fc154400ff03d3003fc0c8c00ff0861003fc1a8c00ff06cd003fc1f2c00ff0bab003fc34f400ff02f9003fc15ec00ff))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xba50057c0f04015f03bf0057c1a8c015f06cd0057c0f5c015f03d50057c0f4c015f06d10057c2eac015f02f90057c2e8c015f03c30057c0f1c015f04090057c15ec015f08530057c01c4015f0a510057c0ad4015f02e10057c02bc01730737005cc05e4017300dd005cc17a401730627005cc20ac0173029b005cc02ac01730b87005cc07bc0173) (ReplayFast.packedGroup 1 0x15f0c370057c2e64015f03d90057c077c015f03710057c0b34015f0cad0057c0f24015f03c50057c0b3c015f0bbb0057c1b14015f))))
def a6 : List (Nat × Nat) := [(32,0x1c80c005702b415009e), (56,0x2000ff07202f81760b705782a811c037), (63,0x7101c80e106002b415009e), (83,0x3880fd07a039019e0c005682a014c09e), (87,0x7101fe0e4070030015e0ad04f02040e0029)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf848f8003e0d4a000f854f8003e1802000f85ab8003e002a000f82e38003e012a000f8034814fa001b0c370006c004c001b06d10006c2e8c001b03c30006c0f1c001b07cb0006c2eac001b0d3d0006c0be4001b0cad0006c0f24001b03c50006c2e94001b03c10006c1544001b03bf0006c1024001b057b0006c1a8c001b00410006c01fc001b0ba10006c2ea4001b06670006c19ac001b06610006c286c001b067d0006c20fc001b07070006c2224001b002f0006c2e64001b0c9b0006c0034001f05eb0007c2f9c001f0be10007c0e84001f000f0025c1a940097005d0025c2ebc00970d3b0025c0b44009709f10025c0b4c00970ac90025c02740097004b004bc2dfc012f04ad004bc189c012f03b9004bc1304012f02db004bc2b941071004b841f8012e186e004b85d88012e1756004b85e28012e178e004b81658012e03c6004b80f08012e1702004b81f18012e07c2004b80a68012e0096042c802ec32b400bb0ba3002ec199c00bb0655002ec2ea400bb02fd002ec07d400bb099d002ec22ac00bb0bd9002ec07740921000f85d18003e0786000f81e38003e186e000f80098003e0f96000f869e8003e005e000f85cc8003e195a000f81e48003e078a000f85d28003e0782000f82a88003e0082000f803f8003e001a000f85f38003e17c2000f81d08003e06ea000f85d48003e0cce000f83838003e107e000f832a8003e05fa000f817c8003e016e000f81b78003e04ae000f81278003e10fe000f82318003e0452000f811680902001b0cad0006c0f24001b03c50006c2e94001b03c10006c0efc001b0c370006c2e64001b0c9b0006c2e84001b0ba30006c1994001b06a30006c2eac001b066b0006c2224001b03c30006c0f1c001b06d10006c1984001b067d0006c199c001b06550006c2ea4001b02fd0006c2e6c001b069d0006c0ef4001b02f90006c2b4c001b08470006c2e04001b09eb0006c2dfc001b0bcd0006c0c5c001b07a30006c0154001b008f0006c0224001b02b10006c0034001f0b7b0007c07d4001f08ab0007c0174001f0bd90007c1a94001f02af0007c1c5c001f05370007c036407bd000d861b800361756000d85d0800361746000d8656800360cd6000d8444800360786000d81e3800360da2000d8330800360cfa000d85c0800360f46000d804e8003600a6000d818b800360792000d81e280036174a000d81e080036077e000d8204800360af6000d8143800360016000d827180036001a000f835b8003e001e009783508025e0652009781f28025e192e05e88044c0c8c0113096d0044c107c0113005f004440176195a005d81e480176078a005d85d2801760782005d81df801760d46005d861b801761756005d85d0801761746005d8335801761112005d81e180176078e005d8368801760cc2005d833e801761732005d864d801761752005d832a8017605f2005d8569801761702005d84238017613d6005d85bf801760f46005d807b80176179a005d8333801760e0e005d817e8017603ea005d845580176012e005d848080176172a005d83508017607fe005d8074801760566078c8017c32b4005f03c90017c0f14005f0ba50017c0f04005f03bf0017c1a8c005f0c370017c004c005f0bab0017c01fc005f0ba10017c2e8c005f066b0017c2224005f03c30017c0f1c005f06d10017c1984005f067d0017c19cc005f06670017c1954005f0ba90017c0bf4005f00410017c0f2c005f0b830017c2124005f07cb0017c2ec4005f0d3d0017c0be4005f05510017c1024005f057b0017c229c005f084d0017c029c005f05eb0017c1ab4005f00af0017c1a94005f01750017c0174005f0baf0017c247c005f05550017c1f6c005f0d3b0017c317c005f02db0017c0b44005f07370017c27c4005f012f0017c0b4c005f0ac90017c188c005f0aeb0017c34b4005f08f10017c02c4005f002f005cc0ec4017303f1005cc2f2401730ae9005cc29ac0b11005d8656801760792005d81e280176174a005d81e080176077e005d82a8801761a7a005d861b801760026005d85d5801761746005d81e180176078e005d83e5801760da2005d80208017600fe005d817c80176014e005d8204801760af6005d82f5801760ce6005d85d0801761706005d8424801760d5a005d8057801760d4a005d85d4801760cce005d838380176107e005d8351801760cc2005d833e801760caa005d817e8017603ea005d8628801761a0e005d84e0801761a06005d85bf801760772005d83ec801760592005c8057c32b4015f0ba30057c1954015f0ba90057c2134015f06670057c0bf4015f08a70057c0f24015f03c50057c2e94015f03c10057c0efc015f06a30057c2e84015f066b0057c2224015f03c30057c0f1c015f06610057c19f4015f02f90057c30dc015f0bf10057c2a3c015f097b0057c2ebc015f0b790057c1a84015f01b90057c1f6c015f0bf30057c14f4015f0bd10057c0f94015f08f70057c005c015f01710057c34b4015f000b02714029e195a00a785d18029e0caa00a785d48029e109a00a783338029e05fa00a784538029e079200a781e28029e174a00a781e08029e077e00a783518029e186e00a785d58029e174200a783358029e111200a781e18029e078e00a783688029e0cc200a7833e8029e15a600a784f58029e1a5600a785c08029e16fe00a785e68029e0d4a00a7850c8029e0d4200a784e08029e0e6200a785d78029e05b60626803fc010400ff02cf003fc32b400ff03c9003fc0f1400ff0ba5003fc0f0400ff03bf003fc1a8c00ff0c37003fc004c00ff06d1003fc2e8c00ff03c3003fc0f1c00ff07cb003fc34f400ff02f9003fc0b3400ff0551003fc102400ff03d5003fc0f6400ff06cd003fc1b1400ff0bbb003fc077c00ff08e9003fc01fc014f0b990053c02bc014f0be70053c2f84014f03a10053c0db4014f04c10053c20e4014f01db0053c0a34014f00a7005cc25ac01730489005cc12ec017303ef005cc1bac017303df005cc17f4017302d1005cc014c0c41) (ReplayFast.packedGroup 3 0x57b0003c24f4000f05eb0003c003c000f0b990003c288c000f0be10003c16f4000f03a10003c0db4000f0baf0003c221c000f04c10003c20e4000f028d0003c1a4c000f04890003c12ec000f02db0003c0b9c000f039b0003c0f7c000f02030003c001c002b0609000ac0aec002b01a7000ac019c002b04a503524003e195a000f81e48003e078a000f85d28003e0a96000f83958003e07a6000f82d08003e0782000f82a88003e0646000f84178003e0ffe000f81ec8003e07ae000f81618003e186e000f83688003e1756000f81df8003e1746000f81e18003e078e000f82048003e0af6000f84698003e135a000f85da8003e10ea000f84528003e10b6000f839b8003e175e000f83a78003e1242))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xf81ab8003e0d12000f86068003e06aa000f82478003e0492000f80d28003e0f8e09648003c32b4000f03c90003c0f14000f0ba50003c152c000f000d0003c1acc000f04330003c0f64000f03d50003c0f4c000f0ba30003c0f0c000f03c70003c30dc000f00130003c1f2c000f0d3d0003c0be4000f03c10003c1544000f03bf0003c1024000f) (ReplayFast.packedGroup 0 0x3e0312))))
def a7 : List (Nat × Nat) := [(3,0x7101c80cf06002b815a0a8), (6,0xe406002b415009e), (7,0x2000fc07803bc1c80e106f03541760ad050024410c085), (68,0x15f8aa813605b00f806e032014807c014004)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3c90003c0f14000f0ba50003c0f04000f05510003c0efc000f04090003c0f54000f03d90003c1acc000f00070007c0b3c001f01df0007c2eec001f08e90007c003c002b0bf3000ac1cd4002b00150011c2e6400470be10011c2c84004703a10011c0db4004704c10011c20e4004701db0011c0a34004706930011c1224004702db0011c2164004702e70011c0e5c004706eb0011c1a94004704230011c0b44004702b5054c4005607a6001581eb800560026001585d1800560786001581e3800560812001582bd80056186e0015869e80056001a0015800380056001e001582f580056014a001583e580056059a00158656800560792001581e280056059e001585dd8005617e6001585d2800560782001581df800560da2001584748005607b2001580ef8005610c2001581b88005607aa00158161800561756001582a88005611a6001585da800561442001584528005613f60015835280056123e0015869b8005616360015800a8008e07de0023869c8008e05a20023849d8008e0556002381ab8008e083a002382ba8008e0b2a002383a08008e07ca0023802782f2a002b0cad000ac0f24002b03c5000ac2e94002b03c1000ac0efc002b03d5000ac2884002b06a5000ac0b0c002b08a5000ac0b34002b02cf000ac2eec002b03d7000ac2e8c002b0507000ac20fc002b0c67000ac2d0c002b0b41000ac34d4002b02c9000ac0b44002b041d000ac0f7c002b0741000ac01a41a51000f81ec8003e03be000f81b88003e0d66000f81ea8003e07a6000f817c8003e186e000f85d18003e0786000f81e38003e0812000f82bd8003e1182000f84298003e00e2000f85328003e14a2000f86328003e04e2000f80e68003e0e6e000f85cc8003e0dc2000f80bc8003e053605e88003c0f4c000f000d0003c2e8c000f03c30003c0f1c000f0c370003c004c000f07cb0003c2eac000f0d3d0003c32b4000f03c90003c0f14000f0ba50003c0f04000f05510003c0efc000f04090003c15ec000f054b0003c1684000f072b0003c001c001f03ef0007c003c002b0b99000ac0054004705eb0011c2f84004701170011c03c4004705bd0011c2ebc0047074f0011c221c004700230017c031c005f07650017c1714005f00750017c02f4005f079d02684005600260015861b80056195a001581e480056078a001585d2800560782001582a8800561a7a00158006800560a96001581e9800560b42001585d1800560786001580038005607de00158007800561732001583958005607ae00158161800561756001581df80056002a002f85d7800be091a002f83a7800be110e002f8011800be018e002f866f800be000a002f8390800be0dee002f80368308a002b072b000ac20bc002b07ff000ac0f64002b03d7000ac0f4c002b0c37000ac1b44002b0ba3000ac0f0c002b03c7000ac1f2c002b0bab000ac32b4002b03c9000ac0f14002b0ba5000ac0f04002b03bf000ac1024002b057b000ac0adc002b05bd000ac2fac002b0b69000ac21ac002b0be9000ac1cdc002b0309000ac05e4002b00dd000ac17a4002b0a43000ac14e4002b006d000ac0254002b05ab000ac1864002b0a9f000ac0144002b05cb000ac1db40a85000f83958003e07b2000f81b88003e07a6000f81918003e07ae000f81ea8003e0586000f861b8003e0da2000f85d18003e0786000f81e38003e0f96000f85d88003e1756000f817c8003e195a000f81e48003e078a000f85d28003e0782000f81df8003e0812000f82bd8003e11a6000f843a8003e114a000f839b8003e0d4a000f800a8003e03a2000f8007800be0bd6002f8602800be022e002f8097800be005e003d8427800f612e6003d85fc800f6180e003d815a800f60cb2003d8155800f606ae003d80c4800f607d6003d801e8010612ae004184b2801060836004181f28010605d60041813e801060596004181f1801060df20041805a8105a007b02b5001ec1cac007b03d7001ec0f4c007b0cad001ec0f24007b0ba3001ec0f0c007b03c7001ec1024007b02d1001ec0684007b088d001ec12a4007b0465001ec01f4007b0143001ec0964007b02db001ec2474007b0c0b01ef400be025e002f808b800be0e56002f81ec800be07ae002f81e9800be05f2002f8656800be1746002f81e1800be078e002f817f800be05b2002f8130800be074e002f82b0800be096a002f825b800be05ea002f81f2800be0b5e002f801a800be0a82002f8024800be01be002f80598306a002b06b3000ac32b4002b03c9000ac0f14002b0ba5000ac0f04002b03bf000ac2ebc002b0921066e4003e07b2000f81388003e07aa000f85288003e05da000f861b8003e12ce000f85ca8003e10b6000f843a8003e176a000f86568003e0792000f81e28003e174a000f81e08003e077e000f84698003e1756000f80e88003e17f2000f86038003e0556000f83278003e001e001584b980056005e001580d080056002a003d8254800f605be0c028017c0f64005f02710017c259c005f03d50017c2944005f01d10017c2fe4005f0c070017c003c005f01890017c0d5c005f08750017c0dc4005f06b30017c0f5c005f0a350017c2594005f041b0017c1f1c005f02070017c0924005f0c2d04de400560cb2001581ea8005604e2001581ec8005617f2001581558005603a200158656800560792001581e280056174a001581e080056077e0015843a800560d4a0015861b800561746001581e180056078e00158204800560af600158469800560e6e0015816180056114a001585da800560e56001581e9800560646001584178005607ae001585d880056175600158168800560342001584468005608ca0015803b8005600fa0015804980056013e0015800a800be007a002f82d5800be0116002f8022800be113e0bbc800ac0b6c002b0cad000ac0f24002b03c5000ac2e94002b03c1000ac0efc002b0875000ac1a94002b03d3000ac0c8c002b03d9000ac2e8c002b0475000ac13dc002b0101000ac0aec002b03df000ac1d641239) (ReplayFast.packedGroup 3 0x2383d28008e0766002383e08008e017a0023819b8008e1322002382c48008e016600ba800ac0bf4002b0cad000ac2e8c002b0655000ac2ea4002b0667000ac22ac002b03c9000ac0f14002b0ba5000ac152c002b0c37000ac2dfc002b00a3000ac0f04002b0551000ac0c8c002b0317000ac1924002b0ba1000ac19ac002b0bab000ac193c002b0983000ac1c3c002b01cf000ac223c002b06ff000ac0b44002b02af000ac2a6c002b07bf000ac2554002b033503d24003e1742000f86568003e0792000f81e28003e1746000f80c88003e0072000f833782eba000f000d0003c30dc000f00130003c1b44000f0ba30003c0f0c000f03c70003c1f2c000f0d3d0003c0be4000f02cd0003c32b4000f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2385d18008e195a002383308008e0786002381e38008e186e002383688008e0abe002383328008e0792002381e28008e174a002382a58008e16fe002380518008e0782002382a88008e06460023818b8008e0c92002383358008e1756002383278008e1306002383398008e05f6002385d88008e08120023854d8008e0f7e002385ef8008e131e) (ReplayFast.packedGroup 0 0x8e1742))))
def a8 : List (Nat × Nat) := [(3,0x1c4072030015a0a8), (7,0x38a10007f83901c20c005702a013e03e), (10,0xe283901800b605702a013e09904881f40e003b), (17,0x1c506002d815c0a803e81c00c205c01d80c0040019)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1790017c2e64005f08a7055f40056195a001585d1800560cce0015832a8005617520015817e800560786001581e380056186e001583e58005605f200158204800560af6001583db800560366001582f58005617320015851180056046a0be08007c2e8c001f03c30007c0f1c001f0cad0007c001c001f06550007c1984001f03e70007c0034001f0ba90007c20f4001f066b0007c199c001f0ba10007c0bf4001f0c370007c004c001f06d10007c1f2c001f0bab0007c34f4001f03c90007c0f14001f0ba50007c0f04001f05510007c0efc001f04090007c15ec001f054b0007c193c001f000f000ac17ac002b00150017c2ebc005f074f0017c1f6c005f0bf30017c008c005f06d70017c013c005f00750017c1d94005f0d010017c1534005f02d30017c02a4005f0b810017c0d6c005f09cb0017c084c005f06fd0017c0afc005f01bb0017c0704005f07370017c2f84005f083b0017c0fa4005f06a10017c0f84005f0b990017c297c005f0c630017c1a94005f079502c44008e1746002381e18008e078e0023861b8008e0f96002385f98008e195a0023832a8008e05f2002381e48008e078a002385d28008e0782002381df8008e03ce002385cc8008e188a0be0800ac004c002b0ba3000ac0f0c002b03c7000ac1024002b057b000ac30dc002b000f000ac17ac002b0cad000ac001c002b0667000ac1954002b000d000ac1f2c002b0d3d000ac0be4002b03c9000ac0f14002b0ba5000ac0644002b0b99000ac288c002b0be1000ac0054004700230017c08dc0a99002386568008e0792002381e28008e174a002381e08008e077e0023800a8008e0d4a002380098008e1746002381e18008e078e002382048008e0af60023861b8008e001e002382f58008e1a7a0023817c8008e000e002380068008e0322002385118008e06ea002383e58008e1732002385f08008e1742002383328008e0cc2002383688008e0ac20023832a8008e17520023817e8008e0586002381e58008e0046002f8168800be0f6a002f861e800be138a002f833b800be07ca002f8543800be0fae002f81f8800be05ba002f823982532004700130011c2e8c004703c30011c0f1c004704090011c15ec00470c370011c003c004705eb0011c32b4004703c90011c0f1400470ba50011c152c004700ad0011c1684004703c10011c1544004703230011c001c0047043b0011c0efc004700150011c1a94004707cb0011c34f4004702f90011c0034004701910011c2e6400470be10011c2e84004706650011c288c0047094f0011c1984004706d10011c15840047066b0011c2eac0047064f0011c260c004706670011c1954004702fb0011c2f7c004704f10011c01dc0047007d0011c024c004708af0011c0c0c004703bb0011c008c005f0b810017c19d4005f006d0017c04b4005f01630017c2f4c005f004d03eb4008e0742002384a78008e1752002383878008e107a002385d08008e05fa002382608008e1072002384848008e0046002f811d800be072e002f81ce800be073e002f83f0800be05b6002f81d9800be0c22002f816f800be055e002f8348800be08a6002f80d7820ea004703a10011c0dd4004702fd0011c2ea4004708ab0011c09040047024f0654400561746001581e180056078e0015861b800560026001583e580056001e0015869e8005605f20015800380056001a001580c8800561732001585f0800560812001582bd800560bd6001585118005605fa00158656800560caa001585d4800560cce00158455800560e1e001580e780056016e001580c081bfa001f00070007c2e8c001f0ba10007c30dc001f0cad0007c0f24001f03c50007c2e94001f054b0007c260c001f06550007c2ea4001f000d0007c004c001f0bab0007c34f4001f02f90007c0f04001f05510007c210c001f098b0007c2994001f0b810007c2dfc001f00a30007c003c002b0baf000ac1d3c002b0cff05f24003e000e000f85d08003e1746000f86568003e0cc2000f81e18003e078e000f861b8003e0026000f83688003e1a7a000f817c8003e001a000f85d48003e0caa000f84c58003e1702000f81e48003e078a000f85d28003e0a96000f84218003e14ca000f85bf8003e0146000f8007800561732001582af800560cca00158324800560cd6001585d5800560c9e001584c18005607ce00158333800560e1e0015841e800560ce60015817e800560586001583e5800561762001581e0800560aa2001581df800560812001582bd80056129e0015845580056002a002382f48008e13da00238011800be0d4a002f8017800e605a2003983da800e6187a0039853a800e60cee003981f2800e6061200398193800e6039600398655800e6138600398071800e60e6e00398546800e601ba003980c2800e60f6603e08017c028c005f03230017c0c5c005f064f0017c1efc005f098f0017c0bc4005f00770017c01f4005f04850017c22bc005f02f50017c0a64005f006d0017c0fa4005f004d05e94008e186e0023817c8008e1316002385c08008e195a002381e48008e078a002385d28008e0a96002384218008e14ca002385bf8008e0146002381e08008e0aa2002381918008e062e002383248008e1746002381e18008e078e002382048008e0af6002380e78008e1946002384478008e0dfe0023839b8008e05a2002381578008e0f7e0023809882552002b0007000ac253c002b0ba1000ac2e8c002b0cad000ac1984002b03c3000ac0f1c002b0c37000ac004c002b06d1000ac34f4002b02f9000ac0034002b0ba9000ac1954002b098b000ac2e04002b03c9000ac0f14002b0ba5000ac152c002b0843000ac2994002b0b7f000ac028c002b000f000ac2e64002b055f000ac1994002b02f7000ac20f4002b02fd000ac0b0c002b03cb000ac1f2c002b03c1000ac0efc002b00e9000ac05e4002b0b8d000ac1ee4002b00150011c1a94004700230017c0b44005f07b50017c30f4005f0a750017c19dc005f03e50017c072c005f0a870017c30fc07e1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x3581e1800d6078e0035861b800d60f96003585f9800d60cd6003585d5800d61742003582ba800d60fb6003585d4800d6107e0035832a800d6107a00358333800d605fa0035817c800d6174a003581e0800d60aa2003581df800d614c600358453800d615c600358352800d6123e00358350800d6064a00358184800d6006a003d82a6800f61326003d85a6800f605a2003d85c0800f60dae003d837d800f6009e003d816d800f613f204a6801ac32b4006b03c9001ac0f14006b0ba5001ac0f04006b03bf001ac0bf4006b0ba9001ac2b8c006b06a1001ac2e8c006b0a63001ac1a94006b0309001ac0c94006b066b001ac30dc006b0bab001ac2e84006b0575001ac1f6c006b0655001ac20f4006b0b9b001ac1a74006b03bd001ac1b44006b03c3001ac00e4006b02d1001ac1b5c006b05a7001ac1bec006b004f001ac00d4007b0715001ec0b6c007b07d7001ec011c007b0c63001ec14f407c90039821d800e6195a003981e4800e6078a003985d2800e60782003981df800e60d42003985d1800e60cd60039861b800e61756003985d0800e60aea003983ed800e617520039841f800e60cce003984f8800e6149e00398169800e617020039818b800e613ea003983a0800e6009e05cc8017c2ea4005f083f0017c32b4005f0ba30017c1954005f083d0017c199c005f02fd0017c0f0c005f03c70017c30dc005f07cb0017c0be4005f02f70017c27cc005f02190017c2b4c005f0b950017c1ee4005f) (ReplayFast.packedGroup 1 0xd61a7a00358009800d6001a00358003800d6195a003581e4800d6078a00358007800d6002a003585d7800d6005e00358011800d61746))))
def a9 : List (Nat × Nat) := [(7,0xe406002b815a0a8), (10,0x1c5072030015e0ad04f8244102070), (17,0x1c507f039018009f04081c0042011), (23,0xe283fc1c80c0057827c102070), (26,0xe4070830015a0a8), (28,0x7141c80c005802bc15a09f04e01c00700370100064022008)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4182a5801060aa2004181918010606b20041861b8010604ea0041801c80106175e004182468010619860041800f80106007a00418352801060fb20041848f80106197e004185fe801060572004185d980106160205a6801ec32b4007b03c9001ec0f14007b0ba5001ec0f04007b03bf001ec1a8c007b0baf001ec007c007b0ba3001ec1afc007b0cc3001ec1cac007b03d3001ec0c8c007b03d7001ec0b94007b03c3001ec0f1c007b0409001ec21c4007b06a1001ec1894007b003d0020c15a4008307ab0020c2f040083069d0020c10e40083088d0020c2d6c008303bd0020c01ec112d003d8656800f60792003d81e2800f6174a003d81e0800f6077e003d8351800f6175e003d800f800f61746003d835f800f61986003d8469800f60e56003d81e9800f60646003d81eb800f605ca003d81e1800f6078e003d81e7800f607b6003d807e800f6067a003d85bb800f616c2003d82ef800f60d3a003d84d8800f613ae003d846b800f6077a003d84b6800f60c2e0856801cc32b400730ba3001cc001c007306bf001cc0f24007303c5001cc2e94007303c1001cc0efc007308d3001cc0b3400730827001cc1a8c0073054b001cc1cac007303d3001cc1684007303d9001cc0dc4007303d5001cc0e340073038b001cc154400730c37001cc0f0c007303c7001cc003400730039001ec0fbc007b04ab001ec044c007b002d001ec27bc007b0ccb001ec0494007b01d7001ec3324007b07e9001ec311c007b0961001ec0f94007b0963001ec0634007b0521001ec07940e0500398656800e6174600398003800e60d7e003981e4800e6078a003985d2800e60782003981df800e611a600398166800e6104e00398351800e607a6003982d0800e60a96003981eb800e606b200398172800e60aa2003981e1800e6078e00398007800e60d4a003983ec800e612a2003982a3800e61982003983ae800e607be0039801c800f60312003d810f800f602fe003d8247800f60572003d81a8800f60d42003d8617800f61782003d84d8800f6175a003d81ed800f6006a003d8424800f6067a003d834a800f60ede003d8209800f60ba20542801cc32b4007303c9001cc0f1400730ba5001cc0f04007303bf001cc1a9400730951001cc0b3400730ba3001cc1afc00730827001cc0f4c007307d9001cc1d74007306a3001cc151c00730247001cc0034007308d3001cc0f6400730371001cc0c8c007303d7001cc1c2c007309cf001cc0bb400730035001cc2f0400730c2f001cc16ac007303e1001cc10dc00730bb3001cc0614007301bf001cc1e5c007301d503f9400d6195a003585d1800d60d7e00358395800d6105e003583ff800d607ae003581e9800d605ca003581e4800d6078a003585d2800d60782003581df800d60786003581e3800d6079e003581ed800d6067a0035807e800d60c2e0035831c800d6067600358424800d600260035800a800d60ace00358384800d6077a0035834e800d6081a0035803e8289a002b05a9000ac1fc40f1d001382d58004e086e09548007c32b4001f0ba30007c1afc001f08190007c064c001f0c6d0007c1c2c001f019f063840036195a000d85d1800360d7e000d81e480036078a000d85d2800360782000d81df8003611a6000d816680036104e000d8351800360e56000d81e9800360646000d8417800360ffe000d81ec8003607ae000d8172800360786000d81e38003605fe000d849f80036198a000d8352800361292000d83ec800360d42000d82a3800360eba000d8617800360086000d8184800361782000d84d88003611ae000d85d68003607b6000d842480036067a000d807e800360d2a000d830b800360bc2000d82e880036061a000d82a08003610ae000d8209800360fe2000d803781002000f0cad0003c0f24000f03c50003c2e94000f03c10003c1544000f0c370003c2e8c000f03c30003c0f1c000f0d3d0003c0be4000f00130003c1f2c000f000d0003c001c001f02fd0007c2ea4001f06550007c199c001f000f000ac0054006b0baf001ac00bc006b0bf3001ac008c006b0375001ac00d400730b99001cc2f840073003d001cc247c007300390020c1534008302170020c21bc0083025d0020c128c00830c99033b400e6195a003981e4800e6078a003985d2800e60782003981df800e60d4a003981d0800e6186e003985cc800e606ea003985d1800e60ce6003985d0800e60786003981e3800e6170600398424800e60812003982bd800e60bd600398356800e60cc200398368800e60ac2003985d7800e617520039841f800e60caa0039841e800e6143600398333800e605fa003981e5800e617620039821d800e6064600398020800e605a2003984f8800e6149e0039801c8011e05a6004785c08011e19320047833b8011e049e004780228011e10a2004781158011e045a004783f08011e08c6004781788011e06ba004783a18011e1072004781f18011e1222004780a68011e07e2004781d88011e02ca04428022c088c008b02290022c28b4008b02270022c14640fc100418656801060792004181e280106174a004181e080106077e004183528010607420041861b801061732004185d1801060ce6004185d0801060786004181e380106170600418424801060812004182bd801060bd600418356801060cd6004185d580106175e004182ba801060fb6004185d4801060cce00418387801060caa0041841e801060cc2004183688010607960041836b80106007e00418221801060516004181f88010619320041833b80106010e0041848880106014a0041841c8010609820b80801ec2e8c007b03c3001ec0f1c007b0c37001ec004c007b07cb001ec34f4007b0cad001ec0f24007b03c5001ec0034007b0007001ec003c007b0015001ec2ebc007b002f001ec2fcc007b0035001ec2e64007b0be1001ec0e84007b0375001ec2ea4007b0655001ec20f4007b0667001ec0bf4007b02f9001ec02dc007b036f001ec095c007b024f001ec118c007b0229001ec08b410a1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4185d2801060782004181df80106186e004180208011e09360047846981262008302f90020c0b3400830cad0020c2e8c008300070020c1afc008308270020c0f24008303c50020c2e94008303c10020c0efc008306a30020c152c008303d90020c0dc4008305510020c0f4c008303230020c10cc008303d50020c30dc008300410023c32c4008f04a10023c249c008f05bd0023c0a5c008f036d0023c1fdc008f0baf0023c0ae4008f001f0023c0354008f0cb30023c0f7c008f04bf0023c2c14008f02db0023c1a94008f091f037d4010605f20041816680106195a004185d180106000e0041835f80106104e004181e480106078a004185d2801060782004181df801060d46004181e9801060b42) (ReplayFast.packedGroup 2 0xe6195a003985d1800e60d7e003981c6800e607160039861b800e6127e00398007800e610aa0039825582502001b0cad0006c0f24001b03c50006c2e94001b0ba30006c001c001b06bf0006c0f4c001b05a10006c152c001b03c10006c1544001b000d001cc215400710041865680106174600418003801060d7e004181e480106078a))))
def a10 : List (Nat × Nat) := [(3,0x72030015a0a8), (6,0x3fc1f80e106002b815a0a804f0244100071), (7,0xff072838419e0c005702b4132091), (9,0x2aa01b80d003e01800bc05202600f8064014004), (10,0x3ab1c0c0fa07903881b80cc06401e00ec060029), (26,0x76b07e03e01ca0c004001c40dc03001780a404c01f00c8058014004), (28,0x10007f83941c20c005702b4132091), (30,0xfc072838418009e04c824010007101800bc052026), (32,0x8083f01800ae05682a013c071), (34,0x8003f81f20cf064831c18a0b6)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3581e0800d6077e003581e1800d6057a003581b5800d6143a0035863c800d606d2003581f2800d605720035845a800d6023a04108018c003400630cad0018c0f24006303c50018c2e940063054b0018c2e8c006300070018c1afc006303c10018c154400630a1f0018c31bc00630d4d067440036059a000d8656800361746000d8003800360d7e000d8413800360792000d81e280036174a000d81e080036077e000d83518003607a6000d82d0800360a96000d8172800360716000d82a880036186e000d81e180036078e000d8006800c6006200358322800d602f600358658800d6124e00358396800d600960035801e800d6175e00358246800d20063000d0018c0104006302cd0018c32b400630ba30018c001c006306bf0018c209c006303c90018c0f1400630ba50018c0f04006303bf0018c1a8c006303d30018c16840063054b0018c0f64006303710018c0f5c006303d50018c0d64006305510018c30dc006306b10018c00c4008f048d0023c011c009b0d4f0026c0e8c009b036d0026c0a24009b04890026c2bd4009b038f0026c08240895004786568011e0792004781e28011e175e004781668011e17460047835f8011e104e004781ac8011e05ca004781c58011e0786004781e38011e1986004786588011e006a004781768011e021e004780888011e0ae2004781e78011e008e004d81d182912008f0ba30023c0f0c008f03c70023c0b94008f05710023c0354008f0cad0023c1afc008f072b0023c0f4c008f03230023c0f24008f03c50023c2e94008f03c10023c0efc008f0d1b0023c2ddc008f03db0023c1a74008f033d0023c0ef4008f08f30023c2a9c008f0b5f0023c2fb4008f08e30023c148c008f06cf02f8400d601aa0035800f800d6059a00358413800d60e56003581e9800d60b62003582f1800d600ea00358175800d60ba6003581598217200630cad0018c0f24006303c50018c2e94006303c10018c0efc006306a30018c2e8c006306bf0018c0f4c006305a10018c152c006303d90018c0f54006305510018c0f0c006305bd0018c353c00630cb10018c249c0063003d0018c151c00630031001ac1d74006b004b001ac00d4008f00470026c0bb4009b01130026c294c009b084701f74012e1746004b81e18012e078e004b82b28012e1782063e8023c32b4008f0ba30023c1afc008f09270023c0f4c008f00310023c1d74008f05470023c1cac008f082f0023c0f5c008f02e50023c0f24008f03c50023c2e94008f03c10023c0efc008f03c30023c0f1c008f02ff0023c0f3c008f03db0023c00d4008f033d0023c03f4008f0c7b0023c043c008f01110023c1b9c008f06390023c26c4008f06cf0023c04ac0a81003d8656800f61746003d835f800f60b7a003d81e4800f6078a003d85d2800f60782003d81df800f60d46003d82a5800f60e56003d81e9800f605ca003d82a8800f60786003d81e3800f60812003d8491800f6007a004782b28011e0f56004785e08011e0c6a004783198011e199e004783948011e086e0047821c816c2007b0cad001ec0f24007b03c5001ec2e94007b03c1001ec0efc007b0923001ec1a8c007b0927001ec16f4007b0551001ec0f3c007b03db001ec0394007b0945001ec054c007b0157001ec0564007b09d3001ec0c74199d000d8656800360792000d81e280036174a000d82a5800361746000d8003800360d7e000d81e0800360aa2000d8006800f6007a004786a6833a2007b0cad001ec0f24007b03c5001ec2e94007b054b001ec2e8c007b03c3001ec0f1c007b0007001ec0b94007b000d001ec1914007b06bf001ec0f04007b03bf001ec234c007b0041001ec0f4c007b05a1001ec1544007b0409001ec15ec007b0047001ec00f400970d430025c34fc1a81003d8656800f61746003d8003800f60d7e003d849f800f60792003d81e2800f6174a003d82a5800f60786003d81e3800f605ca003d8322800f6186e003d81c6800f60716003d824b800f6059a003d8413800f60e56003d81e9800f60b42003d81e0800f60aa2003d8672800f2008f0cad0023c0f24008f03c50023c2e94008f03c10023c0efc008f08d30023c0b34008f08270023c1a8c008f072b0023c0f4c008f06a50023c1f64008f09510023c151c008f075d0023c1cb4008f0bb90023c2f04008f00fd0009400f61746003d81e1800f6195a003d81f7800f6109a003d8123800f60792003d80eb800f61342003d8210800f617ee003d81f2800f607be003d815a800f601fe05e48006c32b4001b0ba30006c001c001b06bf0006c0f24001b03c50006c2e94001b03c10006c0efc001b08d30006c0104001b02cd0006c209c001b06a30006c152c001b072b0006c0f4c001b05a10006c1544001b03230006c0f5c001b02e50006c30dc001b03c30006c0f1c001b04090006c0034007b0baf001ec1234007b0921001ec007c007b0047001ec24fc007b0871001ec00f4009708550025c1a84009709030025c2504009706250025c15a4009707ab0025c2f04009702ed0025c1a740097088d0025c2d6c009703bd0025c01ec112d004786568011e0792004781e28011e174a004781e08011e077e004783518011e175e0047800f8011e1746004780038011e0d7e004784908011e059a004784138011e0aa2004781e98011e0646004781ac8011e0d4a004783ec8011e123e0047865f8011e17fa0047815c8011e1766004785808169a001b0cad0006c2e8c001b00070006c1afc001b06b10006c0f24001b03c50006c2e94001b03c10006c0efc001b08d30006c0104001b02cd0006c209c001b06a30006c0f4c001b05a10006c152c001b03d90006c0dc4001b05510006c0c8c001b03d70006c0b94001b0c370006c0f0c001b03c70006c1024001b000d0023c240c008f07ab0023c2f04008f04390023c00e4008f06a50023c1f64008f09510023c151c008f0bff0023c30bc008f075d0023c16ac008f02f10023c2ecc008f04370023c2bd4008f018b0023c0754008f07970023c082c0fe5) (ReplayFast.packedGroup 3 0x565001ac2f04006b004b001ac1a94006b0923001ac00d4008f06330023c1cfc1a3500418656801060792004181e280106174a004181e080106077e004183518010617460041835f8010619620041849380106059a00418413801060e56004181e98010605ca004181e180106078e0041807e80106006a00418352801060fb2004182a38010601b60041863d801060eba004184d88010611ae0041801e801060e7e00418206801060d3a0041842b80106077a0041821f8010602760ab0801ec0f54007b03d3001ec01dc007b0143031b400d6059a00358656800d617460035835f800d6104e00358395800d607b2003581b8800d60866003581eb800d607aa003581ac800d60792003581e2800d6174a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4181ea8010606b20041815e80106127e004181b580106108e004181b480106090e0041815c8010605e2004184e98010600d20041809e82322006b0cad001ac0f24006b03c5001ac2e94006b03c1001ac0efc006b06a3001ac2e8c006b06bf001ac32c4006b0927001ac16f4006b02cd001ac209c006b03c3001ac0f1c006b0041001ac0f6c006b) (ReplayFast.packedGroup 0 0x4183588010607b2004181b8801060866))))
def a11 : List (Nat × Nat) := [(6,0x3f01800ae05682a013c071), (24,0x3841800ae05682a013c071), (26,0x1e80e5070030015a09e04882000e206e02e00bc052026), (30,0xe204bc1000790340160040019), (32,0x17403880ff07d03d01dc0e506782b413c09904882000f207102e00a404c020), (37,0x76a0e203000c203001780a403e019)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9450016c2db4005b01530016c0554005b05b503cf4003e195a000f81e48003e078a000f85d28003e0782000f81df8003e186e000f80068003e1736000f834e8003e077a000f85d18003e0786000f81e38003e0f96000f85d58003e0d46000f80038003e0d7e000f81e98003e0b42000f82a58003e0aa2000f81918003e0812000f82bd8003e11a6000f839b8003e001e002d85d7800b60e9e002d8490800b6003e002d8018800b605f2002d8016800e610e2003986a5800e600720041831281a82005b0cad0016c0f24005b03c50016c2e94005b03c10016c0efc005b06a30016c2e8c005b06bf0016c0f4c005b06a50016c1f64005900398656800e60792003981e2800e6174a003981e0800e6077e00398351800e6175e0039800f800e617460039835f800e61242003981ec800e607aa003981e9800e6127e00398438800e610aa00398350800e614a6003985ad800e605da0039844b800e600f605ce8018c32b400630ba30018c1afc006303c90018c0f1400630ba50018c0f04006303bf0018c248400630baf0018c152c006305510018c33a4006302f70018c26ac0063033d05b04003e186e000f85d18003e0786000f81e38003e0812000f82bd8003e195a000f835f8003e0792000f81e28003e174a000f81e08003e077e000f84698003e0e6e000f83688003e0f96000f85d58003e0d46000f82a58003e0e56000f81ec8003e06e2000f81e98003e0646000f84178003e07ae000f81ea8003e06b2000f81728003e071a000f81c58003e18de000f85ca8003e067a000f80188003e0e5a000f83588003e001e0039817c800e6007200418352801060fb2004180168010605a20041829280106008e0041821b80106009a004180208017605da005d80398017600ba006d808a801b607de006d8136801b614a6006d822e801b6198a006d8178801b61896006d80478022a00bb0c37002ec2e8c00bb03c3002ec0f1c00bb0409002ec15ec00bb0737002ec0cf400bb06d1002ec2ec400bb03cd002ec2ef400bb03ed002ec022c00bb0333002ec028400bb0145002ec139c00bb080b02ab401360e56004d81eb8013607a6004d803b8013600f6004d804980136013e004d832d801360cba004d83bb80136101605428023c0f4c008f03230023c1ca418610041821b801060df2004181658010600da0041820d80106031203e08016c30dc005b0ba30016c0f0c005b03c70016c1024005b057b0016c1cdc005b0bab0016c32b4005b06bf0016c1cac005b03d30016c0c8c005b03d70016c0b94005b05470016c2ffc005b075d0016c16ac005b0bbd0016c04cc005b04370016c01bc005b061102694003e195a000f85d18003e0d7e000f86378003e0786000f81e38003e186e000f83e58003e0062000f83968003e0812000f82bd8003e0792000f81e28003e174a000f81e08003e077e000f84698003e0e6e000f85ca8003e067a000f83688003e1762000f83518003e0a96000f83958003e07a6000f81918003e07ae000f81728003e0716000f80168003e05a2000f83f18003e07ca000f8007801060d4a004183ec801060c2e004182158010600de004185348010602a2004180ad8010602ba0041832d801060eee004184058150a001f0cad0007c0f24001f03c50007c2e94001f054b0007c2e8c001f06bf0007c0f4c001f03230007c0f5c001f03c10007c0efc001f03c30007c0f1c001f02bd0007c003c00830a330020c248c008303ef0020c0f7c00830b6f0020c04040083053b0020c04f41349002d8656800b61746002d835f800b618de002d81e1800b6078e002d861b800b60f96002d8018800b60e5a002d85ca800b60812002d82bd800b60792002d81e2800b6174a002d81e0800b6077e002d8469800b60e6e002d8368800b61762002d85d5800b60d46002d82a5800b60e56002d81e9800b60646002d83ff800b607ae002d8172800b6005a00418352801060fb2004186178010617fe004184b4801060eba004185d980106177a004181ef80106086e004185818010600de004180a58010607ca004182698010602b20802801ac151c006b05ab001ac0f4c006b0323001ac2ffc006b072b001ac1fbc006b0611001ac04d40025002d8656800b60792002d81e2800b6174a002d82a5800b61746002d835f800b60782002d81df800b60786002d815e800b6001e002d8491800b607de002d801683492006302b70018c32b400630ba30018c1afc006303d90018c0dc4006304330018c0f54006303590018c0b34006303c90018c0f14006302c50018c316c006309610018c0dac006307c30018c258c006303690018c32bc006307110018c0e4c006307030018c07940899000d8656800360792000d81e280036174a000d81e080036077e000d8351800361746000d8003800360d7e000d82a5800360e56000d81e9800360b42000d81ec8003606e2000d81eb80036071a000d81c580036059a000d82a880036186e000d841380036001a003181d2800c600620035801a80106175e0041824680106003e004183fd8010610ce0041816580106041200418159801060dd20041848b8010600ea0041817c801060ba60cb0801ac0e94006b0cad001ac2e8c006b06bf001ac0f64006b038b001ac16f4006b00350020c0be400830d470020c0a6c122d00358656800d617460035835f800d60b7a0035813f800d6074a003581ec800d605ca0035861b800d60786003581e3800d6008200358322800d6093a0035801a8011e05be04b88020c32b4008303c90020c0f1400830ba50020c0f04008303bf0020c1a8c00830ba30020c1afc00830cb10020c249c008305bd0020c09fc008303a50020c0b34008308270020c0f64008303710020c0f4c008302e50020c0f0c008303c70020c0a6c008307ed0020c0b7c008300350020c0bb4008301130020c043c008301110020c0fbc008305710020c0f6c008300410023c1a94008f07d90023c151c008f0c7b0023c1d74008f09b10023c235c008f08650023c215c008f0b2b0023c0504144d) (ReplayFast.packedGroup 3 0x30504e9400c6195a003185d1800c60d7e003181e4800c6078a003185d2800c60782003181df800c60d460031861b800c60da2003185cc800c61756003181e1800c6078e0031815e800c6124600318319800c607ae00318021800c607b2003181ea800c6143a003181b5800c6127e00318204800c60af6003182de800c60e6e00318493800c60e56003181b8800c60ffe00318219800c606b2003181d2800c604fe0031814d800c617de003181b4800c60fda003184d4800c6057200318565800c613a60031816b800c600ae003184c6800c607de00318423800c6176e00318385800c613a20031811e800c6070604728016c18d4005b03d70016c010c005b09270016c0f4c005b03230016c1ffc005b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3c30018c0f1c006304090018c15ec00630cad0018c1afc006305bd0018c1cdc006303c90018c0f1400630ba50018c0f04006303bf0018c1a8c00630b990018c249c006306d10018c2eac006303d30018c0af4006309230018c00c400730b95001cc0cf4007300e5001cc251400730b6d001cc1e1c00730153001cc05540073079f001cc231c0073) (ReplayFast.packedGroup 0 0x630c370018c2e8c0063))))
def a12 : List (Nat × Nat) := [(6,0x1800ae05682a013c071), (7,0x1c20c005702b415009e), (22,0xe046af2aa071010007d03c818406002f014809803e01d), (24,0x7f83941c00c0056827813209104001c005e029), (26,0x1d00dda5540e201e40dc06401800bc052026010007c032004), (35,0xbf05540e202440e8029010007c032005), (38,0xe046af2aa071025e07d03c80e005e026010007c032004)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x183958000607b2000181b88000607ae000181ea8000607a6000181ac8000605ca000181c6800060786000181e38000601fa00018013800060056000181d28000604fe0001814d800060fda000180008010611460041801e8010600060041816580106040e004183748010608520041829c80106056a004181768010607de004181398010609f2004181008121a0007044b0001c064c08990001816f800061746000186568000607920001816680006104e0001816180006078a000185d2800060782000181df80006056e000185b4800061476000181ef8000601fa00018435800060612000183598000607aa000181e180006078e0001801c800060e7e000180188000605da00018089800060222000181f7800060dca0001813980006032a000181228000601b6000182438000611720001811e800060dde0001814980006044a000181c180006084e00018001800060002004181dd801061972083a801cc0c24007307ff001cc01e400730077001cc01f4007304fd0555400c6061200318395800c60ffe003181ec800c607ae003181e9800c60b4a0031827f800c6012a003182d5800c60ef604c88015c32b400570ba30015c1afc005703c90015c0f1400570ba50015c0f04005703bf0015c0f0c005703c70015c00ac006309070018c2dac1759002b807e800ae0612002b8656800ae1746002b835f800ae0e56002b8172800ae0786002b81e3800ae0812002b8015800c601b6003185b5800c6007a00318377800c6079e003182d5800c60f560031821c813fa00570cad0015c2e8c005706bf0015c1cac0057082f0015c1ffc005703d70015c0f4c005702e50015c0e340057038b0015c0f0c005703c70015c1024005703f30015c2e5c00570b930015c0c04005708490015c102c00610027807e8009e059a002786568009e17460027835f8009e104e002781618009e0792002781e28009e174a002781e08009e077e0027815b8009e16d2002784358009e0612002783958009e07b2002781b88009e07a6002781918009e105e002783ff8009e07ae002781ea8009e05ca002781c68009e0716002781e18009e078e002782048009e058a002785f58009e07e6002784838009e172e002781808009e1092002782058009e19a60027815a8009e0062002785c98009e074a0027813f8009e0fda0027801c8009e07de002780158009e004e0041832780106083a00418394801060ece0041836e80106108a0041813380f92007306b3001cc0f6400730371001cc10cc007303d5001cc0f4c00730273001cc25c40073080d001cc1164007301f7045f400c601fa00318191800c6067a0031800a800c60bc2003182e4800c6062a08928007c32b4001f0ba30007c001c001f06bf0007c16f4001f000d0007c0e34001f038b0007c0f24001f03c50007c2e94001f03c10007c0efc001f0c370007c0f0c001f03c70007c1024001f057b0007c26b4001f0c6f0007c12ac001f000f0018c0be40063001f0018c34fc00630b910018c05cc1715001f83598007e0586001f81ec8007e06e2001f82198007e07aa001f81e98007e04e2001f860f8007e17f2001f822e8007e0752001f80fc822fa001f0cad0007c0f24001f03c50007c2e94001f054b0007c2e8c001f03c30007c0034001f00070007c1afc001f09ad0007c0fbc001f01130007c0744001f0c6f0007c0b34001f08270007c0b0c001f03c10007c0efc001f02b70007c2da4001f05bd0007c1acc001f072b0007c0f4c001f05a10007c0f64001f03710007c0f5c001f03d50007c0d64001f05510007c0f1c001f0ce70007c09c4001f0bf90007c0624001f0cd10007c16c4001f02790007c0494001f03df0007c1fa4001f024b0007c32e4001f021f0007c0f94001f02810007c257c001f05210007c081c1859000d8656800360792000d81e280036174a000d85d180036000e000d835f8003607a6000d82d0800360a96000d81ac800360782000d82a880036077e000d861b800360786000d81e3800360812000d82bd800360d46000d80068003e1756000f85d88003e1736000f83688003e0d3a000f81de8003e001e001f85cc8007e0062001f85d78007e0e9e001f831f8007e170e001f800f800e6176600398503800e60746003981d2800e60e6e003985ca800e602f20038800fc007c00830cad0020c2e8c008306bf0020c249c0083072b0020c0f4c008303230020c20bc008303d70020c0e340083038b0020c0f24008303c50020c2e94008303c10020c0efc008303c30020c0f1c008304090020c0f34008306330020c1894008307610020c2394008305d70020c173c008303ed0020c023c0083096d0207400e6186e00398368800e61756003985d1800e60786003981e3800e60c7e003985c3800e6124e003981ec800e606e200398656800e60792003981e2800e6174a003981e0800e6077e00398179800e6199a003985a8800e600ea003980a1800e602b200398319800e6164e00398579800e61766003983fc80f9200630c370018c2e6400630ba30018c0f0c006303c70018c1f2c00630cad0018c1afc006303d90018c0e2c006304090018c15ec006305bd0018c1cdc00630031001cc0be400730be1001cc05e4007305e9001cc0e940073029b048b400c6186e003185d1800c60786003181e3800c60812003182bd800c6195a0031835f800c60b7a0031839b800c6056e003181e4800c6078a003185d2800c60782003181df800c60d46003185cc800c6124e00318368800c61762003185d5800c60a96003181e9800c605ca00318018800e60bd6003982dd800e6147e003985a5800e60f1206a08018c30dc00630ba30018c0f0c006303c70018c10240063057b0018c32b4006306bf0018c16f4006307370018c0f24006303c50018c2e94006303c10018c0efc006306a30018c2e64006309270018c1b44006307cb0018c2ec400630bab0018c152c0063072b0018c0f4c00630031001cc1a9400730cb5001cc18fc0073092b001cc290c0073013b001cc2ca41729) (ReplayFast.packedGroup 3 0x183958000605ca000181e180006078e00018000800ae171e002b8322800ae07a2002b83f5800ae01b6002b85e0800ae007a002b8377800ae09fe05aa8013c32b4004f03c90013c0f14004f0ba50013c0f04004f03bf0013c2e8c004f06bf0013c0adc004f086b0013c2da4004f05bd0013c1cac004f03d30013c0c8c004f02e50013c0f0c004f03c70013c1024004f0b890013c0f6c004f07eb0013c1594004f07ab0013c2f04004f0be90013c10e4004f073f0013c13fc004f0d1b0013c16ac004f078b0013c1dec004f0067055940006059a000186568000617460001835f80006104e000181e480006078a000185d2800060782000181df8000605860001815b8000610d6000185b4800060d66))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3d70000c0e2c000302cd0000c0f04000305510000c209c0003000f0000c009c00030c690000c000400570d450015c0be400570d4f0015c0e940057029b048b4000605860001816680006195a000185d1800060d7e0001841380006004e0001807e800060792000181e280006174a000181e080006077e0001815b8000616d200018435800060612) (ReplayFast.packedGroup 1 0x30cad0000c2e8c000300070000c1afc000305bd0000c0034000302c30000c0f24000303c50000c2e94000303d30000c16840003054b0000c0f640003))))
def a13 : List (Nat × Nat) := [(0,0x1800ae05682a0122071), (1,0x1d80bc05682a8148091), (6,0xc005702b415009e), (15,0xba01c408003fc1dc0e507082b413e091), (24,0xaa81c409701c40dc06802e00c005e029013008003a019), (28,0x5540e204bc0b8030014808003a019)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3c30036c0f1c00db04090036c15ec00db082d0036c2e2400db03db0036c0f7400db00d50036c1eac00db0bc10036c10e400db064b0036c046400db01210036c049400db08e1068640106001e0041861b801060002004183a780106091a00418656801060792004181e280106175e0041800680106174a004185d180106000e0041835f8010607a6004182d0801060a96004181ec8010606e2004183ff8010607ae004181c6801060716004181e0801060aa2004181df8010605e60041807e801060082006d81d2801b604fe006d83fd801b610ce006d8165801b6040e006d8104801b60566006d848b801b60906006d824e801b605be006d863e801b60d42006d8592801b600ba006d8352801b6123e006d8184801b60ef604c6802ec32b400bb0ba3002ec1afc00bb072b002ec0f6400bb03d5002ec0f0c00bb093f002ec069c00bb0bef002ec211400bb09dd002ec1f9c00bb03ef002ec0ad400bb00c903ea40106195a004185d180106000e0041835f8010607b2004181eb801060792004181e280106174a004181e98010618d2004181e0801060aa20041807e8010605e60041800780106186e00418000801060e9e004185d780106001a004182d0801060a960041817280106077e004181e180106078e004182508010600560041802e8010610ee00418020801b60d42006d8322801b6171e006d85c8801b601aa006d84a2801b602be0600802ec32b400bb03c9002ec0f1400bb0ba5002ec0f0400bb0551002ec03f400bb0ba3002ec1afc00bb03d3002ec0b9400bb03bf002ec0f0c00bb03c7002ec1a9400bb091f002ec1a6c00bb06bb002ec019c00bb007d002ec18b400bb073f002ec2e4c00bb05c903724010601fa004186568010617460041835f801060d66004181618010607aa004181e980106071a004181c5801060792004181e280106174a004181e080106077e0041861b80106127e0041842280106183e00418176801060956004182fd8010607be004185878010608b6004181788010603fe0041837680106140a0041834680106197a070e8015c32b4005703c90015c0f1400570baf0015c1acc00570ba50015c152c005703d90015c0f5c005703d30015c0f04005703bf0015c2e8c005703c30015c0f1c005704090015c221c005708e90015c336400570b970015c2e4c005703ef0015c212400570c7f066d4003e186e000f80008003e0e9e000f82468003e195a000f81e48003e078a000f85d78003e001a000f81618003e1746000f80038003e0d7e000f85d28003e0a96000f83958003e07a6000f82d08003e07b2000f81b88003e105e000f81eb8003e06b2000f81e08003e0aa2000f81df8003e0786000f81e38003e0812000f82bd8003e11a6000f843a8003e114a000f842d8003e1242000f83528003e123e000f81848003e001e002b85d5800ae0da2002b839b800ae14fe002b854f800ae0bae002b85ab800ae0596002b804a800ae0836002b85ac800ae0566002b847082d8a001f0cad0007c0f24001f03c50007c2e94001f03c10007c0004001f000d0007c2e8c001f00070007c1afc001f08750007c247c001f03bf0007c2484001f085b0007c0b0c001f08a50007c234c001f0c370007c1d3c001f0baf0007c0f4c001f05a10007c152c001f03d90007c0f5c001f05510007c007c001f03db0007c31a4001f000f0015c05dc1355001f86568007e0792001f81e28007e174a001f81e08007e077e001f83528007e1746001f835f8007e0e56001f81ec8007e07ae001f81e98007e05ca001f81e18007e078e001f82048007e0f56001f85e08007e0872001f853f8007e0b4a001f827f8007e119a001f804a82d62001f0cad0007c2e8c001f00070007c1afc001f03c90007c0f14001f0ba50007c0f04001f03bf0007c0004001f09210007c0034001f085b0007c0b0c001f08a50007c21d4001f0c370007c1d3c001f03d30007c1684001f0ceb0007c259c19ad0001800680006195a000181e480006078a000185d280006174600018003800060d7e000181e9800060b42000182a58000607b2000181c5800060782000182a880006186e000181e180006078e00018204800060af6000182de800060002000f83e58003e0e6e000f80078007e1732001f800f800ae05f2002b85f0800ae02f2002b82f4800ae074a002b814d8245a003f0cad000fc0f24003f03c5000fc2e94003f03c1000fc0efc003f02c3000fc2e8c003f06bf000fc0adc003f086b000fc2da4003f0c37000fc1b44003f03c3000fc0f1c003f0bab000fc205c003f0be9000fc16f4003f0409000fc15ec003f0737000fc036c003f07eb000fc1f2c003f06b3000fc1cac003f03d9000fc0dc4003f03d7000fc0f54003f03d3000fc0d64003f0b6b000fc17a4003f03a5000fc09fc003f0b49000fc1fb4003f0003000fc290c003f029b000fc0b7c003f02cb000fc081c003f067f000fc13bc003f04d3000fc10a4003f03ef000fc0b84003f02b5000fc0bb4003f04f9000fc0804090d000f861b8003e195a000f85d18003e0d7e000f82de8003e0786000f81e38003e0812000f82bd8003e0e6e000f83688003e0f96000f85d88003e1756000f81e48003e078a000f85d28003e0a96000f81728003e071a000f81c58003e0782000f81df8003e135a000f86378003e0956000f85ca8003e001e001f817c8007e003e0c048007c0cf4001f0ba30007c0f0c001f0cad0007c26b4001f03ef0007c0744001f03c90007c0f14001f0ba50007c0f04001f03bf0007c0b0c001f02b70007c21ac001f0b690007c1cac001f03d90007c0f54001f03c70007c1024001f0b730007c09c4001f0bf90007c301c001f02ab0007c193c001f000f0015c009c005702d10015c1f8c00570a350015c2594005703e50015c0f7c005702eb0015c1dcc00570161033d4009e09e2002783798009e022a042a8007c0cf4001f03d70007c0f4c001f04090007c024c001f01430007c0564001f0b670007c1724001f05010007c150c001f042b0007c052c0bd9) (ReplayFast.packedGroup 3 0x7381f2801ce1846007382c9801ce13c603de8037c32b400df0ba30037c1afc00df072b0037c0f4c00df02e50037c0f0c00df03c70037c102400df057b0037c20b400df0b890037c0f6c00df03dd0037c035400df07ab0037c2f0400df04390037c192c00df07990037c048400df01250470401b6195a006d85d1801b60d7e006d81e1801b6078e006d8204801b60af6006d854a801b60586006d81e4801b6078a006d85d2801b60a96006d81ec801b6071a006d81c5801b60782006d81df801b6186e006d8352801b615b6006d849f801b60d42006d8422801b600da006f81d1801be1252006f85f7801be1076006f84bb801be0386006f84ee812aa00db0cad0036c2e8c00db06bf0036c0b9400db))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x50039c0af400e70cad0039c2e8c00e706bf0039c0f5c00e703c90039c0f1400e70ba50039c0f0400e703bf0039c0f0c00e703c70039c0b0400e7001f0039c0f3c00e70073003ac241c00eb0009003ac2a8c00eb03df003ac164c07c900738656801ce17460073835f801ce0e56007381eb801ce0792007381e1801ce14fe0073830f801ce0bae) (ReplayFast.packedGroup 0 0xe7))))
def a14 : List (Nat × Nat) := [(0,0xc005702b4150091), (7,0xe106002b815a0a8), (15,0xed40e5060027013007101800bc0520260100074022008), (19,0x1d00dda12e032013c07c03001780a404c00e), (21,0x1c407e03801800ae056827c12008003880c0052021), (32,0x30015c0ad05402000f2071), (46,0x7f83d01ca0c0056827c13409903880c005e02a013008002200c), (54,0x3f01ca0e006002b815a09f04001e00e20300148080030011), (55,0x1f80f8072838018008003c01c406002f0148080032011), (57,0x3f01f20e5070030015a07101800bc0520260100074032011)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4181d2801060ff6004181048245a005702f90015c30dc00570b990015c32b400570ba30015c1afc005703d90015c0dc4005703d70015c0f54005703590015c2e5400570c110015c05e400570b8d0015c0e8c0057036d0015c0a24005704890015c2bd40057038f0015c08240895000585d1800160786000581e38001608120005865680016000e0005835f800160792000581e280016174a000581e080016077e0005800080016175e0005861b80016003e000583688001611d200058007800161732000585d88001617560005824680016001a000582a58001607b2000581b8800160ffe000582198001607ae000581ea8001606b20005817280016071a000581c5800160aa2000582bd80016000a002b81d2800ae04fe002b83fd800ae10ce002b8104800ae0566002b848b800ae0906002b8596800ae0056004185c68010606da004183fb801060552004181a08010606f2004180e4801060bd600418650801060a1a00418350801060b7600418591801060b260041859c801060b2e03de8015c001c005703a50015c0e2c00570cad0015c2e8c005706bf0015c0f5c005703d90015c0dc40057038d0015c30dc005700010015c1234005707fb0015c0824005709170015c0b2c005703c30015c0f1c005704090015c0f24005703c50015c2e94005703c10015c0efc00570baf0015c007c005706d10015c23a400570bab0015c003c0057000d0015c152c0057072b0015c0f4c005705a10015c20bc005705510015c0bcc0057049d0015c31f4005706a10015c00ac008306a50020c247c008303090020c2a7c16ad002b8006800ae0002002b8656800ae1746002b8003800ae0d7e002b863e800ae074a002b813f800ae07b2002b81b8800ae07ae002b81c6800ae0716002b861b800ae091a002b83fd800ae0412002b8241800ae0866002b81ea800ae06b2002b849f800ae06d6002b85f7800ae06d2002b8650800ae00560041812d801060526083a8002c2e8c000b03c30002c0f1c000b04090002c32b4000b00070002c1afc000b03c90002c0f14000b0ba50002c0f04000b03bf0002c0004000b0baf0002c30dc000b001f0002c1b44000b08e90002c003c000b0b990002c1f2c000b0bab0002c1d3c000b048d0002c0034000b06b30002c0b0c000b03d30002c1684000b054b0002c0f64000b03710002c10cc000b03d50002c0d64000b05510002c2e54000b072d0002c001400830b8d0020c0e8c0083036d0020c1fdc008302890020c00ac00830041002ec2ecc00bb01bb002ec17dc00bb0b17002ec2bec00bb0703002ec211400bb01ad002ec1f9c00bb0347010140106195a004181e480106078a004185d780106174a004181e080106077e004185d1801060786004181608010617f6004185a7801060946004181f7801060556080c8015c32b400570ba30015c001c005706bf0015c0034005706b30015c10cc005703d90015c0f540057038b0015c24fc005701a70015c21cc005708450015c080c005701b70015c16b4005705170015c0d1c0fb90005861b80016172a000585d1800160786000581e380016081200058656800160d7e000581e480016078a000585d2800160782000581df800160da200058474800161732000585d88001605e600058250800160056000580028010614f6004186108010602a20aa88015c32b400570ba30015c1afc005703c30015c0f1c00570c370015c1f2c005704090015c0f24005703c50015c2e94005703c10015c0efc005706d10015c23a40057072d0015c2e5400570bb10015c2eac0057072b0015c0f4c005703230015c0f5c005702e50015c2e1c00570adb0015c24fc005706a10015c307c005709450015c0bb4005701570015c0564005705c70015c23841119001f80078007e186e001f80008007e091a001f86568007e0792001f81e28007e175e001f85d18007e000e001f835f8007e001a001f83598007e07b2001f81b88007e07ae001f81c68007e0716001f800f800ae05f2002b801580106074a004183fd80106041209168015c0be400570cad0015c2e8c005706bf0015c0f64005703710015c0f5c005703d50015c0d6400570c370015c353c005701bd0015c0e8c0057036d0015c0a24005704890015c2bd40057038f0015c08240895001f80078007e186e001f80008007e0e9e001f82468007e195a001f81e48007e078a001f85d78007e001a001f85d28007e1746001f80038007e0d7e001f81e98007e0b42001f82a58007e07b2001f81b88007e0866001f81eb8007e07aa001f81ac8007e05ca001f81c68007e0716001f81e08007e0aa2001f81e18007e078e001f80208007e0056001f81d28007e04fe001f83fd8007e10ce001f81048007e122e001f82418007e003e005d81b6801760fee005d8154801760682005d80e4801760c8a005d8650801760bf6005d82c980f7a003f0007000fc0d64003f0cad000fc2e8c003f06bf000fc0034003f0001000fc003c003f0041000fc0f24003f03c5000fc2e94003f03c1000fc1544003f03d3000fc1684003f0c37000fc1234003f074f000fc00ac003f038b000fc219c003f03d9000fc0dc4003f027f000fc23f4003f03a5000fc0f5c003f038d000fc1fec003f0209000fc120c003f006d000fc245c003f02b3000fc081c003f02cb000fc2ebc003f054b000fc0efc003f03db000fc1274003f0c7d000fc0174003f06a1000fc247c003d006d8656801b60792006d81e2801b6175e006d81ec801b607aa006d85d2801b60782006d81df801b6058a006d8443801b6164a006d85c4801b614e6006d80e4827fa00570cad0015c0f24005703c50015c2ebc00570ba30015c1afc005706b30015c2e940057054b0015c0f64005703710015c10cc005703d50015c0d64005703c30015c0f1c005704090015c15ec0057002b0036c2a5400db006d0037c01bc00e703a30039c0db400e702890039c01cc00eb0bb3003ac06ec00eb05f7003ac2c5c00eb0afb003ac1c0c00eb0845003ac06b400eb07e7003ac0d1c0405) (ReplayFast.packedGroup 3 0x69d0002c0ef4000b0005000fc1b84003f0885000fc007c005702f10015c18e40057000f0015c275c12d9001f86568007e1746001f81e18007e090e001f81018007e05da001f84f38007e0b3203e48007c0f5c001f00430007c0f4c001f03230007c20d4001f0a550007c2c6c001f013d049940036090e000d80f88080a000b036b0002c077c000b03710002c32b4000b0ba30002c0f0c000b02f50002c0a9c000b02a50002c168c000b083b0002c039c000b01ab0002c0f94000b09e7010140006195a000185d180006000e0001835f8000607b2000181b88000607ae000181c68000607160001861b80006001a000183598000600020005824680016001e0005800f80016000a002b817c800ae0056))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4330002c0f64000b03710002c0f54000b036b0002c0da4000b02b90002c2fbc000b0cad0002c0f24000b03c50002c2e94000b03c10002c0efc000b06a10002c03f4000b06cd0002c0b34000b08270002c0b3c000b0bbb0002c077c000b06c50002c0f4c000b03230002c20bc000b07ff0002c0f5c000b033d0002c1784000b030d0002c0c54000b) (ReplayFast.packedGroup 0 0xb))))
def a15 : List (Nat × Nat) := [(0,0x6002b815a0a8), (2,0x1c408083fc1e80ea06f03501800af056829013809904001f40f2071014809804001f), (6,0x3fc1f40f606f02f81700b705902c415e096), (7,0xaa81c404001f40f207603880a404c02000f8074028011)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x580008001607aa000581e9800160aa200058002800ae00ba002b8015801b601060072802ec32b400bb0ba3002ec1afc00bb03c9002ec0f1400bb0ba5002ec0f0400bb03bf002ec218400bb0921002ec1cb400bb0bc1002ec234c00bb0c37002ec126400bb00fd002ec1a8c00bb06cd002ec0b3400bb0827002ec0b3c00bb0bbb002ec1ffc00bb03d7002ec0f5400bb03d3002ec0b9400bb03c3002ec0f1c00bb06a1002ec010c00bb0d0f002ec0fbc00bb005d0036c018400db00830036c01b400df05710037c2e4400df010b0037c053400df0a4d0037c100c00df016d044a40176195a005d85d1801760d7e005d81e480176078a005d85d2801760782005d81df801760d46005d816680176059e005d85dd801760d42005d852480176127e005d84268017607aa005d81b58017601fa005d8430801761242005d84138017607b2005d80ef801760d8a005d81b8801760866005d81eb8017606b2005d81c68017600ba006f85f7801be06d2006f8383801be0572006f800f801be0846006f8176801be0bf6006f81ef801be04aa006f8517801be0486006f8381801be094e006f8158801be05be006f82cd801be0a56006f8034811d2000b0cad0002c0f24000b03c50002c2e94000b03c10002c1544000b00fd0002c2e8c000b00070002c1afc000b03bf0002c1a8c000b06cd0002c0004000b08610002c2484000b02cd0002c209c000b02cf0002c2eec000b03d30002c0c8c000b082f0002c1ffc000b03d70002c0f54000b02e50002c001400df00810037c020c00df00730037c1a8400df006d0037c01bc00eb0bad003ac0bbc00eb04e5003ac04f400eb013f003ac101400eb089b04ec401ce195a007381e4801ce078a007385d2801ce0782007382a8801ce01fa007385d1801ce000e0073835f801ce077e00738000801ce10c200738490801ce059a00738413801ce059e007385dd801ce160200738438801ce0d4a0073848f801ce0d7600738465801ce14aa00738033801ce00d600738032801ce175a0aba8037c0b2400df06cd0037c32b400df03c90037c0f1400df0ba50037c0f0400df03bf0037c218400df09210037c0b3400df08270037c0b3c00df0bbb0037c0f6400df01df0037c1b1400df0ba30037c0f0c00df006d0037c2eb400df03cf0037c292400df05650037c2fbc00df09e50037c0fbc00df00c906a9401b607ae006d8021801b6195a006d81e4801b6078a006d85d2801b60782006d81df801b6061e006d834e801b6077a006d81ea801b607a6006d8041801b60102006d8030801b601fa006d8366801b60646006d8417801b60ffe006d85d1801b60786006d81e3801b6067a006d852a801b6027e006d80a4801b6028e006d8202801b609aa006d84d7801b611e604448002c32b4000b03c90002c0f14000b0ba50002c0f04000b05510002c03f4000b0ba30002c001c000b06bf0002c0efc000b06a30002c1b34000b00010002c2184000b09210002c0b8c000b02cd0002c209c000b02cf0002c2eec000b03d90002c0dc4000b03d30002c0c8c000b07ff0002c10cc000b03d70002c0f54000b03590002c0f0c000b002b0002c1a84000b0cd70002c0af4000b005d0002c24fc000b036b0002c001400db08550036c0da400db0afd0036c250400db02b90036c0fbc00db02ed0036c032400db00210036c17ec00db0cf50036c1dfc00db06d50036c1a3400db059b0036c0c7c00db011d0036c047c00db01490036c057c00db0bad0036c14ec00db06150036c19e40bcd005d8656801761746005d835f8017607ae005d80218017601fa005d8366801760792005d81e280176174a005d81e080176077e005d8430801761242005d846980176059a005d841380176059e005d85dd8017607b2005d81b88017607aa005d81e98017606b2005d8172801760786005d81e38017606ce005d8177801760726005d8585801760566005d802e801b6175a006d8020801b61266006d8034801b60136006d808e801b6027a006d84d78234200bb02b3002ec03f400bb02cd002ec209c00bb03d3002ec0c8c00bb07ff002ec0f5400bb0cad002ec0f2400bb0ba3002ec0f0c00bb000f002ec017400db0d290036c11d400db04eb0036c0f7c00db02af0036c0c7400db02550036c284c00db0c750036c1c3407c9005d83ff8017607ae005d8656801760792005d81e280176174a005d81e080176077e005d85d1801760786005d81e38017600d2005d80488017602ae005d830a82782001f03d70007c010c001f00fd0007c1b34001f03d30007c0c8c001f082f0007c1ffc001f03d50007c0104001f09330007c1784001f000f002ec015c00bb0315002ec021400bb0445026a4010606460041818e80106061600418275801060c52004182228010600d6004180428135200570cad0015c0f24005703c50015c2e94005703c10015c1544005700fd0015c2e8c005700070015c1afc005703bf0015c0004005708610015c2484005702cd0015c209c005702cf0015c2eec005703d90015c077c005703710015c0f4c005703230015c0f0c00570b010015c21c400570c8f0015c1a940057091f0015c1a6c005703e50015c1dec005700670015c01ac005700650015c048400570acd0015c0eb40057010505d64001604ea0005865680016174600058003800160d7e000581e480016078a000585d2800160782000581df800160d4600058366800160002000584308001612420005816680016104e00058167800161776000581ec8001603be000583628001606e2000582198001607ae000581ea8001606b2000581c6800160aa2000581e1800160d420005866b80016127e000581b58001617de000581b480016057200058002800ae175a002b81e7800ae0aca002b800f800ae13ca002b81f7800ae01920d52800fc32b4003f03c9000fc0f14003f0ba5000fc0f04003f03bf000fc1a84003f0ba3000fc0f0c003f01d9000fc279c003f0703000fc0f94003f02b1000fc0344003f0017000fc22d4003f059b000fc013c0989) (ReplayFast.packedGroup 4 0x16195a000585d180016000e0005835f800160792000581e280016174a000581e080016077e00058351800160d9a000580008001610c2000584908001611a60005816680016104e00058167800161776000581ec8001603be000581b8800160aa2000581e9800160646000584178001607ae00058172800160786000581e3800160812000582bd80016105a000580028017607b6005d85dc8017607ba005d82b2801761782005d802e801be1766006f8580801be10e2006f8647801be189e006f8352801be0fb2006f848f801be07ca006f8082801be16e2006f8036801be125e006f8030801be0afa006f82b8801be098a006f8297801be007e006f81908296200db03230036c1e0c00db075d0036c022c00db04450036c0cbc00db032d0313401761782005d8656801761746005d835f801760792005d81e280176174a005d81e080176077e005d8430801761242005d816680176104e005d8167801761776005d81ec8017603be005d83628017606e2005d81e9801760646005d83ff8017607ae005d81ea801760786005d80158017607de005d86398017607ca005d806880176020a005d860980176153a005d80278017600d2005d8190801760efe09348015c2f04005705650015c1b34005700c906a940016195a000585d180016000e0005835f800160792000581e280016174a000581e080016077e00058351800160d9a))
def a16 : List (Nat × Nat) := [(2,0x7e03841800ad0540278100071), (7,0x155038808003e81e40e807101800a404c02000f807402200c), (15,0x15501d40c005e02dc15e0ad055029c13c09c04201c40760300148080028011), (21,0x3b507101c20c0038813c060029010007c03a011), (32,0x55405b82000f207403400f806e030014809804001f00e806802a011), (54,0x55402b80f806e03201800a404c02000f806402c011)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3f30045c03540117008b0047c2e44011f0b1f0047c191c011f014903464022e0aca008b807e8022e0ffe008b81eb8022e07a6008b80728022e067a008b84a28022e124a008b80a98022e02c2008b84f481602010f0c370043c0bcc010f04a10043c03f4010f0cad0043c0f24010f03c50043c2c94010f0ba50043c0f04010f03bf0043c1a84010f02c30043c1b14010f03d30043c0c8c010f07ff0043c0f64010f03d70043c0f54010f0ba30043c0f0c010f03c70043c1024010f0c8b0043c307c010f03ef0043c0bb4010f00c90043c1a34010f01190043c0484010f01490043c329c010f07270043c148c010f03f30043c2e4c010f0849000a401fe000a007f8166801fe195a007f85d1801fe000e007f835f801fe104e007f81e4801fe078a007f8000801fe059e007f85dd801fe07b2007f80ef801fe10c2007f81b8801fe174a007f81e0801fe0aa2007f81e9801fe0646007f83ff801fe077e007f861b801fe0786007f81e3801fe0d46007f8366801fe00ba007f803f8021e191e008781f28021e01a2008780428021e0d4a008783ec8021e123e008782498021e00ea008785e08021e120e008785d68021e0e5a0087859a8021e020a008786468021e07b60087807e8205200eb006f003ac01d4010f092f0043c15f4010f04c50043c014c010f075b06114021607b2008580ef8021606e2008586478021610c200858362802160866008581ea8021606b20085849f8021606d60085850380216069600858615802160722008581d180216072a008583e6802161616008580c380216031e008583818021603b2008580d480216084600858101802160e0e0085860a802160686008581a48021606fa00858227802160916047a803fc001c00ff0001003fc017400ff0cad003fc0f2400ff03c5003fc2e9400ff03c1003fc0efc00ff06a3003fc001400ff02cd003fc2e8c00ff06bf003fc0b3c00ff0bbb003fc218400ff0551003fc0f4c00ff0323003fc0f5c00ff03c3003fc0f1c00ff06a1003fc010c00ff007f0042c1a94010b07d90042c2924010b03090042c23ec010b09070042c2eb4010b005103b8401fe195a007f85d1801fe000e007f835f801fe0002007f802e801fe0786007f81e3801fe0812007f82bd801fe059a007f81e4801fe078a007f8167801fe1776007f85d2801fe0782007f82a8801fe000a007f803f80216152a008584308021608be008583628021607b2008581ea80216186e0085849f8021600fa008581f78021615fa0085814280216108e0085825080216128e008581d180216054a008585f782bba00ff0cad003fc0f2400ff03c5003fc2e9400ff03c1003fc0efc00ff06a1003fc0b3400ff0ba3003fc1afc00ff0827003fc0b3c00ff0bbb003fc0f4c00ff0323003fc0f5400ff03c3003fc0f1c00ff007f0042c26c4010b09db0042c275c010b08d70042c241c010b0bad0042c2514010b015f0042c055c010b016104ef401fe186e007f8179801fe0942007f8656801fe0792007f81e2801fe174a007f81e0801fe077e007f8350801fe00ba007f85d1801fe0d7e007f8351801fe0d9a007f8166801fe104e007f8167801fe1776007f8430801fe07b2007f81eb801fe07aa007f81e1801fe078e007f8204801fe1492007f849f801fe00fa007f81f7801fe15fa007f8396801fe0aca007f81f9801fe163a007f809e801fe027e06e2803ec0b3400fb0827003ec03241a25005d8656801761746005d835f8017610c2005d81ec8017606e2005d81ac801760792005d81e280176058a005d83e8801760f92005d83e2801761856005d80c782c2a000b02cd0002c32b4000b0ba30002c001c000b06bf0002c209c000b03c90002c0f14000b00010002c0b3c000b0bbb0002c2184000b0ba50002c0f04000b05510002c0f4c000b03230002c0f5c000b03bf0002c234c000b09210002c001400bb02c3002ec21d400bb085b002ec229400bb06a5002ec247c00bb0079002ec03f400bb005d003ec1dec00fb0903003ec1d0400fb0565003ec2f0400fb007b003ec227400fb04e9003ec0c54083d007b8656801ee0792007b81e2801ee174a007b81e0801ee077e007b8352801ee0612007b81e9801ee0646007b81eb801ee1746007b81e1801ee078e007b8033801ee16b2007b8267801ee00920556803cc32b400f30ba3003cc1afc00f303c3003cc0f1c00f30409003cc15ec00f3082d003cc0f6c00f30bb9003cc0f7400f30bc1003bc0b3400ef0cad003bc2e8c00ef06bf003bc209c00ef03c9003bc0f1400ef02cf003bc2eec00ef03d9003bc077c00ef06c5003bc0dc400ef03d5003bc0f0c00ef061f003bc0f9400ef0c73003bc148400ef03ef003bc0acc1a71005d8656801760792005d81e280176174a005d81e0801761746005d8003801760d7e005d80008017610c2005d80028017610ea005d848f80176077e005d8352801760586005d84528017610b6005d849080176059a005d8413801760aa2005d81e9801760646005d81ea8017601fa005d866b801760d76005d8040801761196005d8033823ea000b0cad0002c2e8c000b00070002c1afc000b03c90002c0f14000b0ba50002c0f04000b03bf0002c0004000b08610002c2484000b08d30002c0b34000b08270002c0b3c000b0bbb0002c0f64000b01df0002c0dc4000b03d30002c1544000b03c30002c1a8c000b0005002ec0be400bb0d43002ec240c00bb0bc1002ec017400ef0bb3003bc2c0400ef0871003bc323c00ef06a5003bc1f6400ef091f003bc0f9400ef006f003bc01d400ef092f003bc15f400ef04c5003bc014c00ef075b0611401d60eba007583c2801d6088a0075801f8160a00e7089d0039c177400e7057d0039c00fc0989006f8033801be00d6006f803282aea00bb0bc1002ec32b400bb0ba3002ec1afc00bb03c9002ec0f1400bb0ba5002ec0f0400bb03bf002ec218400bb0921002ec0b3400bb0827002ec0b3c00bb0bbb002ec0f6400bb03d5002ec0f0c00bb0a49002ec00ac00bb093f002ec2bf407dd) (ReplayFast.packedGroup 3 0x8781e38021e0812008782bd8021e105a0087849f8021e010e008b854a8022e011e008b804580f72011f093f0047c2114011f03d50047c069c011f03a30047c20c4011f0bef049d4022e195a008b81e48022e078a008b85928022e1746008b81e18022e078e008b82048022e0af6008b854a8022e174a008b81e08022e077e008b83508022e0586008b83628022e07b2008b81eb8022e07aa008b81e98022e186e008b82508022e1712008b81ed8022e1916008b860f8022e01aa008b81f78022e05da008b86538022e0232064a8043c32b4010f03c90043c0f14010f0b250043c2e94010f03c10043c0efc010f06a10043c2e8c010f03c30043c0f1c010f04090043c021c0117072d0045c15940117))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6bf0041c0004010708610041c247c010702cd0041c0b3c01070bbb0041c2c94010700050041c209c010703d50041c0f4c010705510041c03f401070cd70041c1bbc010706bb0041c020c011700db0045c29541725008786568021e17460087835f8021e0792008781e28021e059a008781678021e1776008785928021e104e008781728021e0786) (ReplayFast.packedGroup 1 0x41c32b4010703c90041c0f1401070ba50041c0f04010703bf0041c1a84010706a50041c0c2401070ba30041c001c0107))))
def a17 : List (Nat × Nat) := [(2,0x1f80e106002b4150071), (46,0x1ca0c005782b413c021), (55,0x2aa0710252050018007c032011), (57,0x55409402dc0d005002680dc0600290100064022008), (58,0xc685540e2014009a03001600a404001f00c8058022008), (59,0x2aa03fc1ca0c005782b40fa071014808003a019), (60,0x7e03e01ca0c005782b40f0071014808003a019), (61,0xe045540e204a418009c04c01e405202000e8044014008), (62,0x1c4070030015a09e04e0264120080038813c052011), (63,0x3f01800ad0540278100071), (65,0xfc06002b415009c04c02000f2071), (66,0xe203c01ca0e005782b413a099), (67,0x55407e03941c00c005782b413e09c04c82000e2029), (71,0xe203fc1f20e505782b413e099)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f81678007e1776001f803c8007e00fa001f81f78007e0e0e001f84ae8007e127e001f86408007e08be001f83668007e104e001f80ef8007e0d8a001f81e98007e0646001f81eb8007e071a001f81e38007e003e00778550801de171e00778570801de00ee007f85c4801fe05ea007f8577801fe0dc2007f81c28120a00f30001003cc001c00f30359003cc32b400f30ba3003cc1afc00f303d9003cc0dc400f30005003cc09fc00f30b0b003cc0acc00f303a5003cc0b3400f30827003cc0f2400f303c5003cc0b3c00f30bbb003cc218400f306c5003cc2e9400f303c1003cc154400f303d3003cc0c8c00f303d7003cc0e2c00f303bf003cc0f0c00f30921003cc207400f3020b003cc01e400ff02c3003fc21d400ff085b003fc229400ff091f003fc01fc010703ef0041c0324010708f50041c345c010702bb0041c0ad40965007f842d801fe10ea007f81eb801fe07b2007f81b8801fe103a007f8105801fe195a007f81e4801fe078a007f85d2801fe0782007f81df801fe10c2007f8490801fe059a007f8413801fe03be007f8362801fe0866007f81ea801fe07a6007f85d1801fe0786007f8137801fe1452007f80cc801fe13ee007f836f801fe1082007f8259801fe0972007f815d801fe03ee007f80fe801fe035a007f813b801fe0f5e007f8211801fe0e1a007f8467801fe0236007f8176801fe07ca007f81738104200f30cad003cc2e8c00f30007003cc1afc00f303c9003cc0f1400f30ba5003cc0f0400f303bf003cc000400f30861003cc248400f30359003cc0f6400f30371003cc001400f3027f003cc2c2c00f302b3003cc0b3400f30827003cc0b3c00f30bbb003cc0f4c00f30551003cc0f0c00f306a3003cc01e400ff0bb3003fc2c0400ff0871003fc2b6400ff06a5003fc1f6400ff091f003fc0f9400ff0075003fc131400ff0bc1003fc019400ff0139003fc232c13f500798656801e60792007981e2801e6174a007981e0801e6077e00798351801e6174600798003801e60d7e007981ec801e6000a007981b8801e604fe007981d2801e6103a00798150801e605ea0079850f801e6000200798430801e61242007981ac801e6161600798159801e60aa2007981e9801e60646007981eb801e600f2007f8352801fe0fb2007f848f801fe0612007f8265801fe00a20440803cc2e8c00f303c3003cc32b400f306bf003cc0f2400f303c5003cc2e9400f303c1003cc0efc00f306a3003cc0b3400f302cf003cc2eec00f30861003cc248400f30d0f003cc0fbc00f303d7003cc010c00f307cf003cc234c00f30827003cc0f6400f301df003cc1b1400f30371003cc10cc00f303d5003cc0f4c00f30359003cc0e3400f3093f003cc0dac00f30bef003cc20ec00f3084d003cc0da400f30707003cc06ac00f302b9003cc24cc00f3004f003cc059c00f30067003cc01dc00f301ff003cc279c00f30a11003cc0f9400f30a0301ef401de040600778211801de05e200778176813ca00cf013d0033c047400cf009b0033c01a400cf0cad0033c2e8c00cf06bf0033c0f4c00cf02e50033c0f0c00cf03c70033c2df400cf03d10033c03f400cf07270033c26bc0ae10005816680016195a000581e480016078a000585d180016000e0005835f80016000200058167800161776000583628001607b2000581b8800160866000581ea8001606b2000580028019e00ce0077817c801de1a9e007780de801de0746007781b6801de0fee00778144801de148a00778355801de097600778244801de0d32007781c7801de0ea6007780f8801de0406007781bf801de036a04788033c001400cf02cd0033c32b400cf0ba30033c001c00cf06bf0033c209c00cf03c90033c0f1400cf00010033c0b3c00cf0bbb0033c0f6400cf01df0033c218400cf03710033c1ffc00cf0ba50033c0f0400cf05510033c0efc00cf03c30033c01fc00cf02c30033c01dc00cf08770033c2b6c00cf01bb0033c323c00cf091f0033c1b8400cf03e50033c0bd400cf00790033c020c00cf00fd0033c019c010f06130043c200c1759008386568020e17460083835f8020e07b2008380dd8020e00f2008381668020e0792008381e28020e059e008385dd8020e0786008380ef8020e06e2008386478020e07ca008380688020e0dc20083817a8020e0586008385d28020e0782008381df8020e15b6008383628020e0ffe008381eb8020e07aa008381e98020e078e008382048020e0af6008384168020e152a008385898020e1916008385c48020e07b6008381ee8020e07de008382ed8020e142e008382b28157a00cf00d10033c1ffc00cf03d50033c0f4c00cf00fd0033c184c00cf00730033c200c00cf00670041c3084172500798370801e6059a00798656801e60792007981e2801e6059e007985dd801e607b2007980ef801e60d8a007981ea801e607a600798162801e61a3200798389801e60ece0079822b801e607f2007980fe8108a00ef007f003bc001400ef02cd003bc32b400ef0ba3003bc001c00ef06bf003bc209c00ef03c9003bc0f1400ef0001003bc0b3c00ef0bbb003bc2e9400ef03c1003bc154400ef03bf003bc0f0c00ef03c7003bc1a8400ef0b25003bc01dc00f30bc1003cc241c00f30bad003cc1cb400f300d5003cc039400f30087003cc1a9400f30083003cc2ccc00f30c83003c4021e059a008786568021e0792008781e28021e17460087835f8021e059e008785dd8021e01aa008784138021e186e0087849f8021e011e008784228021e0942008781ed8021e1282008784a28021e05da008780af81a3200ef0cad003bc2e8c00ef0007003bc1afc00ef03c9003bc0f1400ef02cd003bc000400ef02cf003bc2eec00ef0b25003bc2e9400ef03c1003bc0efc00ef06a1003bc01fc00ef0005003bc218400ef0551003bc0f0c00ef03c7003bc102400ef057b003bc021c00ef06a5003bc020c00ef0a95003bc01e400ef00770045c30e401170b930045c0f3c011703ef0045c0354011705650045c205c1571) (ReplayFast.packedGroup 3 0x6a1000fc0174003f06a3000fc01e4003f02b3000fc0b34003f02cf000fc2eec003f0433000fc0f54003f02e5000fc0f0c003f03c7000fc0dac003f0369000fc0ae4003f0933000fc015c003f00f5000fc059c003f001f003bc2f0400ef09b1003bc241c00ef03d1003bc212400ef00d5003bc226415bd001f86568007e0792001f81e28007e174a001f81e08007e077e001f83518007e0d42001f80008007e000e001f81ac8007e1746001f835f8007e07b2001f81b88007e000a001f813f8007e1616001f81598007e00ba001f81d28007e0866001f81ea8007e06d6001f81b48007e0572001f84998007e02ce001f809e8007e00ae001f80278007e17de001f81e18007e0aa2001f84308007e059a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1f85858007e0566001f84308007e0aa2001f81e98007e0646001f81eb8007e0d42001f800f801460d4a005183ec80146088200518028823ea003f0cad000fc2e8c003f0007000fc1afc003f0001000fc0014003f027f000fc0d64003f03d9000fc0dc4003f0b0b000fc0e94003f0c81000fc0f24003f03c5000fc2e94003f03c1000fc0efc003f) (ReplayFast.packedGroup 1 0x1f86568007e0792001f81e28007e174a001f81e08007e077e001f83518007e0002001f80038007e06b2001f85d18007e0d7e001f81ec8007e06e2001f80028007e04fe))))
def a18 : List (Nat × Nat) := [(2,0xfc06002b4150071), (15,0x30015a0a804f0270100071), (51,0x8e83f81f00e506002000fc07101f00c005201a), (60,0x1c20c005682a0100071)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2e5000fc0e34003f038b000fc15ec003f09fb000fc007c007f0a93001fc0e94007f027f001fc1fec007f0127001fc0da4007f0b0b001fc0b44007f02b9001fc0acc007f0933001fc295c007f0069001fc026c007f013d001fc1c9c007f08ff02154007e195a001f85d18007e0d7e001f81e18007e078e001f861b8007e0f96001f82048007e0792001f81e28007e174a001f81e08007e077e001f81668007e059e001f85dd8007e0da2001f84748007e13f6001f85d88007e1756001f81ec8007e07ae001f81ac8007e172a001f83968007e067a001f800f800fe05a2003f840d800fe0ea6003f81f2800fe05d60a9c800fc32b4003f0ba3000fc1afc003f03d7000fc010c003f06cd000fc0f0c003f03c7000fc1024003f03c9000fc0f14003f0ba5000fc0f04003f03bf000fc0b34003f02cf000fc2eec003f08e9000fc0f64003f01df000fc1b14003f0371000fc0f54003f02e5000fc0074003f0a25000fc304c003f0445000fc0f94003f0d25000fc31cc07dd001d81eb8007607a6001d8034800760136001d809e8007602a6001d8393800760856001d841b814d2000b02cd0002c32b4000b03c90002c0f14000b0ba30002c001c000b06bf0002c0004000b02cf0002c2eec000b03d90002c0dc4000b03d70002c0f54000b03590002c2e94000b03c10002c1544000b03bf0002c209c000b0005000ec0e94003b027f000ec2c2c003b02b3000ec007c003b02f9000ec12f4003b04b9000ec0a6c003b020b000ec00fc003b06a1000ec2c94003b001d0024c012400a70d470029c0db400a709ff0029c0d0400a703790029c1c4c00a7050d0029c21fc0b0900498656801260792004981e280126174a004981e080126077e004985d180126078600498420801261a920049843a801261452004985e0801260d4a0049869c80fba007f0265001fc0724007f09ff06a340076000e001d80008007600ba001d8656800760792001d81e280076174a001d81e080076077e001d8351800761746001d835f8007607b2001d800280076074a001d813f80076003e001d817c800760972001d816f80076097a001d8150800760536001d81ac8007606e2001d8585800760566001d816680076059e001d85dd8007610c2001d82198007607ae001d81ea800760aa2001d8350800760c0a001d80278007600d2001d800e800fe1a8e003f80e9800fe08be003f81b6800fe0fee003f8524800fe0682003f81bc82bba003b02f9000ec0b34003b0827000ec32b4003b03c9000ec0f14003b02cf000ec2eec003b03d9000ec077c003b06c5000ec0dc4003b03d3000ec0c8c003b0ba3000ec0f0c003b0c55000ec3524003b03e5000ec2f04003b002b000ec0344003b03ef000ec2854003b001d049a4007e0002001f80038007e06b2001f86568007e1746001f835f8007e07b2001f81b88007e000a001f813f8007e1616001f81d28007e0d8a001f82198007e07aa001f81c58007e186e001f803c8007e003e003f801f8012619220049857f80126031e0049824e8012606da004983fb80126161a0c92801fc007c007f0079001fc0004007f0007001fc0d64007f0cad001fc2e8c007f06bf001fc0f64007f0371001fc0014007f027f001fc2c2c007f02b3001fc0b34007f0827001fc0f24007f03c5001fc0b3c007f0bbb001fc2184007f0ba5001fc0f04007f0551001fc0efc007f03c3001fc0f1c007f06a1001fc2c94007f0053001fc1a94007f091f001fc0194007f0049001fc01f4007f0bc1001fc241c007f03db001fc2ccc007f06a9001fc164c007f003f003fc1d1407bd007d85d1801f60786007d81e3801f6195a007d835f801f6059a007d8413801f606b2007d81ec801f606e2007d813f801f61616007d8159801f60792007d81e2801f6174a007d81e0801f6077e007d8350801f6059e007d85dd801f6164a007d8352801f60092007d81d2801f60866007d81eb801f607aa007d81c5801f600ee007d81b6801f60fee007d8578801f60d32007d82df801f606f2007d8467801f607be007d8173801f601a6007d83bd801f6098a007d83a08308a00ef0ba3003bc0f0c00ef03c7003bc102400ef057b003bc2e2400ef03db003bc1cec00ef00d5003bc1594167900498184801260ffe004981eb8012601fa00498377801260ef6004983aa801260092053e8032c0c2400cb02cd0032c209c00cb0cad0032c0f2400cb03c50032c0b3c00cb0bbb0032c2e9400cb03c10032c0efc00cb0ba30032c0f0c00cb03c70032c321c00cb08810032c0fbc00cb0cd50032c15ac00cb08a3069c4014e195a005385d18014e0d7e005381ec8014e03be0053839a8014e06e2005381c68014e0716005383fd8014e04fe005381d28014e059a005381e48014e078a005381678014e1776005384308014e0d8a005382198014e07aa005381728014e186e005381e18014e078e0053849f8014e034e005381b58014e17de0053841d8014e0e26005380068014e00a20053824e8014e1912005382c68014e051e005385848014e07de005381648014e07be00538321817ea00a303d90028c077c00a307350028c1b1400a303710028c10cc00a303d70028c0f5400a304bd0028c12e400a3020b0028c11cc00a306b90028c279c00a3087b0101400360536000d8422800360526000c800fc01e4003f0001000fc001c003f0359000fc32b4003f0ba3000fc1afc003f03d9000fc0dc4003f0005000fc09fc003f0b0b000fc0acc003f02cd000fc209c003f03c9000fc0f14003f02cf000fc2eec003f0861000fc2e94003f03c1000fc1544003f03d3000fc0c8c003f07ff000fc0f5c003f03bf000fc30dc003f03c3000fc0f1c003f06a3000fc0174003f06cd000fc007c00a30ad90028c021400a301870028c063c00a303e50028c1a9400a307d90028c247c00a307030028c034400a302ad0028c131400a300750028c00fc00a300530028c019400a300990028c26c400a309db0028c275c00a309070028c29dc00a30a390028c15fc00a307250028c110c07ed) (ReplayFast.packedGroup 3 0x1d85ca8007601ca001d8656800761746001d835f800760786001d81e3800760f96001d8204800760792001d81e280076174a001d81e080076077e001d83688007611d2001d8396800761762001d81ea8007605ca001d833180076009e001d809e8007602a6001d800e800fe1142003f8579800fe07be003f85ce800fe0746003f813d820ca003f0cad000fc2e8c003f06bf000fc0f54003f0c37000fc2eac003f02cd000fc0f24003f03c5000fc0b3c003f0bbb000fc2e94003f03c1000fc0efc003f0a49000fc0dac003f03d7000fc010c003f06cd000fc0f0c003f03c7000fc1024003f06d1000fc23a4003f07cb000fc2ec4003f03d9000fc077c003f0371000fc10cc003f03d3000fc0d64003f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1d81e180076078e001d8204800760da2001d8474800760f96001d81e98007606b2001d85ca800760e5a001d8072800760cc6001d800e800fe00ae003f80a9800fe05a2003f82a2800fe1036003f83a9800fe07ca003f817582dc2002f0cad000bc2e8c002f06bf000bc0f64002f0371000bc0f0c002f02b3000bc005c007f052101f240076186e) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1d81e480076078a001d8167800761776001d800b80076186e001d800f800761732001d85d580076174a001d81e080076077e001d85248007607ae001d8021800760d9a) (ReplayFast.packedGroup 0 0x1d8656800761746001d835f8007607b2001d80ef80076059a))))))
def a19 : List (Nat × Nat) := [(2,0x6002b4150071), (6,0xff07e835c1a80be05d82e016e0b205882bc13e096), (11,0x3941800ad055007402200d), (14,0x1f80e506002bc15a08003800a403e01d), (15,0x1ca0e106002bc15a08003800a403e01d), (40,0x7102000fd07a03b01d40e006a02e015e0ad04f827012c08e), (59,0x5540e203f81f00e00600260100078038808003a011)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd84748003607b2000d80ef8003610c2000d81b88003606b2000d82a8800360af6000d800e80036001a001f842d8007e10ee001f85a28007e191e001f85cc8007e123e001f81688007e07ca001f80678007e003e0049813f8012615fe00498585801260bd6004981598012614120049807981312003f0cad000fc2e8c003f06bf000fc0f64003f01bb000fc1b84003f02f5000fc0f0c003f01df000fc0dc4003f0c8f000fc0f94003f0b45000fc0b44003f0c37000fc216c003f0b99000fc0b0c003f03c9000fc0f14003f0ba5000fc0f04003f03bf000fc2b6c003f03c7000fc1024003f02cd000fc0b3c003f0bbb000fc1b44003f08e9000fc1f2c003f07ff000fc15ec003f0b95000fc1cb4003f00e1000fc2c4c003f09cd000fc1cdc003f0151061040036003a000d85d1800360786000d81e3800360812000d865680036000e000d835f800360792000d81e280036174a000d81e080036077e000d8166800360002000d8167800361776000d861b80036000a000d83688003611d2000d85d58003607b2000d80ef8003606e2000d81eb8003607a6000d81c6800360716000d82a8800360af6000d835080036002e000d800f8003604fe000d83fd8003605a2000d8024800361732000d8006801460d4a0051869c8014607de00518643801460bd60051805280146167a005185a380146019e0051859d80146171a005182c980f92001b0c370006c2e64001b0cad0006c2e8c001b06bf0006c0f64001b01df0006c1cd4001b03710006c0e34001b038b0006c1fec001b027f0006c0e94001b02cd0006c0f24001b03c50006c0b3c001b0bbb0006c2e94001b03c10006c0efc001b06a10006c005c001b03c30006c0f1c001b04090006c1b44001b08e90006c2184001b06c50006c1ffc001b04330006c0f54001b03590006c15ec001b093f0006c069c001b036b0006c2fbc001b083b0006c0da4001b07130006c003400a302b90028c014400a705eb0029c127400a70b390029c322400a7058d0029c0fbc00a709e70029c03ac00a7057301f240126074a00498656801260792004981e280126174a004981e080126077e00498350801261746004981e180126078e00498204801260d7e0049861b801260da200498474801260f96004985d5801260d8a004981e9801260646004981ec8012607ae004981ea801260af60049843a8012613f60049854980126103a004983528012612d20049809380126014a0049817a8012604160049869c8012607be004981f78012604de004980cc801261452004984fb8012609660049842080126043a004980fe801261236004982118012618c200498176813ca003f0007000fc32b4003f0ba3000fc1afc003f03d9000fc0004003f01df000fc0b34003f03c9000fc0f14003f02cf000fc2eec003f0017000fc0074003f03c3000fc0f1c003f0409000fc2e94003f03c1000fc0efc003f0c37000fc0014003f06d1000fc23a4003f07cb000fc2184003f03d7000fc1544003f0b95000fc1cb4003f001f0024c2e640093062b0024c00fc00930b8d0024c30e40093008f0024c0fbc009306a50024c031c1571003f8072800fe07a6003f84a2800fe02a6003f80b0800fe0e7a08c6800fc0074003f0ba3000fc0f0c003f03c7000fc1024003f0cad000fc001c003f06bf000fc0f24003f03c5000fc2e94003f03c1000fc0efc003f02cd000fc0004003f02cf000fc2eec003f0c37000fc0014003f06d1000fc23a4003f0861000fc1544003f03d3000fc0c8c003f0875000fc1a94003f091f0699400761746001d81e180076078e001d820480076195a001d8003800760d7e001d81e480076078a001d85d2800760782001d81df80076059a001d800080076059e001d85dd80076186e001d8002800760da2001d8474800760f96001d85d58007607b2001d80ef8007610c2001d81b8800760aa2001d81e9800760646001d81ac80076071a001d81c5800760af6001d8351800760d9a001d800e8007e191e001f81f28007e003e003f81d2800fe04fe003f83fd800fe15fe003f8503800fe1616003f8576800fe05a2003f82f5800fe0d4a003f83ec800fe123e003f80c3800fe031e003f803a800fe07fa003f8381800fe05ae003f8067800fe0182003f8066800fe1732003f81f7800fe07be003f84fd800fe103a003f85b2800fe189a003f8383800fe044a003f8093800fe05ea003f83e9800fe111603ae800fc32b4003f0ba3000fc0f0c003f0007000fc1afc003f03d9000fc0004003f01df000fc0dc4003f03c9000fc0f14003f0ba5000fc0f04003f0551000fc0014003f001d000fc323c003f03e5000fc0efc003f06a3000fc1b34003f03c7000fc1024003f02cd000fc0b3c003f0bbb000fc30dc003f06d1000fc23a4003f07cb000fc2ec4003f0bab000fc2184003f03d7000fc0f4c003f02e5000fc2e54003f072d000fc007c007f0b99001fc0214007f00cf001fc1a94007f07d9001fc247c007f0075001fc156c007f02d1001fc18bc007f0821001fc2bdc007f0055001fc17f407dd001f86568007e0792001f81e28007e174a001f81e08007e077e001f83518007e0d9a001f85d18007e0786001f81e38007e0812001f84748007e07ae001f81e98007e10e2001f84fd8007e0d4a001f83ec8007e067a001f830b8007e0856001f85348007e02a2001f80aa8007e0ed6001f85158007e154a0556800ec32b4003b03c9000ec0f14003b0ba5000ec0f04003b03bf000ec1a8c003b0ba3000ec0f0c003b03c7000ec1024003b06bf000ec0b34003b02cf000ec2eec003b0c37000ec1b44003b08e9000ec2eac003b03d9000ec077c003b0371000ec0f4c003b0323000ec10cc003b03d7000ec0f54003b0359000ec0e34003b038b000ec15ec003b06a1000ec2924003b036b000ec007c003b0b99000ec005c003b001d001fc0e94007f027f001fc1fec007f0369001fc2c2c007f02d1001fc0ae4007f0c81001fc24cc007f05eb001fc015c007f0069001fc1d8c007f0a91001fc02040b8d) (ReplayFast.packedGroup 3 0x6bf000ec0f24003b03c5000ec2e94003b03c1000ec0efc003b06a1000ec0b34003b02cf000ec2eec003b06a3000ec2924003b093f000ec2154003b0941000ec0f0c003b03d5000ec0f64003b0afd000ec0fbc003b06cd000ec0f1c003b0409000ec23a4003b01df000ec2184003b0371000ec0f5c003b038d000ec3094003b0d53000ec0f94003b02d7000ec0314003b081b000ec279c003b0521000ec1c34003b094b000ec0f7c003b01f3000ec06e4003b017d000ec129c003b0af90431400361746000d81e180036078e000d820480036195a000d8003800360d7e000d81e480036078a000d85d2800360782000d81df80036059a000d800080036059e000d85dd80036186e000d8002800360da2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb950005c2eac001703d90005c0f54001706a30005c29240017093f0005c2bf4001703ef0005c002c003b001d000fc2e64003f00c706884002e059a000b86568002e0792000b81e28002e059e000b85dd8002e0042000b81eb8002e1746000b81e18002e05a2000b80058007e1036001f81f28007e1826001f802782f2a003b0cad000ec2e8c003b) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x3c10005c0efc001706a10005c2e8c001706bf0005c0f0c001703c70005c30dc001707cb0005c1024001702cd0005c0b3c00170bbb0005c1b44001708e90005c1cb40017) (ReplayFast.packedGroup 0 0x170cad0005c0f24001703c50005c2e940017))))))
def a20 : List (Nat × Nat) := [(5,0x2000fc072830015e0ad04f02700e0029), (6,0x6002b4150080), (31,0xe046af0e201f40f2061014808003a00c)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4808005c214c001703d50005c001c001707050005c32dc188d000784298001e0d8a000781ec8001e07ae000781ea8001e07a6000786848001e1502000781048121a000b0cad0002c0f24000b03c50002c2e94000b03c10002c0efc000b06a30002c1b34000b06a10002c1ffc000b03d70002c0f4c000b00010002c154c000b05510002c2e8c000b03c30002c0f1c000b054b0002c1674000b0c0f0002c29e4000b05bd0002c346c000b0a6d0002c1df4000b05d50002c0094000b00290002c0064000b0bad020f40006195a000181e480006078a000185d2800060782000182a880006077e0001861b800061746000181e180006078e0001820480006059a00018003800060716000181c68000606b20001835f8000607a6000181ea8000607b2000181b880006000200058167800160d8a000584308001603be000585dd80016000a000b85d58002e0da2000b84748002e001a000b817c8002e0016001d81d28007604fe001d83fd8007605a2001d800e8007e191e001f86488007e140e001f84878007e07ca001f83518007e0d4a001f83ec8007e123e001f85cc8007e019e0074800ec0004003b0007000ec0d64003b0cad000ec2e8c003b06bf000ec0f64003b0371000ec002c003b027f000ec2c2c003b02b3000ec0e94003b000d000ec0be4003b04bd000ec0a84003b029b000ec0f5c003b020b000ec0e34003b038b000ec077c003b07fb000ec0b44003b04b9000ec0f0c003b03c7000ec1024003b03c9000ec0f14003b0ba5000ec0f04003b03bf000ec0b34003b02cf000ec2eec003b0c37000ec0014003b06d1000ec23a4003b07cb000ec2eac003b03d5000ec1544003b06a1000ec0074003f001f0010c2e6400430be10010c27fc004303790010c2bc40043083b0010c21641225001f86568007e0792001f81e28007e174a001f81e08007e077e001f85d18007e0786001f843a8007e1082001f83528007e1452001f869c80fba003b0cad000ec0f24003b03c5000ec2e94003b03c1000ec0efc003b06a1000ec0014003b0ba3000ec0f0c003b03c7000ec1024003b057b000ec30dc003b000b000ec001c003b06bf000ec0f64003b027f000ec0e94003b000d000ec0be4003b04bd000ec0a6c003b05eb000ec0004003b0359000ec0dc4003b0b0b000ec0acc003b04b9000ec0b7c003b02a1000ec0e34003b038b000ec077c003b07fb000ec0b44003b02cd000ec0b3c003b0bbb000ec1b44003b08e9000ec1f2c003b0bab000ec2184003b03d7000ec1544003b06a3000ec2924003b0605000ec24fc003b0bef000ec013c003b0057000ec20ec003b0a3d000ec0fbc003b0707000ec0074003f045f000fc2e64003f0aef05f0400761746001d81e180076195a001d81f7800760566001d81e48007618aa001d84268007607ca001d847c800761406001d81ef800760486001d8110808fa0017000d0005c2e8c001703c30005c0f1c001704090005c32b4001700070005c1afc001703c90005c0f1400170ba50005c0f04001703bf0005c0b34001700010005c0b3c00170bbb0005c30dc001700050005c1b44001708e90005c1f2c0017057b0005c2e540017072d0005c002c003b001d000fc216c003f0b13000fc2e64003f0179039b40076195a001d85d1800760786001d8003800760d7e001d81ec800760002001d80ef8007606e2001d800580076191e001d81f280076078e001d861b80076000a001d83e5800760812001d81e480076078a001d85d2800760782001d81df80076059a001d8167800761776001d83688007611d2001d839680076172a001d80068007605f2001d85d58007610c2001d81ea8007607a6001d81ac800760aa2001d835180076003a001f85cc8007e010a001f80bc8007e019e001f83528007e0fb2001f848f8007e171a001f803a8007e0746001f81b68007e0512001f81688007e0912001f81c781d4a003b0cad000ec0f24003b03c5000ec2e94003b03c1000ec0efc003b06a3000ec2e8c003b03c3000ec001c003b06bf000ec0f64003b0001000ec077c003b0371000ec002c003b0c8f000ec0f94003b03c7000ec30dc003b0005000ec1f2c003b0409000ec0b34003b02cf000ec2eec003b06d1000ec23a4003b072d000ec2c1c003b000d000ec0be4003b0bab000ec2184003b06c5000ec0f54003b03d3000ec0d64003b0551000ec21c4003b09fb000ec1a94003b07d9000ec247c003b0017000ec01d4003b02d1000ec1c8c003b0753000ec1b6c003b0821000ec17dc003b02b3000ec0e3c003b0af7000ec1c0c003b03ef000ec0764003b0c29000ec11b4003b03df000ec0d0c003b0349000ec247408d1001786568005e0792001785d18005e07860017816b8005e0182001780668005e07de001781ef8005e04da0017848e81cc200170cad0005c2e8c001700070005c1afc001703c30005c0f1c00170c370005c0014001707cb0005c1024001703c90005c0f1400170ba50005c0f04001703bf0005c0b34001700010005c0b3c00170bbb0005c1b44001708e90005c1cb400170b950005c0034001702f90005c2eac001703d90005c077c001706c50005c0f54001703d30005c0d64001705510005c1a84001700170005c002c003b001d000fc0fbc003f001f0010c2e64004301790010c2e34004303a30010c0db4004302890010c023c004304890010c1a940043038f0010c34e4004302d103a94007e1746001f81e18007e195a001f80038007e0d7e001f81e98007e07aa001f80008007e0d8a001f81ec8007e03be001f80068007e05f2001f81e38007e186e001f80028007e0f96001f82048007e0792001f81e28007e174a001f81e08007e077e001f81668007e059e001f85dd8007e0da2001f84748007e0e5a001f82a88007e0016001f800e8007e07de001f83508007e002e001f85ca8007e1756001f84308007e10ea001f85da8007e0d4a001f848f8007e1a72001f81688007e1276001f840d8007e0556001f81f28007e0aea001f85e58007e009e0602800ec0a141909) (ReplayFast.packedGroup 3 0x36b0014c230c0053082f0014c1ffc005304330014c0f4c005300010014c154c005303130014c2e8c005303c30014c0f1c005304090014c09240053094b0014c3384005302e10014c0094005303690014c0ae4005306570014c16dc005306430014c2e440053010704484009612ea05148010c094c0c35001f84178007e0ffe001f81eb8007e07a6001f81ed80076186603d08006c1b14001b03d50006c0f4c001b0cad0006c2e8c001b03c30006c0fbc001b02470006c20fc001b01970006c108c001b01fd0006c254c001b084d05fb4002e0d8a000b81ec8002e07ae000b81ea8002e07a6000b84298002e0016000d813a8003610aa000d865b8003612a6000d8382800360402000d8038800360412))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xba50027c0f04009f05510027c230c009f03d30027c0c8c009f07ff0027c0004009f05530027c0c4c009f0ba30027c0f0c009f03c70027c1024009f06d90027c18c4009f01070027c16dc17210049808480126017e06d88014c32b4005303c90014c0f1400530ba50014c0f04005305510014c03f4005305bd0014c30dc005304990014c0f540053) (ReplayFast.packedGroup 0 0x27c32b4009f03c90027c0f14009f))))
def a21 : List (Nat × Nat) := [(0,0x30015a0a8), (2,0xe203f01800ae0540278138071), (3,0x3880ff072037815e08e), (5,0xe203fc1c80e10578280132091), (6,0x7102000e4070830015e0aa050026412204e), (11,0x10007f83841b40c004e814409a011), (14,0x76b07f03f01f007902780f0076037019009004201d), (15,0x76b0e203f81f80f8027809004201d), (16,0x8003f81c20d5068033819a099), (18,0x7203401580a8052828012208e), (20,0x1d003880fe07e03901c20cd06002f01500a004c824411c08003c81c409e00c), (36,0x100071034013c09a03c01800b404800c), (39,0x7402aa07101fc0fc06002a010007103401780a000c)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x518189801461746005181e180146078e00518204801460af60051841680146009e005181f2801460492005186248014607be005180618014601fe0051836c80146020e005183a38014607ba005180948014600c200518305827f2009f03130027c2abc009f00490027c04341a35004381ea8010e06d6004383628010e07b2004381eb8010e07a6004381238010e050a004380cb8010e0086004f82118013e040e004f81048013e03d2004f82438013e12b6004f81008013e0526004f823b8013e08ce004f84a98013e1076004f81a68013e0a4e04488021c065c008702850021c091c008708b90021c0f540087036b0021c1b14008703d90021c0f4c008701d90021c07fc008701fd0021c121c008709530021c1474008702a50021c311c008703b70021c27440087024d0021c11c40ab100198656800660792001981e280066174a001981e0800660aa2001984618006607ae001981e9800660002001982a9800660626001981df800661746001981e180066078e001982048006607e6001985c9800661a9e001985c480066120e001985cb800660bb20019819e8006601fa001984248006612860019853e8006616aa06e48008c16f4002302c50008c32b4002303c90008c0f1400230ba50008c0f04002305510008c0004002305530008c0c4c00230ba30008c0f0c002303c70008c10240023057b0008c20b40023000b0008c00340023001f0008c2f0400230011000cc34fc003303dd000cc05cc17210011816280046001a001182de80046186e0011800580046093200118656800460792001181e280046174a001181e0800460aa2001184618004607ae00118021800460d9a001181e9800460002001182a980046077e001185d18004607860011846280046009e001181598004600360011800c800460022005181f28014612de0051844480146083e0051812480146103e005184a58014600be005180cd8014605c2005182338014609be005181578014600d605308006c16f4001b0c370006c002c001b04990006c0f54001b036b0006c10cc001b03d90006c0f5c001b00010006c32b4001b0ba30006c0f0c001b03ef0006c003400a302470028c20fc00a301970028c081400a30ce10028c009400a303690028c0d3c00a3084d05fb4013e058a004f80058013e0b7a004f86568013e0792004f81e28013e174a004f81e08013e0aa2004f84618013e0ffe004f81eb8013e0002004f82a98013e0626004f85d18013e0786004f81e38013e0812004f82bd8013e003e004f83d58013e0052004f85c58013e0e76004f80838013e0a52004f80b581932005305bd0014c30dc0053000b0014c1264005303d50014c0dac00530cad0014c0f24005303c50014c2e94005303c10014c1544005308c30014c1ffc005300010014c154c005303130014c2e8c005303c30014c03f4005300490014c0f94005302490014c252c005302e10014c013c0053081f0014c030c0053019b0014c0f7c005300290028c0d841461) (ReplayFast.packedGroup 4 0x109000dc006c00af00cb002bc03fc0db1005385d18014e0786005386568014e07de005381238014e0792005381e28014e174a005381e08014e0aa2005380008014e0aa6005381898014e0842005384bc8014e181a005381ef8014e07ca005385fb8014e01fe005380848014e0036005381768224200a302e50028c0e2c00a305bd0028c32b400a303c90028c0f1400a30ba50028c0f0400a305510028c230c00a303bf0028c1a8400a303d50028c000400a305530028c2e8c00a303c30028c0f1c00a300430028c0fbc00a300510029c0be400a709030029c161c00a700550029c215400a7026b0029c30d400a709a70029c0f9400a7005301ef40156195a005581e480156078a005585d280156078200558000801560aa6005582a8801561746005581e1801560842005581ef8015600a6005581f2801560492094a8029c03fc00a701090029c28dc00a7012302e14010e04da00428028c16f400a30cad0028c0f2400a303c50028c2e9400a303c10028c154400a308c30028c0f4c00a303230028c0f5400a300010028c154c00a303130028c2e8c00a303c30028c0f1c00a300510029c0acc00a7001b0029c0f9400a702490029c207c00a70c490029c066c00a703df0029c119c00a700c30029c03fc00a702af0029c13a400a701210029c266c00a70587026b401460b7a00518656801460792005181e280146174a005181e0801460aa200518461801460ffe005181ea8014607a600518000801460aa6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xba5000dc0f0400370551000dc230c003707ff000dc0f5400370001000dc154c00370313000dc014c0037084d000dc09a400370c35000dc269c003703e5000dc0f7c0037) (ReplayFast.packedGroup 0 0x370ba3000dc0f0c00370cad000dc0fbc003703c9000dc0f140037))))
def a22 : List (Nat × Nat) := [(6,0x7101f80e4070830015e0a8050026412204e), (8,0x1c407e03901c20c005782a0132091038808403e01d), (12,0xe203f01f00e006002a00e2060), (13,0x38810007283841800a8050026412208e04001c409c01d), (20,0x7402aa07101f80e4070830015e0a8050026412208003c81c409e00c), (33,0xe203fc1f80e6070833c15e0ac0500270132091), (39,0x35783e0100071027813407803001680a403a00c), (40,0x1c407f83f01ca0e106002bc1500a004e0264122071), (42,0x10007083781800a80500264122071037013c06001d)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1718 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1718 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1718 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1718 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1718 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1718 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1718 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1718 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1718 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1718 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1718 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1718 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1718 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1718 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1718 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1718 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1718 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1718 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1718 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1718 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1718 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1718 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1718 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1718 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1718 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1718 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1718 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1718 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1718 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1718 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1718 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1718 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1718 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1718 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1718 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1718 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1718 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1718 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1718 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1718 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1718 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1718 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1718 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1718 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1718 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1718 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1718 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1718 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1718 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1718 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1718 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1718 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1718 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1718 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1718 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1718 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1718 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1718 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1718 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1718 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1718 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1718 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1718 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1718 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1718 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1718 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1718 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1718 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1718 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1718 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1718 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1718 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1718 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1718 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1718 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1718 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1718 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1718 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1718 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1718 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1718 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1718 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1718 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1718 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1718 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1718 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1718 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1718 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1718 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1718 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1718 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1718 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1718 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1718 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1718 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1718 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1718 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1718 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1718 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1718 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1718 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1718 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1718 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1718 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1718 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1718 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1718 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1718 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1718 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1718 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1718 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1718 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1718 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1718 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1718 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1718 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1718 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1718 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1718 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1718 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1718 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1718 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1718 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1718 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1718 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1718 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1718 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1718 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1718 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1718 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1718 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1718 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1718 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1718 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1718 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1718 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1718 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<1718 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<1718 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 3, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<1718 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<8899) : outRef i%2≠0 → outRef i/2<1718 ∧ newAt (outRef i/2)=i := by
  by_cases he0_70 : i<4480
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
    · by_cases he35_52 : i<3328
      · by_cases he35_43 : i<2752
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
              · have h := routePg42 ⟨i-2688,by omega⟩
                rw [show 2688+(i-2688)=i by omega] at h
                exact h
        · by_cases he43_47 : i<3008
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
              · have h := routePg46 ⟨i-2944,by omega⟩
                rw [show 2944+(i-2944)=i by omega] at h
                exact h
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
      · by_cases he52_61 : i<3904
        · by_cases he52_56 : i<3584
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
              · have h := routePg55 ⟨i-3520,by omega⟩
                rw [show 3520+(i-3520)=i by omega] at h
                exact h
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
              · by_cases he59_60 : i<3840
                · have h := routePg59 ⟨i-3776,by omega⟩
                  rw [show 3776+(i-3776)=i by omega] at h
                  exact h
                · have h := routePg60 ⟨i-3840,by omega⟩
                  rw [show 3840+(i-3840)=i by omega] at h
                  exact h
        · by_cases he61_65 : i<4160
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
  · by_cases he70_105 : i<6720
    · by_cases he70_87 : i<5568
      · by_cases he70_78 : i<4992
        · by_cases he70_74 : i<4736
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
              · have h := routePg77 ⟨i-4928,by omega⟩
                rw [show 4928+(i-4928)=i by omega] at h
                exact h
        · by_cases he78_82 : i<5248
          · by_cases he78_80 : i<5120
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
              · have h := routePg81 ⟨i-5184,by omega⟩
                rw [show 5184+(i-5184)=i by omega] at h
                exact h
          · by_cases he82_84 : i<5376
            · by_cases he82_83 : i<5312
              · have h := routePg82 ⟨i-5248,by omega⟩
                rw [show 5248+(i-5248)=i by omega] at h
                exact h
              · have h := routePg83 ⟨i-5312,by omega⟩
                rw [show 5312+(i-5312)=i by omega] at h
                exact h
            · by_cases he84_85 : i<5440
              · have h := routePg84 ⟨i-5376,by omega⟩
                rw [show 5376+(i-5376)=i by omega] at h
                exact h
              · by_cases he85_86 : i<5504
                · have h := routePg85 ⟨i-5440,by omega⟩
                  rw [show 5440+(i-5440)=i by omega] at h
                  exact h
                · have h := routePg86 ⟨i-5504,by omega⟩
                  rw [show 5504+(i-5504)=i by omega] at h
                  exact h
      · by_cases he87_96 : i<6144
        · by_cases he87_91 : i<5824
          · by_cases he87_89 : i<5696
            · by_cases he87_88 : i<5632
              · have h := routePg87 ⟨i-5568,by omega⟩
                rw [show 5568+(i-5568)=i by omega] at h
                exact h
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
    · by_cases he105_122 : i<7808
      · by_cases he105_113 : i<7232
        · by_cases he105_109 : i<6976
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
              · have h := routePg112 ⟨i-7168,by omega⟩
                rw [show 7168+(i-7168)=i by omega] at h
                exact h
        · by_cases he113_117 : i<7488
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
              · have h := routePg116 ⟨i-7424,by omega⟩
                rw [show 7424+(i-7424)=i by omega] at h
                exact h
          · by_cases he117_119 : i<7616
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
      · by_cases he122_131 : i<8384
        · by_cases he122_126 : i<8064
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<8899 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<8899 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<8899 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<8899 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<8899 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<8899 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<8899 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<8899 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<8899 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<8899 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<8899 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<8899 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<8899 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<8899 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<8899 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<8899 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<8899 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<8899 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<8899 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<8899 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<8899 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<8899 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<8899 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<8899 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<8899 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<8899 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 54, newAt (1664+i.val)<8899 → wantedMask (newAt (1664+i.val))=get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1718) : newAt i<8899 → wantedMask (newAt i)=get4 s23 i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
