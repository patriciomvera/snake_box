import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
  let v : Nat := (if page < 15 then (if page < 7 then (if page < 3 then (if page < 1 then 0x16305a12c3057a16a0b191604bb71668aee5e5978d5e097735d8ca7b29e8bf02d8c2490920b66091cb622d8577a5d84a78057415c0564a7612684a6135c71b5de57705d806715d7c23808dc2361f482345d781ef19a414f053466c19ac14c0a8820f082c20a07a41e607c01e8079c136 else (if page < 2 then 0x3890ffa5efd7af5e9176b3d3cd953660f503fa17bb5ee57b45eb97a85e8d79b5e497885df97765da8cec2ff4c0a3becc083fd4b3f2cf8b493b08ec02d0cfe35da48b23bb479f1e9c79d3ae57ac5e1896025acc71256c96e31d895d3588c6e5e7d7842d4579e5e0d7745d9064b299d75c else 0x56296c4527549c5ae4ddd37acd4235213dd4a49291565d28f47e553847d91f54efd2cd51792814a0145d49fd27e4ef523e49013bb47a93dc48dd2354b2d26a499d26649051d447491d0473d7c45f0d7c15ee97b15ead7a65e757955e2d77f5de176d39c97c05ec17aa5e2976c3d9ce21)) else (if page < 5 then (if page < 4 then 0x109041f107841d106c41a105c416105040b1028409101c406101440410044000ff83ea0f7507a41d1059415d04140bd0013fc4fd63e00f6f3d78f513ce0f183bf0ec439f0d1133f0c933030b6f2d2ca86280498a1f807b01a0463b17342b1093c1f6059010f5c9571e58ed584560d582 else 0x23448d0233c8ce23308cb2324849210483f20f483720d482d20a081b20688112030809202080720148021fb06fe1bf46fa1bb46e71b386c71b006ae1a4047611d446f11b846d11a4468119c466119446111784591154453114445010fc43e10f443b10e443610b842d10b042a10a4426) else (if page < 6 then 0x2b00abf2af8aba2adcab62accaad2ab0aab2aa4aa82a9caa62a5ca962a54a942a4ca912a40a8f2a389282494924248091f24689192458914244c90e243490c242c907241890524008ff23f48fc23e88f523d08ee23b48ec23ac8ea238c8e223848e0237c8de23748dc23648d623548d4 else 0x3124c463114c413100c3e30f0c3b30c4c3030b8c2d30b0c28309cc263094c243088c1b3068c193060ba92e98ba52e90ba12e80b9f2e78b972e58b952e50b902e3cb8e2e30b892dfcb7e2df4b7c2de4b772dd4b722b80ade2b74adc2b60ad72b50ad32b44acf2b38acc2b2cac62b10ac1))) else (if page < 11 then (if page < 9 then (if page < 8 then 0x22a8bf31e6cb391e24d5e1e4ca553910a5318dcd103434d0c342ca4e18c42105fe97f75fc104340cd01440450103e68f963e54f8f3e38f8d3b84ee03b7cedc3b6ced83b5ced63b54ed43ab0eab3aa8ea83a9cea33a88e923a1cdcd3730dc93720dc43700d3934d8d3434c4d2e3454c4c else 0x41a97f95fd97f15fa97e95fa17e55f917e35f897e15f817df5f717d45f417c95f1c01c38113094720daa56755a15b495a05d3d59f5b4574e550153f5ce97385b3d6a55c2d6fb5be53b54f0960b54713bc49b926c49a51fa47a11d547451d640ececf3f907de3a0c67e22b8bf7229cdf5) else (if page < 10 then 0x4bbd2fe486d54d4cb96d656a92bc4244277301d7f4365044d3918db237147c31bd0fbe5fb88584fa130f423c0174aad2b516c0cb238d4970300d7ec1e845d53c1ce4036d0ceb3dd0d583154bb02b8cffc37bc63040e8fa93c80f47215c3af3f88fcd3cbcee53fd003d3abd04c4155072 else 0x48891f05229254585d1c249691c6494d0f85bdc22b0008dac3dc8e3e38d0371070c28b36a016f05c8e5b397830a0c243100da83693c10cd932fccc20e14603069026c09cd228483d4aa4f415ca5cb532d488d25f3da94585a54f5451c14714c1d5f00a5122f482529853b55f641ed321)) else (if page < 13 then (if page < 12 then 0x11e4fa7543d0cf0760c0617e812035297f25538c7901715b1017cf1949817f55238d063c787aa4eccf853078c1f2b90d593158df03b9cbb22b94fa837c4d5a315ceb12a78a9f3e18f5f3c8d71509d83841e80a5a3e0461709bc79703ccd9f0818b5c29c8b5b080812b2efd1f449e1277 else 0x5420fc03d4c28a2d382b516883131d74b1a38f0f831220230388c62035412c4360506240684720fdc40d0f9490a1adc7f923614293ab50162b6cc4834c8d330e801d400b0b6828dc4870cf46242ee43531e48e0f1e60d972bc4dea408837f28cd53307717ef3f80ffe05e45b9542ca81) else (if page < 14 then 0x379c17a0604b404928a5718ccf844aec9fc37a0a263e28289289cd774090b550c701b708487a248fc47a1c4492e2164a0a282c8c1421122137510d0157c61340e03a939d4b27062030808781572be05b822ccda512fca6805f8ef036a42c20b287ab2dc12b437dc2903554b282a20e49 else 0x2d9d251174033200fc0a30cdc0223bb831b3408c750c543940b18d9b09741cf0b0cdf831a821431dc19305dc78a350023128c8da41ea4eef050cc043e4d053404cc1d249cf945cd8d7d2bf05d20cac11933e85bb553ccf92d4938648752b827f4d4b48cc0324b911b348d11b44b9507f)))) else (if page < 22 then (if page < 18 then (if page < 16 then 0x19795a31240e76185103732682960a14daf1d8902537541a61300a203e7c62a0c1c7df2d4cfeb42300630e5cd433f1555e4ab94a34ac1385582953756f503140c159e5bcd73403d158c5fe1516374ce2c51fccf233c401f112cc124a2867b4a38d47364d02340856d756b522506b97ed else (if page < 17 then 0xe7c7db3e901bf38ad5542588300340402e1c546651f101562bcca6b44a8380383848448b0dd825a475e29b103e03bd2ca22e15894e0caea47c55704af807f04a97dd40801a355303300324dda01ad29737d003346d818b28011c3341c2273e656b007dd5ac542405e4f894653504651 else 0x5afd6a33ba42b03ac91795ced55d4e395b953784310e88c5925603570d089591038c673e083ff025c64f2ffd1c000e83280100b450728f054368cef09b824154d42324ee409b22d0b010900e470270bc241e4eeb193460c1e0c7293600d0950a0b38074cb332624964104c3783970121)) else (if page < 20 then (if page < 19 then 0x5a2549958114fd58056565cc57544c5c1095ac80e43cc4ebe5b6ceb73ba8eb33bd010a45c16fa4f156b85c003ac5bf15e04e696d90ed05c03ad56195bbd4e3508d6b55cc15045bad39d5cc95e5579934850e175b5d595da5ccd69e597175a535541a4dad4cc45d938955f95d2587165a else 0x431d3b65acd2c14b994d22b346fc2448c3a24549182b48c3f507956255ad56c30f48c805896ce5a8016339fcec9093824c058410c0438f34040d1855bf91a93f3cecb3c2cf4c25f8fe73fe03c15a88ec80ab42ae0abd5025a1d4ff54040e350053610ee03b126050065d557594665603) else (if page < 21 then 0x160cf2a01b8fcb55c55b23958e023cac2ac57891a6469ce5947ac44157ec7c946b116c51e8fd954992320c84ef52abd12706750c5460d6f545d0d6c358d23b3e6d04d3f1cbbd18acd9a2eed5613f20987558137153a5363522500d3899735430c7ba5bd8cda5cdc97125c80fc5b956c3 else 0x32dd73f5c1085c0e34f143cecfd7044d1aa5c0d0dd061c3653188cdd5aad50d172d7053cf41155d015ef5731517308537d25315184a30f2d04141074b9ce9f55410ef325d14f12c807344d0c6155990ee439cbea395469f1fe86b83a8090239501e512ec4b829cce9e4acd12c09a0587))) else (if page < 26 then (if page < 24 then (if page < 23 then 0x35e54db3e2d2f14ac52c03c5486a3324e5843191364d4437d13a4d681d295b50f2c1145be007432d010b5cf9169036519a48914884dc129c3054c8a35f8f403cf053f4afd58d549529b3680bed48a43402c4d0605ab048d546c30f38ccaef4fb0d743d053b7534d2044d4d3f646acfd8 else 0x44547826106400c806450c940e906f897a3cb07cc4060f914ccd45443d4a022fb0b24467859305785953ce52c54dd4cfb5568f163f68ca33e24fdd0f9caa43cfccd8556c7f24dbcff940005c954acaa35f98cfd4518bd30e587cb44e05884dd8af031d002a0688d720e195563804bdd) else (if page < 25 then 0xc14d1f34f94551fd07f334743bd39e400101b41d23e1cfd135150613e74f3a46a0e03368cba72a1cd520eb415f3dfd35f45fd396579c8531ad52ee45011a13e4113b4d354c0561951146dc0714b6d0ae4db10ea44d43c0535163028ecfa13f4d5c244dcde244791fc45cd1584578fd5 else 0x2f55652fb94ba32e401b392c9822618d75171877b37e91132cb511f3544110171129e3df0c900ef0c843e8cccc224135e2f0161833540361c5045825e4dd144f03244f9cf880e1c9fe42392d8329c779260c9960360ce13998ce2338d4ad0e410b243b0a4f0314f332c78f37170d6ad)) else (if page < 28 then (if page < 27 then 0x438d15633d435d01e07441d4118d0d3d5fd395ccf74ab478e3940ce839ac544151819f32f0be0464059404350a3316008d37f8dfb48ace9b3a24354125c2d01c755d802ec985151c77c33a4dee44654b645705ce3a7072d42e0cd645891512c18f1f0d8c0d425080a93a20ee40134c39 else 0x31b4ad54d4085f12d113a375c14b1ec49460298b102c34aff1e14b000d9c02d56d855e027d0ba4ca8cc832a90b642e478f0c041951e411f34ba53671cc05b71e683293380311426c72a1834c9b02c8beb2f90bf84dcc34b05f43641e583831e702ba0d4074502b82bb126494714a0c5b) else (if page < 29 then 0x3044ca42c6094b10e84402cacbcc22a0293169042230a54143820bdb2f8c8a12f28ca63204c80320c447112895025445a62f613e60dd8bb331743ba2ed094f25683be39ecab130806d5399d3e539384e2262096314214df3314c601431009139cd6a2dc4b2001ed4150d489653f78381 else 0x5fec6dd1b5cc690eac6ff50746e31b846970164d6b43fc0e04b788421190e704304e6345a8c7f16b50d51a44e6435a405131f84480f690e55390c852598d3d50cd4301c0509f33b82fe5770e6f0e2c9521680b07167c0eb0e98ccf2f55069169c35f2c2cbb5)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 15 then (if page < 7 then (if page < 3 then (if page < 1 then 0x1e787901e3cb165eb17ac16cc9554c04791313c19924c879913357ac42e43dd55a45462df44275eb094c0f80399112cb2545483dc5eb0b7c5eb00001744756338c3190f797ac10f80bb31cc23031397ac0f6c94f0b10ce625403480f844b21c0c8a41e697ac1c100013dc03b13dbcc74 else (if page < 2 then 0x5eb17ac5eb10d44cfd7ac16ec4292bf57ac2fcc9581e544d15eb05975eb17ac5eb17ac5eb17ac5eb04285eb17ac5eb17ac2c2d2ac5eb17ac5eb054026684ce155895f5eb17ac1298f923f450ed4bd57ac5eb17ac5eb17ac5eb04221e397ac34a444c107c3da1e7c79712a072b447439b else 0x5eb019a5eb17ac5eb17ac5eb17ac5eb0fdb5eb094d2664c065eb17ac5eb03e35eb07a00e6831c11a17ac5eb078b16e11cf43a8d2e31557ac16e4cb45eb10885eb17ac42e8dcf50640975eb17ac5eb17ac1e84b155eb17ac2f4cbaa5eb05b542182c30f7d7ac448d0a433697ac2ea50b3)) else (if page < 5 then (if page < 4 then 0x5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac2a997ac1e6d7ac5eb17ac5eb17ac148506d5eb17ac5eb17ac5eb01b15eb17ac5eb17ac5eb17ac5eb04155eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac237c4ae44897ac0f897ac5eb17ac else 0x5eb17ac5eb17ac32984bf5eb17ac5eb17ac5eb17ac5eb05ba13417ac5eb17ac5eb17ac5eb17ac5eb17ac5eb09880b052fe0be1355526d7ac43357ac5eb17ac5eb17ac5eb17ac5eb03d95eb05c15eb17ac12b57ac5eb17ac447d7ac5eb07965eb10a05eb17ac5eb17ac5eb17ac5eb17ac) else (if page < 6 then 0x5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb0c955eb17ac5eb17ac5eb17ac5eb05c05eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac else 0x5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac))) else (if page < 11 then (if page < 9 then (if page < 8 then 0x5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac else 0x5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac) else (if page < 10 then 0x5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac else 0x5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac)) else (if page < 13 then (if page < 12 then 0x5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac else 0x5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac) else (if page < 14 then 0x5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac else 0x5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac)))) else (if page < 22 then (if page < 18 then (if page < 16 then 0x5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac else (if page < 17 then 0x5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac else 0x5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac)) else (if page < 20 then (if page < 19 then 0x5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac else 0x5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac) else (if page < 21 then 0x5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac else 0x5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac))) else (if page < 26 then (if page < 24 then (if page < 23 then 0x5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac else 0x5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac) else (if page < 25 then 0x5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac else 0x5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac)) else (if page < 28 then (if page < 27 then 0x5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac else 0x5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac) else (if page < 29 then 0x5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac else 0x17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac5eb17ac)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 15 then (if page < 7 then (if page < 3 then (if page < 1 then (0xe20310148047880c405a011e203101680a7101680a4023c406202f008f101880bc053880bc052011e203101780b7101780b4023880bc05a0299784b65e12997847e5e119978447f01780ac04f880bc056027e206d01880b7680c405a02bd603b015802f580bc05600bd603b01780afb01780ac017ac05e02d015f602f01680ae5211d948447480c4052027ce02f013801f7017809c00f780a404e007dc05e029013c201d00c8046100f80640230807c03a0118403e01d00cc7c23b1f08cc7c223f807c0360178e8446d807c03600bec03e01b005db00e806c017d807c03a01bf807403600b8c8446c806402e0098403e01900bee01f00b801f700c805c00f5c03e01900bee01f00c805fe01900b801f1016804401b3403a00d005cd00880340176804401a00bc4052011004c20190088026480a4032009920190088026900c804401348064012007,0xa400a1209e409b60989095b092d090008d208a508780862084c08360820080a07dd07b007820754072606f806ca069d066f0642062c061605e805ba058d05600533050604d904ac047f04690453043d041003fa03cc039f037103440318030202d402a7027a024d021f01f201c60199016b013d011000e300b60088005a002d0000) else (if page < 2 then (0x7f03e81ec077fc0fa07b035de42e37909dde425f79088ff03b819c0afe40ee06701bff03c81dc06ffc0f207702bff03c81dc0cf710b0dc429f710a4dc42777109bdc425f71096dc42537108fdc423b7108cdc4223c40da069018f1036813405bf40e206d016fd03881b409bc40da06b016fd03881b40d7e40d2049014f10348124053e40e2069014f903881a4093e40d2067024f1034819c053e40e2069033d84223f40ba04d00efd02e816c09be40b204900cf902c815c033640ae04900cf902c815c0934f09dd3c23ffc07e02f00fff01f80dc03ffc07e037017fe037017807ff80fc07601ffe03f01d80bff01d80bc03ffc07e03b01bfe03b01b80be7612f9d847e740ba03d00f807803b01900aa6e12f9b847e6e1199b84466c0b601f00e006e032013005a6c0b603b00f8070037019009a62109,0x9af09810953093d0927091108fb08cd089f08710843081507ff07e907d307bd07a70791077b0765074f07390723070d06df06b106830655062705f905cb059d056f0541051304e504b704a104730445041703e903bb038d037703610333030502d702aa027c024e022101f301c601b0019a01360120010a00f400de007a00160000) else (0x7883a41ce0a9f1074839c193fa0dd0668277841ba0cd04ef083641ae0c9be05e02ec1640aa04d00ebe817c0bc05d82c815403abe05c02dc1640a604b00dbd817c0b805b82c812c036bf05b829c12f760af055822fac15a0ab045f582ec15a0abaf05682ac117ce0b7053821f9c16e0a9053db82a414e087af054829c10fba09d04d825674136095046ed82ec13e09bdb04f826c1177609f04d822f6c17609d04ddd827413608b9f04e826c117b20a104c825684132095044d0826412e089a104c825c12bae0b704b821f5c16e09f04be8824411a089a104882341139a0ad0488236b413a08d045d6824411a08b9d0488234117920a904c822724152089043d48264112087c9048822410f52091044821efe17dbf85e6fe171bf853efe13bbf84defe12fbf84b6fe129bf847efe11dbf8466fe111fe07b03b80fefa171be84eefa137be847efa111fe07b035816fe81ec0d603b,0xa970a680a390a0a09db09ac0956090008aa0854082507f607c707980769073a070b06dc06ad067e064f062005f105c2059305640535050604d704a80479044a041b03ec03bd038e035f0330030102d202a3027402450216020001ea01d401be01a80192017c01660150013a0124010e00f800ca00b4009e00880072005c002e0000))) else (if page < 5 then (if page < 4 then (0x2b815809001700b0021fc0a804801f8050010fc05402400f80280087c02a01200780140043c015009003800a0021c00a80480180050010ba05402400740280085702a012002e0140042b015009001600a0021fc09e04801f803c010fc04f02400f801e0087c027812007800f0043c013c0900380078021c009e048018003c010cc04f024009801e00864027812004800f0042b813c09001700780215809e04800b003c010a804f024005001e00856027012002c00e004380130090030006002101040ff81ffec0f7f2079f703bf881c7b40dbd2069e5032ef817f740bbb2059d702bea8157440a39a04dc9024df80fecc06762031af017d680b6ac05752029a7013d080867c03f3601b9900ccb805e5402b220118d006c5802e240130e00785002c041fa0ed06eff83ec1d60dbff07b839c16ff20e906482a7c41d20c9054f4839c1920a9,0xa2209d90990094708fe08b5086c082307da0791074806ff06b6066d062405db05920549050004b7046e0425040f03fa03e503d003bb03a60391037c03670352033d0328031302fe02e902d402bf02aa02950280026b02560241022c0217020201ed01d801c301ae01990184016f015a01450130011b00eb00bc008d005e002f0000) else (0x3c015009e03800a003dc00a804f018005001ecc054027809802800f6402a013c048014007ad815009e01b00a003d5c0a804f00b805001eac054027805802800f7f03c013807e0380073f81c009c03f0180039f00e004e01e00c001cf007002700e006000e7f032013807e02400738019009c0300120039c00ba04e018007401ce005b02700c003600e7802b813807001700738015c09c03000b8039c00ac04e018005801cae056027005c02c00e7f02a013807e0140073f015009c03e00a0039f00a804e01e005001ce005402700c002800e5702a013802e01400738013c09c0300078039f80e004c01f00c0018e004c01cc0c0018e006602600c004c00c7002e813006001d00638016c09803000d8031c00ae04c018005c018e005602600c002c00c7002a013006001400638013c0980300078031c009c04c0180038018fe07e02400fc07c0087f03e012007e03c0043f81e009003f01c0021f80f004801f00e0010f807802400f00700087f038012007e0300043f01c009003e0180021f00e004801e00c0010e004801cc0c0010f007002400e00600087e033012007c0260043801980900300130021c00c80480180090010fe05d02400fc03a0087c02e812007801d0043c017409003800e8021c00ba0480180074010fe05702400fc02e0087e02b812007c0170043e015c09003c00b8021e00ae04801c005c010e005702400c002e0085d02b812003a0170043f815809003f00b0021f80ac04801f0058010f805602400f002c0087802b012007001600438015809003000b0021740ac04800e8058010,0x122611dd1194114b110210b9107010270fde0f950f4c0f030eba0e710e280ddf0d960d4d0d040cbb0c720c290be00b970b4e0b050abc0a800a3709ee09a5095c091308ca0881083807ef07a6075d071406cb0682063905f005b4056b052204d90490044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000)) else (if page < 6 then (0x3e01740a803c00e8051e00ba05401c0074028e005d02a00c003a0147f02d815007e01b00a3c016c0a803800d8051c00b6054018006c028ba05b02a00740360147f02b815007e01700a3f015c0a803e00b8051f00ae05401e005c028e005702a00c002e0146602b815004c01700a2e815c0a801d00b80516c0ae05400d805c028fe05602a00fc02c0147e02b015007c01600a3e01580a803c00b0051e00ac05401c0058028e005602a00c002c0146602b015004c01600a3201580a802400b0051740ac05400e8058028b605602a006c02c0147f03f013c07e03e007bf81f009e03f01e003df80f804f01f00f001efe07802780fc07000f7e03c013c07c038007bf81c009e03f018003df80e004f01f00c001ef807002780f006000f7002780e606000f78038013c070030007bf019809e03e013003df00cc04f01e009801ef006602780e004c00f70033013c060026007bf019009e03e012003df00c804f01e009001ef006402780e004800f7e02e813c07c01d007be017409e03c00e803de00ba04f01c007401ee005d02780c003a00f6402e813c04801d007bc016c09e03800d803dc00b604f018006c01efe05702780fc02e00f7e02b813c07c017007be015c09e03c00b803de00ae04f01c005c01ee005702780c002e00f7f02b013c07e016007bf015809e03e00b003df00ac04f01e005801eac04f01cc05801ef005602780e002c00f7002b013c060016007b3015809e02600b003d900ac04f012005801eae056027805c02c00f7f02a013c07e014007bf015009e03e00a003df00a804f01e005001e,0x122611dd1194114b110210b9107010270fde0f950f4c0f030eba0e710e280ddf0d960d4d0d040cbb0c720c290be00b970b4e0b050abc0a730a2a09e10998094f091308ca0881083807ef07a6075d071406cb0682063905f005a7055e051504cc0483043a03f103a8035f031602cd0284024801ff01b6016d012400db009200490000) else (0x7c02b80f00730177f03c015c07e03800bbf01e00ae03e01c005dfc0e005701f80c002efc07002b80f80600177c038015c07803000bb8015c07303000bbc01c00ae038018005dc00cc057018009802efe06402b80fc0480177c032015c07802400bbc01900ae038012005dc00c8057018009002efe05d02b80fc03a0177e02e815c07c01d00bbe01740ae03c00e805de00ba05701c007402ee005d02b80c003a0176402e815c04801d00bbf016c0ae03e00d805df00b605701e006c02ef005b02b80e00360177002d815c06001b00bbf81f00ac03f01e0059fc0f005601f80e002cfc07802b00f80700167c03c015807803800b3f81c00ac03f0180059f80e005601f00c002cf807002b00f00600167002b00e606001670032015806002400b3f81740ac03f00e8059e00ba05601c007402ce005d02b00c003a0167f02d815807e01b00b3f016c0ac03e00d8059f00b605601e006c02ce005b02b00c00360165d02d815803a01b00b3f815c0ac03f00b8059f80ae05601f005c02cf805702b00f002e0167802b815807001700b38015c0ac03000b8059900ae056012005c02cba05702b007402e0165b02b815803601700b3f81f80a803f01f0051fc0f805401f80f0028fc07c02a00f80780147f02a00fc0730147f03c015007e03800a3f01e00a803e01c0051fc0e005401f80c0028fc07002a00f80600147c038015007803000a38015007303000a3c01c00a80380180051fc0cc05401f8098028f806602a00f004c0147c032015007802400a3801900a80300120051fc0ba05401f8074028,0x11ff11c3117a113110e8109f1056101a0fd10f880f3f0ef60ead0e640e1b0dd20d890d400cf70cae0c650c1c0bd30b8a0b410af80aaf0a660a1d09d4098b094f090608bd0874082b07e207990750070706be0675062c05e3059a0551050804bf0476042d03e4039b035f031602cd0284023b01f201b6016d012400db009200490000)))) else (if page < 11 then (if page < 9 then (if page < 8 then (0x7a03b00efa03b016f901c8067c80e4053c80a4033e4072037e406e019ea025ea03df404bc8057a80cfd019f2033ec06e033b4052025e806402b58034017da8eafd00e5bbb0db3fc0fc07c01f80f8078fe07c01f80f0073fe07e03c00fc07c0387f03e01e007e03c01c3f01f00f003e01e00e1fc0fc07001f80f8060fe07c03800fc0780307e03e01c007c03c0183f81e00e003f01c00c1f80f007001f00e0060f807803800f00700307f03f019807e03e0133f81f00cc03f01e0099f80f806601f00f004cfe07803300fc0700267e03c019807c0380133f81c00cc03f0180099f80e006601f00c004cf807003300f00600267003300e60600267803801980700300133f81f80c803f01f0091fc0f806401f80f0048fc07c03200f80780247f03c019007e0380123f01e00c803e01c0091fc0e006401f80c0048f807003200f00600247f033019007e0260123801980c80300130091fc0fc05d01f80f803afe07c02e80fc07801d7f03c017407e03800ebe01e00ba03c01c0075fc0e005d01f80c003af007002e80e006001d7f03f016c07e03e00dbf81e00b603f01c006df00f005b01e00e0036fe07002d80fc06001b78038016c07003000db801740b603000e806dfc0f805701f80f002e,0xe5b0e3b0e1b0dfa0dd90db90d980d780d640d500d3d0d2a0d160d030cf00cd00cb00c910c710c590c410c290be00ba40b5b0b120ac90a800a3709ee09a5095c091308ca0881083807ef07a6075d071406cb068f064605fd05b4056b052204d90490044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000) else (0x3b583f00f9da0e83cf8e2fc08db7ac0d13ab8d0fa20cbfa18cbb978c6f970c6b8d8bf78d0bf37e8ba77e0ba3698aff160863f90f2f4c192e482fdaa808604200180097e04001fc0fa06e02f00f8077dc0bb05802bc14c08ee606b032018e086bc01e40ec0740388160071d60cb055fd83ac157f60eb065f783ac157f60ef075f683ac157da0eb065fd83b41d7de0e7053f4839c14fd60e5e7072fd836c197b20d7063ed835f6c1abae0d5f405e02e01640a404a598256ec16e0b3ad054829674132095cb046822eac11a08b9b046822f1c14e087a704b821f1c11208797044821e2c10ff40f2075da06b025f7034819fd816c037dc0ae047b205700bfd01e8077e80f405be80b403bf407a03b,0x862083d0825080d07f507dd07c507ad0795077d0765074d0735071d070506ed06d506be06a70690065105ed05a40568051104ef04cd04ab0489046704450423040103df03bd03a803930371034f033a0325031002c702b20290026e024c022a020801e601c401a20180015e01490128010700e600c500a400830062004100210000)) else (if page < 10 then (0x1bc0be050027c12c08ede05f028013e09a0475c02c01520a60520223e01e00e90730390151e00e00688330190090fc07803b41d40e40667e03b41d40e406602b3b01780b00568290119980ac04e02341140848e00ec03e01d00c8033ab1c0c0fa06d03300b7a01c0ef008003c81d00e206701bdb024006c0108003f81f40dc06c02f016c09a03ebc02000fa07903b01a0071c00cc06402e80c003a9d02e80f403e01d80a8035980c805d0260074018e806ed03501980c9c08d6369813801c8003e01c20dc06a03401900a004c7702f81600af055023b3013809004682281095500140060026e02f014009d04d0232f01600ad05502901197004001c40dc06b02680c00237004001c40dc06802680c2f808003e81d00d805c01e5f810007f03e81b80bc03b00ff5638183900e206d03300b7761abef007d03c81c4092019e406a03301900b405602a00880250c07e60d00287943a105e00f3a01bb82e0071bb0d3416003092c45906f017b1b17e416c036c6c5f905700bafd174415802cbf45d105400a261125c1dc0ec03701b32f18d417403abf05a609400a4c307a01d3811bb41c0060db46af06b03500ac054db06c306b015ad415fc13801cb4811c00ee58717073019b961c0c1c8064db06af06a0153581a1c19804ceac72d07501aaaa022810800a00268832e8320091da41f80f803e01e3b583e00f1dac1fc07e,0xfe50f9c0f530f0a0ec10e780e2f0de60d9d0d540d0a0cbe0ca60c4f0c200bb00b590b100ab90a700a310a1909f40983093a08f108bf0876082d07c90772071b06b7065e064605fc058d055b052a04f904c8049604640432040003ce03820350031f02fa02c8027c024a021801f401c20190015e012c00fa00bb0089004a00250000) else (0xe705c02c01520a40445b82c01520a404c821fc419a0ad05482777c13c09c04d822bf81f00f707302db9815c0a8053821ba815c0ac055822b9816c0ae053821b6813c09c04d822b5013809804a8213f01f00f507203523805c01e008003a014005c20090028008002400c004bc02000f207603a01600717e04001fc0f4076037017af808003e81e80e806c01e5f00fa07a03a01b00b803c9701b807c030017809801d2803400e006002901200225806c01e00c005a0240065e010007903a01a00b003888014004001100700300111002800c002200e0060022fc08003f81d80dc05e01f5f810007f03d01b80bc03e8f017807c01f00d005801d1e02f008003e01a00b003a3c05e01f008003e0160074b80dc03e01780a804c00e9701b806002f015009801d7004001c40dc06c0340142e008003881b80d80680185c010007103701a00a0030b802000e206e03601400612e03700f806002f015003a3005801c008003201600a46007002000c80580280088e00f004001d00d00500191c02e00f004001d00a0033c41920b805682a4111c20b804c8258128088fe05f82e816c0ae04f7b03781b00d7063025bf81e00ef075039815d0107f03f01f00f00707802c415c0ac0540243a01700b00548290111940aa04d023811808bbe02000fa07a0360173e81bc0dc06d8328135fe0fa07b03b81bc0bebc02000f20760340163f01ba0da06a0330139f80e006e835019809cee05802bc1540a60477883b81d80e806802c25806c01800b405400ce806c03401920c60446802c01400910470223401600a00488238119c20de06e03601a00a08003c41dc0ec06802c3201300900448218109c00a104f0270130090,0x1358130f12c6128a124e121211d6119a115e112210e610aa10530ffc0fa50f4e0ef70ea00e490df20d9b0d440ced0c960c3f0be80b910b3a0ae30a8c0a3509de0987093008d90882082b07d4077d072606dd0694064b060205b9056f052604dd0494044a040103b8036e032502dc0293024a020001b7016e012500dc009200490000))) else (if page < 13 then (if page < 12 then (0x2bf0240021ac41c0060cd05e02c015a0aa0527c839c1900b0054829013009004255400c8044014009e806ed03e81b40cc02daa8013aa804d008803400df20e705f02ec16e09601b73e376f602ec1600ad05502a6fc08003f81f40dc05e01d80bfab1c0caa812e037019007c03001780a401c004f107282ec15e0adeac7032aa04b80dc06401f00c005e02d00700135783800c005a02b0152ec14009d04a0230117da8e07d80e106803341940ad04ece817407f02e816c07c03c01d80cb5881680ac054e046af03c81680b2019e106d82ec14009d04a74007001a80cc0640305f905b02b806c02ec6c0b605700d805d74c150028bf60b601b5fb05700bb1b82e8075ab819804cbf00ac0165f805400a36d83800c197017403ac680b601b63405700bb4303200917441580a801600a2fd02b015002c01471607203800c8060db20e006d01800b5c08d5e0d702d0153f81f00f707303663803c01000740340190064b80fe06b01f00c005e02a0075e010007903a01c40920199401a00ca03801800a404df00e003c01a80cc06403047009a03c01000740340148e017007801f00e80500197803f81e40e204901b80665803c01800b4054011002de010007903b01d0092038b8812805401a00700300177f03d01b80d806b02500aafe07603701a00ce0460135f40f406e03601ac09402a88812805401a007003001711023009802c00e004001ee007f03e81c40a002f016f402e01600a9052021eec1600ad0520244117a00b0050026c12208b,0x11561131110c10c3105310140fc80fb00f710f1b0f030eba0e560dbc0d800ce60c9a0c510c390be30b720b400af40aab0a5f0a2009e109bc09970972094d0928090308de08b90894086f084a082507e607a70768072906ea06ae065705f3059c054504ef0498044103ea0393033c02e5028e023701e00189013200db009200490000) else (0x7403981700b605802b81520a4eac70307303900cc064eac7030bc03900fe07903881a80c80588003881b80d805001e00c005a0240064001fc0e206702f00dc06002f0157d028013406002000e805002200e8003e81e80e8071037014005a011b803e01e00dc03e01d00d006401d0007903881240600290100066e0080038819c0a002f014df00fe07d03a01c40d603cfe07001f80d406603201823807d026808003a014008c7009a03b010007403200bbe02000fe07d03a01b00771c03e813405a02000e8053e41ae0bb05b827c06dd60cd05d82c015a08cbc01fc0fa07902480df9f83f81f807e03e73f07f03c00fc070e820f004801c002174813809000e0042e9027812001e0085d204c0240030010b4e0c804f012003d74813c09800f0062e9027813801e00e5a7054027805001ef106482b4152099b4e0fc06401f0091cfc1f80f003e01c3a083c015007001474107802b80e002ee005b02140c0036e006a82d80c00368003f81c40ce05e02800f806002f0075e025008003c81d80d00300148023901a80c8037017809c02400a0024001fc0e206b02f014007c030015c001f40f206701b80c00520248e016c09a02000e80680280118f017807c03b010007c03a00e8003e81d00b603b01000740290007903881b80ca03b01780b65c06e01b80c005e02900f803be81e40e206e0280124060019be02000fe07d03a01340777804001f40f205701b8066f008003f81e40e806801bee03600ec06e02f01680a76c17c0bc05d82c815403ad620f00384b80e206e01f00dc05e0290074001c40dc06c03400dc05e0290126382b81500a7aa802900c8028013d5cd63d58e0607d03881b40cdfc0cc05601f80fa071036d001c00c004001900b005002200e0047f03c015c0ac03f00c4023f20e705b82c01520a4c6c5d105702a006e027,0x14eb1488143c13bc133f12cf126011f01181111e10c71070101a0fc30f6c0f150ebe0e750e2c0de20da30d640d250ce60ca70c680c290bea0bab0b6c0b300af10ab20a730a3409f809bc093f08ce085f07ef078c072806c4066105fe059a053804e1048a043303de0388036302ff028f02600221020901bd016700eb0095004c0000)) else (if page < 14 then (0xfd06d82f81760b204f80eac0140070030010006402801100700222005001780a40400110070022e008003881b80d8050014de02e81600ae056829011808abf45d105602a004b74813c09c04c007802babc1c006a03301900c1e20eb05e02c015a0a40465d204f0270130090010e5e31a83e817c0aa05280ea000e206e03401340700300148098049c00cc05601f40e206d0304001c40d806802800f006002d0120032000e206e034014007003001480980490007f03c81d00dc06802f00f806fc0c1e0070cb813a05d01cc07c03c0154780bc037017808003e01900744410007903881240400190044e817403e01e00ec06400d005f030bc03f01f00f00390124033ac09e04c025c113740120010ba009800c5d004f007ae80270039740b4e022ba45a90115d22d3827804401ebb04f826c10c084f807803901900b805802a4148088fe07e036817c0bc05d82c813408b01d7403201700b005682a41300900425d004e02600420118003e81e40ae0370100064029ac40e797025c0ba05702b00dc03e018003b1a02d815c07f01fdc010007903881b80a0030014de01f00e004001f00c805802800e0045e02e00f807602000f807402800eba01f00f007603201800bc04c01a008802e5c06e01f00c005e02900f801e5807d03580bc05a029bf40ac05401c4062011be02000fa074036013403b7804001f40f206802b80e2e9027813802100c80466c0b603b00f807603801b809a20050018007402200e00475639685f01fe0fb05d82000fa05c026de010007d03c81a00b00388801c40a002900f806402200e8801c40a0029010006402200ed6207902d01640339701740ae05600aeec1600ad05502901190007f03e81d00dc05e02680f80772c03600f006002d0148033e41ce0be05b82c8152036ed46af0b802000fa0710370140060029c680b605702a004fd00d5e17e04001fc0fa06e03201780a803e,0x15c4156e14f2148e143713d41395134912fd12a7125b12021185112f10b210350fc50fa00f470ee30e7f0e1b0db50d790d540d2f0d0a0ce50cc00c9b0c5c0c200bb00b330ac30a840a210a090996095708f308770808077e071a06d00684062d05d6058a052604cf044f03f80394033002f102b2026901f901a2014c00cc008d0000) else (0x3b518d417406601780afa81c20de06a03401980cb064028013008abf02000fe07d03701900bc05401b808803e012c680ba05601b807c03b01900c005e01a00755402f017007c03c00f807403200e0060012aa04440dc05e01f00c005e02000f80640090007f03e81b80bc03b017808003e01d00755403701a007c03801780b405200e0040013ab1c0c2f80e404001f40cc06402d81377017806e03001780a404001f00c803af013605b02000fa07903380f806e032fe07d03c81b80d005e02c00ec07002fdc05e01b80c005e02600f807403200eeac70309701c40c803b01b80c005e00edc05001f00dc05e029010006402200efe07d03c81d80dc06801f00ec071780b803e01d808003e01d0070032000fa07103701a007002d01480234014006002901200800320110077f03e81e40dc05e02680f80773605b01fc0ce03801b80c805f4007603000e806402200e005ff03e81e40dc05e02e00ec05ff40a004d01800740320110047d03c81c405a0290060022f008003e81e409202900cdf02dc1640a904c821c06d1e02f00ec05e01f00c802e5007903380c005e0290125e00fa079038819c0ae038d5e0e003c81680b2019be02000fa06b02d81365006801780a4022007d5e0fc03881b40cc02de820f007001c00c1cfc1fc0f803f01e39f83e01e00780386a82d815c03601774107c02780f001ed5e0e00398183ec1ee0ef0725e026c0f106482d81600a904c82000f207601f00dee20d0050024411c06c03400f007003001680a6fc08003f81f40dc06402f015007c037011004a3c05e01b808003e01a0075d0016809402400a00363405702a0120031c680ae05400c40239a0bc05802b41540a9bf00ac05402400633a05d01fc0fa03e01d80c8055fa0cd05682a4123e20b80548298148088bb05802bc15a0a40465d004f0260120021f907403601ae0be05b825806d920910450226bf00dc03201700500134015a0a9050024411d5a091046821b2415208a044e682b411a086d006682c01520a0048823a2810c084,0x172a16de165415bc152f14a21415138b12fe127e120211841108108c100c0f900f210eb20e420dd30d710d0d0cab0c490be70b920b3b0ae50a8e0a3709e00994094a090008b40875083607f707bb077c074a071b067605de054604ef04a30464042503dc039d033902fd02b4026b022c01c9019a014e010500d600a7007800220000))))) else (if page < 22 then (if page < 18 then (if page < 16 then (0x197026c0ba05b02b815003800b7883b81d40e807203401980b00565d008c027013003801480580239701740b603f80fe3005702380e004001900a75635781ce000f207603a01c40dc06802800e00612c03600ec06002f01680332e02e815c0ac04f027007c0300100033ab1c0c2f00ff07b839016e08003c81c40cc038bf00a804001e40920300100067b51cfc1e0070be05e02ec1640ad04e822c0751801b808003e01900a00225003701780a4048019008d54011f4107f03800fc060ba011c04f027009a03b0100052f017007602f010007c03a0140075d004f02700b601bcb813a05d027813803e01e00c8055ac40f207103501a72015009804b8224109d00dda55409701b80c803e01d80c005e00e00276a31a84b817406e01f00dc06002f0076362fc82f81700b2053025806dac41fc0710378193c41c80bb05b82b4153ac0cd05d828013a08ce106e835813bc20d605d828013a08ce606682f015a0a9048dd02d8167d40e405b82a414fda0e606682b7ab81cbb51d040e5de0e907202af681ac0d4ea0730392aa04b00d803b01800b4022005f907503a4153da0e7ffa0e607202ec1600ad0525f02f01760aa050027411808b01d5f010007d03d01e409a03cd606682ec15a0a004ee3405702a00e2031c6c5d105702a00e2031ba411804f027013003801b808804001e00500200099781740b604800cc0219781740b605700cc05d960bc05802b414808bba009e04c00dc02fd60cd05e02c015a0a9045f382f81700b7059025806dac42f00f804001d00e206a03200dfb51bb41e0070ed46af07801c3f01e00ef0768390199d80e505e02e81600ae056f402c01520a60445d008c02701300380100058011da8e826af,0x1391132b12bb1255121611bf119a111d10c610460fac0f460f140eb10e5a0e030deb0dac0d460cd70c980c250be60b9d0b030a830a1d09de0995094c091d08d4088b0869082d07fe07e607c107920770074e06e806b906a1064b05db0584053b04fc04b0040903bd0371032802e90293023d01ca01980166011d00c7008b00250000) else (if page < 17 then (0xe806ed0bf02000fe07103201780a003e01800bc01d7c04001f40e805b01e006f9f03901c0060ba011806f035017c0a004f823810803801000238185f01c808003f81f40e8072033019009a03cf106a03301900bc05c02c015c0ad054eb10bf035010007f03c81900a802f00fe5c2fc04b81740ac03700f805e0110075e026c0b604001e40e805701f00dc065550230029010007c0320140050012aa046007e038014807c03a01b00ce5c05d02d810007f03c81b80bc0169d02e807803b01b80bc05a01a9b02d807c03701900a4032007e206b01f00f006e02f01680a6d80fe07d03c81b00760370137c83241760b005682a413a084fe07903880f806e02f014803af808003e81e40d604d01dc600f20490100064028011ea074039016e0b00548223e817c0bc05d82c811603a9b02d80f205701d80dc03f0007902480c005202000ccd816c07f03c80ec06e0268403f81f40f607903bc7007601f00e804400b6e0b005682a412208dd5e0e003e81740ac01d8003e41e80f106c02a7a01760b805682a41232c03e81c405a02a014d782b4152099043fe83c41c80e106802bc153fa0f105802b414808cba055404f02600a003c01c00c003a0110026e02800f807003001780800320140088038010007e7c5a7e826af07801c2fc04a015a0a501b80bc022008f807583a41900a8ba011e04f026007c037010006801dd58e0655409701b80c803e01800bc05201f0027083781ac0d405f02ec16e0b105702b014009d04880ebab1c0cc6855409702d815c06e03200f806000e0026802a414009104702338185f01f808003c81b00cc06401e00eebf00dc03e0170050013b01760b0056824410db80d003e01800bc0520260070022e80278138098010f782b81500a70434e817406d03580f807803b0195f809602a414a03b0178044017d041f00e003c0183e01ee0f007483901917e01500980480027f01e00ed06602b3c41d40e405b82c01520a4ed46af2aa04b80dc06401f00c005e02d0070013981900c704bf5033019609bbe05c02dc1640ae054025811e036c6c5d109b02d815003e01c00c805e016,0x181c1775171e16ec165215b8153b14bb143b13bd134a12d712641200119c113a10d7107410120fbb0f640f0e0eb80e610e0b0db40d6b0d210cd80c8c0c420bf90baf0b730b1d0ad40a4709a4098c095a08f408b8084507ab06fa0653060a058a053e04f504860447040b03a70341030202b9027a023e01e8014e011f00f000800000) else (0x748364193d20c9063f102881376813401b340931a085ed072d882b4153620ad048de82b6f81780b80580282fc02c4058010d6065d07002000fe07903881800bc03e01800bc01dd58e066b02fc95501fe0fc07c01c407c030017e5d08083e41e00e003000c005e01fd6065d08083f01f00e103c01c406002f00f803b5819742020fc07081e40e202f014807c03a00eed66b032e83f81f808003c81c406002f00fdf80160084021ac4c6e0d4050027c0fe07903880c005ff80e003e01a80cc0640305fa058827805001e00855405f02dc1640a904200d803e01900b8013c81c40ce03e01b80c806002f015005b5783800e206d033018005bb80cd05e028013a09a04357e2aa04d816c03e01b80c805201f0050013881b809203e01800bc05202600c803ae804440dc05e01f00c005e029010007c02200e0026af07c01c40d4069014c001e40e206e02800c005202600475638198d02e00ae05402000fa0710370143b01980bc05802b414809c04802131a02b8120071018c001f40e807102680f003e01d00a0032740ba03d00f807602f00e802ff41de0e405b82c015a0a9053c700b604d010007403400bf405d82dc15a0a904a6b12aa04781c20ad050027410805e02a00ec05e01f00d80640097c04001f40e80710268076e20d0050024411c07903881b007803001680a6740ba01f00ec06402d00e802f5885f80fe07d03881b80c805e02a00faaa04b023811801800b405202000f8074032004bc02000fe07d03c81c40dc06801f80e006002ded60fe07e03e0103abc1c007d03001740ac04db604001fc0ec06e02f00f806e02600b4001f40f204901480800320148003e81e409203001480900330007d03a013405a02000e80671a02b813c03f01bdd02000fa07403781ac07c03b0196b032e83c416e0ad0548266f008003f81e40e806701c00a62208003f81e40ce0300148022d810007d03c819c07c03b01b80a78019a0be05c02b813806000ff0033417c0b804e018005e01f9800c405c02c014004357955025c12c09403f81f007e037019009a03001780b405200ebf021010007f03e81e40dc05e01f55402680b401a006,0x187718551833181217f117dd17c817b31791176f175a171e16ec164515ab1538149e14041377134512c5126f12231196111a10c1106b0fde0f620ebb0e6f0dff0d720d020cc30c460be20b7f0b280adf0a1109ba092208be083e07a4070c06cd067405f70594053104ce048f041f03c6036202fe028e022b01c8017e00b0003f0000))) else (if page < 20 then (if page < 19 then (0x7e82f6f413b0105f82c6020b1050c041720b1f905cc041f20e18083e41e3dc0de068032818c08e92005cd064e8016c8157281275419b540935409b340939409b3400bc80d40660320109b20d5d504aea8327d41ab4e03701780a004a023003b741abe20ef057e88324123c20d1066de011007f1028804788144093720b7df068c0017c0b0050708284133c20d1064c041e20e1808384143c20de06e03601a1c20d1048c041fa0e1e105f02f01700b08002f81780b8058508264123720998083fc1fb0107f83c7fc17e0af8083fc1c30107f82fffc17e0bb8083fc1f3fe0df04fd0827c1334209f048df82ec13f12085b10548246e41537e0bb057df82ec16f7a0bb,0x80b07f607e107be079b077807630740071d06d406c006ab069a06860672065d064906350621060d05f905bd05a80593057e0569051204fd04db04b904970477045604350420040b03db03b9039703740351031502f302d0029402570235022001fd01da01b8019501720150012d010b00e900c700a50090006e0059003700150000) else (0x15e08f0427a02ec16e0a404a668327b015a0a90466803241520a0048823b7c1a809f8082a00f007003000a20209803c01c00c00188082780f0070030007a020ae03c01c00c002e8082780fc078030007a0209e03f01f00c001e8082a00fc07c03000a2020ae03f01f00c002e8002ec13e099e105f02b4153c20bb05782a6000bb05782a6020ae03e01e00c002eb104f01c005802800f57023801fac1b60cbd7064831f3811c00f9c092047d604d025eb025802e6812c0172408e007aa005ca005ca0559400b2a085e506af28217481968812ef8147f817c0af7c0b601ffe06f033ff03781aef803f9c1920c7ba04d025cd02580368813401b7409a00d8082fc1430105f82f6020b9050c0417a0a19002d082741334209d048de01f007fc02200ffe05f00fff03881be020fd078c041fa0f9a5042c0417a0b1,0x9c1099f0963094e091f08d608b4086a082007d6078c074206f806ae06640634060505d605a6055c051304f204d004ae048d046c044b042a040903e803d403c003ac03990384036f035a03460332031e02fd02dc02bb029a0286026402430222020101e001bd019a017701540143012100ff00df00c0009f007e005b003800230000)) else (if page < 21 then (0x12e03700f806e02f01480475783800fe05f02a554008803c009d00dda07f0378193e41e20e105782a7c41d00cd05782b78185f81c808003f81f40cc06402f00fbab1c0c2fc08003f81f40c805e01f00ef811abc0fe05f02a5f010007d03a013407800dff07882f016e0b0c9042e68216fc08003f81f40d605e01f7703781a00ca04b821f5415c0900170042000f107282c27407a01f00f007603700d6ae042c001e20e806a02c01097c0b8058027c13bab80cbd00ad054829aa412208a044c780ae03e010007c03200eca04dcc06402b815002e0146a02f813e09d04255408802100a003001000440113e08f042788384122085e106f8353c41c80d40688213f81f40f407902680f8078037fe07d03c8134076037e406a0330152091044fe03801980c803e0183b584040f8078eac70303881bc0c97004001c409a02f016fd03c81c40d803c01900c005202400a5b80dff81f40e203b01780b7c41c80cd05d82b4153d58e060e403f81bc0c9bb0d8605f00ff3039019a0bb05682a6f81760a90500247c417c0bc05c0282f815209d048f6033415a0a904ef4108081f80e4070bb01df883bc1c92208f0424780fe02f010007c035fe0df06a5c010007103601a0061fe0ef0727f03e81d00e206c01d807efc07f03e81c407601f8e00f004001d00d00179419bca0c9,0xf3d0ee60ea70e750e360dfa0dbe0d3e0cbe0c7f0c280bec0bd70bc20b6b0b220ae60ab60a5f0a4709fd09c109a9097a094b08f408e00897085b07f507d307a40782074606e4069c0653060a05d80599054f04d304be0476042d03e103af0366032a02ee02bf02830244022f020d01eb01a1017f0135011300be0074002a00150000) else (0x3ab1c0c2e00e404001e40e206e02680c32f83972f8356e8035417609f00e7103280f807602f016803b5819740e2051d6065d02aeb032e819758197400bac0cba085d6065d06aea82f01580a004e82401091002680c005a01100700235702d80dc04c01f00c005e029012003bab1c0cd6065d0b802000f2071037014006002fd5c17004001c40dc06c0186b032e8330191a20c905c02c01520a4d5c051008eae06aeae02aeae002eae072f883b81ca0d00587883b01d00d005802bf341960bc05802b41498d017e0360177c83241520a4048cb80e203701780a403fa20cd05e02c015a0a4e405802bc15a0a6045eec03f817c0a92801c00c0052026002cb00d803c01800b400bb20c9058028012208ecbe04c0247602b41540a9cd05802b41400910426342bf04d825c12805b02b815008403700f8070030e405f02bc152084aa8110042014006002d010006402355005e00f0026a02f816e0a004f82135785c01fc08003881b00a0030017fc839416c0b005702a7241600ad05002441099a0a904e82441097004001f40e206801800b6fc07f03e81c40b603eba00a100e0062e8028403c01cba00a100f0063570130091e009e038013009001ebf02000fe07d037016c07d5500a003b0180074032011004eae2aa044006002000c8046aa044009a03001000640237103b01c40ce0490136b032e8130091d80e1066832813a08cc906382ec15a09d042554088014006002000880325c07f01b80bc052011,0x10ea106a1052103a0ffb0fa60f740f4f0f2a0f050ee00ebb0e650e0e0d8e0cf40c9b0c690c200bfb0be30bcb0bb30b9b0b5f0b160acd0a9b0a5f0a1509cc09830951090708bd0874084f082007d7073006f40681064f06060593054a050104c5046e042403f203c0038e0369032002c90263020a01b10167013500ec00a3004a0000)))) else (if page < 26 then (if page < 24 then (if page < 23 then (0x2fc07f03c81c40bc03e01bc001e20b80568283f81e00e003781838417c09f04b023b541780a004e8233f419a0ad05482332f81c40a33a03580ec06e01f00ee5f0b801fc0fa07102800c2fc08003f81e80d605e01f5682a411e084d405f02ec14009f04240015a099048cb80ce03e01800bc05200e8f01fc07601f00e80475819740fe07d03c81b80760378003f81e406e02f010007c033fe0eb05f02ec1640adba40b8058028413e01500865f002ec206a6b12e8027810800f0025c010007103581340613400bac0cba0e5f107603a01c80d40580213b51abcaa812e039019007c03b01800bc009700b0054829810b5a0a905302239819a0ad0548277901a80b005482801235a0aa052024411997817e0b701d00d805dd58e0606f03200befc08003f81e80f203e01be5f02d015b2f8157581974aa811001800a4040011f106682b415208ce505e02c015a0aac905c02c015a0a90536802c01400910467d03c81d80e206e0340134071d58e066b032e85c010007103700c005bd00ad05482235884780ac05401f008003e01d0075c00fa07903880b4053cfc2020e103f01f32f83301916c07602f00f806e026010007c02c011ac05402975784781c00d402a00f804001f00b003af808003e81940b803cdc04d01d80dc05e02d014fc03841bc0db0680334190098fe07d03d01e40b003e01beec02d015bd01640ad0548253841aa09fd004882381180888002f0160099048e68274134099cbe085cbe065,0x10ea10931056101a0fde0fa20f660f410ef70e9e0e470e180dcf0d9f0d480cfe0c980c350bec0b930b7b0b630b170acd0ab90a940a3e09b109750946090a08c10885083907fa07a3077e0766070006c40688063f060305a1052104f2047f043503f603d10354033202b20268021301b0015b013600fa00d8009c005f003000180000) else (0x1ac01980c8002eb032e82f814009f04ef0236183800be01f8c015407002000c805a000fe07903a015c07c02000f806401dabc23c0e006a015007c02f00f806802dbb0aa811e02f00f804001f00c803a20030010004401c005c680b6057027813809802f00e0040008d5e0fe02f815003fac40fe05f02a76b07f03f01f008003700ec06e01afe078033019007e0387803801980c803801837015a09d04a0247f81f80da05d82dc135c80d40688244109760b705800875805c01980c804001e40e206e01800b75785c01f008003881b809a030014f882d815c0a9042cb80dc03701800bc0540119701b807c03001780a400f2e03700f806002f01500472e83940abca0bc05802b4119c80d405802b4140091cd04f8244063ca0bc05c02c015a0a9f00700330120051cba0f003801a80cd9741fc0fc07803800c003e01865d07001a80cc060e7c06a0335d2050824003c01c0085f805880b0051c08cba05a02b5c010007103280c32418e0b805802b41537401a80be050021003c01ccd05802a4140091e7e0fe07801bc0d7ac0d0e0ad05482740fa071036e5d0780144023ae0be05c02dc1640a6bf45d105880b0051c58d6065dff07780c7901980c805e02e01640a40425c00f2071037013406002dfa06e03580ec06e030017803a000fe07d037017807603700d7703501a00be050027c1092e037019c07c02f01480472f82c015a0a0048ff03400ec06e02f01680a6fc08003f81e40bc037017d540a401a00b0049008802800955010007d03c81c40dc04d01480440117e04001fc0e205701f00de5c07f01f00c005e02a0077603a81740ae05682a6fc08003f81c40b603e01deae0b802000f2071037014006002d,0x1371133f12f312b4126a11ed116d10fa10b010300ff10fbf0f4c0f030eba0e7e0e350df90dca0d4a0cd70c9b0c440bed0b960b710b350aec0abd0a740a3809f909930954092f08e308b1087f084207f907a00764072506bf068d0644060505e005be055b050404a2043f03e90392035302fe02a7024101c1016a011300ca00730000)) else (if page < 25 then (0x5802b80f807002000f806402800ecb80f604b00e806dc80d4066832c17c0b704200dbe81760b704d5d005d823803c01cba00d405f021003c01ccb80fa07b0210074036f804801e005e00faf04280ff1b155015c09e00780131a155025c0ae05602a00fe03e00700125006501c00c0052008e006603200ca060f006603200e0065c6c5f905d829812c036e7e10107881f80f9fc0e006603200fc060d600e502aea8216fc08003f81ac0bc03e01dde01000790340154071e00d505601c00598d01ae0be05c02c815c0a8013e362fc835c17c0bb05300da9c06e02f01640940490074b80fe03e01800bc052007fe070033019009e02ff203501600a004e8246c0140091042f883b81ca0b0048fe83c417c0b80585d006f035017c09f047021003974016e08e00f00637813e09a04b023a000f1072034015e09f0425782b4154085d104881c00c1c80af054827c109980c80548264123e20e407082bc13ff20f106a02a7f41cc0b005682a8149ca0bc05802b4122086aa801f0078013901a80d005802801320910477f835017c09f04e8238109a80d0054827c123a80b704f8244109a80b7050027c1094401fc20df04fc001fe0e406a02df58197425e08003881b80d003801800a40499741aa09f03065d0428197f41e80f106e02b7501760a004f8213e81780bb05b8268075a80be050027c134084f607382f81700b7059021f901c20d40688213fc1c80af05682139016e0b005782132e8330190065,0x10db106c102d0fca0f9b0f5c0f100ec40e880e660e1a0d9a0d500d140cd80c8c0c4d0c040bdf0bca0b730b290aed0a870a2e09d70980093708ee08bf0883084707e107a20766070f06e006b10675063905fd05ce0585053c050a04a70451041503d9039d03890367032a029d026b0246020a01ce0185013c00e600aa006e00320000) else (0xc6855409b04b825011e05b02b815003e01c00c004001f0027282e016c0b005702a75785c01fc0cc06402000fc07101800b75819741e20af054827ee008003e81c40dc04d0186362aa04b815c09e03700f80760300178018009abc2fc0e407002000fe07d03201800a803ed860fe070017c03f9741fc05f00feaf0bf038010007f03c81900c005e01f00dfc01c0051008f0237699742c00e00400080033abccba17e072038010007f03c81900c005401f00ef781a80af04f82641099742e00e004001c40c0030014ef02ec16e0ad04f8268109ec0bb05b829806d9741980c8002eb006603200a2011d6065d06602c015209104678033019007f038017ff81e006f017e5d2e803800c002f007f803800de060017e5d07883440c1abc2e00f007002000dc06a033018006100071037013406002d0120076c015a0a004e82475819742e008003c81c405e02ddf06a02f81780bb05c02df2f85c010007d0388190061abcaa811e08c03f8076038010007c03200a00255408f046016c05401c00a404001f00e806c033c20d10260120021abc1c005f02a007fe41ee0e406f036c17c0bb05b827c10803aee07202bc15a09f04265d2e8047813805e01f008003e0190077282f01700b204e0263c01c007003501980c1974aa812e03700f806e03001780b401d5a091010f203501980a00488230114084f1056828013209104765c09702e816c0ae05602a007c030cba160078038010007001000672e83800be01fd5e5d008f03801a809e04c015007c0370178083a01bb4aa812e037019007c03b01800bc0099742e00f806a82000e206e01865d0bf03f81f80f007202000e006e01f6b032e85c01f80f804001c40dc030ed66b032e85c01f80f804001c40dc030bc05b82c014009fc6c5f9097035017c0bb03700f806c030017803b781a80bb050027c11c084ff06a02ec13e0910425f8074024411002d012eaf09701c80dc06401f00bc05a029011007c009c00cc06401800ab8d026c12e09402d815c0a803700f8070030014e5d06603200abe00cc0640144023ab81980c8,0x17b016ef16a6162615da158314e9145c141d13eb135e132f12c9122211d91173111d10e110af107010170fce0f9f0f530f170ee50e650e020dc60d600d0a0cb10c170b7d0b410b020a780a2f09af0966091d089d087b081807cf075c06f606c4062a059d053704b7044403c4038802ee0298024f02030169012d0093006100250000))) else (if page < 28 then (if page < 27 then (0x3c41c80cc05b02bc1400990488213c41c80be05782b41097e01e20e405f02bc12008e04200c75897402fe09e04c02000fe07d01f00ec04000eaa808403f81b80bc05001780b404001f00c804400997c2fe08003f81f40f201d00ce5f2aa02000fe07d03c80f804001f00cfc03801520a004c8217811974aa808003f81f40dc05e02800ec04001f0076b032e84001fa0f107702c32e85f81f808404001fc0f206e032017807d8d02000f106a034015c09004200c7f41aa09f04e82335784bc1c008003f81e406e02f00cf403811abc2fc0d404001fc0f206402a00fb2e85c01f00e504001c4061ac4cba17e06a82000fe07d03700fbb51974aa8080038814006002d0100047581974aa811001800b4040011aa811002800c00400110045c0100079038819c0a0030d6217004001e40e205001800b7e01c00b8050026410b2e03880dc06002f0150047800c005a02b00175018e0b6050027c13a09804702132e955025c0e501f00ec06002fed46af2e8047813c09802a00f804001100276a35785f810007f032015007c03be8070235785f810007f03701900a803e01df882dc15e0a904465d06a8130091ca0e003001300918d8bf212e06a02ec0dc03e01800bc05201f007554088014006002000e8064023ac0cba55408800c0040019008803ae807603700f80740330007f83e81a80be057d5409704780a203e01800bc04001f002702070017c03fc08d6065d2e8155013c09803700f806002f01000478119742c00e00400080033da8cba17007e03e01e008001865e31a83b815e0ad01d7883901a80bb05682a4132084f106a03241780b005682a413f00078835015a084f9078838415e0ad008eb006a8130091ac0cba17c0bc047023008003e81e407802000e8067b81d00e706f03401920bc05802b415208e04265d0b803e01aa0800388190061e20e405d82bc1090007883501a00b00548212f812c04001f40f204d01800b4053b68d5e0ff07d03901a80be05b81580a9a00ce03e01c00c005e029012003aaa04b80dc03e01780b4052004ed46af32e84b807c03001780b405202200fd5405f02ec16e0ad042007c03a01b0027003540c004c0246b032e82c015a0910440133811abcaa811e02a00f804001f00c8038009abc1fc0e0057017c0a802e,0x19f61986193d18ca18301789172316a3165a15b3155a14cd145a141e13ab131e12c5125211d2116c111310bc1056100d0fb60f7a0f0a0ea40e170da40d170cdb0ca90c6d0bd30b6d0afa0ab10a6709e709b5090e08b5084f080307a0073d070006b7068505de054704e104a5044e03dd035d02ee028801fb017b013f00e600590000) else (0x6b131b83841a80ba05002100fe07101c00dc05fc00d504c82440c0028ff0568264123da8d605f92aa03f81f80f804001e40e203e01800bc04001f00ee342aa02b80e203e01d80b4040019008ea02ec16e0ad054827c109c80d405f02ec1700b705682a411603aba009c04c01e40e205e028013406002f016808003e016003c001c40dc04d01800b404001d00d4001c40d805001b80c005e02600ff403811abcaa80d404001fc0f206402a00f804001f00c80132e83801a00a0048823810007d038818009a03801680a72e83e01a00a0048823810007103601900a003b01c00b4053a00a004882380f2071037013407803001680a6000e206e02480c005a02900ce8028012208e04001e40e206c01e00c005a029e806ed097019007c03001780a404c00eaa806e01f00c005e029010007c0320140050013fc1d60be05d82dc15b7401a80be04f8210042011aa811c05f02ec16e0ad04201f409a02000f8074032004f907703901bc0cd05e02c015a0a90470213b81c80de06482dc1600ae05682a413c09d04875638185c01c808003e81e40e205001875638185c010007d0388140092030ee07203781a00c905b82c015a0a90470213b81ce0de06803241780b005682a411c084d6265f07e03c00fe07901b80bc033d58e0665d2e815501c80d505682600fa07903881b80a0030008803bb59974aa80fc07c03540e206e02800c0052019008802358997c1f80f807800dc060019be05d82dc1600a9052021ff41c80d406802dc1600ad054824411dc80e106a02c013a091cba11f06a82000fa079038808003a019d6265f2e8044013c098018004758997c2f817807e03c010007901b806758997c2f81780a703f01e00e404001e40d006402f015003200ed6265f0b802000f207103700c25c11e05f02f01760b7037017807c030017807c02c00ecb056027011a084cbe08003e81e40e206e036014005a02000e8067ab1c0c1c80be05b82a410007f03c81c40d8068032016006c03001000640290007903881b80d806802a80e0061ac4ba011e04f026010805401f008003a004d6265f0be04b010007d03c81c40d2030016dd02aa044013c09804802100a0030016c001fc0fa07903881ac0bc03e016f883901a80a9050024758974013c09804001fc0fa07902f00f806e02000f803a2004d010007402200e0047903380f807003001780a404800ed6212f04001fc0f206e01f00dc033d58e066362e882a00fa07901f00dc05e02d015003bb519742f817804001f40f206402680ec033ac0cba07d03c80c004001d00c804401dd00e0465d2aa02000fe07d03201780a805001f008003e00ee046b032e83800fa07900e80675895501a808003f81f40c805401f008003e01d00265f04001fc0fa079010007403201100765f2e803f01f003001000740320118003f81e406e030017809803fac423c05401d80dc04001f008eb132f97e8aa80d405602a010007f03e80f806002f,0x216320c9208020511f831f031ead1e301d6f1cff1c8f1bce1b1a1a5919c2195f18c8184817ae1765170c165815ce153714b7144413ba133012bd11e2112e10c810720ff50fac0f2c0ec60e460d780d120c600c240b8a0a950a250998090b088b081b07d2071e06c7065805e5053e04b104310370030a026301e30170010d00a70000)) else (if page < 29 then (0x3819ac41f00e4070835017e0ae050021010007f03881b80a003001776b38119741fc0fc04001e40e206e01f00c32e95501fc08003f81e40e203e01b80c005e029eac70332e83f81f80f8078039010807101800bc05201fe005802b813206001700431a026410a02e00876b0b803f81f00710370140060029cba0fe07c03800e206001f00c005bfe0e005f02b80e206002680c005c01dfe07d03881b80a003c01680a4019fc0f005d02b815809e03800fc06202e008df805880a00217e41a80b6057028013e08003f81f40f206e03600f805daa0b0057828013c0998003f81f40ec07403701b007c03bb804041fc0fc07c038410007e03881b40a0030016eb10b803f81f007102800c005bac4cba0fe07e03e00e203e01800b403bac4cba0fe07e03e010007102f00f806002dcba0fe07e03e01e00d504000f8061fc0e006a82780c003f017f0035417409e03000fc05f9781740b603f80fc05ffc09e04800fc06e02f0087f02e813c09001f80bc021cfc2020fe07c038416c0a8050024411c07101f80f006002f016807f9f84041fc0f807082e81500a004882380e203f01e00c005e02d00fcb81a80bb05c02dc0dc03e01800bc023abc2e00fc04001c40dc06602800c005bc80e106a02ec16e0a4050027013155025c0e0037018007c03001780b405200ecba554078038010006001f00c005e02dcba0fc07c03c01ca0ac054027807c030017e5d2aa03f810006e01f00dc06002f014809801f97caa80f007202000dc03e01800bc05b978cba55407f03f01f00f006a02f815008404000f806c03001780b403f97425e0fe07e03e01e008404000c005e01faa80d504f00bc01fc80af05680fee883901aa0b005680b80518d8bf20e105e02c006c02efe04f026007e03701780632e85f81fc0f007082c015a0a905001c00dc03ee407083501600ae05682a413e09c04c6b10bf03f81f00d403881900a803e8f03f81c006001f00ec03e01d008e5d07f83c01c00be05c02c015a0a904e02400c001fff078038017c0b805802b415209c04801c00c002f00fe342aa03fc1e00e005c02b413c07003000c005e02900e8047fc1780b80580283ab1c0cd6065d0b801fc0fa07103701400619742e00fe07c03800e206e030014006002fcba55407f03f01e00e005882780c002f01600740239741fc071037f6b07f03f00e203b00f8074023dacd6065d07f03f01f006e01d80df1a02e014003601700b35882000fe07d03c81c40dc05001e00c0053dacaa80fe07e03e010808003700f806e02f00f8074022004d505b028013c099cba55407f03f01e00e404001c00dc05001f008003e00eed617e07f03f01f008404001b805e01ffe07e03e00fc07803881b40cd9742f817809703c010007f03e81e40e003e01e00bc05200e,0x1f821ea71e1a1d801ccc1c761c371bc41b511ad41a6519db19a918f518ac183c1797173116b1162415b1155b150514b91463140d1332125711d9115910e9105c0fdc0f4f0eb50e350d4d0cc00c810c520bf90ba00b4a0ab00a3309c0094f08a807f7073606fa066d05e00539050704a1042e03e203550294025801a4012400c10000) else (0x1ac0d5e68732e98d8aa810107f03c41c80e006a02ec15c0ad050827813209004201fc0fa07903a01800bc05401f00c405e004aa810107202ec15c0a004c82100c002f00c55408083b81a00b6056026412008403000f805e018bf00ac04800c405fa1c2f81780a703c41da0e407002b410007f03e81e40dc064030015007c00eaa810107203541760ae04c82100c0018f105d827c1335501e20e104200c40315500c003000c5d007003501980940460220038018d5e5d02aa04781e20e006a02ec16e09903001780a803e00f8038009c0cd6065d08083c41c807201d80dfe01e20e4070035015e0ac052828013c09d04c8213b49970aa80fc07c03c41c80d405782b414009e04e826410808003f81b80bc004e406a0340160099048823b2e84041e20e4070035015e09e04c82100c001ccba10107883801740b604801b80c0010e820e407003501a00ba05802bc13c08403000fe000ff07e03e01c80b005782381099741fc0fc07c03901c00ba05b01b00d006001f7c83c41d20e406a02c0109e20e4070035017409e03000fc05f970aa80ba05b02b81580a801f00c0023f00f107203801a80ba05b82b41500a004f027413209004270035413206000e00632e85f82020f107002100fe06e03000fbb59ac0cba10107f03c40dc03b01beaf2aa04781c006002f015007c02000f807401c004e005d02d813c06001f80bf8017409e048018007e02f0087f038014209903000fc05e0180087883901a80a004c8244109e20bb05c02dc141fc0e0037818005fdac2fc10107882100dc02f00ff703901bc0d4068032017c0bc05d82e016e0ae054021006de20e10578266fc83c41c80e10570266aa03c00c0018e406a02c013a0910470212fc02b0120071018e5f2aa05c40dc05e018008002200eff07c83901a80afcbc5f907083781a00ba05b02000fe07d03c80fb2e95501fc0fc07802000e003e01800bc05a00ecba55407f03f01f00f004001fc0e006e01800bc05a01fb803f01c008003881b80c005001800b40237007e038010007103701800a003001680a6e00f807002000e206e030014006002d008c400a0030008803800b9742020f007002fc0e206001800bc01d9742020f9078038017e0600185c01c008003c81c40dc066030014006002ded60ff072035017c07cd620fe07e03e01c808404001c407c0300178047a01ac01fc0fc07c033019008003901c40c805e02a00f806002f01680a404400eed60fc07c034014009104701c406002d014eb132e95501fc0fc07c03c01c807101f00c005e02d,0x1cf51b641ad71a3019f118fc187c184d180117cf175c1681160e156a14681412137812f8125e11ed115310fd108d100d0f4f0f060e860e130d6c0d160cb30c430bed0bb10b750b0f0a510a2209d609a4094e090f089c086007c6072c067805ed056204d7048d040d03a7031c02d00236013400a70000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1914 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<6139 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank) i else 0x1800000000080000000002000000000400000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000240020011001000000800600242010010a2100001401000004002800000000010
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<6140 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<6140 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<6140 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<6140 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<6140 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<6140 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<6140 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<6140 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<6140 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<6140 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<6140 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<6140 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<6140 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<6140 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<6140 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<6140 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<6140 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<6140 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<6140 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<6140 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<6140 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<6140 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<6140 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<6140 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<6140 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<6140 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<6140 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val)<6140 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val)<6140 ∧ rawSeed (1792+i.val)=rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 58, refAt (1856+i.val)<6140 ∧ rawSeed (1856+i.val)=rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1914) : refAt i<6140 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<6140, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1914) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<6140, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1914
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb4d0099c071c026700bd0099c1b84026706450099c21d4026708930099c22240545012f8476804be1d4e012f8771804be1dca012f80ea804be123e012f84b8804be130e012f8023804be0156012f851f804be142a012f8491804be035e012f875a804be143e012f8099804be08da012f8391804be16d6012f8322804be10ea012f8213804be1666012f8566804be0e0a012f8097805160afa0145838b805160a5a0145820e8051613ea096e8099c3a9c026709230099c23b402670a1f0099c06cc02670ee30099c3b94026701d50099c247c026709710099c261c026700470099c02ac02670eb50099c3ac4026705fd0099c06bc026704710099c2bcc02670af10099c2bbc026704750099c2ab4026704bd0099c1cc40267049d0099c1ee4026704e90099c1774026704910099c1f7c026708130099c11fc02670a7d0099c3b04026704130099c0484026701230099c049c026701290099c3bac02670b4d0099c071c026706e10099c02f4026706450099c21d402670b850099c224c02670a1b0099c1e4c026703830099c098c026704890099c03fc117100bd80e3802f6082600bd823b802f608e600bd8391802f6094600bd8200802f60eb200bd8331802f6151200bd80da802f6105e00bd8245802f6102e00bd8208802f607ca00bd862781da2015705fd0055c06ec01570ad90055c2544015709630055c2bac01570ec30055c12f4015707310055c137c01570c5f0055c28dc01570c670055c11b4015703ff0055c1274015707b90055c29f4015700ff0055c16dc015704e90055c2cf40157009b0055c17a4015708130055c0484015701270055c04a4015704130055c1d4c015707590055c1584015708470055c341c015700ed0055c02ac017b0595005ec1464017b03e5005ec02f40267081703784011e1d4e004787718011e1dca004782fe8011e035e00478023804ce1292013384ff804ce1a2e01338482804ce0bca01338622804ce08aa01338268804ce169e013380b5804ce08da01338380804ce08d2013380ae81c72008f0ea70023c3b9c008f091f0023c248c008f0ee30023c3b94008f05fd0023c11dc008f04730023c11bc008f01af0023c011c026701c50099c280402670ad30099c280c026709bb0099c2d3c02670c5d0099c317c02670c4b0099c12f4026707310099c2ffc0267046d0099c1274026707b90099c31b4026704690099c16dc026705dd0099c2cf4026704650099c1b3402670eaf0099c0294026701170099c047402670edf0099c33f4026707230099c31ac026709250099c284c1951004787538011e1dce0047850b8011e130e0047848f8011e03aa004784918011e1dc6004787728011e0bfa0047823b8011e08e6004782378011e035e004780e58011e142a004787748011e147e00478023804ce0b6e013381b9804ce09560133873b804ce0532013384f6804ce06f2013381bb804ce08da01338232804ce131a01338238804ce15e20133823a804ce097a0133824e804ce028a013380d1804ce1326013384ce804ce153a01338445804ce12ae01338246804ce001601338175804ce1a4e013380c1804ce026601498288805260ffa0149829180526088a0149822081baa001704070005c104c0017000b00a4c0fe402930d9b00a4c03d40293010500a4c224410ed014581b9805160f72014582fe805160b6e014582368051615e2014582388051608ea0145825e80516093a014585138051615e601458209805161dc6014580d7805161cee01458753805161dce0145814c80516131a0145865180516032e0145823b8051608e6014582378051609560145850a80516120201458491805160fc2014582f9805161d660145850f805160b9a014580d98051601de01458370805160e52014580e380516023e0145809180516024e01458094805160a220145832d805161dd6014581b3805160e5a071c8023c3a9c008f0ee70023c247c008f0ee30023c3b94008f0ef10023c2494008f0ef30023c3bb4008f04690023c11b4008f04710023c11d4008f04bd0023c1274008f04e90023c1f7c008f004700a2c0294028b0eb700a2c01bc0519004787538011e1dc6004787728011e12e2004787788011e124a004787798011e1dda004782348011e08da004782388011e08ea0047825e8011e093a004782748011e10260047848f8011e0fbe004783988011e0f72004782fe8011e15de004785788011e133a004787588011e130e004787748011e0ad60047851f8011e142a0047823b8011e08e6004782378011e035e004787778011e1d82004785168011e0852004780a38011e038e004780a28011e0306004780bf8011e0e96004782438011e0cfa0047822c8011e138e004780758011e008e058e80a2c2674028b092300a2c2404028b0cc500a2c10a4028b0a2d00a2c264c028b098700a2c25c4028b056b00a2c28fc028b0a1500a2c3b9c028b091f00a2c2c6c028b0ead00a2c27f4028b08fd00a2c05f4028b014500a4c1ec402930c6300a4c200c0293057500a4c25bc0293041500a4c27540293056f05f04051e0852014785168051e147e0147850a8051e12020147850b8051e1246014782888051e0292014783a58051e0e020147842a8051e0882014783d88051e10ae014780a381e420293092300a4c240402930cc500a4c28b402930b1b00a4c3ab4029309fd00a4c05240297014500a5c052c1deb050d077ac184418c50ef3877883bce124a0ef3877483bce1d4e0ef3877383bce123e0ef3877183bce1dca0ef3869383bce0e460ef3823683bce08e20ef3823a83bce097a0ef3824e83bce09d20ef383ef83bce1de60ef5805283bd61d6e0ef58039809f21de70ea70779c261c1de70ee30779c3b941de70ef10779c24941de70ee90779c349c1de707230779c11b41de704710779c11d41de704bd0779c12741de705dd0779c11fc1de709710779c13a41de708130779c104c1de705fd0779c2bcc1de7091f0779c1f7c1de70a7d0779c11dc1de704730779c11bc1de70ee70779c2bbc1de5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x5f87728017e03aa005f848f8017e12e2005f84c38017e008e005f80558017e147e005f80998017e0bfa005f823b8017e08e6005f87588017e025e005f87768017e08d2005f82368017e0946005f82388017e15e6005f85788017e15de005f823a8017e155a005f825e8017e0e62005f824e8017e0f72005f82748017e0bba005f82488017e0fbe005f84098017e08fe005f853e8017e0136005f86738017e0826005f83ac8017e0242005f80918017e0252005f83318017e1512005f80e48017e169a005f80e38017e017a005f80bf8017e0cfa005f80758017e139e005f83b08017e0b1e005f81f28017e00be071a8099c249402670a130613404be1d4e012f8771804be1dca012f80ea804be123e012f84b8804be130e012f8023804be0156012f8491804be035e012f8476804be025e01338492804ce1326013384ce804ce0266014582368051608d2014583918051608ca014583228051610ea0145844482a6202670ea70099c3b8c02670ee50099c07540267091f0099c25c4026709870099c011c026700ab0099c04bc026709110099c3b240267099d0099c264c026709250099c23b402670eb10099c248c026705fd0099c06bc026704710099c2bcc02670af10099c2bbc026704750099c2ab4026704bd0099c1cc40267049d0099c1ee4026704e90099c1774026704910099c1f7c026708130099c11fc02670a7d0099c3b04026704130099c0484026701230099c049c026701290099c3bac0267) (ReplayFast.packedGroup 0 0x17e1dc6005f80d78017e1d4e))))
def a0 : List (Nat × Nat) := [(5,0x1c0c1c808003f81f40f20720320134062029010007402200e), (35,0x15502020bb04c82100c0018), (47,0x554080839015c099042018005e018), (85,0x3f81f80f807003541740ae04c82000c0018), (153,0x3901a80d00580264122084), (163,0x31b17e41e80f107403901a80be05d82dc1600ae0560284132084)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9ff005ec3a9c017b0ee3005ec3b94017b01d5005ec247c017b0971005ec261c017b0047005ec06bc017b0c03005ec0164017b005f005ec28fc017b0ed7005ec17f4017b0471005ec2bcc017b0af1005ec2bbc017b0475005ec12f4017b0731005ec1274017b07b9005ec13a4017b05dd005ec1f7c017b047f005ec29f4017b0a27005ec3b4c017b0a7b005ec02ac017b0465005ec1c74017b0d7b005ec33e4017b01b3005ec1b34017b0ed5005ec33cc017b003b005ec045c1d7900ab848f802ae08ee00ab8239802ae08de00ab8234802ae095a00ab875f8128a00bf05fd002fc06ec00bf0ad9002fc254400bf0963002fc2bac00bf0ec3002fc18e400bf04bd002fc1cc400bf04df002fc319c00bf0c5f002fc28dc00bf046d002fc0ffc00bf03e3002fc025c00bf049d002fc1ee400bf0cf3002fc11a400bf04e9002fc047c00bf0127002fc04a400bf05c1002fc204c00bf076b002fc13ac104500598753801661dc6005987728016610f6005983d5801660016005984a480166035a0059802380166130e005984b880166123e005980ea801661246005980d7801660fc2005980d5801661afa0059865b80166133a00598732801661d6a005985ab80166147e0059802f8016608da005982dd8016608d2005987078016608ca00598364801660d9a005983688016608c60059867880166131a00598054801660b7e0059802c802ae015600bd823f802f6090a00bd82ee802f601de00bd824e802f6097a00bd852a802f615aa00bd805e803e6135600f984d68235a017b0eb5005ec11b4017b0469005ec1194017b06d1005ec2524017b0cb7005ec1b34017b0e33005ec3b64017b0551005ec1b2c017b011705b1402ae008e00ab8005802ae1d4e00ab8771802ae035e00ab84a4802ae196e00ab86be802ae133a00ab8732802ae147e00ab802f802ae0b7600ab8491802ae035600ab80d6802ae08da00ab8707802ae08d200ab8232802ae0d9a00ab83f0802ae0d9200ab8231802ae1dca00ab848f802ae16ae00ab8678802ae1d6a00ab8368802ae131a00ab8054802ae0b7e00ab802c802ae1c6600ab843d802ae0f5600ab8601802ae130e00ab84b8802ae03aa00ab8024802ae090600ab8409802ae0bba00ab824e802ae097a00ab856a802ae015600bd84d5802f6135a00bd852a81742015709490055c32dc0157046d0055c11a4015704650055c1b34015709230055c06ac015701ad0055c383c01570ed90055c2e640157002703654012601fe004982098012616760049808f80126024e00498427801260092061c802cc3a9c00b30ee3002cc3b9400b3087b002cc25c400b3091f002cc075400b30c61002cc0164079100a98476802a6107e00a98322802a6084e00a98380802a612ae00a980b2817ea00b30ea7002cc3b8c00b30ee5002cc1f7c00b304e9002cc127400b304bd002cc295400b305af002cc2b5400b303f5002cc104c00b30401002cc0f6400b303e3002cc38cc00b301af002cc300c00b309ff002cc252400b3088d002cc174400b30493002cc225400b30101002cc0164015301c70054c05f40153043d0054c0e8401530ac30054c144c015304890054c06a4015309cb0054c023c015300a90055c03e401570c4f02ab4016602020059856a8016607c60059853a80166159e005982e18016603920059842d80166139a00598084801660b1a0059802c8232a00bf0ea7002fc3b8c00bf01af002fc002c00bf0949002fc32dc00bf0d7d002fc267400bf0e65002fc3ad400bf0e33002fc300c00bf0047002fc261c00bf0971002fc247c00bf01d5002fc3b9400bf05fd002fc11c400bf0af3002fc2bc400bf0aef002fc3b5400bf0475002fc12f400bf0731002fc127400bf07b9002fc13a400bf05dd002fc1f7c00bf0813002fc11fc00bf0cf3002fc29f400bf0a27002fc104c00bf0117002fc048c00bf0127002fc04a400bf0ed3002fc29ec00bf0eeb002fc2d3400bf01c7002fc1b8400bf0383002fc2d8c0545000b80238002e1d4e000b84c38002e123e000b80ea8002e1dc6000b87728002e0bfa000b80d78002e0016005f80e28017e1402005f85698017e1406005f85a78017e18ba005f826f8017e18be005f851b8017e097a005f83988017e17fe005f82368017e14fa005f824e8017e0f72005f82348017e0b6e005f859e8017e0136005f85568017e0bd2005f808e8017e00b6005f87768017e18660c6a802dc23cc00b708ed03c34002e008e000b87538002e130e000b848f8002e03aa000b87718002e1dca000b82fe8002e08ee000b82398002e08de000b80d78002e0396000b802f8002e0b6e000b81b98002e0956000b81ae8002e1cee000b84f68002e06f2000b81bb8002e08da000b83dc8002e08ca000b82388002e15e6000b85788002e15de000b823a8002e1a02000b853d8002e097a000b824e8002e144e000b876e8002e06a6000b80058016e064e005b802d802ae053200ab8522830fa00b7035d002dc100400b700ff002dc104c00b701af002dc39dc00b7009d002dc130400b70759002dc045c00b70121002dc04a400b7036f002dc2d8c00b70561002dc097c00b7005b0055c2c140157019f026e4002e0bfa000b82db8002e08da000b81b98002e06ba000b82388002e08ea000b825e8002e093a000b876e8002e06a6000b85788002e08ee000b82398002e08de000b82558002e08ca000b84c38002e06ee000b848f8002e06f2000b80e58002e13da000b80d78002e1cee000b80ea8002e12e2000b80558002e1246000b84498002e05d6000b805e8002e0346000b84c98002e133a000b854e8002e1532000b8005804be1116036e805ec17f4017b05b7005ec11b4017b0373005ec0d74017b0471005ec11d4017b04bd005ec1274017b0edd005ec0d4c017b0893005ec23b4017b091f005ec0de4017b07b9005ec2bc4017b0a27005ec39dc017b0a3f005ec04cc017b0971005ec248c017b0a1f005ec3254017b01b3005ec0a64017b0ec5005ec3b04017b025f005ec045c1c49) (ReplayFast.packedGroup 3 0x5985658287a0077000b001dc27fc00770ea7001dc252400770047001dc261c00770971001dc247c007701d5001dc3b8c00770ee5001dc06bc007707e1001dc300c007707bf001dc01640077005f001dc28fc0077056b001dc3b5c007700bd001dc11b4007705bb001dc11a4007705b9001dc1194007705c1001dc1c7400770d7b001dc0f8c007706c9001dc1b4400770013001dc0ff400770c35001dc06cc0077099d001dc266c00770463001dc1b34007700f9001dc1b2c0077003b0084c009c02130e250084c00dc0213008b0084c0244021305350084c212c021307d70084c22ac021303eb0084c06a4021308210084c144c021301a50042403e6124600f98212803e61db6042c805ec002c017b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5985688016609be0059825e801660e620059862f80166146e005982368016612760059824e801660f720059853e8016608020059807f8016608d2005986728016609d200598232801660d9a00598409801660da20059804e8016614e20059808b80166024e005980948016616c6005983d280166153a00598365801661a7e005984be801660cb6) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xb848f8002e12e2000b84c38002e008e000b8005800ee035a003b84a4800ee0076005980e280166140200598569801661406005984dd80166169e0059862e80166188a) (ReplayFast.packedGroup 0 0x2e1246000b87538002e1dc6000b87728002e0bfa000b80d78002e03aa))))))
def a1 : List (Nat × Nat) := [(5,0xaa810104c82100c0018), (36,0x16c08003f81f40f203e01d80dc062029), (45,0xe505d02c015c0ad), (84,0xf107203501600af05682a4132084), (85,0x76b3581974bf210107882e816c06e), (124,0x3e01e80f107203801a80bc05902bc1580a004f0274132084)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xea70009c3b8c00270ee50009c002c002706cf0009c1194002704690009c11b4002704710009c11d4002705fd0009c2bcc002701cb0009c092c002704bd0009c1274002704e90009c286400270a7d0009c261c0027024d0009c27c4002701d50009c1ee400270af10009c2cf4002705dd0009c2bbc00270b4f0009c06bc002708ed0009c004c003b01d7000ec01cc003b023f000ec109c003b001d001dc091c007700ab001dc026c007700ff001dc1d64007705e9001dc202c00770249001dc048400770793001dc15ec00770489001dc22e40475001d8753800761dc6001d8772800760016001d80098007603ae001d803980076047e001d84838007611da001d83678007608ca001d82348007608da001d82388007608ea001d82fe8007615e6001d80e5800760496001d825e80076093a001d8274800761432001d853e8007613e2001d848f8007603aa001d83dc8007615e2001d859e8007615d6001d857780076169e001d80d7800761452001d83e48007612ae001d8122800761a4a001d829880076165e001d87168007601de001d811e800760262001d80d280076113e001d800e8116200270ea70009c3b8c00270ee50009c002c002706cf0009c1194002704690009c11b4002704710009c11d4002705fd0009c2bcc002701cb0009c092c002704bd0009c1274002704e90009c286400270a7d0009c1ee400270af10009c2cf400270aef0009c2ab4002705dd0009c2bac00270b4f0009c06bc00270a130009c2f2c00270ea50009c32b40027090f0009c08ec0027023d0009c3abc002700a50009c045c1d79000b87538002e1dc6000b87728002e0bfa000b80d78002e00160013852f8004e142a0013801d8004e13fe0013868b8004e1806001380238004e00260059851f801661a460059852c801661a2a00598765801661dae0059861d801660a0a005980e3801660e3a005980e48016608d2005982368016608e2005986b68016608ea0059876680166097a005987688016609d2049c8009c3a9c00270ee30009c3b94002705fd0009c002c0027003b0009c011c002701af0009c297c00270c030009c345c002701bb0009c2b640027094b0009c2554002709510009c258c0027094f0009c2bac00270ec30009c18e4002704bd0009c137c00270bff0009c317c0027046d0009c0ffc002703e30009c025c0027049d0009c29f4002704690009c13a4002704650009c0164002705c10009c017c0027071d0009c1b44002708450009c30d400270a7b0009c004c017b0813005ec3824017b06cd005ec068c017b0e25005ec1d7c017b008b005ec0244017b05d9005ec214c0bc1005f8492835fa00b30c5f002cc345c00b304df002cc025c00b303ff002cc285400b30b67002cc32dc00b30c11002cc1b4400b306cd002cc28dc00b30027002cc389400b300ff002cc024414b9004784ff8011e035e0047852f8011e12460047848e8011e180a004785588011e1272004786218011e124a004787678011e0e3a0047874f8011e08d200478575811b200770ea7001dc3b8c007701af001dc002c00770a5f001dc285400770ee5001dc17f400770477001dc11cc0077046f001dc00ec008f0047002cc016400bf0a3f002fc348c00bf0a59002fc345400bf0ecb002fc04cc00bf0505002fc35a400bf071d002fc072400bf046d002fc128c00bf04ab002fc11c400bf0af3002fc35b400bf0eb1002fc11d400bf04bd002fc127400bf04e9002fc177400bf07df002fc204c00bf047f002fc228c00bf0a7d002fc026c00bf0413002fc220c00bf01290331401661d4e0059877180166035e0059852f801660bfa005980dd8016615b2005984a58016612aa005984a88016612c6005984a78016615d60059876180166097a005983988016609be005985ff8016618ce0059862f8016608da0059824e801660f720059853e80166144e00598234801660b6e005982ee80166155a0059802c8017e0b82005f87768017e00da0dfc802cc11a400b30465002cc16dc00b30c5f002cc248c00b30b67002cc304400b30b7d002cc1c8c00b30a37002cc068c00b30a99002cc211400b308a303b94011e0076004787538011e1dc6004780d78011e00160047852f8011e142a004787728011e0bfa0047823b8011e08e6004782378011e008e0059851f801661a460059852c801661a2a0059876580166183200598099801661ad20059838e8016608da00598251801660956005982568016608e200598577801661ada005985568016608ea0059825e801660e620059824e801660f7200598274801660bba005984098016608fe0059802c8017e00de005f803980b6a00b30095002cc17f400b30477002cc11cc00b3046f002cc1b4400b30203002cc013c1b29004782fe8011e12a6004784a78011e15d6004782368011e08d2004782db8011e008e00598776801660b8200598036837f2008f01af0023c23b4008f0dfb0023c29ac008f07230023c1efc1619003b8753800ee1dc6003b80d7800ee0016003b852f800ee142a003b8491800ee1dca003b82fe800ee08ee003b8239800ee08de003b8480800ee160e003b8493800ee0366003b8481800ee122e003b801d8011e147e004786918011e14b20047868a8011e1d96004786b48011e038e0047838e8011e08da004782558011e095a004782388011e15e6004786b68011e1d620047823a8011e097a0047824e8011e09d2004782ee8011e0fbe004784098011e08fe004784518011e14fa0047820981b8200770ee3001dc06bc00770923001dc002c00770901001dc249c00770917001dc240c007701b3001dc2c1c007709e3001dc3a9c00770a5f001dc3b94007705fd001dc2b640077094b001dc255400770951001dc258c0077094f001dc2bac00770ec3001dc18e4007704bd001dc1cc400770bff001dc319c00770c5f001dc11b40077049d001dc1ee400770a27001dc11a4007705b7001dc1c8c007705dd001dc119400770eed001dc2114007706d1001dc1b3400770c11001dc228c1c15) (ReplayFast.packedGroup 3 0xecc8009c3a9c00270ee30009c3b94002705fd0009c002c002706cf0009c1194002704690009c11b400270aeb0009c333c002701af0009c004c003b0d23000ec3454003b0241000ec01b4047d001387538004e1dc6001387728004e0016001381258004e0f72001382fe8004e0d9e001382328004e08d2001382368004e15e2001382388004e08ea0013825e8004e093a0013859e8004e15de001385568004e0bba001382748004e15d6001385798004e169e001386678004e035e001380e58004e14320013853e8004e0026001d81208007600de001d80368007603ae001d811f800761426001d8752800761b3e001d8611800760476001d80d180076047a001d875780076014a001d808b83af20027))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb80058004e0d9e001381258004e08ca001382348004e08da001382388004e199e001385a78004e15d60013823a8004e142a0013825e8004e093a001382748004e0026001d81218007613fe001d868b800761806001d812380076048a001d876e800761ada001d852c800760a0a001d861d80076038e001d8765800760392001d8768800761d9e) (ReplayFast.packedGroup 0 0x2e1dc6000b80d78002e1d4e000b87728002e0bfa))))
def a2 : List (Nat × Nat) := [(5,0x2aa02100c0018), (47,0x7883901980b60578264122084)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1bb0080c0674020304650080c1c4c020306d10080c1b3402030c830080c263402030bed0080c0404021305b70084c11b402130aeb0084c3004021304d70084c1834021306170084c1f2c021305dd0084c11fc02130dc702414040608ca01018368804061906010180ce8040619aa0101805e8040617fe0101803c80406120e010184f080406084e010180d9804060d82010183ba8040603220a46803cc119400f306d1003cc203c00f305bf003cc356400f30111003cc034c00f100bd826b802f60c2e00bd82ee802f61d0e00bd80528120201230aeb0048c3964012304d70048c02940123048102ee4023e1616008f80458023e15f6008f82378023e12a6008f84aa8023e1296008f84768023e125a008f85098023e17c6008f86568023e0a12008f83858023e125e008f80ca8023e026e008f80e18023e0af2008f80478024608d2009182558024608da0091866a8024615d60091872c8024609ae0091830b802460366009182ee80246193a009184948024609060091824080246024a0091849e80246171e04ac8047c2bec011f046f0047c2c2c011f09630047c2544011f04650047c16fc011f06cd0047c1b2c011f00910047c16dc011f046d0047c2bac011f0c010047c3374011f06170047c2d54011f07cb0047c1224011f0c9d0047c023c017b0025005ec0364017b072702e6402461616009184dd8024619aa0091871a802460eda00918047802460b72009182368024615d60091826b802460c1a0091873c8185a011f04310047c24f4011f0be10047c24a4011f01b30047c3964011f05bb0047c13b4011f003703154022e15f6008b82378022e08d6008b82338022e12a2008b80d58022e11e2008b84778022e0116008f82348023e0956008f82368023e19aa008f85758023e1cb2008f826b8023e0c2e008f82ee8023e193a008f823f8023e0906008f82408023e01f6008f825d8023e014a008f86a08023e0ca2008f813c8023e00060b8a8045c258c011709510045c2b640117019d0045c11940117080f0045c23a401170bb90045c1c4c011706cd0045c320c011703f70045c291c011701110045c012c011700d30045c31a4011700790045c16dc0117046d0045c2bac01170d19030b401e6097a007982f6801e60f560079866a801e61c0a007983c5801e60d0a007983588121200170ea70005c3b8c001701af0005c002c00f30b03003cc299c00f30a69003cc316c00f3090b003cc26e400f3046f003cc285400f3046b003cc119c00f30013003cc1b3c00f30465003cc11a400f3046d003cc333c00f30aed003cc135c00f305fd003cc177400f30933003cc290c00f30505003cc193c00f301c9003cc00ec00f30c31003cc192c00f30059003cc12a400f300790045c129c011709070045c350c01170a770045c20f4011709df0045c2d24011704ad0045c120c0117047f0045c13cc011704db0045c0694011704410045c2184011704810045c24741a690059863780166035a005984dc80166142a00598499801660a0a005980e48016608d200598236801661826005985768016609ae00598248801660bba005983068016614d20059853380166190a005985818016608de0059847a8016613060059862d8016611da0059861c80166107600598694801660e2a00598377801661a42005987178016603520059823f80166080200598245801660906005981f18016608260059808080166011e00598048801660216005986c1801660abe005980d180166038204d2801dc11940077046b001dc06bc007704ab001dc01bc00770073001dc12a4007704a7001dc23b400770907043a4004e00160013852d8004e097a001384dc8004e11ea001384858004e137a001384c18004e18b6001385348004e14ce001380c68004e1dc6001380d78004e1d4e001384918004e008e00138009800ee035a003b8755800ee18de003b82fe800ee0e62003b8633800ee1912003b824e800ee15da003b83dc800ee09d2003b8236800ee08d2003b873a800ee08ca003b853d800ee1dc2003b801d8016600b2008b838e8022e1a86008b86178022e13ba008b86b88022e1692008b82bf8022e0c76008b84098022e09be008b80d18022e1532008b80d28022e0cfa008b81fa8022e1976008b875e8022e01e2008b804581a7200b3003b002cc3a9c00b30ee3002cc002c00b30013002cc3aac00b30a67002cc316c00b308f5002cc242c00b309bd002cc17f400b30aed002cc11b400b30469002cc119400b30ee1002cc063400b301ad002cc39d400b30a7b002cc26e400b30a69002cc319c00b30a5b002cc12f400b3049d002cc124400b30731002cc1ee400b30c89002cc31bc00b30923002cc260c00b301af002cc23b400b30b7d002cc1c5400b306ef002cc249c00b301a3002cc244400b30a99002cc137c00b3048b002cc247400b30acb002cc312c00b30ebd002cc024416e1003b8753800ee1dc6003b8005800ee0026003b8755800ee14ce003b862d800ee11ea003b8485800ee137a003b82fe800ee15da003b8236800ee08d2003b8232800ee1dc2003b80c6800ee035a003b873a800ee14f6003b852d800ee097a003b824e800ee09d2003b8534800ee1912003b8633800ee0e62003b8637800ee1246003b84dc800ee0396003b80ea800ee12e2003b84c3800ee1432003b86a9800ee146e003b853e800ee0346003b854c800ee19e6003b808b83af2002701af0009c011c00270c5b0009c29a400270a670009c004c0077001d001dc17f400770aed001dc11b400770469001dc16dc0077003b07764011e124a0c46801dc248c007701af001dc23b400770b67001dc21d40e45001d8491800761372001d848580076137a001d80d7800761486001d829780076126e001d8754800761272001d85be800760e3a001d85eb8007602da0b488009c248c00270c5b0009c29a400270a670009c06bc002709330009c25c4002705fd0009c354c00270aed0009c2494002709970009c11b4002704690009c16dc002707230009c21d41dd9) (ReplayFast.packedGroup 3 0x6cd0085c1c4c021706d10085c11c402170ba90085c01e408e901098232804260d9a01098389804260da20109830b80426017a010984a08042600f20ad28080c2904020308ed0080c24b402030a130080c23bc02030bcb0080c30ac0203050b0080c2ad402030aa50080c10e40203043b0080c1054020304190080c1df40203052904b74023e15f6008f84a88023e12c6008f85858023e08de008f82358023e08ce008f804780406011601018234804060956010182368040619aa01018575804061cb2010180488040609ae0101830b80406036601018366804060ca2010182ee8040613c201018253804061906010180018371201170b0b0045c022c020309630080c26ec020309510080c2b640203))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa97002ac00cc00ab004b002ac018c00ab0087002ac1dd400ab0851002ac33fc00ab0e49002ac2d9400ab053b002ac262c00ab09af002ac0f4c00ab0397002ac0154097101218232804860d9a01218389804860da2012184a18048619aa0121803c804861282012183c5804861c0a0121808b8048602220121808e8048617e20d328085c11940217) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x10b002ac11b400ab0465002ac1b3400ab0713002ac0fdc00ab06d1002ac250c00ab0cd5002ac1f8400ab05f3002ac048400ab0a55002ac2b5400ab0ad7002ac2a3c00ab) (ReplayFast.packedGroup 0 0x2ac067400ab))))))
def a3 : List (Nat × Nat) := [(5,0x15500c0018), (9,0x2aa02640c0018), (14,0x4001e20e1057026410a031), (29,0x6362e883c41a80cc06402b8062011), (35,0x580264122085), (42,0x5f82aa03f81f80f807803501700ae0540278120084040015809803e01800bc052019), (44,0x17e41e20e106802c015e0ad04c021403e011), (60,0x6af2fc15501fc0fc07c03c0150098048021010005001800bc04001f), (69,0x17e0aa80fe07e03e01e00e106a82b815a0900420200060019), (71,0xaa80fe07e03e01e00e106a82b815a0a00420200060019), (72,0xcba0fe07e03e01e00d504000c005e01f), (94,0x35883f81f80f8078039010808001800bc03e011), (128,0x1fc0f0070835015c0ad0500260122084), (132,0x1ac4bf055407f03f01f00f00540278130090042020006002f), (133,0x1974bf055407f03f01f00f00540278130090042020006002f), (144,0x35797e0aa80fe07e03e01e00a804f026012008404000f806002f)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d500bfc002c02ff016500bfc11dc02ff0af300bfc2bbc02ff0af100bfc326402ff047300bfc29ec02ff012500bfc034c02ff00e100bfc038c02ff046f00bfc128c02ff079900bfc154c02ff05cd00bfc219402ff0e1100bfc133402ff0d4700bfc1b5c02ff040104f2405f6148a017d86ec805f610f2017d801183562029b05b700a6c11b4029b016d00a6c1194029b019d00a6c023c029b010100a6c1b44029b08ed00a6c1c4c029b06cd00a6c053402fb015900bec241c02fb0bc700bec05ac13c1016d8238805b608ea016d825e805b60bda016d870a805b6175a016d832b805b6135a0bc280b5c06cc02d7098d00b5c16dc02d7046d00b5c2ea402d70e0700b5c059402d70d3900b5c034c19310165826b805960bba0165873f8120202b3046500acc1b3402b30cef00acc067402b3071300acc11c402b3047500acc12f402b306d100acc2ea402b3080f00acc16fc02b30d5900acc0fdc02b3011100acc012c02b300d300acc03d402b3010500acc31a402b30d2b00acc11fc02b3048300acc120402b3088f00acc1d3402b3007900acc262402b30833053c4053608ca014d83668053619de014d80ce805360e26014d82388053608ea014d825e805360da2014d85d4805360356014d8478805361772014d84078053607ee014d86ac805360222014d80258053601a6014d807a80536020a014d8634805361a56014d823f805360906014d824080536111e014d83a68053600f2014d84c48053610660a78803cc120400f30483003cc39cc00f306df003cc185c00f30bc3003cc2a2400f300fd003cc1d0400f30563003cc03b4176d0055823280156033a00558498801561236005580ea801561256005584b980156011e00558080801560da2005585208015611da0055866a8015612860055802a801e600f2014d852280536181e014d860f8053600b6014d83df80536180e014d82b5805360112014d84838053613c2014d8213805361c52014d8586805360212014d80d980536165e014d80a580536034a014d82ae80536023a014d806f80536011a014d80ae8053608da014d82dd805360b72014d81f18053607e6014d8042805360336014d861e80536029a015980ac81bda02bb09e100aec06cc02bb0c99071540226183e0089860780226148a00898232802260da20089852080226033a00898407802260b7e008981fb8022602ba008980d9802261bb2008986208022616f20089843c802261b0e008980cd8022601120165806a805961ca6016583ff8059609020d2a80aec0fdc02bb0a4500aec335402bb014b00aec057402cb046d00b2c16ec02cb05b900b2c1a0c02cb03e300b2c29fc02cb006900b2c023402cb0abf00b2c1f8c02cb07ff00b2c219402cb04cd00b2c0fb402cb019b00b2c1aac02cb019f061e4057608ee015d8239805761286015d866a805761752015d8090805760aba015d829d8057617a6015d83418057615de015d82668057600a604a280a5c3a1c0c2d0121808e8048601be0121864d804861ce60d2a803cc119400f306d1003cc250c00f30cd5003cc290400f308ed003cc067400f30713003cc1b3400f300790090c241c02430bc70090c278402430c070090c02f4024301b30090c021c0243046d0090c042402430b2f0090c06940243055d0090c042c024300650090c019c0243011d0090c018c024305b90090c381402430a8f0090c2fc4024303f30090c1e5402430bf906a44042e120e010b85978042e13f6010b85b58042e11da010b85e38042e1b9a010b83c48042e0f7a010b822482ada021304270084c2dac021309070084c23b402130bc70084c255c021306c10084c1af40213071f0084c2b34021305030084c1064021307b504b74021e1286008786778021e15de008783ba834e200f3019d003cc042c00f3046d003cc01e4010f01b30043c225c010f09290043c24f40b71007980ce801e6021600798236801e60b7e00798232801e60e2600798368801e612860079866a801e6024200798043801e615b60079849e801e60ec605b8802ac119400ab019d002ac24c400ab091b002ac075400ab092b002ac25cc00ab008f002ac040400ab06d1002ac250c00ab0a41002ac06ac00ab097b002ac25dc00ab08f1002ac2ee400ab080f002ac0fdc00ab0055003cc291400f30c0f003cc307c00f30dd9003cc310400f30b79003cc21e400f303df003cc066c00f30089003cc181c00f30ba903ff40156033a005584078015608ca005583688015612860055866a80156148200558476801560e2600558366801560216005582368015600aa007980da801e613f600798500801e6126a00798043801e6112e00798052801e60132007982dc801e60902007982dd801e608520079803c8042615aa010985478042615b60109854b8042601a6010980848052e07a2014b83a88052e0d96014b83f38052e150a014b83808052e0912014b80078052e1392014b80988052e028a014b80a48052e18f2014b80b98052e033e014b80d48162a0293044700a4c1cbc02930c0903d84051612de014585318200a026304290098c23b40263012f0098c2014026301670098c112c02e5012f863c804be086e0be08084c2b84021306b10084c19b41c0500798232801e60da20079803c804261282078a8043c0674010f010b0043c11b4010f01090043c11dc010f04730043c11bc010f04650043c1b34010f07130043c0fdc010f0cd50043c1b44010f01210043c2b54010f0a8f0043c00cc010f004b0043c018c010f00870097c33fc025f0e490097c1aa4025f0cf502dd40156033a005580848015608ca00558366801560e26005583688015600aa012f8569804be1406012f866d801e200ab019d002ac042c00ab046d002ac119400ab06cd002ac290400ab08ed002ac301c00ab0957002ac06dc00ab0b13002ac1ecc00ab01bd002ac0154025f08970097c0264025f05b90097c31ec025f05bb0097c10a4025f0be10097c3ab4025f0ba70097c10fc025f08190097c1eec025f04150097c176c0add) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1b86038006e02ca001b80d98006e0212001b823b8006e15de001b864c8006e036a001b85978006e08e6001b853d8006e01a6001b80708006e1512001b80d28006e08de001b83cc8006e1a72001b82e68006e0012001b81f98006e010a001b82a98006e003605f080bfc24c402ff0c1f00bfc303c02ff046500bfc1b4402ff0a4100bfc002c02ff019d00bfc203c02ff05bf00bfc0fdc02ff017d00bfc25ec02ff005b00bf4060e1236018382db8060e08da018380b68060e08e20183823a8060e097a018382f68060e12560183830b8060e13da0183832b8060e0c82018381aa8060e16c2035e80bfc06cc02ff05b700bfc11b402ff047100bfc11d402ff091b00bfc25cc02ff093100bfc24ac02ff) (ReplayFast.packedGroup 2 0x6e0016001b80ce8006e1262001b848d8006e03aa001b84958006e12e6001b80478006e0202001b85208006e11da001b82328006e0da2001b802a8006e0b6e001b82368006e1752001b80b68006e029a001b86078006e183e001b80c18006e02fe001b84838006e11e2001b85e38006e13c2))))
def a4 : List (Nat × Nat) := [(13,0xbf055408083c01c20ae05682100c0030), (60,0x76b32e85f82f817007f03e01e008003e81b80cc05e0280120060029), (67,0x3581974aa80fe03700f806002f010007c032011), (68,0x17e0aa80fe07e03e01e00e4070835015c0a8050027c12008404000c005e019), (132,0x7c03c01bc0d406803201600ad0548260120084), (133,0x1f80f006f03401920b705802b4152084), (144,0x65d09783f81f80f8078039010006e02800f8060029), (151,0x1fc0fc06582ec16e09a), (152,0xfe07e03301960be05d82dc15a03a), (162,0xee06f03401940c605f02e016e0b205702a010e036), (164,0x7d83bc1c80be05c02dc164087), (165,0x35883f81f80f8078039010808001f00c005e011), (172,0x65d2fc15501fc0fc07c03c015009e0480200060019), (174,0x35819742fc17007f03f01f00f007082c015a0a905002000dc030), (178,0x35883f81f00e4070835017e0ae0500210100071037014006002e), (181,0x2aa03f81f80f807803901c20d405f82b814008404001b806002e010007c032011), (182,0x32e83f81e006f), (190,0x5d02aa03781a80be050027c10805001c00c0022008), (193,0x10107803841740b605701c00c002e)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x10f82368043e02da010f8087807e603fa01f980fc808f603f6023d80ed808f6035a023d8253808f619de023d8441808f608d6023d8092808f608de023d86d983262021f046d0087c05b4021f023d0087c1944021f04670087c11ac021f046f0087c11cc021f0b730087c11dc021f010f00a6408f608da023d80b6808f6131e023d871b808f6158e023d8272808f6127a023d8494808f60366023d8481808f616ca023d829d808f60efe023d8241808f61cfa023d846e808f60c1a0e7880a1c246c0287001b00a1c11a40287046d00a1c05b40287097300a1c24ac028701d500a1c002c02870143011ec2ea4047b023d0120c280404830b4f0120c135c048306170120c177404830d610120c11fc048304830120c0494048306230120c0fec04830e050120c09e40483000300de408f60016023d800d808f60286023d84bd808f608d2023d8236808f608e2023d823a808f6097a023d82f6808f603aa023d8495808f61262023d84b9808f61236023d8047808f60356023d811e809060dbe0241830b809060cae02418419809060e6e024185798090615de0241857880906047e024184ec8058e011e016382348058e08da016382388058e08ea0163836f8058e097a016382f68058e0cae016384198058e0e6e0163830b8058e15e6016385778058e15e20163811f8058e14de0163823b8058e08e6016383208058e0f16016385d48058e1286016380ce8058e0202016380018058e04820163804d8058e0142016380b18090e01a6024280b1c11a402c7061700b1c11dc02c7047300b1c128c02c702a500b1c10a402c7046f00b1c11ac02c7046700b1c11b402c70aef00b1c2ea402c708ed00b1c2cd402c7055300b1c1bb402c707e700b1c1c0402c7016302444090e02da024380888090e01ea024380828090e111e024383a6801e202c702a500b1c185c02c7047700b1c11cc02c7046f00b1c065402c7000f00b1c1f0c02c702b900b1c314402c70c7b00b1c2a1c02c7016303dd4090608de024182348090608da024185d4809061286024180b6809060242024185e98090619ea0241853f80906192604a2811fc00f4047f00a506f5408f60036023d8234808f608da023d8005808f60286023d85d4808f61286023d84bd808f61236023d80b6808f612e6023d8495808f60356023d80ea808f603ae023d811d808f60d9a023d8141808f60502023d8142808f6174a023d8311808f608d6023d8237808f608e6023d8580808f6166e023d85b7808f61572023d823b808f601a6023d8073808f601f6023d8086808f6151a023d8065808f617d6023d86da808f60012023d83ea808f60aa6023d807e808f6133e051e811dc250c0477016d011dc00f4047700bd011dc34e4047700d3064c4075e003601d782348075e08da01d785d48075e128601d7848d8075e02da01d780058075e033a01d784988075e03aa01d784958075e12e601d780478075e020201d784768075e07ee01d780018075e02fe01d780c68075e037a01d7823b8075e15de01d7864c8075e08e601d780698075e01be01d782378075e166a01d782a98075e08d601d780ca8075e08ce01d783768075e039601d7804d8075e014201d782518075e095a01d783e18075e085201d786288075e0fce01d780d28075e091201d781ee815120397000b00e5c000c039701d500e5c27a4039709eb00e5c188c03970b8b0544406f609ae01bd8274806f60bba01bd8399806f608fe01bd8240806f61ce601bd8060806f61c1a01bd806d806f607da055a80c6c2ea4031b094300c6c05b4031b069500c6c02f4031b00d3064c4050e08d2014382368050e033a014384988050e1236014380ea8050e1256014384b98050e011e014380808050e0286018d80e28063615fa018d85a780636179e018d82378063609ae018d830b8063608d6018d82ee806361ac2018d8233806360906018d824080636024a018d8439819420287097b00a1c11a40287046d00a1c11c40287047500a1c12f4028705ed00a1c06740287093100a1c246c028701d500a1c24ac0287097300a1c023c0287010100a1c06ac0287018d00a1c06b40287014300dec195c037b00a500f3406b60bfe01ad8231806b603fa01ad80528191a028701ab00a1c24ac0287097300a1c246c0287005500a1c393c02870e5100a1c13940287042900a1c285c028705ff00a1c25dc0287097b00a1c11c40287047500a1c05b4028708ed00a1c0754028707e100a1c0fdc0287010f00a1c11dc02870af300a1c2bbc02870c9900a1c11cc02870aad00a1c03ec0287046f00a1c11ac0287046700a1c1b1c0287065100a1c2384028700a500a1c2374028708df00a1c03040287023900a1c17740287049700a1c1384028706a100a1c11e4028707e700a1c07340287049b00a1c1c040287014300b74043e07ee010f80b68043e09ae010f83068043e0bba010f873c8043e08fe010f82418043e0902010f87398043e0826010f83118043e0182010f807d8043e021a010f84488043e03c2010f834b8043e0fe6010f83058043e13f6010f83488043e021e01ad828f806b6016601e280c6c11a4031b046d00c6c11c4031b047500c6c12f4031b016d00c6c0634035b061700d6c326c035b083300d6c07dc035b01e700d6c11dc035b0aef00d6c2bc4035b011d00d6c327c035b098f00d6c11cc035b021b00d6c11bc1a79018d82ff8063608c6018d83688063608d2018d82368063602da018d802a8063602fe018d80fe8063603f2018d80fd80636174a018d8323806361316018d8235806361106018d823780636024a0b6e80bfc11a402ff046d00bfc05b402ff012100bfc2f4c02ff014d00bfc11dc02ff0aef00bfc11cc02ff0aad00bfc11bc02ff061500bfc33d402ff0c9302514053607ee014d826b805360bba014d823f805360906014d8240805361ce6014d806080536024a014d807d805360d2e014d854981a4200ab06d1002ac2dcc00ab0af5002ac11bc00ab04d7002ac183400ab046b002ac119c00ab0ba5002ac39e40ca1) (ReplayFast.packedGroup 3 0xb011ec0754047b092b011ec25cc047b091b011ec006c047b0469011ec11b4047b08ed011ec24c4047b008f011ec0674047b0101011ec050c047b01f9011ec08ec047b04d7011ec3a1c047b05dd011ec06cc047b0481011ec24a4047b01d7011ec0284047b093d013b407e608da01f980b6807e603ce01f98087807e6140201f985a7807e61ac201f9826b807e60d6e01f98092807e601f601f982ee807e60daa01f987028078203cf047100f3c11d403cf04bd00f3c17b403cf016d00f3c1b7c03cf061700f3c195c03cf083300f3c1cdc03cf01f700f3c079c03f30af300fcc2bbc03f30af100fcc029403f30deb00fcc263c03f30e3700fcc189403f307d100fcc139403f30bdd010d4043e0da2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1d784b98075e123601d784988075e011e01d780ce8075e020201d780a18075e03f201d785d48075e128601d780b68075e047601d783668075e047a01d7823b8075e15de01d7864c8075e08e601d780698075e01be01d782378075e1a7201d782358075e001201d782538075e0aa601d780eb809060366024185e98090617a2024181ee81332047b) (ReplayFast.packedGroup 0 0x75e003601d782348075e08da01d780058075e03aa01d784768075e1256))))
def a5 : List (Nat × Nat) := [(42,0x32e83f81f80f8078039016209e04802100e205101800bc058010), (135,0x18d41fc0fc07c03c01c80e105e02c015009e048021010007101800bc032010), (161,0x55408083c01c20b105702b415009e042018006002f), (166,0x35883f81f80f804001c40dc05001f00c0052019), (177,0x5f92aa03f81f80f807803901c20be05702b414009e04202000e003001780a4032011), (191,0x17e4aa80fe07e03e01e00e406a02f815c09e04001c40a003e01800bc052019), (198,0x19741fc0fc07c03c01c808404001c406002f014807c032011), (214,0x7f02a013c09001f80bc050010), (222,0xd620fe07e03e013c08003881b80a003801800a403c008), (229,0xd6065d2aa040413c07e03881b80c005001800a403c011), (235,0xaa810107803901c20ae05682a013c084038818006002f), (243,0xcba55407f03f01f00f006a02c015009e048021010007001800bc032010), (252,0x18d4aa80fe07e03e01e00e106a02f01600a804f024010808001800bc032010), (285,0x1974aa80fe07e03e01e00e404202000e2030017807c032011), (287,0x1d00e046af2aa035010007f03c81900a802f00f8064022004)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x21b833f8086e087e0d1a80edc050c03b7047700edc11cc03b7046f00edc11ac03b7046700edc06bc03b7019d00edc076c04370469010dc11b404370471010dc2bac04370af3010dc2bbc04370af1010dc11d404370101010dc2ab4043706d1010dc19440437079f010dc129c043706df010dc195404370233010dc08d404370231010dc0fdc043700a5010dc358c04370deb010dc04740437011f010dc049c04370129010dc007c04370e01010dc0f9c04370401010dc200404370bdd010d4076e028601db866a8076e035e01db80d58076e033a01db82328076e11b601db82df8076e0da201db83668076e00ea01db855a8076e154a01db80808076e131e01db836f8076e17ce01db85ff8076e190201db80dd8076e014a01db83c58076e1a0601db808b8381202870cd500a1c06bc028708ed00a1c0674028704d700a1c185c028705dd00a1c01d40287048300a1c12040287008f00a1c11a40287046d00a1c050c03b70a4100edc040403b701db011fc241c047f0bc7011fc2784047f0c07011fc06cc047f0109011fc2cbc047f010b011fc0694047f04e5011fc3724047f00ef011fc11bc047f046b011fc119c047f0651011fc33bc047f0017044f4076e033a01db866a8076e0c2e01db80a18076e020201db83688076e00ea01db80478076e08d201db82368076e09ae01db82ee8076e090201db82418076e08fe01db80d78076e0f3e01db82e58076e035a01db80ed808fe08de023f84c7808fe19de023f8702808fe1ae6023f859b808fe16b2023f86e4808fe022e023f800f808fe0dda023f8272808fe0a9a023f85ee808fe116205c480a1c01d40287008f00a1c11a40287046d00a1c135c028705dd00a1c120c0287047f00a1c104c0287048100a1c06bc028701bb00a1c2bec0287095300a1c25440287096300a1c253c02870e3500a1c2fac0287046f00a1c300402870143011fc1e7c047f09e1011fc2c34047f01b3011fc06c4047f08a9011fc047c047f0127011fc04a4047f04bb011fc3504047f0621011fc032c047f04a3011fc138c047f08b3011fc175c047f086f02564050e0902014383688050e0d9a014386568050e1992014387028050e014a0143808b832d2011f04650047c16fc011f06d10047c2dac011f092d03854006e1236001b84b98006e1262001b84958006e03aa001b80058006e033a001b80478006e0202001b800d8050e08d2014382368050e02da014380a1808fe0b8e023f8255808fe08de023f8239808fe15fa023f8580808fe166e023f85ac808fe08ee023f826b808fe0c1a023f830b808fe1b86023f82ee808fe16e6023f82e7808fe08fe023f8241808fe0902023f873f808fe183e023f86e8808fe17d6023f84f0808fe01a6023f8073808fe01f6023f8086808fe02ba023f853d808fe1b72023f86da808fe018204a680aec11cc02bb047700aec185c02bb0b5900aec2cdc02bb0b0100aec2bf402bb05c700aec119c02bb065100aec07c402bb0c2900aec03041b690143848d8050e0036014382348050e08da014380b68050e0016014380ea8050e1256014384988050e12e6014380478050e0286015d860780576183e015d80ae808fe1286023f811e808fe08ee023f8239808fe08de023f8251808fe095a023f804a808fe1c22023f8695808fe01be07ce811ec307c047b0c0f011ec11a4047b046d011ec05b4047b04d7011ec185c047b05dd011ec120c047b0481011ec2364047b04ad011ec370c047b00a1011ec128c047b014b011ec365c1a95015d84988057603aa015d84958057612e6015d848d80576011e015d860f80576181e015d82348057608da015d80ce805760202015d85208057611da015d827280576047a015d84838057611e2015d85e38057613c2015d8603805760366015d80848057603ae015d859780576034a015c811ec0674047b0931011ec246c047b01d5011ec24ac047b0973011ec023c047b0101011ec307c047b04e5011ec1b44047b0c0f011ec11a4047b046d011ec05b4047b0a41011ec058c047b01b3011ec25ec047b005b011ec301c047b01d7011ec11dc047b0aef011ec11cc047b0aad011ec11bc047b04a3011ec1804047b0e11011ec1574047b00df06954075e09ae01d786e18075e0bba01d7823f8075e090601d7874e8120202c70c1f00b1c139402c703f300b1c1b4402c70c0f00b1c291402c7046d00b1c05b402c70c0b00b1c2de402c7019f00b1c066c02c7016300ebc11dc03af0aef00ebc11cc03af0aad00ebc11bc03af079b00ebc128c03af060100ebc025403af055d00ebc02340109016382368058e02da0163826b8058e1b86016382ee8058e17d204a280a1c006c0287046900a1c11b40287000b00a1c06740287093100a1c246c028701d500a1c24ac0287097300a1c023c0287010100a1c2904028708ed00a1c050c02c7090700b1c23c402c70bc700b1c278402c70c0700b1c06cc02c7010900b1c2cbc02c7010b00b1c069402c7015d00b1c185c02c70e8700b1c058c09c9015d84f0805760366015d84788057602da015d857780576155a015d82ae80576023a015d806f8057202c704d700b1c370c02c705dd00b1c11bc02c7048300b1c120402c7046b00b1c361402c7046703284050e0036014382348050e08da014380058050e033a014384988050e1236014380ea8050e1256014384b98050e011e014380808050e11da014380a18058e03f2016384a18058e1752016380b18075e179a01d785a78075e032a01d7830b8075e1ac201d780698075e0aa601d7800482a0a02c7001b00b1c11a402c7046d00b1c002c02c701d500b1c23b402c7092b00b1c25cc02c7091b00b1c24c402c7008f00b1c067402c7010100b1c050c02c701f900b1c2ea402c7047100b1c11d402c704bd00b1c17b402c7016d00b1c075c02c706df00b1c185c02c7065700b1c20cc02c7073700b1c2bcc02c70aef00b1c2bc402c7023f00b1c09fc02c70163011ec06cc047b0121011ec2e54047b0bd3011ec2f44047b0bc3011ec015c0999) (ReplayFast.packedGroup 3 0x1db82db8076e08da01db80d78076e15f601db84a88076e12c601db85308076e08de01db85258076e125a01db85098076e195a01db82848076e199201db83cf8076e032a01db83658076e0d9a01db81ef8076e080e01db844e8076e11760d4080a1c06bc028708ed00a1c06740287014300edc076c047f01a7011fc241c047f0bc7011fc2784047f0427011fc023c047f0469011fc11b4047f0aeb011fc2904047f0101011fc301c047f0109011fc27ec047f0b2f011fc2ecc047f010b011fc14b4047f021b011fc23fc047f0181011fc141c047f07b1011fc15c4047f0577011fc059c047f0415011fc106c047f068d011fc14ac047f07c502674086e120e021b85978086e084e021b85b58086e11da))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x12380d78048e11da012380ce8048e0fc2012382f98048e09ae0123830b8048e0bba0123823f8048e0906012382408048e03b6012380808048e0da2012383288048e08ca012383cf8048e19de012382378048e16020123859b8048e0246015d8713805760ef6015d80d9805760b9e015d849e824a20247012300aec049c02bb012900ae4076e0826) (ReplayFast.packedGroup 0 0x12380a18048e0b6e012382368048e02da012382e38048e08ce))))
def a6 : List (Nat × Nat) := [(13,0x55408083c01c20ae05682100c0030), (71,0x17e01c20ad0500210050010), (145,0x6b12aa03f81f80f8078038415c0ad054028013c08404000c4032010), (161,0x2aa03f81f80f8078038415c0ad050027810808001880bc032010), (177,0x31a95501fc0fc07c03c01c20d405f02b81500a004f824010808001800bc032010), (235,0x35897e41fc0fc07c03c01c20de06802e816c08001f00dc060019), (269,0x1d00de068032416c0b005702b4152084), (286,0x35897e4aa80fe07e03e01e00d4050027c10808001800bc032011)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2498008822ea048f07430123c31fc0bc1024582148091616ba024583d88091609ea024580c3809161812081e8121c3344048705fd0121c11dc048704730121c11bc048705bd0121c002c048704710121c2d3c04870af30121c2bbc04870af10121c11d404870aad0121c12f4048707310121c1274048707b90121c13a4048705dd0121c1b7c048704910121c204c0487047f0121c325c04870af50121c0fec048704130121c0364048700df0121c03ec0487010d0121c188c04870a890121c22bc0487024f0121c094c048706cb0121c32ec048706db0121c03040487082b0121c1194048704ad0121c1a84048700990121c11a404870d110121c2284048706990251409060bfa0241856c809061296024184a98090612a2024184dd8090612c60241857580906097a024183988090617ca0241851b8090608da0241824e809060f72024182348090609d202418232809060b7e02418409809060da202418337809060826024185f1809061a3e024181338090615fe02418086822ba042b0cd1010ac16f4042b05fd010ac23b4042b01ab010ac002c042b00d1010ac0854048302270120c08b40483022b0120c0794048306d10120c07d4048303fb0120c03040483098f0120c1194048304690120c11b4048304710120c2d3c04830af30120c338c04830af50120c11d4048300df0120c03ec0483010d0120c188c048306250120c1a8404830a890120c139404830d110120c2284048300cb0120c07440a3d021582fe8085611da0215800580856033a0215847780856195a0215855a80856154a021585e5808561c3a021585ff8085619020215856f8085619120215859880856127a021585568085608da021580d4808560b72021583418085608d2021582a280856112e021582328085600ce0ca08068c17f401a3000b0068c06ec01a30ad90068c38d401a30aeb0068c11b401a304690068c119401a308db0068c16fc01a308e90068c1b3401a30e1d0068c32ec01a3093d0068c1db40c71001b80ea8006e0016001b80ce8006e1256001b84988006e12e6001b848d8006e003600d180d780346024600d1858580346181e00d1860f80346020200d1811f8034602ba00d183908034608da00d180b680346042a00d180c18034600fe00d181778034605da00d181788034605ce00d1817280346082600d181fd8034601de00d1804b803460ec200d180688398a042b0471010ac11d4042b04bd010ac17b4042b016d010ac01dc042b0073010ac185c042b0657010ac1cdc042b0641010ac0bf4042b0b61017b4057609ca015d83688057607e6015d80ae80856042a0241810b809060426024181068090603e20049804b80122047f0b0b011fc303c047f005b011fc301c047f0101011fc307c047f0a45011fc306c047f0907011fc38a4047f0109011fc3534047f0b2f011fc086c047f08ff011fc0604047f092f011fc15c4047f0577011fc1f14047f041b02954057608ca015d82348057608da015d82388057608ea015d80b6805760286015d823b8057608e6015d8237805760946015d83cf805761c22078a80a1c135c0287061700a1c17740287079f00a1c37fc0901012380d78048e11da012380ce8048e0246014380cb8050e0286015d82db8057608da015d80b68057602ba023f80d3808fe120e023f85e3808fe13c2023f8108808fe15d6023f826b808fe0bba023f823f808fe0906023f80ed81202042304270108c2784042309070108c23b404230bc70108c290404230c070108c0424042309fb0108c2cbc04230bb30108c042c0423052d0108c086c042308ff0108c06040423092f0108c1ec4042305710108c15dc042301670108c10540423041b0108c1a340423052b0108c1f14099d01db80d98076e0b6e01db82368076e037601db857d8076e12a201db84b18076e1c6201db86af8076e17d601db866e8076e0e2601db83668076e16aa01db86ce8076e1af201db859f81cd202bb05b700aec11b402bb0ba900aec05b402bb019700aec06bc02bb019d00aec057403b7047700edc2d3c03b70aef00edc11cc03b70a7b00edc11bc03b704ab00edc119403b705bf00edc1c4c03b706cd00edc01fc03b70e0700edc0df403b701b300edc028c03b7092900edc24f406a9015d80d78057609ae015d830b805760bba015d803f8057608fe015d8241805760902015d813a805760b7e015d801e805760956015d8237805761ae6015d80d9805760146015d849480576127a05ce80a1c065c028701af00a1c23b40287019d00a1c01dc0287014300aec241c02bb0bc700aec278402bb042700aec06cc02bb015d00edc290403b70c0700edc042403b709fb00edc2cbc03b70bb300edc042c03b7052d00edc086c03b708ff00edc060403b7092f00edc1ec403b7057100edc15dc03b7016700edc105403b7041b00edc1a3403b7052b00edc1f14099d015d821380576120e015d847680576178e015d830b8057619aa015d80ce80576085e015d80dd8057615b2015d84a88057612c6015d8575805760f16015d84198057618ca015d8360805760d7a015d85f38057617fe015d866b8057608da015d823f805760906015d8340805760da6015d828180576038e015d84088057608d2015d820980576022e015d80c7805760dc2015d823280576099a015d863e805760e9206cc80a1c01dc0287061700a1c1b7c0287094300a1c01cc0287072100a1c18fc0287031700a1c0c540287027f00a1c11b40287003d00a1c33bc028700a500a1c2ea402870af300a1c2bc41b1d012380d78048e11da012380ce8048e02860123809180576034e015d848380576178e015d84f080576011e015d80d9805760956015d82378057608e6015d858080576166e015d857d805761726015d823b805761482015d8603805760422015d8109805760212015d8713805760216015d8093805760252015d86db8173a024701430091c16dc0247046d0091c06740247012300aec11dc02bb0aeb00aec11cc02bb010100aec11bc02bb06d100aec1e7c0421) (ReplayFast.packedGroup 3 0x98f007bc2d5c01ef0cd1007bc016c01ef05bb007bc21ec01ef0957007bc026401ef01b5007bc03dc049706df0125c1904049703ad0125c2fec049700b50356403de001600f78365803de07be00f7807b8092e078e024b81d88092e19ee024b806b81f7201ef000b007bc1b2c01ef03df007bc1b3401ef00c1007bc03dc049703b30125c1314049700d703ee4092611da024982148092619660244807bc104c01ef000b007bc0f7c01ef0629007bc026401ef0413007bc030401ef000b007bc0f7c01ef098f007bc0fdc01ef0249007bc12f401ef0731007bc1d0c01ef0247007bc1ee401ef0697007bc270401ef09c5007bc03dc049705e7024e40926080e024981ef8092615aa0249854b809261bba))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x658668801960016006580ce801961322006581218019608da006582348019608ca006582df801960d9a006583658019607ee006584c78019611160065807b801960492006582dc801960c4a0065844b80196002e006580328092e00ce024b85fc8092e197e082c807bc002c01ef046d007bc11a401ef0465007bc1b2c01ef03df007bc1b3401ef) (ReplayFast.packedGroup 0 0x1960346))))
def a7 : List (Nat × Nat) := [(13,0x2aa04041e00e105702b4108060), (36,0xb604001fc0fa07901d80dc062029), (50,0x55407f83f01f00f0070035017c0b805802b815a0a80508278122084040018006002f), (104,0xaa80ff07003541780a805002780dc06001800bc058010), (145,0xaa80fe07e03e01e00e105702b414009e0420200062019), (161,0x1ac4ba20fe07803841a80ba05702a014008401c00dc06202f), (174,0xfe07e03e01e00e106a02e816c0ae054028012008404000c4032010), (237,0xd620e406a82fc1600ae056827813009004202000fe07d03c81b805c028), (264,0x1fc0fc07c03c01c20d405802b815a0a904f0260120084), (266,0xaa80ff07e03e01e00e005f02b815a0a8050027810808003000c005e010), (287,0x7f03e01e00e105802b815a0a9050027c130084), (288,0x1f80f807803801aa0ad05402000dc0600180080032010), (290,0x7f83f01e00e406602f81760b805b82c015a091), (291,0x6af07001e40c005a02a00f807002000f806402800e), (292,0xff07e03c01980be05d82e016e0b00568270130091)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x265827f809960336026584a18099619d6026580cb8099619a20265800580996033a026581208099608da026582348099608ca02658407809960b7e026581fb8099602fa026584a88099612c60265863380996018e0265806a8099601a6026583fd809960aa6026580ca82dda048309430120c3344048305fd0120c002c048304710120c2bac04830af10120c2ff404830c990120c092c048304750120c2da404830aab0120c037c0483003f0120c12f4048307310120c0994048302630120c1274048307b903b24088e0342022382fe8088e08ee022382398088e08de022382358088e08ce022380ea8088e030e022380d18088e121e022384cc8088e12f2022385ad8088e044e022381168088e0456022383688088e1776022380fa8088e113a022382098088e08ca022381108088e08d2022384fd8088e08da0223811180906193202418086822ba030f05fd00c3c11dc030f047300c3c11bc030f046b00c3c119c030f01870120c089c0483022d0120c08ac048306d10120c104c048304650120c11a40483046d0120c2bd404830bfd0120c3264048306230120c194c0483010d0120c22bc1511018784778061e195a0187855a8061e154a018781208061e12ae018785b48016a00cb09150032c248400cb09190032c006c00cb05fd0032c075400cb000b0032c067400cb006500c3c065c030f0187013bc090c04ef01a3013bc140404ef0277015cc16dc05730373015cc0dc405730299015cc11b4057307b9015cc263405730471015cc2bc405730d39015cc092c05730475015cc02dc05730a33015cc33a4097902778213809de11e202778483809de11da027785e3809de19d6027780cb809de0bfa02778005809de033a02778668809de128602778125809de08da02778234809de08ca02778366809de04ea02778126809de0dbe0277824e809de1a620277825e809de15aa0277856c809de151e02778019809de0eea0277836d809de0132027782dc809de0b76027786f9809de1b820700813ac250c04eb00d3013ac037c04eb0d59013ac2a0c04eb0191013ac17dc04eb03dd013ac2d1c04eb01a502a24093611e2024d8483809360a7e024d829e80936038e024d80e4809360d7a024d85938093613f2024d809c81c1a04970d390125c02dc049700d30125c326419490187800d8061e00ca018786758061e03aa018780058061e030e024b82db8092e06e2024b814c8092e05d6024b82368092e131a024b86718092e01a606948121c23b4048709070121c23c41c39018780328061e12860187800d8061e19a2018786758061e032e0187848a8061e12420187848c8061e11da018780ea8061e0016018780ce8061e0452018785ab8061e0486018782368061e08d2018782328061e101e018782df8061e0e26018783668061e07ee0187837d8061e0066018780258061e00c6018780698061e18d2018783128061e0b720187849e8061e018e0187836f8061e1c3e0187824e8061e17f6018783658061e097a018785f98061e15a60187804c8061e0b76018782148061e1bb6018783f38061e0f62018783808061e030e0c088063c1ac4018f066d0063c1be4018f03c70063c031c0b3d024384a18090e19a2024386758090e122a024384908090e03a6024382fe8090e03aa024380058090e08e20243823a8090e097a0243824e8090e0bba0243836f8090e192e024380698090e1a720243801e8090e0396027c8114c250c04530cd10114c33ac045301970114c17f404530ad90114c2544045309630114c2bac045304bd0114c1cc404530be50114c28dc0453046d0114c1274045307b90114c11a4045308c10114c11940453080f0114c16fc045300d30114c1c4c0df50065848c801960036006582fe8019608ee006582398019608de006583f08019600ca022982db808a606e202298107808a609560229814c808a608da02298509808a611de02298232808a608e202298575808a6169e02298364808a6179602298752808a609aa022984cc808a61116022987378123200cb09150032c248400cb09190032c006c00cb05fd0032c23b400cb01d50032c002c00cb019d0032c334400cb00650114c241c045308f10114c2f1c04530e1d0114c282c045301a30114c0854045302270114c08b40453022b0114c0794045306d10114c14040453098f0114c1194045304690114c11b404530aeb0114c326404530af50114c328c04530a0f0114c0364045306230114c1b6c045302210114c374c09c90215847880856120e0215847680856178e02158505808561c3a021582138085616d6021580ce8085613220215807b80856141e021582b58085617be021582b680856085a0215810a808a608da02298234808a608ca02298366808a61116022984ab808a6176602298085808a61b96022984b7808a60f7e022983d8808a6088602298227817aa042b08f1010ac241c042b0cd1010ac17f4042b0477010ac11c4042b0475010ac12f4042b049d010ac13a4042b05dd010ac1b7c042b0813010ac11fc042b0c97010ac2bd4042b0413010ac0434042b0623010ac121c042b0a89010ac2cbc042b010b010ac032c042b08af010ac0694042b0263010ac37b4049d00f78213803de11e200f78483803de11da00f785e3803de12a200f784b1803de0d8200f7809e803de14a200f785a0803de13f200f780b4813d200cb001b0032c334400cb09150032c248400cb09190032c17f400cb01d50032c002c00cb02150032c068c00cb09990032c25e400cb02410032c283c00cb0065007bc089c01ef0229007bc08b401ef022b007bc079401ef06d1007bc07d401ef07b9007bc104c01ef03fb007bc19bc01ef00c1007bc263c01ef0465007bc088401ef0469007bc27ec01ef0a01007bc11b401ef0bc5007bc088c01ef0a0b007bc11c401ef0aef007bc2bc401ef0ce3007bc1fcc01ef0475007bc037c01ef00e9007bc03ec01ef010d007bc073401ef04bd007bc33a401ef06a1007bc146c01ef05e7007bc124401ef08a1007bc1a641d71) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x469013bc11b404ef0c99013bc035c04ef00d5013bc03ec04ef010d068e4088e0036022386688088e00ca022384898088e03420223848a8088e12420223848c8088e0bfa022384768088e03aa022380058088e033a02238111809de032e02778675809de128602778132809de034602778125809de08da02778234809de08ca02778407809de0b7e0277854d809de148e027781fb809de009602778069809de18d202778063809de0dbe027781e0809de07860277824e809de10a2027783a8809de097a0a968132c33ac04cb000b0132c099404ef06df013bc0f0404ef030b013bc127404ef03fb013bc000c04ef04bd013bc11d404ef0ad9013bc11c404ef017d013bc11b404ef0469023240996148a) (ReplayFast.packedGroup 2 0x9de084e02778478809de120e02778476809de0a7e0277829e809de038e027780e4809de0d7a027784b5822fa045b01a30116c17f4045b04770116c11cc045b046f0116c11ac045b04670116c2eec045b02270116c08b404ef022b013bc1b4404ef0407013bc119404ef))))
def a8 : List (Nat × Nat) := [(50,0xaa810107f83c015c0ad04f02100c0030), (99,0x17007e03e01c008003881b80c806002800c005e029), (123,0x7e03e01e00d505682a4142091), (195,0xfc07c03c01c00be05702b41500a004f821010006e03000c0032010), (266,0xff07e03e01e00e005f02b815a0a904f024410808003000c005e019), (273,0x15502020ff07802b815a0a8042018006002f), (276,0x7e03c01c00d505702a013c098040018005e011), (278,0xfc07c03c01c00a104802000dc0600180078032010), (288,0x32e95501f80f8078038017c0a004f821010007103000c005e011), (289,0x7f82b41520a0), (293,0xd6065d2aa03f01f00f007002000dc030010006402200e), (294,0xb802b415209d04c024010808003881b80a0030), (306,0x55407e03e01e00e006f02f81780a8050027c10808003000c005e011), (314,0x15502e20ad05481b80a00300178080032011), (315,0xb802b415209c04c024010808003881b80a0030)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x991009dc04ec05cb06df0172c0c2c05cb09ef0172c0f0c05cb026b0172c0f1405cb049d0172c34c405cb098f0172c238c05cb088b0172c1dcc05cb00a50172c12f405cb076d0172c0eb405cb05bb0172c2fcc05cb0ad50172c0e1405cb003706eb404ee0446013b84c8804ee03aa013b800d804ee00ca013b84ce804ee1332013b8013804ee130a013b84bc804ee0346013b85bd804ee11da013b8005804ee033a013b809d80b9608da02e5823480b9608ca02e582df80b960d9a02e5836580b96131e02e5844580b9605ca02e7806b80b9e01aa02e7806c80b9e024a02e7806f80b9e0c4a02e782dc80b9e05ce02ef84c580bbe014a02ef850880bbe0c5602ef82a780bbe033e02ef82dd80bbe03a20c0c8173c002c05cf03df0173c0f2c05cf03b50173c101c05cf0b510173c02d405cf0569043640b96057202e5805280b96131602e585da80b96131e02e5817280b9e19ee02e7847d80b9e16a602e7831b8235a05cb046d0172c002c05cb098f0172c262c05cb076d0172c16e405cb04690172c119405cb06cb0172c23b405cb019d0172c0ecc05cb05c30172c0ebc05cb07730172c12f405cb07b90172c16ec05cb049d0172c10a405cb02e50173c32cc05cf00bb0173c29cc05cf067d0173c045c05cf07910173c066c0a9102b981e580ae619ee03b4809dc2614027705fd009dc11dc02770473009dc11bc0277046b009dc119c027708ed009dc075402770bc1009dc2d3c027708e3009dc1b34027702c7009dc0b140277027d009dc1924027706f3009dc11940277009b009dc028402770ce3009dc12b4027702a9009dc035c0277010d009dc0ae4027702b7009dc3414027709fb009dc04ec05cf065d0173c1f4c05cf05ef03d840ae6080e02b9806580ae6016a02b982ce80ae60a3e02b980cf80ae603a20c0c8013c068c004f05fd0013c009c05730991015cc0794057306d1015cc08bc05730227015cc08ac0573098f015cc11940573098b015cc029405730469015cc239c08d9002785bd8009e00160027815c8009e08da002782348009e08ca002782df8009e0d9a002783658009e131e002784458009e07be0027801380b9e0dbe02e781e280b9e075a02e7824e80b9e1a6202e7805280b9e16a202e785f980b9e1bba02e7803380b9e170e02e785b280b9e00ae0cb08013c11b4004f04690013c1194004f06cd0013c263c004f06cb0013c002c004f00270173c036405cf02e70177c120c05df03c90177c177405df098b0177c029405df049d05f940b9e01f602e7806d80b9e01b202e7806a80b9e01ae02e7800580b9e08ca02e7836580b9e07be02e7836680b9e131e02e782df80b9e07ee02e783f580b9e018202e7862b80b9e05ce02ef852680bbe16a202ef843680bbe139202ef800880bbe004a02ef82d380bbe142202ef82c980bbe07da02ef802b80bbe0e8e06688173c1b2c05cf03df0173c1b3405cf098f0173c0ed405cf0a970173c029405cf0a110173c1f64048d002784c78009e176a0027801380b9e102602e781e480b9e076202e784c580b9e014a02e7847d80b9e16a602e7831b81742004f0bb50013c263c004f046d0013c11a4004f05bf0013c002c004f07eb0013c0304004f06b10013c1314004f09b30013c0ed4004f0a970013c0ebc004f076d0013c0294004f04bd0013c1ee4004f05b90013c1274004f02e50013c16ec004f00270173c0ffc05cf062b0173c00dc05cf00670173c28140bcd02e5805280b9607be02e584c780b96085202e5817280b9e132a02e782f380b9e1a1202e780338284205cb098f0172c1db405cb03f70172c207405cb06af0172c069405cb019b00b840ae616f602b982fe80ae608ee02b9823980ae608de02b9823580ae608ce02b9800580ae6033a02b9823880ae615e602b9857780ae608ea02b9855680ae6097a02b9839880ae6093a02b983dc80ae609d202b9836f80ae6102602b983ef80ae615ea02b981fd80ae615c602b9853e80ae601ae02b9806a80ae6024a02b9807380ae611ce02b985c780ae6014a02b9804d80ae60d9a02b9813e80ae60c9202b9837980ae6055202b9823280ae60cde02b9854480ae6057202e5830780b96139202e584a680b960fee02e582f0800a6005208b4815cc0fec057308c3015cc14dc057301a5015cc066c18c50223800d8088e00ca022385bd8088e0bfa022380ea8088e05720223811180b9603ca02e5836880b96045e02e5811380b96045602e584c780b96131602e5805280b9608ca02e5847380b9608da04688111c17f40447000b0111c23bc04470ab50111c2a94044702230172c320405cb0adf0172c2ffc05cb0c5f0172c24f405cb04bd0172c11b405cb0aad0172c1a0c05cb05b90172c127405cb06b30172c157405cb04e90172c3594102502b985bd80ae612ea02b9811180ae603ca02b9836880ae611c602b9823280ae608da04688111c17f4044708ed0111c23bc04470cad0111c2ad404470cc90111c2a94044708eb0111c320404470adf0111c322404470c670111c2ffc04470c4b0111c06cc044704bd0111c1cc40447046d0111c2ab40447049d0111c1ee4044704690111c1194044705bf0111c1b34044706cb0111c20ac04470067075e401960036006582fe8019608ee006582398019608de006580058019612320065849080196122a006580328088e03420223811180ae60b6e02b981b980ae606e202b981bb80ae606ea02b9825580ae608da02b983dc80ae608ca02b9857580ae615e202b9857a80ae618ea02b9873780ae61b1a02b9854480ae6146606228111c0194044701a10111c2454044709210111c24640447001b0111c17f4044701d50111c002c0447019d0111c334404470223015cc241c057308f1015cc090c05730a57015cc068c0573090f015cc08b405730ceb015cc250c05730275015cc092c0573046d015cc11a405730465015cc2a6c057303df015cc34ec0573002f015cc008c05730277015cc1b7c057303c1015cc0f0c0573049d015cc216405730667015cc12f4152d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xb0025c06740097003d0025c02dc0097046d0025c11a40097080f0025c16fc00970a470025c0fdc009700330025c012c02770063009dc034c02770c69009dc04ec044706df0111c0f140447049d0111c34c4044700a505f9404ee0d62013b8336804ee0792013b82cf804ee1316013b8052804ee0c6205a4805bc250c016f0ceb005bc2dec016f05fd005bc002c016f0d39005bc02dc027700d3009dc38641949002780328009e0036002780ea8009e0446002784ce8009e133200278013804ee027602e580f280b960da202e5847180b9608ca02e58236811a2027701d5009dc006c02770065009dc088c0277099d009dc266402770027009dc2614027701cf009dc068c02770b7b009dc002c0277) (ReplayFast.packedGroup 2 0x12e1286004b86758012e16f6004b82fe8012e0016004b8025804ee057e013b8366804ee0586013b813e804ee08ca013b81fd804ee0182013b8358804ee0006013b8234804ee01a6013b806d804ee01f6013b82a9804ee08da013b839f804ee0ab6013b82f8804ee07e2013b82d182a22009709430025c33ac009701970025c2dec0097))))
def a9 : List (Nat × Nat) := [(19,0x2aa04041e00ae05682a013c08403000c005e010), (20,0x23805b026808003a00b), (37,0x55407f03e01e00e0054027810808003000c005e011), (50,0x55408083fc1e00ae05682100c0030), (91,0x32e95501fc0f8078038010006001800bc040011), (348,0x5c01fc0fc070033010007e03881b80c0030)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x477013bc11cc04ef046f013bc12ac04ef01ab013bc002c04ef020f013bc236c04ef08e9013bc284c04ef0ea5013bc097c04ef088b013bc375c06dd013f800d804fe0bfa013f823b804fe08e6013f8237804fe001e013f82db804fe08da013f8577804fe18da013f81b8804fe15ea013f814c804fe00ca013f81bc804fe1316013f8255804fe08ca013f85bd804fe0356013f80ea804fe0016013f80ce804fe0a4e013f81ba804fe0032013f8074804fe041e013f809e804fe0e26013f8069834e201d30b6b0074c23c401d305b70074c11b401d304710074c11d401d304bd0074c127401d305fd0074c2d3c01d30aeb0074c262c01d303730074c1ee401d307190074c2f7c01d3036f0074c36fc01d30aff0074c0d4c01d301250074c028c16fd001980058006607f6001982db8006608da001982388006608ea001982fe8006615ea001985778006615e6001985a78006615d60019823b8006608e600198237800660956001982328006605d6001986718006601ae0019806a8006601b200198069800660d2a001981078006611b60019847480066142600198752800660fd60019812f80066196a001985448006607be001984358006610da001982a58006600520019800c81782001f001b0007c0194001f0b7b0007c23b4001f01ab0007c002c001f000f0074c241c01d308f10074c2f1c01d304270074c04fc01d300e9013bc261404ef02e5013bc263c04ef08e3013bc0aa404ef046d013bc045c04ef0125013bc11a404ef02770173c236c05cf06df0173c0f1405cf049d0173c34c405cf00a505f940b96084e02e5847880b960bfa02e5847680b960d9a02e5816380b9603ca02e5823280b96159202e5823480b9608da02e585e080b9615be02e5805080b960f8202e5830180a8a055309850154c0754055308e30154c11b4055304690154c1194055306d10154c2b240553024d0154c319c05530a370154c320405530c890154c317c055300a50679409de130a027780ea809de11c602778236809de08d202778232809de0da202778564809de049a0277851b809de1902027784ab809de19ee0277825e809de0e6202778683809de093a027783dc809de127e0dce8126c241c049b0aa30126c2ebc049b099d0445404fe16f6013f8005804fe1286013f809f809360dbe024d815f80936078a024d824e809361a62024d801e80936014a024d825e8093617e6024d801982a3a027f0943009fc33ac027f0197009fc23c4027f0907009fc23b4027f01d5009fc002c027f019d009fc04f4027f0275009fc068c027f0713009fc23ac027f0465009fc3a3c027f046d0234404f6049a02768074c149c01d308f10074c2dec01d305fd0074c11dc01d304730074c11bc01d301d50074c03a4027b02bf009ec1b34027b02c7009ec0b0c027b01e5009ec1194027b0719009ec11a4027b02b7009ec11b4027b095f009ec11c4027b0027009ec3364027b0475009ec0494027b0849009ec29f4027b0b8f0256403a60a4e00e985b5803a611e200e98483803a611da00e985e3803a603aa00e98005803a601d2013d836f804f60782013d8113804f6186e013d81e2804f6093a013d8656804f6097a013d85af804f615b2013d86df80e1201d3098f0074c149c01d308f10074c241c01d30b7b0074c17f401d308ed0074c075401d3000b0074c04f401d304690074c11b401d30ca30074c3a3c01d300270074c23ac01d300e9009fc068c027f0d2d009fc13a4027f0813009fc1f7c027f00a50473404f6131e013d85b5804f616f6013d8476804f60356013d8005804f608ca013d846d804f60da2013d838c804f6027a013f806c804fe024a013f809f80aa608da02a9815480b96132202e5836580b9605ca02e784c580b9e014a02e7850880b9e0db602e7831580b9e0a9e02e780cf80b9e0b7202e782dd80b9e03a20c0c8172c1c6405cb098f0172c23c405cb09070172c23b405cb0bc70172c1f7c05cb0c5f0172c13a405cb09510172c251c05cb0d310172c36fc05cb06db02dc40aa6131e02a9847880aa6120e02a9847680aa6178e02a982fe80aa6168602a9866480aa6154a02a980dd80aa615b202a9872b80aa60d9602a985ff80aa618960ebc809fc263c027f0b6b009fc23c4027f0907009fc23b4027f0bc7009fc17f4027f0aeb009fc328c027f0bdf009fc36fc027f0ea5009fc1b6c027f0cb5009fc0294070d013d85b5804f616f6013d8013804f608da013d8025804f6027e013d829f804f60a7a013d80e3804f60392013d8593804f6027a09f8809fc1c64027f08f1009fc241c027f08ed009fc2f1c027f01b9009fc24fc027f08fb009fc0ed4027f03b1009fc341c027f0b5f009fc36fc0b71004b82138012e16d6004b84788012e120e004b84768012e178e004b85a18012e0e16004b85528012e15b2004b80dc8012e0d82004b85548012e027e004b80e4827e2004f05fd0013c2bd41c31000f80328003e0036000f80ea8003e0016000f80ce8003e004e000f86758003e1286000f80258003e12ea000f84c28003e0452000f85ab8003e05ca000f815f8003e0d9a000f813e8003e08ca000f80018003e08d2000f82368003e1d1a000f86718003e01a6000f806f8003e1ab2000f82a98003e0346000f81638003e0d9a000f82328003e08d2000f82368003e1782000f80508003e0546000f804d8003e0552000f82148003e0bfa000f85778003e1286000f85bd8003e08ee000f82398003e08de000f84768003e0356000f84758003e1c2e000f81278003e0fce000f82448003e001e02e781ee80b9e056e02e782a280b9e0f4602e780d28314205cb09850172c33ac05cb01970172c2dec05cb01d50172c002c05cb019d0172c00f405cb08e30172c33c405cb046d0172c11a405cb04650172c203c05cb05bf0172c291c05cb00d30172c088c05cb03c50172c04ec05cb00c3029f4088e0222022380198088e007a022384a18088e014a022385088088e118e022385278088e0a9e022382068353a027703a1009dc25ac0571) (ReplayFast.packedGroup 3 0x46d009fc11a4027f0465009fc23a4027f05bf009fc1b44027f090f009fc2ad4027f0aa5009fc3254027f0c81009fc2ffc027f0c5f009fc16e4027f06b3009fc2f64027f0aad009fc21740761000f800d8003e00ca000f85bd8003e0bfa000f823b8003e08e6000f82378003e0016000f8007804fe0b6e013f81b9804fe06e2013f814c804fe06f2013f8236804fe0f72013f8238804fe15de013f857a804fe08ea013f8636804fe097a013f824e804fe027e027780e7809de12ea027784c2809de1d1a027784ed809de17820277870d809de01460277804e809de01ae02778069809de06a6027781ae809de04ee02a9801e834e204ef05fd013bc16dc04ef046d013bc2bbc04ef0b4f013bc2bac04ef))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x27785ff809de18be02778633809de15be0277825e809de0e6202778556809de08da0277824e809de0f72027783598209a027f05fd009fc23b4027f01ab009fc009c027f) (ReplayFast.packedGroup 0 0x27782fe809de11da02778477809de121e0277855a809de154a0277864a809de1902))))
def a10 : List (Nat × Nat) := [(7,0x55408083c015c0ad04f02100c0030), (12,0x15501c00ae054021010007903881800bc03001700b003e00e), (19,0xcba17007f03e01c0071037018006002f), (37,0x17007f03e01e00ad054828012208404001c406002f), (116,0x7e838015c0ad054824410808003f81e40e206e03000c005c01f), (157,0x5c01fc0fc07002000fc0710370180090030), (158,0x5c015a0a904c024010808003881b80a0030), (159,0x5540b803f81f00e005702b415009f04202000e206e03000c005e010), (273,0xba011107002000fe06e030017806002f014807c032011), (294,0x2020e006682c015c0a904882100c001f), (315,0x55409703f81c00ae056827c122084037018006002f)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb7b0017c002c005f019d0017c00bc01c30263009e400be03aa002f800d800be00ca002f8007800be0006002f84c2800be00a6002f84a1800be19d6002f80cb800be16f6002f8476800be0016002f80ce800be0fc2002f80178038601a600e1806d8038601be00e18070805560186015582368055608d201558232805560b7e01558407805560d92015581fb805560d26015582a98055608c6015580d1805560d76015580ca8055616ee015586ec80556183e015580d982aca018709430061c261401870a450061c17f4018704770061c11cc0187000b0061c2bac01870e8d0061c2f0401870d390061c27d401870a490061c068c0187003f0061c324401870c1f0061c394c04dd002f84a1800be032e002f84c2800be148a002f80d0800be0b7a002f80ea800be0016002f80ce800be0a7e002f829e800be038e002f80e4800be04ee002f8236800be08d2002f8232800be0b7e002f8407800be07ee002f8061800be0276002f815c800be13ea002f8034800be0346002f84ce800be1536002f8349800be07be002f80178055600c601558303805560dfa01558540805560336015580df8055612ce01558204805560b720155861e805560e22015583d9805560936015580ab8055602aa02e5856a80b96152e02e582dd80b960cca04888034c27d400d304690034c119400d309430034c23b400d30c1f0034c05f400d306b30034c1a0c00d305b90034c25ec00d3055d0034c018c00d300690172c154c05cb08310172c065409e102b984a880ae612c602b9868380ae619ee0a36813bc17f404ef0471013bc338c04ef0475013bc0c3404ef0311013bc0c4c04ef04bd013bc1ee404ef0e1b024e4014e12ea005385bd8014e0bfa005384768014e02a6005380258014e11de005384878014e04ee0053855a8014e154a005384758014e023a0053806f8014e0572005386448014e15be0053851b8014e1902005380d98014e121a0053853e8014e08ae05ba8025c17f4009704770025c11cc0097046f0025c1b440097022f0025c1194009704690025c11b400970aeb0025c2f04009709f50025c026c009700a10025c0864009704ad0025c197c00970ce10025c055c0f65000380078000e03420003800d8000e00ca000385bd8000e11da000380ea8000e0016000380ce8000e0fc2000380258000e032e000386758000e1286000380018014e11e2005381318014e027a0053836f8014e0782005381e28014e093a005381fd8014e097a0053823a8014e15aa0053856b8014e15b2005382388014e1582005382368014e08d2005382328014e0d92005382318014e00a602e5854780b96022202e585c780b96070a02e5860f80b961bea02e5854d80b96071e02e581ef80b960eaa02e5854880b96013602e5841b8133200a706df0029c127400a704bd0029c11d400a704710029c11b400a704690029c119400a70ad70029c2b0400a70ad90029c2b5400a701a30029c376400a70c950029c303c00a701b30029c0e1400a7038f0029c21a400a70b8f0029c1c3400a7011d0029c014c17a1026382138098e11e2026384838098e1286026384768098e01a60263806f8098e04ea026380d18098e0012026384758098e0aa6026380d98098e032a026385e88098e035204c88001c250c00070ceb0001c2914000701a10001c07540007000b0001c098c000706df0001c0f040007030b0001c0f140007049d0001c0fec000700030172c12f405cb04750172c2b6405cb04710172c27d405cb046d0172c11a405cb04650172c0aa405cb01a30172c2a6c05cb0a8f0172c214405cb03df0172c00bc05cb0a970172c181c05cb06fd0172c066c05cb00af0172c30f405cb0b0f0172c067c0c5902a9836f80aa6093a02a9825e80aa608ea02a9823880aa608da02a9856c80aa6061602a9860780aa6183e02a981c780aa6070a02a9834180aa6150202a980468213a04c709430131c33ac04c701970131c149c04c701a10131c2dec04c701d50131c002c04c7019d0131c1f8404c7013f0131c034c04c700db0131c037c04c700e10131c098c0553046d0154c11a4055304650154c16fc0553080f0154c1b24055303f70154c1a4c0553069b0154c154c055304d50154c068c055301950154c359c05530bb10154c307c055301b306434098e03aa026385bd8098e19d60263809f8098e01be026384a18098e0bfa0263823b8098e08e6026382378098e08d6026380058098e15d60263805b8098e1d1e026380d18098e007e026386ec8098e14920263860f8098e04de0263813180aa6150204a6809fc009c027f0bb5009fc14fc027f046d009fc11a4027f05bf009fc39cc027f066d009fc1ac4027f00c3009fc1774027f059f009fc0e7c027f049d009fc131c027f09fb009fc12f40b85004b80078012e0036004b80328012e16f6004b82fe8012e08ee004b82398012e08de004b80ea8012e02a6004b809f8012e009602a9809280aa601be02a9813b80aa60da202a9811780aa6045602a9823280aa608d202a9823680aa608e202a9857580aa615e602a9857780aa608ea02a9855680aa614fa02a9847380aa6171e02a9804d80aa6095a02a986fa80862009701530025c2dec009700270025c11b4009704690025c1194009706d10025c243c00950153836f8054e044e0153824e8054e11de015384878054e097a0153855a8054e154a0c80809fc006c027f0065009fc149c027f000f009fc2dec027f05fd009fc11dc027f0473009fc11bc027f046b009fc119c027f01d5009fc002c027f013f00a9c035c02a7012500a9c037c02a700fb00a9c09dc02a706d100a9c08bc02a701f500a9c08ac02a7046500a9c0fdc02a700c100a9c11a402a70c5700a9c11b402a7047100a9c2bac02a70aef00a9c11d402a709f500a9c123c02a70aad00a9c29f402a70e8f00a9c239c02a70b8f00a9c292402a7009b00a9c12b402a7065300a9c086402a70c1f00a9c338402a7042900a9c1bfc02a701a300a9c054c055305ad0154c19bc055304890154c00a41511) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x1b0001c019400070b7b0001c07540007000b0001c0674000700030017c2614005f00530017c065c005f0ceb0017c250c005f002f0056c1b7c015b03c30056c0f14015b049d0056c12f4015b04750056c2b4c015b0ad70056c11c4015b0ac10056c11b4015b04690056c1194015b00ad00abc23c402af042700abc055402af01a300abc2a6c02af0a8f00abc0f7c02af011100abc19d402af05e900abc0eb402af05bb00abc27ec02af05f90511405560dbe0155824e80556097a0155856b8055615820155823a8055608e20155856c80556181e0155860f80556071e015583fc80556070a0155822b8055607e6015581f18055617360155808f805560eae0cb08056c1b7c015b049d0056c12f4015b04750056c11c4015b046d0056c11a4015b04650056c2b64015b0b570056c2b5c015b0ac10056c0f5c015b09850056c0f0c015b09430056c33ac015b01970056c073c015b01a10056c0754015b000b0056c0674015b09f30056c203c015b03f70056c0384015b01a30056c2a6c015b0a8f0056c0f7c015b07510056c0444015b00630056c1bf4015b0a970056c17a4015b0a810056c02b402ab05bb00aac0e1402ab065f024c403860dbe00e1824e80386097a00e1856b80386158200e1823a8038608e200e1856c80386181e00e1860f80386071e00e183fc80386070a00e1822b80386023a0a808017c006c005f01d50017c0194005f000f0017c000c005f09850017c014c005f0ceb0017c065c005f) (ReplayFast.packedGroup 0 0x7000f0001c06840007))))
def a11 : List (Nat × Nat) := [(1,0x55408083c015c0ad042018006002f), (37,0xfe07e03e41e00e0056827c12008403000c005e010), (52,0x18d0aa8101076035015c0ad054028013e08403f81b80a003801800bc022008), (97,0xcba55408804041fc0f9078038013e08403000c005e011), (112,0x1e00e0050027c10808003f81f40e006e03000bc052011), (159,0x17007f03e01c00a804001c40dc06002800c005e011), (169,0x78038015a09f04201c00c0010), (170,0x3c01c00a004f821010007f03e81c00dc06001800bc03200e), (305,0xaa817105682a40dc05001800bc032011), (315,0x32e85c01fc0fc07002a010007103701800a0030), (340,0xf007002b81500a004f82100fe079038018005e011), (348,0x2e00fc07003541000710370180090030)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x95100b3c395c02cf04bd00b3c2fb402cf0be300b3c1b0402cf0bff00b3c127402cf06cb00b3c064402cf012b00b3c13a402cf0ebd00b3c116402cf081300b3c00d402cf001500b3c0fec0f05001784838005e0bfa001780ea8005e0016001782388005e15e6001785778005e15e20017823a8005e155a0017825e8005e093a001782748005e0fbe001784098005e14fa001780ab8005e03ca001780528005e02ce001782728005e01de001786768005e002e01c9809380726113e01c982cc80726034a01c985978088202cf047100b3c11d402cf04bd00b3c127402cf04e900b3c1f7c02cf01e500b3c029402cf000b00b3c0fec02cf05fd00b3c2bcc02cf0a7d00b3c2bc402cf0aef00b3c2bac02cf090700b3c23b402cf0bc700b3c075402cf016700e4c068c0393099d00e4c062c0393021900e4c339c0393011300e4c045c0393074906604062e084e018b84838062e11da018b85e38062e142e018b86f98062e1b82070080b3c11c402cf047500b3c12f402cf049d00b3c13a402cf07df00b3c079402cf00a500b3c002c02cf03fb00b3c17f402cf0af300b3c29f402cf0af100b3c2bbc02cf0aeb00b3c241c02cf08ed00b3c2f1c02cf047700b3c11cc02cf046f00b3c11ac02cf046700b3c075402cf019d00b3c23ac02cf090300b3c086402cf0ce700b3c044c02cf011700b3c1d2402cf048900b3c133402cf0cc100b3c005402cf06ed00b3c2fd402cf013900b3c067c02cf09f900b3c062c0995015782fe8055e15e6015782388055e08ea0157853e8055e0e62015783dc8055e097a0157824e8055e15e2015785758055e084e015785b58055e120e015784768055e178e0157838c8055e17be0157856f8055e1472015786df8055e165e015782bf8055e034a015783d48055e185a0157833e8055e1d76015780d48055e01d6015782a38055e023a05508083c01d4020f01af0083c17f4020f04770083c11cc020f046f0083c09f4020f01f50083c1e84020f079f0083c0c4c020f030f0083c263c020f0a130083c32b4020f046d0083c262c020f00a50083c0fec020f04710083c2bac020f0b4f0083c2bcc020f04750083c3a94020f02530083c32d4020f03df0083c045c020f02470083c1544020f054f0083c03ac020f010305df4003e0006000f80d78003e0036000f84768003e03aa000f80058003e033a000f85d08003e1232000f84908003e001e010784838041e178e010785b58041e084e010781218041e020e015782368055e08d20157845e8055e08ca0157850e8055e01ee015785ef8055e0d9a015782b68055e141e015782b58055e1112015782168055e1472015784ab8055e0afe015785d98055e0216015783d88055e12de015783df8055e02ce01578221817aa020f02430083c068c020f09070083c23b4020f0bc70083c3344020f05fd0083c11dc020f04730083c11bc020f000b0083c0674020f04710083c2bac020f0aef0083c2bc4020f0af50083c11d4020f0a0f0083c2ab4020f04bd0083c1cc4020f049d0083c1ee4020f04e90083c1774020f08130083c3a24020f00650083c0794020f06d10083c1404020f0ca30083c1194020f0bab0083c02b4020f05430083c0364020f00fb0083c1b6c020f06d50083c12b4020f0dd30110402b6084e00ad85b5802b6120e00ad8476802b6178e00ad80e3802b6017200ad835e802b60cfa00ad856e8372a00cb04710032c11d400cb04bd0032c127400cb04e90032c204c00cb04130032c1cc400cb07b90032c241c00cb08ed0032c2f1c00cb05fd0032c2bac00cb056b0032c2bc400cb04270032c2dac00cb0cd10032c11dc00cb04730032c11bc00cb019d0032c287400cb0bdf0032c15b400cb042d0032c014c00cb04650032c0194015b00fb0056c1b54015b04870056c042c015b0dcb0056c12b4015b04e7033e4019615d6006584838019611da006585e38019617be0065857a80196084e0065823b8019600ca00ad83df802b6108600ad82c1802b6038e00ad8528802b60a8600ad80658341200cb0b6b0032c241c00cb08ed0032c2f1c00cb08490032c373400cb09f90032c121c00cb01c90032c02fc0a850053850e8014e08e2005384838014e0bfa005383668014e0d96005384448014e07be005382038014e19b2005382468014e032a08ba8007c2484001f09190007c074c001f00750007c06bc001f05fd0007c11dc001f04730007c11bc001f01d50007c0674001f027d0007c07d4001f07a10007c1e7c001f09e70007c0c3c001f098f0007c284c001f0cad0007c11b4001f04130007c11c4001f0aeb0007c2d3c001f0ca30007c3a94001f0bcb0007c1b2c001f09990007c0f7c001f08890007c1234001f00b50007c22bc001f07db0007c041c001f02fb0007c1b6c001f0249017a4000e0036000382fe8000e08ee000382398000e08de000380ea8000e0016000380328000e16f6000380078000e0342000380018014e0b6e005381b98014e06e2005382558014e06f2005382368014e0f72005382328014e08e2005385758014e15ea0053823a8014e097a0053824e8014e0bba005380178014e00a600ad8241802b613b600ad8746802b61c3600ad863a802b61bb200ad8069834ea00a705fd0029c16dc00a7046d0029c2bbc00a7002f0029c29ec00a701970029c11c400a704750029c2bd400a70af10029c2bcc00a70b4f0029c2bac00a704770029c11cc00a7046f0029c12ac00a704650029c002c00a7019d0029c014c015b013d0056c0494015b00d30056c34e4015b01a30056c3764015b0c0f0056c06cc015b0ce701ae4014e032e005382fe8014e0b6e005382368014e15ea005385758014e08ee005382398014e08de005382558014e033a005381758014e101e005383588014e0182005380698014e01b60053807d8014e0c6a005383498014e01de005380d18014e183e03528017c17f4005f05b70017c11b4005f0b4f0017c2bac005f04770017c11cc005f046f0017c12ac005f01ab0017c083c005f08e90017c243c1795) (ReplayFast.packedGroup 4 0x41e0bfa010785798041e08e20107823a8041e122a0107825e8041e093a010782748041e0fbe0107853e8041e130a010782ee8041e08fe010785788041e15de010785758041e084e010785b58041e12ea010784768041e178e0107823b8041e08e6010782378041e08d6010782338041e03aa010780058041e033a010783f08041e0be6010786568041e1592010787528041e15be010780db8041e0f82010781268041e1a0a010783018041e0546010780c88041e14a2010781f98041e0142010783948041e03260107808981e72002f0075000bc06bc002f05fd000bc11dc002f0473000bc11bc002f027d000bc07d4002f07a1000bc1e7c002f0313000bc0c44002f098f000bc284c002f0cad000bc11b4002f098b000bc0294002f0471000bc2bac002f0b4f000bc2bcc002f0af1000bc11d4002f0ea5000bc33cc002f0117065a4003e0036000f86688003e0006000f80d78003e11da000f80d58003e03aa000f80058003e001e001782938005e020e001784838005e178e001785b58005e084e0017800b8072608da01c9823480726117a01c982328072611b601c9838c807260d9a01c980b3807261d4a01c985ef80726147201c98365807261b7e01c982bf807260b7201c983d4807261a6e05ba80b3c1b3402cf098f00b3c109c02cf090700b3c23b402cf0bc700b3c17f402cf000b00b3c067402cf01bb00b3c2b6402cf094b00b3c254c02cf))
def a12 : List (Nat × Nat) := [(1,0x2aa04041e00ae05682100c0030), (7,0x2aa04041f00f005702b413c084038818005e010), (11,0x3f81f80e005702b415009e04202000e206001880bc032010), (23,0x38015c0ad04f818005c010), (41,0x1974ba00e005f02c015209e04882000fa074038818005e019), (50,0x32e83f01f00f007703801bc0be05802b415209e048821010007d038818005e019), (86,0xeac70307703781600ad054826012008403c81c40d2064), (131,0x1974aa810107c83801600ae05682a413c09104201b80c002f), (171,0x32e83f41c00b005682a413c09104202000fe079037018005e00e), (179,0x5d02aa03f81f00f007003541980b005682a413c091042018005e020), (197,0x6a02f81760b705802b4152084)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3781b9800de0f7200378238800de08ea0037825e800de093a00378519800de0016003783f0800de08ee00378239800de08de00378255800de08ca00378364800de09aa003781ef800de15ea00378577800de03560037846d800de03aa00378175800de006e00b580e7802d613b600b58203802d6019600b5805a805c60df20171806b805c601aa017182b4821b2006f001b001bc003c006f02eb001bc16dc006f046d001bc17f4006f0003001bc06bc006f020f001bc284c006f0b4f001bc2bac006f0ea5001bc2f2c006f0999001bc00bc006f0299001bc2674006f088b001bc2b7c006f036f001bc2bc4006f0371001bc0dcc006f07b9001bc11c4006f0475001bc12f4006f049d001bc28cc006f05dd001bc1f84006f0477001bc11cc006f046f001bc12ac006f0465001bc1b24006f04d5001bc2bbc006f0c6d001bc2f7c006f0ca3001bc2bd4006f01ab001bc236c006f01d5001bc002c006f0375001bc0044006f09e5001bc3a24006f01d3001bc0274006f035d001bc00dc02e300a301a9400de07ee003781ef800de085200378684800de025a003782a5800de006e0171801a805c610da0171829c805c6005207428096c28b4025b019b0096c0054025b07910096c05c4025b016f0096c1164025b04f90096c1844025b05a90096c04b40a1901d380058074e07ee01d383f08074e0d9201d3826a8074e07be01d382388074e08ea01d386518074e0bfa01d385778074e15e601d3865a8074e048e01d3801b8074e006a01d38014821b2002304130008c032c002308af0008c04340df1000f80018003e035e000f800d8003e0bfa000f80058003e033a000f800780046148a001180a98004600ea0011808380046117a001180fa8004608da001180538004615d6001185778004613ea0011855680046002201d384c28074e027201d380e48074e030a021a80e4c241c039308ed00e4c2f1c039306bd00e4c2b7c039307ad00e4c1c7c0393044906ea404e6084e01398483804e611da013985e3804e60c0601398085804e60f620139856f804e60e3e0139822483752002305fd0008c054c002301070008c22f40023046d0008c2bac002309f50008c11c4002304750008c06bc002300750008c07d4002300a70008c109c002309070008c291400230cd10008c07540023019d0008c004402730527009cc08bc0273022b009cc042402730b2f009cc069402730113009cc13940273021b009cc028402730d65009cc060402730547009cc06a41859011384838044e165e011384768044e178e0113845b83732020f01af0083c23b4020f0bc90083c243c020f0aa50083c3254020f0adf0083c11b4020f07a10083c241c020f0bc70083c109c020f08eb0083c2e7c020f090d03df4004602a60011852280046035e001182fe8004611da001185d0800461232001184898004600220107845e8041e03ea010782368041e120e010785e38041e084e010785758041e14ae010780538041e0212010784fd8041e1766010786e58041e117e010784b78041e088607b08053c109c014f09070053c23b4014f0ac50053c2b7409ed001180d78004617920011848780046048600118552800460f420011856f811b2001f001b0007c3344001f00030007c06bc001f01d50007c002c001f000f0008c1b7c002302bf0008c089c0023049d0008c34c40023098f0008c284c00230cad0008c12f400230ad30008c2b5400230ad90008c21ec00230bcb0008c3a94002307e90008c2674002309990008c09ac002308890008c0eb40023002b0008c073c002309150008c28d4002303c50008c101c002300b50008c0294002307770008c2fcc002300110053c2684014f09a30053c23e4014f00a70083c1334020f094d0083c138c020f09d70587400ae0dbe002b824e800ae097a002b8569800ae15b2002b85e5800ae1332002b815f800ae133a002b8444800ae075a002b8005800ae04d6002b81ef800ae15aa002b8656800ae131e002b8698800ae186e002b8668800ae03aa002b81e0800ae0056010782938041e078a010785af8041e014a010781c28041e17e6010786df8041e006e0107801a8041e022e010781858041e10da010782a88041e00520107807682c3a005706df0015c1274005704bd0015c2b4c00570ad90015c2f2c005709990015c0afc0057099d0015c2224005703ad0015c11d4005704710015c11b4005704690015c11940057026b0015c0f7c0057087b0015c1fa400570cad0015c263c00570d310015c07540057019d0015c248400570e890015c101c005700b50015c1f6c005705bb0015c0924005703850015c027c005706b90015c19c4005707d905874003e0036000f86688003e0006000f80d78003e0bfa000f84768003e0356000f80ea8003e0016000f8007800ae12ea002b84c2800ae122a002b800b800ae178e002b8213800ae0056010782368041e08d20107845e8041e08ca0107846d8041e1592010783668041e049a0107851b8041e12ae010786408041e18be010786448041e17fe010786338041e1cae010780168041e022e0cf28015c25d4005708ed0015c2f1c005709150015c2614005705fd0015c11dc005704730015c11bc0057046b0015c119c005701d50015c002c0057019d0015c11c400570aeb0015c2bcc00570aef0015c2bc400570af50015c11d4005704bd0015c1274005704e90015c1774005707df0015c11fc005701070015c0794005700a50015c33cc005701170015c04940057002d0015c068c005706ed0015c23ac00570bab0015c150c005701c70015c1af400570a530015c217c0057052d0015c00ac0f79002d8052800b614fa002d8556800b60016002d8508800b60a92002d8527800b6002a002d82f0800b6005a04cc8015c0794005704270015c2dac005705fd0015c11dc005704730015c11bc0057046b0015c119c005708ed0015c002c0057019d0015c007c005706ed0015c2f7400570bf50015c08640057019f0015c00ac022704890089c1e5c022701390089c05a40a41) (ReplayFast.packedGroup 3 0x1ab0007c002c001f07e10007c003c006b05b7001ac12ac006b002f001ac083c006b046d001ac1194006b08db001ac0a64006b0a13001ac2bac006b0b4f001ac2bbc006b06c9001ac328c006b0bcb001ac3a94006b0c6d001ac1354006b099d001ac2664006b03df001ac222c006b036f001ac23dc006b0037001ac069c006b0cd9001ac221c006b0709001ac04dc006b0849001ac0204006b018f001ac1224006b0353001ac159c006b0025001ac1f94006b00350393400de001e0037800d800de0006003780d7800de041e00378509800de0bfa003782db800de08da003785a7800de15d600378752800de1796003784cc800de005e0037814c800de133a00378445800de06de00378578800de06e2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x358483800d611da003585e3800d614aa003582d7800d615b200358053800d616d60035839d800d607b2003585d0800d6123200358507800d61c4200358084800d61ba600358597800d61b96003581c2800d6034a00358249800d60f2a0035804f800d601e20b1c8007c000c001f01af0007c006c001f05fd0007c11dc001f04730007c11bc001f) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x35836f800d6057e00358698800d6032e0035824e800d6097a0035823a800d608e200358236800d608d200358232800d60e26003581e0800d6035e00358039800d60616) (ReplayFast.packedGroup 0 0xd600ee))))))
def a13 : List (Nat × Nat) := [(7,0x2aa04041e00ae05682100c0010), (8,0x8003e81e40e206e028013405201d), (21,0xaa810107c03c01c00b0056827813809104701c00c002f), (22,0x1abcaa811e07001fc0c0054017808003e004), (26,0x2020ff07c03c01c00ae056827813008403000c405e011), (83,0x3c01c00d105802b4152090), (131,0x35802b815a09f04882100e2031), (137,0x1fa0de068032416e0b005682a411c084), (150,0x15501fc0f807803901a00c905f02e016e0b205702a012208400f806402e004), (156,0x6b032e83f01f20f006f034016e0b005682a411c084), (228,0x35819741f20de06402c015a0a904c024011c084)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe830075c1e0401d705dd0075c135c01d703db0075c1fd401d703e10075c246c01d701d50075c030401d700eb0078c03bc01e30b210078c029401e30d0f0078c1cf401e30da90078c150401e301250078c037c01e30d630078c270c18d500ef8202803be019a00ef845682c8a01d705b50075c11d401d707e10075c258c01d70d1f0075c2f6c01d70bff0075c293401d700db0075c037401d700df0075c322c01d700a504424003e1426000f84968003e1236000f866a8003e12e6000f84988003e1256000f80ea8003e001e00eb84ab803ae036e00eb801a803ae016a00eb826b803ae151200eb864c803ae1bc600eb807d803ae052a00eb825d80a4a016b04e9005ac1774016b0733005ac3a0c016b047f005ac0a2400ff093f0311400d607ee0035848d800d619aa003584b9800d61256003580ea800d6003600358544800d6193200358470800d6016200358003800d6018a0035806d800d601f6003582ab800d607e2055a800dc135c0037060d073c4003e15f6000f85758003e0122000f82378003e09ae000f83668003e08d6000f82ee8003e1d0604a88002c263c000b0aad0002c25a4000b09950002c25b4000b02890002c0acc000b02b50002c1d3c04f1000380ea8000e0016000380ce8000e0036000382fe8000e0006000580d780016001e000580cb8001619d60005801a800160b6e000581b88001608da0005803f8001615d6000585778001605d60005853d8001616d60005805380016000a00b580e7802d6130a00b5848a802d613b600b58039802d613ea00b5809c802d6039200b580c28086a00e705fd0039c16dc00e7046d0039c2bcc00e704710039c11d400e70d010039c12f400e7049d0039c13a400e707df0039c2bc400e703730039c1ee400e70a330039c109c00e709070039c2bbc00e70a7b0039c2d3c00e70aeb0039c11dc00e704730039c11bc00e704ab0039c119400e701970039c002c00e7019d0039c1f8400e705f30039c0a6400e707130039c01cc016b0b2f005ac0614016b0b27005ac1614016b0191005ac1c1c016b0459005ac0054016b00b50075c0d4c01d700a30075c1dec01d70117058c402d6034a00b58213802d611da00b58301802d60f7a00b5833e802d602d200b584e8802d6099200b582c4802d6032a05548039c16dc00e7046d0039c11c400e704750039c12f400e7049d0039c177400e704270039c17f400e70b4f0039c065c00e705f90039c2b7c00e70a230039c2d1400e7035d0039c384c04bd000580d780016032e000581b88001600fe0005817580016014e000582138001616d600058483800160bfa000582db8001608da000585a78001615d6000580ce80016000a007384fa801ce0212007385d9801ce006e00738293801ce02260073810d801ce0302007383d8801ce185a00738227801ce0892096e8002c0dd4000b05b70002c11b4000b04710002c11d4000b04bd0002c1274000b04e90002c0dc4000b007f0002c0bac000b09070002c17f4000b0b4f0002c11dc000b04730002c11bc000b04ab0002c1194000b0ceb0002c065c000b01af0002c0754000b019d0002c0a64000b07130002c328c000b00730002c149c000b07df0002c0014016b0b2f005ac0694016b0083005ac0d4c016b0795005ac028c016b00ef058e4020e084e008380af8020e0f7a008380b08020e0e02008380b4830b2000b05b70002c11b4000b05fd0002c0d9c000b0adf0002c001401070b750041c1b640107019502aa401ce06ea007382fe801ce0b6e00738236801ce15e2007381b8801ce06e6007383dc801ce08e20073823a801ce097a0073824e801ce1466007382ee801ce035e00738053801ce16d600738483801ce169e00738575801ce11da007380ea801ce17420073848c801ce124200738744801ce1c4600738507801ce015a00738209801ce175600738084801ce0a8600738085801ce1b960073807d801ce06a600738273819f2006b000f001ac065c006b0003001ac06bc006b001b001ac23b4006b01d5001ac002c006b019d001ac01dc006b0073001ac250c006b06df001ac0c2c006b049d001ac241c006b0bc7001ac029c006b04bd001ac21ec006b0ad9001ac1fa4006b00350041c073c010709850041c245401070a350041c0f14010700810041c27d401070083005ac02d401d70185010d402d616d600b58483802d611da00b585e3802d60d7a00b585f2802d60f5a00b5838f802d608920dd48041c109c01070b6b0041c241c010708ed0041c2f1c010706030041c042c010707b10041c2f940107071f0041c11241ba90081836f80206093a0081825e8020615ae008185608020608ea008182388020608da008182348020608ca0081856c8020614aa00818668802060016008180ce802060fc2008182f980206057e0081838980206014a008185f980206022e00818260802060e52008182dd80206070a008184818062a006b001b001ac003c006b0003001ac01dc006b06df001ac1274006b04bd001ac11d4006b0471001ac11b4006b0ad9001ac2b5c006b01af001ac065c006b0073001ac0c2c006b00a7001ac2dac006b0907001ac3344006b01d5001ac002c006b019d001ac0f04006b03fb001ac00d4010309f50040c042401030b2f0040c0694010300370040c149c010303c50040c044c01030ac10040c0e140103021b0040c1acc01030b8f0040c03bc010301c70040c1b840103011f0040c0fa40105003780d7800de120e003785d9800de13f6003784fa800de084e003785b5800de11da003785e3800de17420037848c800de184a003786e5800de12de0037845f800de088607b0801ac006c006b000f001ac000c006b0077001ac0f04006b06df001ac1274006b04bd001ac11d4006b0471001ac11b4006b0469001ac1194006b0943001ac3344006b0197001ac0754006b000b001ac0674006b02bf001ac1c4c006b0d31001ac00d4006f03c5001bc0294006f0bf3001bc045c006f0551001bc153c006f00ed001bc03ac006f0b0f001bc040c1961) (ReplayFast.packedGroup 3 0xf18496803c6123600f1866a803c6126200f180ea803c6033a00f183f0803c607ee00f18007803c608da00f18234803c608ca00f182e0803c60d9a00f186f1803c61d0600f182da803c607b600f182ee803c608ea00f183fa803c609ae00f1825e803c60f0200f182f6803c60f5600f18075803c60e7200f18242803c6014a00f184c5803c6145600f18066803c60b7600f18078804de1482013784ab804de1626013783d9804de020601378563804de0aba013782dc804de08520c528081c0474020700df0081c2994020708c50506403c6037600f184b1803c61a3e00f184ad83a1201d705b50075c11d401d704bd0075c17b401d7092b0075c24b401d709310075c25cc01d704690075c170401d7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1378495804de03aa01378677804de0122013784ab804de036e0137809b805861512016185788058615ea0161864c8058611ba0161803f80586024a016183c080586164201618052821fa026f0cd5009bc135c026f05dd009bc11fc026f0481009bc01fc026f00a5009bc3a0405ad00f18495803c612e600f18002803c612ee00f184bd803c61426) (ReplayFast.packedGroup 0 0x4de08e20137823a804de097a013782f6804de12360137866a804de12e6))))
def a14 : List (Nat × Nat) := [(1,0x15502020f005702b4108060), (2,0xaa80fc07c03201580a804f01c405e00f), (7,0x32e84041e00e4070832015809e04882100e203001780a403200e), (13,0x6b132e83f81f80f8078039010807101800bc05201f), (26,0xcba10107803901c2084038813006002f014807c03200e), (27,0x4041fe0d4068032415a0a904f8240108031), (57,0xaa80fe07e03e41c00b005702b415209e04202000fa071030014005c011), (63,0x1f40f20710370124060019), (64,0x2aa03c01c00b005682a413c09004202000fe07d038018005e00e), (65,0x7e839016e0b005682a414e084), (90,0x38183f01f00d006402b014009e04882380e206e01800a403c019), (117,0x31a15502020e106402b81580a804882380f2071037012007003001780a403e00e), (119,0x1a00a004882380fa07903880c005a029), (120,0xaa810107803901c20c805882b81580a804f024410807101800bc052019), (129,0x35784bc1f008003f81f40e206c02f00f8060029), (155,0xcba55408083c01c80e106402b015008403c81c406002f014007c03200e)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9730007c24ac001f00050007c02d4001d004d81fb80136125a004d849880136165a004d80ca801361426004d8285801360322004d848d8013619aa004d84b9801361256004d80ea80136131e004d80758013613f6004d85008013612a2004d855d801360e1e004d8520801361d4a004d8283801360326004d80e080136009a00f18241803c60bba00f1826b803c611c200f18236803c608d200f18232803c60b8200f18365803c607c200f180c0803c6199600f18052803c6131600f182e1803c6020603ba8026c0fdc009b00c10026c03c4009b046d0026c11a4009b04650026c1704009b06cb0026c0f84009b03df0026c100c009b055b0026c01340b3500f1866a803c6003600f18577803c615ea00f18266803c6008608c28075c263c01d703f70075c284c01d7092d0075c246c01d70cd50075c25cc01d709310075c24ac01d701d50075c02d401d7000f0075c11b401d704690075c170401d70de30075c3a0c01d705b50075c03ac01e304750078c0e9c01e303a90078c029401e3098b00814008612360021866a8008612e6002184958008603aa002180788008613f6002185008008612a200218010806fe1cd201bf8234806fe08da01bf80df8071e04e601c7846a8071e050601c781408071e050a01c7813d8071e08d601c782098071e080a01c781fd8071e19ee01c782378071e01f601c780868071e08e601c7871d8071e0cd601c7823b8071e0faa08a480dfc25ec037f091b00dfc25cc037f092b00dfc0754037f01bf00e3c0b7c038f031d00e3c0294038d01bf848d806fe03aa01bf8495806fe12e601bf871b806fe19de01bf84bd806fe142601bf866a806fe035601bf80e3806fe014a01bf80df80c7a038f0e3700e3c263c038f0cd500e3c32bc038f0e3b071c406fe019a01bf8202806fe082601bf84c7806fe08e201bf823a806fe097a01bf82f6806fe148201bf84bd806fe123601bf866a806fe12e601bf8498806fe125601bf80ea806fe090201bf8184806fe0bba01bf8695806fe149a01bf85a8806fe12be01bf807d806fe021a01bf8404806fe1b2601bf8351806fe098601bf8726806fe1c9601bf812c806fe016601bf82d5820a2035702e300d5c0b64035702e100d5c029403570cf700d5c04941105002184a8800861402002184fd80086142600218496800861236002184b9800861262002184958008603aa002181fb80086004201ab8366806ae08ca01ab8234806ae08da01ab8238806ae08ea01ab80c7806ae090601ab8166806ae052601ab8695806ae080a01ab8066806ae01ba01ab8395806ae0d4e08c480c7c1b34031f046500c7c11a4031f046d00c7c11c4031f047500c7c2544031f09fb00c7c284c031f0cd500c7c0304031f017100c7c0f84031f0e8300c7c03bc031f05dd00c7c34ac031f078100c7c0b44031f02bd00c7c0494031f00dd00c7c2934031f095f00c7c033c031f06e900c7c358c031f004300c7c0184031f08810287405c60d9a0171814a805c6052e01718145805c6095201718065805c616560171867b805c608d601718076805c6109a01718086805c608de0171828f805c601660b388010c0fdc004309810010c25ec00430a130010c24b400430b1b0010c246c00430cd50010c25cc004309310010c24ac004301d50010c263c004301710010c11b4004304690010c170400430e830010c0084031f018100c7c0294031f098b00c7c063c035703bb00d5c2d4403570a3100d5c037c18d5018f82348063e0b82018f80668063e0206018f856a8063e15c2018f806f831aa020700cd0081c12f4020707810081c040c031f0d0d00c7c2e1c031f0b6500c7c270c031f0051026c406060e72018181ea80606077a0181830480606080a0181867b806060e560181806e8060601760181835382ef2004303e10010c11b40043098f0010c0fdc004300c10010c03bc0043017f0010c0efc004305c30010c02940043098b0010c217400430d990010c16e40043073d0010c3784004305410010c0fbc004303fd0010c0364004300db0010c037c004300fb0010c155c004305bb0010c36c40043002102ad405fe0182017f81f0805fe08da017f847d805fe1bca017f8067805fe0dd2017f81f7805fe07fa017f8309805fe034a017f8341805fe0fe6017f82dd805fe039a0cde80b8c263c02e303f700b8c24ac02e3097300b8c15ac02e30a4100b8c25ec02e3092d00b8c246c02e30cd500b8c24c402e301d500b8c38dc02e3001b00b8c00d402e30ac700b8c11dc02e30af100b8c326402e308e100b8c237402e308df00b8c2e8c02e30af500b8c11cc02e300db00b8c037402e300fb00b8c030402e3047b00b8c11bc02e3046b00b8c05a402e305c100b8c12a402e304ad00b8c05fc02e306cb00b8c029402e3009900b8c196402e3033f00b8c1a5c02e309fd00b8c20a402e301bf00b8c10cc02e3050700b8c056c17c101698238805a608ea016984c7805a60fc201698685805a6014a08848078c246c01e30cd50078c25cc01e3092b0078c075401e300f100b4c2bf402d3046f00b4c11ac02d300b500b4c39a402d308d500b4c11a402d301610236402d615a600b5825e802d60bda00b58501802d6038a00b58495802d612e600b58002802d6142600b58496802d6123600b58498802d603aa00b583f0802d6016a016980b0805a602d201718236805c609060171839c805c608d2017181ed805c60bba017183c0805c6014a017184c5805c60b82017183fa805c609ae0171862e83a12016b06cd005ac02d402e3046500b8c135c02e3046900b8c2b7c08d9016981fb805a614260169848d805a612e601698495805a603aa016980b0805a608da01698234805a601d6016986f18170202c30b4f00b0c358402c304d700b0c049402c30e0502ee403c6125600f184b9803c6000a00f18078805861cd2016182348058608da0161809b80586090601618140805860bba0161826b82382026f092b009bc25cc026f0005009bc246c026f0cd5009bc04dc02c3028300b0c01fc04f1) (ReplayFast.packedGroup 3 0xcd5005ac04a4016b010d005ac38141a55004d848d8013619aa004d84b9801361256004d8026802d6050600b58140802d600fe02788026c24ac009b09730026c0014009b05bf0026c11a4009b046d0026c284c009b091b0026c3354009b01d50026c0584009b00910026c3a94009b01370026c0c6c009b031d0026c0c14009b02550026c2384009b00a50026c25b4009b09610026c2594009b003906c54003e125a000f84988003e165a000f80ca8003e1236000f866a8003e12e6000f84958003e03aa000f81fb8003e009a000f83668003e08ca000f82348003e08da000f8007802d613f600b580c7802d6059e00b58166802d6057600b58149802d6080a00b5847d839b2001f091b0007c3354001f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x39818e800e6060e0039812a800e611c200398202800e6162e00398052800e616a2003984af800e600720d8a8078c246c01e305bf0078c11a401e3046d0078c33bc01e309730078c24ac01e301d50078c002c01e301ab0078c03ac01e3047f0078c279c01e302570078c029401e300390078c39741bf100eb8209803ae080a00eb80668130a016b) (ReplayFast.packedGroup 1 0x3982df800e608d200398236800e612360039866a800e612e600398495800e603aa00398005800e6131e0039805a800e601e20039816f800e60636))))
def a15 : List (Nat × Nat) := [(7,0x2aa04041e00e105802b81580a804f024410807101800bc052019), (16,0x2aa04041e00e105882b81580a804f024410807101800bc032010), (28,0x55408083c01c20d406602b015009c04201c40c005c01800bc05001f), (38,0x2aa04041e00e106402c01580a804f024410807101800bc050019), (90,0x19742fa0fe07e03e01e008404000c005e01f), (117,0x5f010007d03c81c40b802d), (176,0x32e83f81f80f8072821010007103700c005e01f), (180,0x3b51974aa812e09604a01fc0f8037019009a03001780b405201f), (184,0x3f81f80cc056027810808003c81c40dc06801c00c005801e), (191,0x65c06802b81500a0048823810007903881b809a03801800bc05a029), (192,0x3f81f80f806803301580a0048823810007e03c01c40dc03801800bc05a029), (199,0x2aa03f81f80f807803401920ac050027812208404001e40e203801800bc05201e)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5dd0026c135c009b04770026c11cc009b004d0078c378c01e300f10081c394c020700f30081c11b4020705bb0081c16e4020703fd0081c2c5402070b910081c218c020708c5054b403ce0bba00f3826b803ce1a5600f38577803ce01be0d0c8078c0ea401e3096b00c0401360906004d866a801360b82004d819a8013606a2004d8234801360082004d80508013608da004d871e801360aba004d806f834aa001f03f70007c24b4001f0cd50007c0304001f000f0026c378c009b0e830026c03bc009b05dd0026c135c009b04770026c11cc009b004d0078c394c01e300c50078c11b401e305bb0078c2e440b7100c581f080316182e00c5857783432009b06590026c0eac009b038d0026c0e64009b05ed0026c27ec009b0b150026c12f40b85000f80608003e0b82000f82348003e08da000f80078013600ae004d873d80136009a0336802bc026c00af00a101984013608d2004d8236801361cf6004d874e801360b92004d8239801361b0204768007c1704001f04690007c11b4001f04710007c11d4001f04bd0007c3354001f04810007c0ce4001f033f0007c34ac001f07810007c0104001f00950007c036c001f00df0007c38f4001f05a106ef4001e0006000780078001e000e004d80268015e051e00578036809fa009b01af0026c185c009b04770026c11cc009b046f0026c11ac009b06df0026c284c009b091b0026c25cc009b092b0026c0754009b000b0026c0674009b00390026c01b4009b03170026c27cc009b05bf0026c18fc009b04a70026c0294009b04690026c11b4009b04710026c2bac009b0b4f0026c2bbc009b0af30026c2bc4009b04750026c3a94009b081b06f5400e6131e0039830b800e608ee00398239800e608de00398235800e614260039866a800e6033a003981a5800e618aa003982e0800e60952003981a6800e6069e00398234800e6014a003984c5800e608da00398441800e6169e0039808b800e61d4a0039840d832d2000f06170003c11dc000f04730003c11bc000f046b0003c24b4000f00030003c2c6c000f091b0003c25cc000f09310003c24ac000f01d50003c002c000f019d0003c001c007306cd001cc0a3c007309ef001cc0b2c007302c9001cc09fc00730465001cc1bd40073089b001cc11a4007302b1001cc2a540073046d001cc280400730951001cc2d440073056b001cc290400730aad001cc3a6c007301b3001cc026c007300a1001cc0aac007302a5001cc24040073093d001cc3914007309fd001cc24a400730829001cc10cc00730177001cc2f840073015b02834001e12360007866a8001e12e6000784958001e03aa00078003800e605ba0039818b800e60b7e0039874c800e608da04688003c246c000f0cd50003c25cc000f092b0003c0754000f00210003c11b4000f04690003c1704000f0007001cc120c00730737001cc0f34007303cf001cc1e2c0073078d001cc02940073098b001cc2b5400730d0d001cc047400730a93001cc299400730551001cc2c3c007300f305de4001e03aa000784958001e12e60007848d8001e0042000782368001e08d2000782e08001e07c2000781fb8001e131e0007866a8001e000e003984fd800e60072004d83208013607a2004d81db80136014a004d84c58013616a2004d86cc801361a1a004d85de80136023a004d862c8013616da004d85c7801360aa2004d80e880136039a0c72801cc07540073092b001cc25cc0073091b001cc001c00730951001cc290400730a01001cc27ec00730021001cc11b400730469001cc170400730465001cc0fdc00730a13001cc24b400730cd5001cc24c40073019d001cc104c00730405001cc00e4009b0b2d0026c3a94009b0abb0026c0654009b081b0026c1b2c009b05070026c0f7c009b08990026c0704009b05330026c0ee4009b01150026c0294009b098b0441400e612a200398520800e61256003984b9800e61402003982b5800e613f6003983f0800e603aa0039848d800e6004200398236800e608d200398232800e60d9200398231800e60b82003984c7800e616360039866a800e61262003984bd800e612ee00398026800e60072005784c58015e11060057808c8015e023a0057808f8015e15660057835a8015e0aba005782148015e142e005787228015e18a60828801cc335400730657001cc0ee400730959001c4013612a2004d8520801361402004d823680136125a004d804f801360132004d82dc801360b76004d87228013613fa004d8414801360866004d80bb8013617c2004d80ad8141a007303e1001cc343400730d99001cc01ac007306a705de40086131e0021830b8008615de002185d1800861c6e0021823d800860cae002180528008616ca0021862680086170e002185e18008600ae04cc8003c0fdc000f098f0003c3354000f00210003c11b4000f04690003c1704000f00390003c0f44000f03a30003c0294000f096d0003c001c009b00c503b8400e608d2003982e0800e607c2003981fb800e6131e0039866a800e6113600398202800e6074a003982da800e6014a003984c5800e608ea00398441800e61b320039825e800e610660039808d800e6023a003982fa800e6157a0c6a8010c0fdc004306170010c11dc00430cd50010c11c400430ba30010c121c004304750010c11ec004300b10010c03140043078b0010c1904004306970010c049c1c09000f85098003e1236000f84b98003e1256000f80018003e03aa000f80058003e033a000f800780086035e0021803a8008600e2002182d8800860b66002181718008604e60021816f8008605c20021823580086014a002182378008615fa0021857d800861ae6002187528206a001f0a130007c24b4001f091b0007c3354001f09730007c24c4001f092b0007c000c001f01d50007c002c001f00210007c003c0073004d001cc27ec00730a01001cc254400730abb001cc3a9400730a41001cc141c007301c1001cc00e401e302730078c0a0c01e302810078c09ec01e300eb0078c043419ed) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4d8585801361836004d866a80136009a00f1807880466022a0119804d80466014202f2808ac11a4022b046d008ac11c4022b0475008ac3354022b0103008ac11bc022b04a3008ac3a74022b04ad008ac189c022b047f008ac075c022b05dd008ac34ac022b0781008ac2bcc022b012506a24040e15fa0e3a8078c16fc01e304690078c11b401e304710078c11d401e30cd50078c120401e3031f0078c0c6401e302f90078c0c0401e30d2b0078c033401e304050078c189c01e300950078c037401e300df0078c2af41695004d82df8013608d2004d8236801360b62004d81718013605c2004d81698013605aa004d82358013611b20b608007c24b4001f0cd50007c0fdc001f000f0026c120c009b) (ReplayFast.packedGroup 2 0x9b06170026c11dc009b04730026c1704009b034d0026c0d3c009b0057074e4003e001e004d803a8013600e2004d85e48013605c6004d816f8013605c2004d81698013605aa004d851d80b62001f0b0b0007c306c001f092d0007c003c009b004d0078c0b7c01e3031b0078c0c7401e30a2b017f401360b7e))))
def a16 : List (Nat × Nat) := [(3,0x2aa04041e00e105702a013c091042018005e010), (7,0xaa80fe07e03e01e00e105d02d81580a8050027c12208e04001c405e019), (16,0x65d2aa03f81f80f8078021010007001800bc05201f), (28,0x3f81f80f807802c015809e048821010007001780b003e019), (38,0x1fc0fc07803841bc0d005d02d815808003c81c005e02c), (43,0x2e816c0ac03f80fc05e02c), (98,0x6b032e955010007103701a007c03801800bc05a029), (121,0x76a32e95501f80f807802000dc03e01800bc05a029), (129,0x65f2aa03c010006e01f00c005e02d), (138,0x2fc95501fc0fc07c03c01c20de06802e816c08003f81e40e203e01800bc05a019)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb38368802ce08ca00b38234802ce08da00b3848d802ce19aa00b384b9802ce126200b38495802ce03aa00b38059803ce035e00f38038803ce040e00f380ee803ce041600f38254803ce041200f38677803ce014a00f38235803ce082600f38441803ce08de00f38093803ce1aea00f38239803ce097600f380ec803ce08ee00f3855c803ce12fa00f386e4803ce0d1600f38475803ce09ca00f3848180802016706d10059c1194016704690059c11b40167091b0059c3354016709730059c24ac016701d50059c03c4016700b30079c120c01e70c710079c07a401e705dd0079c135c11c100b38368802ce08ca00b38234802ce08da00b38238802ce08ea00b3825e802ce016600f380798046e08fe011b80f58046e0bba011b83c08046e1a56011b84c78046e19de011b80528046e09ae011b80928046e15e2011b857a821fa01e700b30079c0fec01e705ff0079c118c01e70cd50079c01fc01e700f3008dc029402370651008dc193402370467008dc27ec0237046b008dc078c0237046f008dc2e7402370473008dc0374023700fb008dc043402370477008dc3694114900f38368803ce08ca00f38234803ce08da00f3866a803ce020600f38237803ce08d600f38233803ce0ca200f380b0803ce19de00f38740803ce110600f380928331a016703fb0059c1b44016704650059c11a40167046d0059c11c4016704750059c3354016704810059c07b4016702390059c177401670d2b0059c263c01670cef0059c02d4016704130059c01fc016704d70059c039c016700fb0059c03ac01670af50059c2a24016709a50059c02cc01e7094d0079c2edc01e705d50079c102c08a1009183688024608ca009182348024608da009184b180246023600918048803ce12ba01e28078c1b4401e304650078c11a401e3046d0078c081c01e301dd0078c082c01e304a90078c082401e30cef0078c029401e3046b0078c220c01e3046f0078c049401e30b010661401061426004180628010616160041850980106018a004180dd80106125a004184fb8010612120041838180106163e004182378010608d600418412801060a160041852880106026a004180ce801061c6a00418020803c600e200f182e0803c6095200f18234803c60d9a00f18365803c6103600f18236803c615be00f1826b803c60bba00f1823f803c6090600f18240803c6082600f186dd803c6014a00f185fb82c92018b092d0062c2094018b09090062c142c018b0a510062c108c018b01350062c04ac018b07030062c27dc018b0a410062c2d0c018b04390062c10ec018b05290062c25bc018b04530062c10cc018b04350062c145c125d0041850980106125a004184fb8010612120041838180106163e004182378010608d60041802080316190200c5825e803160bda00c583d5803160a1600c58528803160b0200c5841280316026a00c5809580316032200c580ca8031619aa00c5821880316129600c584aa803161c6a00c5849780316038600c58062803c6090600f1839c803c6090a00f182ee803c6145600f1826b803c615d600f185ff803c608da00f182dd803c608b200f18234803c617c200f18232803c60b7200f18366803c60d9600f1802281d9a018b04310062c3354018b019d0062c0fec018b006d0062c031401e3046d0078c11a401e304650078c1b3401e3081b0078c029401e30bef0078c2f840fdd00c5866a803161cb200c5864e80316012200c580d980316013600c5807d80316144200c5815780316097602a68036c320400db04bd0036c17b400db06590036c33ec00db04130036c01fc00db010d0036c0e7400db08af01344010612120041866a801060b82004182548010608d2004183668010608da004180b08010601220b428003c246c000f09730003c24c4000f092b0003c000c000f01d50003c002c000f00070020c1494008306d10020c1194008304690020c11b4008300410036c185c00db02050036c07dc00db0aeb0036c01b4018b01190062c079c018b01b300b1401060da2004182328010608d20041829280106008200c580f78031603fa00c582538031603f600c580388031608d600c585158031608de00c580f98031615fa00c5857d80316120200c586078043a008306d10020c1194008304690020c11b4008304710020c11d4008305250020c3354008300750020c031400830c1b0020c2c2c00830c0f0020c307c008301630020c1394008301b30020c010401e30e3d0078c157401e308c90078c037c01e30c990078c2f6401e30cbd00eb4031600ea00c583688031608ca00c582348031608da00c5866a80316018a00f18241803c6040e00f180f4803c6046e00f18052803ca018b00750062c0fdc018b06d10062c1194018b04690062c11b4018b0cd50062c0304018b00f10062c378c018b011b0062c07e4018b09010062c393c018b0e3f0062c3a040189011b83688046e08ca011b82348046e08da011b84a88046e012201e08078c01d401e306d10078c119401e304690078c11b401e30cd50078c077401e3020b0078c082401e301610078c33bc01e300a50078c006c01e308830078c049419310007848d8001e12e6000784988001e1256000780018001e03aa000780058001e125a000785098001e000e00f1860d803c6161600f18610803c6181e00f18007803c6023600f180788047e00da011f802680d2a02370617008dc11dc02370473008dc246c0237092b008dc075402370317008dc27cc023705bf008dc0c5402370e53074e403c60c2e00f1823b803c608e600f1866a803c601e2011b82418046e0696011b81e78046e0712011b81c98046e0f16011b81f08046e1ca6011b858a8046e15aa011b855682b9201e306170078c11dc01e304730078c013401e300f1008dc394c02370119008dc11b4023705bb008dc329c023705b9008dc1a0c0237008d0427404660c2e0119874d8046615de0aac8078c0f8401e30cd50078c120401e303d10078c0e2c01e303950078c1e2c01e3089b0078c2c54152d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xdff05b04013e09ca004f85858013e1836004f82ff8013e08c6004f841a8013e0f56004f866a8013e01e6004f802780456046e01158242804561456021c8027c1394009f06d10027c1194009f04690027c17fc009f04630027c3354009f004f008ac0284022b0103008ac0454023704a3008dc24d402370945008dc28ac02370643008dc25740449004f83688013e08ca004f82348013e08da004f866a8013e0902004f811c8013e043e004f82ee8013e1a56004f82098013e00fe004f80668013e080a004f80278046e09ae011b806e8046e021a011b85448046e14da050e8079c1b4401e704650079c11a401e7046d0079c081c01e7020b0079c12a401e702090079c080401e7046b0079c236416c1) (ReplayFast.packedGroup 2 0x8309070020c246c00830cd50020c25cc008309310020c24ac008301d50020c0104016706d10059c1194016704690059c11b4016700b30079c2c2c01e70c0f0079c307c01e704e50079c0fcc01e7004f0079c01c401e702070079c082c01e704a90079c082401e702010079c11ac01e7))))
def a17 : List (Nat × Nat) := [(3,0xaa8101078038415c0a8042018005e010), (32,0x2aa04041e00e105702b015208403880bc032010), (39,0xaa80fe07e03e01e00e105d02d81580a004f824010007101800bc032010), (54,0xfe07e033019009c04001f80f207103700c005a019), (72,0x3f81f80f8078035413c09004000c005e010), (98,0x1fc0fc07803841a80ae054828012208e), (120,0x1fc0fc07c02b013c09004202000e206e01800bc058010), (140,0x1974aa80fe07e03c010007001f00c005e02d)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xaf8082802be04e200af8512802be12fa00af83ba802be0db600af80d9802be013200af81c5802be072a00af849e802be085200af8475802be0a4a00af8469802be0a9600af80cf802be10fa00af85f0802be161e00af82e9802be015e011580cc814e2016700630059c185c016704770059c11cc0167046f0059c11ac016704670059c250c016701970059c3a6c01670aeb0059c2e8c016701b30059c11ec016706410059c1cdc016706570059c02940167009b0059c0284016706cd0059c0aac016702a50059c1194016709010059c24f4016708eb0059c1494016700b3008ac1a7c022b0d910324402ce085200b38480802ce012600b38219802ce02a200b3830c802ce0f8600b38606802ce084200b38226815ca012707b30049c2f8401270c510049c053c0127015f03804018e0c2e0063823b8018e08e6006382378018e08d60063836f8018e19aa006380ce8018e0b82006381478018e069e006382548018e08d20063801e8018e014a00638697811b2008309430020c246c00830cd50020c25cc008309310020c24ac008301d50020c17cc008300770020c2504008300b30020c306c00830b0b0020c291400830c0f0020c307c008300e50020c1194008305c10020c010400c7046d0031c16ec00c7068f0031c16e400c703fd0031c025400c703e30031c0fcc00c70d510031c37dc00c70af70031c1de400c700630049c037c0127008d0049c024c022b0009008ac067c022b0e91008ac14f4022b06dd008ac154c022b0c3d008ac0324022b000d008ac066c022b063300424010612820041803b8010612860041866a8010608e20041823a80106097a004182f6801060f560041802080456090601158242804560bba011586ae804561a560115806680456080a0115826b804561bb20115806e8045601be0115855e8045615e2011580d982022008304710020c11d4008309410020c01dc008309430020c3354008301110020c0104022b047f008ac1774022b0d5d008ac34ac022b0781008ac135c022b0dd9008ac0494022b0af3008ac2bc4022b01b306b14044608e20111823a80446097a011182f680446128201118240804460cb2011182ee804461aba011186958044600fe0111826b804460012011180698044615ce0a888072c307c01cb0c0f0072c01dc01cb09430072c335401cb04690072c08f401cb046d0072c11dc01cb0c990072c11cc01cb00df0072c11bc01cb04a30072c12b401cb00950072c38440f9d00b384a0802ce00ee00b384a1802ce032e00b3848d802ce19aa00b384b9802ce126200b38495802ce03aa00b380ce802ce016600e5805c8039601ca011182368044608d201118232804460d9a01118389804461b46011180198044602220115806980456176a0115829e80456019a0115873080456090a011584c580456014a0115823e8045610fe0bf28072c02e401cb04830072c177401cb04d70072c11dc01cb04730072c11bc01cb046b0072c119c01cb09410072c01dc01cb09430072c065c01cb019d0072c005401cb0d5d0072c34ac01cb0aef0072c0b3c01cb02cd0072c002401cb06ed0072c034c01cb0a2b0072c2b9c01cb05530072c25f401cb02ad0072c0aec01cb01950072c003401cb01790072c132c01cb014f0244402e6128200b9803b802e6032e00b9866a802e6033a00b9805c8039608da00e582348039608ca00e586d18039601a600e585c0803961aae0e46805cc250401730077005cc250c01730cd5005cc0054017300b90072c010401cb047f0072c177401cb0d5d0072c34ac01cb04d70072c002401cb00d30072c0394022b0aef008ac2b9c022b0553008ac2a24022b000d008ac02c4022b00bf05c6402e6128200b98240802e605a200b982ee802e61aba00b98695802e600fe00b9826b802e6001200b98069802e615ce0a888059c01dc016709430059c246c01670cd50059c25cc0167092b0059c0754016705c10059c02cc01730469005cc0fec0173046d005cc0054017306cd005cc0a4401730295005cc0a5c017304a9005cc1ee40173007f005cc11ac01730289005cc11bc017309fb005cc280401730473005cc2c0401730b37005cc330c01730ab9005cc05c401730477005cc04940173010d005cc02e4022b04d7008ac2fac022b07d5008ac1dbc022b00fd008ac2ce4022b00ed02b1403ce08da00f382dd803ce1d8e00f3804a816e2016709730059c120c016705dd0059c135c0167092b0059c1704016702930059c11a4016708e102364010607f6004184a08010600ee004184a18010608260041803f801060b0e004183398010601a60041807d80106109a0041807e80106155e00418270801060012004183ea8010615ce0a88800fc2504003f0197000fc0674003f0465000fc16fc003f0713000fc0304003f03e103ad4005600ee0015866a8005602c2023a8003c246c000f0cd50003c25cc000f09310003c24ac000f00030003c0754000f000b0003c001c002b0041000ac1b7c002b0617000ac11dc002b0473000ac11bc002b046b000ac119c002b0015000fc1b44003f05ff000fc0814003f0655000fc08cc003f0231000fc08d4003f0465000fc118c003f0405000fc11a4003f0835000fc11b4003f07e9000fc2bac003f0b4f000fc2bbc003f0af3000fc2bc4003f0a41000fc301c003f001f0059c194401670c0f0059c307c01670e53074e4007e08e2001f823a8007e14de001f85568007e07f6001f82098007e014a001f86f58007e1c0a001f800f802ce022e00b38093802ce025200b382a6802ce10fa00b385db802ce0baa00b3807681592002b0617000ac1b7c002b019d000ac24b4002b0a13000ac27dc002b0909000ac2cb4002b00c5000ac1c0c002b050b000ac06ec002b0ad9000ac2c2c002b0e35000ac2bac002b0be7000ac2ffc002b0191000ac2944002b012b000ac29bc002b078b000ac11b4002b0135000ac1164002b0483000ac11a4002b03fb000ac1194002b06cd000ac1b2c002b081b000ac0294002b00150059c0f7c0d5d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x11b82418046e079e011b83c58046e014a011b84c58046e15aa011b83ba82a3a0047019d0011c065c004700b30011c11b4004704690011c1194004707130011c1b34004700630011c185c004709430011c335400470023008dc02940237098b008dc2d7c023705b9008dc02bc02370115008dc019c0237011d008dc2fcc02370e0503c640456127a011582368045608d2011584a1804561c9208708057c262c015f09510057c258c015f0cdb0057c2ffc1aed002381fd8008e033a002380cb8008e0e26002383668008e00c6002384a18008e19aa002382408008e07a2002383c58008e0f1a002382098008e080a0023856a8008e15b20023856d8008e151e0023841c8008e16ae00238011802be0066) (ReplayFast.packedGroup 2 0x11c185c004709430011c065c00470cd50011c008c01670eed0059c18140167006f0059c11a40167028f0059c11b40167003d0059c029401670ba90059c2d3c1c0d002380cb8008e19aa002380ce8008e0166002382368008e08d2002382328008e0d9a002383898008e0046))))
def a18 : List (Nat × Nat) := [(3,0x55408083c01c20ae042018005e010), (10,0x65d2aa03f81f80f80780210100071017807c032011), (15,0xbf00a804f01e40e2030016806402200e), (17,0x2aa03f81f80f8078038415c0ac050027810808003800bc032011), (32,0x15502020f007082b815808403880bc032011), (49,0x15501fc0f005602780e003001780b0032011), (73,0x6362fc83f81f80da06a02f81760b70548274108036), (87,0x35815501aa08403f81b805e02d010007c032011), (92,0xaa80fe07e03e01e009e04202000f207101780b4032011), (114,0x17e4aa80fe07e03e01e00d4050027c10808003880bc032011), (121,0xcb855405d02d815c0ac05400c005e011), (136,0x32e95501fc0fc07c03c010007e03c81c40dc030016806402200e), (138,0xcb812e06a02dc15806e01f00c005e011)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x477008fc2bc4023f0af5008fc2a24023f0473008fc033c023f0de702514039e095600e782e78039e08de00e782398039e1b8604768037c170400df032b0037c0cb400df032f0037c0c8c00df03210037c12ac00df007f0037c28ec00df0ab9023740106000e004182e3801061236004184b980106126200418495801060006004180ea80106001600418020801be032e006f80378039e035e00e783028039e0d4a00e7803e8039e1d4600e784838039e065600e781968039e050e00e782558039e007a00e784c68039e08de00e786c48039e1ae600e7812d8039e036600e784be823aa00df05b70037c11b400df0ba90037c065c00df016d0037c067400df006f0073c046c01cf00d30073c037401cf00e7008fc03ec023f010d008fc368c023f0aaf008fc1194023f003d008fc12ac023f029f008fc0a84023f046f008fc11cc023f0afd008fc2c04023f0b37008fc2d64023f0477008fc2fac023f0a7b008fc0a74023f0da506da4046e1cbe0c988037c16dc00df046d0037c170400df032d0037c0a1c00df04ab0037c00f400df098d0037c33bc00df046f0037c2c0400df0ea1066140106123600418003801060b6e004182368010602da004184b980106126200418495801060006004180ea801060016004183f0801060082006f80d7801be00de011b803d8046e0166011b826b8046e011a011b824181772016701af0059c16dc0167046d0059c11dc01670aeb0059c2d3c016704730059c11bc016704ab0059c3a8c01670b4302df40236035e008d82db8023608da008d80b68023600de008d803d80236010a008d802e8023609ae008d82ee8023608fe008d820980236011a00b38255802ce08de00b38580802ce166e00b385f5802ce0166011b80ef8046e03e2011b85048046e120e011b81068046e1202011b84948046e0366011b84818046e1106011b86d08046e09ca011b809381e3a01670b730059c2bec01670afd0059c171c0167019d0059c2d0c01670c490059c129c016702510059c206c1b59008d826b802360bba008d823f802360826008d80d78023608da008d80ce8023608ca008d8751802360b7e008d8364802360d9a008d8496802361426008d82858023613ee008d841280236018a008d83818023614a2008d8504802360376008d857d8023619ba008d809a802360946008d826a802361036008d8510802361b76008d80d98369a010b05b70042c11b4010b04810042c085c010b02f10042c1774010b092d0042c284c010b09f70042c1c0c010b04d7056f401be0b8e006f80ce801be0b82006f8195801be065a006f8254801be03fe006f8255801be08de006f857e801be15f6006f85b9801be1686006f8624801be0b62006f812d801be1036006f81ef801be0022006f844e82ae2008300070020c16dc0083046d0020c11c4008304750020c246c0083016d0020c25cc008309310020c24ac008300030020c07540083000b0020c0674008307e10020c17cc008300230020c010400df04830037c276c00df029d0037c0dfc00df03810037c084c00df05dd0037c34ac00df07b70037c033400df04050037c33bc00df0a130037c135c00df01250037c037400df0aeb0037c2d3c00df0af30037c2bc400df06810037c1dec00df0a070037c031400df01b30037c0d5c00df03610037c2c6c00df02ed0037c240400df0e450037c378c00df08410037c1a2400df036b0037c06a400df01950037c27ec00df07a706554010603aa00418495801061262004184b980106123600418011801060b6e004182368010602da004181fd801060082006f8022801be0956006f8237801be08e6006f859b801be16e6006f823b801be1aaa006f826b801be17d6006f806e801be01f6006f8086801be0bba006f872d801be08fe006f86d282292008b03fb0022c008c008b05b70022c11b4008b016d0022c0674008b04650022c1b44008b06cd0022c24b4008b0a130022c33bc008b00450037c2bac00df0b4f0037c2bc400df0c990037c290400df00c50037c049400df00db0037c2c6c00df05bf0037c35ac00df0de30037c0f8400df00ef0037c030400df01b30037c028c00df009d0037c2a2400df06e90037c156c00df03590037c0d8c00df01a50037c064400df093d0037c10a400df0e450037c2e9c00df08290285401160b6e004582368011619de0045826b801161cb6004582ee8011603660045804e801161d060045823f801160b7e0045803f8011613ee0045851080d6a0083091b0020c24c4008301d50020c2794008302170020c03340083007f0020c10140083092d0020c284c00830de10020c0db4008309f701784008e0b6e002382368008e02da002382e38008e0b82002381958008e065a002381438008e0952002380ff8008e09560023803f8008e19de002384968008e1426002382378008e064a002382398008e15fa002385808008e166e002385ac8008e1986002384fb8008e08ee002385aa8008e01ce0023807d8008e021a002382d88008e01820db48003c246c000f09730003c24c4000f092b0003c000c000f01d50003c002c000f0cd50003c001c004701970011c0104004706170011c11dc004704730011c11bc004700230022c2c2c008b0c0f0022c307c008b00450037c3bb400df06050037c01bc010b04690042c12b4010b034b0042c0d34010b033d0042c2d8408d9004584988011603aa004584958011612e60045848d801160082004580118011616160045860f80116181e00458522801161836004584a18011619aa004580268011608da004582dd801160d1e004580798011608d2004582dc8011607c600458483801160b82004581f98011617aa0045804a801160ef2004581fe8011600d60045804680116033e004582cb8011618160045861e8011612f6004580cd80116010a004580d280116008a00b3822c802ce099a00b3820b802ce102a04fa8026c185c009b04770026c11cc009b0b4f0026c2e8c009b0c070026c11ec009b07370026c195c009b004d0059c394c1d35) (ReplayFast.packedGroup 3 0x46d003dc05b400f70ba9003dc046c00f700dd003dc002c00f709e5003dc044400f70365003dc033400f707af053d401761616005d860f80176181e005d8522801760b6e005d82368017602da005d808f80176035e005d80938017600f6005d802e80216016600858042804a609ae012982ee804a608fe01298241804a60252012b8255804ae0b9e012b8733804ae012e05c48094c3a8c025300c502df4049e1616012781958049e065a012781978049e03fe012781918049e0642012785e48049e018a0127851d8049e009202e8808fc16dc023f046d008fc05b4023f006f008fc039c023f0465008fc1b44023f092d008fc0314023f05bf008fc0fdc023f0de3008fc3a0c023f05dd008fc135c023f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x465003dc16dc00f7046d003dc05b400f70c0f003dc01bc00f70ba9003dc046c00f700d3003dc2abc00f70dd9003dc06cc00f7010d003dc049400f7007b0042c02140167047f0059c0d8c016703590059c177401670b830059c2e24176d0085820980216019a0085854f802161106008583318021613620085859c8128a00f701d5003dc16dc00f7) (ReplayFast.packedGroup 1 0x3dc010400f7000b003dc075400f70003003dc24ac00f70931003dc25cc00f7091b003dc001c00f7005d003dc2c2c00f70c1f003dc039c00f7))))
def a19 : List (Nat × Nat) := [(3,0x2aa04041e00e105702100c002f), (17,0xfe07e03e01e00e105702b014009e04202000e203001700b0032010), (32,0x55408083c01c20ae04f02100e2060), (34,0x17e01fc0fc07c03c01c20ae056028013c08404001fc0f207101800b8032010), (38,0xcba55407f03f01f00f007083781a80ba05b02b010808003800c005e00e), (46,0x3f81f80f8078038415c0ac050027c10808003880b8032010), (55,0xfe07e03e01740b605702b00e206e01800b8058019), (61,0xaa8101078038415c08403c81c40c0030), (70,0x1ac41fc0fc07c03c01c20ae056028013c08404001e40e20310170088032010), (115,0x5f907e03e01e00b605700c005c019), (141,0x19742e00fe07e03e0100071037014006002d)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe6905a1400ce01ba00338241800ce0bba0033824e800ce097a0033852a800ce080a00338066800ce07ee00338395800ce0d4e0033805d8167a000309150000c2484000309190000c001c00030cd10000c000c000301d50000c002c0003019d0000c1f84000303fb0000c00cc0003007b0000c11b4000304690000c1194000306c90000c1b34000306d10000c263c00030a130000c1254000300010020c068c008309970020c2664008309790020c26440083088b0020c13540083080d0020c0f7c008304030020c0104012f0a0f004bc15b4012f04a1004bc116c012f045d004bc12c4012f04b3004bc12d4012f045f004bc0214012f047f004bc28dc012f03b3004bc1774012f0a01004bc251c012f08fb004bc033c012f0ccb004bc34c4012f056b004bc282c012f04b7004bc0fc4012f049f004bc1184012f04a5025740216033a00858020802160ada0085828a80216141e008582018021607be008585098021608260085803f8021611320085869f802160736008582b5802161416008585ef80216010a0097851c8025e1612009786d78025e09de009784b78025e083e009784e98025e134e009783d98025e0f62009780c481472010b00cd0042c2c6c010b05bf0042c10b4010b03e10042c06c4145d004184a880106146e004182098010600fe0041844c8341a0003046d0000c11a4000304650000c1b4400030a130000c002c000300410000c0004010b047f0042c1774010b049d0042c12f4010b0ad30042c2f7c010b007d0042c24241685007d8236801f608d2007d81fd801f60b7e007d86f1801f602fe0a968000c1194000306d10000c002c0003019d0000c104c0003007f0000c000400fb0e69003ec16fc00fb0b43003ec287400fb0a01003ec34fc00fb0267003ec206c1131000180058000600fe0001820280006019a000185098000607f6000181f08000601de00018060800060372000185ef800060eba00018372800061a7e000180008220200f703fb003dc334400f705fd003dc11c400f70c99003dc11d400f700dd003dc03ec00f7010d003dc12f400f70731003dc127400f705dd003dc1b5400f7047f003dc2a2400f70413003dc033400f70405003dc03ac00f70a6d003dc228400f7050f003dc1d1400f7005105df401060bfa004180058010615b2004184a88010612c60041871a80106097a0041839880106146e004186338010617fe004185ed80106093a004183dc8010600fe0041806e8010601be0041808680106044200418683801060bc600418689801061caa0041851080c0a0067000b0019c0fec006705fd0019c11dc006704730019c11bc0067046b0019c16f4006703430019c17040067028d0019c0d1c006702030019c1ee4006704690019c104c0067007f0019c11b400670a890019c11c400670aeb0019c2d3c00670af30019c2bc400670c990019c032c006704750019c03ec0067010d0019c12f4006706a30019c12740067025d0019c2394006704910019c2874006700990019c027c006705b10019c0cec006704ad0019c0304006706a10019c3444006708a1034c4001e0006000780ea8001e0016000780ce8001e1256000784988001e12e60007848d8001e000e003382db800ce08da00338238800ce08ea00338020800ce0dbe0033830b800ce13da0033831e800ce06fa00338194800ce08ee00338575800ce15de00338579800ce15e200338239800ce08de00338255800ce08ca0033803e800ce053600338019801ee035e007b803d802160da200858389802160e3a008586f580216120e008580d9802161cd600858480824a200f70617003dc11dc00f70473003dc11bc00f704ab003dc119400f7037b003dc104c00f705b7003dc11b400f70b4f003dc2bac00f7019d003dc284c00f700c5003dc312400f705bf003dc098400f7081b003dc0f7c00f70899003dc22741511003382db800ce08da0033830b800ce15de0033823b800ce08e600338237800ce18da0033814d800ce095600338232800ce0dbe00338238800ce08ea003381be800ce15e600338537800ce15d6003385a7800ce0ad600338194800ce06f600338202800ce0826003381fd800ce15e20033831e800ce02da003380ce800ce00f600338368800ce02b200338389800ce1752003380b5800ce1ab6003386b7800ce1bd6003380198021601ea008580828021606be008580518021606aa008582148021611a6008582a58021610fa008585db802160baa008580768159200f70617003dc11dc00f70473003dc11bc00f704ab003dc16dc00f7046d003dc2bac00f70b4f003dc301c00f70329003dc0dec00f7019d003dc284c00f700c5003dc2c6c00f705bf003dc0f8400f7089b003dc0da400f7007b0544401f60b6e007d8236801f60c2e007d8575801f61262007d8607801f6183e0182803dc0ca400f703e1003dc1b7c00f705b7003dc11b400f70471003dc11d400f7037d003dc185c00f70af3003dc29bc00f7037b003dc101400f70b4f003dc2bac00f7016d003dc01ec00fb0355003ec01bc00fb035f003ec02740eb1007b8051801ee0c5e007b851e801ee01fa0bc28037c285c00df0a410037c391400df09fd0037c240c00df0dbd0037c20a400df04330037c05dc00df0be10037c056c125d00418003801061236004184b980106126200418495801060006004180ea80106001600418020801be1616006f8607801be183e006f802e801be032e006f8037801ee0c0a007b803e801ee1d46007b8195801ee065a007b8191801ee0642007b8255801ee1476007b807f801ee012e007b8237801ee1622007b805882ae200df00070037c16dc00df046d0037c002c00df01d50037c000c00df092b0037c24c400df09730037c246c00df00410037c017400df0ba90037c2c2c00df0c1f0037c303c00df016d0037c01bc00f700e7003dc046c00f70465003dc049400f700d3003dc2abc00f70dd9003dc06cc00f7007b0042c120c010b09db0042c0e04010b03570042c1774010b0a9f0042c2e24176d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4180208025e1d2e009780698025e155e009786d18025e007a009782328025e0586009782348025e00f6046c8020c17f40083000b0020c17040083028d0020c11a40083003d0020c092c08d90001848a8000612420001848c80006000e00018668800060006000180ea80006001600018000801060906004181e380106068a00418161801060456004182ee80106019a0041850980106093a0041825e8010615a60041856c8010615c2004185ef8010601ae00418019801060346004184cc80106132200418136801061116004181ef801060cc203b08019c120c006705dd0019c1274006704bd0019c11d4006704710019c11b4006704690019c2b6400670ad30019c08ac006700330020c0c3c0083) (ReplayFast.packedGroup 2 0x8305fd0020c1704008303450020c0d1c008302030020c11a40083007f0020c243c0083046d0020c0d0400830aeb0020c2d3c008309470020c282c172d0001848a800061242000180038000619a2000180018000603aa0001800580006033a0001800080106032e00418675801061286))))
def a20 : List (Nat × Nat) := [(0,0x15502020ff07802b813c084038818006002f), (3,0x15502020f007082b8108060), (25,0x5c41f00e0068028011c07d03c01c40c003001780b4032010), (32,0x3fc1f80f807002f815809f04201c40dc06001800b0032010), (55,0x7f03f01e80e407083501a00c905d82dc15c0ac0520280130091), (61,0x65d07e03e01e00e004001e40e206001800bc05a019), (62,0x35719701a00ae054028012208e04001e40e206e01800bc05a019), (66,0x17e01fe0fc07c03801980bc05c02b013809104202000fa07903881b80c0030016808003a019)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5384868014e1442005382df8014e1bc6005381f08014e19960d068020c3344008305fd0020c11dc008304730020c11bc0083046b0020c002c008303430020c1704008303470020c0d24008304a90020c1ee4008304690020c11b4008304710020c2f0400830aeb0020c2bd400830cd30020c11d40083009b0020c0284008304bd0020c0cec008303330020c127400830c0f0020c308400830e1b0020c068c008302030020c034c1a71003d8003800f60002003d8293800f619a2003d82fe800f608ee003d8239800f608de003d8235800f608ce003d8001800f603aa003d8005800f6033a003d8020800f600a6003d80cb800f619d6003d84a1800f61d2e003d8069800f6155e003d86d1800f61d22003d80d1800f6007a006b8004801ae0dda006b8232801ae058e006b8162801ae0aa6006b8573801ae12fa006b8234801ae1456006b80ca801ae001a006b815b801ae08da006b8251801ae0f8e006b8244801ae1d1a006b8219801ae0bbe006b80a7801ae085606be8029c000c00a700070029c000400a705270029c010400a709750029c334400a705fd0029c11dc00a704730029c11bc00a7046b0029c119c00a701d50029c002c00a7019d0029c1f8400a700530035c11a400d7046d0035c11c400d708e30035c2f0400d70e8d0035c2bac00d70b4f0035c2bc400d70af50035c11d400d706cd0035c0b0400d702c70035c1b1400d702c50035c079400d7009b0035c028400d70bdf0035c161c00d704bd0035c1ee400d70a130035c128c00d704ad0035c035c00d7049d0035c240400d70cc50035c10a400d7006b004cc068c01330991004cc1354013306f3004cc1984013302b7004cc2a24013309fb004cc31ec01330de3004cc129c01330687004cc1ec40133067d004cc0264013f0807004fc25bc013f0449004fc111c02e500998256802660f9a009980b780266034a009980e682a2a00d705fd0035c11dc00d704730035c11bc00d7046b0035c288400d704a70035c0fdc00d70de30035c37a41511005380018014e000e005380008014e0a4e005380208014e12ea005386688014e03aa005380058014e0fc2005382328014e0d92005383688014e0d9a005384c78014e00a6006b85ab801ae19e2006b804c801ae0346006b84ce801ae12f2006b84c8801ae09aa006b8445801ae00ce006b80358027e08fe009f81e58027e0766009f82ee8027e014a009f85188027e093a009f806c82fca00cf098f0033c17f400cf01c50033c280400cf0ad30033c317400cf0bff0033c317c00cf04bd0033c1cc400cf002d0033c029400cf049d0033c1ee400cf006702f1401ae019a006b8201801ae16ae006b8678801ae131e006b8509801ae19a2006b85ef801ae12ae006b80da801ae013e006b82df801ae1472006b80c2801ae1612006b8646801ae0f0a006b80ca801ae1996006b80d2801ae0ab2006b81da801ae00d600a3805281572013f00cd004fc100c013f000b004fc0144013f00d7004fc0354013f00dd004fc2af4114d00998003802660002009982938026611c60099823680266131e00998232802660da200998668802660006009980ea8026600160099804c8027e08fe009f81e58027e0bba009f80528027e093a009f825e8027e15a6009f804e8027e12120b42804ec2b54013b05bf004ec31ac013b0de3004ec037c013b0a31054b4026616ae0099867880266131e00998668802660bfa0099804c80276038a009d85008027615a6009d85018027617fe009d825e802760e62009d862f80276093a009d83dc80276014a009d82f180276023a009d806f8027614ca009d82a8802761542009d82078333201330b57004cc33c401330465004cc1b4401330a13004cc2f7c01330099004ec39a4013b0b4302df40266080a0099806680266131e00998668802660016009981fb802661bc6009980288026601ba0099806f802660e5600998353802661c86009984db80266017600998052819a200a300cd0028c334400a30e950028c2a8400a30ae10028c04ec00a309b50028c02ec00a300a50028c333400a30051004cc03f40133059105324014e0bfa005380dd8014e15b2005384a88014e1376005384b18014e1cae0053825e8014e0e62005386338014e17fe0053851b8014e18be0053824e8014e0f72005386798014e023a05e28020c17040083028d0020c11a4008308e3023640006000e000182fe8000608ee000182398000608de00018235800060006000180ea8000600160001848c8000612420001848a800060002004180d78010600ea004180388010600ee0041816d801060b82004181a280106068e0041810180106095200418234801060826004182368010615d6004185a78010600a6004185ef8308a000309150000c2484000309190000c001c00030cd10000c000c000301d50000c002c0003019d0000c0004008300330020c065c00830ceb0020c01040133046d004cc11a401330465004cc170401330e97004cc034c01330aaf004cc068c013306bb004cc37640133097d057440106128600418668801060bfa00418005801060496004180d18090200670a450019c3344006700410019c0264006704830019c0f1c0067022b0019c1774006700cd0019c243c0067049d0019c12f400670ad30019c2b6400670ae10019c2f7c0065009986688026600820099848980266148a0099803d8026608da009982348026608ca0099836880266121e0099827e8026609fe009980cf8026603360099804b80266191e00998555802661882009982dd802660d1e009982dc802660806009981f180266012a00998433802660ef2009984688026601c60099860e83a2a012f03fb004bc17f4012f0ad9004bc2544012f09bb004bc258c012f04bd004bc1cc4012f0bdb004bc28dc012f06e7004bc1274012f07b9004bc0374012f00fb004bc0434012f0413004bc1014012f007f004bc03ac012f0561004bc341c012f08a1004bc267c012f01d1004bc187c012f0745004bc1fc4012f0c73004bc1fb40c71) (ReplayFast.packedGroup 3 0x10029c00f400a700410029c149c00a70cd10029c075400a7000b0029c119400a706d10029c243c00a70053004cc11fc013303cb004cc17740133049d004cc12f401330475004cc2b4c01330ad5004cc2b6401330471004cc2f7c01330aad004cc308401330c0f004cc11b4013307f9004cc308c0139005382328014e0da2005384878014e19a2005380668014e00a60099861080266181e009980358026608da009982dd802660b720099830d802661cd2009982df80266154e0b428035c17f400d704770035c11cc00d704710035c2f0400d704750035c394c00d704bd0035c1f7c00d704e9024e4014e121e005382328014e12a2005384b18014e182a0053862f8014e1456005382dd8014e15f2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x99857580266169e009985778026608ea009984fa80266155a0099825e802660e620099824e802660f7200998274802660bba00998594802660fbe0099823f8026601be009985158026601420099825180266095a00998480802660cbe00998214802660f660099865c802660c320099866f802660352009980d28151200a700030029c001c00a7) (ReplayFast.packedGroup 1 0x9982938026619a2009982fe8026608ee009982398026608de009980ea8026608d2009982368026608e2009985e0802661d1a))))
def a21 : List (Nat × Nat) := [(0,0x55408083fc1e00ae04201c40c002f), (25,0xff07e03e01e00e005f02b815809f04202000e206001800bc032010), (30,0x15502020fc07802b813c084038818006002f), (32,0x55407f03f01e00e0056027c10807103000c005e02c), (40,0xb803f81f80f007002000fa071030017809003001780b405201f), (41,0x2fc15502020fc07802b810807103000c005e010), (51,0x2aa03f81ca0e006601b80c003001780b404001f), (53,0xcba0fe07e03c01c00ba05b018006002f), (75,0x32e03fc1f80e006a82b010808003c81c40dc06001800bc05a019), (76,0xbf255408083f81f80f0070027c10807103000c005e02d), (78,0x6ae31a17e0aa80ae05602a010007f03881b807c03001780b403200e)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x318018800fe02be003f8361830f2004b01d50012c000c004b00070012c0004004b003d0012c2614004b00090012c0034004b0a450012c0684004b097f0012c3344004b000b0012c0674004b04650012c0094007f06d1001fc33ac007f0943001fc3a4c007f00d3001fc037c007f0aaf001fc068c007f003f0021c1aec00870c770021c2ba400870a490021c06cc00870e8f035a4009600120025801e8009612fe0025800080096000e002582fe8009608ee002582398009600060025848780096004a004380218014e1842005386078014e1ca6005381c88014e012a03868021c243c008709530021c2544008709630021c253c00870c150021c317c0087046d0021c1acc0087009b0021c3254008705bb0021c242400870b1b04fe4009600120025848780096032e002580ea800960006002580038009600020025801e80096130a002580068009619a200258005800961c820025823680096004a004380218014e1842005386078014e013e005382dc8014e0b76005383478014e183a005384d48014e155a0053833b8014e07fa0053856a8014e12d2005384df8014e119e06788021c17f400870ad90021c2544008709630021c12f4008707310021c319c00870bff0021c1274008707b90021c2ab4008704e90021c178c008708130021c037c17b5002583ef8009600ea002582748009615b20025824e812f2001b0cd10006c17f4001b05c10006c0d14001b03490006c11a4001b046d0006c11c4001b0aeb0006c2bcc001b00270006c11d4001b0a7d0006c0494001b0b8f0006c0ccc001b0c210006c307c001b02030006c068c016d0009801e80026130a000984bf800260002000980038002619a2000982fe8002608ee000982398002608de000982358002608ce000980018002603aa0009800580026033a000983f0800260082000980128002608d2000982368002608e2000987388002615de0009857a80026004e000980388002608ea000980d980026155a000980698002601b60009806e8002601f60009836680026058200098163800260d8a0009816180026097a000983dc800260136000980508002608c60009824e8002609460009825680026006200098021800260bfe0009805b80026034600098004800360dda000d82a98003615ce000d80068014e056e005382448014e02f60053820a8014e029e08cc8021c10a4008704710021c11d4008704bd0021c1274008702c10021c1ee4008705fd0021c2bc400870b4f0021c11dc008704730021c11bc0087046b0021c119c0087019d0021c242400870a1d0021c2f74008706f30021c010c00a701b70029c2a2400a700b10029c02fc00a7067b0029c03241b550043850e8010e049e004384848010e0bfa0043815b8010e19b2004386f78010e09de004380cf8010e084201748018c0fec00630af50018c2d3c006304770018c11cc0063046f0018c11ac006304a70018c1bd400630de30018c0304006307470018c1b8c00630a890018c12fc006300430018c01840063088102874009603aa0025800180096000e0025800080096007a002584c2800960082002584bf8009619a20025800580096033a0025823280096004a003180cb800c619d6003186d1800c601a60e928012c1194004b06cd0012c0754004b00410012c263c004b00530012c2d5c004b0cf10012c002c004b019d0012c17cc004b06d10012c028c004b01a30012c2674004b09990012c2644004b06cb0012c222c004b00770012c0294004b03c90012c0ed4004b08fb0012c37bc004b0ccb0012c009400630031004ec37c40e4900778020801de08ca00778366801de00ce00778038801de131e00778029801de16ae00778678801de001600778059801de00ee009d824e80276097a009d85f9802760b86009d806c828c200ef0bdf003bc284c00ef046d003bc119400ef06cd003bc263c00ef000b003bc13a400ef0813003bc2d7c00ef05b9003bc02ec00ef0b09003bc28e400ef05bf003bc027400ef00770061c1cc40f7100bb80ca802ee09de00bb83f7802ee083e00bb8210802ee142e00bb8214805d20167000b0059c1f7c016703c90059c0ed4016704e90059c2e740167049d0059c036417e500a382328028e0da200a380388028e08da00a384c78028e001600a3803a8028e014a009f82fe8027e013e00a380e28028e140200a385698028e140600a385ff8028e097a00a383988028e093a00a383dc8028e09d200a382f18028e102600a3806f82f6a013f000b004fc0264013f01a7004fc0274013f04bd004fc1cc4013f049d004fc1ee4013f04e9004fc01dc102500998232802660da20099873480266168605be803bc002c00ef03fb003bc0f8400ef00c1003bc366400ef0e43003bc12fc00ef00df02a0401d61426007583ef801d6079200758274801d6093a0075825e801d615a6007585ef801d600fa0075848482d0a00e304710038c39c400e304750038c029400e304bd0038c1f7c00e304e9024e4014e0bfa0053856c8014e12a2005384b18014e1cae0053825e8014e0e62005386338014e17fe0053824e8014e0f72005382748014e0bc6005384098014e01be0bda8020c17f4008305c10020c0d14008303490020c0a34008304690020c263c008300a50020c262c008308e70236400f60002003d8003800f60bfa003d8001800f603aa003d801e80106035e0041803a8010600e20041803b8010605b6004182e080106068e004181a4801060406004182348010608da004182388010615d6004185a78010615de004185798010615e20041823a801061686004180d180106121e0041814680106005a0041805280106022e0cf2801ec001c007b0001001ec149c007b0cd1001ec000c007b01d5001ec002c007b019d001ec00f4008301a10020c2914008300410029c026400a704650029c014c013f0197004fc33ac013f0943004fc3a5c013f00d3004fc037c013f00c3004fc2abc013f01a3004fc00fc013f06bb004fc31dc013f097d004fc2ba4013f0a49004fc06cc0d69) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x318234800c608da00318238800c61ce200318575800c6004e0031823a800c60366003184fa800c601b60031806e800c6097a00318398800c6093a003183dc800c609d200318409800c60fbe0031804d800c6014200318251800c6095a00318607800c6085200318610800c603460031837f800c6016e003183d9800c60da200318628800c60282) (ReplayFast.packedGroup 1 0x26130a0009800080026000e00098668800260bfa0009823b8002608e600098237800260006000980ea8002600160009800480036148a000d800680096004a))))
def a22 : List (Nat × Nat) := [(4,0xaa810107e83c015c084038818006002f), (30,0x55408083f01e00ae04201c40c002f), (32,0x3f81f00e0056027810007103000c005e02c), (56,0xcba0fe07c03800e206001800bc05a01f), (76,0xbf00e406a0280050010), (93,0xcb80cc05f02f016e0ae056027813808d04200f8060020)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1915 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1915 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1915 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1915 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1915 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1915 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1915 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1915 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1915 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1915 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1915 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1915 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1915 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1915 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1915 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1915 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1915 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1915 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1915 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1915 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1915 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1915 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1915 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1915 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1915 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1915 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1915 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1915 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1915 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1915 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1915 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1915 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1915 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1915 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1915 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1915 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1915 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1915 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1915 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1915 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1915 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1915 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1915 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1915 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1915 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1915 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1915 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1915 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1915 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1915 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1915 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1915 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1915 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1915 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1915 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1915 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1915 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1915 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1915 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1915 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1915 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1915 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1915 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1915 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1915 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1915 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1915 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1915 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1915 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1915 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1915 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1915 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1915 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1915 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1915 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1915 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1915 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1915 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1915 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1915 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1915 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1915 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1915 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1915 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1915 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1915 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1915 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1915 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1915 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1915 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1915 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1915 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1915 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1915 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 44, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1915 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<6060) : outRef i%2≠0 → outRef i/2<1915 ∧ newAt (outRef i/2)=i := by
  by_cases he0_47 : i<3008
  · by_cases he0_23 : i<1472
    · by_cases he0_11 : i<704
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
        · by_cases he5_8 : i<512
          · by_cases he5_6 : i<384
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
          · by_cases he8_9 : i<576
            · have h := routePg8 ⟨i-512,by omega⟩
              rw [show 512+(i-512)=i by omega] at h
              exact h
            · by_cases he9_10 : i<640
              · have h := routePg9 ⟨i-576,by omega⟩
                rw [show 576+(i-576)=i by omega] at h
                exact h
              · have h := routePg10 ⟨i-640,by omega⟩
                rw [show 640+(i-640)=i by omega] at h
                exact h
      · by_cases he11_17 : i<1088
        · by_cases he11_14 : i<896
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
        · by_cases he17_20 : i<1280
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
          · by_cases he20_21 : i<1344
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
    · by_cases he23_35 : i<2240
      · by_cases he23_29 : i<1856
        · by_cases he23_26 : i<1664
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
        · by_cases he29_32 : i<2048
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
      · by_cases he35_41 : i<2624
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
        · by_cases he41_44 : i<2816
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
  · by_cases he47_71 : i<4544
    · by_cases he47_59 : i<3776
      · by_cases he47_53 : i<3392
        · by_cases he47_50 : i<3200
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
        · by_cases he53_56 : i<3584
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
      · by_cases he59_65 : i<4160
        · by_cases he59_62 : i<3968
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
        · by_cases he65_68 : i<4352
          · by_cases he65_66 : i<4224
            · have h := routePg65 ⟨i-4160,by omega⟩
              rw [show 4160+(i-4160)=i by omega] at h
              exact h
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
    · by_cases he71_83 : i<5312
      · by_cases he71_77 : i<4928
        · by_cases he71_74 : i<4736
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
      · by_cases he83_89 : i<5696
        · by_cases he83_86 : i<5504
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
          · by_cases he86_87 : i<5568
            · have h := routePg86 ⟨i-5504,by omega⟩
              rw [show 5504+(i-5504)=i by omega] at h
              exact h
            · by_cases he87_88 : i<5632
              · have h := routePg87 ⟨i-5568,by omega⟩
                rw [show 5568+(i-5568)=i by omega] at h
                exact h
              · have h := routePg88 ⟨i-5632,by omega⟩
                rw [show 5632+(i-5632)=i by omega] at h
                exact h
        · by_cases he89_92 : i<5888
          · by_cases he89_90 : i<5760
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<6060 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<6060 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<6060 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<6060 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<6060 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<6060 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<6060 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<6060 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<6060 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<6060 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<6060 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<6060 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<6060 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<6060 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<6060 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<6060 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<6060 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<6060 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<6060 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<6060 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<6060 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<6060 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<6060 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<6060 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<6060 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<6060 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<6060 → wantedMask (newAt (1664+i.val))=get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val)<6060 → wantedMask (newAt (1728+i.val))=get4 s23 (1728+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val)<6060 → wantedMask (newAt (1792+i.val))=get4 s23 (1792+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 59, newAt (1856+i.val)<6060 → wantedMask (newAt (1856+i.val))=get4 s23 (1856+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1915) : newAt i<6060 → wantedMask (newAt i)=get4 s23 i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
