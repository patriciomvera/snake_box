import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  let v : Nat := (if page < 15 then (if page < 7 then (if page < 3 then (if page < 1 then 0x4358b0143f4b2c43f2530946e50e93e48cb2330f812468fb12448fb01cf10a01c351911c9107948d472b42211761c7117594be52e94324f743bd0f443c033043b650b3d2c1b306c81b13e8065e942890493d0b262c8431e2c7cb1e2224296221890d06948fe23f41a2130429c0a20171 else (if page < 2 then 0x93f981d35557e63540d533118c52311576a6164c5062517652b3cabd5c318562b2586f1d787515c147545d807585f3c4e60f9969e5c8569a5c197040aa56955a2d6a004956995a5e55d955a54c9506532947651093ecd814c212f44bdd2f94f3cd364fd4d275354d2d4f3a51c93e8af4 else 0x95b2562956e5529522538949251694064e953f989b53c14fd540989e65565a8960a56b956a52394018875021411504141361e193c969e56a954254649951a546911b35dd11a7646d1b146c1772654258842e50b8431171642f571164610c05c510bf64d6569957e55895165359486513)) else (if page < 5 then (if page < 4 then 0x7891de477e5e09740dc787ed9efa6dcdef06dc5eed7bb1c006fd5d787625c6775edd7575d1c607425d007421acc73f9cf873ddc527141c4f7045c0f700dbfd6ff1ac06afdb496d21b4758a963658ad8f858b163866e25b796da5aa95b656395725539526525945e50262fa5b596ce5a9 else 0x8df637c744637b8f19c957079c1c8dda36f8db96af5ab96b75ad96b481c166b59e166759e966859f166959dd679881604787f22d58805fa752a14b57f15edd4ee93a8506d41e5061efc5081e648435d8e764610876321988669c8f864dc8c8649c1370560d46e2a10c6e261016e1a100) else (if page < 6 then 0x8d763618d96466928a2eb8bd62f8912644a8a1228b90ee28e9052412905e49f884e212886a40587721db87ae3f187a21e7925617885de1828ef618085fe3bb80620248f95f937e4a3b67a3de887a1e3af7a2de8a8f7de8d7a31e868eade898f563d45e957a65eb57aa5e9dd14744dd12 else 0x152c54a1524548150453c14cc51514484ff13de36b5a299d067399ca66f99ba66a19a4664d9716581956652d93d64918fd63018ac623186060b57755c6159d55393564cd128546d51044318fba3d80d58314cb362b4c922228476713bc3ec0cfc2b106fc12e8d6a35b8d7e35c8d82362))) else (if page < 11 then (if page < 9 then (if page < 8 then 0x40d502d40a1022408100d4004fcc3f04ef63ba0ede3abce9f3398ce53364cd13324cc13214c833204c7131bcc632f6cbda2f64bd82f38bc62de8b772da4b682d74b4427d09eb27889d9268099b264098d260095f250081020107fb1f285e517685d017285611548551154054e153454c else 0x429d3cd42893ca227c89322648984d5534f0468f4c3a6488a04148880c882fc0be82f605b011b038a5f865fd8d4634d8d15e217875e157805df17385cdd7365cd57345ccd6e65b916e25b856d65b494814e0521048111e4456915745551534549149450914144c1126443903d40e9036) else (if page < 10 then 0x896dec583822598951b0283660d77afdae66b95eb871e9c697199c637161c56714db5f6d69b4f6d35b4a6d15b036b9dad06b0dac16d4dac4647d91e66859974401102654d94f3ee0fb764dd9343d719173bd195464e0b322cd18992ccd6cb247c89b5a9d6a55508c3e46694be5170ab4 else 0x5128e0755b92dc7b5d70192064ab86921a38f32498868a3cb925a494844e115922e1148e6e486838e3898e22387922647e91ea3c97f3244f91364398e664358e163847b2e3839082423907daae8c4e00b87362cf87222ce8ae9f8085ae26e89b5eab7b360e67b05ec7838a2bd7b1a2b6)) else (if page < 13 then (if page < 12 then 0x219486321ad3c0487d16d41494b863bd7c72f91933645191362458516141758663594e65340585bed9b758415b55ee62cb52f226b4f159cd67165e997a25e797965e4978e5e297865e0977e5dd00f1f210441f756cf4af986a9d608fce3ee8ee88c283b522c8ea9eac48accd80d8ce0b else 0x46be5f53cc0a60502a1583c994227a45f3e02055528bf625c544145123e99d58784afb88a90c35dbd90397b9ec9416dc027c4dd616b85d6775740366795ca00de1a076b7cde666b63324a312ca54ad3f2641000655c917c45e5cb946ae5eb4a740056d7a162711478021bc86a21a0867) else (if page < 14 then 0x8c35b236f61bd4711e18c76be2b38ab58a08cae3308c423a10b3987d7f4a3cf7f51b95756dd5c83c223f88de0340ec9ba37285b936e6a23888f223a8aa9bb78cb232e8cbdd2f75299d46cfdbca82e2121848a39e8f461a87355cd167f61a76f0dc4091562926c558ba01e93eb5334379 else 0x69aa41d3600dbe4f8ca0a306883c2071e67380c31174a036f000d02616f0272512d53654b447e3820e133818f0b3ca039f094824e0e9d447514156955ac4524b952de4b7c4312078365210c36c075dd2c79b9afa6ebdb0b73762f488fa2a16f1e1d76ee5d3487b821d72d5caf87c646a)))) else (if page < 23 then (if page < 19 then (if page < 17 then (if page < 16 then 0x60f552f2c0dc3f06e5b1859f8f1f873d52428f54fb0de884153f13bb3c1d43b23e0b192208b0e438d4e0889e17385ba1df8ac9e444d4db85401ddfb6b8d4f571adf3672a1bd38b95f71758ddee42d422b8b69ded75894638af23558b99fa189a1b3670fa26770ce44b8b19c348b15b2e else 0x17c573b4469f3a63b61d3353183f64291ae5b7c90709347a53c0a5f308413db539836a0da5bd1640481d3089fdc60b881766725f64cf9833610229a62008c122ec4536e59b1b029583e631116e488160e5f217595d6916f41517c963b989252e93c248856fd60ecfda5ce573a08f1832) else (if page < 18 then 0x28213fc66105e914e45532534c797b55982412a0e94d10064122928d12784443734dbd42444c90ea8d6c3c80c31535184e307d3f0308c45a33ecdcb539d0a53cbd41252d17df7805ba21b99af67a412728b7d98a4c10f7b640a1a535365ef3c048183cb54f264c552529ed5303869b65 else 0x4274f6575b8d017801d527855e79641cdae1b3434d4b88da37b6118f09152242be81f80b251721c18dc207048d60900a734348c134f44bef4a710cc37d48cf299178143512dd239540c2b994ff50e884d34ad4ec53b844b5db1bd5352df6f4124d4878ad622432cf6d2298a1a85a0117)) else (if page < 21 then (if page < 20 then 0x6e5d3166e6dbab7e7e22650ae42d6bfe07e66b239f28d22293e091c82341925921412f9211b1951221f4833622882fd31982de2c78bf077a41dd862786daac30d819e7c7207179f1e196ec087490ad33f4bec42f78b211f4ce5d2b3c883af85814cc4ad92b937b02496b50da237a5658 else 0x6c24d3a20a630a2bb8bed82f0c11882d3a902264831cfc36d5b5c2ed22b583c8cf0d8c49843b13635e96660c8bd6214a6c14e894756185f22808cf52f98e963a5cc58315e21d678a05c81c9bd25281305269d96d5e453d38b0dad645c108366743a273bc7cf57ed314789c8421f09b9c) else (if page < 22 then 0x372212f6f85e2d6ad17ca2995e723d848e979348c3630dcdf7ea52fa4c5630b6b91313788d7bf279dcb42f2d78945612fc3559b805e41ddd7ea93ed50250b48611d5572a94375545e3320d039276a03a381cdb0522f235e28193ef8bfd98c88e53ec71c13fa04ae07d835a25e8d62169 else 0x2a3473a72108af0319c7f5949c9f6709bae7859d3a5341dd87a61cf44f5124530862ac83d422a6981621528da766961ca99069c2669794b60159a5d367da5c0155d29259d8b968e1dc167d9b266fb9a347481bf06969b2768d879768eda35749d9d74fa967f5489562610a3445581137))) else (if page < 27 then (if page < 25 then (if page < 24 then 0xe38a67042d6172b490b18d263216989ea828954014ffd670694e02a0ec1a52338924b1c248be7b6548683191a176e9e7f5890a3259c5d447591b836db1f4528e94eb503508f5015181635d9b57b8197d6b6554633a0bdc4d2e478378c48b495d44d0e25c2b435d30e3441b9d6ed9cd3 else 0x91e611b64a1c3101984f46865a0b29613d53724d653838df43789564493cd732154a69282ca6e301cda65e7143e77159bd1ab8aa720ad17a305c3bc74b439437c0a1935b51740c1d4c10908d2c4f693de6a0ddc638114300514a74110539b2130f8650c54d989ce3297084a230e5c1d9) else (if page < 26 then 0x6a493024c1ddbf52cca763ff1a5133b0ce71a99fdd7209e432ab9099662d9896441911084c64918e1a1179ce3008bf85a94c2deba34bca4579d1eb136757c66184b0b6a899805f1412d20914da44d5a61698cd4a596d2124cc1a1a4bfdbd9736da284c60aec74d822277cd54a50bd9f8 else 0x5945e7858b4b537a0029f73599da8c88dce7d10d1966d021954810d52490dbb2a2d54f2a1cfe17f6615a7b4852b3490948854824c6a81dd37e45f317fb14f748c4f7a8b30a932a6990f1298d6e8b6d31c4c199df90f97a459b4da0092e2bf74e14a558643645de1296357891c619c39c)) else (if page < 29 then (if page < 28 then 0x8235aa3879a3fd7325e617981f4377d0e1d7a6a4737fa9f9b86eda2d92362536aaa41c8585ce6885a21568add4969f1a7e8fddf068411973876640366564778fe20689011b3990be1a1883e41891d8b0a4f207432d3e1817adc5464d5d11e33f0d046db5de873d45148c3dde736a9633 else 0x6b45a6768899214e9da1e817a2518d195265e792ac4cd8d4f0e75b0d2bd52fd89f1a547939deb4634e736435e6850e4e1f7974fe44efda9f7599df08a417a368997978d91a9d6a717ae5e4e30569e9a9b84aa1fa8c7d7af791da2f7cb1f5e7ce1a975eada3168b9d6c68b1a996a1d796) else (if page < 30 then 0x1b5d8396258ff92d2cff044656dd1b70f537f8df51000634a43e94427989cbb246e25267dd66508a1b528d161d04ac1a554ac5d1a2158e656ca1d68526daf06c95a5f676da057a9dd7272897840e99a887475d4268817c074a9dc46849a147479a4a8991a687491d1c686d9fe2380f0a else 0x25fc09540ac42989272cdc6d66909bbd0ad63661c6d0486501da29770fc248e856b)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 15 then (if page < 7 then (if page < 3 then (if page < 1 then 0x593132d47120a4663919b5f39d87092cbf10889b6214505092d64d374c78a6f6c2a0344cad2524c9553f5f85255463533912292c936d8d434ccde01306c3ba46517c9145c54b4b41bfb1498d654c98dba0df168d28b006330597f96508a91217628855c94904d197f517e57fa2d257f8 else (if page < 2 then 0x99a134299a096c8d14d5599a266899a0525889a6685a19af399a1acc56091877b154e159097cf99a1c0a99a085b346639a99a1a517e117d8621cfdf99a0e0b6cca6685fddb8399a266899a141699a266899a266835d40014a854017b69e6c8105a5a35c8dbb5e49a594fca23869a1379 else 0x99a266899a1dbe99a266899a266855e17c099a26686b8666899a1e4599a2668303266859357c26e01af899a26685a166685f55e8599a26683751e485a2203399a26685a5980c4cddaec99a266877b5dc7772666899a0d8f461632b4cee6684cb132970aa6686bb532399a26686ac021a)) else (if page < 5 then (if page < 4 then 0x99a266899a266899a266899a266899a266899a266899a266899a266899a223699a266899a266899a266899a266899a266899a266899a26685f7e66899a266899a1ea450a666899a266899a266899a21ca99a26685f7a66899a266899a266899a17e099a26686ba666899a266899a2668 else 0x99a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a2668) else (if page < 6 then 0x99a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a2668 else 0x99a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a2668))) else (if page < 11 then (if page < 9 then (if page < 8 then 0x99a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a2668 else 0x99a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a2668) else (if page < 10 then 0x99a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a2668 else 0x99a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a2668)) else (if page < 13 then (if page < 12 then 0x99a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a2668 else 0x99a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a2668) else (if page < 14 then 0x99a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a2668 else 0x99a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a2668)))) else (if page < 23 then (if page < 19 then (if page < 17 then (if page < 16 then 0x99a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a2668 else 0x99a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a2668) else (if page < 18 then 0x99a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a2668 else 0x99a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a2668)) else (if page < 21 then (if page < 20 then 0x99a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a2668 else 0x99a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a2668) else (if page < 22 then 0x99a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a2668 else 0x99a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a2668))) else (if page < 27 then (if page < 25 then (if page < 24 then 0x99a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a2668 else 0x99a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a2668) else (if page < 26 then 0x99a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a2668 else 0x99a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a2668)) else (if page < 29 then (if page < 28 then 0x99a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a2668 else 0x99a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a2668) else (if page < 30 then 0x99a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a266899a2668 else 0x266899a266899a266899a266899a266899a266899a266899a266899a266899a2668)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 15 then (if page < 7 then (if page < 3 then (if page < 1 then (0x9d02e80f403e01e00ec06402a9d02e80f403e01e00ec06401abb03d80ec0577603b015806eec07e03b015cdc2533708fcdc23b3708ccd80ec03e01c00dc06402600b4d816c03e01c00dc06402600b4d816c07601f00e006e0320135b81dc06e017b703b80dc04f6e037013805edc07e037013f102080c4023c4082031014c101880a4023c4082031016c101880b40230406202d014f102080c405f0406202f008c101880bc053c406202f016e202f0168046080c405e02d9784a65a1299684765a119da03101680af580ec05e02bd603b01680afb01680ac017d80bc05a02b948477480a404e025dc05e027003e7014809c00fb80a404e007dc05e029013e101080640231f08efe01f00d805e3a119b603b00f806ed80ec03a01bec03a01b005db00f8074037d807c03a01bb202100c8056100c80540130806402e015ae03700f805f700f805c00f5c03e01900bee01f00c805fe01900b801e780bc02200f9202900c8026900c804401348064012007,0xb7c0b180ab40a850a560a270a1109fb09e509cf096b090708a308740845081607e707b9078b075d072f070106d306a506770649061b05ee05c005aa0594057e0568053a050c04de04b10484046e0440041303e503b8038b035d0347031a030402d602a8027b024d022001f201c50198016a013d010f00e200b60088005a002d0000) else (if page < 2 then (0xb084670817c0b2051fe06102f807ff81840be04fc205f02b807f0817c0b601ffa05d0268077e81840ba01dc205d0268077e81840ba04dfa06102e8157081740b601dfa06102e816f081740b604df206102c806708164092019f206102c8127c81840b2055c205902b8067c81840b2057e2061028804708144092011e206102881270814409a011e206102881370814409e011e2061028813e8813c09600fa204d02280376814409a045ba051026812e88134096045e20690288127081640a2049a2049022802748144092045a20490238117140aa04d022e2812408a005c5032812408b8a05502481168213ba084de8212fa084b682129a0847e8211da084668008002080f8078038018008304102041018e08104072031c102080f40638204101f80c7f80fc076037fe04101f807ff810407e0378203f01b807ff810407e03b8203f01d807e080fc0760379d847e761199d02e807c03c01d80c805401a,0xaec0ad60aa80a7a0a4c0a1e09f009c2099409660938090a08dc08ae08800852082407f607c8079a076c073e071006e206b406860658062a05fc05ce05a005720544051604e804ba048c045e042f040003d103a2038c03760360034a0334031e030802f2028e025f0230020101d201a401760148011a00ec00be0090007a00640000) else (0xbe8506fa13bbe84defa12fbe84b6fa129be847efa11dbe8466fa111fe07b03580eff81ec0d605bfa07b02d80efe81ec0d603bfe07d03d80eff81f40f605bfe07d03d81aef2161bc8526f2141bc84def211fbc8467c81dc0d2059fe07702b80dff81dc0ce037f207703380dff81e40ee037fe07903b815ff81e40ee067b88586e2141b884bee212dfe06f02780bfe81b409a02de206d02680b7e81c40da02dfa0710368137881b40ca02dfa0710368197e81b40d602de206d03580b7881b40d604dfa07103681aed214bf206902480a7881a4092029f207103480a7c81c40d2049f206903280a7881a40ca049f20710348197c81a40ce029f20690338127881a40ce029f2071034819ec2141b084eec2137b084b6c2129b0847ec211d,0x8e008ca08b4089e08880872085c08460830081a080407d607a8077a074c071e06f006c206ac06960680066a0654063e061005e205b405860558052a04fc04e604d004ba04a404760448041a03ec03be039003620334030602d802aa029402660238020a01dc01ae01800152012400f600c8009a0084006e00580042002c00160000))) else (if page < 5 then (if page < 4 then (0x1c20c1050824704142099048e0828413a091c1050827c123ba09d04a8236ec13e09b045dd827c13a09bd705b827c12f6e09f04b821f5c16e09904bdb826412e087d704f826412f6e09f04c825f44142091044e8824411a089d1050824411f9e0af04f823f3c15e08f045e782bc12208fcf04f824411f5e09f048823ebc12208f045ee833413a08dd1066824411b9a0ad04e82373413a08d042e682b412208dcd04e824411b5a09d04882373412208d045d6824411a08b9d0488234117b20c904c822724152099044e482a4122089c904c824411352099048822724132089042d48264112085c9048822410f52091044821e64122089043c081e40c20418103c81c40830207d0308106040fa079030c081fc0c20418103f81c40830207f03e81e6fe17dbf85e6fe161bf8506fe13bbf84defe12fbf84b6fe11fbf8476fe119fe07b03b817efa179be85c6fa161,0xa610a320a0309d409a509760947091808e908ba088b085c082d07fe07cf07a007710742071306e406b506860657062805f905ca059b056c053d050e04df04b004810452042303f403c5039603670338030902da02ab027c024d021e01ef01c001910162014c01360120010a00f400de00c800b2009c008600700042002c00160000) else (0x3b41a20cd062ee834419a0c5cd065831411bda0cd0658317ac1b60cf065e7833419608be90648314113a20c90628227a41a20c9062ec832418e0c5d1064831c18bca0c504281175418a085022f2835418a045d5066831408baa0c90628116000c105f02f01700b00504041820a1020c041820b9020e082e414204180830417a041c105e82840830106082fc083820bf05081070417e0b9020e082fc17a041ff06082fc15f820bf057827f0417e0b7057ff830417e0bbc105f82ec15ff40be05e02ec1640aa04d5f02f01760b20550268075f40be05e02ec1640aa01d7d82ec15609bf605f02e016e0b2053025bd817c0b805b82c814c036f605f02e016e0a604b00dbdc16e09701bfb82dc14e037b7053825c06f6e0b3053825fdc1720b701be082c415e091ef05f82bc14f7e0af053823efc15e0ab047f782bc1560a7af055829c11fde0b105782afac1760af055dd82bc15608beb05782b41575e0ad055822eec15e0ad055d882a414a089b1054829c113620a905382979c15e0a7043f382dc15e0a7b7057829c10fce0af054829ebc1520a7043db82bc1520a7,0xcd60ca70c780c490c1a0beb0bbc0b8d0b5e0b2f0b000ad10aa20a730a440a1509e6098f095f092f090008d008a108710842081307e407b507860757072806f906a3064d05f705c80572051c04c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000)) else (if page < 6 then (0x8083fc1c20c18083fc1e20c18083fc1fa0c1ff07d83bc1bf0107f83ec1dffe0fb06d82eff41f60eb05dff83f41f60bb8083e41ea0d98083e41ee0d9ff07b835c16ffe0f707382dffc1ee0e706bff83e41ee0b78083c41d20d1f107683a41a30107883bc1a30107f83c41dffe0ef06782bfc41de0cf057ff83c41de0aff1077839c19ffa0ed06682b7c41da0cd056fe83c41da0adfd07883b419bfa0ed07582b7c41da0eb056fe83c41da0ebf90748324153e20e906482a7e41e20e9054fc83c41d20c9f9074839c153e20e907382a7c41d20e7064fe837419a09dfd06e836c13bfa0dd06d8337e41b20c904cf08364192099f90708364193e20e10688247c41a20c9048f08344192091f10708344193e20d10668247841a20cd048f883841a20cdf1068833c123c20d106782474419e0c9048f0834419e0c9d10678334123e20d10678337841a20cf066ef034019e0ca063023809ddc0d0067832818c08e0277703781a00cf065023809ddc0de068033c18c08e02777037819e0ca063023809dda0cd06282377419a0c5046e8833418a08d,0xc8c0c5c0c2c0bfc0bcd0b9d0b6e0b3f0b100ae00ab00a810a520a2309f409c4099509650935090608d708a80879084a081b07ec07bd078e075f0730070106d206a306740645061605e705b80589055a052b04fc04cd049e046f0440041103e203b303840355032602f702c80299026a023b01e5018f013900e3008d005e002f0000) else (0x33813c09002700780219809e048013003c010c804f024009001e00860027812004000f0042b013c09001600780213c0900118078021e009c04801c0038010ae04c024005c01800854026012002800c0043c012007000980427812001e00980438a0c4e2811202081ff03ffe81f7ec0f7f2079f703bfa81d7c40e3de06fed036f581afa40d3ce067e5032f081877c0bfba05dd902cea8157440a39a04dc9024df80fef407b66033b1018d780beb405b5602ba9014d3809e9404b3e01f9d00ecd806e640332e0179500ac880463c01f1a00d8b005c480261c00f0a0058083c41c20c18083e41c20c18083e41e20c18083f41c20c18083f41e20c18083f41f20c1,0x7fa07b10768071f06d6068d0651060805bf0576053a04fe04e804d204bc04a70492047d04680453043e0429041403ff03ea03d503c003ab03960381036c03570342032d0318030302ee02d902c402af029a02850270025b02460231021c020701f201dd01c801b3019e01890174015f014a0135012000f000c00090006000300000)))) else (if page < 11 then (if page < 9 then (if page < 8 then (0x38019c0a803001380519c0cc0540138098028f006402a00e004801467032015004e02400a3301900a802601200519c0ba0540138074028ce05b02a009c0360146702b015004e01600a2b81580a801700b0051f80f003e01c0047e00ce03801380479c0c802701200479c0ac02700b00479c0a802700a0047fc0f004f01f80e001efc07802780f807000f78038013c070030007bc019c09e038013803de00cc04f01c009801ef006402780e004800f7802b013c070016007b3815809e02700b003d900ac04f012005801ef005402780e002800f6702a013c04e014007bc013c070011807bf81e009c03f01c0039f80f004e01f00e001cf807802700f007000e7802700e607000e7803801380700300073c019c09c0380138039e00ac04e01c005801cce056027009c02c00e6702a013804e01400733015009c02600a0039e009c038008c039e009e04e01c003c01cfc07802600f807000c7803801300700300063c019c09803801380319c0cc04c0138098018f005702600e002e00c6002b813004001700633815809802700b0031800ac04c0100058018ce054026009c02800c78027813007000f0063c01380980380070031f80f003e01c0027e00ce03801380279c0c802701200279c0a802700a0027f80f004801f00e0010f007002400e00600087803381200700270043c01980900380130021e0090038008c021fc09e04801f803c010fc04f02400f801e0087c027812007800f00427812007300f0043c013c0900380078021c009e048018003c010,0x118a114110f810af1066101d0fd40f8b0f420ef90ebd0e810e450e090dcd0d840d3b0cf20ca90c600c170bce0b850b3c0af30aaa0a6e0a2509dc09930957090e08c5087c083307ea07a10765071c06d3068a064105f805af0566051d04d4048b044203f903bd03810345030902c00277022e01e501a90160011700ce009200490000) else (0x82039014f901c80df901b80a6080e406fd402b28057d00af2015ea033ec06e033b404a005b40520259c04754032015c805400bd00c8056b00d802e5803c0175803c017b007802fc0120078a025002c50048017a01cb7f81f80f003f01f00e1fc0f007001f80e0060fc07803800f80700307c03c01c00780380183f81e00ce03f01c009df80f006701f00e004ef006701cc0e004efe07003380fc06002778038019c070030013bf819c0cc03f0138099f80ce06601f009c04cf806703300f004e0266703300e604e02678033819807002701338019c0cc0300138099fc0ce06401f809c048f806703200f004e02478033819007002701238019c0c80300138091e00cc06401c0098048ce066032009c04c02478033817407002700ebc019c0b6038013806df80f005701f00e002ef007002b80e006001766032015c04c02400bbc01c00ac0380180059fc0ce05601f809c02cf806702b00f004e01678033815807002700b38019c0ac03001380599c0cc056013809802cce06402b009c04801666032015804c02400b3381740ac02700e80599c0b6056013806c02cce05702b009c02e01678038015007003000a3f819c0a803f0138051e00ce05401c009c028,0xdfc0ddb0dba0d9a0d790d650d520d3f0d2c0d180cf80cd80cb80ca50c840c650c460c260c050be50bc60ba80b870b660b4e0b050abc0a730a2a09e10998095c091308ca0881083807ef07b3076a072106d8068f064605fd05b4056b052204d90490044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000)) else (if page < 10 then (0x3d416766095b3052de82ceec16e0b3ad0528217941520a5ad05482975413a0959d04a82166412a0859d04c8256ac13608bcb047822eac11e08b9b047822f2c11a08bab046822e6c11a08ba7047821e5c11e087c7044821e9c11208797044821e3c112087c505282171412a085c5046821714112085a504482162c10f16085fa075032f903a8197e81e40ebdc0e7ac09602bde06b015fb03781af781b40d7bc0ce027d2067013f7034819f781a40cfa40ca025da069032eb011f3035eb033db025806ef816c037ec0be05bba05b00ddf02b811ec815c02f5408a015ea055022dd02a8117e810407b0407a01d8203d016c101e80efc810407304072019,0x7de07c907b4079f078a076807460724070206e006be069c067a06580636061405f205d005ae058c056a05480526050404e204c0049e047c045a04380416040103ec03cb03aa0389037503540333031202f102d002af028e026d024c022b0217020301ef01ce01ad018c016b014a0129010800e700c600a500840063004200210000) else (0x2f007903b01d00e205801c5800f207103081780b00500105f810007f03d01d80bc03eb802000e206c0340140061bc0be050027c134096e28134093f20f5072fe83e41ebf60eb055f783ac157de0eb065fd83bc1d7da0eb055f683ac197f60ed075f783b41d7ce0c7053f7839c14fee0ef073f4839c14fd20e7063f783a41cfca0c5052fa839418bda0e5062f4839418bd60e7eb072f383977c1b60cbdd06d826fec1ba0dbdf06e836fdc1be0d7df06b831fdc1b20d7f506a8317741aa0c5d906a8257641aa0c5dd06c83576c1abae0d5e406a03301900c50427e830417b820bd04ee082f415bfa0bd05dde82ec15b820bd05dfc8304173820b904ce082e4153f20b905be082e416fe80bc05c02c8148094f504afa82969412b7a095bd052fa82e6e412b7a0b9,0x92e08d70873081c07c5077c07590737071506f306d106af068d066b06490627060505e305c1059f057d055b0539051704f504d304b1049c048704720450042e040c03ea03c803a6038403620340031e02fc02da02c502b0026702450223020101df01bd019b017901570135011300f100a80093007e00690054003f002a00150000))) else (if page < 13 then (if page < 12 then (0x47c0e803c01c00c80480148c81d007803801900900294103a00f007003201200531b17e416c036c6c5f905700bafd174415802cbf45d105400a32f18d417403ae046ed0700183581a1c19c04eb5057f04e0073961c5c1cc066e5870307201938b1bb41c8064e046d906d016b6d1ac41a8054db06af06a0153581a1c19804ceac74107801c3ab1cb41d406ae8071707501aaaa022810800a00268832e8320091dac1f0078e28338081c502701038a0c0027710175c401d71016dc401b76b07f01fbb583f00f9ac0d13ab8d0fa20cbfa18cbb978c6f970c6b8d8bf78d0bf37e8ba77e0ba3698aff55010c08400300137018209d04d02663804501e008003a01a002c001c20c105f02f0160099e606b032018e0869d01e807c03c01d80a8035f80ed0738330159dc0be05802bc14c08efe07803bc1d40e60677141ca0cde283941931e02f016c07c03b010007c02dea0e805802a414d7004001c40d806102780c005fc50668327d01820bb05b82901297004001c40d006102780c005f0106082780f0070030007af00f807602000f807402c01400658010006102f01700a0020,0xcf30c9c0c450bee0bbc0b8a0b580b260af40ac20a900a5e0a2c09fa09c8099609640932090008ce089c086a082b07f907d407b1078e076b0755073f0729071306ee06c906b1069906810669065106390621060905f105d905c10582054604ef0498045c040503c903800337031402f1028d025101ed01ca0181011d00c600570000) else (0xeac70303e81b40cc02de807038003e81d00d603b01800b4049fc0f206102800dc03e019bc02000f2071033816006fe20e505b82bc1532c02680f006002d01500938a0b701bec02e014009904b0252000c105f02c013a099aa802f00f803c0090007f03e81b80d805e02d813407d0007e83e81e80cd06282f3880b3e282ec0777804001f40f207603400e2f816c0a004f826813008e045805b2015009804482181090007e83d01e20dc056ce817407a01f00ec05401a8003c41dc0e506282c3ab1c0c1c807903501a4053c50328137a01bb40d4066032702358f203301900c504acb80dc03e01b80c005e02a014f203501980c505482441130007c03841b80d40680320140098ed07582c015e0a60475b82bc152091042f702f81600af055023bb817c0af055029811d55001400600268033014009c04882381140880426482c01400910470232f00ec06e01f00e8064019a00c805802a01400980488230109a00c50580280122085b002000c205e02e012408a020ed610106081f00f1c406082fe800c0040010407c03b01c00c2e008003881b80d004d0185f010007d03a01b00b803cbf02000fe07a038819c07c037eac70303501980c93805c022009004001e00a0030012fc08003f81cc0dc03eb882000fa07a03880ec05e02d9601c40ca03b01780b70413a09a04c8233ab1c0c1c8071036819805bbb0d5f0007d03d01d00e206e03601a00780309802c011004802000d0050018009700b0054829011e087f1076039c1a00cf05802a7a81b40cc065822a1207202d01580a8012be81d007803801900900293b03a00f007003201200525e07401e00e006402400a4b40e803c01c00c8048014,0x133c12f012d81275122011c9118d1136111310ca108010410fd10f7a0f640f410eea0e7a0e310de70d900d460ced0cca0c8b0c730c370bd30b7d0b0c0ac30a870a3e09f509c30953090a08b5084507fc07980759073606d2067b062405c00581051204c80464041a03de0385036d02f00281023801e201a6015c010500ae00570000)) else (if page < 14 then (0x10007e83d01d80dc05e6702b813c08f045021ba01700b00548298111d00b805802a4148088ca055026811c08c045fd03b81d80eb06502abc01800b105702b01210007c83d81e80e805c4001f20f607a03601717c04001f40f406c02e7f83e81ec0ee06f02fa000ff07d03d81dc0be8003f41f40f407602f3e01c00d906b03501914a02d013809804b0055e010007903b01a00b1c00dd06d035019809cfc07003741b40d40667e03801ba0d406602734016009104702301117c0b005782a814c08eee05802bc1540a60477702f81600af055029a000f107703b01d00b0f107703b01d00d00587f03801be0da06b027a5806c01800b405400cd0058028012208e0446802c01400910470232c01400910470230111a00b005002441180888003c41d80e806802c2000f107703b01a00b08003c41dc0e806802c2000f907a03a01b00b8d805c02801320940444001fe0f6077037817d0007f83e81dc0de05f4001fe0fa07b037817d7c0a004f826812c08ede05f028013e09a0476402a012008904302131814c096047022010f700b00548298148088e805c02c01520a60527803a41cc0e406402a3e01d20e60720320151e00e006883381980c8fc07803b41d40e40667e03b41d40e406602b3b01780b00568290119d80bc05682a814808ccc056027011a08a0427803b41d40e406602b36018209d04c8223a81740ac055822a000fd07d03b01b90007c83a01aa0c505c714192085d620d503f81840bf55003e0110078012fc08003f81e80c205701f00defc08003f81d80c205b01f00ee3803b00f807403200c,0x122911df1196114d110410bb107210290fdf0f950f4b0f020eb80e6e0e250ddb0d910d480cff0cb60c6d0c240bdb0b920b480aff0ab60a6c0a2309da0991094808fe08b4086a082007d7078d074306f906b00667061e05d5058c054304fa04b10468041f03d6038d034402fb02b20276023a01fd01b301900151011200ae004a0000) else (0xd404e026012a084fc07c03d41c80d48003f81e80dc05e02080f80780380180082000f207603a01840bc05802800e00414103f81f40f407903080f80780378f017807c037010007c034019b002000e206102f013404001d8c01a409204501c00800320148c012407002000c8058029fe0e106082f01700af048d8010006102e015c0a00208e017007802000e8050017a00c906082a41400910474700fa061010007402800c84012005001000480180096803c01a40cc06402400a2a006002881380980480085200d0058028012408c008bc02000f207603a01600717c04001f40f407403600f2f808003e81e80e805c01e4b80dc03e01800bc04c00eb002000c205e02c01400416004001840bc05c02c0082c008003081700b00500104a00d003801800a404c0249601b007803001680a80492c01e00c005a02a01200325006801c00c00520240044a007003001480980480089601b007803001680900197804001e40e806802c00e2f008003c81d80e806801c5f810007f03b01b80bc03ebf02000fe07a037017807d1e02f00f804001f00d003ae008003881b80d80680185c010007103701a00a0030b802000e206e03601400611e01f008003e01a00b003a3005801c008003201600a47007802000e806802800c8e017007802000e80680291c02e00f004001d00a003220050018008002200c00476833418a0b0050024411d0007883b019e0af048e282f014009d04d0216dc15e0a905202441118a0bc05802b4154085f1066830415a0aa0464001fa0f407883ac1770007b83c41d80e70584001f20f607a0324171b00c105b827c1320888003f41e80dc06682b6dc14009d04c8258111c20be04f826812c08ef007783a81cc0ce0574600b002000c8058011b80bc050027412808cbc05002741340940467f03c01de0ea07302ba020fe07e03e01e00e0,0x152c14f014b4142a13ad133c12d81274121011b91163110c10b5105f10080fb10f5a0f030eac0e550dfe0da70d500cf90ca20c4b0bf40b9d0b460aef0a980a4109ea0993093c08e5088e083707e00789073206db0684062d05d6057f052904df0496044d040403bb0371032702dd0294024a020101b8016f012500dc0093004a0000))))) else (if page < 23 then (if page < 19 then (if page < 17 then (if page < 16 then (0xe046af06b81680a97c04001f40f407902e00f38a13a03d00f807803b01b806bb415c0ac055822a6c0b603b00f8070037019001f8a0cd042f101820419401c40ce03701800a40490007883b81a00cd06082b6f808003e81b00c205501e7d03c818409204500e8066f808003e81e40d806b01dc700b803c00f807403200c8e013407802000e80680297c04001f40e807103580efd81ce0be05b82c815203694012407003001480980497804001e40ec07402480e2fe07602f01600ae04600b5f40f405e02e016c09401abe81d00b805802a81100291d03d01780b805b025006a8207a03701b00d604a0155f80fe07d03b017808203b8003c41ca0cf06282c2000f907a03601920a9f907883b81d80c1054c001e20ee074034015bfa0f907b03c41d00b88003c41dc0c90548246f808003e81e80b8033e805c02c01520a4043e6032016c0a801b00a3b015e0ad0520274123e20e10628304122085be01fc0fa07902e00ef401600a004d8244117b00c906082a413a099d006082a41320910467382e01600a90520222000fd07d03e419a0bbe203e41920b00548267b817c0af05502a411db80cd0608274134091bc01f40f206102480a6300580208074032008ff07e83b81bc0c105df0833417809d04d02470416e0af05502a411daa0b605401040730007e83e81d80b9fd07c83a01b00c1ff07e83e419a0bbfd06a828013a09afe07b83981ac0b6e605b02a014e086ea05702b015608af807b83981ac0b6ba04f027013608afe07e03ec1d40dafe07d83a81b40bada04f027013608afc07d83a81b40bad605b027812e086,0x1254121511be115a111e10ba10971074101d0fc60f6f0f1a0ec30e6c0e150dbe0d680d110cba0c630c0c0bb50b5e0b070ab00a660a1c09d30989094008f608ac0863081a07d10788073e06f506ac0663061a05d00586053d04f404aa0460041703ce03850349030c02d002940258021c01e001a40168012c00f000b40078003c0000) else (0x2bf0240021a1c1e20e106881380998d01820b101700b3880db06082a813a099d620e00307c839419a0c9056f0235781fc0be05400ff0235781fc0c205f02a75638181fc0e206f03274037681f40da066016eb032e8714098048e046af0b0038010007d02d015004001d00bca0070030014808c0111802c00e0040019009f40376808f9f1bb6300380100064026008bf02000fe06e0358178076037be01fc0fa06c03081340771c030813407802000e80500190006102f014009a03c010007402800cf907882bc1520a404476a35781a80cc0648003081780b005001c008003201600a58010007f030816c0b002000eea83341760a004f82775783800c005a02b0153811abc027c08d5e073ed47039d02e80fe05d02d80f807803b0196b102d01580a9ac40fe06102f8153e41ec0e806a8324171c08d5e07903081680b30007d030816c0a003e01d808003e0168f017807c03b010007c03a0168f01fc0c203e010007c03400ee1058024411c08c0446ae0e282175895501a805400f80740360170026b106b81680a9d001c006a03301900c174c15802cbf60ae017637060010344833809da2419804cd5c0cc0265f805600b2fc02a0051ab819c04edb60e00306db06d016b2e02e80758d016c036c680ae01768606401235883581a805602a5fa05602a0058028d0e0ce0660138099ac019c0cc0270133811abc23006102d00dc04001900470235781680ac054,0x1062103d0ff10fb20f680f430f070ebb0e6f0e230dd70d980d0b0cc10c770c520c3a0bf00b8c0b350ad10a540a0b09cc094f08eb08a208560831080c07f407830751071206c9067d0600059c053804ef04ca0457042503d903b4038f036a0345032002fb02d602b1028c02670242021d01f801d301ae016f013000f100b2003f0000)) else (if page < 18 then (0x11c02e010403a01a00cde00fe07d03c812406fcfc1fc0f003f01c3a083c01200700085d204e0240038010ba409e048007802174813809800e0062d382a013c02800f7c835414009904b73f07e03c00f8070e820f005401c0051d00c105682a414d740b605980cb58955023c0d402f015007c02000f807401c004c004001b808203e01e00e006002f015003b0010007103701b00a004101f00f00700308003e81d00e206b01f00ec06002f0075b01780b003e01b809804001f00c803a000fa07a03a01840b805802800f00410007903a01a00c205e02c0140070020bc04a016e08003c819406e030014df816e08003f81e806e01f00b803f400f007003001680a80520260065d02000f404101d80dc06002a0104001f40f206701b80c00520248003e81d00b603e01d80a803b7e04001fc0fa07603700f8077ac41a807f03d81e40ee06402a5800fa07103081600a002000edf80fe07903881b80bc03e01bd8010007d03081780b002000ec780bc03e01d808003e01d00750010007102080dc05a02000ffd03a01c40c205e02680f00417c04001fc0fa07402680eef008003e81e40ce037014cb00e206b01d80c005a024bc02000fe07903a01a006fb60be05e02ec1640aa01d6ec03f817c0a804f80030417c0b80580274123c20cd058028012208e0447f03e818409a03b01800b4048011f405e02e01640ad04c8217880f9048f4037681fc0de064017fe83d01d60dc06682ef5883c00e17e81580a803881040632e03881ac07c03b01800bc04dac40d40660324001fc0fc07883a01a00ce06602c015c0acd6207f02f815003fd5cd63ac4047ac40272c03e81c407602f0168093ab1c0c2f808003e81c40cc05c01df5638181f40e206d0335f010007d03d01840aa03c8003e81b00c205502800f0040019be01f40f40740360184079c403f81f4041b00b70500264122087,0x155d151314c9148a144b140c13cd138e134f131312d412951259122a11901106107c0fff0f820f050e880e170da60d370cc70c640c010b9d0b370ad30a6f0a0b09a7094308e1088a083307dc0785072f06f00699064305d4057e055b050f04c604a1045503f103bf033402f502dd02c502ad025601e30197014000d0007900490000) else (0x3ab1c0c2e008003e81c40dc05001800a65006502280e00600290137b839c17c0b0057823b811abc2c008003081600a0045010007e000c105f02e015e09d048ec835c17c0a004f823a000c105f02e015a0a0048c001c20de06c0324182091eac70307303900cc0648003f81e80c2057028012407c0370104001f40f4074030816009a03c0100046f017007c03c010007c03a01a0070033ab1c0c2e00e403e81e40e206e02800c28208003881b80c205e0268114060020db05e02ec1640b1057828013e096eac7030e2050410007d03300c005bc40bc04601000790308080032008b704001fc0d604101d80dc06002f8003e81e80e806c01f00ec05401abc05801f008003e01900b0038011c00da06402600b805802b00571010007f03d019c06002f016cb80dc04f01f00dc05e029008ff03e81840aa05002480ec04155023005801b808003200a00471010007903a019c07c02900b7903881840bc049010006401100079038812406002901000665c07103380f806e03001780aaf811c04001f40b603b0100077f81f40f205e02481040760378003e81b00aa03b010007c03bf40e8071037018409a03c0184bc10007d03d01b006002d0155800fa071030815c09a0209b02d808203b01b809802d6004001840b805700f8067c019c07003501980c804e9701fc0ce03701800bc0557003e81c40dc06802800c38a13603b010407603700b5e010007f03c81d00b00378f01fc0ae037010007c0357c04001fc0fa07403600eef007903a01c40c204901c4700fa04d016808003a014bf02000fe07a02b80dc03f7c04001f40d806102d80eef808003e81d00c205b01dc780bc04101b807c03200ebe01f40f40710308137e41e20b00548290111abc1c007f02f815003fc407c832415a0a904cdfa2d383c015007001470235781840be05400ff403241820a90520246f007d03c81d80b00419601f40ca03001680aa5007903280c00520268c016008201d00c805a3005801b807c03a0198003fc1f20e505b82a65803001680a803a005,0x173e16be1667161e159e154714fe14a7145014041387130a128e120e1190112010ad103c0fcc0f5c0eed0e8b0e270dc30d610cfb0c970c350bd20b6e0b0a0aa80a4509e3097f092808d1087a082407cd0776071f06c80671061a05c3056c051504be0467041003c6037d033102e7029b024f020601bc0172012800de0094004a0000))) else (if page < 21 then (if page < 20 then (0x68030412208e04602231a02b8150041018f883401820a00488230111a00cd06082c013a09104468833418a0bc05002741350007883b81d80c906282c2000fa07a03c81d80d806801e00e35707141ab9a0bb050027c13a085e204001820a0ed60ec06e03040f8078d6065d0e283301910006102f014009a02d00e8066000f1072834018a0b09b02d80ec03e01d80e006e026c680c105f80d805d3605b01d807c037013005b58197438a065d5c1c5072eb032e871400b97c38a0e5d6065d0e28216f008003e81e40d005801c7883b01d00d006782c015fa20cd06282f01600ad0527883b81ca0d006282c3441920c505c02c01520a4c680ae0560104063920c505c02c01520a60527f03ec1de0da05d4001fa0f4078834419a0c505e7030bf05f02f00e403f81f40f207203201780a804101f00880252c028813408a03c01800b4053ac0cba1c502ac001c20dc06c03241400918003f41d80e4066032018a0bc04250010006102080f807003000ec600b00380100064028007f80700364190098ff07e830417c0b80580283f41e20e80668304123f20f106082f81780b80500247a01820a905202441116e08003c819407803701900c0052014d6065d0e28356740ba03781ac07c03c01d80cb3815c0ac0540138082031bc05802080f803e01d00c805801df20c906082a4148091e284001f20f006a82e01513605b01bc0ce03e01c00dc065b20c906282c01400910474a00de06701c00c00520249601b007803001680a40190007c83d81920c505c02c0153d00e046af0bf02000fe06e03201780a803e01ddc0100071032814008a030b802000e206e03281140616004001840bc0550228082000d004101f00f00600290130080011a00c5058024411c085bf82000e206e03081780920450180082c008003081540a004501077034019e0ca063030411c041,0x152714de149f144913f3139d134612d612b11268123811ec11ad114a1100109c105d10060fd40faf0f7d0f580f260ecf0e790e230dda0d840d450cef0cb30c4f0b810b1d0aeb0a940a2309bf0968092c08d6088d082a07e10764073206ce0678060905c00569050504af04580401039d030302ac025501fe0181013800ba00630000) else (0x30416c0b005702a410bc401f807e3004901b808003e01900a4001fa0f407583701793a05d00f807803b011806a3805502280ec04001f00ef4030416e0af0548293e81e40e206102480e004001df907883b81d80e806082bfd817c0b7053025806d740aa811e05d827413603e0100058022004d6065d0e28396fd02b015004101880463805c020808003a0140067141e00e503801300913a05d00f807803b01900340171802c015407002000c805b5883e00c205a02c8153880ff05ff903081780b005002080f807803001075638181bc0c804f017c001c40dc06c02800f005a0290065000f206102080f80780300106c030416e09f04c825358840418207e0384780c205e01f00ec03e01d00b5d0060828012808803c81840b374012006e028013c07c03701780a4040019ba010006082f81700ad00e0042e8037018208c00e00631a02d813c04101fdd00480042e8026003174013c01eba009c00e5d02d3808ae916a40456a413c02200f5d22d3827804401e8003e41e20e806c03401700b0bb04f826c10c084e106a830413ff20e106082f81780b00507c03c01c80c805c02c01520a40447f03f01b40be05e02ec16409a04580eb8a0cc06402b815007102080c6fd03601820ac05002500e204101880632e87141fc0d503881bf8a0fe067033019007e02765d06603200fe07d03c817808203b01bc001fc0fd07a037c1b80c105d7802c415c0a50480216000fa07a03280ec06002f016cb80fe06b01d80dc06002f014eb1039c001c40dc05002680f006002d0120033f41d80db068033c19a08c9d02e807c03c01d80a8027fe0fd06082dc140040bf00ac0540104063c80d406603141820a905302901230006102f01700a003c01000740340148f017807c02000f804f4019e0af0568244118088,0x147a1431140e13b7136d131612bf1276121411be117510e810b6106a10130fc90f650f0e0ec20e9f0e230dd70d670d030cba0c7b0c170bb10b240abe0a720a330a0e09e909c4099f097a0955092308e408800844081507bf074f06d2066e05ee05a2054b04cb0467041e03bb0357033f02c2026c021501cc018d011d00a000560000)) else (if page < 22 then (0x2000fa07a03a01840bc05c02481140780208003f01e20ee073834418a0b005602a79c1920b805802bc152088f907883901a80cc06282a4148091f907883a41a80cc06282138a0ff07c813b8811e030816c03e019e20304160091bf45d105602a004bc409b01a40ce03e01c005bfc19e0be05802bc1540918003e81d00c205b01f00ec04001f00b6af07001a80cc0640307883ac19a0c105782b4119c507d02f81780bb055026bc019c0a80480138082031c6c5d105702a00820318003f41f20eb06e02f3141780ba050027813a094042f141e00e505602a0082031d906b03501900c105082472e871419c0cc064013b8a0ce066032013004e00c6d82f014009d04a02338a0ce066032013804e00e7141e00ce06603200e004ee283381980c80560138059e00ce05702b009c041018f020e2833819806102f807f7817c0a004f826810fc507f033814207e0274001f20d106483141700a004c8247880fa05782b41357e03f81e80f206102f00f806f7803e81e40ec06102c00df5881c40d406902280a79418a0bc05802b4155dc0c105802bc15409f0476082b41540a40488232f008003c81d80ca04501c5f80fe07a03c81d80dc04101f7a83c41d00a90530246fa0b704001e40e805801e00dc06402000c80523806102d80ec04001d0067101820ae05602a01400908003881a00c204d01e00c005a0240067101820b00506282e01600a90530217811abc23c06102a00f807601f00e805bf41f20f607403063804d01d808003a01a00cc001fc0f207403701a00bc03e01bc001fa0e506e0314179c0c1e0070fd07883b81d00d00584001fc0f407903a01780b003e01bf101b60be050027412808bd6214103e81e40c205a02080df8a04d002f101e20c10507203141580a8052c001fc0f907a03a01cc0b805b7e83e81e20ec06e0307e41e20d506283041700a9,0x153614ac142e13d81368131212e212981268122911d2117c10ff10b3105d10060fb00f640f1a0eb70e600e0a0dbe0d670d1e0cc70c700c190bc30b6a0b210ad70a660a2909c5096e092208d90883083a07e3077f0736069e064705f00573054304fa047a043e03e70377032d030802bf024f01f80192016f013f0103009f00560000) else (0x7102f011804001e40d00610100066e008003881b00d00610180047880fa05e02bc13a08b8003c81a00c205e0280080032016aa8136067832416c08e04402100fe07901d80dc009b80cd05e028013e09d045f1419a0c1050027c1320910438107f41c00ce066030417c0bc05c02c01400910470233b583e41820be05802800f9a00c5058028013e0910444001820bc05c02dc15e0a0048ed82f814009f04b023b5885f82f80f004001fc0fa06601f00ef5418a0b80548280132091d806482a414009904a6c02e014009904a023c11b7e03f81f40f205e02080ec06f7e04001fc0f205e02780dc05fac42c00f804001840bc0500100077e41ec0f40788360171c507c839c17c0b805b82c814d18030812408201d00c8023c41dc0d005f02bc1400910425e00fe07d03c81840ae041eb06d82f817608b01d6e02ec16e0a90500274132084e406a033c18a0b00548280122084d006783141600a00488233ec1be0d606a6c02e014009904a0234115dc0d005f02c015e0a00488213b818a0be05d82c015e0ad01d5d004c00dc04401700500133c19a0b00568280122084fc07c83c018204101800833c1920b00568280122084afc03700c805c014004d006482c015a0a0048823ae8030414201e00c6b006702780fe06102fd7827c11e084d4067830417c09f04b02477817c0a004f8258112084ad048823410d8a0a904882281133e09104782134019a0b0050026412208ec90548228113e20cf06682a41400910426682b411a086cf048823c1095f8aaa012cf057823c1095e09104782134019a0b0054828012208e8a04302135885f810007f03701900bc05401f00df2f8304083ac42f80d403f81f40f207703201840a803cd6217e04001fc0fa06e03201780a803ed621c507c81840be054fd07c83441920c5060eb10bf035010007f03c81b80c805e02a00fae816c0ac04f010407e02c,0x1583151214ae146413f4134d12f7128611e21189113310cf108610060fb00f670f110ead0e490dd60d8d0d290cd20c6f0c180bcf0b6c0afc0aa60a770a2109be095b090208ac0856080007b4075e071f06d306a4064e05f805c9058d055e050804d9048304540425040003d103a2034c032a02aa028501f80178012c00e300560000)))) else (if page < 27 then (if page < 25 then (if page < 24 then (0x80030816c0a003c00f80740190007902480c0052024010006630037014808003e019002df00fa074038818409a041bc02000f207603a01840337003c81c40dc05002080a6000fd07c83bc1c80c9060c001fe0fd072035019e0beff072030415e0a90488213fc1f60db05e028013a0948e018409a02d01000740337804001fc0f206102a80def008003f81e40b005501bed830417c0bb05902a8083920c105782b413a0910424001fc0e106a831414009e9601f409a03001680a40199e0cd06082a413a0910427802780e006a033019003d7e03f81f40c204f01d80be5c07f02780dc05e029008c780fe06101d807c03a016ff06d82ec14009f04b6703301900ba02700ebb01760b005782b41497c03e81e40c204d016ee02b414009d04a0247c41c20dc06c03041237c03e81e40d805c020c600c20490148074033f40c105d82dc154041db06082dc13e09904777030416e0af054823b880f605c02a413e087cf06482bc152096043f101b80d806082741331c030816c07601d00cdf00fe07d03081540777803f81f40f205801bf1025c07103580bc0537803e81e40c205701bf1025c07103380bc05bd041e00e003801839f83f81f007e03c7101ec0af054825b9f83e01e00780385b827c132091042fe02b013804101ed5507802780e001eaaa0f004e01c00395105900e806c033fb07b83bc1c9c08d5e16006a02000fa06102f01400920450104b80fe04f01f00c005e02a00771007e02fbc02000f207603681940710006102f01700a002000e8068019dc0ea05802bc1580a6047022a740ba03f81f407c03b01900aafc02b0120041018cb80dc04f01f00bc05402600ff8833c15e09104602230416e09f04c8250111760b005782b414808c,0x13d41371130e12b71260120911b2115b110410ae105810010faa0f530efd0ea70e500df90da30d4d0cf60c9f0c480bff0bb60b6d0b230ada0a910a4709fd09b4096b092208d8088f084507fb07b10767071d06d30689064a060b05ce058f0553051704d80499045c042d0393032f030c02b5024501e2017e013f00db009200490000) else (0x38b1ac0cba1c50727e83e41ec0f007783141820b805465d0e283c00e006a0337503841bc0d406803301960c8050026011555023c05e01d80dc04001f0070012d4155412001200872035019e0cd064031c18a0b0050024411c084f107703b01b80d4068032818a0b005482301096c08002080f807803701900c004c01f00ceb032e87140fe07d03c817808203b01bfd03d01e40c205e028013408a03c0104001840bc04d022810407c02d014808381197438a16004001f40c205e028008358858010007903881840bc05002680835885800fe07d03081500a00490228083a01abc2fc07f03e81b80c806102a00fba01abc2fc07f03e81900c205401f00be000e206e028013408203e01c00b40416104001f40e8061026811404001d00a5e02300b704001e40b003701280800330006102f012408a03e01b807c034019a803f81e409204101800a40400198003e81e80c205e02800ec03e01df207103701840bc05002480c0041dc0cf064831412208e046822409d780b801f40f2071036019c0a0038e2838419a0b005682a0140098048f5639682f81760af04d01fc0fa07be204b823c07701800bc04001f008f903b01d00c204101f00f0060019c205c02b814007002000f80640290007f03e81e40ec06b01d80bc05b7c08e02000fa051026811404001dfa07903601ac0b605002681040190007083781920c506082c012208e8003081540a004501e008003a00cd6216004001f40c205e0280124041ac0cba1c502f00ec06e01f00e8066e80fe07d02080ec06e0300150083a01bb438808003f81f406002f016ee02800f806002f016808002200bfe07d03c81d80bc05802080f80770007903401840bc05001000640117e04001fc0f206e03080dc03f7e04001fc0f205e02d80ec06f7e04001fc0fa06e03380ec06fdc0de05f02c015e0a004f82138a0dd06682c01500a004c0246c007903881840b605802800835885040fa0790308154082038aa812c03600ec06002d006001aa010007902480c005202000cde02e00f807601f00e806401da80b7057828013e08e04380dbe81e409a041016808003a0149b02d80fe07901f00ec06e026d6214103e81e40b805802080e3f81f40ec07402f013408203bd6210007f83b81c80de05d82de000ff07e83b81c80de06a02fbac1820ae056829012208c0457d02d80f807602a01000740330007d03d015407802000e8033e81c40d003801680a4018008,0x1bb61b771b071abb1a3119be197f18e8185117c7174716cb164e15ce154e14ce144e13ce135112d3125511d8116810f8108910190fa80f370ec40e530de40d750d050c940c250bb40b440ad10a5e09ee097b090c089d082d07c907650701069e063a05d60570050a04a7044503e20380031c02b6025401ee018a012700c500620000)) else (if page < 26 then (0xe4066032018a0bc05c02c8148084bf40ac04801c4082031fe07802b012007e02080c78419209904b0247e81820bb05902bc15403afa07903081780a0049014808003374038a0dd05682a014009d0488210062028dc06783141600ad0500274122084e821c406082780fc07800f7101f80e0066030415c0a004f01c003dc40be83c013c08003c81c006002f014809803c011e203301820a004f82775819a0bb0500274117c406082a41237804001fc0f205501b80675785c01f008003881b80da04d01800a7b51bb41e0070ed46af07801c358871028207d03c81c40c9ac438817103e81e40e20648c00e006e02000f8064028008e205e023207d03c81900c201f00c80478807d03c81c40d606102d008803e019008f7033017c0b005782b012008d0424001fa0f107703901920c50580246000fd07d039418a0bc8003f41f40d506282f30415e0ad04801ec0e005b02080ec0217e015009002080c6000fd07d03801b40c505e026412bac41820bf05b02b00f206102d015008203b00feb105b01e40ea06101f00ec070037010007c0330007883b81ce0c905802479418a0bc05c02c8129dac1f20f407803b01c00d4066030413804101800835807141ca0ce02765d0e283940ab7402380c105082440b804100d72033c17c0b705802bc109ac438807e03e01c32e87141ca0ce02765d0e2833809c005c205e02b80f807002000f8068032014e406082bc1500a104882100e004d02080efc01c80c10578284122084038018409a04101d80b2000f107203141820be05e02e01600af054024410900078839019a0c805f02c015e0910427003380fe05f02a007f8a0cd05d82bc15a091020c601e00e006402b815009c04c01c005dc5066827c122031ee07203781a80cf066832018a0b0050024411c084f007002b815806002080c7a01600a90530223b01600ad0550233b81c80c105802bc15209f04702131b174415c0ac02080c6e8027013008003081780b605001e00800357c0ba055828013e09c04b023ae8046013809801c008002c008cd04f82741239781740ac02080f7b583f81f808003c81d80dc06802f00f8071900a80538260112084,0x18a0183017e4178e175216fc168d16001590153714b9141413ca1381135112fa127a1248121611bd1164110010820ff70f870f160ecc0e820e050dc60d550cbb0c210bca0b810ada0a9b0a690a0309ad096e092f08f0087407ea074606a1062305da0583050504c8042403ce0392035602e6029a020d01aa0144011500d600490000) else (0x4001e20e406803301900c105782a0122084020f883841a00cc0640314182091ed60e506a032018a0c104c02040c2041ba01c4066030403c01cf107603a01c20c1048df82e803a01820a40248064013d80c105802b414808cd0067832018a0c105802a012208c0430212000ff07d03b81a80cf05f4001f40e806c03081780b805801e0083880f506a830413a0999d01f40b603e01d80a803fdac3880c103f01e25003701800bc0520150045f010007d03d01e409a03cbf45d109602b015004d01e00c0055c406082780e006002000780380188003c81d80e806102f016009a0380106b10b002000fe06102f01680a002000cf1007bc08d5e16004001fc0c205002680800337e8ba20c105880b0051c408083f41820ad050027c13bc406082bc153b00c104e826412dc406002b813204001700700213605b01e40ae03b01c00dc03f7481aa09500e0063880b005782a6e804601780a004f026813008c01c00dc040008e406783041760af05682138809d04c8247681b20c904cf1019a0c90500274133ac0cd05d82b414009de0607d03d81980c803be806ed0e204b80f2077037019006002fe204b80dc03001780b404dfe0fd07a03b01b80bc05ddd00e20184042019d6217809403e01c007101c00c005202600ceb10e204bc0fa0790388193ab1ac43880f804001f40e807103200f806002f00765e31b17e41740b604001e80820300150083fc1fa0f40760304177fe0ef06781040638d815c0ac0388104063a00cf058028013a0910430212000f907b03a01b1dc0e406e835019e0cd062823809d820ad0548106020f907803040820300105d004f027013008002080f807003701800800110007f83f01ec0ee075035017c0bac105d827c13a0960477203041760b005782b411c03af007003381820810270106000f2061028013407802000e806402800cd0e0f007003381980510275d004f027013008002e010407c03c01d80c2d810007903b01a008203e01e00dc0600260105d004f026006e017e0465d0e281680ad74017409c04c00f807803b01900a803e00c,0x17af171716b4163415e8159f153914f01466140f1392134812f112b2125b12041191112010a31023100d0f8d0f410edd0ead0e710e0d0da90d6a0d3a0ca00c4a0c1a0beb0ba10b580b0c0a8c0a3509df09a0091308ba08130786073d070106b50652061505a50576051f0485041403cb036803120288022f01a2010b00cc008d0000))) else (if page < 29 then (if page < 28 then (0x4001f20e10678334141c80cf05f02ec1600af0427e83b41cc0ade203fc1f20e6072037819fbe0dc06b02f014009d0464001f20f1077034015a0918003e41e20cf0568247880f9066830413a099e2027c13a091e203f81f207d0107c83681a80b70500264129c407f83e41c3c4070827c13bf20da06c8267c419a0bb05b82bc15be20e405f02bc15208e0427c83c41d40e9ba05b02ce000f1074035019e0c50580213fc1c20df06a4001e20ee072034019a0b0054c001e20e406803341820ad0467f83bc1c80aff1077839015fdc0e405f02c015e0a904702135019e0be050027c13408ed406782f814009f04e82135019e0c105f027c13a084e106f835019fbe0dd06a025fa81c80b7054829fa0840418207e03901c3b41cc0cd056f883bc1c80cfeae072ff07883bc1c9fe0df06a033ffc1be0d404fff83bc1c80cfe2839819a0af055821bf41c20dd06b7783a41c80abef072033c15fb40d606a7503981c9c409d01b40d603e00d5e010007d03c81bc0ce03801bf100e2031008dd00e203fc18209d00f0073e41d40e9054f102020ff07b02c415e09f04b82578812e0540278120071034819005e01e008710067c403880c4059fc0f2071030816007c037018808003fac42c007903881840b0054028008003fc407b02f8152096043f083341600af04c8247341600af050026412208de2030015a09802000b8030010fd07d03d01d80e105e70833c1600ad04c8246000fe07903881840bc05801f00dc062020eac7030be02000fa07a03c81c40cc041,0x1187113d10e710b81061100b0fb40f6a0f200ef00eb30e5d0e2d0dfd0dce0d850d2f0d000cde0c7a0c4b0be70b830b540b250ac20a6c0a1609c009910962092608da08ab087c08640835080607d707a8075e072f070006d106af068d064305df05af0556052704b6042b041503e5036902e9029f02560200019c0153010a00800000) else (0x18a0b0050024411c085e407083501a20c50488213fc1a80c105f028013e09d04702132e871410a065c6c5f905f02e01640a604b00db781a80be050027c13208e04270837c18209ff407203501980c806282f01700b2fd07d03d01e20e606283075885f010007f03e81e80f206102b00f3e01dc0e907203681a00cf066032015008e046813b881400400104061ac426c0b602d016408a03e01c00dc065c08d0e0d0065031811c05f02a007f2f18d4ba00d4066032018a0c105b82c015a09c04c02100fe03c00f80338a0fc07c03501780b805902178a13a01f00f0076032015006afc0c103f81d80dc05e02080c6000ff072035019e0c105bf2035019e0c506082b413a09104278839c1c80be05b82bc154091fd07083781ae0d004c82475885c010007903881b80c805001800b6e80710120061010eb107f01c40de064e2030415e091e806ed0bc02000f20760350184092038ed61c4066830414009d04c8230041c406082b41237e03880c101600a2000f907883a81c80be05b82bc06dc80cf05f02c015e0ad0427f839017c0b005782a811d0007e83e41e00e607203801820be05c02d815009c048c001fa0f906f83501780b8f107683a41c80cf064831411c04ede06a02f81760a004f8238109fe0e406a033c192091042013b880ff07c8306000f107703501a00c506082a41090007883901a80cf0628304152084ee07203781a80d0067833411c04eaa80ee07203781a80d0067831411c0840274001fa0f406f83581a80bcd406782f814009f04c8212000f107703501a00c505802a4109e20be05b82bc1540a98003e41e20ef07403141700b6057ff83e81ec0e406a033c17dac0cba1c507703781a00cf047013b9819a0bc05802b4154091ee07202f816e0b00578238109c404f8274133c4070827c133c406e03681820a904e82679016e0af055829c109dc0e406f03501a00cf064823809ddc0e405f02ec1600af0470213b81c80c105f02bc15a08e0427141dc0cd05f02dc1600af0477703901820be05782a411c084e4067830417c0af05482135019e0be05b828013e084ee07203781a80cf064824410804e,0x1855180c17b61746171416ae164b161c15ac155614d6143213f513751302121a11b6115210ee109710270fc40f6e0eee0eaf0e700e400dc00d4d0d1d0cde0c6d0c170bc10b0f0ab80a4809e50982095208e1087008000773071c06c60655060c059b054504d2047c041903e903b90362031902a9024601e3017f011c00c600700000)) else (if page < 30 then (0x7022fd071018206001600a0042011d620e106c83240ac054e205f810007f03c81740b78d8ba21c406080b80517403880c104a00780397443880c103800b80518d8ba20c105880b8059ac0cba1c4050027413204c0247101f80f004801f00e0021008e362e883041620a80170097880c1057827c13bc4064830415e09f04cdd20e2030415e09f0480070021fa0f907603a01920c1b802000e206b03400c00577804001e40ec06102a80e2000ff07883841b20d006703301820b00570247880ff06082c41500a004e82641197401b00c1050027812803700bfe03e01c80d4066032018a0bc05c02cb2015009804b8224109aa0c10590290142041f206102080f80780300100074032008c105d02dc1600af0560238114087f9078839c1aa0c5060fe83d01e20dc06082b7e41e00d506082a0082030e407003681ac0cc06403141820af054827c122084f906a83041520410187203801b40d606082bc14c09f04b024411d5502380c105d828013e096047021008202d00e805304082021c105802bc1540a804f826412e08e0437141c80c105d82c015e0ad0476082f01760b2055027c10c08401d6b83141700a004c82171413a091046821bfc1c80d006082f815e0a00488213401900c105002741300910470218109a00cf064030414009d04c024411c08b0426f836c1780a004e8253401920c1056828013a091047ea02f81780a004f827413408e0466870e2833819806a033013a000e206e03601a00780300168090019a80cf06082dc14009f04278039c1c80e006a03141820a9050026412208ee283801a80c105b828013e0990477f83501820a004f826411c084d601c5067033019004e8003901c20de06a034018a0c1058028012208ee106f034019e0c505f02c014009f04c0247441700b705002741320910468213401600a004e826412208e0427203501a00c505802801320910477c03941c00d406403141820b605002741320910427f03e41e80e807303841820b6f107203501a20c50488213901a80d006282c014009d048823b901a80d106283041600a004e826412208efc07c03b81c80d4062830417c0bc05c02d81600af04a0238109980b005602801380990488238114084ed60fe07c02d810006e02f00f8070037019005bb51abc1e008003701a80a003801800a404c024,0x1a6319f019a4194d190118b51869181d17b7175316fa16bd1673160d15c4156d1516147e140d13a7132a12e11298121c11ac1163111a10c410200fd70f4d0ea60e840e070da30d330cea0cae0c3e0bc10b370aee0a8b0a1b09c2094508ef085807e70784073806a0061605a6054304d3042f03cc03760306027c01b10134009a0000) else (0x2e907101820af04c02400c202100e0042e887101820a003c81d00e005802a00e005a0240045d10e2030414007403801500700240100064009a20cba17806082dc13e09904a02000f207401c00a7880c1050026012807000f0070031c406082b814009403c81d00e006101c009c03c01ce203041400700300080023c4070030415e0a8050027c1320960480213801b40c806082f816e0af050027c1320960446ec2aa071018203001780b40400190088038015c40bc8307a01bb4aa81c409704b006002f0168046e8871018209103800a35881e40e206a034f101fa0c10500274132090d625d02aae360e2030416202e01600a3880c103880c405f7e83880c105880b0050010,0x82a07aa0703066905c2055104ac045503ca03330299027601f601aa016b011400ef009600590000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1939 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<9724 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6MidBank) i else 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000002000080000101000000000002000000000000000210010000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<9725 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<9725 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<9725 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<9725 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<9725 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<9725 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<9725 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<9725 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<9725 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<9725 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<9725 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<9725 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<9725 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<9725 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<9725 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<9725 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<9725 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<9725 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<9725 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<9725 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<9725 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<9725 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<9725 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<9725 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<9725 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<9725 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<9725 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val)<9725 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val)<9725 ∧ rawSeed (1792+i.val)=rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val)<9725 ∧ rawSeed (1856+i.val)=rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg30 : ∀ i : Fin 19, refAt (1920+i.val)<9725 ∧ rawSeed (1920+i.val)=rootMask (refAt (1920+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1939) : refAt i<9725 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<9725, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1939) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<9725, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1939
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x31f000bc2284002f05bd000bc16e4002f05b5000bc16c4002f05ad000bc2a8c002f0333000bc27b4002f0365000bc144c002f062d000bc1724002f05c7000bc170c002f04eb000bc3524002f0e03000bc0f04002f0007000bc005c00c30d550030c17cc00c300370030c011c00c308fb0030c2f4c00c30db50030c36a400c305770030c0bac00c30bbd05174011e01f2004785ca8011e03220b5c800bc1744002f09ed000bc0d94002f07f3000bc1714002f05c3000bc005c008f05bf0023c282c008f05c10023c03e4008f0bd70023c064416b9001782e28005e03ce0017870a8005e1512001784f68005e1e22001783168005e0b92001781b08005e0f4e001783808005e0ba6001785e98005e1b6a0017869f8005e16560712800ac2a24002b0e17000ac0dcc002b0a3b000ac16ac002b05af000ac16cc002b05b7000ac16ec002b0cdd000ac1854002b03c5000ac36ec002b05db000ac3854002b03c3000ac1714002b01e7000ac2284002b05bd000ac16e4002b05b5000ac16c4002b0aa3000ac0ccc002b09ed000ac0d94002b062d000ac171c002b05c3000ac0d74002b08ef000ac18bc002b0d67000ac30c4002b0d55000ac17d4002b032b000ac0054002f04eb000bc380c002f03c1000bc2f5c002f019105ec400560b8a001580f38005611de001584f6800560b920015828e800560a26001583328005614a2001585c1800561bd6001581588005605de001585e08005611520015826781ab200270a890009c2a8c002709ed0009c17240027051d0009c1714002705130009c18b4002706650009c0c6c00270ef70009c16ac002705af0009c16cc002705b70009c16ec002706150009c218400270013000ac3c74002b0015000bc2e94002f08a7000bc005c008f0a510023c079c008f0b830023c3794008f02ed0023c0ac4008f02ef0023c08e4008f09630023c1444008f020d0023c134c008f0a1903564005e13da001785448005e06360017877b8005e0b56001782d78005e0b66001782db8005e0b760017830a8005e10c20017800a8005e174a001781808005e114e0017866e8005e1ace001783178005e152a001780098005e1e3a0017800b8011e06920047823a8011e1142004782de8011e0b72004782da8011e1546004781998011e0b8e004781da8011e0706004786f88011e19da004781ed8011e06620047845583bca002b0a89000ac2a54002b031b000ac3bdc002b05ab000ac16bc002b05b3000ac16dc002b05bb000ac1854002b0013000ac3c74002b0017000ac3374002b0477000ac11c4002b08a1000ac16f4002b09ed000ac0d94002b0f11000ac1714002b0513000ac1fcc002b05c3000ac0054008f05bf0023c282c008f05c10023c0524008f092d0023c1f74008f03430023c174c008f0a510023c1ae4008f03b50023c06e41e11001783f98005e0bde0017870a8357a002b031b000ac3bdc002b0013000ac3c74002b0a89000ac2a54002b05ab000ac16bc002b05b3000ac16dc002b05bb000ac211c002b0dbb000ac176c002b0615000ac11dc002b0475000ac11c4002b09ed000ac0d94002b0f11000ac3564002b05c7000ac170c002b0baf000ac011c002b0801000ac20ec002b0ee1000ac1d04002b014b000ac0054002f0889000bc1fb4002f0165000bc12940ca1001582e1800560296001582e28005600ca0015854480056152a001582d5800560b5e001582d9800560b6e001582dd80056108e001586dd800560bb60015830a80056154600158199800561ab2001582e4800560b8e001580bb80056002a0017800b8018610da0061803d81d2a008f031b0023c3bdc008f00130023c3c74008f04770023c11d4008f04710023c2a24008f08a10023c16f4008f05b90023c16d4008f0aa30023c0ccc008f09ed0023c0d94008f0f110023c171c008f05c50023c170c008f091f0023c059c008f01750023c05ec008f00170023c0184008f00630023c0194008f0f1b0023c1d6c008f073f0023c0cc4008f03430023c2bb4008f0ef50023c3bcc008f0a510023c235c008f067b05ed4005e02f2001780ba8005e15120017854a8005e0b56001782d78005e0b66001782db8005e0b76001784238005e1b76001782ed8005e0c2a001785518005e0666001784f68005e06ca001787888005e0b8e001782e18005e002a0017833d8005e002e004783288011e1172004786d18011e1a6a0ef4800bc2a8c002f0333000bc27b4002f0365000bc171c002f0909000bc285c1de9001582d5800560b5e001582d980056151200158450800560b7a001582dc800560b6a001582d8800561546001581998005613da001581b2800561e22001582e2800561aaa001582fa800561de60015878f800561c8e0015867580e0a00270a890009c2a54002705ab0009c16bc002705b30009c16dc002705bb0009c211c00270dbb0009c176c002706150009c2184002704770009c11d4002704710009c2284002705bd0009c16e4002705b50009c16c400270aa30009c0ccc002709ed0009c0d9400270f110009c1fcc00270d970009c171c002705c50009c170c002704630009c119400270f210009c004c002b0017000ac0054008f0f230023c3554008f0ef30023c00ac008f0b930023c3594008f0047003ac01d402370175008dc01b402370f25008dc24b402370741008dc2534023708fb008dc046c09630a0b0258c194409630d370258c23b4096304b103f443c960c2a0f25843083c9615120f25866e83c96152a0f2584f683c9606ca0f2582e383c960b860f2585d283c960c5e0f2586b383c9606120f2580a783c960bde0f25848f820021e47031f0791c2a241e470a950791c16ac1e4705af0791c16cc1e4705b70791c16ec1e4708470791c36ec1e4705db0791c18541e4708610791c33741e4708a10791c16f41e4705b90791c16d41e4705b10791c16b41e470aa30791c0ccc1e4709ed0791c0d941e470f230792c2e941e4b062f0792c359c1e4b08a70792c0c241e4b0c310792c17bc1e4b05f70792c00a41e49) (ReplayFast.packedGroup 3 0x1e7000ac2284002b05bd000ac16e4002b05b5000ac16c4002b09ed000ac0d94002b0aa3000ac3c44002b05c9000ac1474002b0513000ac1fcc002b0665000ac170c002b0015000bc1744002f00170031c294400c70b830031c0d0c00c701bf0031c174c00c700610031c16fc00c70a0b0031c170400c701490031c24b400c706e10031c0d6400c701230031c144400c7021102f9401861e22006182e2801860a2600618316801860cca006182e1801860f4e0061855d801860be6006181ad80186041e0238800bc2a24002f0e17000bc28ec002f05ab000bc16bc002f05b3000bc16dc002f05bb000bc3374002f05d1000bc2e4c002f0615000bc2184002f0e15000bc0f0c002f05c5000bc079c002f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x158332800560b860015800a8005e1dea001782fb8005e06560017823d8005e1dd2001784b18005e1e2e0017878a8005e09d6001782628005e14a2001782c48005e1bca001781ac8005e1e3e05d0800ac2a24002b0e17000ac0dcc002b0a3b000ac16ac002b05af000ac16cc002b05b7000ac16ec002b0cdd000ac3854002b03c3000ac1714002b) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1582dd8005619ba001582e28005603ce0015870a800561142001582de800560b72001582da8005613da001581b280056154600158788800560b920015828e800560c5a) (ReplayFast.packedGroup 0 0x5615120015870b800561476001582d5800560b5e001582d9800560b6e))))))
def a0 : List (Nat × Nat) := [(9,0x7101820a00380078038015), (10,0xe2030414009f04c82400e001c), (35,0x2000fe079030813c07c03701800bc05400e), (48,0x2fd17443880c1058825811207d03c81840b0049)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5ef0066c0f0c019b07010066c1854019b0d9f0066c16ec019b05ab0066c16dc019b05b302d7401d61512007584f6801d605fe007581e5801d61bce03e28030c0d8400c3002b0030c004c00c30a890030c228400c305bd0030c16e400c305b50030c2a5400c30aa30030c0ccc00c309ed0030c0d9400c30f110030c365c00c30d590030c171c00c305c50030c170c00c303630030c1c0400c300630030c16ac00c305af0030c16cc00c305b70030c16ec00c306150030c337400c308470030c174400c30dbb0030c12ec00c305db0030c018400eb0ef5003ac3bcc00eb08b9003ac26a400eb0469003ac19ec0ca10061854480186152a006182d5801860b5e006182d9801860b6e006182dd80186108e006186dd801860bb6006182e18018602920061830a801860b8e00618049801861142006182de801860b72006182da801860b6200618551801860666006184f68018606ca00618788801861b2e006186ac801860b8a00618030801d61aaa0075845c801d6135200758452801d60ca200758465801d603220a148031c28f400c70de7051d40186152a0061830a80186108e00618618801861b7605da8015c005400570aa30015c0ccc005709ed0015c0d9400570a890015c18b4005705c90015c171c005705c30015c229c00570e330015c0c24005703010015c01840057002b0031c2eac00c703c30031c0e4c00c7044d0031c112c00c70eeb0031c33a400c700930031c058c00c7041f0031c27bc00c7084d0031c372c00c7043f0031c001c00c70063003ac00dc00eb0a17003ac255400eb0b95003ac24f400eb012d04154018e1512006387758018e083e006382e48018e19d2006384f78018e0c5a006384268018e1b960063821f8018e0276006382e18018e0b8e006380498018e1e32006380f98018e1142006382de8018e0b72006382da8018e0b620063854a8018e13da006381b28018e0b8a0063877f8018e0836006384a98018e1a76006380c88018e03e20063839d8018e068e05768015c0054005700610015c27b4005703010015c38cc005708a70015c2a8c005703330015c2a240057062d0015c1724005705c70015c170c0057002b0031c16fc00c703b30031c0f2400c703950031c113c00c7039d0031c0fb400c70eef0031c337400c70cdf0031c3bac00c70ce90031c024c00c705bb0031c108400c709ef0031c213400c705b70031c372c00c705b30031c206400c705af0031c001c00c700cd0031c04ec00c705ab0031c292400c70a390031c391400c705a90031c30bc00c70b190789400ae002a002b8030800ae1c66002b8453800ae06ba002b8544800ae1142002b82de800ae0b72002b82da800ae0b62002b82d6800ae152a002b8551800ae0666002b84f6800ae06ca002b8316800ae0b8e002b82e1800ae1bda002b8728800ae0b56002b82d7800ae0b66002b82db800ae0b76002b830a800ae19ba002b8423800ae1ace002b86dd800ae0126002b82ed800ae0056006380148018e1e3a006384798018e09da006386a48018e1dd6006386e58018e0756006382f68018e18620063809d8018e17b2006386aa8018e032209528015c2a2400570a950015c16ac005705af0015c16cc005705b70015c16ec005708470015c36ec005705db0015c170c005705c70015c024c005706150015c2284005705bd0015c16e4005705b50015c16c4005705ad0015c2a8c005703330015c27b4005703650015c17240057051d0015c18b4005703730015c3b9c005701f30015c33a4005705f70015c27bc0057084d0015c30c400570dcb0015c3554005705f50015c0e440057002b0031c073c00c7013b0031c2f6400c70eab0031c064400c7031703aa4018613da00618180801861c66006184538018606ba00618544801860742006182c2801860706006181f18018607c2006180148220a002b0a89000ac2284002b05bd000ac16e4002b05b5000ac16c4002b05ad000ac2a8c002b0333000ac1fcc002b05c7000ac0c7c002b00150030c28f400c30d5f0030c0f3400c303b50030c16ac00c303490030c28cc00c30d410030c16bc00c305a90030c3c2400c3087f0030c16cc00c303e10030c16dc00c305bb0030c337400c300610031c0d7400c70df10031c359c00c70ced0031c0f6c00c703310031c354400c70ef30031c3bb411550061854480186147a006182d5801860b5e006182d9801860b6e006182dd8018619ba006186a0801861e12006181f08018609d2006181a4801861142006182de801860b72006182da801860b62006184f6801861e22006182e2801860a26006182e4801860b86006182e8801860e020061800b80186045e006180f58018603da006180308018e0d7200638031801d60ba6007583d3801d60be6007586a8801d6036600758676801d619ce0b108031c13a400c705c50031c144c00c706b90031c350400c70f090031c2a8c00c709ed0031c172400c7051d0031c18b400c701bd0031c34f400c701b50031c3b7400c70ced0031c2c4400c704dd0031c2d8400c70b7b0031c0bdc0c7d006182e280186151200618450801860b7a0061851e801861a82006187848018607c2006182d5801860b5e006182d9801860b6e006182dd8018619ba006182e880186002e006180f6801860b86006181198018613da006181a4801860e0200618274801861546006182e4801860a3a006183168018600c20063869f8018e1a7a006385f68018e10f2006387578018e19da0063810e81baa00c305ab0030c16bc00c305b30030c0d2400c305b90030c16d400c305b10030c3c4400c305d30030c1b9400c307a70030c14b400c3052f0030c384c0be5001782d58005e0b5e001782d98005e0b72001782da8005e0b62001785518005e0b8a001783878005e1a9e001780df8005e0686001780308174a002b062d000ac1724002b05c5000ac3854002b01e7000ac0054002f08a7000bc2e8c002f0b25000bc2f04002f06b1000bc28bc002f01ad000bc2204002f0b83000bc14cc002f0975000bc34fc0dc9) (ReplayFast.packedGroup 3 0x7586cf801d60b76007582d5801d60b6e007582d9816ba000f0a890003c27b4000f00750003c001c019b03050066c0f24019b0de701f04001e00ea000780158001e002a000785448001e152a000785518001e0666000784f68001e06ca000787888001e0c5a000783f98001e0b92000782e38001e0b8a000782e18001e0bde000782248001e0762000781e18001e07be000782258001e1bde000780f98001e19d2000787758001e1416000786a98001e0f2a000781c98001e13de0007820f8001e089a0007820d8001e1b96000785c98001e19c60007801b8001e087e000784588001e000e00cd85ae8033603220b94803ac00ac00eb0a89003ac2a5400eb09ed003ac0d8400eb0061003ac01d4019b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3330066c27b4019b03650066c1724019b051d0066c18b4019b05c50066c3bac019b01f30066c33a4019b0d530066c17dc019b07950066c27bc019b02b70066c17d4019b0dcb0066c2dd4019b00370066c17b4019b0b110066c011c019b01ef0066c0c5c1a2500758003801d6069200758015801d61512007584f6801d60b7e00758380801d619ba) (ReplayFast.packedGroup 1 0x19b05c30066c171c019b00930066c16ac019b05af0066c16cc019b05b70066c16f4019b05b90066c16d4019b05b10066c2a8c019b))))
def a1 : List (Nat × Nat) := [(3,0x7101820a0038018003c01c), (10,0x7101820a004c81c003c01c), (11,0x1a20ba21c4060828013a09904b01f40f2061), (21,0x7101f20c105001c003c01c), (48,0xe2030414007f03e81c003c01c), (49,0x5d00e2038403c01c), (58,0x1c407e030414009d03e01c003c01c), (102,0x1ac0ba21c407e830414009f04e81fc0f2061)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xae9000ac1d5c002b0801000ac05ec002b0607000ac16ec002b006d000ac16dc002b080d000ac00cc002b05b3000ac1ed4002b05af040d4004e0b8e001383288004e02ca0013825d8004e0b860013823e8004e1482001387288004e14fa001384f68004e06ca001387888004e1b2e001386ac8004e0b8a001380338004e000e0013851f8004e002600158303800560c0a001583f4800560ffa001586d280056068a0015819081692002704e90009c394400270a7d0009c27b4002703650009c171c002704bb0009c1714002705c30009c019c00270ae90009c17240027051d0009c144c0027062d0009c1994002703270009c144400270d6b0009c004c002b0343000ac20ec002b00df000ac292c002b0d4f000ac16ec002b080d000ac1344002b01b5000ac07b4002b0b11000ac2a3c1b510013825d8004e1482001387288004e13da001381b28004e1e22001386ac8004e0b92001382e28004e12d600138009800560b760015840f800560b6e0015869e800561c92001580e980056039a001582d980056101a001585a6800560b5e001583d38206a002709ed0009c0d9400270d590009c12ec00270e510009c29040027096b0009c170c0027047d0009c3c44002709d30009c29f4002705c70009c1714002700670009c2ba4002708630009c28e4002705a90009c2ebc00270aa30009c0ccc002705c90009c2124002708010009c2c64002700eb0009c2224002707d70009c236c002701730009c05dc002701790009c1154002700b90009c311c002706870009c29ac00270ef10009c1cc4002706190009c16cc002700790009c0c540027087b0009c21b40d95000782e18001e08fa0007866a8001e01c6072e8001c2a24000709ed0001c00ac000700070001c0d24000700030009c0d84002707010009c004c002b0d9f051d4004e0056001385448004e13da001380038004e0692001380018004e06c2001383808004e00c20013800a8004e00260029854a800a606ca00298788800a61b2e002986ac800a60b8e002982e2800a60b86002982d5800a60b5e002982d9800a60b6e002982dd800a60c2a0029866e800a6108e002986b3800a61b820029823e800a60976002985d7800a600ea00298049800a6074200298071800a617ee002984e9800a600ce002980a5800a6019a002981c1800a60052012385558048e0e5e0123848f8048e0bfa012384008048e094e012384448048e02ca06508066c12ec019b05ab0066c16bc019b05b30066c16dc019b05bb0066c1854019b0a890066c2284019b05bd0066c16e4019b05b50066c16c4019b0aa30066c0ccc019b09ed0066c0d94019b0d970066c3564019b05c70066c1714019b05c30066c391c019b0ce50066c3c34019b03d70066c2bbc019b09a90066c19ec0ca100758001801d600c200758544801d60b56007582d7801d60b66007582db801d60b760075866e801d61ace0075825d801d613da0075854a801d6108e007586e0801d60c2a00758003801d6002a00758009801d61142007582de801d60b72007582da801d60b6200758551801d60666007581b2801d61e22007586cb801d61ab2007582e3801d60b8a007582e1801d6073e0075803a8033617ee00cd87238033619ca00cd878680336029600cd81df8033615de00cd84d4803360cf606508049c18b4012705c90049c1714012701f30049c33a4012709ef0049c213401270db50049c15dc01270ac50049c07c401270ce70588401d60b86007585d7801d609760075823e801d60c2a0075854a801d61b2e007586ac801d60b8e007582e2801d6073e007581b9801d601c6007585fb801d60052007584e9801d600ce007580a5801d6155600758397801d6123e007582fe801d6100200758253801d61112007580b281942000700070001c00ac000700150001c2a24000708a10001c16f4000705b90001c16d4000705b10001c16b400070a950001c27b4000703650001c3c44000707f30001c171c000705c50001c170c000700750001c28ec0007039f0001c2e74000703b50001c0edc000703c50001c0f24000703c70001c16ac00070a370001c36ec00070a0b0001c038c000705af0001c17ac000705db0001c0f2c0007092d0001c2f9c000705b30001c024c000701490001c12f4000705b70001c1b84000705bb0001c1854000708710001c048c00070ef50001c17dc000701150001c393400070ee70001c1944000700290001c000c019b016b0066c257c019b0189055e401d6000e0075800a801d613da007582e4801d60a3a007582e2801d60a2600758316801d60cca0075803a80336019a012d851e804b61dee012d86bc804b61dd6012d86f7804b603e6012d86a9804b60a1e012d8276804b609de012d815b804b6154e012d85ba804b61146012d8588804b60f1e012d85de804b6158a012d8120804b60a7a0b468066c1714019b07f30066c282c019b0a890066c2284019b05bd0066c16e4019b05b50066c16c4019b05ad0066c2a54019b09ed0066c0d94019b0f110066c171c019b05c30066c16ac019b05af0066c16cc019b05b70066c16ec019b06150066c3374019b08470066c18bc019b05c10066c36ec019b00930066c0524019b0be90066c176c019b08710066c218c019b00cd0096c0e84025b0b9f0096c28cc025b00e30096c2fdc025b05a90096c1b84025b04bd0096c048c025b0ef50096c17dc025b01150096c3934025b06510096c0e0c025b016b0096c00a4025b00030096c2af4025b018904af4048e15120123854a8048e0b56012382d78048e0b66012382db8048e0b76012384238048e1b76012382ed8048e0b86012380a48048e0b8e012380498048e0c2a012384508048e0b7a012382dc8048e0b6a012382d88048e1546012381998048e13da012381b28048e114a0123839e8048e031e012380c88048e0236012386aa8048e022a0123850a81942023705ab008dc16bc023705b3008dc16dc023705bb008dc1854023705c7008dc170c02370037008dc3c3c0237064b008dc3c3410fd) (ReplayFast.packedGroup 3 0xd590014c2aec005306610014c2fdc00530b910014c0d0c005304a70014c28fc00530bb90014c181c005303450313400561e22001582e180056175e0015825d8005608fa0015853e800560b8e0015824f800561172001580a5800561c9600158770800561576001585fb8005606860015851f800561a9e0015818e8005615d200158400800560b76001582db80056101a001582d9800560f6a001582d78206a00270f110009c170c00270baf0009c12ec0027047d0009c394400270a7d0009c27b4002703650009c365c00270d590009c171c002706510009c059400270013000ac3b84002b0abb000ac1984002b0bf7000ac1f74002b0343000ac28fc002b0d4f000ac2ee4002b031d000ac0d14002b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3330019c365c006709a90019c12ec0067047d0019c1724006705c70019c129c006704a50019c180c006706010019c181c006705ff0019c311c006707590019c3c140067007b0485400ae0686002b806f800ae1076002b82dd800ae0b6e002b8406800ae0b66002b83da800ae0b5e081a8014c12ec005305c30014c11f400530f110014c365c0053) (ReplayFast.packedGroup 0 0x19c3564006705c30019c17140067))))
def a2 : List (Nat × Nat) := [(1,0x3880c105001c003c01c), (3,0xe205e00fa079032018404001f00c8058028011), (9,0xed67403811bb4d605d00e2030414009d04801f40f2066032018403e014), (10,0xe8070237697403880c104e82000fa079033818404001f), (20,0x17403880c104e82000fa07903b01940c2014), (21,0x702060827413207903081680b2028), (25,0xc6c1c406082c410007d03c81dc0d2065010007c028011), (73,0x3880ff060828013e09d), (102,0x7402e887101820a004f02440fa079038019803c014), (141,0xe805d12bf155038812e09603040e006e01f00c005e02d)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x387001ec33bc007b037b001ec1454007b0de9001ec0b94007b0825001ec0e04007b083d001ec11e4007b062b001ec24fc007b08e1001ec0df4007b00cb001ec01d4007b0db701bf400c611ea003182d6800c60b62003182da800c60b72003182de800c60c9e003181c2800c61b7600318445800c60716003181a7800c6172600318422800c606d6003181ba800c6146a0031863a800c610fe003182d4800c60b8e003182e1800c61a7200318311800c6007a0031803c800c60e660031805f800c61ace00318719800c609760031808f800c60fd200318696800c61a56003184ad800c611e2003180bb800c6113a0031822c800c60652003180188030e11d200c3831e8030e105200c382358223a017f00bf0061c171c018705b50061c16e4018705bd0061c193c018706230061c00f401870d390061c222c01870b930061c3564018705c30061c2094018704790061c18ac018708e30061c02a4018700ad0061c05fc018700770061c1f4c01870bb10061c16740187088d0061c1174018700c90061c030c01af0761006bc127401af01250371401e611ea007982d6801e60b62007982da801e60b72007982de801e60c9e0079833e801e602820079866c801e61cd20079867780de200eb0b93003ac0d5c00eb08f5003ac16b400eb05b1003ac16d400eb05b9003ac16f400eb05c7003ac170c00eb017f003ac065c00eb0077003ac01d400f30163003cc189416cd0077808b8336a00eb038b003ac296c00eb0b93003ac23d400eb05ad003ac16c400eb05b5003ac16e400eb05bd003ac193c00eb0845003ac0e1400eb0dbb003ac356400eb05c9003ac171c00eb05c5003ac170c00eb0387003ac359c00eb0515003ac1e5c00eb0de9003ac0b9400eb0825003ac0e2400eb0381003ac11e400eb062b003ac02a400eb00ab003ac050400eb017f003ac01d400ef034f003bc01dc00f308e1003cc163400f307ed003cc248400f300d3003cc0dfc00f3082d003cc0dec00f3083d003cc36a400f302f5003cc387c00f30875003cc20a400f30bad04b0401de17260077847a801de0b5a007782d8801de0b6a007782dc801de0b7a00778327801de070a007786dd801de0b92007782e1801de06a60077809a801de111600778097801de06ee007784a3801de15da007786cc801de0a3e00778196801de063a00778278801de1b1e0077858e81a6200eb0de9003ac0e0400eb05c9003ac1e5c00eb0389003ac23d400eb05ad003ac16c400eb05b5003ac16e400eb05bd003ac193c00eb0385003ac36ec00eb0931003ac1cdc00eb0587003ac034c00eb0135003ac222c00eb037f003ac0dec00eb0377003ac0d3400eb087506fc401b60316006d8013801b60b8e006d82e4801b600f2006d803b801b600f6006d82e2801b60b86006d85ea801b611aa08348033c36240749006586a680ea200c3017d0030c059400c300f50030c008400c300e70030c35a400c304b703ec400ce034a003382e3800ce0976003383f1800ce02f2003382e1800ce08fa00338788800ce0b8a0033806e800ce1dc2003384e9800ce00ca0033808f800ce113a003381b7800ce1aa203708015c00a400570a7d0015c0694005705c70015c12ec005707e30015c05cc0057016f0015c128400570f110015c170c0057047d0015c249c00570baf0015c365c00570d590015c17140057000b0015c038c00570aab0015c2dfc0057095f0015c297c005708650015c2bcc005704630015c047c005708410015c1824005705bd0015c1d8c005705b90015c115c005705b50015c3be400570f03046f400a6034a002982e3800a60976002983f1800a602e600298251800a600560029851f800a61a6200298579800a6005200338669800ce15e20a408015c29f4005701a50015c171c005704bb0015c1f8c0057017d0015c060c0057016d0015c0594005701270015c170c0057047d0015c3c44005700330015c394400570a410015c035c00570da10015c1ccc0057002b0030c12d400c3057f0030c256c00c303430030c0c8400c300190030c28ec00c306930030c186400c303110030c0c540e4d0033853e800ce1ab2003382e3800ce1c8e00338578800ce1c9a00338672800ce1a8200338199800ce14760033800c800ce0b3a00338771800ce00760033801e800ce023e03ee8015c29f4005701a50015c171c005704bb0015c1f8c005701790015c060c005701730015c049c005705c50015c170c005700650015c019c0057089d0015c00ac006701510019c2df4006705790019c2904006700fd0019c350400670a4d051d400ae14fa002b80d2800ae0b8e002b825d800ae0fc6002b80c0800ae0306002b80b2800ae024e002b82e1800ae08fa002b8788800ae13a6002b808f800ae005600338520800ce01ae003383a7800ce0e6600338463800ce068a0033825a800ce1476003382d2800ce0642095a8015c29f4005705c70015c059400570e470015c393400570ce50015c3504005703ef0015c28ec0057003b0015c006412b50029853e800a6034a002982e3800a60976002983f1800a602f2002980bb800a602e6002980b7800a6094600298199800a61e22002982e2800a60b8600298071800a617ee002985bf800a618b200298579800a600ca0029808f800a6116e00298669800a6113a00298780800a61482002987268209a002b05c3000ac3c44002b04bb000ac0694002b0bf7000ac052c002b04b9000ac038c002b0a89000ac27b4002b0883000ac2ebc002b0d97000ac3564002b05c7000ac1714002b0a95000ac3704002b0801000ac1944002b0465000ac03ac002b0165000ac2aac0ead001385518004e13da001381b28004e15120013854a8004e1142001382de8004e0b72001382da8004e0052001387288004e19be0013800a8004a005304bb0014c170c0053047d0014c290400530e510014c29f4005303330014c3c4400530d970014c3564005305c70014c1714005309a90014c00a4005700670015c2ba4005700330015c274c005700e30015c00ac147d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x3182de800c60c9e0031833e800c610fe003182d4800c60b92003182e3800c60b8a003182e1800c607160031852d800c60062003d81a6800f60222003d8087800f611e2003d81c3800f619de003d86f4800f605ca003d8412800f60702003d823c800f60c56003d8054800f60156003d80bf800f6175a003d84a3800f615da003d81bb800f6065a003d803d800f6063a003d828f800f609e2003d848d800f61b1e003d81be800f6163a003d86df81a620063038b0018c0d3c00630b930018c23d4006305ad0018c16c4006305b50018c16e4006305bd0018c193c0063067d0018c0e1400630dbb0018c3564006305c70018c1714006305c30018c222c00630031001ec12fc007b0117001ec0464007b) (ReplayFast.packedGroup 2 0x3cc171400f302e5003cc2e9c00f30d47003cc145400f30665003cc240c00f30573003cc13cc00f30d9b0288401d60b8e0075809e801d6027e0075830e801d60c36007585d6834e2007b0915001ec1bcc0f59003185c9800c611ea003182d6800c60b62003182da800c60b72))))
def a3 : List (Nat × Nat) := [(9,0xe806ed2e807101820a004e82400fa079038018403e014), (10,0x6ed35787101820a003e81e40e00640308168040019), (20,0x5d00e203040fa07903881ac0c201f), (21,0x71018207d03c81c40d6061010007c032010), (24,0x1c404f024010007e03e81c40dc06901800bc03c010), (25,0x3880c104c02400fa07903881ac0c205501f00c0030010), (30,0x1c407c83c01920c005702a4132090), (48,0xbe81f40d606102d80f807601f), (50,0xe2030015c0400170070030010), (51,0xe2030013004001700b0030010), (54,0x1c408e82000fe061015808003e01d), (58,0x38187102e208003e81c405e02d), (59,0x1ac438814103e81e40e2069), (60,0xe203fc1f20e505e02bc15209f)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x28100b6c1a8c02db071b00b6c2b9402db071700b6c084c0231012782e68049e0b96012780888049e0b5e012782d98049e025a012781998049e161a012782da8049e0b620127844f8049e14ce0127808b8049e024e0a4080b3c374c02cf024b00b3c0ccc02cf0b0d00b3c16d402cf05b100b3c097402cf016d00b3c390402cf0b1700b3c36dc02cf0a6700b3c045c02cf0c990520403660b9a00d982e580366022200d982d7803660b6600d9809680366049600d9857a8036606c600d9819980366161a00d982da803660b6200d981b48036601b2016782948059e0262016784f48059e1c0a016786fe8059e1c82016786598059e162e016780928059e113e0a4e8088c044402cf0bef009740366025a00d986e9803660b9600d981258036606c600d982e680366161a00d982da803660b6200d980b3803661a3600d985f7803661c0a00d985c48036619fa00d982d7803660b6600d982db803660bda00d9840380366149e00d9806c8228202cf036900b3c0d9c02cf026100b3c172c02cf024b00b3c0ccc02cf05cd00b3c2c3402cf05b500b3c16c402cf016700b7c05b402df0e3500b7c390402df0a6700b7c045c1481016d817e805b60222016d82d7805b60b66016d82db805b61ba6016d8125805b606c6016d8586805b60b6a016d82d8805b60bda016d8570805b6149e016d858a805b61c16089e80b3c172c02cf05cd00b3c044402cf05af00b3c16cc02cf05b700b3c0da402cf036700b3c098402cf012d00b3c2bd402cf033300b3c054402cf05ed00b3c172c02cf05cd00b3c044402cf05af00b3c16cc02cf05b700b3c0ccc02cf0af500b3c04b402cf036900b3c0d9c02cf026100b3c054402cf080700b3c374c02cf024b00b3c2c3402cf05b500b3c16c402cf00d900b3c228402cf0ae100b3c227c02cf0b1507054054604960151872d805461bfa0151858b8049201b30333006cc0da401b309f5006cc0d4c01b3064f006cc211401b305bf006cc2bd401b305d1006cc0d9c01b30261006cc173401b305cb006cc025c01b30099006cc026c01b30b0d006cc16d401b30ec1006cc02d401b300d900a8c1adc02a306b500a8c0d6c02a3035f00a8c158c02a309f300a8c358c02a30da700a8c1a7402a3034f00a8c061402a302e900a8c0b9c02a307c900a8c17e402a3080b00a8c0a9402a30baf043b4036606a600d9825d80366068e00d986ec8036610ee00d9807680366178e00d986b680366030200d9806c805460b020151840580546067e0151829e805460d7a01518374805460572015182b18369a025b0dd30096c172c025b024b0096c2bd4025b05cd0096c0264025b009b0096c0ccc025b0b0d0096c16d4025b05b10096c3b04025b03690096c149c025b02fb0096c04b402a30b1500a8c2c5c02a3082300a8c04bc02a305af00a8c16cc02a305b700a8c17b402a3064f00a8c211402a305d100a8c04c402a30c0900a8c0d1c02a30dd900a8c21dc02a3013d00a8c2b8402a3013f00a8c14a402a309f500a8c0b3c02a30a6700a8c045c1481013f81b4804fe0b16013f8166804fe0ba6013f835f804fe0da2013f806f804fe067e013f84e1804fe069e013f81ac82362027b012f009ec16bc027b05b3009ec149c027b0099009ec026c027b0333009ec2c34027b05b5009ec16c4027b0ec1009ec145c027b0d1b009ec33f4027b08a1009ec38c4027b033f009ec04ec027b0529009ec174c027b02cd009ec270c027b00df009ec1b44027b0359009ec0d3c11b1013b84fa804ee04e2013b8163804ee15f60da68098c0da4026303670098c098c02630261056a404be198e012f868d82e22025b05cb0096c0bec025b0dd30096c092c025b03330096c1734025b0b0d0096c16d4025b05b10096c0da4025b03670096c381c025b0e0b0096c3864025b0e0d0096c0444025b089f0096c299c025b0a870096c045c025b0ddd0096c16bc025b0a410096c16cc025b05b70096c04b4025f02630097c0984025f09a70097c3b54025f0ad50097c2284025f029d075a404b61ba6012d85f8804b60bda012d8450804b6199e012d8651814a2024f05cb0093c092c024f0dd30093c2c54024f0e0d0093c3864024f0ddd0093c16dc024f0af50093c0d8c024f05cd0093c0da4024f01250093c096c024f02570093c293c024f025d0093c17b4024f09a70093c3ad4024f0e350093c0a541db10125871f804961ba601258091804960a96012582b7804960d6a01258374804960a7a078c8091c374c02470da70091c25ec02330d15008cc1ba40233052d03c14045e0be60117802a817d202230dd30088c092c02230cc70088c282402230b1507054043e0a2e010f810281aa201fb0b0d007ec16d401fb0c8f007ec346c15bd00f98293803e6199600f986d4803e6147a00f9851f803e6166600f980f4803e60a3200f98662819ba01ef02fb007bc149c01ef0369007bc198c01ef0245007bc0bc401ef07a3007bc333401ef06b3007bc36e401ef0dd3007bc36cc01ef055b007bc1c2c01ef0561007bc15b401ef0d27007bc13fc0479004d80268365201eb00f5007bc03dc108100eb82e4803ae05e200eb852d803ae0a4200eb8332803ae0b8a00eb82e1803ae157e00eb8109803ae05b600eb8375803ae045600eb8118803ae05d200eb831f803ae1bf600eb80ef803ae03ba00eb858b803ae1a6600eb827a803ae0a8600eb834c803ae0a2200eb80fb81e12015301490054c20fc0af5001f86ac8007e0b8e001f800f802a6128a00a98230802a60e5600a9877d832c2006f0895001bc193c006f05c7001bc1714006f05c3001bc00dc015300490054c39a40153095d0054c02a401d709330311403760b8600dd80a480376112a00dd8327803760b8e00dd80b180376033e00dd84aa8037618820622806bc173c01af09d706de4012e0666004b80258035e0df200d780db821fa019708950065c193c01970a5705c3403260dd600c9816e81aca018701e702bb402fe01f200bf84388206200f7012b003dc04dc00f70131003dc214c103d) (ReplayFast.packedGroup 4 0x6cc0d9c01b30369006cc098c01b3058b006cc0cf401b305cb006cc173401b3012f006cc16bc01b305b3006cc16dc01b30b0d006cc16d401b305b1006cc346c01b30cfd006cc015c01b3009b006cc0ccc01b30ec1006cc208c01b305ed006cc174c01b3064f006cc225401b308a1006cc02bc01b300b1006cc211401b30dd1006cc38c401b305bf006cc170401b3033f006cc2bf401b3087d006cc09fc01b3096f006cc21dc01b307cb006cc1b4401b30c63006cc174401b3034f006cc057401b30145006cc037c0dc1005782e58015e0b9a0057804c8015e0136005781998015e161a005782da8015e0b62005787608015e06d2005781b38015e06c60057857a8015e0496005786e98015e025a005780888015e0b5e005782d98015e0b6e0057806c8015e067a005782c58015e04c6005780938015e1a36005785f78015e1c0e005787028015e19fa005785978015e1046005782f68015e1142005782e98015e0c9e0057844a8015e149e005787188015e015e005780588015e108a0057819f8015e15fa0057843e8015e0ba2005782df8015e12de0057843b8015e0976005780898015e01be0057846c8015e01ea005781bf8015e00ae03d48093c0d9c024f03690093c0364024f02630093c162c024f012d0093c374c024f05cb0093c092c024f0af50093c0ccc024f05cd0093c059c024f01510093c049c02db0e0b00b6c2c5402db0ae100b6c0b4402db07ef00b6c1b4402db))
def a4 : List (Nat × Nat) := [(15,0x35887102fc17c08e02000f207002d808003a019), (27,0x358871010007f032010405e02d), (37,0x57e07402e01520a404c80c405e02d), (38,0xe201c406202f), (43,0x7141fe0e4057821009c031), (61,0xed40cc03881b40cc02d), (84,0xd6217e04001fc0f4079030815007c037), (95,0xe040ce03f81840be054), (97,0x37817c0b7050027c134099), (100,0x1fe0fa07b03c41bc0be), (101,0x6b1097019009e03e01780a804c01f), (107,0x65f0e283c41de040), (108,0xe284001f80e4067033415e0a9048021009c031), (110,0x6b10e201fc0fa07903200c005e02d), (117,0xe203fc1fa0f406f033c15e0ad), (122,0x6b1030817c0a801f), (123,0x38a0ff07e83781820bb), (124,0x17402000fd07d03801b40d8062830403c018), (126,0x5d106082b8082031), (135,0x39c1820b005782a4148088), (136,0x2fc03fc1c80c10578210082031), (139,0xbf45d105602a0082031), (140,0x8003fc1f80f607703a817c0ba), (145,0x2000ff07e03a81c80be05d02c015e08e), (146,0x4001fe0fc07c039017c0ba05b02c015e08e), (151,0x5f80608240082031), (152,0x65d0e2835419c04e), (157,0x8003f41e20ee07203441920c505c02c015e0a9), (158,0xd6268808003f41dc0e406a03141820af05482401080790308178082031), (159,0x344197438a10007e83c41dc0cd05e02c01000790308178070020), (168,0x4001fe0fc07c03901a80cf06082c015e084)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17384de805ce0bda01738435805ce0bde01738438805ce1b560173858b805ce1a3a017380b9805e61c5a0179819f805e604fe0179837f805e613d6017981ac805e601be017980a481de202e705b700b9c16ec02e70a9500b9c211c02e70dbb00b9c176c02e708a100b9c26f402e7087100b9c277402e7061500b9c337c02e70e3b00b9c286c02e705d100b9c0d6402e700df00b9c24b402e70a9100b9c066c02e7015700b9c05ac02e7099100b9c304402e704af063d405be0b96016f8124805be0b9a016f8128805be04a6016f82db805be06d2016f80aa805be17c2016f8085805be1142016f82f6805be1b56016f858b805be1b8e016f8148838b202170dd10085c0a7c1c6100b7802b802de0b9a00b782e5802de161a00b782da802de0b6200b7868d802de19fa00b78097802de0b5e00b782d9802de02da00b7805b8042e02aa010a80b6c16dc02db05bb00b6c185402db086100b6c173402db05cb00b6c0da402db05c100b6c23ec02db084500b6c193c02db05ed00b6c269c02db0e0500b6c094c1c5d015582db805560b96015581b48055602aa016d8702805b615aa016d8098805b60bda016d8450805b61ba2016d8185805b6054a0e3080aac16dc02ab05cd00aac172c02ab036900aac094c02ab025100aac092402ab0be100aac14a402ab012d00aac228402ab05ed00aac36ac02ab0b1700aac371c02ab0297070e404b61ba2012d8152838c2021705cd0085c172c02170b0d0085c16d4021705b10085c346c02170cfd0085c04bc021705af0085c16cc0217012d0085c16dc021705bb0085c1854021703690085c042c02ab05ef00aac21dc02ab0a9500aac17b402ab09a700aac381402ab02530717404b60b6e012d82dd804b60c2a012d8430804b60b9a012d82e5804b606d2012d82df804b611da012d8422804b60c9e012d82f6804b6134e012d8702804b604a60e2e8085c02dc021705cb0085c17340217012f0085c16bc021705b30085c16dc021705bb0085c1854021708610085c2c34021705b50085c16c402170d1b0085c33f4021705170085c0264021700950085c0ccc021703690085c042c025b064f0096c26f4025b05ed0096c269c025b09e90096c21c4025b0e050096c36ac025b0b170096c094c025b02430096c091c025b0e2f0096c17c4025b05f90096c11b4025b0c6d0096c2e94025b09930096c0d6c025b01550096c1f44025b03290096c0654025b06d50096c0cb41715010b805b8042e0b96010b82e68042e025e010b82d78042e0b66010b82db8042e161a010b82da8042e0b62010b868d8042e19fa010b828b8042e00ae010b81998042e06d2010b84228042e152a010b86e88042e0216012d82fc804b6025a016d8126805b604a6016d8121805b60be2016d86ee805b602ce016d8286805b602da016f8294805be13d2016f8344805be1502016f850e8174202db05cd00b6c172c02db0d1b00b6c145c02db036900b6c0d9c02db026100b6c0b0c02db09f500b6c38bc02db035300b6c166c02db05ed00b6c201c02db085b00b6c2a1402db00b500b6c067402db05d100b6c20fc16bd0167828b8059e06d2016781b38059e19fe016784e58059e04c20e308096c172c025b05cd0096c04bc025b0b0d0096c16d4025b03330096c16bc025b05b30096c02dc025b05b10096c346c025b0cfd0096c2a54025b0dd10096c042c025b05f90096c16dc025b05170096c015c025b00990096c0254025b03690096c0d9c025b0e050096c3784025b0cd10096c2b54025b01310096c17b4025b08070096c0b0c025b08950096c194c025b00b50096c20fc025b01270096c1b4c025b03290096c0814025b02030096c369c025b096f0096c2c44025b014d0096c1384025b04e50096c0554025b05f10096c2d3c025b012d00b3c147402cf0ae300b3c1b7402cf09cb00b3c158c18e1015584f180556032607d08096c13ec025b05070096c17c4025b08b305134049e09c60127810f8049e16420c948085c172c021705170085c2efc021702010085c091c02170e230085c2c5c021704e30085c2b5402170b210085c0b0c0df500b782e5802de0b9a00b78097802de0b5e00b782d9802de0b6e00b78586802de0b6a00b782d8802de1a3600b7867e802de0a2e00b7804c802de012a00b7804d802de066600b78760802de06d200b781b3802de0b1600b7805b8042e04a6010b87028042e1046010b82f68042e0ba6010b83278042e149e010b84508042e015e010b80588042e108a010b81858042e060e010b86f08042e0bce010b82df8042e10ee010b82e88042e165e010b806c8042e0bf2010b81008042e1c46010b82718042e1622010b83078042e09ae010b827d839da01b304bb006cc037c01b305b3006cc16dc01b305ed006cc20fc01b30895006cc250c01b30149006cc23f401b30a91006cc17c401b30779006cc055401b30161006cc312401b300d5006cc210401b30321006cc24ac06fd00b781b3802de06d200b78131802de067a00b782e5802de0b9a00b78097802de0b5e00b782d9802de0b6e00b782dd802de0c2a00b78430802de161a00b782da802de0b6200b7868d802de19fa00b7802b802de066200b7804b802de012a00b7804d802de0b5a00b78760802de01b200b78702802de1b5600b7858b802de1c5e00b78128802de049200b78121802de048e00b78450802de152a00b7867d802de11da00b782f8802de0bf200b784de802de13ba00b78435802de02c600b78089802de18da00b785d2802de1bfe00b782f7802de007e00b7806a802de017a00b7805b8042e11ea010b803e8042e0c62010b80738042e1002010b80a78042e1246010b800881f6a00fb046d003ec066400fb010b003ec1a1400fb007d0093c00841a05003f80b1800fe08da003f81b3800fe06d2003f8131800fe067a003f82db800fe0b76003f84b6800fe172e003f8681800fe0216003f80c0800fe1716003f803e800fe1242003f822f800fe007e09568089c1854022703470089c21c402270e2d0089c0a440bdd) (ReplayFast.packedGroup 3 0x18b828b8062e0a52018b809d838c202f3005700bcc173402f305cb00bcc2c3402f305b500bcc16c402f30d1b00bcc33f402f3012f00bcc16bc02f305b300bcc05bc02f3024700bcc17e402f3024300bcc17c402f3025300bcc093402f300b700bcc0d8402f3016d00bcc16dc02f3051700bcc0da402f3036700bcc162c02f3026300bcc05cc02f30dd100bcc0b3402f30e3100bcc38bc02f3027d00bcc208c02f305ed00bcc174c02f3064f00bcc21dc02f300af00bcc211402f3083f00bcc04f413d5017381b3805ce06d201738131805ce067a017381b0805ce0b6e017382dd805ce0c2a0173802b805ce0b96017382e6805ce01320173804a805ce013601738760805ce11420173854a805ce19be))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x19184e3806460af60191819480646032609e280c7c0da4031f0dd100c7c059c031f050d00c7c062c031f052d00c7c332c031f053500c7c1e1c031f0563037f4062e1ba2) (ReplayFast.packedGroup 0 0x19181b0806460a2e0191837f8064613d601918347806460a1a019180a48064606be))))
def a5 : List (Nat × Nat) := [(31,0x70232e871419a0ba04001fc0fa07003201840bc05002480f807803b01b80c405c020), (62,0xe0465d0e2858417408003f81e80c203e01e00ec06e01f), (91,0x1c507e039015e0a9048021009c031), (108,0x72d32f18d419c0be057827812008003f81f40f206102a013809204101f00e006e020), (133,0x4001e20e4070835019a0c506082bc152084), (137,0x3811abc1dc0e406a033c19a08e03f817c0a804e), (147,0x3a01920b005782ac15208f), (150,0x4001e20e407083501920c506082bc152084), (170,0x197438a0fe07203841980af05482100e004e), (179,0x1c508003c41dc0e406603041780b205802a4148084), (182,0xcba1c507f039015e0a904201f80e004e), (183,0x197438a0fe072038417e0af05482100e004e), (185,0x32e87142000fd07803901c00cd05e02e81700b605782100fe07002700ec06e031), (188,0x38a0e406682fc15e0a9048021009c031), (197,0x8003f41e20e406a033018a0c105802bc152084), (199,0x7142000fe07e83c41c80cc06082f01740b205802bc152084), (200,0x1dac2000fd07603701920c506082f016c0b005482000fe05e01f00ec070037)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2bd03c94067e1692019f83648067e0516019f826f82c9a03230b1500c8c172c03230bbf00c8c381c0323024300c8c3774032305cd00c8c094c0323024d00c8c346c0323018f00c8c0a740323072300c8c0a2c03230565034e405be0b96016f82e6805be016e016f858a805be1c0e016f8129805be06d2016f8199805be1922016f802b805be04a2016f8005805be0a52016f85f0805be0a56016f8296805be0d9a016f85df805be0486016f86ee805be049a016f868d805be0662016f8586805be0b6a016f84f0805be0bf2016f82d9805be103a016f856a805be13d2016f802c805be1142016f80c7805be053a016f8391805be0516016f82b281a72001700b70005c2c54001700570005c1734001705cb0005c0da4001703670005c162c001702630005c326c0017016f0005c381c001702530005405be06d2016f82e5805be0b9a016f805b805be06ce016f8131805be0276016f864d805be0b16016f858a805be1a36016f802b805be0666016f81aa805be1b56016f80bc805be02de019185898064603fe019180fe8064603f601918561806460322019f82118067e00b2040880c8c2064032305cb00c8c17340323009900c8c02540323009b00c8c2c34032305b500c8c16c403230ec100c8c0da40323036700c8c0644033f0a9500cfc0f74033f042d00cfc10fc033f03af00cfc0f04033f00fb00cfc02bc033f00e100cfc315c033f090500cfc006c033f018900cfc2004033f014f039e4064600b2019182fa8064607aa01918207806460826019181d380646077a019186828064601f6019180698064601c2019182308214202df05cb00b7c0ccc02df00b700b7c2c5402df017900b7c36ac02df035500b7c0da402df05cd00b7c0d9c02df026300b7c04ec02df0c9b00b7c162c02df0d1b00b7c015c02df009900b7c025402df009b00b7c3b0402df033f00b7c39f402df01d100b7c09f402df027f00b7c05bc0323005900c8c10640323081d00c8c0f540323040f00c8c104c032305af00c8c03ec032300af00c8c02c4032305b300c8c16dc032305ed00c8c193c0323084500c8c102403230b0f00c8c066403230c3700c8c1d4c032300df04f5405e60ce2017983cf805e6048e017982b6805e61b5a017986d3805e614e6017984bd805e609f607e080b7c36ac02df033100b7c228402df044700b7c0f7402df042d00b7c10fc02df05ed00b7c03ec02df05b700b7c16cc02df016f00bcc278402f3081100bcc1e7c02f3056d00bcc36b402f30da700bcc29cc02f3097b00bcc13ec0fc1016f8450805be0bda016f82db805be0b66016f82d7805be0b56016f80b7805e60d8a017980fe805e603f6017981d7805e61a0a0179851d805e601c2017982308214202df08a100b7c17b402df05b700b7c16cc02df05af00b7c16ac02df031100b7c06dc02df03af00b7c341402df00e100b7c1c2402df00ff03a94002e0276000b858a8002e1a36000b804a8002e0136000b81998002e161a000b82da8002e0b62000b87608002e1c0e000b85df8002e049a000b81288002e0486000b85a58002e1626000b83928002e1032000b819f8002e1cfa000b80e88002e04fa000b83628002e0622000b80db8002e02de000b80bc8002e00b2000b854a8002e0846000b82228002e084a000b82238002e07ba000b82168002e087e000b81d78002e02c6000b84a88002e0016019184b6806461072080080bcc106402f305f500bcc0f5402f3040f00bcc0e9c02f3040900bcc104c02f30d0500bcc03ec02f300e100bcc1c2402f300ff03a9405be161a016f82da805be0b62016f837f805be0a1e016f82b8805be1366016f809e805be00b2016f8511805be0832016f81ea805be082e016f8204805be0cf20412809ec2064027b0615009ec2184027b0423009ec111c027b03dd009ec10fc027b03af009ec19e41749013b858a804ee1ba2013b86f0804ee1d1a013b8129838c2016f05cd005bc172c016f0d1b005bc145c016f0057005bc0ccc016f0b0d005bc16d4016f05b1005bc0da4016f0367005bc04bc016f0cfd005bc16bc016f05b3005bc16dc016f016d005bc02dc02770361009dc05bc02770e05009dc208c02770131009dc17b40277064f009dc228402770845009dc374402770303009dc38c40277018b009dc04ec027b027d009ec0a7c027b027f009ec174c027b0877009ec27ac027b00af009ec20fc0279016f805b805be00ae016f82e6805be0b96016f8586805be0b6a016f82d8805be1a36016f867e805be025e016f82d7805be0b66016f80b6805be0b6e016f82dd805be0c2a016f8430805be0a2e016f804c805be012a016f804d805be0666016f8760805be06d2016f8126805be04a6016f8121805be048e016f82f8805be1bba016f82fc805be02de017980bc80646031e0191845080646152a019184de806460bda0191863f8064613d2019182ee80646108e019182f7806461b560191858b806461b7601918438806460bb6019180c88067e033e01a581ad80696029201a584c982e92033f034500cfc172c033f05cd00cfc2c34033f05b500cfc16c4033f05ad00cfc04bc033f05af00cfc16cc033f05b700cfc16ec033f061500cfc218c033f0a3700cfc26f4033f087100cfc17b4033f0b1700cfc2124033f09d900cfc17e4033f046d00cfc0264033f009500cfc026c033f0ec100cfc067c034b019300d2c0664034b092f00d2c1fdc034b058100d2c0c74034b00d100d2c2eec034b0c7502d34067e0b6e019f82dd8067e137a019f84388067e134e019f82ef8067e13ba019f82f68067e0b96019f82e68067e012a019f804d8067e06d2019f84c88067e0d06019f82bd8067e0966019f82f18067e0bae019f829f8067e04ee019f870e8067e04d6028680c8c2a540323084700c8c36ec032305db00c8c11440323061500c8c337c0323086100c8c0644033f069500cfc152c033f0add00cfc29e4033f064500cfc17a4033f0ba500cfc0d64033f032900cfc0534033f0d5d00cfc278c033f083b00cfc064c184d) (ReplayFast.packedGroup 4 0x5be0b96016f805b805be162a016f8703805be0486016f82e6805be04a2016f8129805be177e016f8199805be1922016f8005805be1a36016f828b805be00ae016f804c805be012a016f804d805be161a016f82da805be0b62016f81b4805be0a52016f81a0805be17c2016f85b2805be02de018f80d28063e031e019180d98064600b20191840e806460bea019182d780646147a01918682806460b66019182f88064613d2019185108064608da019183278064610ee019184228064601ea0e8280c7c0da4031f005700c7c172c031f051700c7c02dc031f0b1500c7c2efc031f05cd00c7c381c031f025300c7c002c031f052900c7c0694031f016f00c7c0ccc031f0c9100c7c0944031f0be100c7c14ac031f052d00c7c1b34031f0b6500c7c0d04031f024300c7c3774031f024d00c7c346c031f009900c7c0254031f009b00c7c3b04031f018f00c8c0644036b013100dac3a74036b0bd100dac2b4c036b05b300dac193c036b087700dac16bc036b084500dac16ac036b05d100dac16fc036b0a3d00dac3414036b0cc300dac330415d101b384f8806ce0c2a01b38430806ce0a5601b38296806ce0d9a01b382e5806ce0a2e01b381b4806ce16ca01b38566806ce114201b3854a806ce11f601b385d2806ce033e01b384d3806ce0bde01b3819f806ce0b6601b382d7806ce0b5601b3851e806ce0cf20a3e80d2c14c4034b053700d2c14ac034b068d00d2c1bbc034b))
def a6 : List (Nat × Nat) := [(5,0xe2839019a0af054821009c031), (91,0xe2839015e0a9048021009c031), (157,0x1e20e406a03141820af0548244108041), (158,0x3f81f00f0070033816c09e04c01c00a004e), (183,0x1c507703901900af054821009c031), (188,0x1c507783901820b705802bc15208e), (207,0x3b81bc0d006783141600a9050024411c04e), (210,0x8003f81f20d506282e016c0a9), (217,0x38a0fe07c03c01dc0e006a83301900b0054828013c09104701c009c037)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd982e680366025e00d982d7803660b6600d982db803660bda00d9832780366104600d9804b80366013200d9804a80366013600d98586803660b6a00d987608036606d200d981b38036615aa00d982e980366015e00d980588036601be00d9841f803660bce00d9806c806460bf2019186f1806460be2019180b180646185a0191857f80646028e0191807382102027b05cb009ec1734027b025d009ec095c027b025b009ec094c027b000b009ec015c027b0095009ec026c027b0333009ec2c34027b05b5009ec16c4027b0369009ec0d9c027b016f009ec04f40323019100dfc3744037f01bd00dfc3af4037f01bf00e6c0174039b040300e6c206c039b05f300e6c0e5c039b03e500e6c0fe4039b03f500e6c16bc039b0a3900e6c15d4039b00b300e6c02bc039b05b300e6c16a4039b03fd00e6c16dc039b013100e6c2c64039b0c9b00e6c072c039b072500e6c17b4039b03cf00e6c1b1c039b069b00e6c324c039b06c500e6c1784039b089700e6c0a84039b027d00e6c13ec039b050b00e6c0884039b021500e6c205c039b0bcb00e6c2c44039b05d500e6c0eec039b04d100e6c06b4039b001d00e6c39dc039b0c5701d1406fe06aa01bf840c806fe0c2a01bf8430806fe0b9601bf82e6806fe04ba01bf812b806fe012a01bf804d806fe066601bf81b4806fe06ce01bf854a806fe11f601bf8221806fe159a01bf8216806fe084a01bf86dd806fe193601bf80e5806fe0e4a01bf8057806fe016201bf82ed806fe07ba01bf8363806fe0d3601bf8649806fe0bca01bf8439806fe04fa01bf8285806fe065a01bf82b6806fe132201bf85e5806fe0bae01bf80ca806fe078201bf80b5806fe0032065880dec227c037b041500dec01540801019181298064602de0191812e8064604ae0191812d80646066601918586806460b6a019182d8806461c1a0191870c80646168601918705806461bba0191850480646113e01918543806460b5e0191867f806460b6601918151806460b6e01918450817b202df0b0d00b7c16d402df05b100b7c2b8402df0dd100b7c382c02df0a6700b7c045c1481013d81b4804f606ce013d8130804f60b96013d82e6804f604ba013d8129804f60016013d8199804f6016e013d8038804f61686013d8705804f61d1a013d820a804f600aa0400805bc0ccc016f0639005bc0c54016f058b005bc002c016f0057005bc1734016f05cb005bc026c016f0b0d005bc16d4016f05b1005bc3b04016f0369005bc0d9c016f005d005bc227c016f0403005bc206c016f05f3005bc0e5c016f03e5005bc0ff4016f0b35005bc3af4016f0be3005bc2ca4016f05af005bc28e4016f0a3b005bc2a2c016f00b5005bc0cfc016f02a7005bc0fd4016f030f005bc16cc016f05a9005bc0ffc016f05b7005bc2c64016f00ef005bc17b4016f063d005bc20fc016f001d05c7401c61ba2007181aa801c60b160071840c801c60c2a00718430801c600160071802b801c60b96007182e6801c6012a0071804d801c6066600718760801c606d2007181b3801c6152a0071847d801c6086a00718221801c6080200718329801c6016a007186dd801c600aa007182ed801c6082a0071859a801c61d7a007185f1801c6067e00718153801c6084a007181e0801c6087e00718077801c610e2007184c8801c6033205808005c015c001705cd0005c172c0017009b0005c0ccc00170ec10005c0da4001705170005c346c001700b70005c2c540017000b0038c04f400e30dd10038c36ac00e301790038c206400e306150038c218400e3018f0038c06ec00e3016f0038c2bec00e302530038c095c00e3025d0038c369c00e307670038c18e400e309990038c15b400e305690038c0cfc00e302a70038c272c00e303150038c1b5c00e3050b0038c0ca400e302030038c2d8c00e30b110038c3adc00e303130038c136c00e30ae30038c01c403230a9500c8c23ec0323043500c8c10540323043f00c8c0ebc032303c100c8c355c0323010105f5401c60b9a007182e5801c6012e0071804c801c6012a00718586801c60b6a007182d8801c61d820071802c801c61446007182fa801c607ce00718208801c6081200718209801c6077a00718205801c6147200718545801c601de00718230801c608da007182d4801c6166e00718394801c600e2006a80c7c1734031f0acb00c7c01641599016f86d5805be1032016f830a805be10c2016f82e5805be0666016f80bc805be1ba2016f81aa805be0b9a016f868d805be0a2e016f81b4805be06ce016f80dd805be15f6016f86d3805be06a2016f82b0805be0ada016f82b4805be036a016f80c7805be00b2016f8211805be1142016f854a805be19be016f847d805be174a016f821a805be0bda016f8329805be016a016f82db805be126a016f80b780646068e0191843880646187605ee80b7c052402df035500b7c145c02df009900b7c025402df009b00b7c0ccc02df0e5d00b7c05bc0323019300c8c0d3c032304ad00c8c1be403230c9500c8c30440323050700c8c13ec0323022700c8c08f41025018f82e58063e0b9a018f804c8063e012a018f804d8063e0666018f81b48063e06ce018f840e8063e0822018f820a8063e0812018f820c8063e082e018f82d78063e016a018f80a48063e0b66018f82db8063e0bda018f80c780642036b051700dac267c036b02c500dac143415090191832780646108a01918785805ba031f034700c7c20fc031f0c3b043b405be1532016f8641805be06b2016f829381b9a027b00b7009ec2c54027b05cd009ec172c027b0d1b009ec145c027b0057009ec0254027b0333009ec2c34027b05b5009ec16c4027b0ec1009ec0da4027b0367009ec381c027b0c91009ec2efc027b0253009ec0944027b016f009ec0984027b07c5009ec1d9c027b0999009ec2d2c027b033f009ec0a9c027b09cb009ec142c027b050d009ec2d8c027b07cd009ec04f4031f005900c7c288c031f041300c7c1024031f041700c7c1064031f03d500c7c038c1b25) (ReplayFast.packedGroup 3 0xae1006cc16bc01b30357006cc0c0c01b30307006cc0c2c01b305b3006cc16dc01b305ed006cc193c01b30a4f006cc21dc01b30845006cc16fc01b305d1006cc034401b30a67006cc045c148100d186e8803460b9600d182e680346025e00d182d780346066600d185868034606d200d1806c803460b1600d1806880646168205f08068c172c01a305cd0068c04bc01a305af0068c16cc01a305b70068c17b401a303670068c0da401a308070068c02d401a3083f0068c12ec01a300970068c025401a3009b0068c2c3401a305b50068c16c401a305ad0068c3b0401a301630068c303401a308bb0068c31ac01a301470068c051401a300d100c8c210403230ea900c8c018411e900d9825d803660b96))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd982da803660b6200d981b48036604a600d9812d8036604ae00d9812e8036601b2013d86d5804f61bfa013d8720804f61966013d8533804f6150e013d808b804f61bba013d8520804f61686013d814c804f6052a0cfe806cc172c01b305cd006cc094c01b3000b006cc2c3401b305b5006cc16c401b3013d006cc2c5401b30b2f006cc04bc01b3) (ReplayFast.packedGroup 0 0x366001600d98199803660b9600d982e680366161a))))
def a7 : List (Nat × Nat) := [(5,0x7141c80af054821009c031), (56,0x1c5077839019c0c9057828012208e04201c009c031), (91,0xe2839019c0c9057828012208e04201c409c031), (104,0x7141e20e406702f815e0ad04f02400fe07d03c818409c031), (108,0x7142020e4057821009c031), (183,0x7203381820be05782a012008e0420138082031), (199,0xe283c019c0cc06402b009c031), (218,0x10007f03e41cc0c906082d8152091), (222,0x2fd03c019c0ac0540138082031)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x46d001fc0924007f05b1001fc002c007f005f001fc16cc007f05b7001fc16ec007f0615001fc2184007f0b17001fc36ac007f00d9001fc015c007f0097001fc0264007f0095001fc026c007f0333001fc3b04007f0369001fc0d9c007f003f002dc098400b700d5002dc228400b70a95002dc23ec00b7007d002dc26f400b709dd002dc276400b70849002dc17bc00b7005b0039c21c400e703d10039c23ac00e709130039c16a400e70b190039c1a1c00e70c770039c01cc010b00850072c063401cb09910072c266c01cb09a5063d403561bb600d5871c827d200fb05cb003ec092400fb013d003ec173400fb0b0d003ec16d400fb05b1003ec16b400fb08f5003ec0da400fb0367003ec00fc00fb0261003ec162c00fb012f003ec091c00fb05f9003ec16bc00fb0243003ec17c400fb000b003ec017c00fb05b3003ec16dc00fb05bb003ec185400fb0861003ec2c5c00fb0dab003ec036400fb0057003ec025c00fb0095003ec026c00fb0ec1003ec228400fb0a95003ec0e3c00fb0cdf003ec23ec00fb08f9003ec0e4c00fb036d003ec0e3400fb09bd003ec31fc00fb09d9003ec21cc00fb0a37003ec31d400fb00d5003ec16fc00fb007d0072c383c01cb033f0072c09c401cb0b050072c174401cb01490072c2ddc01cb01930072c042401cb06830072c20ec12f1007d82e5801f60b9a007d8760801f60136007d804a801f6012e007d8097801f60b5e007d82d9801f60486007d8586801f60be2007d82da801f6048e007d82fc801f60492007d82d8801f60b5a007d847a801f60b6e007d82dd801f610e6007d806a801f60b7e007d82ef801f6049a007d8127801f60132007d871d801f60ba2007d8073801f6157a007d803e80396032600e580728044e1a9608008073c0d7c01cf016b0073c332401cf05d70073c178c01cf02cb0073c085c01cf0545037a401f60b6e007d82dd801f600fa00e7855e8039e0ea200e780ca8039e107600e7801081fea01ab0367006ac058c01ab007d006ac319c01ab00c5006ac216c01ab019d006ac05f401ab0685006ac1fec01ab00210681400fe0b96003f82e6800fe027a003f8097800fe161a003f82da800fe048e003f82fc800fe0b5e003f8121800fe0be2003f8124800fe04a2003f8126800fe049e003f82d8800fe0016003f802f800fe0b66003f82db800fe0b76003f830a800fe10c2003f858b800fe1b56003f806c800fe00ae003f8198800fe012e003f804a800fe0136003f82d6800fe1d82003f81b4800fe06ce003f80e9800fe067a003f8131800fe1a3a003f80ee800fe1142003f854a800fe19be003f847d800fe01aa003f84de800fe13ba003f8435800fe0bde003f80b9800fe0be6003f8089800fe0b7e003f802d800fe02c6003f801f8039e11ea00e7803e8039e067e00e7805e8039e0c6200e787168039e118600e780738073e11ee01cf83ff8073e039e0df680eec0a4c0fdd00d582e680356148200d5802d803560b9600d5812480356147a00d5809780356161a00d582da80356048e00d582fc803560b5e00d58121803560be200d5812680356049e00d582d880356001600d5802f803560b6600d582db803560b7600d5830a8035610c200d5806c8035600ae00d5819880356012e00d5804a80356013600d5876080356114200d5854a8035619be00d5847d8035607f600d5820280356137a00d584ee8035602e600d584398035601aa01dd801f816fa00bf005d002fc017c03bb05f305204074e0b9a01d382e58074e06d201d382948074e0c9a01d384f48074e0c9e01d3843b8074e108a01d382e08074e0d1201d380e980776133a01dd80e68228203a705c100e9c14c403a7053500e9c14dc03a7052b00e9c196c03a705bf00e9c287403a705d100e9c2d6403a70ecf03c9404f6162e013d86d5804f601b2013d8005804f600ae013d8198804f60b96013d82e6804f6012a013d8199804f606d2013d809e8074e1c1601d386a18074e049e01d381288074e049201d381238074e032201d3859e8074e0a5201d383268074e0a5601d382968074e068201d3829a8074e13e201d382988074e17c201d385e58074e0d9a01d3830a8074e10c201d380df8074e053a01d384ce8074e039a01d384508074e152a01d3847d8074e174a01d384f48074e0bde01d382d98074e102601d382d78074e13c201d382d58074e1db601d380a48074e147a01d3851d8074e153e01d38039824ba039b036900e6c14c4039b034100e6c172c039b05cd00e6c0264039b009500e6c026c039b0b0d00e6c16d4039b05b100e6c0174039b081b00e6c17cc039b07bf00e6c16bc039b0a3d00e6c3b6c039b05b300e6c17c4039b0a2100e6c27a4039b046d00e6c193c039b087700e6c2114039b00f50741406fe0d9201bf8363806fe051201bf826a82ca2027b0b17009ec36ac027b000b009ec0ccc027b05cd009ec172c027b0369009ec0d9c027b0a87009ec04f4037f024f00dfc0934037f025100dfc090c037f024700dfc3774037f019100dfc33fc037f026300dfc0a54037f0c7300dfc1b1c037f027b01464064605320191831c80646189e06c8809ec002c027b05cd009ec2824027b05af009ec16cc027b05b7009ec172c027b0b0d009ec16d4027b05b1009ec227c027b0dab009ec0364027b0333009ec0da4027b0dfd009ec17c4027b013d00c8c162c0323029900c8c2d0c0323025500c8c096403230ca900c8c3294032308a102ee404f60016013d82e6804f61412013d82e5804f6161a013d82da804f60666013d8659804f60bf2013d82d7804f61bfa013d82f8804f60b66013d82d8804f6022e013d81b4804f6150e013d844f804f6162e013d86d5804f601b2013d81b3804f6027a019181318064619360191814a8064619460191851e80646168601918716806461142019180fe8064603f6019181a380646147e0191861a828ea027b0dfd009ec32cc027b0ddd009ec36ac027b05cd009ec172c027b0369009ec14a4027b09e9009ec3b54027b08a1009ec0a741685) (ReplayFast.packedGroup 3 0xd7f0084c22840213099d00e64039e049200e781288039e066600e785f08039e01ca00e785708039e162a00e7873e8039e166a00e783638039e039605288072c374401cb00850072c14a401cb02a50072c27d401cb06bd0072c0b2401cb02b906d340216053e07ee801fc0364007f000b001fc015c007f05cb001fc1734007f0b0d001fc16d4007f05b1001fc0da4007f0dab001fc2c5c007f013d001fc01f4007f0e0b001fc00fc010b02510042c092400e5007d8533801f6022e0a408039c2f8400e70dc70039c016c00e70e0f0039c38b40a51005b814b8016e05220528801fc172c007f05cd001fc04f4007f012f001fc2c34007f05b5001fc091c007f05f9001fc16bc007f0243001fc17c4007f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x113843b8044e0b660113841f8044e0cb6011385678044e108a011382d78044e0b7e011382d58044e02c601138629828f202130b150084c0da4021305cb0084c1734021300570084c002c021300d90084c00fc021300e70084c091c021302430084c0924021302510084c093c021303330084c1b1c021301cb0084c14a40213064d0084c3a740213) (ReplayFast.packedGroup 1 0x113819f8044e06d2011382948044e0c9a0113850f8044e1d3a0113856a8044e0d42011385e88044e06820113829b8044e0a6a011385e58044e0c9e))))
def a8 : List (Nat × Nat) := [(31,0x7141c80cf057821009c031), (45,0x3901c20d4068833c18a084), (47,0xbf40a804801c4082031), (57,0x8003f81dc0e4070833c18a0a004f023810804e), (62,0xbf40ac0540240082031), (66,0x4001e20ee07083341820ad), (106,0x8003c41dc0e406a033c1920c5058023810804e), (114,0x4001e20e4070835018a0c105802bc15a084), (115,0x4001fc0e4070833818a0c105f82bc15a0a80420138082031), (132,0x7141c80d006402fc15e0ad048821009c031), (137,0x1c508003f81c80e006883381980c805d02b414009e048821010004e), (200,0xee067832418a0b0050024411c04e), (223,0x1dc0de068033c1600ad050024411c04e), (233,0x32e87142000fe07203801980c805d02e016c0ad054028013c08402700ec06e031), (238,0x4001e20ee06783341820ad)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb78504802de037a00b7803e802de0b5e00b786e8802de162a00b782d9802de026200b78746802de0d7e00b7835e802de010600b7812a802de04b200b7812883292010703690041c1b24010707250041c09cc15a9007180ff801c60d9200718392801c604e60d7c802bc00fc00af00d9002bc002c00af0333002bc173400af05cb002bc0da400af00570038c01c40107012f0041c2b84010705af0041c03940107013102d9401c601b2007182e5801c6066600718041801c60a460071802b801c60b420071801f801c600160071858a801c603fe00718705801c61896007186e8801c6016e0071803882b32016f0b15005bc00fc016f000b005bc1734016f005d005bc02dc01a303f90068c15d407f9005780418015e0b96005782918015e007e0057806c8015e00160057802b80346066600d182e680346161a00d182da803460b6200d180688039e162a00e7875e8039e1c1600e781aa8039e1ba200e780848039e01ce0113809e8044e02d60113802e8044e0226016f82f9805be115e016f80fd805be19e6016f80e3805be0a06070680b5c206402d7061500b5c218402d705cb00b5c173402d7009500b5c026c02d7033300b5c3b0402d7036900b5c0d9c02d7042500b5c110c02d7040100b5c228402d70a9500b5c23ec02d70acd00b5c10b402d703af00b5c36ec02d7026300b5c326c02d700af00b5c02c402d700e100b5c176c02d70b3100b5c264402d7018900b5c066402d70bc500b5c1d4c02d703c100b5c0cfc02d701fb0745404f60a32013d80fe825ca022705cd0089c0424022705cb0089c148c0227009b0089c0ccc02270ec10089c0da40227005d0089c206c022703f90089c16bc022705750089c034c022705b30089c0ff4022705b70089c326c022701cb0089c17b40227013d0089c0b4c0227069b0089c1434022707110089c199c022702b304e24039e0b9a00e780058039e007e00e782e58039e010600e780688039e162a00e787058039e1ba200e780848039e066600e7875e8039e065e00e785f18039a021303ff0084c0174087d00e786e88039e00ae00e780848039e0c9e00e780738044e0b8208448084c162c02130dd10084c2c540213003f0084c002c021305cd0084c172c021305ed0084c2014021305b70084c16cc021308130084c16bc0213081b0084c017402130ca700384039e0b1600e7858a8039e007e00e780058039e0b9a00e782e58039e012e00e7804d8039e161a00e782da8039e0b6200e787608039e06d200e781b38039e114200e7802e8039e016e00e782f98039e07ea00e781fe8039e077600e780fe8039e03f200e7851e8039e147e00e7805a8039e019e00e780778039e003200e7844b8039e08c20a048068c00fc01a300d90068c002c01a300570068c173401a305cb0068c026c01a303330068c3b0401a303690068c0d9c01a3012f0068c2b8401a305af0068c374401a305b30068c16dc01a301310068c17b401a3064f0068c225401a308770068c211401a305c10068c034401cf05290073c201c01cf09f50073c194c01cf00b50073c0d4c01cf02cf0073c0b2401cf05e70073c20fc01cf05bf0073c369c01cf05d90073c03b401cf02b90073c057c01cf07c90073c1bb401cf033f0073c06040b0100d1802b80346007e00d182e5803460b9a00d18097803460b5e00d182d9803460b6e00d182f6803460c9e00d18422803460b8200d1800580346010600d180b780346165e00d18570803461ba200d182918034601b200d181998034606d200d183f78034605a200d1814080346139e00d183688034615ca00d18286803461bbe00d184e1803460ba200d18068816fa010705cb0041c148c0107003f0041c208c010700d90041c002c010700570041c0ccc010705cd0041c2c34010705b50041c0da4010703670041c093c010702510041c0924010702430041c091c010700e70041c020c0213012f0084c2b84021305af0084c17e402130dd10084c16cc021305f10084c16dc021305ed0084c193c021308770084c2114021305c10084c0424022701d30089c174c022707ef0089c0b44022702810089c273c022700af0089c1b4402270ae50089c14340227083f0089c377c022709c30089c17440227094302df404260bda0109832780426108a0109844a8042608da010982e6804260b960109804b80426012a0109804d804260666010981b48042606ce010982c58042613ea010984038042606a6010981678042605920109832980426016a010982df804260bce0109841f8042610b6010982ec80426033a010980be80426134a085c8041c0da4010705cb0041c1734010700570041c002c010700d90041c00fc010700e70041c090c010702490041c0944010708190041c1854010708610041c026c010703330041c3b04010703670041c2c54010700830084c162c021302610084c02dc02130be30084c18e402130b350084c3a34021304250084c0f74021304350084c2a54021308fb0084c10fc021303c10084c0c540213033f0084c0064021300b50084c03bc0213087305c74020e162a0083818c8020e06d2008382e58020e0b9a0083802b8020e00160083806c8020e007e008380738020e0486008381248020e04a2008382918020e065e008381988020e012e0083804c8020e012a0083804d8020e0666008387608020e06ce008380848020e067e008380898020e067a008380e58020e0e4a008381518020e04fa008384e78020e0d8a008386498020e0a16008382868020e0622008381968020e042a008385e58020e0e22008385888020e0f16008381878020e035a0083809e8020e0bda008382db8020e101a008382d98020e1026008380598020e0b5e008384f08020e0b560083840d8020e08da008386a28020e147a0083802e8020e1a0200838041805ae07d6016b81cd805ae14c20610809ec2064027b064f009ec21dc027b08a1009ec2114027b005d009ec1704027b05bf009ec0fe4027b03f5009ec0f3c027b03bb009ec2544027b0163009ec245c18a5) (ReplayFast.packedGroup 3 0x3f874e800fe15aa003f80c7800fe1596003f8327800fe0b66003f83dd800fe00aa003f8422800fe0b5e003f843b800fe0b56003f840d800fe0a2e003f8503800fe15f2003f837c800fe0e3e003f8194800fe0ba2003f81a7800fe1022003f801f8015e1cfe005783198015e1496005781128015e067e005781718015e115e0057812f8015e1476005782938015e0b7e005780788015e13a6005780ae81d3a007f0099001fc0254007f009b001fc07f4007f01f9001fc07ec007f0a3f001fc3414007f0a3b001fc038c007f0907001fc01bc007f0153001fc01ac007f046f03a04002e0666000b82e58002e0b9a000b85868002e0b6a000b82d88002e06d2000b8005800fe01b2003f801f8015e00ae))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5ab002ac207400ab0a3f002ac28f400ab0a3b002ac016400ab0461002ac228400ab0a95002ac23ec00ab08ed002ac275400ab05ef002ac03ec00ab00f1002ac204c00ab00190502400fe06d2003f8005800fe098e003f8266800fe06ce003f8133800fe0996003f8345800fe0fea003f82e5800fe0b9a003f804c800fe0136003f8199800fe1d82) (ReplayFast.packedGroup 1 0xab0831002ac185400ab0861002ac173400ab05cb002ac025c00ab009b002ac3b0400ab))))
def a9 : List (Nat × Nat) := [(5,0x38a0e4057821009c031), (31,0xe2839019c0af056024409c031), (42,0x17e038a0fe07e03c01c00ba0560278138098042814009c031), (56,0x1e20ed07483841a00c506082c012208e), (65,0x197438a0ed074834019c0b0050024411c04e), (158,0x2000c105f02b4132091)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb8b0073c05f40fd10069810082a8200af0055002bc002c00af05cb002bc173400af003f002bc04bc00af05af002bc16cc00af09d5002bc193c00af0845002bc174400af068b002bc1fd400af0ad5002bc36ac00af0895002bc39e400af0369002bc131c00af04cd002bc0d9c00af0267002bc026400af0095002bc026c00af0333002bc2c3400af05b5002bc16c400af05f1002bc090c00af0b41002bc097c00af0cfd002bc01f400af08a1002bc043c00af06f9002bc2a8400af0201002bc0c0c00af096f002bc0d3c00af0329002bc17e400af05bf002bc398400af014b002bc198400af0335002bc055c00d100558005801560b96005582e680156007e00558097801560b5e005582d98015613aa0055832780156108a005582e880156112a00558345801560fea0055856a801561cf2005581b480156098e005582668015606ce005581338015601320055804a8015601360055819980156161a005582da801560b620055812a8015604b2005581288015604ba0055802a8015e19fa0057803e8015e1142005780878015e0df2005785508015e0402005786d38015e12de005781a78015e0652005782fc8015e02960057802b8039e01a200e782f88039e01b200e7819a8039e09fe00e780348039e0e3200e780ab8039e0cc205be806cc3b6401b302f3011e4034606ce00d181b48034604ce00d18345803460fea00d183318034613c600d186ee8034602ae00d187388034606b2073e802bc36ac00af021b002bc15bc00af05f1002bc377400af0d6f002bc278c00af0e71002bc170400af0157002bc0d641169005582e5801560b9a0055812c8015604aa0055800580156007e00558097801560b5e005582d98015613aa0055832780156108a005582e8801561cf2005582f380156112a005581b4801560992005582668015606ce0055813380156012e0055804a8015601360055819980156161a005582da801560b620055868d801560e3a005585c0801561ae60055802f80156065a0055810b801560be2005581a9801561142005586d3801560bb20055816780156069a005582df801561cc20055869c801560fd20055819a8015602fa007e801fc002c007f0831001fc1854007f0861001fc0da4007f04c9001fc131c007f04cd001fc0d9c007f0267001fc1a2c007f07f5001fc0ccc007f05cd001fc172c007f003f002ac346c00ab0523002ac1c7400ab0d73002ac085c00ab0da7002ac015400af05b3002bc16bc00af05ab002bc206c00af005d002bc015c01a30e9d0068c36ac01a30b850068c280401a301db0068c1a7c01a30a950068c0cfc01a3029b0068c39fc01a305ef0068c094401a301fd0068c07e401a3025d0068c166401a3097b0068c28fc01a30a3d0068c2fc401a305590068c082401a30a9d0068c23ec01a308110068c19e41749005782e68015e0b960057801f8015e1a360057802a8015e0b66005782d78015e10360057802e8015e0b56005781998015e06d2005780058015e099a005782648015e1702005784098015e1ae6005782918015e0e3a005782638015e0d16005783fa8015e0136005783278015e1142005784228015e1ba2005783dd8015e170a005781678015e0b7e0057843b8015e00ae00d1857a80346060e00d1828d80346143e00d186fa8034602c600d1819f8034601b200d180fc8034601a200e7807d828f201b3051b006cc39fc01b3022304d640346063200d181288034603f200d185238034618a60a3c802bc0da400af05cb002bc002c00af05cd002bc00fc00af0d1b002bc015400af05b3002bc16bc00af081b002bc017400af08a1002bc1eec00af0877002bc0ccc00af04cd002bc132400af0d73002bc0b3c00af064f002bc211400af05bf002bc131c00af0b85002bc16ac00af0b81002bc204c00af0353002bc148c00af071d002bc085c00af0319002bc0d9c00af0267002bc1a2c00af07f5002bc025c00af0095002bc026c00af0ec1002bc174400af00b7002bc2b4c00af00570068c0cfc01a309870068c18cc01a303170068c075c01a302230068c096401a3025d0068c28f401a30a470068c03c401a309410068c03d4182d00b78263802de099600b7828c802de03fa00b7835c802de1d7206e4802bc193c00af0845002bc16fc00af0887002bc015c016f083f005bc03d4016f05c1005bc293c016f0a3d005bc092c016f01d700914015e01c60057825d8015e19ea005786b68015e01da0426802ac00fc00ab0369002ac172c00ab0523002ac002c00ab0333002ac1c7400ab0217002ac369c00ab04cd002ac132400ab0d73002ac173400ab0d1b002ac131c00ab0367002ac099c00ab068b002ac1fd400ab0b0d002ac16d400ab05b1002ac275400ab0ad5002ac193c00ab0dab002ac2e1400ab0a01002ac076c00ab0845002ac2a5400ab069f002ac0cfc00ab029b002ac39fc00ab005d002ac21dc00ab0251002ac07f400ab01f9002ac097400ab05f3002ac166400ab097b002ac2fc400ab0a3f002ac28f400ab0559002ac082400ab0a9d002ac170400ab07bf002ac19e40ba1003f81b4800fe0016003f8264800fe098e003f82e5800fe0b9a003f8586800fe0b6a003f82d8800fe007e005585c28015600aa005785048015e113e005782d78015e1142005784ea816ca00ab003f002ac36ac00ab01db002ac0ccc00ab05cd002ac172c00ab0369002ac002c00ab0e7f002ac094400ab0641002ac0cb400ab0987002ac0cfc00ab01fb002ac07e400ab01fd002ac096400ab0255002ac132400ab04c7002ac20cc00ab0b85002ac133400ab0367002ac099c00ab068b002ac1fd400ab0095002ac026c00ab0b0d002ac16d400ab010f002ac28a400ab071f002ac369c00ab035d002ac2bd400ab0351002ac086c00ab0567002ac377400ab0e71002ac15c400ab06db002ac015400af05af002bc17e400af05b3002bc17c400af0e79002bc275400af046d002bc226c00af064f002bc228400af0845002bc393c00af05c1002bc27ac00af0c25002bc06541715) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5781998015e161a005782da8015e00ae00d183318034601ce00d1876c80346021200d182fc80346022600d18087803460df200d185508034612de00d181a780346065200d180a580342022703330089c2c34022705b50089c16c40227005f0089c01f4022708a10089c0b3c1ae50109819980426161a010982da804260b62010981238042600d20109812f8042600be010981818228201cf064f0073c211401cf08950073c132401cf04cd0073c025401cf009b0073c0ccc01cf0b0d0073c16d401cf05b10073c0cd401cf08e70073c091c01cf025f0073c01a401cf005f0073c01f401cf08a10073c293c01cf071d0073c35cc01cf02c90073c0c0c01cf032d0073c0d4c01cf05d90073c16fc01cf) (ReplayFast.packedGroup 2 0x55802a8015e0016005782e58015e0b9a0057801f8015e025e005782d78015e0b66005784ea8015e0c9e005784228015e0ba20057873c8015e0bce0057844a8015e06d2005782648015e098e005782668015e06ce005781338015e0d16005783fa8015e01320057804a8015e0136))))
def a10 : List (Nat × Nat) := [(31,0x38a0e4057824409c031), (42,0xe283e01c80bc05c02bc09c031), (52,0x3141700b705802bc152085), (91,0xf807003501900c50608264122085), (108,0x1f00eb07203501980c806282f81780bb05c02c815403a), (137,0x6b107e83041500a40480230082031)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5dd00a9c212402a7084700a9c396402a70b3900a9c36ec02a70a3b00a9c07fc02a701fd00a9c07e402a705db00a9c17bc02a70a3f00a9c28f402a7086300a9c244402a700ef00a9c038c02a7046100a9c28e402a7075100a9c16a402a7010100a9c03fc02a70b1900a9c1da402a709b5031e4052e0b9a014b82e58052e161a014b82da8052e0016014b868d8052e0212014b84fe8052e0b66014b82db8052e0b76014b830a8052e10c2014b80288052e007e014b807e8052e0136014b81998052e1d82014b81b48052e06ce014b819e8052e04c6014b864d8052e0396014b851e8052e01ce014b866f8052e174a014b84508052e152a014b84de8052e0bda014b84358052e0bbe014b872c8052e1636014b859e8052e052a014b851d8052e0db2014b80ff8052e03fa014b81888052e0bde014b851f8052e16aa014b84888052e01be014b83f58052e01fe014b82df8052e0ea2014b81698052e141e014b80748178a021300530084c0174021305f7040d4039e039600e787468039e0e3600e786ea8039e04ba00e785a48039e13f600e783638039e099e00e7827181bf201a305cd0068c002c01a305cb0068c346c01a309fd0068c16cc01a300510068c00fc01a300fd0068c025c01a3009b0068c0ccc01a30ec10068c0da401a3064d0068c14a401a30a250068c2b5401a309e90068c14b401a305370068c14d401a305310068c2c6c01a3064f0068c228401a30ecd0068c2f2401a308450068c36f401a3029d0068c16fc01a308770068c174401a304bb0068c01fc01a3025b0068c097401a30a4f0068c2d2401a30cf10068c1a2401a301c30068c39ac01a30b450068c28ec01a306cf0068c28fc01a300f10068c0d4c01a300e306b6401fe053a007f86de801fe1636007f8294801fe0a5a007f868d801fe0d7e007f835e801fe0592007f8735801fe0d46007f82ab801fe1ae2007f84c0801fe0986060a8028c172c00a305cd0028c002c00a3003f0028c0c6400a300fd0028c026400a3009b0028c0ccc00a303690028c0d9c00a304c10028c1fd400a3068b0028c099c00a304cd0028c132400a30051003fc01fc01a30d1b0068c35cc01a30c070068c27f401a30a250068c0d4c01a30da70068c16cc01a309d50068c2b5401a3064f0068c228401a302d50068c211401a307bb0068c0a7401a302cf0068c174401a308770068c02dc01a306330068c16fc01a30a3f0068c096401a302510068c097401a304bb0068c038c01a30a470068c1af401a300f10068c0d3c01a30bc70068c06140e81007f8028801fe06ce007f81b4801fe04ce007f8345801fe0fea007f8260801fe0b96007f82e6801fe0016007f801f801fe01fa007f8199801fe161a007f82da801fe0b62007f8691801fe1392007f82d9801fe1cf2007f84ea801fe15aa007f8327801fe112a007f8450801fe108a007f86de801fe0f76007f814e801fe0ba2007f843b801fe016e007f8319801fe147e007f812e801fe01c6007f835f801fe0ff2007f803f80346141200d182fb80346009e00d180248202200ff0333003fc00fc00ff029d003fc36f400ff0633003fc097400ff06bf003fc03f400ff0987003fc076400ff0a3d003fc096400ff0845003fc131c00ff04cd003fc025400ff0b0d003fc29fc00ff0a07003fc1ec400ff0e5b003fc370c00ff096f003fc170400ff02c7003fc158c00ff0145003fc03ec00ff05bf003fc2f0c00ff0c2d02f84014606d2005182668014606ce00518133801460d16005183fa801460b96005182e68014600160051801f80146161a005182da8014600a2007f802a801fe101e007f82d9801fe13aa007f856a801fe00fe00d1869180346141200d1857c8228200ff068b003fc1fd400ff05cb003fc173400ff003f003fc346c00ff0a25003fc228400ff030706f940156009e005580248015610360055868d8207200a303690028c131c00a304cd0028c1a2c00a307f50028c172c00a305cd0028c002c00a3003f0028c0ccc00a30b0d0028c16d400a305b10028c16bc00a305f70028c16cc00a300530028c013c00a300490028c275400a30ad50028c228400a30dbd0028c0a7400a309190028c0c1c00a30df50404400fe01fa003f8586800fe0b6a003f8097800fe1482003f8028817da001705cb0005c1734001700950005c026c001703330005c2c34001705b50005c16c4001703690005c0d9c0017000b001fc1fd4007f068b001fc099c007f04cd001fc131c007f04c9001fc00fc00ab012f002ac16bc00ab05b3002ac275400ab064f002ac211400ab0055003fc2bd400ff051b003fc170400ff0057003fc017c00ff007d003fc044c00ff08a1003fc148c00ff071d003fc2e0400ff0d73003fc0b2400ff05bf003fc0c1c00ff032d003fc17c400ff0353003fc01fc01a306710068c091c1c85007f82fc801fe1bba007f8236801fe1ce2007f85c5801fe06b2007f80be824a200af0b0d002bc16d400af05b1002bc346c00af0855002bc33f4114100558005801560b96005582e680156007e00558097801560b5e005582d98015613aa0055832780156108a0055844a801561cf2005581b480156098e005582668015601320055804a8015601360055819980156161a005582da801560b62005582e88015600aa005782808015e0a3a005782918015e0a4e005782f88015e00fa005782df8015e021e0057837c8015e1542005780348015e12de005781a78015e0652005782fc8015e0296005784f18015e02ae0660802ac002c00ab05cb002ac173400ab003f002ac04bc00ab05af002ac16cc00ab09d5002ac193c00ab0845002ac174400ab0e79002ac179c00ab0895002ac0da400ab04c9002ac133400ab0097002ac025400ab009b002ac0ccc00ab0b0d002ac16d400ab05b1002ac015400af0513002bc145c00af05f9002bc017c00af007d002bc044c00af08a1002bc1c7400af0b81002bc35cc00af02c9002bc16fc00af032d002bc17c400af0353002bc176400af0165002bc1fa400af046d002bc05f400fd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xfd00b2c3c1c02cb003f00b2c0c6402cb009700b2c026402cb009b00b2c3b0402cb025900b2c094402cb01ff00b2c07f402cb01f900b2c097402cb0a4700b2c21dc02cb0a3f00b2c28f402cb00ef00b2c03d402cb00e300b2c118402cb075100b2c040402cb00ff00b2c1f9402cb082f03974055e16360157859c8055e1b7a0157812e8035202a7036900a9c0d9c02a7014b00a9c034402a7026100a9c173402a705cb00a9c2c3402a705b500a9c002c02a70d1b00a9c042402a709fd00a9c16cc02a705b700a9c16ec02a7061500a9c218402a7005100a9c00fc02a700fd00a9c025c02a7009900a9c026c02a7033300a9c3b0402a70ba500a9c228402a70a9500a9c26f402a709d900a9c17b402a7) (ReplayFast.packedGroup 2 0x13c1784004f0f070013c3b04004f09bb0013c25c4004f03450013c3714004f053f0013c0d1c004f0cf90013c2054004f08e50013c28fc004f001b0013c009c11fd016b8077805ae01ea016b8472805ae0206016b85ad805ae0ea2016b8063805ae14ba016b800d825a202cb))))
def a11 : List (Nat × Nat) := [(5,0x1c507202bc09c031), (19,0x6b12e804001c20d806a03241820a0048815008203e00f807401c004), (31,0xc10570240082031), (40,0x1c5072021409c031), (42,0x5f8060810406202f), (43,0xd620f906082bc1520a40480220082031), (63,0x4001f00f1072033c1980c806283041600ad048821009c041), (104,0xe283e01c80cc06402b409c031), (115,0xf1072035019a0c506082c015c0ad04f0244108041), (132,0xc6c0ae05401c4082031), (165,0x7141f00e406682b409c031), (169,0x7141f00f007202b409c031), (171,0xf1072035019e0c906283041600ad048821009c041), (178,0x35883501820ae05682840f20540268104062004), (181,0x35895501f00d404001840a804d02280f807802000f807401c004)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2787328009e01de0027842c8009e020207508006c0144001b05cb0006c1734001b000b0006c00fc001b00fd0006c025c001b009b0006c0ccc001b0b0d0006c16d4001b0ec10006c0da4001b00270006c348c001b09c90006c16cc001b05b70006c16ec001b06150006c2184001b00490006c0034020709bd0081c269c020705ed0081c2c6c02070b4b0081c07fc020701fd0081c07e40207025d0081c07ec02070a3f0081c28f402070e2f0081c28ec02070c970081c2e9402070a950081c1184020709110081c038c0207010300a2c0cec028b01bb00a2c0a64028b086b00a2c27fc028b00ef00a2c0c54028b075100a2c04040e51010382e58040e0b9a010380058040e01fa0103801f8040e004e010384e48040e0b66010380068040e134e010381b48040e00a2010381998040e161a010382da8040e0092010382db8040e0bda010385a58040e03fa0103851f8040e1a46010382dd8040e0c2a010384308040e04ba010387178040e174a010380ff8040e192e010380718040e137a010380fc8040e147a0103854a8040e12220103866f8040e03f60103851d8040e04a20103812a8040e1636010382de8040e0136010387608040e06ce010384f48040e0ba60103814a8040e0fd6010382df8040e17e20103847d8040e009e010381aa8040e020601458188805160f4a0145807f80516031201458427805161cba014580a382002020705170081c27fc02070a290081c0a14020702830081c14340dfd004f82db8013e0bda004f84f48013e052a004f84d38013e0b96004f828b8013e0b9a004f81b48013e1c3a004f868e8013e009e010384ff8040e1452010381428040e0a1a06fe8027c0a54009f0b270027c06bc009f02750027c2604009f053b0027c167c009f055f0027c38a4009f055702c7400360b9a000d82e580036161a000d82da800360016000d8013800360092000d86918003600a2000d801f800360666000d81b4800360c9e000d845080036108a000d82e880036001a004f80278040e02060145858d805161b7a0145814e8051616960145858f80516169201458364805160a560145859380516035e0145826f805161302014582cf805160a960145815d805160c1a0145854981a720207064f0081c2114020705cb0081c173402070b0d0081c16d40207000b0081c348c020708a10081c03f402070f070081c0124020709c90081c16cc020700510081c00fc020700950081c026c020703330081c3b04020703690081c0d9c020708230081c2b54020701310081c32b4020705d30081c326c020702a30081c02bc020700b10081c28f402070b130081c0c5c020701450081c3894020703030081c293c0207030b0081c16fc020708970081c21dc020700df0081c054c02070a3b0081c23940207010304614054e062e015380e48054e13f2015383d98054e0622015382678054e147e015384ac8054e001205a680a2c193c028b084500a2c3c1c028b035500a2c36e4028b05c100a2c225c028b0b0300a2c0634028b019900a2c2394028b073900a2c28ec028b032100a2c1494028b07a900a2c1e84028b034500a2c18c410ed004f80068013e0c9e004f84228013e0ba2004f82e58013e0b9a004f85868013e0b6a004f80058013e004e004f86918013e1142004f844a8013e0092004f84e48013e0b66004f80288013e007e004f807e8013e012a004f804d8013e06d2004f81b38013e03fe004f80fe8013e03f2004f812e8013e03f6004f843b8013e147e004f851e8013e1476004f80718013e009e014584118051615aa01458098805160ba601458151805161c6201458057805160162014583f58051606aa014586dc8051601ea014582df805160b82014584d7805161606014581a7805160aaa014580cd8051612de014580a281b82009f064f0027c2114009f05d10027c025c009f009b0027c0ccc009f0ec10027c2c6c009f0dbd0027c0a74009f06bd0027c1afc009f03530027c052c009f03410027c03d4009f02bb0027c369c009f02c70027c16fc009f04bb0027c03c41ad9004982d8801261412004982fb80126009e004980248202202970dbd00a5c14a402970e2f00a5c09e4029706a300a5c155c1301000d82e5800360b9a000d8586800360b6a000d800580036004e000d8691800361142000d802880036007e000d81998003606d2000d81b38003604c2000d80068052e1636014b86de8052e0322014b812e80352001b05cb0006c1734001b003f0006c2c34001b05b50006c348c001b08a10006c0aa4001b03690006c0d9c001b02610006c162c001b09c90006c16cc001b05b70006c03f4001b03330006c268c001b0cad0006c201c001b02c30006c06ec001b00b50006c3254001b00d10006c28f4001b000d00a5c28ec029701fb00a5c1b24029709fb00a5c13641d6d00d180fc82db2001b09c90006c16cc001b05b70006c201c001b09a30006c00fc001b0b0d0006c16d4001b0d230006c2284001b02a90006c193c001b08450006c1744001b00fd0006c3c1c001b009b0006c3b04001b000d0068c0c5c01a3066b0068c1d9c01a304070068c07fc01a301fd0068c21dc01a30a3f0068c03bc01a300f50068c038c01a30beb0068c04040ea1000d801f800360552000d807e800361e0e000d804b80036012a000d804d800361d82000d80b58003610ee000d80ff80032004f00510013c172c004f05cd0013c002c004f003f0013c03f4004f00970013c0254004f009b0013c0ccc004f0ec10013c0da4004f03670013c346c004f09fd0013c16cc004f05b70013c052c004f00d10013c0984004f01530013c3a34004f01570013c17b4004f0cad0013c201c004f064f0013c3c1c004f00b50013c2114004f05d10013c0594004f0b350013c3ab4004f03170013c2c94004f0a3b0013c28f4004f016b0013c21dc001b030b0006c193c001b08450006c00fc001b00fd0006c0254001b03330006c009c001b03430006c0abc001b0efd0006c3b7c001b0a3f0006c003402df05c100b7c225c1341) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x3330013c0da4004f03670013c162c004f02610013c0b14004f00270081c2284020703070081c3a3402070e250081c38bc02070bf3044c4009e001a002782e58009e0b9a002780058009e007e002784cf8009e0a1a002780dd8009e06d2002781b38009e04c2002782c58009e06760027868d8009e1392002782d98009e0b6e002785868009e0b6a002786918009e00a20027807e8009e012e0027804d8009e0666002787608009e137a002782f68009e10d60027858d8009e16960027814c8009e13fe002780ff8009e03fa002780fc8009e04ba002780fd8009e062a0027834b8009e147e0027851e8009e1c5e002783e68009e14760027826f8009e192e0027854a8009e0686002781368009e08c2) (ReplayFast.packedGroup 2 0x40e0a36010381838040e1502010381608040e0a52010387468040e1bae010383608040e0ac2010386d38040e0aba010382ad8040e155a06f08013c172c004f05cd0013c2c34004f05b50013c002c004f0d1b0013c348c004f000d0013c2bd4004f00510013c00fc004f))))
def a12 : List (Nat × Nat) := [(6,0x1c507c039009c031), (19,0x38a0e406482a409c031), (36,0xc6c0ae05602a0082031), (39,0x358197438a10007e83e01e00ee07203201780b0054824411c04e), (104,0x34018a0c1058027c122088), (129,0x1f20f1072032018a0c105802a4122084), (165,0x4001f00f107683a41c80d4068033c1900c50608238108041)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5b3005cc1074017305af002a40146107e00518584801460336005180ce8014616a2005184208014602c20e6c800dc193c00370845000dc0da40037000b000dc15340037054f000dc0d9c00370265000dc165400370593000dc0d2c003705cd000dc172c00370097000dc026400370095000dc026c00370333000dc3b0400370caf000dc16cc003705af000dc04bc00370055000dc203c0037000d000dc35dc00370877000dc006c00a304270028c02bc00a300270028c0d5400a302d70028c170400a3083f0028c2c2400a301990028c066c00a30c630028c0cfc00a300bd0028c02e400a309e50028c274c00a3030702e84009e06ae002783278009e108a002783678009e0da2002785378009e067e002785278009e0ba2002786318009e107e0027825d8009e01be002780c08009e16160778800dc0da40037000b000dc153c003705cb000dc173400370caf000dc16cc003705af000dc04bc0037054d000dc003400370d77000dc21dc00370357000dc01540037080f000dc193c00370845000dc0d9c00370265000dc0d2c00370097000dc02640037009b000dc0ccc00370ec1000dc02d40037001b0013c2734004f06d10013c29bc004f033f0013c293c004f05d10013c20fc004f04bb0013c31ac004f01610013c2324004f0a5d06ae4006e06d2001b80058006e0a9e001b82e58006e0b9a001b86578006e0b66001b82d78006e025e001b82a68006e001a001b86bb8006e10ee001b80768006e06ce001b805a8006e00aa001b84078006e0c9e001b84228006e0696001b804a8006e0136001b81998006e1d82001b81aa8006e05ae001b82e08006e107e001b85848006e0332001b80ce8006e0b02001b819f8006e018a001b84f28006e178e001b818381742001b000b0006c32bc001b05b30006c16bc001b05950006c164c001b05cd0006c172c001b08a10006c063c001b005d0006c346c1035000b82e58002e0b9a000b804a8002e0136000b81998002e161a000b82da8002e1d82000b81b48002e06ce000b800580036007e000d802880036001a001b857a8006e0a36001b80138006e13fa001b80848006e0092001b82d98006e0b6e001b800d803060c9e00c1845080306108a00c18183803060b8200c186f980306026200c18746803061bea00c181aa803060182015382948054e100e0153857b8054e17e6015383298054e016a015385188054e0b7e015382f08054e0686015380a980596055a081680a9c03b402a7083f00a9c1d4402a701990584403060b9a00c1800580306004e00c184fe803060b6600c182e580306161a00c182da80306009200c1801f80306001a00c1808480306003600c1845080306060e00c186f980306026200c1802880306066600c181b480306193600e6800dc17340037000b000dc009c003709fd000dc16cc003705b7000dc172c00370b0d000dc16d400370049000dc00340037003f000dc17b40037001b0060c0c1c1be5001b81b48006e0b96001b81998006e0b9a001b80058006e007e001b80068006e004e001b84fe8006e0b66001b84d38006e0b6e001b82f68006e00a2001b858d8006e0182001b82dd8006e0c2a001b85868006e0b6a001b80248006e0a46001b80848006e0a36001b81ae8006e01fa001b866f8006e152a001b84248006e108e001b86dd8006e0bb6001b84318006e1472001b82d48006e1632001b82f78006e0036015382df8054e0c5e0153871d8054e0ae2015380a38054e18fa015385f98054e173201538333827a2028f05b700a3c17b4028f0b1b00a3c269c028f036900a3c38ac028f0e0100a3c0a5413d100c18184803061b8e00c180ff8030605360e9a800dc003400370af5000dc17340037000b000dc009c003709fd000dc16cc003705b7000dc16ec00370615000dc2184003705cb000dc2c34003705b5000dc0424003708fb000dc2a54003700fd000dc0da400370049000dc01440037003f000dc269c003705ed000dc396400370a3b000dc26f4003705bd000dc025c00370099000dc026c00370333000dc3b0400370367000dc21c4003700f1000dc051c003705d3000dc21ac00370b39000dc07f4003701f9000dc28fc00370a3d000dc118400370153000dc319c00370937000dc031c003700c1000dc340c00370765000dc05840037001b03ea4054e08c2015380788054e0202015380c08054e0fca0153861f8054e00360153862182002028f05cb00a3c1734028f000b00a3c03f4028f036900a3c2c34028f05b500a3c009c028f004900a3c0144028f003f00a3c27f4028f05b300a3c269c028f05b700a3c17b4028f0e5900a3c28ec028f00f100a3c16ec028f010900a3c2a54028f000d00a3c2bd4028f061500a3c2184028f08fb00a3c26f4028f087100a3c0d24028f084700a3c36ec028f05db00a3c2774028f009500a3c026c028f033300a3c3b04028f036700a3c0cec028f063100a3c27a4028f00ff00a3c0664028f0b3d00a3c317c028f01fd064e4009e0b96002780068009e0a360027857a8009e00a2002782e68009e00160027801f8009e01fa0027804b8009e01320027804a8009e0136002781998009e161a002782da8009e1d82002781b48009e1a36002786918009e1392002782d98009e0b6e002782dd8009e0c2a002784308009e004e014780818051e19be014785648051e11420147854a8051e11f60147858d8051e0b7a014784de8051e13ba014784ec8051e134e014784f48051e1092014784238051e0ba6014785a58051e1936014785ee8051e052a014786dd8051e04aa014780ff8051e03fa0147812e8051e147a0147851d8051e0bb60147864b8051e147e014784398051e08c2014784318051e01c20147851c8051e0b520147858c8051e028e0153870e8054e1c76015382df8054e01e2015384618054e02020153807f8054e0ed2015384da818f2028f035500a3c051c02a705bf00a9c15c402a7066700a9c051402a7056906ce4051e1186014780cc83182028b051b00a2c1aec028b06f100a2c14e415ad) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2781a58009e0b9a002782e58009e012e0027804c8009e0136002781998009e1d82002781ab8009e0f9e002781838009e149e002781858009e0ba20027843b8009e0172002783678009e067e0027814e8009e025e0027801f8009e0b5e002782d98009e196e00278013802f6107e00bd82e9802f6104200bd8076802f618d600bd82c0802f602c200bd8464802f602ba00bd852e82432017305cb005cc002c01730333005cc0da40173001b005cc1f3c0173030b005cc21dc0173064f005cc211401730307005cc174401730357005cc293c01730595005cc164c0173034b005cc173401730097005cc02540173009b005cc0d9c01730355005cc0b6401730051005cc32dc017300b5005cc02bc0173) (ReplayFast.packedGroup 2 0x18308950060c193c01830ec10060c21bc0183083f0060c2c24018301990060c02e4018300bd0060c034c18c500bd81fb802f61a36040c805cc03b4017300cf02c04009e0036002783278009e108a002781b48009e0016002782a68009e0a9e002781b38009e04ca002782ca8009e0b26))))
def a13 : List (Nat × Nat) := [(5,0xe2839009c031), (6,0xd621c5078033809c031), (13,0xd621c506701f409c031), (19,0xd621c507881f409c031), (40,0x35882000fe07d03c81b80c806102a010407c03c), (92,0xb002000fa071030817809a020), (94,0x66032018204c0240104058028), (96,0x35883301900c104001fc0fa07103201840a804502080f8058028), (162,0x10007c83d01d00d40640304142091), (163,0xd6065d2aa07141dc0e406f024410804e)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb38539802ce102200b384ed802ce004e00b382a7802ce197200b3806d802ce152a00b38424802ce0c2a00b38423802ce1b7600b382ed802ce10c600b3851c802ce0b5200b3858c802ce0a9200b3804c802ce012a00b38760802ce016600e1807080406167e010184a78040600de010180358040612720101819a804061026010181218040604320101867b8040617ca0101857581e2201b7029d04e840316001600c58534803160b6600c582d7803160b5600c58199803160b9600c581b4803160a9e00c582a9803161ae600c582e680316025e00c580e380316147600c5859480316061e00c5802a80316101e00c585e780316102600c5818a803160a4600c5855b80316042a00c5801380316197200c581b38031604d200c5858d8031613b600c5830a8031604ca00c582ca803160b2600c5804b80316013600c587608031619be00c5854a80316109200c58423803161b7600c582ed8031610c600c5851c803160b5200c5858c80316018a00db86c28036e03fa00db80d68036e0bde00db831d8036e01e200db819f8036e187200db806d80406085201018059804060c7a0101800e80406171e01018438804061222010182e0804061d3e03da806dc0ccc01b705cb006dc0da401b7000b006dc153c01b70553006dc35cc01b70315006dc0d9c01b70a69006dc16cc01b705af006dc16ac01b705cd006dc04bc01b701c7006dc28ec01b70027006dc2a5401b709db006dc185401b70cb9006dc361401b705ef006dc3b0401b7009b006dc025c01b70523006dc2adc01b70055006dc203c01b70215006dc07f401b70269006dc2c6c01b70595006dc2ca401b701ad006dc18ec01b7033f006dc30e401b70849006dc211c01b70dbb006dc176c01b70863006dc28e401b705a9006dc2c6401b70cdf006dc0c3c01b70bcf006dc204c01b70265006dc164c01b70575006dc2a2c01b7063d006dc007401b70b8f006dc21c401b70911006dc170401b70e9f01ec403160b9600c582e680316001600c58534803160b6600c582d780316004e00c5854a803160b5600c581998031606d200c582a7803160aa600c586b980316025e00c580e380316147600c5802a80316101e00c585e780316102600c5818a803160a4600c5855b80316065a00c5868d80316103600c5859480316042a00c5865c8031606ce00c5813480316163600c584ed803160c2a00c58132803160b2a00c582c9803160a9200c5804a80316013600c5876080316147e00c586028031608c200c58060803160bde00c583b280316004600c5808080316178a00c5853180316016a00c584008031610d200c5806d8241a01830dc70060c07fc0183029b0060c1b2401830c790060c1354051d0027802e8009e00b20027840d8009e1a36081c800dc0da40037000b000dc15440037054d000dc0d9c00370269000dc099400370595000dc164c00370553000dc0d2c00370549000dc151c003705cb000dc173400370099000dc02540037009b000dc0ccc00370b0d000dc16d4003705b1000dc3b040037064f000dc2114003705bf000dc006c004f00270060c22840183005d0060c0164018301330060c0314018303550060c3494018307030060c1704018300c100adc21dc02b70dc700adc054c02b70ad900adc33f402b7081d00adc17d402b7051700adc1f0402b70a7300adc1a9c02b709ab00adc07fc02b7029b00adc348402b705f900adc3a3c02b7022700adc0c4402b701b700adc3a6402b70d0500adc174402b70a3d00adc322402b7014900adc225c02b70189072e4054e1b8e0153858b8054e0a92015381998054e161a015382da8054e0b620153868d8054e0a460153855b8054e042a0153802f8054e1622015380ff8054e0536015386c28054e0d920153863c8054e09aa028e8062c002c018b05cd0062c009c018b08a10062c0174018b00590062c04cc018b001b0062c0da4018b03670062c09a4018b02650062c1654018b05930062c0ccc018b05cb0062c2c34018b05b50062c16c4018b00c500a9c21dc02a7015b00a9c346c02a7015300b0c361400bd015b81b48056e06ce015b80058056e04ca015b86e38056e04d2015b81998056e0b96015b82e68056e161a015b82da8056e0b62015b856c8056e1a46015b867e8056e162a015b80ff8056e0536019e80a9c371c02a7054f00a9c154c02a7054900a9c0ccc02a70b0d00a9c16d402a705b100a9c346c02a7052300a9c2adc02a70d7300a9c017c02a704dd00a9c2c6c02a701ff00a9c0a6c02a70c790145404ce0b2a013382c9804ce0b9a013382e5804ce06d2013381b3804ce016a01338057802f2018b05cd0062c009c018b08a10062c0164018b005d0062c006c018b064f0062c2114018b03690062c002c018b054f0062c0d9c018b02690062c0994018b05950062c164c018b05530062c0d2c018b05cb0062c025c018b00990062c0254018b009b0062c0ccc018b0b0d0062c16d4018b05b10062c3b04018b00c10062c1704018b0af50062c36dc018b05d10062c12ec018b00c50099c15d4026700ed0099c04cc02a700cf00a9c22f402a70bf900a9c03d402a7017100a9c060c02a7018100a9c061402a7093b00a9c313402a7084100a9c226c02a7049b00a9c30f402a7031500a9c35cc02a70d2300a9c33f402a705f500a9c0f4c02a7024b00a9c32d4184500c5832780316108a00c581b3803160b9600c582e680316013600c5804a80316001600c581a5803160b2600c582ca80316004e00c584508031600ba00c5802c80316018200c582e08031615ea00c582e880316097600c581b4803160a9a00c582a980316013200c58199803161d8200c5805e8031601a600c584938031614e200c5808e8031601be00c580ae8031602b600c582be80316183e00c5842080316092a00c583ae80316062200c580628054e0a2e06f88062c1734018b005d0062c0da4018b000b0062c153c018b05950062c154c018b05cb0062c2c34018b05b50062c16c4018b0ad90062c017c018b01090062c1ef40771) (ReplayFast.packedGroup 3 0x9db0059c1854016700270059c2a54016708470059c36ec016705db0059c218c01670cdf0059c2c6c0167034b0059c02540167009b0059c3b04016700b30070c298c01c30a8b0070c04e401c30b3f0070c040401c300b50070c038410250101849c8040600de010180bd80406124208028070c090c01c302190070c1eac01c30aeb0070c0d5401c305c10070c318401c308710070c062401c306690401402ce001600b3800d802ce14d200b382d9802ce0b5e00b382d5802ce0b9600b382e6802ce025e00b381b4802ce0a9a00b382a9802ce135600b380db802ce147e00b381b3802ce04d200b3828b802ce066600b383e0802ce162200b38189802ce062200b38353802ce065200b3802a802ce101e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5b30059c16bc016705ab0059c0ccc016703690059c153c0167054d0059c32e4016705cb0059c17340167012f0059c01540167080f0059c036c016700c50059c2b64016705530059c26ac016701b70059c28fc016703670059c09a4016705170059c1f0401670b110059c0c4c016703110059c1a9c016703290059c29cc016708110059c20740167) (ReplayFast.packedGroup 0 0x59c002c0167001b0059c29a40167))))
def a14 : List (Nat × Nat) := [(13,0x6b10e283f009c031), (19,0x5f806081c4082031), (89,0x38a0fc03e818409c031), (96,0x1d40e106a033c1980c806082c0130091047022810e04e), (98,0x1ac038a0f005681f409c031), (109,0x3c41d80e806782c015e091), (128,0x1c08d5e0b604001f40d806102080ec06e026010006402c008), (169,0x3941c20d406783301900c506082bc15a0840388138082031)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x11802a800461aee00118407800460272001183de80046026600118504800460a2e09768006c002c001b05cd0006c172c001b000d0008c016400230011002ec014c00bb08a1002ec29a400bb05b3002ec16bc00bb005504074014e161a005382da8014e00a6005d82fb8009a00b3000b002cc172c00b305cd002cc2c3400b305b5002cc16c400b3012f002cc16bc00b305b3002cc29a400b308a1002cc33f400b30d1b002f400360016000d8006832e2002305cb0008c006c002305270008c0d84002303690008c002c002305510008c1534002303670008c09a4002302650008c1654002305930008c154c002305470008c1734002300990008c02540023009b0008c0ccc00230b0d0008c16d4002305b10008c3b0400230011002cc16cc00b30cb7002cc29a400b3064f002cc228400b30845002cc016400bb0027002ec056c00bb005d004bc2b64012f05f5004bc145c012f07c1004bc29cc012f06a7004bc26ac012f0a3f004bc2c44012f05f9004bc0ca4012f0311004bc01bc012f00b3004bc07ec012f00e1004bc04cc012f0877004bc28f4012f0977004bc26c4012f00f5004bc18bc012f05c1004bc038c1b05005d802e8025e0a4e009782a78025e0aa60097804b8054e0666015385868054e0b6a015382d88054e1a36015386b98054e179e015380a980596038e016582f980596062a016583bf8059602720165812d8059604ba0165817d80596197a016582e0805961bba01658731805961d4a0a3c80adc173402b7000b00adc004402b705b300adc29a402b708a100adc017402b7064f00adc211402b70cb700adc0da402b7036700adc09a402b70b1500adc172c02b7001b00adc149c02b7036100adc153402b7054f00adc099402b7059500adc164c02b7055300adc0d2c02b7009b00adc0ccc02b70b0d00adc16d402b705b100adc3b0402b701fd00adc056c02cb016100b2c1efc02cb0ad900b2c17cc02cb0ab700b2c35cc02cb015300b2c071c02cb021500b2c2ca402cb087700b2c28ec02cb01ad00b2c18ec02cb033f00b2c04e402cb025300b2c0c0402cb02fb00b2c18bc02cb0e2700b2c170402cb0e4f00b2c28f402cb083f00b2c30a402cb019905ad404e6152e01398666804e60a8206de8008c002c002309db0008c1854002303690008c15340023054f0008c154c002303330008c1734002305cb0008c16bc002305ab0008c009c002308a10008c337c00230a950008c29a4002301390008c056c002308110008c058400230ad90008c35cc002301c70008c00441651016180db826aa00230a3b0008c172c002301fd0008c1464002303690008c0d9c0023000b0008c09a400230b150008c006c002305270008c276c002306150008c153c002302650008c1654002305530008c1734002300970008c02540023009b0008c0ccc00230ec10008c130c002301ad0008c3a14002306c50008c18ec00230bcf0008c3614002303150008c0cfc002308130008c3774002305ef0008c30e400230cbd0008c0c6c0023001100b0c094c02c30a9700b0c333402c30541036f400460a32001187138004613620011851e800460b82001185ff8004610e600118400800460022058280adc172c02b701fd00adc146402b7001b00adc149c02b7036100adc0da402b7000b00adc153402b7054f00adc0d9c02b7026500adc164c02b7055300adc0ccc02b705cd00adc19c402b7024700adc29cc02b70b6b00adc2dbc02b70ad900adc0c1402b70d7300adc2ca402b701eb00adc220402b7020700adc29b402b705390372404e60016013982e5804e60b9a013982d7804e6004e01398450804e614d20139854a804e613b60139830a804e619be013982d5804e606d2013981b3804e604d20139858a804e6003601398293804e60a9e01398132804e60b2a013982c9804e60aa6013982a4804e6012e0139804a804e606660139809c8056e15b2015b855b8056e1ae6015b85e78056e042a015b85948056e038e015b81968056e062a015b84098056e0182015b83bf8056e02b60161828980586197a0161819a805861a020161851e8058603f20ea480adc16bc02b705ab00adc149c02b7081100adc377402b7046d00adc32f402b70d0100adc096c02b7024f00adc096402b70a3d00adc2a5c02b70dcd00adc150c0dbd013982d7804e60b560139851f804e6162a01398293804e606c2013982a8804e60a9a013982a9804e60a8e0139804c804e6012a01398199804e61d820139828b804e60f8201398539804e60d4e013984d5804e6162201398408804e6065201398188804e60166013982f7804e600de013980fd804e6018a0139819f804e601c20139851e804e60266013984bb804e6136201398317804e60cf205c08099c149c026705490099c094c0267024b0099c090c02670a970099c3334026702b503c34038604920dc88037c1dfc00df0cbd0037c0cd400df0ddd0037c01ac00df02430037c0c7400df0b2d0682401ae1912006b8037801aa018b01fb0758402ce1b8e00e0800dc002c003709db000dc185400370861000dc0da40037054d000dc153c00370333000dc1734003705cb000dc006c01670a690059c32e4016705b30059c16bc0167012f0059c01540167080f0059c009c016700db0059c23b4016705cb0059c17340167000b0059c006c01670a690059c16cc016705af0059c009c016703330059c0da40167054f0059c153401670cb90059c04bc016700550059c203c016700db0059c2a54016709db0059c185401670cdf0059c16ac016705510059c0d9c016702690059c0994016705930059c154c016705470059c031401670ad90059c145c016707c10059c29cc016706a70059c26ac01670b110059c2044016703110059c06dc016700b30099c17bc02670dc70070c0a6c01c301ff0070c0ca401c30b1b0070c026401c300950070c0ccc01c30ec10070c067c01c307b70070c3ac401c30d250070c089c01c306af0070c170401c30e8f0070c341401c305d10070c322401c301490070c01bc13bd) (ReplayFast.packedGroup 3 0x307004ac293c012b05d1004ac023c1da5005d82a6801760cae005d87108017605ae005d82e8801760b82005d804783b4a00b30527002cc0c0c0271000d832780036108a000d82a6800360a9e000d86bb8003610ee000d875b800360022000d8006816fa00370253000dc089c0cad001180fd800460a4a0011832780046108a001181ab8004612ee001184d680046149e001182e880046011e0011825d8004602920c448006c07ec001b05250006c08a4001b013305b84002e0b9a000b82e58002e06d2000b81b38002e0666000b8005800360aa6000d82ca8003604ca000d8134800360a9e000d82a6800360036000d829380036001a00118181800461bb600118657800460b66001182d780046025e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3690006c1534001b05cb0006c153c001b0d770006c21dc001b0caf0006c16cc001b03670006c09a4001b0b150006c1654001b05930006c154c001b03570006c08a4001b000b0006c1734001b0ec10006c19d4001b05170006c1f04001b06a70006c26ac001b01610006c2044001b03110006c2b4c001b001b0006c0034012b0a3b004ac0174012b) (ReplayFast.packedGroup 0 0x6c32e4001b064f0006c2114001b))))
def a15 : List (Nat × Nat) := [(5,0x71409c031), (6,0xba01c5078839419c0af054824409c03c), (8,0x1ac41e20c105f02e015e09d04881f40c204101e00dc060019), (41,0xc105701c4082031), (44,0xfd07883941c00d4066031418209c), (46,0xed6100078839418a0b805b02c015e06102080f006e0300100074032008), (53,0x2e802d813809801f00e006e032013008002c008), (55,0x2e803941a80cf06283041780b805b02bc138098048821007c03801b8098040008), (98,0x1a00cf064030413a0980488238116084), (112,0x35019e0c1057827c13a084), (153,0x7e839418a0c105f82bc13a041), (156,0x10007e83941c00d4066031417809c), (176,0x1d00c10548290132091)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x247004ac08a4012b01f9004ac075c012b0e7f070c4006e01e2001b83278006e108a001b82e88006e0976001b80d38006e0916001b804e8006e119a001b86078006e183a0a5c8006c1734001b01a70006c122c001b000b0006c172c001b0ec10006c2bd4001b03070006c1704001b08af0006c022c001b01630006c28ec001b009d0006c03c4001b00ad0006c05fc001b07c305c5400160b56000582e580016045200058005800160b9a000581b48001606ce000581a5800160aa6000582c9800160b2a000581328001604d2000582a7800160a9a000582a880016195e0005865c80016162a000586bb800160b66000583278001610ee0005842280016000a000d868d800360a46000d855b800361ae6000d85e7800360f7a000d840d80036065a000d818a800361652000d85e8800361476000d802c8003608fe000d82df80036001a001b800d802560ba2009581838025614de009580a28025616d60e20800dc069c00370485000dc193c00370845000dc0cc400370ec1000dc006c012b09e1004ac2044012b0207004ac1664012b0355004ac0b5c012b05c1004ac022c012b0163004ac300c00a1001b825d8006e034e001b82428006e010e001b804e8006e119a0a8c8006c3b04001b025b0006c144c001b06570006c2044001b02d70006c30cc0b810005865c800160c9e000584228001606d2000582a6800160b96000582a7800161aee0005843b80016195e000582d9800160aa2000581b38001604ca000582ca800160b26000582a3800160b5600058114800160b9a000587608001615960005824380016001a0005840d80016000a001b82928006e03f6001b800d802560b7e00958737802560606009580998025606be0095854b8025613ca0095832b802560cda009584bb8025616de009581a280256067e009581aa8025605ae009586bd8025615a600958289802560ba2009582e08025601c600958408802560292009583a780256011e009580cc82aba003705cb000dc07ec00370525000dc32e40037064f000dc211400370369000dc15340037054f000dc35dc00370877000dc0d9c00370269000dc2c5400370551000dc151c00370229000dc006c012b0095004bc1744012f0af5004bc0c1c012f0b6b0542402560b9a0095865c8025610ee009580d38025606c2009582e58025603f600958292802560646009582438025606d2009581b38025604d200958132802560b2a009582c9802560016009587608025606ba0095802e8025615a6009587488025609d20095874a802561d2e009585228025615a206dc802ec11a400bb00e3002ec2ff400bb0427002ec03b400bb0bcd002ec060400bb0177002ec26fc0e9d001b82e68006e034e001b82348006e090e001b865c8006e0c9e001b84228006e112a001b86578006e0b66001b82ca8006e0b26001b81a58006e0016001b82e58006e06d2001b812d8006e0a36001b82898006e0a32001b832b8006e0ba2001b84088006e15a6001b816b8006e0976001b84678006e01c6001b82e08006e1136001b833f8006e1766001b80af8006e030a08848002c164c000b05950002c2b2c000b0cb90002c193c000b08450002c0da4000b054d0002c172c000b054f0002c35dc000b08770002c0d9c000b02650002c1734000b0ec10002c28ec000b00590002c16fc000b0005000dc146c00370519000dc174400370ad3000dc1184003707eb000dc304c084d000582e6800161972000581b4800160a9a000582e5800160a9e000586bb8001610ee0005832780016108a000582ca8001606ce000581328001600b2000582df80016034e0005851d8001608fe000582c98001615960005824380016001a00058657800160b66000581148001600160005876080016000a001b84088006e0036005d84f2801760cae005d819f8017606aa005d816b801760b82005d802e8025616d60095828e8025617a2009580458025602c60095804e802560ef600958086802561306083e802ec32e400bb064f002ec211400bb0369002ec154400bb054d002ec0d9c00bb0265002ec165400bb0593002ec002c00bb05cb002ec173400bb0ec1002ec07f400bb0145002ec2b4c00bb05d1002ec118400bb0c55002ec304c084d001b86578006e0b66001b84088006e0b96001b81988006e13c2001b865c8006e06d2001b82a68006e0a9e001b86bb8006e10ee001b851d8006e0c9e001b84228006e0b2a001b81b38006e04ca001b802c8006e0b7e001b80788006e0b9a001b80d38006e0b26001b85658006e08d2001b823f8006e090e001b80068006e04d2001b858a8006e06ae001b81148006e0016001b812e8006e060e001b85278006e0ba2001b800d8017605be005d8320801760b32005d819480176040e005d85888017609ba005d810c801760d8a005d85e8801760622005d83dc8017602ea0744800dc17340037047f000dc2c54003705cb000dc08a40037000b000dc3b04003706c9000dc1b1c00370311000dc1a5c003704c3000dc13740037065d000dc1b5c00370ea1000dc0ca400370a3d000dc1d1400370091000dc029401390005865c8001606d2000582a6800160b96000582a7800161aee0005843b800160c9e00058422800160b2a000581b38001604ca0005802c800160b7e00058078800160b9a000580d3800160b260005856580016112a0005813480016162a000582a380016045200058005800161d820005833880016000a001b85698006e03fa001b87428006e0986001b83c88006e0036005d8129801760b32005d836b8017605be005d826e81b1a00370469000dc11fc00370487000dc21140037054d000dc195c00370e21000dc0b5c003705d1000dc1704003708cf000dc023c0037067f000dc02740037017f05e340016090e0005832780016108a000582a6800161d82000582308001600360005832b800161c420005802e800160ba2000580028025618260426800dc193c00370845000dc0d5c00370307000dc293c003705d1000dc023c003704bb000dc05241889) (ReplayFast.packedGroup 3 0xbd10006c0224001b009d0006c0034013700a5004dc065c0137032d004dc1904013706d3004dc388c01370e57004dc2c5401370329004dc206c01370da7004dc1334013704c9004dc25f401370351004dc2acc0137096f004dc2b2c01370469004dc1d3401370997004dc1954013704ab004dc1744013708cb004dc2bd40b81009981148026609060099823f802660ba20099840d802660c860102804bc0aac1af9000d85e8800360b9a000d8044800361d3a000d832780036108a000d82458003606ae000d82e5800360452000d8005800361d82000d80d380036001a009782e88025e013a0097800d8025e015a009780ac8025e183a009785678025e1ad2009784208025e12ee009785a88293a012b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x99811f8026611660099858a8026603aa009983c28026604ce0099873080266060e09768006c0da4001b05cb0006c1734001b00050006c3a74001b064f0006c2114001b00990006c16ac001b0dd10006c0254001b0a3d0006c091c001b05130006c025c001b08770006c069c001b08950006c122c001b02290006c002c001b0ec10006c0d9c001b) (ReplayFast.packedGroup 0 0x99828e802660cc6009981148026606d2009981b3802660c82))))
def a16 : List (Nat × Nat) := [(2,0x2fc07141e20e506702bc12204e), (6,0x2fc07141e20ce06603201740b705782440fa04e), (13,0x35883e00fa06102080f807603801800a804001d), (46,0x3381980c804001f40f2061027011407803001680a4040019), (74,0x77039018a0c105b82bc13e091), (75,0x3c41c20cc0640314182091), (76,0x1c507e03c41dc0c105f02ec1700b205782a813c091)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf180d1803c601f600f18242803c608da00f1804e803c6015600f18056803c6021a00f183a9803c60b0200f184218399a001b05cb0006c0014001b009b0006c02cc001b000d0078c3a7401e3064f0078c211401e305bf0078c0c0c01e305270078c0da401e300970078c193401e30dd10078c08a401e303670078c03c402b7025f00adc2dbc02b7050500adc145c02b7015b00b1c1b4402c709b900b1c1e6c02c706ff00b1c1a8c02c7026700b1c39fc02c7054100b1c156402c701d700b1c1b7c02c706d300b1c2b6c02c7023b03904056e06ce015b81b48056e000a015b804d8056e0166015b82e58056e001a015b874e8056e0c9e015b84228056e0b7e015b82938056e0606015b81148056e01e2015b812f8056e0a32015b85698056e0016015b804b8056e10ee015b82e68056e16de015b82e88056e0356015b828b8056e1036015b87608056e1832015b82138056e016a015b80718056e0a26015b856a8056e0b66015b86e88056e0b56015b81678056e058e015b85658056e1b4e015b80ad8058e0b32016380eb8058e147a016385218058e01ea0c6880adc204402b7032900adc082c02b7015300adc0c5c02b701d700adc28f402b70a4300adc03d411b90153873f8054e0c82015386408054e16220153826e81b1201e300ed0078c001401e3009b0078c02cc01e3000d0078c3a7401e3064f0078c211401e305bf0078c0da401e305cb0078c025c01e308770078c374401e305ab0078c08a401e3000b0078c173401e302590078c07f401e301f90078c07ec01e301e10078c079401e30a3b0078c166401e306410078c122401e301530078c0b3c01e302c70078c03c402b70da700adc0814150d0153851d8054e09120153851e8054e0606015382938054e1ba2015383688054e0ab2015386d38054e0ade0153810d8054e0dce015385418054e17a2015382b88054e068a015380448054e0ba2015380d58342201e30dd10078c190401e3032d0078c166401e30e9d0078c193c01e308450078c2b5401e305b30078c002c01e305cb0078c173401e30ec10078c0d4c01e302cf0078c0b1c01e302e10078c2b2c01e30da70078c1be401e3097b0078c082401e3081b0078c1f1c01e30a430078c11a401e305d10078c294c01e300a703a5403b60b9600ed8002803b6013600ed8059803b6001a00ed874e803b60c9e00ed8422803b60b7e00ed8181803b606d200ed804b803b610ee00ed86e8803b60b5600ed8114803b6001600ed82e6803b61d8200ed81b3803b6152600ed835f803b606a600ed8167803b6058e00ed8565803b61b4e00ed86ef803b6090e00ed815d803b60ab200ed82e8803b6103600ed86bf803b6035600ed8234803b604ce00ed8319803b6016e00ed8128803b603f600ed8569803b60da600ed851d803b6183200ed8196803b6084e00ed83a5803b600860bea8059c026c01670dd10059c172c016702290059c1734016703690059c1fd4016702a30059c2c54016700b30076c328c01db06bf0076c09440e4900b38129802ce04ba0b52804dc3744013705cd004dc172c01370369004dc1a2c013702a9004dc2c5401370021004dc094c0137025d05a9400860552002186e88008604520021865f8008613ea0021835e800861b4e00218139800860ace002183648008604a206408008c0c1c002302bf035e400360b9a000d8245800360b56000d8005800360b96000d87608003606d2000d874e8003615aa000d8327800360b66000d842280036012e000d843b80036034e000d80068004610220011823c8004600220021819c800860496002181248008604860021804e800860b820021851e8008617a2002180568008602fe002180cb8008602c6002185da800861246002183fd80086004208408008c173400230ad50008c16cc0023000d0008c2044002304790008c3a74002303690008c172c002300970008c21dc002301a70008c193c002308450008c122c002305ab0008c08a40023000b0008c3b0400230011004dc2f4401370087004dc0274013700a1004dc05fc01370197004dc0264013705d1004dc2bd40137051b004dc0c1c013705c1004dc22bc01370163004dc2ed401370a3b004dc1a140137094504204026602fe009980d38026609760099848f82a32002305cd0008c3a74002303690008c172c002300970008c21dc002301a70008c193c002308450008c122c002300050008c3744002302290008c002c00230ec10008c0d9c002306630008c2d0400230acb0008c00440133051b004cc145c01330519004cc17440133081b004cc017415a5001182e580046045200118002800461ba2001181b4800460cc6001185a08004615960011828e800460b9a0011856a800460b66001180068004610220011823c800461d3a0011804b8004610ee001180d3800460c9e00118422800460916001182d580046001600118760800460022009982e88026615ea0099818380266135a009982e080266115e009980fe8026603f20099804780266147600998569802661a0a0099804e8026608c20099805080266013e00998492802660ede04268008c172c002302290008c001400230dd10008c0da4002306630008c2d0400230acb0008c1474002305cd0008c2b54002305b30008c0034002308110008c11e400230e9d0008c025c002308770008c069c00230a130008c224c002308910008c193c0023048b0008c16ac002303570008c002c00230ec10008c0d9c00230011004cc2b4c013301fd004cc097c01330a4f004cc05240133008f004cc027401330159004cc05fc01330197004cc2a3401330777004cc307401330ab1004cc1264138100118245800461d820011800880266147600998230802660fd6009986098109a001b03610006c0014001b0dd10006c172c001b02290006c0da4001b03670006c144c001b02470006c0254001b000d004cc198c0133051d004cc13dc01330b41004cc02640137021b004dc086401370da7004dc082401370b8d004dc2d5c01370b15004dc099c1db1) (ReplayFast.packedGroup 3 0xd8422800360b5e000d811480036161a000d82da800361d82000d819c8003604a6000d8128800360496000d812180036048e000d82e0800361c9e000d82f8800360bf2000d80d080036090a000d823c80036013a000d80cb80036161e000d81a380036107e000d843b8003605420e9a8002c0014001b05af0006c16cc001b0caf0006c026c001b00b3056a40016066200058005800160b96000582e6800161d82000581b48001606ce000582d580016000a000d804d800360166000d874e8003615aa000d804b800360c9e000d843b800360b66000d84228003601da000d819f80036001a00f1819c803c6049600f18124803c6048600f18123803c613c200f182e0803c6147a00f185e8803c608f2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1ff004dc22b401370b13004dc18d401370e8b004dc2d0c01370eb5004dc320401370c4b004dc3084013701c5004dc0d54013705c1004dc1b5c013701a1004dc15b401370691004dc369c013705d9004dc14740137034d004dc28ac013705d1004dc191c0137011d004dc0c14013705bf004dc2e840137088b004dc057c013704bb0309400360c9e) (ReplayFast.packedGroup 1 0x4dc211401370367004dc0da4013700b1004dc179c013707f5004dc2c54013705cb004dc08a40137000b004dc173401370d8d004dc0a840137))))
def a17 : List (Nat × Nat) := [(2,0x38a0f106702bc12204e), (6,0x35897e41c80d406683141820bf057824411c0710320150082030), (8,0x3e41e20ee06803241820b0), (16,0x2000f1072032418a0c1057824411c041), (76,0x35885040fa0790308104076037), (77,0xeac7030e283901c20d4066832017c0af04881c409c049), (89,0x7141e20e406682bc12204e), (169,0xee064031417c0b005782a014e0a004c024411c086)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15f82d58057e000a015f840c8057e0b96015f81148057e0016015f82e68057e1d82015f828c8057e03fa015f85918057e1b16015f87448057e0e4a015f819f8057e0d8a015f851d8057e0622015f80db8057e035a015f82448057e1036015f85888057e08fe015f80ad8057e1022015f87048057e02c6015f81968057a02c70dd300b1c0d5402c7047f00b1c1b5c02c70c9300b1c0ca402c7055d00b1c207402c70da700b1c11a402c7035100b1c1d1402c70e8100b1c029402c705c100b1c02440139015f82d98057e1022015f83fa8057e1622015f82e68057e0912015f80058057e0b96015f87608057e1c22015f810c8057e1b62015f84098057e12f6015f80448057e0032015f811b8057e013a015f819a8057e015a0e5e80adc173402b7048900adc002c02b705cb00adc3b0402b7067100adc023402b7009d00adc02b402b700b100adc0cb402b7021900adc204c02b7001900adc11b4010100b18320802c60dae00b182ae81e42001f009b0007c16cc001f07f50007c2c54001f03670007c0da4001f02630007c0034001f05ab0007c0014001f08190007c172c001f02290007c0cc4001f000b0007c1734001f0ec10007c0ce4001f024d0007c094c001f02510007c092c001f02490007c090c001f02470007c2784001f0a3d0007c204c001f04790007c1214001f00b10007c343c001f009d0007c0284001f000f00adc048402b70b2300adc3a2402b70a3b00adc29d402b7091700adc170402b7044100adc21141221012181b4804860b9a012182e5804861d820121800580486090a0121823c80486013a0121804f8048601e20121805080486147a0121851f8048618420121808e80486062a012180e4804860d020a3a808ec28fc023b0479008ec28f4023b06c5008ec0c44023b0d17008ec335c023b031b0383403c608f200f1851e803c6162600f1813e803c603a200f18362803c6062200f180db803c61a2e00f1851f803c60e0e00f1818d8335a001f000b0007c1734001f04850007c172c001f0ec10007c11e4001f009d0007c028c001f009f0007c16ac001f0a3d0007c1fd4001f0b150007c08a4001f000f0078c206c01e30b130078c074401e306c50078c0c4401e301b70078c351401e30a3f0078c0c840ee9000f82e58003e0b9a000f87608003e0016000f82428003e08f2000f804e8003e0146000f85018003e015a000f80528003e0142000f82368003e0fea000f858a8003e06ce000f81b48003e04c6000f81148003e0632000f81988003e01da000f851f8003e1646000f86c58003e1d12000f83628003e1476000f81888003e106e000f800c8003e1182000f84338003e001e00f182d1803c6010200f1822d8188201db04790076c027401db00a30076c280c01db009f0076c31bc01db091d0076c1dd401db0bfb0076c119c01db002d0076c11640c4100b1858a802c6045200b186c6802c6054200b1851f802c6162600b1831a802c61d1600b1874d802c6062a00b1851d802c6068e0636804dc1fd401370b15004dc0034013705ab004dc001401370823004dc172c01370229004dc002c013705cd004dc3b0401370369004dc0d9c013705b7004dc174c013705ed004dc02bc013700b1004dc193c013708a1004dc21140137009b0076c0ce401db024d0076c094c01db02510076c092c01db02490076c1c9401db05c10076c393c01db0a3d0076c068401db08970076c037c01db08770076c363401db02a10076c22b401db0a3f0076c2c4c01db06350076c0c4401db04810076c206c01db0c4b0076c308401db03150076c048401db09490076c207401db0c0104f54037e0b9a00df80d08037e001600df82e58037e1d8200df81b48037e06ce00df80698037e18a200df84c28037e0ba200df839d8037e167600df82b88037e06be0666804dc16dc013705ed004dc193c01370845004dc0014013708a1004dc225401370367004dc0da401370823004dc174c013700b1004dc02bc01370263004dc0034013705ab004dc172c01370229004dc002c013705cd004dc3b040137009b006fc21dc01bf0d0f006fc034c01bf00df0076c170401db0e4f0076c20fc01db0c510076c261401db05d10076c2cec01db03010076c15c401db03610076c149c01db06670076c2dbc01db035f0076c07e401db073b0076c0244147900df80698037e0c9e00df84228037e06ce00df81b48037e015e00df83fa8037e162a00df81318037e0b5600df82e58037e045200df80058037e0b9a00df87608037e15ea00df86e98037e17de00df82e88037e1c1600df82cc8037e103600df82418037e01be00ed840e803b6065200ed84a4803b608d200ed851f803b60fbe00ed80fe803b61d3e00ed8082803b61b220a3c8006c0014001b08230006c172c001b02290006c002c001b05cd0006c2c34001b05b50006c3b04001b03690006c0d9c001b05af0006c16cc001b05b70006c04c4001b0ad50006c174c001b05ed0006c1fd4001b00af0006c02c4001b064f0006c2254001b08a10006c2c54001b08450006c003401db009b0076c21dc01db0d0f0076c034c01db00ed0078c17c401e304850078c03c4023b05c1008ec2bd4023b0dd3008ec38fc023b05d1008ec3824023b0599008ec0cb4023b00df008ec047402b705f900adc0ca402b70d2900adc021c02b70d0700adc0d7c02b70a5900adc0d6c02b703470375403c6114200f18069803c60c9e00f18422803c6112a00f181b3803c606d200f18058803c6015e00f18005803c60b9600f182e6803c6161a00f182da803c61d8200f18437803c6107e00f18045803c618a200f184c2803c6161e00f1839e803c6161200f182e8803c60bf200f181ad803c60b7e00f1828d803c61c1200f180bc831f201db08a10076c034c01db064f0076c211401db0b150076c08a401db0ec10076c147401db0e0d0076c0d5401db0dd30076c170401db083f0076c314401db05d10076c146c01db0b3b0076c0c0401db05710076c1ebc01db025f0076c051401db05690076c15541b4d) (ReplayFast.packedGroup 3 0x3130000c0714000306f70000c2f0c000306c50000c27fc00030c930000c0c84000308130000c2b0c0003033f0000c321400030a870000c0224000301630000c0274000304530000c35d40003000100b7c028c02df03e900b7c0e6402df042b00b7c18841069008182d98020610220081828980206162a00818114802061d8200818196802061c22008182b6802061b4e008184bd80206046e0081827c8020609fa0081819a8020609ee0081840980206090a0081804480206013a00818056802060102016f8190805be0032016f851d805be03f6016f80e481c1202cb0c8100b2c3b5c02cb06d700b2c08d402cb056d00b2c25ec1b4d015f82d98057e0fea015f858a8057e06ce015f81b48057e04c6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x15f0000c28fc000304810000c16cc000307f50000c2c54000308190000c08a4000303190000c0cc40003000b0000c3b0400030b0d0000c0da4000303670000c2044000305130000c3824000301790000c374c0003081b0000c0594000300810000c1b5c0003055d0000c081c00030da70000c1a9400030b110000c15840003056b0000c15a40003) (ReplayFast.packedGroup 1 0x305cd0000c0034000305ab0000c026c0003000f0000c0014000305cb0000c343c0003))))
def a18 : List (Nat × Nat) := [(0,0x7141c80e006703341900af048813806c01f), (6,0x2fc87141c80ce06402bc12204e), (7,0x1c5072033819a0c805f82bc12204e), (77,0x65d0e2839019c0cd06402bc12204e), (88,0x5f02d81600af05502a011c086), (111,0xed61c508003c019a0bc03f81c40dc06102f013809203e), (118,0x5b02000bc04e02080f807803701900c005c029010007c032010), (120,0x5d008c033418a0bc05802a414009e048823810004101f00dc060020), (142,0x5d008c03701780b00500278130091047023010004101f00dc060020), (144,0x174038a0cd05e02c014009e04c024411c08002700f8076037), (173,0x197038a0be05802bc15008e045821810004e01c00dc03e01d), (175,0x65c2fc07141c80ce06682f815e099048820009c01f), (178,0x1de0e406402f81700b705802bc1500980470224108036)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x41870c8010606aa004186e980106143e004180488010600820043819f8010e03c60043839a8010e148a004380a08010e0912009c8020c172c008301fd0020c08a40083000b0020c173400830ec10020c1b1c00830e950020c137400830acf0020c1b5c008304890020c0ca41311001d80fe800760452001d8516800761d7e001d83508007609ba06c68007c0004001f03690007c14a4001f052d0007c14ac001f05cb0007c003c003b0a2d000ec3b24003b0c81000ec3b5c1d89000f80008003e15a6000f81b48003e0a52000f81a08003e1d3a000f83278003e108a000f856a8003e0b66000f80028003e159a000f80068003e0b56000f82e58003e0452000f80058003e0b9a000f87608003e147a000f8007800761a36001d85f7800761b9e001d87638007602f2001d856580076143e001d81aa800760ba2001d8408800761486001d80d080076112e001d845f80076032e08c48007c1204001f0ec10007c206c001f0ecb0007c3204001f05d10007c1664001f06d70007c06a4001f0c190007c047c001f03550007c374c001f016f0007c109c001f04310007c18a4001f00910007c0504013900018006800060b56000182e580006045200018005800060b9a000187608000606d2000181b3800060fea0001813180006162a00018007800060002001d86c6800760542001d80ff80076115a001d851f800761626001d831a800761d16001d8188800760902001d840d800761902001d862580076062a001d851d800760dae001d840e800760912001d823080076065a001d8234800760e92001d8021800760082001d8022800760e5a001d8394800761912001d83d2800760e8e001d824b80076091a001d8249800760ee2001d8420800760bda080c8000c003c0003009b0000c16cc000307f50000c2c54000303670000c0da4000302630000c0034000305ab0000c172c000302290000c0004003b0a3d000ec07e4003b002d000ec0074011b08110046c144c011b0e090046c05e4011b0ea100b24007606d2001d82e5800760452001d83fa80076162a001d8006800760b56001d800080076147a001d80fc80076005a001d8188800760b9a001d8643800761476001d824480076000a001d868780076001e001d804d800760016001d87608007606ce001d83388007608f2001d800e802360c82008d836b802360652008d82ae8023609a6008d86d3802361622008d8058802360ad6008d82b4802360626008d80e2802360dee008d80db802360102008d81908023603ea008d840980236010e008d804e8023600d6008d805080236015a008d82d18023614ee0b3e800ec1734003b0479000ec0da4003b05cb000ec08a4003b07f5000ec2c54003b000d000ec16ac003b0001000ec28f4003b01f9000ec00b4003b0311000ec321c003b0a3b000ec1224003b0005000ec343c003b000f000ec026c003b0367000ec098c003b0819000ec1854003b0861000ec002c003b0ec1000ec0074011b0c9f0046c3834011b02190046c38dc011b081d0046c374c011b0b110046c0d1c011b0b730046c28fc011b0b270046c3b5c011b081b0046c1ac4011b0b690046c0c84011b0da90046c023401a7009d0069c023c01a705c10069c23ec01a704410069c10c401a708450069c034c01e30c8d0078c02bc0ffd008d8230802361d82008d805080236013e008d80528023610be008d87618023610ce008d858c80236147205a88016c2db4005b01d1036240076065a001d82e68007608f2001d8338800760b56001d8643800761476001d8244800760b96001d80fc800760fea001d858a8007606ce001d81b48007604c6001d8114800760016001d8760800761026001d864580076010e001d823680076063a001d804e80076013e001d8053800760156001d8056800761272001d8506800761cbe001d81948007608ce001d819080076003a002d82cc800b61472002d82b6800b60b52002d86d3800b61632002d8046800b616e6002d8751800b61622002d840d800b6042a002d8016803c6103a00f184808169a011b0c890046c197c011b045302ea400060b9a00018002800060b960001868780006001e0001804d800060fea0001858a80006001a000182d580006045200018005800061d82000181928000602be0001851f80006090200018000802360ce2008d8046803c61a0a00f180b1803c602de00f1804e803c6015600f18078804861c1a012182cc80486102601218194824e201e3000b0078c173401e300010078c023401e300050078c172c01e30d0f0078c3b0401e3000d0078c16ac01e3009b0078c003c01e3015f0078c28fc01e304810078c1fd401e30b150078c19c401e301630078c05bc01e3009d0078c02b401e3009f0078c0cb401e303250078c08a401e30dd30078c36b401e3056d0078c369c01e3097b0078c048401e3081d0078c05c401e308130078c147401e300f100b9c097402e701fb00b9c28ec02e7046100b9c241402e70a7b00b9c0d0c02e7042b00b9c347c02e700e30217403c6001600f182e5803c60b9a00f18760803c60b5600f1851f803c6090200f1804e803c6014e00f1804f803c606d200f18078805ce103601738610805ce08d20173808e805ce062a074880b8c0cb402e307f500b8c0da402e3066300b8c11b402e3069100b8c397c02e304c300b8c139c02e3001900b8c28ec02e3052500b8c07ec02e309f70759404860016012182e680486011a012182e5804861d82012182d580486147e012182408048602de0121804e8048601560121819680486064a01218682804860ce2012183fa80486162a0121811480486063201218198804861a36012182918048604260121840d80486102601218090805c608da01718468805c6125e01718561805c6030e00ec80b7c121c02df048500b7c207402df021304094058e011a016381148058e0c820163836b8058e0652016382ae8058e1b4e016382b48058e0102016386378058e066e016382438058e1c36081c8040c0cd40103046d0040c33dc1025) (ReplayFast.packedGroup 3 0x331000ec002c003b05cb000ec1734003b0ec1000ec0ce4003b0253000ec0944003b024b000ec0924003b0243000ec2784003b0be1000ec287c003b0a3d000ec2f44003b0479000ec3b6c003b0d0f000ec245c003b0485000ec0274003b00a3000ec02ac003b0591000ec24bc003b014f04204003e0622000f81b48003e0002000f82948003e0a62000f829a8003e0a56000f874e8003e0c9e000f84228003e000a000f85668003e0c9a000f80068003e0b56000f82e58003e0452000f80058003e0b9a000f87608003e001e001d818f800760a32001d80fe80076035a001d80db800760cde001d8588800761036001d87658007608fe001d82e8800760352001d808f80076003a0041851e801060f02))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4184228010614260041844980106112200418005801060b9a004187608010606d2004181b38010606c60041844b8010617c20041868c80106060a004182e8801060b7e004182418010609160041804e801060282004180ac8010602fe004180cb80106131e09c0800ec0da4003b0531000ec0d04003b0ad5000ec16cc003b0e9d000ec2064003b) (ReplayFast.packedGroup 0 0x4182e580106145a004181a0801060c9e))))
def a19 : List (Nat × Nat) := [(0,0xe2839019c0cd06402bc12204e), (7,0x7141c80ce06402f815e091047022410804e), (14,0x174038a0f006a83381980c805f82bc12804e), (22,0x6683141600a004f824411c088), (32,0xd621c507803901c20d505002000fe071028013807c01f), (64,0x19701f40c105782a806e033), (183,0xcb85f805782ac08203d)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x898739802260086008983bd802260e7a008981ad8022602920089804380226174a0089828d80226167600898180802260ae207148043c065c010f073d0043c053c010f014d0043c0504010f010d0043c2064010f000b0043c172c010f05cd0043c3b04010f03670043c2634010f00870044c2014011304330044c262c161d008780a08021e0016008781b38021e131a008782e58021e0b9a008787608021e06d20087805a8021e12ca008784258021e02d20ae68021c2064008706150021c21840087043d0021c23ec008709650220400960b96002582e680096045200258000800960d160025858a80096001e002582d9800960b5e002581b48009606ce00258130800960b16002580028009610320025830a8009610c200258005800960672002580128010e103a004380218021e1026008787068021e06aa008786e98021e010e00898408802261486008980478022603f20089871b80226087a0089847d802260c720089873980226026e0089818a802260882008980678022614220089852a80226064e0089840d80226121e0089813781d9a010f00010043c1a2c010f05cb0043c08a4010f0b150043c0ce4010f00430043c204c010f0e0d0043c374c010f03550043c1474010f05b30043c16bc010f00250043c2074010f05cd0043c003c010f05ab0043c0da4010f03670043c0984010f058b0043c0014010f08190043c1854010f08610043c002c010f0ec10043c19c4010f05130043c05e4010f081b0043c11a4010f00450043c28f4010f00910043c2b0c010f043d0043c23ec010f06390043c097c010f01370043c0c54010f0d190043c3a9c010f011f05d44011609ee0045828e80116162a004581148011603f20045860a801161d760045831c8011609ba0b108021c16cc008705af0021c00940087081d0021c0ce4008705cb0021c1734008702290021c00040087068b0021c2c540087000f0021c16ac008703690021c0d9c008702610021c162c008700050021c2064008706150021c21840087000b0021c3b04008700890021c021c0087008b0021c28f4008708110021c07e400870c150021c0254008706390021c2c4400870eb70021c374c008701790021c0c54008704db0021c28ec0087043d0021c1704008708fb0021c206c008706af0021c04dc008708450021c0d1c00870e730021c2654008705ef0021c041c0ee50025819c800960b66002582d7800960b5600258000800960d160025858a8009606d2002581b38009604c2002582e5800960452002582e6800961c160025875e800961ba600258409800960112002580438009601160025851e8009610220025856180096182a00258594818e2001f05b30007c16bc001f04870007c1214001f081d0007c34441025000d82d7800360662000d82e6800360b96000d823c8003608fe000d84f0800361022000d840d8003602f20e188000c0014000305cb0000c08a40003000b0000c173400030ec10000c0da4000303670000c0034000305ab0000c0004001f0e9d0007c2b54001f0acd0007c16cc001f000f0012c0c5c004b0b150012c075c004b030d0012c099c004b04cd0012c131c004b04c90012c28f4004b00250021c07fc008706330021c0cfc008700430022c287c008b01a10022c0244008b00450046c0504011b008d004dc027401370479004dc11fc01370811004dc1c7c1035008d856a802360b9a008d81b480236066e008d82438023602de008d838e82b2a008b05cd0022c287c008b01a10022c3a74008b000b0022c172c008b03670022c263c008b0e4f0022c1cd4008b07330022c0d3c008b03530022c26ac008b0d730022c206c008b0acb0022c04ac1571004383278010e108a0043844a8010e0016004382e58010e0b9a004387608010e15ea004386e98010e1bb20043817f8010e0496004382e88010e18120043835b8010e0d6a004382418010e0352004382df8010e06b6004381af8010e0916004380208010e013a004380a08010e02b2004380bf8010e12ce004383308010e09520d808020c16cc008300890020c290c00830c0b0409400961d3a0025832780096108a002582d5800961e0e00258005800960b96002582e6800961d82002581b48009606ce00258350800961a1e0025843b800960d860025812c8009603fa002580fd8009615a600258567800960902002582448009608c20025800e80096143e0025857a800960ba2002585148009601c60025840d8009618320025840680096084e0025868580096016a002580778009602d60025807a80096140a0025801282142003b0091000ec03ec003b09b7000ec028c003b010d000ec262c11c9000f80008003e000a000f82e58003e0452000f81b48003e001e001d8263800760992001d84c380076106606a08007c0004001f0e9d0007c0da4001f064d0007c0034001f05ab0007c0014001f05cb0007c08a4001f000b0007c1734001f0ec10007c0d9c001f05290007c0d04001f001d0007c003c008300410021c07fc008701fd0021c07e4008701fb0021c1a8400870d0f0021c21dc00870ad30021c28f400870acf0021c1b64008700f50021c1204008704890021c1184008703150021c010c008b0a1f0022c0244008b09b70022c0284008b009f0022c0434008b07e70022c2164008b00e90022c109c008b0d5b0022c02ec16a90041800280106001a004182d5801060002004181b4801060c9a0041829480106003a0041800780106159a0041874e801060b9600418114801060b9a00418362801060d920041818a80106067e0041835080106145a0041851e8010600860041850f801060122004180d080102008700050021c0034008705ab0021c0004008703690021c1934008705290021c007400870e9d0021c193c008708450021c2b3400870ad50021c172c008702290021c002c008705cd0021c2bd400870dd30021c2fbc00870e3f0021c174400870e0b0021c3864008705990021c206c0087079d0021c0cb40087016f0021c2b2c008703290021c047c11a5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x84505634023606d2008d81b380236011a009180438024619420091807d80246016a04328043c002c010f05cb0043c1734010f0ec10043c0274010f008703bd4023e1d82008f81538023e03fe008f83648023e1d16008f87498023e06220d168046c002c011b05cb0046c1734011b0ec10046c0274011b01970046c187c011b0dbb0046c2064011b06150046c0da4011b03670046c2a54011b04350046c176c011b06530046c02d4011b08730046c1dec011b073d0046c0534011b014f0046c1944011b01690400402260016008982e5802260b9a0089876080226013a008980cb8022606d2008981b38022604c200898345802260b160089840c802260c2a008984308022603f20089871b80226068e) (ReplayFast.packedGroup 2 0x236013a008d8053802361032008d830a8023610c2008d821e8023611f6008d84df831720113000b0044c172c011305cd0044c3b040113009d0044c0da4011303670044c09840113058b0044c0224011b0a3d0046c023c011b008d0048c1704012304410048c010c0123))))
def a20 : List (Nat × Nat) := [(0,0x7141c80ce06402bc12204e), (6,0x6340e283901600af047021009c039), (7,0x32e03901820b0057823808203d), (14,0x1ac4aa80d404001fc0c204502080e006002000f807401c004), (18,0x65c0e2839019c0af048820009c03f), (32,0x1ac4cb810007f83b81c80de04f010407e01f), (33,0x2820fe078038019c0cc04001f80dc05e0270114060020), (34,0x3501920c105d82dc15e09f0488210074036), (67,0x38a0e0067033010007f03881b80bc04e01f00f0070037), (68,0x174038a0fe078039019c0c905f02ec16009104702000dc04e01f00f0070037), (70,0xfe078033819808003f01b809c04502080f807803801800b4052020)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2581888009614760025851f80096062a002581a280096147a002582348009609ba00258230800960fce0025801180096006a0025866b800960e8a002584f080096065206d6800cc172c003305cd000cc08a400330001000cc1a2c00330b15000cc003c003305b3000cc0034003305af000cc16ac00330369000cc0d9c00330261000cc162c00330005000cc002c00330ec1000cc00940033009d000cc0284003300a7000cc02ac003300ad000cc011400330813000cc00bc00330039000cc194c003300190046c07ec011b003b051d4006606aa001982d7800660b560019858a800660452001984cc800660c720019800c80236062a008d85f1802361d16008d875b802360382008d840e802361da2008d84088023608da008d84cd80236134a008d849a80236026e008d84ca802360e86008d840d80236064e008d828b8272a0073002f001cc0d5400730045001cc204c0073000b001cc172c00730229001cc00040073068b001cc2c54007305b3001cc0034007305cd001cc3b040073000f001cc00940073009d001cc02ac007300a7001cc0284007305af001cc16ac0073058b001cc001400730369001cc0d9c00730437001cc10d400730805001cc36ec0073064f001cc3c1c007300390046c2664011b06390046c0c54011b00190046c2f8c011b0eb70046c0704011b081d0046c0c3c011b0ed10046c306c011b08110046c185c011b046d04cd40066162a00198114800660c720019818a8006614760019804480066147a0019800c802360d02008d839680236147e008d818d802360a32008d80dc81ae2011302490044c2ad401130e0b0044c13740d2d00398402800e604520039858a800e6001e003982d9800e60b5e003982d5800e6063200398198800e61d8200398128800e603fe003980fe800e603f2003980fd800e61c0e0039870c800e60866003981d6800e6147a0039851d800e6103600398408800e614ea0039807a800e608da00ec8017c0114005f08130017c002c005f05cb0017c08a4005f00010017c1a2c005f0b150017c16cc005f000d0017c1734005f0ec10017c003c005f00250017c0274005f00a10017c16bc005f05ab0017c162c005f03670017c00bc00730805001cc00e4011301ff0044c07f4011301f90044c07ec011304330044c0eb401130a3d0044c28ec01130bb70044c118401130a750044c0064011300f50044c32ac108100398000800e60b1600398017800e6100a00398327800e6108a00398005800e60b9600398114800e60d160039858a800e60b6600398006800e60b9a00398760800e6001e00398012800e6013a003980a0800e606ce00398002800e6086a003984c6800e6086e003986dd800e6008a00398409800e6014e00398052800e60b5e003981b4800e613320039831c800e6062a0039801c80226103a00898044802361036008d828b802360ece008d819f802361396008d8399802361ca6008d828680236026a008d821c802360c5e07cc8044c193c011303310044c11a4011309950044c22dc011307490044c185c01130ab90044c0cb4011307f10044c1d34011309e10044c0ca40dad003984cc800e6100a00398327800e6086e003986dd800e61a360039859a800e610360039819f800e604de003985fa800e612fe0039821c800e60f32043a8017c0114005f08130017c002c005f05cb0017c08a4005f00010017c1a2c005f0b150017c16cc005f000d0017c1734005f0ec10017c003c005f00250017c0274005f01410017c0434005f00a10017c16bc005f05ab0017c0da4005f03670017c0984005f00050017c2064005f00b50017c00bc0073081d001cc346c00730be3001cc206c00730a3b001cc00ec00730b35001cc18e4007300390044c0cfc01130e7d0044c0c5401130a950044c10fc01130aa90044c03bc0113076b0400400ee03fa003b80fc800ee147e003b851e800ee00320a9a801cc18a40073034f001cc3b0400730b35001cc26640073033f001cc1ccc00730ce1001cc1e641675002f81b3800be06d2002f805a800be0ca6002f8545800be008a002f8409800be0016002f82e5800be0452002f8000800be0d16002f858a800be0b66002f8006800be0b9a002f8760800be001e002f8012800be013a002f80cb800be0282002f8053800be0b5e002f82d5800be04c2002f82c5800be000a002f8017800e61036003985f7800e60c920039801c800ee026e003b8314800ee18ba003b81a7800ee018e003b84d5800ee064e0742801cc206400730615001cc218400730a95001cc110c007308fb001cc36ec007305db001cc264400730873001cc02fc00730a3d001cc10fc007301f9001cc0a9c16d9002f8760800be013a002f8053800be014a002f858a800be1032002f830a800be10c2002f8114800be0656002f8234800be011e002f8654800be0ce6002f81f5800be0736002f831c800be0072002f801d800be1472002f818a800be126a002f82d4800be132a002f85ef800be1632002f81a9800be088a002f831e800be005e008983a680226069e0089808a802261dca0ba48022c0094008b05cb0022c1734008b02290022c0004008b068b0022c2c54008b000f0022c16cc008b000d0022c16bc008b05ab0022c0da4008b03670022c0984008b058b0022c0cec008b00050022c2064008b000b0022c3b04008b06630022c1474008b02430022c3834008b0ebd0022c0d54008b0dd30022c2074008b00890022c2044008b00450046c13dc011b01790046c28f4011b081b0046c02340123009b0048c0244013f0a95004fc10d4013f00b504394024601f600918234802461d820091804e8024602820091818c80246131a0091804780246100a009180488027e10ee009f87298027e03fe009f8515810e2013704f7004dc144c01370243004dc3b040137009d004dc065c0137077b004dc1cf40137035f004dc0d6c01370bc3004dc3844046d0091807d80246112e009183af8024609220091824780246173605fa8047c0274011f00a70047c26fc18b9) (ReplayFast.packedGroup 3 0x5110011c1624004700f30011c304c0047022d0011c102c0047070d0011c022c1a110009851d80026147e0009823080026090200098760800261376000984b880026068a000987398002614ca0009851e8002600460009800483222004b03650012c343c004b01a10012c25c4004b0dd902e04006600020019834580066162a001981b48006606ce00198130800660b1600198002800660b960019811480066066200198005800660b9a00198760800660b66001982d7800660b560019800680066001e0019800c8009606ca0025868780096054e002580ff800961876002583b380096166a00258364800961d16002587498009613320025831c800961376002587398009610360025840e800960d2e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6390004c0c54001309990004c3b04001302a70004c1d9c00130b350004c1b2400130e930004c2a1c001306970004c0c44001301b10004c28fc0013077f0004c136c001304dd0004c169c001304610004c0024004702530011c096c00470d190011c095c004702ff0011c0c14004700b10011c1b5c004705d10011c17040047077d0011c16fc0047) (ReplayFast.packedGroup 0 0x130a3b0004c122400130b150004c08a40013))))
def a21 : List (Nat × Nat) := [(4,0x1dacba055407803901c20d406703301920c506082bc14009c048821010004e0268104060004), (12,0x197038a0e406702bc12204e), (18,0x3b583c01b00d4067032418209104081c409c041), (29,0x5d008e030414209102680ec04001d), (68,0x3b81c80cc06082c015e09f04e023811a084), (71,0x8003881b809a04502080f807803801800b4052020), (77,0x7203041760b7057821010007f037017808203e01e00e006c030)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x269001ac2c54006b05cb001ac08a4006b0005001ac0024006b06a1001ac1b24006b0311001ac32e4006b0877001ac32bc006b05b3001ac16bc006b05ab001ac2b34006b0265001ac1734006b0ec1001ac3a54006b00350050c252c15a5009d81b48027606ce009d80008027604d2009d858a802760b96009d811480276000a009d8004802760b26009d82ca802760d42009d8364802760622009d8363802761972009d843b80276159a009d82e6802760352009d8657802760b66009d82d7802760b56009d8132802761d82009d82ba80276016a009d806780276013a00a18567802861d6e00a1874a80286006a00a180d78028615a600a1861580286023e03f8804ec033c013b0575004ec0c54013b05cd004ec06a4013b000b004ec172c013b0ec1004ec1224013b0023004ec2b4c013b01ad004ec06dc013b0b29004ec0fe4013b0acb004ec047c013b046905524002619720009832780026108a000982c9800260b2a000985668002606d2000982a8800260a9a000981b38002604ca000982e5800260b9a000987608002604aa000980ff8002603fa0009812e8002603f6000986878002610ee0009856980026028a00098567800260272000982408002608c2000982e8800260b7e000980718002609760009853880026101a00098213800261a160009862d8231a000300050000c172c000302290000c002c000305cd0000c2c34000305b50000c16c400030ec10000c0da4000303670000c00040013058b0004c1a2c001302610004c2c54001300190004c16dc001305ed0004c201c0013064f0004c2284001308450004c0024013b0255004ec0964013b0251004ec07fc013b01fd004ec07e4013b025d004ec07ec013b0d0f004ec342c013b0877004ec1dfc013b0045004ec1744013b008b004ec374c013b0e3f004ec3834013b0e19004ec382c013b032d004ec3214013b0e87004ec3024013b0bef004ec0d1c013b0483004ec3194013b010d004ec041c013b009d0050c358401430b010050c28fc014309e7051d4022e06ce008b81b48022e016a008b83298022e0016008b82e58022e0b9a008b87608022e1586008b841f8009201070e0d0041c386401070e0b0041c377401070a87028840116162a00458114801161d820045859d801160ae20045838a8011617e6004584bd801161c3200458703838f2004b0e4f0012c0234004b0c650012c3c2c004b01430012c04a40e650009800c800260b6e000982f6800260c9e00098422800260002000982c580026100e0009832980026000a00098450800260d160009858a8002606d2000981b38002604c2000982e580026045200098005800260b9a00098586800260b6a000982d88002613320009831c80026062a00098012800260012004580228020e054e008383b38020e166a008383648020e1d16008382f98020e0bea008385778020e04e6008380488020e090e0083809b8020e005e008387278020e0ba20083808f83a9a008b00090022c172c008b05cd0022c0014008b00010022c0da4008b03670022c0984008b00190022c16dc008b05ed0022c2284008b064f0022c2114008b02290022c1a2c008b0b150022c2664008b00250022c18e4008b058b0022c201c008b00b50022c194c008b000b0022c2c34008b05b50022c16c4008b0ec10022c342c008b08770022c01140107008b0041c17cc010700910041c027c010705d10041c2cec010705710041c32ec0107002f0041c2c140105009f808f8023201230dd30048c092c01230e3f0048c382c012304dd034b402360c9e008d8422802361c9e008d82e0802360e6a008d841f8023602860c648045c2c54011702290045c18e4011703150045c2c34011705b50045c16c4011705170045c346c01170bef0045c1d9c011709cb0045c17d401170e4f0045c0c9c01170487050840116162a00458114801160c720045818a80116133200458586801160b6a004582d88011617c600458745801161d6e004582fa8011604de0045813880116090e00458017801160ba20045801c8011604060c94801cc17d4007305f3001cc2bbc0073011f0552400260b96000982e680026000a000980008002606d2000981b38002604c20009800c800260b6e000982f68002611420009832780026108a00098114800260d160009858a80026133200098012800260c720009818a800260b160009840380026016a0009832980026001600098760800260012003985f1800e61d160039875b800e61d120039819f800e61cfa00398137800e604d600398138800e6147e0039843b800e6090200398017800e60ba200398071800e6006a003983a9800e601fe00398082800e6020e003980ae800e600720045864a801160d560045818e801160e5e004585bc8011608e60045823a801161e160045808f801160252004583a180fc200730877001cc193c00730845001cc1744007300e3001cc225400730329001cc081c00730203001cc082c00730d2f001cc25bc0073067701f9400d60c9e00358422800d6107e0035807a800d60b820035851e800d604960e7a8017c3b04005f0799059d400260032000982db800260bda00098783800260b96000982e680026000a000980008002606d2000981b38002604c200098450800260c9e000984228002604520009834580026162a000984cc80026004a0009831c80026062a000982c580026100e0009805a80026195a00098005800261d820009851d80026091200098004800be1a16002f843b800be005e0035801a800e6147e00398230800e600460039842b800e6160e05d0801ac1224006b0639001ac0c54006b0999001ac3b04006b0519001ac06e4006b0e93001ac1ae4006b0ac1001ac1424006b031b001ac1744006b025f001ac2164006b0483001ac0ce4006b00a1004e400be0912002f8327800be108a002f8760800be04a6002f812d800be1a32002f82e8800be0046002f851f800be0372002f835c800be0636002f842b800be068e002f807a800be1cea0a3c8011c11841a19) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x54f004ec172c013b0305004ec1bfc013b0daf004ec361c013b0575004ec0014013b0593004ec1654013b0acd004ec1734013b01a9004ec1524013b0547004ec002c013b0ec1004ec165c013b02f9004ec1db4013b0e55004ec145c013b0ad3004ec306407f9003582e6800d6090600358002800d6000200358004800d60b26003582ca800d6159a0035865c800d606d2003581b3800d604d200358132800d60a92003582a3800d60b9600358114800d61d8200358350800d610ee0035804e800d6084e0035801a80286159e00a1853880286087600a1829380286027200a181298028605f600a182cb82d0a006b0367001ac0da4006b0001001ac164c006b0595001ac0274006b0427001ac02bc006b) (ReplayFast.packedGroup 1 0x9d811480276060a009d86c3802760dfe009d82a080276013a00a185a180286049600a1812181e1a013b0035004ec0da4013b0001004ec1544013b))))
def a22 : List (Nat × Nat) := [(0,0x38a0e406702bc12204e), (4,0x7141e00e5067028412204e), (17,0x100079030814009a03c010007403200c), (18,0x6b107f02000f207103201840bc0540280134060020), (23,0x3e41e00e806c0304082030), (26,0x7141c00ce05782440f204e), (28,0x2fd17441580a804001e40e206102680f006000c), (34,0x4001f20f007203801920c105f02e015e09c0488210082030), (65,0x1e80ee07203141820be05e02e01600af054025011c084), (69,0x35887141fc0ce05082000f2071030814009c04d), (70,0x6b107f02000f207103401900c20540280134060020), (72,0x1fe0e406603041600af04e023811a084), (78,0x1c507e83d01d80ea070834019c0c105e02bc14009104201e409c049), (79,0x6b107f02000f207103201840a805002680c0052020)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1939 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1939 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1939 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1939 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1939 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1939 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1939 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1939 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1939 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1939 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1939 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1939 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1939 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1939 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1939 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1939 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1939 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1939 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1939 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1939 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1939 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1939 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1939 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1939 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1939 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1939 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1939 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1939 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1939 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1939 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1939 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1939 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1939 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1939 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1939 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1939 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1939 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1939 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1939 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1939 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1939 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1939 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1939 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1939 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1939 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1939 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1939 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1939 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1939 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1939 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1939 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1939 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1939 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1939 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1939 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1939 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1939 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1939 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1939 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1939 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1939 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1939 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1939 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1939 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1939 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1939 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1939 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1939 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1939 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1939 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1939 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1939 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1939 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1939 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1939 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1939 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1939 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1939 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1939 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1939 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1939 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1939 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1939 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1939 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1939 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1939 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1939 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1939 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1939 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1939 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1939 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1939 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1939 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1939 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1939 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1939 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1939 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1939 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1939 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1939 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1939 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1939 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1939 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1939 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1939 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1939 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1939 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1939 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1939 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1939 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1939 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1939 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1939 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1939 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1939 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1939 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1939 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1939 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1939 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1939 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1939 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1939 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1939 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1939 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1939 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1939 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1939 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1939 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1939 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1939 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1939 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1939 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1939 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1939 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1939 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1939 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1939 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<1939 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<1939 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<1939 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<1939 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<1939 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 64, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<1939 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg143 : ∀ i : Fin 64, outRef (9152+i.val)%2≠0 → outRef (9152+i.val)/2<1939 ∧ newAt (outRef (9152+i.val)/2)=(9152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg144 : ∀ i : Fin 64, outRef (9216+i.val)%2≠0 → outRef (9216+i.val)/2<1939 ∧ newAt (outRef (9216+i.val)/2)=(9216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg145 : ∀ i : Fin 64, outRef (9280+i.val)%2≠0 → outRef (9280+i.val)/2<1939 ∧ newAt (outRef (9280+i.val)/2)=(9280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg146 : ∀ i : Fin 64, outRef (9344+i.val)%2≠0 → outRef (9344+i.val)/2<1939 ∧ newAt (outRef (9344+i.val)/2)=(9344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg147 : ∀ i : Fin 64, outRef (9408+i.val)%2≠0 → outRef (9408+i.val)/2<1939 ∧ newAt (outRef (9408+i.val)/2)=(9408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg148 : ∀ i : Fin 64, outRef (9472+i.val)%2≠0 → outRef (9472+i.val)/2<1939 ∧ newAt (outRef (9472+i.val)/2)=(9472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg149 : ∀ i : Fin 64, outRef (9536+i.val)%2≠0 → outRef (9536+i.val)/2<1939 ∧ newAt (outRef (9536+i.val)/2)=(9536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg150 : ∀ i : Fin 64, outRef (9600+i.val)%2≠0 → outRef (9600+i.val)/2<1939 ∧ newAt (outRef (9600+i.val)/2)=(9600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg151 : ∀ i : Fin 64, outRef (9664+i.val)%2≠0 → outRef (9664+i.val)/2<1939 ∧ newAt (outRef (9664+i.val)/2)=(9664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg152 : ∀ i : Fin 64, outRef (9728+i.val)%2≠0 → outRef (9728+i.val)/2<1939 ∧ newAt (outRef (9728+i.val)/2)=(9728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg153 : ∀ i : Fin 40, outRef (9792+i.val)%2≠0 → outRef (9792+i.val)/2<1939 ∧ newAt (outRef (9792+i.val)/2)=(9792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<9832) : outRef i%2≠0 → outRef i/2<1939 ∧ newAt (outRef i/2)=i := by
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
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<9832 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<9832 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<9832 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<9832 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<9832 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<9832 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<9832 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<9832 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<9832 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<9832 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<9832 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<9832 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<9832 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<9832 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<9832 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<9832 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<9832 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<9832 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<9832 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<9832 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<9832 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<9832 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<9832 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<9832 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<9832 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<9832 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<9832 → wantedMask (newAt (1664+i.val))=get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val)<9832 → wantedMask (newAt (1728+i.val))=get4 s23 (1728+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val)<9832 → wantedMask (newAt (1792+i.val))=get4 s23 (1792+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val)<9832 → wantedMask (newAt (1856+i.val))=get4 s23 (1856+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 19, newAt (1920+i.val)<9832 → wantedMask (newAt (1920+i.val))=get4 s23 (1920+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1939) : newAt i<9832 → wantedMask (newAt i)=get4 s23 i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
