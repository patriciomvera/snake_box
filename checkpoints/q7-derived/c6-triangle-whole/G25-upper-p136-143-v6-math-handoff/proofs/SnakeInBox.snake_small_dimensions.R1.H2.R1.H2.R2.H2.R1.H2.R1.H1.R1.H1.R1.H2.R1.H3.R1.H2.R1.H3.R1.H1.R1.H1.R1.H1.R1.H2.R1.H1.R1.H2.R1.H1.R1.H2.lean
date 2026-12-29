import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x8b3e2ba3fb02f38b6e2ce8ae4f9e09d0e5d09bceb03ab4eb9061c1853ab85e018349812d162cd8ae22b78a7838d29d4a7029b629d09a885c21a8179217817721686a40988387093024b11b024f093837b0924469056846b11904630ae42b80e0438003300cb0aac25d09ac25809540c1 else (if page < 2 then 0x1ad55ab1ae46b858115a656946be1af166f580231159b0459580839f559410455022f58b4e2be4a5e30e8c0e2f48b7e2d22910a803fd139529fe30d8c0a2f38b7a2bc20a48763afd2be21d628547446753e7468f4474f8719b23018bca2dd8b422bb8a891201220eb612044848bc62dc else 0x8c4e2f947b51ee47c96c747bd1f35b2a3428a6e28d89fd15a457169842816173ef95bb3ee57a63eed7c08c8a3128c222f88b922d68b062a93248c825a18c8d5c34c905cd16845d04b8f2e4cb992e3960d2e496f55818b982e5d7315820a15288d5b22874a1c5bc95ae287970a56c06c2)) else (if page < 4 then 0x6cd5b2b6471a8768dda4a68f9913663d4e053a17845e15788604d8148de63778db63308c9a31f8c5a2fc8ba22da8b163788dda36c8d4a3258c5630b8bee2e78b662c44eb93bb5cdd3ad4ee93bf5cea3758dae3458cba31d8c5230a8bea2e68b622c35c992cf4b392d74b697135f1e36a else (if page < 5 then 0x4b7d2e34b9dc81714df417149c697e69c6871c9fcb71c5f8f6ce5ec26cddf776b05f736afdf6f69399ca7bc59c87ba99c67b95c377575bfb777dc0f74b9e277079d487739cf56e69dad6e75b34730db2f76a5b316aa1da66905a4472edcf766cdcef66c5ceb70d1ba3667db8f6669a92 else 0x88a6261897225d83060c0830e209894620a814a0578159fe77f99fb07eb1fb87ebe1b37ef22547d7df5c7d51e547961e5b86fde0378321a88699c97723dc9285adc957251556557555b84d94c352d9e8e5445512544d5205489fcf7f5203f76693674f1d3ca4f113c973752714b892e5))) else (if page < 9 then (if page < 7 then 0x13244c713184bf12b04ab129212d54c9851613d84b610183c60b182860597fa5fa17df5f517c85ec578d5d6d7485ced7285c516fb5b39618575d5774821163428cffb3efcec939b4d9e3250b9a2a14a2621f48011b284990e8830009fc10d847611e848a123849a266848212484a2228 else (if page < 8 then 0x2f64bbd2ed4bb32ea8ba32e88af62ae8ab423808c522a072a161c585160057f15e057515c456e15b456c15ac56a15a0562154054f153853614d453214b452914a0525148c51f146c51a1464517145850e14205071418504140c4ff13f84fd13dc4f613cc4f213b84dc13604d613504ca else 0x1bf02b50ac818a03e87280bb018203de3bb8ed58075dc576c5da162957c50fc43ed0fa43d90f143750c240cd02e40acf533d2cf473cf8f3b3ce0f353cccf193bc0ede3b74edb3b68e1a3858e15383ce0e3824e083814e04380ce003778dd23744dc9371cdc53710dc33708dbd36f0bfe)) else (if page < 11 then (if page < 10 then 0x5be96f95eb1825606d81a3fdcff95efce6b5e94e183850e133848a835cd55d22a097335cc087b5c3887a5c2c7fe5bd87fd5bcc76e5ce476d1db16f45bc0b7f4ff4b85282d31f2828fa34a54a013e7d2931ffce6c1fcc7f8488ce5e03e0e5c3788dc836ecdba1fbc0e61fa40e51f9c6fd else 0x530a1e9890626c895df7f895624a7be62478915ecb88fe23c88ea24888f623976f220d741a1f97412147733a1e6851a1e385161e187921e06409fa37e7e09b821a03d75c1f4380f1cb1733decc7315ec7731dec46521ebf7af5cc064c9a8b6a19a816675989648991e64559126439918) else (if page < 12 then 0x1f347c31f1128a44290603d594c64dd5782599cb32257d7be57f17fd60497d70148123568583460e5818605d819826137980e929061398478eaa3a98ea23a68e9e3a58e923a38e8a3a18e8239f8e7984318fa0612921965204c80f3125ed346a881534d83293a1530e34c942946bdcd9 else 0x4e2a3b626d52d10134e3a844807280b53156ab585610b944a5e4e3af2581ed97b41b7b61dc033163cb557b5412226d1afe7fe0cf283e9ee958785744f9800620f8de128c542c6ba63ac52d57fb00099a10119a7a8894db236c0da61be46f71bd86ec1b946e41f387cf1f207c71f307c6)))) else (if page < 19 then (if page < 16 then (if page < 14 then 0x10991ae5ad51b20f9442407a8782079092f0c887a50ca9c7a6e1a06d52e19f782e9b5965981f188a9bc6688413581d573c83ce0d683e20d8745d9f15c61b586de5ed687319f267ed9e26b499d9804200e81d99f56ee20f683ddb606819ea185921936c11b007ab1b088855f6401b0209 else (if page < 15 then 0x1ea8d2781f9f9d6711ff064c1a9f37553137795a0f779e0af829e0ae6d9549f5ca9a6969a18c78778cf12da131221e079c34b8b860b4c32d52f54a030601e540fc11443990e5090130f50b53f14f94323011400434cd6b234ecd310878e2438f0359088530b4c5037814314245098404 else 0x69f4e1d1df18208edc5a15b4064619116d45b7a06610416795c704113a11eb73470c8550a11fe5b5575f3d650613d5d10b531d5a259a15fd57f90623d61669532110c568cee23b8d5de083020b3128a365b4deab4fa88047ae03330e995274f80e8207f53b828113b93884a691f6084b)) else (if page < 17 then 0x64f420d72609ab507d1545d28830603d1d45e496132d023b0387877d6c44d2839048175ef0d434f847994fadea63500b373b08ec116208aa0cc101051d89f107a17800cdc2457aa9fa75b7579a7f4c9da087070900a802b27809df387ce0c26023b47c2c31d0c9d79178bc64977316cf else (if page < 18 then 0x5305f9e2e5460128b822b6109f506030581138c55713e44cd228d107442580a3d55c8a7939d817b3e1138095ff938813c34b983ea1eec825101833b4f74cff33c0f8e17b4c794f0938e2df538f2da86aa4adcb6e26dc409316c7b31654cfd1ec8fa20b3ca074b6569a6bac64859e9b12 else 0xc99afd4e256c23459f92321db88104c641082882c2741b7733e05e8085034e389c60033881cc1e4cf5a20d04682d84b3d3e2409f1b8c08b28bcd202d0d1fc179959577446a62654e2e38b43483dc54bf2d889ec4b4c9bd4bfc5a21e393a94eac79a7d112fe2e5160f6ad0f4d32189b6))) else (if page < 22 then (if page < 20 then 0x202de465b6a104817e04c690d80b2275fba16248844178a9b25856d230f4b3489320027fa9fe97c9dfad36e0db92e7a23661822351e75cb4608560107c83aa52d072718f59d634906692e412f34c259465e55e6a60c1c517ff60a64c31a1952e43452889cb36099e6802609a267b97b0 else (if page < 21 then 0x2e44fb61ec49ba2818bc207a5f6560d5c7d0a0c7ab211442720849a75d7965b6b90d6910759c01815d9d4acd2d0077db687ab540c4f8c7980d44d410d345e37984042388c96460447ba87dd93b34d1a1379a62345e3debc2dcd4b731e20551949de653021f27f64d3f6d69a9b029c548 else 0x6c089e2365d925535e2658330ee82db18bf164cbfa78b59eb7c85f9783a1ad9218dd2a30fc05168acf545de589e417db4f6bcdc632290a9f22fc95543fd00f43e10cc414d7543bad8a27728e1c65a589f65a20446775a2c65a98a11bee1b9795a1ef62958a0810e1d96161edb52aceb8)) else (if page < 24 then (if page < 23 then 0x28b416629392c87424e3062458e01ee4f5e30ac2da1e6d30d19e483a7a88d4c736ca207ab8979423d2003dadc894269b19262deaf6ae0b9674fc5b90b209914b3176f629212560dd1e66011a1c4d498052ca976e1b414f11940d4f44f46117d352013539f0c47fc34467d07af2079f2d else 0x43e4b5c1674a1a442050a68d88851b805fb07644b16301b0907d63ad461226a4de805e465c49a127c3ca084809a2624b59201c9cf105c84026f8b54184930312c05c033f030e25f4b51311478339f8c6b4a84d4d18117a017f05c10491d45313497e2ddc33a31558de27dca251e98a27) else (if page < 25 then 0x47e1d122b744af74511fb26199216ef090524108a72295d642ce8b3c758da6f6d2dc6747581eb23947b01b541d62241ea963a11d316585fe186c60b5e30c5912745e777ac6407735ab37421c5478ad3904b24a057e385bc5d81810603979f86500dc16e85d0428479017305a516985ce else 0x33aa0464f710113f382dc0c649ed4c145de7789bc1480940a3b49f6269c17d07e8a09d7c7dd0c13409dd7701e313ba4a9d3b998db222df3816685990760eea5b00e83713850d52857877cc1a470e8dfef8989bec7615d2d19353b43d9120a82a11f9)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x4578e80158645f328012c389a45f0eb858e1fa59927ce645f014a45f34c5d180c80993379cbac6d087dc5565890272526d29745b7201d07d0f49af060ec00013589c81844bae47c465118982541a2468a19d8f4e151d9ba192596c04a454627845ca2b80b83152107e12d85ee1ea828d else (if page < 2 then 0x619645f3930c92614245f5129b6c185c58526c8caa2119021325c53e917dce93f5a45f5f6e45f917c9e5299a044322861329c245f917ccb4388c62a2f0dbf520f064a917cc91325a45f19dcb9c917e45f917e45f917c51b360cc83174c62d36545bc732a45f16544ee917df4a18ace7f else 0x1f1e18e917e45f917ce95917e45f83e17e8743dbdc36ea45f6f4e45f58be45f26fe45f917e45f917e45f917cd541bd59c2917e45f917d579917cc8f917e45f917e45f917e45f776645f917e45f917e45f917e45f2eb4bd8917e45f46ea45f917e45f917de5b7ee5fbb274e45f619922c)) else (if page < 4 then 0x917e45f917c1fb75fe45f917dd5c7ef245f19887dd1aa5d20917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f2944273294a45f917e45f917e45f61f645f917db932dea45f917e45f917e45f917d8e04f4e45f917e45f1f257c9917e45f917d55e525e45f else (if page < 5 then 0x917e45f917e45f917e45f917e45f1f0a45f26fa45f80b17bb917c50c917d3d64a6a45f917e45f16e49df917c586917e45f4e5850a917e02d327245f917e02e917e45f917e45f290c67580bc38818ea45f45de45f80adf70917e45f917dd5e917e45f401dfba757cd91917e45f917e45f else 0x917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917d560917e45f917e45f917e45f917e45f917e45f917e45f38a245f917e45f917e45f917e0e1917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917d2f4917e45f))) else (if page < 9 then (if page < 7 then 0x917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f else (if page < 8 then 0x917e45f917e45f389645f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f else 0x917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f)) else (if page < 11 then (if page < 10 then 0x917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f19e245f917e45f16f645f917e45f917e45f917e45f917e45f917e45f917e45f917d03f917e45f4e35981917e45f917ce24917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f else 0x917e45f917d8bb917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f38fa45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917c64e917e45f917e45f917e45f917e45f917e45f917e45f917e45f) else (if page < 12 then 0x171e45f917c9ac917e45f917e45f26c245f917d51d917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917c623917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f else 0x917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f600e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f16fa45f)))) else (if page < 19 then (if page < 16 then (if page < 14 then 0x917e45f917e45f917e45f917e45f917e45f917e45f917e45f917c62e917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f else (if page < 15 then 0x917e45f917e45f917e45f917e45f917e45f917e45f917e45f39d245f917e45f917e45f917e45f917e45f917e45f917c62c917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f else 0x917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f)) else (if page < 17 then 0x917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f else (if page < 18 then 0x917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f else 0x917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f))) else (if page < 22 then (if page < 20 then 0x917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f else (if page < 21 then 0x917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f else 0x917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f)) else (if page < 24 then (if page < 23 then 0x917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f else 0x917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f) else (if page < 25 then 0x917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f else 0x917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f917e45f)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then (0x25a11d968467580ec05e02bec05e02b005ca423f2908eca4233c40d2031014e901880a4013a4062029012e20290128027480c4052027c405e029013e701b80bc04fb80bc04e007dc052027003ee02f014809f08084032011c202100e80460808403a019c202100f80763e11d8f84663a1198e8446e807403600db603b00f806ed80ec03a01bec03e01d00dc6422364042019004d9010806402f5c06e01f00bee01f00b801eb80dc032017dc032017003ee01f00c805f88144062011a20310088026880c402200da201100680271008803401344062011007d1008803c0138804401e009c402200f006c401e00d004e202f008803ef00f803c00f3c05e011007cf00f804401f7807c02200fbc02200f005fc02200f005cd00e804401b6807402200db402200d002f402200d002f402200d005e20290088026480a4032009920190088026900c804401348044012005,0xa720a5c0a460a1809eb09d509bf09a9097b094d091f08f208c408970869083c080f07e207b407860758072a071406fe06e806d206a406760648061b060505d705a9057b054e052004f304c60498046a043c040e03e103b303850358032b02ff02d202a502770249021c01ef01c301950168013b010f00e300b60088005a002d0000) else (if page < 2 then (0x308144092011e206102881278814409a011c20510268047881840a204de205102681270814409a049e205102780470814409e011e2061028813f8814409e04da784bf0817c0a204fa703380dc050027812808c00ec205d02881368813409600dce04f024811f14092045002e28194092045a084a68211da08467f80fc0760379d84be7612d9d84a67611f9d8476740ba01f00f0076032015006aec0f603b00ddd81ec07602bbb03d80fc0777603f01d806e6e12f9b84b66e1299b847e6e1199b01d807c03801b80c804c016b703b80dc02f6e07701b809edc0ee03f01bdb80fc06e017988436040e2041018f101880a4023c4082031014f101880bc023c4082031017f101880bc053880bc0520119784b65e12997847e5e11d9784665e111e206f01880bf780c405e00fde031017809f1017809c01f880bc05600f9684a65a11f,0xa0209d409a60978094a091c08ee08c0089208640836080807f207c407600732070406d606a706780662064c0636060805f205dc05c605b0059a0536050704d804a9047a0464044e04380422040c03a80379034a031b02ec02d602a70279024b021d01ef01c10194017e01680152013c0126011000e200b400860059002c00160000) else (0x171097dc4253c40d2051018f10368144063c40da069018f103681a40a3c40de051018f103781a4063c40de06d028dbc28f6f087dbc21b6f084ff03781ac05ffc0e206f017ff03881bc09ff40e206d016fd03881b409be40e2069014f903881a4093e40d2065014f903881a40cbe40d2067014f903881a40cf6109dd8425f61096d842536108fd8423b6108cd84223fc0c205f00fe102f813c03ffc0c205f027e102f815c03ffc0c205f02be102f816c03ffc0c205f02de102f816c09f0207d0308177e817409a01dfa05d02a8077e81840ba01dc205d0268077e81840ba04dc205d02a8077e81840ba055c205d02a8137e81740b601dc205d02d8077e81840ba05bc205d02d8137c8164092019f206102c8067c81840b2049f205902a8067081640aa019f206102c8157081640aa049c205902b8067c81840b2057c205902b8127881840a2011,0xa310a1b0a0509d709a9097b094d091f08f108c308ad08970881086b083d080f07e107b307850757072906fb06cd069f0671065b0645062f0619060305ed05d705c1059305650537050904db04ad047f0451042203f403c60398036a033c030e02e002b202840256022801fa01cc019e01700142011400e600b8008a005c002e0000))) else (if page < 4 then (0x19a0ad04e82373415a091046d6824411a085ad04e823411742099048822724152099044e482a4122089a904c822410b52099044821e040f2061020c081e40e20418103c81c40c30207d0388186040fa079030c081f40f20718103f81e40e37f0bcdfc2e37f0b0dfc2837f09ddfc26f7f097dfc2537f08fdfc23b7f08cdf42f37d0b8df42c37d0a6df42777d097df425b7d094df423f7d08edf4233fc0f605b01dff03d81ac077fc0f606b02dfd03d816c077f40f606b01dff03e81ec077fc0fa07b02dde42e3790b0de4293790a0de426f79097de425b79094de423f7908ede42330207903a8167f81dc0ae037f207702b80dfc81dc0ce037fe07903b80dff81e40ee057fe07903b819ee2161,0x8610832080307d407a507760747071806e906ba068b065c062d05fe05cf05a00571055b0545052f0519050304ed04d704c104ab0495047f04690453043d0427041103fb03e503cf03b903a3038d035f0331030302d502a70279024b0235021f020901f301dd01c701b1019b0185016f0159012a00fc00ce00a00072004400160000) else (if page < 5 then (0xb7053825c06f720b705380defc1720b701bf88304162091f105882a4123e20c105882a7041620a9048f882c415a091f106082c415b820b10568247c41620af048f883041620afc105882bc123820b105782b7b415a0a5046f682c415a0a5ad055829411bd60bb05782aeec15e0ab045f582ec15a0abbb05682ac117760af05682aec41520a5044f382dc14e087e705b82bc14f6e0af053821f9c16e0a9053db82a414e087b705782a414fc20c10508247841820a104ce08284132091e1060828413b820a104e82470414209d04cf0830414209fe1050827c123820a104f82670414209f04eef828413e097a104f825c11fbe0a104f826e8413e09b047ee828413a08ddd050827412b4209d04a82377414209d04dd0827413608dbb04e826c1177609f04e826e84132095044d0826412e089a104c825c12bae0b704f825edc13e097043eb82dc132097b704c825c10f6e09f04c825f041620a1048e782bc13e08faf04f823c10f5e09f048823e7c12208f043cf824411e08b,0xbc00b910b620b330b040ad50aa60a770a480a1909ea09bb098c095d092e08ff08d008a108720843081407e507b607870758072906fa06cb069c066d063e060f05e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x8083fc1f60df8083fc1f60ef8083f41ea0ed8083f41f60edff07d83ac177fa0fb07582effc1fa0fb05dc041f20f506cc041f20f5074c041f20f706cff83dc1ae0b7ff07b839c16ff20f707382dffc1de0cf057f883bc19e0affd076833415bda0e506682b7f41da0e5056f883b419a0adfd07883b419bfa0ed07582b7f41e20ed075fc83c41d20a9f90748394153d20e706482a7fc1be0cf04fff837c1ae09fff070837c13ffe0e106f833ff41ba0cd04efe83741aa09dfd070837419bfa0dd06d8337c41c20d1048f08344192091e10688334123e20d10668327c41a20cf048f0834419e091e5062821408baa0cd0628117541920c5022f283341920c580030417c0bc05c02c00810006082f81780b80500102020c10588287041720a1020e082f4142041c105f8284083820bf05c81070417e0bd020e082fc16e0afc105f82ec15f820bf05d82dfe817c0bc05d82c815409abe05e02ec1640aa04d00ebec17609b01dfd82ec15603bbb055826c0777e0bb05580efd817c0b805b82c814c096be05c02dc1640a604b00dbdc16e09701bfb82dc14e037,0xcb40c840c540c240bf40bc50b960b670b370b070ad70aa80a790a4a0a1b09ec09bd098e095f0930090108d208a308740845081607e707b80789075a072b06fc06cd069e066f0640061105e205b305840555052604f704c80471041a03ea03bb038c035d032e02ff02d002a10272021c01c6019701680139010a00b4005e002f0000)))) else (if page < 9 then (if page < 7 then (0x3e013009003c0060021e009804801c0030010e004c02400c001800856026012002c00c0043f012007c0098043c01200700098042b012002c00980438a0c4e2811202081ff03ffe81f7ec0f7f2079f703bfa81d7c40e3de06fed036f581afa40d3ce067e5032f081877c0bfba05ddb02dec81675c0afaa055d1028e681372c0978e047b1018d780beb405b5602ba9014d3809e9404b420219f00fce80766c037320199700bca8056440231e00f8d006c5802e240130a0058083c41c20c18083e41c20c18083e41e20c18083f41e20c18083f41f20c18083f41f20f18083fc1c20c18083fc1e20c18083fc1fa0c18083fc1ee0df,0x796074d070406bb0672063605fa05be05a80592057c05670552053d0528051304fe04e904d404bf04aa04950480046b04560441042c0417040203ed03d803c303ae03990384036f035a03450330031b030602f102dc02c702b2029d02880273025e02490234021f020a01f501e001b001800150012000f000c00090006000300000) else (if page < 8 then (0x30015c09e02000b803df80a804f01f005001ecc054027809802800f6002a013c040014007bc013c070011807ab813c02e011807ab013c02c011807b3818009c0270100039f80a804e01f005001ccc054027009802800e7e02a013007c0140062b813002e01180627813002300f0062b015002c014004ff81f809003f01f0021f80f804801f00f0010fe07802400fc0700087e03c012007c0380043f01c009003e0180021e00e004801c00c0010fc06702400f804e00878033812007002700438019c0900300138021fc0cc04801f8098010fc06602400f804c0087c03301200780260043c01980900380130021f00c804801e0090010e006002400c004000867030012004e0200043301800900260100021fc0ae04801f805c010fc05702400f802e0087802b812007001700430015c09002000b8021fc0ac04801f8058010fc05602400f802c0087802b012007001600438015809003000b0021800ac0480100058010fe05402400fc0280087e02a012007c0140043e015009003c00a0021e00a804801c0050010e005402400c00280085602a012002c0140043f012007c0118043e01200780118043c012007001180433812004e01180433012004c0118042b812002e0118042b012002c0118042a01200280118043f013c09003e0078021f009e04801e003c010f004f02400e001e00870027812006000f00430013c0900200078021c009c0480180038010c004e024008001c00857027012002e00e0042b01380900160070021f809804801f0030010,0x118a114110f810af1066102a0fee0fb20f690f200ed70e8e0e520e160dda0d910d480cff0cb60c6d0c240bdb0b920b490b000ab70a6e0a2509dc0993094a090108b8086f082607dd0794074b070206b90670062705de0595054c050304ba047e0442040603ca038e0352031602da0291024801ff01b6016d012400db009200490000) else (0x15009cb006802eb006802e3809c00f1404a0058c0271802e3003c6005ed4757e2c703fe07e03c00fc07c0387e03800f80730307e03c01c007c0380183c01c00730380183f01e00ce03e01c009df80f006601f00e004cfc07802b80f80700177c03c015c07803800bbc015c07303800bbf01c00ae03e018005de00e005701c00c002ef006602b80e004c01764030015c04802000bbf81800ac03f0100059c00c0056018008002cc806002b00900400167f03f015007e03e00a3f01e00a803e01c0051f80e005401f00c0028fc06702a00f804e01478033815007002700a3f01980a803e0130051e00cc05401c0098028e006602a00c004c01464030015004802000a30015c0a802000b8051f80ac05401f0058028f805602a00f002c0147802b015007001600a3801580a803000b0051fc0f803f01e0047f80f003e01c0047f00f003c01c0047f80e003e0180047f00e003c0180047f00ce03c0138047e00ce0380138047f80cc03e0130047f00cc03c0130047e00cc0380130047f00c803c0120047f00ae03c00b8047f00ac03c00b0047e00ac03800b00475c0ac01700b0047fc0a803f00a0047f00a803c00a0047e00a803800a0047c00a803000a00479c0a802700a00475c0a801700a0047580a801600a00479c0c004f013808001e,0xee90ed70eb60e960e750e540e410e2e0e1b0e080df00dd80d8f0d530d0a0cce0c850c3c0bf30baa0b6e0b250adc0a930a4a0a0109b8096f092608dd0894084b080207b90770072706de0695064c060305ba0571053504f904bd04810445040903cd03910355031902dd02a10265022901ed01b10175013900fd00c1008500490000))) else (if page < 11 then (if page < 10 then (0x3e81d40abe40ea055f2075032fd03c81d7b81cfa81cf5812c057bc0d602bde069033ed0328097681a40cbcc047ac0479c047940477c0b601bf605f02ddf02d812ee816c037ec0ba05bbe05d02ddf02b805fb817c0af640ae017ee05902bdd02a8057a81740ab640aa015ea05902adb009f302dd7009d5009db02ad702afa02d00efd02080f7d01d8077c80e4033e40820398203900cc101c80a7c80e406fc80dc033c80dc05304072037ea015ea0259402bc8057b01b80cf280a404b4809400b680a404b9808eb011ce023940475403a015e805400b54032015c805400bd00c8056e013,0x71a06f906d806b706960682066e064d062c060b05ea05c905b505a1058d057905580537051604f504d404b3049204710450042f040e03ed03cc03ab03970383036f035b03470333031302f202d202b10290026f024e022d020d01ed01cc01b801a40191017e015e013d011d00fd00ea00d700c400b1009000710050003100120000) else (0x70830417c0bc05c02c0081fa0f506afe83d41cbfa0f907afd83bc1d7da0eb055fd83b41d7ee0ef073f4839c14fee0e9073f783a41cfda0e5052fa83b41cbea0e9072f683a41cbd60e7eb072f38397741b609bdf06e836fdc1ae097f706f835f641ae097f506a8317741aa095f506e8357741aa0c5f506c8357641aa0c5dd06c83576c1abae0d5e406a03301900c50426082f415b7a0bb056e082f4177f20c105cfc82e416f720b704cdc82dc153820b905bfa02f01700b20520253d412bea0a5a504adc8296cc12bca0ad052d6829410bca0a9052d682a414baa09904acc825410b9608d045cd82341171e08d045cb823c10f1e089043d2823410b2a08d042d2822410b2a089042c6822410b16085,0x873081d07fb07d907b7079507730751072f070d06eb06c906a7068506630641062c0617060205e005be059c057a05580536051404f204d004ae048c046a0455044003f703d503b30391036f034d032b030902e7029e02890274025f024a0235021301f101cf01ad018b016901470125010300e100bf009d007b0059003700150000)) else (if page < 12 then (0x17103a00f007003201200523207401e00e006402400a4740e803c01c00c8048014c6c5f905b00db1b17e415c02ebf45d105600b2fd1744150028cbc63506001032f18d417403ae046ed0700183581a1c19c04eb5057f04e0072d415fc130018e58717073019b581a1c19804ced473f07903c00e4070eac74107801c3ab1cb41d406aaa808a0420028009550114086005001b441974190048ed20fc07c01f00f1dac1f0078ed474107901cbb41cfc1e4072eae0f2039710175c401d71016dc401b76b07f01fbb583f00f9ac0d13ab8d0fa20cbfa18cbba18cbf978c6f970c6b8d8bf78d0bf37e8ba77e0ba3740b53698affda41fc0fc03f01f280080038810407c03c01c00800230007c83941b00c505c4e80f403e01e00ec05401ace04f024011e08a04347809e03e010007c034016b082000f207602c0080032016b002000c205c027813404001ff507402c01520a6b801e40e206e03401840a00308f017807c02000f806802d6004001840bc05c0280082000c205c02c014007802000e80500192e03700f806002f015009af007903b01d00e205801c5800f207103081780b00500105f810007f03d01d80bc03eb802000e206c0340140061bc0be050027c134096,0xe110dba0d630d0c0cda0ca80c760c440c120be00bae0b7c0b4a0b180ae60ab40a680a360a0409c509860954091508f008be088c08670851083b0825080f07ea07c507ad0795077d0765074d0735071d070506ed06d506bd06a5068d064e05dd0593053c04f3049c043803d40398033402dd0286020901b2015b00f700a000490000) else (0x2fc08003f81d80c205b01f00efa01c0ff81e40c205001b807c0337804001e40e206702c00df901a80c8037014809c02400a0024b009a03c01800b4054024fd07d03c41b80cd060d54017807c01e004e202cef008003e81e40ec06801c7702f81600af04d822f2015009804482181092e01f00dc06002f01500a401dc402080ffa01bb40d4066032702358da604c0063b41d60be05802bc14dda0e505c02c01520a6ee05f02bc1540a604766027012008d0450212aa002800c0048c018409203800c80500231c030815407601f00ee782f81600af055029aaa02140140068003c81d80c205e02800dc03e019bc05802b41540a40467883b01d00e106803041610007903b01d00c205e02e0160070020e2030417fe40ea07202dc1520a7e006701a80cc064030013b8012006a03301900c0010be02000fa07403601700793805c022009004001e00a00300126c06f03380f8070037019005a5c06e01f00c005e023e204d823c05701c009804001f00d5f810007f03981b807d8209d04d0264119bb0d5fe20c105f02f01700a002074108083c818207e03901c21004800c00400120060025c02c01520a4047821e1804c016004001a00a00275036819c0cb0457e03ec1de0dfaf81c80d4066032008ab207203501980c80228681c80d4066032008af607202d01580a8012b781c80b405602a004ada07202d01580a80129881c80b405602a004a1a07202d01580a80128481c80b405602a004af207401e00e006402400a5f40e803c01c00c80480149781d007803801900900292d03a00f00700320120052c207401e00e006402400a4a40e803c01c00c8048014,0x12c61262124a11f5119e112f10d8108f1050103a0fe30f9a0f510eed0eca0e8b0e730e4e0e050dbc0d730d2a0cf80ca10c570c0e0bdc0b6c0b230acd0a500a2d09e4098e093808e10872080e07c40753070906cd06b5065f060605af0566050f04d304a4045a041003c6037c033202e8029e0254020a01b3015c010500ae00570000))))) else (if page < 19 then (if page < 16 then (if page < 14 then (0x25c06e01f00bc0540260075c00e206e03601a00a0030b802000e206e03601a00a17004001c40dc06c02800c23c03e010007c0340160074b807c03001780a804c00e8c016007002000c80500111802c00e004001900b005230038010006402c0140045600c005902b01500900188e00f004001d00d00500191c02e00f004001d00d00523805c01e008003a0140064001e20ec06782bc123dc0c105d82bc15a08e8003e41ec0f406482e3841820be05682a40816e0a004e826412c0888003f41f40f406e02ef8417c09f04d025811d9c0ae048023c1140868c016004001900b0022020fe07e03e01e00e0f005882b81580a80487403401920c606202228c066027012008e006f907b03d01d00d805c5f010007d03d01b00b9fe0fa07b03b81bc0befd07d03d01d80dc05e4001fe0fa07b03b817d0007e83e81e80dc05e7003641ac0d40640262e014009904b02501117804001e40ec06802c6f02f813e09a04b023af81600af055029811ddc0be05802bc1540a68003c41dc0ec07403436017009904b0250111b00b8050026412c088d0058028012208e0446802c01400910470233401600a004882301110007883b81d80d00584001e20ee07403401610007c83d01d00d805c6c02e014009904a02238014209e04e02601210007f83e81dc0de05f4001fe0fa07b037817dbc0be050027c12c08eb805802a414c0a40447402e01600a90530293e01e00e90730390191f80f007683a81c80ccec05e02c015a0a40467602f015a0aa0520233b01780b005682a8149d80c105682a41190007e83e81d80dce706782f816e0b005782aaaa007c02200f0024600c205701b8080032008,0x12fe12a7125011f911a2114b10f4109d10460fef0f980f410eea0e930e490e000db60d6d0d240cda0c910c480bfe0bb40b6b0b220ad80a8f0a4509fc09b30969091f08d6088d084307fa07b10768071e06d5068c064305fa05b10567051d04d3048a044103f703ad0364031b02d20289024001f701ae0165012900ec009600570000) else (if page < 15 then (0x8e017007602000f80740296003f81c40c20580278083f41f20f607883a0171c407f83c41820b8056f402e01600a9052021f880fd07883041700b0f10708314182091042dd82c015a0a4048822e5806c01e00c005a023bc02000f207303400e39419a0c105682a413bce0b805802a4148088ec066830415a0a904ec001fe0fd07a0334177fe0fd07703781820bb8003fc1fa0e506682ef781820b704f826411d0006082ec13e0990205e80fc07c03d81a80b5be09e04e026c115b409e04e026c115a809c04c0254109f80f807a83901a90007903b01d00c205e02c0140070020b002000e206102f013404001dbc02000f207603881940717804001e40e805701c005e3006102b80dc04001900a58010006102e015c0a0020be02000fa07402d80ec03b1c02e00f004001d00a002e3807d030808003a01400670830417c0b805782b408100070830417c0bb04c8102bc07e02f81680ac04e00f4600b003800c8058028008b601f00da06a03201300590e027007802000f005001adc07e03781a80cc04e0175b80e006f035019809c02ea401a00b005002481180117804001e40ec07402c00e2fc08003f81e80ec06e01f5f010007d03d01d00d803cbe01f40f407403601700791c02e00f003a01a00a00321804c00e004001a00a00242009002800c002400c004b002000c205e02c01400416004001840bc05c02c0142c008003081780b805801058010006102e01600a00209401a007002901300900112803400e006002901300925806c01e00c005a02a0124b007803001680a804800c9401a007003001480900117804001e40e806802c00e2f008003c81d80e806801c5300d805c028013409400c9801c008003101600a00217e04001fc0ec06e02f00fafc08003f81e80dc05e01f4780bc03e010007c03400e,0x14a0144913f213a9135f131612cc1283123a11f011a6115d111410cb108110380fee0fa50f5b0f110ed50e990e5d0e210da40d400ce90c920c3b0be40b8d0b360adf0a890a3209db0984092d08d6087f082807d1077a072306cc0675061e05c70570051904c2046b041403bd0366030f02b80261020a01b3015c010500ae00570000) else (0x5d828013a094046022fb51abc047c08d5e013e046af039f6a381c780bc04f01f008003e016008f6a03901a80cc06402d01580a96004001fc0c205702480800236004001840b80550248080023ac40b405602a6b103f81840be054f907b03a01aa0c905c4780b604f01f00ec04001f00770235781840be054027f0235781e40c205a02cc780c205b01f00ec04001f0075b825c07e03801a80cc03e01800bc054026ff07e83541820bb05b8292c008003e81840aa0500248083811abc1c005f02d015003f7e04001fc0e605e01f7101820b804080c77601680ac054e800e003501980c8060bf00e807382e016e0b005680a2e982b005974c150028bf60ae01763706001032f8320091a2419c04ed120cc0266ae0660132fc02b00597e0150028d5c0ce02765c06001031a02b805da18190048ba20ac05400b00517e81580a801600a343833819804e0266ec08c01840b40370100064011c08d5e118030816806e02000c80238817e08f02000fe057010007e3c06102b80f806e02000f806b811abc0b405602a7e03c01d40e405e02c015a0aa0525f010007d03d01e40b803c8c016006e02000e806402dc406c83541820a48e00f004001d00d00640191e01f00dc03e01a00c804401dc40608106f808003e81b00c205501e4b809e03e01800bc0540268c016006e02000f80640117c04001f40f206c03580eef007f03c81c409203700cdf010007d03a01c40d603b94012407003001480980497f03d01780b805b025006a3207402e01600aa04400a47c0ec05e02c015c08c016,0x11c7117e11591134110f10f71093102d0fc90f650f330ef40eab0e470dfb0daf0d4b0cc00c6a0c060bad0b630b260af40aa80a420a1d09f809d309ae09890964093f091a08f508d008ab08860861083c07fd07be077f071906a6064205de059f052f04d80481044403ed03890366030f02b80261020a01b3015c010500ae00570000))) else (if page < 17 then (0x1e80bc05c02c815a099042c600c205501c0080032008e203e4123c403a01840aa03c012007c033c08d5e1c40bf02000fe06e02f015007dd00dda07f037819005fd58e061c40bf02000fe071032017b8813603f819c07c038014805b5883c00e17e81580a80388104063ac40d40660326b103e81b40cc04d8f82000fa06c02e00ec04001f00ef57358eb1011eb1009f101e40ec07302c015a08cb002000e206102e016c09e0209601f40e203b01780b4049ac438811e030815004001f00d005bab1c0c0fa071036819b880fe07c83c80fa020be02000fa07a03081540790006102f015c0a003701000640297c03e81e80e806c03080f3e41ce0b705802a4149c403f81f4041c403e8154070024010007c03b8d015c0a801b809f1b174415c0a801b809ebf0240021c00c105402840c002800f0063a00f007003201800b405402400a00331a030416202e0166350e202c00e606002071010007f03d01b80ae02600cf100fe05701300800320140046b107001838811901800b404802000e80640195500520110050027341780b005682a8149f20e5066832415bc08d5e07f030817c0a9d58e0607f03881bc0c9f20e7067832416e0afb002000c205502801340400199400e006002901180223005801c0080032013f207801c80e005a02b015002400a0030013a001c80b405602a004801400600258010007f030815c0a002000cd8010007d03081540a002000cf40376808fb501680ac054011c700fa05b01d808003a019e7c6edec05d82c015a0aa054d540880140092030017808002200c8003081780a004d01e008003a01400676a35781a80cc064e203b819e0b005782a813f6004001f40c20580268080023aa0cd05d828013e09dd5e0e003001680ac054,0x13fd13a71350132d12c9124911fd118a1126110110b5108310440fd30fbb0fa30f8b0f340ed00e790e060dba0d700d190ca90c520c090bd90b750b360aea0ac50a6209e609a7095b08f70893086e07fd07be0775073906ed06a1065805f405aa056004d6046303ff039b0376033702e002c8027f020c018f015000f90095004c0000) else (if page < 18 then (0xff07e830416e0b00207102000f106082e015b7c04001f40f405500ef1005e02d00f80740231c03e815404001d00d4a006e02f01680a4011cfc1fc0fc03f01f3f41ca0cd06482a79f83f81e007e03874107802400e0010ba409c04800700219781800900200042e9027812001e0085d204c0240030010ba409c04c00700315541f80ae03e00baaa83f815c07e01773f07e03c00f8070aaa0fe05401f8051c407f83f4182091e203c41c20c104ff101f20e10608267a01820ad054829bfc1fa0e50668307c81740b6059f101c20c1058703011c001820bb04880ef841820b705800df8807601c00c005e026010007c02c00ee806801e00e00640300148098048014ec06801f00dc0640300148098048016f403e01e00ec06002f015009803400ef403e01d80c005a02a010007403400c8003e81e80e807103701b00d005001e4001f40f407403081700b005001e0082000f207403401840bc05802800e00417809402dc10007903280dc06002996047006002d015008003a01a008f0033417c0b805702700c004000fc041d80dc06082ec15a09d04600eefc08003f81d80da06b01f00ee000fa07402d80f807602a00edf810007f03b01b80d603e01dd800fa07103081600a002000ed0017608002080f8076038008df80fe07903881b80bc03e01bd8010007d03081780b002000edfc10007903b018406e01f00cc780bc03e01d808003e01d0077101c0080038818006002f00fc001f40e805b01d808003a01480030816009a03c00e8050023f40e8071030817809a03c0104700c205b01d808003a014bc02000fa07903380dc0532c01d80c005a024008802ef008003e81e40ae03700cde010007f03c81d00d0037eac71707503980e206f027ee02f014009d04c8232c008003081780b004901000475881840be054027f101fa0f207302c015a08c,0x151014c7147d143313e9139f1355131612da129b125c121d11de119f1160112110e210a3106410250fe80fab0f6e0f320ef60ec70e970e7f0e420e060d880d0c0c900c140b980b1b0a9e0a2109b0093f08cf085e07fa0797073306cf066b060705a3053f04db0477041403b1034f02f802a1024a01f3019c014300fa009600570000) else (0x6c02e014009a04401e008003a0140065d82c015a0aa0520233a01c08d5e17e04001fc0dc06402f015007c03bce06402400e2061028d8010006102a814008a020f506683041760af056eec030817c0a801fee075830417c0af056823b811abc38811e03081680a802000f803a000fa07a03a01840b004d01e00800237808c02dc10007902c00dc0400190044001e40ec07403400f806e032013005af011805b82000f206802c00dc040019f206782f81760b005782b414a08e8003e81d00c205e02d8140076020e046af08c01840b40370148064023c40bc04601000790308080032008b082ec10007d03080ec04001d0064001e40ec07403400c00520260127a01f00ec06002d015007c03a0118003c81d00c205e02e015c06e020bc05801f008003e01900b00380110006102b814006e01f00c8052fc03e41ce0b805b82c015a028e202000f207403380f8052016e204b025002f01680a402200fbe047010007d02d80ec04001d8003e81b00aa03b010007c03b7607f03c81c407603701780a7901a80cc06401600a004a004f807803a81900b405602a004b901680ac05400e006002a004b082000fa07a02e008003a01ab001f40e206102b8134041c408f01fc0ae02000f8077f81e00ae05402400fc0319400dc05e02d0148064023e00c803801a80cc0640247101e40cf06082b413e09dc681c407e02e00e2031008d8010006102a814003a0199401a006e03001780a40492802480dc06002f01480923805c01d808003e01d0067100fa07903880bc05a029ff07883041780b705801023e08003e816c07602000ed040f205501e00c8048019bc02000fe07903a016006f1802c00c40520250100066f007903a01c40c204901c4780c204f01f007c02c0118c016006e02000f80640297c04001f40d806102d80eef808003e81d00c205b01dc600b005701b8080032014f6077039c19e0c905b82a6f007d03c81c40b004901c5f010007d036015403b7c03e81e80e2061026dd82c015a0a404e822efd169c1e00a803800a3811abc0c205f02a007e3006102a80dc03e019,0x17c7174b17021668161f15c8157f154014ea146a13ed136f12f2127412041194112110b0103f0fcf0f600ef00e810e1e0db80d540cf00c8c0c290bc60b640b020aa00a3c09e5098e093808e1088b083407db0784072d06d6067f062805d2057b052404cd0476041f03c80371031a02c3026c021601bf0175012b00e20096004a0000)))) else (if page < 22 then (if page < 20 then (0x11802c015407002000c805b880bf04feb107c01840b405902a7101fe0bf8003e41ca0d706282e3fc1f20f406c030416fac09e04c025c113ac42020c103f01c2e8037018208c00e0063f41e40ed07302b6e802400217481820a100f00700315541f80ac03e00b2aa827813801e00e5d004c0063b5169c0b405602a5d004f007ae80270039f20f207883a81d30007c83c81e20ee072034019a0b0ff07903bc1c80aff207883bc1c80aff2073039019a0c105d82b4153e40ed073033415b740b4e022ba45a90115d22d3827804401eff07903c41de0e4bb04f826c10c084f207503981c90007d03c815c06e02000c8053d01820b805902b4152094d62073b802000e206e03601a009e04d8c01e40c202000c8058011e40c205e01f00dc05201f00c804401dfe0fd06082dc1400408f017807c02000f804e8007f038810407c03c01c0080023a00c10488238118088b002000c205c02c013c041f40f206102480b4052011be02000fa074036013403b0007d03d01e40ec06c03400f00717804001f40f206802b80e3341760a004f827410bcf80d40660327102000c105076b076037018207c03c7283241600a9048c001e20e50680314161fe0fd07a03701820bbbc02000fa0790340160071d00b805802b415208880030417c0ad05481023805c010007403400cd6207902d0164033e80bc05b82c815a0a904a76b08003e81d80bb03c81d7880ff070830414155038811e01780ac04001f0024600f205501b808003e019e806082a41480910444f824411e065,0x11891132110f10c310a01056100d0fd10f920f460f0a0ee50e990e5a0e1b0df60db70d920d6d0d310cc00c840c480be50ba90b840b5f0b200ae40aa80a790a1609c009a8094408ed0871082807de076d072406cd0678062105b1055a051104df04af0463042703dd0394033d02f402aa0260022101cb0172013500cf0078002f0000) else (if page < 21 then (0xb002000c205e02c014003b7004001c40dc06c02800a6000c205e02d814007602000e80538811e030816c03e019bc02000f2074030815c06e019e203f81820b003f018405201ee202000f206802c00a404001900a0023a41ce0be05b82c015e0aad5e1c407f030416007e03c7101820b0048d540bc81d00b003c01c00c804001900a0034015d58d5e1c406082c00fa079030815803e01d00a71026c06903380f80700169701c407c02f015009801d0007d03a01840b603e01d808003e016d5e1c40bc838010007d03c81b00c0056010007c033abc1c006a03301900c1fe0f9060813b6c1780a004e8250119c00ce04f027009c041010cb807c030017808c01dbc0be050027c134087e046af2aa047823806101f00ec03e01d008f101f40af056826afc07f03d01e40c205e01f00def007d03c81d80c205801bca006e02f0148090022008de05b828013e09a0477603041600ad0550292fc07f03d01e40ec06e02080faf808003e81c40ca05c01e5f416e08003c81d00b003c01b80c804001900a4001840b005502800f004001d0067102020fe07903c01c007d0104700c205b01d808003a00ce202000f206803080c005202400c8047880c10580282aa04400a0030010005c0220080024001c40dc06802800e006002901300923804d01d808003a01a00cf0307801c23a07401e00e0046014e204001fe0fd06f035fd41d00a9053026410bac42c00f804001840bc05a0280083041700ad0548298111c40788304141ac43880ff07e83878181c80d40660327203141580a8052dd204c02400c202100efe83841820be05c0280081c401f807e000ff07d03b81bc0b79601b007802d0150090023e40e6066830415a0a904ec001fe0c105e02dc160040fe07c03dc1d20d6e202fc15fdac38810107903040f0020e2037813e09a04b023b880fa05f02f011e08beac7032aa04b80c804f01f00bc05a0290025d208e02781380900308154076010,0x162815d1157a150a14c0145c13f8137a132412cb129b12011167111010b9103c0f950f490f1a0ed10e7b0e310de80d5b0d1e0cba0c630c0c0bc30b7a0b160abf0a2709b7095308fc087e084e07db075e070706e20698064e060505920549051904da049b045f041303bd039a035002f902a3024c021001ed0194014a010000730000) else (0x1760b005782b414808ce205e023008003c81a00c202000cdd004f02400c2021d0058028012208e042eb10e205041fe0e104001c40a8041e203fc1fa0f2078fe83e81ca0dc06682f2fd17443880fd079039019a0b001600a35885801f008003081780a002000ef883b81a00be05782801220848003e81d00d804d0100074028011ba011c06082840fa05b01d807b880f607603341820ad054827f401600ad050027c122088e203c81d80e405802b4153c407903c415e0adff07d03d81e40e406a033c17da00cf06282c01400910465d0060828413c03700e005f880f204f82741337401fe0f206f835003d740130037011005c014004c904882281135541f80a803e00a2aa83f01c007c0307101dc0b005782381095541fc0ac03f00b3401920b0056828012208ef206b03341760a004e8233880f205782b41237401820a100e0062e8030414201e00e5d0060828403c018ba455507802600e0018c6c55507802b80e002eaaa0ae05600b80595541c00ae03000baaa830015c04001755507002b00c002cd600ce04f01fc0c205fbf45d107883341920bb05c00b00515e09f0478213880f206682bc14009f04ed7e011d6824411a0869f048823c109d80bb05802b41180868003fc1fa0f506782f816fe40ec074034019a0c90620264118088c905482281139a0ad046821b3c12208f04257e2aa804bfc1e40df06a033ffc1e40df06a027ff41e40e106e835b3c15e08f04257824411e0848003fc1f40ee06a033c17c0b7f206d03581a9140860427141ec0be05c02dc1640a6c105f02e015e0ad0500103ab1c0c1c80c905c02c015208803200dc05e027,0x12b1126811f711b8116f10fc10bf10760ff60f830f200eb00e4a0de60d900d390cfc0c990c430bea0bad0b610b080ad90a9a0a5b0a1109d2097c092608e908aa086b082c07e007940755071606d70698064c05d905aa0553053b050c04dd0494043d03c0039103620333030e02d20296025a022b01fc01980169014700f0009a0000))) else (if page < 24 then (if page < 23 then (0x4700c205501e008003a01ae2047804001f00e804400f3a03f81ac07803b017806af008003f81e40c205501bf101820b805802781380989401e40ce03001780a4049bc0bb05b828013e08e0426f033c1760b7050027c109c403f81e40ca04101000525807d03880f005a02a014f802780e006a033019003dc408f00bc04001f00c802e3005f02b80dc04001900a7100fe07d03c81b00b0038b801e40e206c03080a4023c409b01fc0ce038017805bbc1ce0b805802ac1520a4ed61c4078830415a020ff06d82ec14009f04b6af07001e40b405900cf602ec1600af05682923805c01d807c03a019be01f40f206102680b7c01800ae05402400632802480dc05e02d014f883841b80d806082475783f00e206d03300b7c41ca0cd065032411918030812405201d00cfe83ac1600af0568293341760b00568290117a1c19807d02e815803bc406e036018209d04cc700fa04d00e80640231c01d8074032011005c700c205b01d80740337803e81e40c205701bf4107803800e0060c105682a411e084e203fc1f20f2060f3f07f03e00fc078c681c405401040635541f00f003c01c3a01820ad0548223301900ba03280eb9f83e01e007803855507802700e001caaa0f007001c00c10107c83c4023cfc1fc0fc04081e40832803c81240600290120047b587101fc0fc01071007e02fc6812c05702b00760300120074023c407e83c41820a9c680ae0540240063dac3880f106082f0160020cd05e02c015a0aa054df805602a01200318003081780b8050010007403400cc105b827c1320940447102c208003e81d00c20380100074029740aaa13a08f016c07c03c01d808003e016e203c415a0a9,0x132f12d81281122a11d3117c112510cf107910220fcb0f750f1e0ec70e700e190dc20d6c0d200cd70c8b0c420bf80bae0b650b1b0ad20a860a3d09f309aa0961091508cb0881083707ed07a30764072806eb06ac066d062e05f205b60577053804f904c9047d042603e703c40351031402d5027c023301f40184013b00bd00300000) else (0x3880fc06082c015c07c03080bb811abc2f016004001fc0f206102c015806e02000edd02aa07102c20c10508160038016008dd00e2030414207903881840b605000cf101fc0fc070030415c07e01776a0e205fc1f80f8070030414209804802000fe02600874839c17c0b704c0254120089cbc57f050810004401c00c6362aa87102000ff06081f00e004001700a00251c02e013407602000f80740237403880e1060828407002d00f8044011748138098048005402100078839018a0c105f02f01700b005782a0122084ec05802b415408cba011804e026007002000b0023b51d04d5fc40a0030010004101879df010007d03c817c0b603c01dd5408f0178076037010007c01c004b801e40e206e036014009e04d01855504c02400300120085a82aa82400240108f044018209d04c817807c030010007c02200ee046af0e202000fe07903081600ac02000c8023811abcaa811e030815006e02f010007c009c08d5e5540e2047023006101e00a403a019d625540e202000fe07103201840a801f00edf823c0bb03f81c40dc06101d807c032016c004001e40ae04101f00f006e02000cdd008f030414209e02f00ec06e01f0074001e40e8069033816007c037019005af011805b82000f205801b80940400198003e81e80c205e02800ec03e01dd003801800b40540290130074023780b801f40f2071036019c0a0038ba40c105c02c014209f02000540212808c00dc060029013007c032011fa07a03c81840b805002480f0041780b803e01d808003e01d0070033f81840b603e01d80a804001d00cf02357955038817f03080bc03e01d8003c81d00c205c02b80dc04001f8003c81d80e8058010006402c014bc04a010007903b01c40600290135f810007f03c81b80c203700fdf810007f03c81780b603b01bf6b0e203c41820bc05c02c00415502c205e01f00ec03e01d008eb10e205f02f007d03c81c40c91e03f813c07602000f80740233701b80c005202600f806402355025806c01d80c005a00c0037f03e41c20cf062830413c099e205f823c08003f816c04001ffa05b01f00ec05402000e8066000fa07a02a80e006402400ef203001680a804001d00d00338813603c815c07002600ff101c20b0057828013e084bc02000fa07902480a40337804001e40ec07403080663807d030808003a01a00a7101dc0cf06082bc15a019,0x1afa1a9619ef196f18ef188b17d71774171b1681161d159d155114ac1470140a13e5139b1393132f12bc124b11ff11c01128108e10010f740ee70e5c0ddf0d5f0ce20c640bf40b850b140aa10a3009c1095208e3087008000790071f06bb065705f1058b052504c1045d03f70394033002ce026b020a01b3015c010500ae00570000)) else (if page < 25 then (0x31b174415c0a803880c7880e606f033c19a0c105f02c015a0a404c7802b815009c04800c4039abc3880f807803801980ae04f024010007d03800800320150087102020fa07c03c01cc0e506483041600ad0548263f01e00ae05402400f8031fc07c03c01980c806002a008003c0140074033ca0bc05c02c81600a9052023410bda0e506402f016e0b205802b41520980487101fe0ef06780c4031e00ae054026012003100c7102020fc07c03c01820ae054024010007e01e00c405e01d00c7102020fc07d03e01e00e6072830415c0ad04e02401000310170074031c407303941820b005682a4133c08d5e5540e202000f206102e014007802f010007c03b0007903081700aa05001d808003e01de506482e01600ad0548267941920b805802b415208ae106782c015a099048823b880e606682c015a091c6c0ae05601c4082031f205802b80f806e0320130064028008e203f01e00c105802b010007903800bc058018f2071030816c0b005001d808003a014d621c403e81e40e206e032012407802f01600a003a01288014006002d0100074022008cb80dc0460100038018f707382e01600a90527203301900c505e02e01640a404263605702400e2041018f6935787102c010107e030410007f030816004001f00c8058023c08d5e5540e202000fe079030817004001f00e8047b51abcba05540e2030414208003f81e40c202000f0047811abcba05540e2030414208003f81840b80500100074023daceac7410e202040fe0619d01f40f405b01f00ec05401faaa0c00480100024010e202000fe079038818406002900c80478810107e83341820ad04ec001f40e8071030816009a03c0100047880cc060828013e09dd606682ec14009d045f101c00c10508278138098e20304152091e204041f40f807803981c00c906082b41540a904fdf810007f03b01c40d603e01deaf0bc038010007903881a80c806002d015806f7804001fc0f205501b8067880f507782c015e0ad8c0154070037014808003e019008f3e07001980c8060ed46ed07801c3b51abc1e0070d621c40b881f40f20710327e03c01de0ed07203323803b010007c03a011002f1023007d03c81c80d4066032018404802000f8064023c40bc04640fa079032018403e019008f4107f83a019e0cd06081f80fa07203680b78808003e81e40ca058010007c032014e065d02aa87100fa07903080f803e019008f020e203c01820ae05081f40f20610170070032011e046af2e815503880c105081f40f206100e006402355038808003e81d00c205802a807c032011,0x1d521d061c7b1c251b571ab21a5c19c5195518cb1881182b175f16791615156114e4148e143813e21398134c12d0123811bc110810a41058100f0f9f0f530e850dde0d2a0c690c100bac0b600ae20a8b0a0e09c4097b092408f4084f07eb075106fa06b0063f060005ce059c054304fa04a303f1037302e6026801db0134008d0000) else (0x1ac4388140060010407c0380104001fe0fa070835c17c0b7be02000fa07a03c81340798d8ba21c407880b80597e8ba212c05602a009a03c01800ab58871027407903301900b203e00c802f8809e04c00c005e02d014807802200ce205840f20550120066f008003c81d80b005501c58010007d03881840aa02000c8047880fc07202c015e0ad0520277880ff07203381780b005782a813c09d0487f83bc1c80c00540240063c401ee340e200b8058028fd07503981780b005682ab880fd06482c015a0a904565f05c02c01520a404501e40e2069e204001fa0f907b83041780adff07e03d81e00ed07303901bc0cc05f02ef880f807b83c01da0c105802b4153c407f83341820b005682ac1520a104e8262e9030414209000f0070021c08d5e16004001fc0c20500268080033c407603301820bc05802b415209ce203f81e00ec06082c015e0ad04fdfa2e8830416202c0145d00e203301820a000f0072fd07101820b105780b0051d00c105d82b415209d04276a2e882a0142090038810006201c00c7101820af054fc03701800bc054029010007c034016008fc03001780a804c02000f806802c011e205001f00c005e02a013008003e0110045f806082c405802880832018209003e01e00e2061028ff03d01d80e206101f00c005e02a01371015a0a9048f101800b005781000580280087101fe0fd06082bc134040ed61c407f82040e2061e202c015e0a9e203041700b004f027012e089ba411e04f027012003e01d808002c0100077102000c105f02f01700b0d621c407f03f01f00f0e20274132091da06c8324133c4066832414009d04cdd006482dc12006101080478181f40f606603200ef8806e03400c005e02d014ff83bc19e031ff07e83d01d80c105de3405702a00e2031,0x145513ef1398134112f5128212021184113a10e31072100e0f830f2d0f170ed80e820e2b0db80d540cca0c590bce0b750af50a840a1309c7096e091508bf083f080f0787070c0683064405d30557052704c3046c042003f0038c02ff02a8025c022c01fd01b3015a010e00b70088003f0000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1656 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<9148 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank) i else 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000020001000000000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<9149 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<9149 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<9149 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<9149 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<9149 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<9149 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<9149 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<9149 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<9149 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<9149 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<9149 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<9149 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<9149 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<9149 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<9149 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<9149 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<9149 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<9149 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<9149 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<9149 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<9149 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<9149 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<9149 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<9149 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<9149 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 56, refAt (1600+i.val)<9149 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1656) : refAt i<9149 ∧ rawSeed i=rootMask (refAt i) := by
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
  · by_cases he13_19 : i<1216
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
    · by_cases he19_22 : i<1408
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<9149, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1656) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<9149, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1656
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5b30269c15e409a705fd0269c325409a705af0269c194c09a7033b0269c1ecc09a706e10269c332c09a707bd0269c0044107d026f8254809be0926026f8247809be0e92026f801d809be031a026f805a802ca03d30bdd00f4c171c03d3052f00f4c172c03d3053900f4c172403d305c500f4c232c03d304e900f4c11d403d3046f00f4c11cc03d3047100f4c123403d307a300f4c205403d3081f00f4c16f403d305c100f4c2e8403d3026f00f4c09a403d305b900f4c2c4c03d3033b00f4c16cc03d305af00f4c2c5403d307b500f4c1ef403d307bb00f4c020c126d018f809b82142012304830048c33540123012f0048c044c012308970048c1724012305c50048c232c012301010048c3144012304d30048c212c012301870048c058c0123009100c7c05fc031f05bd00c7c16e4031f05b300c7c16bc031f07b500c7c32c40f75017f83d1805fe1056085080b1c02941869009182e2802460b920091806980246020200918241802460b96009182748024609ce009182488024608ea009182478024609c6009180508024602c600918652802460b160091806280246012600918048805fe02fe018f804c8063e0e92018f837c8063e1166018f830981cda025f0bdd0097c120c025f05c50097c12a4025f05c70097c14bc025f05cb0097c0a54025f05390097c3354025f04e90097c124c025f04910097c11d4025f046f0097c11cc025f04710097c138c025f048d0097c0db4025f07d50097c3254025f018f0097c1d8c025f05bd0097c16e4025f05b30097c16bc025f068d0097c32a4025f07bb0097c04bc03d3011b00f4c004403d3027500f4c20fc03d3083300f4c1d2403d3094300f4c07a4103d076385ee81d8e09d2076382e681d8e0c5a076383fe81d8e102e0763861d81d8e0cbe076382e181d8e0bbe0763859881d8e15ea076382e981d8e03ca05c080c7c2f74031f05c700c7c14bc031f07d500c7c120c031f05c500c7c12a4031f0cd500c7c1724031f049300c7c11d4031f04e300c7c1234031f000300c7c208c031f007500c7c01cc031f060100c7c224c031f074900c7c1bcc031f036100c7c2054031f034900c7c063c0ec705d303b1c27d40ec7085504a14180e0906060382e28180e0952060382e38180e0a5e060382e58180e052a0603829c8180e091a060380868180e02460603830181d8e06da076383ea81d8e192a0763832f81d8e0ffa076382de81d8e0b72076382d981d8e0d1a0763800181d8e0de6076380398208a0d1b05af0346c33540d1b05c90346c32a40d1b07bb0346c0cdc0d1b00110346c32c40d1b0b150346c01fc0dcd065f864e8170a0c07010d0301c04040c0704830301c17140c0704a90301c1e540c070cd50301c172c0c0705c90301c171c0c0708630301c16fc0c0705bb0301c16d40c0705b10301c11cc0c0704710301c11bc0c0706550301c124c0c0704910301c123c0c07048d0301c24bc0c070a3f0301c05140c0701430301c05340c070603032fc00440cbf0b7f032fc1bcc0cbf04ff032fc02fc0cbf0003032fc008c0cbf0a65032fc155c0cbf0cb1032fc32dc0cbf040f032fc23fc15a105ff8080817fe065a05ff8246817fe17f205ff80f4817fe09a605ff8670824ba09a704830269c335409a701e90269c044c09a708970269c040409a705c50269c12a409a705cb0269c172409a70aa90269c169c09a704930269c123c09a7065f0269c1c7c09a707190269c229c09a7034f0269c0d3409a705ff0269c1ff409a709e10269c16f409a70b670269c134c0d1b04d50346c16e40d1b00510346c02d40d1b01910346c1aec0d1b00b30346c16cc0d1b015b0346c02fc0d1b0b170346c1e640d1b00110669417fe0f2a05ff866a817fe0b9605ff82e3817fe092605ff8246817fe0b8605ff82e0817fe05e605ff847f817fe060605ff84cc817fe0ec605ff819d817fe0d0e05ff81b0817fe06ba05ff81ad817fe0bfe06f8832fc17140cbf04a9032fc33540cbf05cb032fc232c0cbf0493032fc12340cbf0143032fc180c0cbf0749032fc0d840cbf04f9032fc1e8c0cbf0815032fc17040cbf07bf032fc170c0cbf030303b2417e609d205f98273817e609ca05f98271817e6103605f9849781fca0bdf05c902f7c17140bdf00d305d7417a604720a1882d4c046c0b53004902d4c0044161100cb82e48032e036600cb82e28032e01a600cb866a8032e009600cb82cf8032e019605a980eb82e4a048b05ab0122c16a4048b0aa90122c1244048b073f0122c08e4048b023f0122c09140bd30b0b02f4c1ef40bd309df02f4c17a40bdf095904f54168e17ba05a385988168e0ba605a383fe8168e0b7a05a382dc8168e0b6605a382d78168e09d205a382e88168e196205a382068168e0b8e05a382978168e0f2a05a385058168e19aa05a382e48168e09c605a382728168e09ce05a384d18168e0b9e05a382488168e150605a384db8168e131205a383de8168e0baa05a383e88168e02be05a385b68168e037a091482abc2f740aaf047302abc11c40aaf046f02abc19540aaf08df02abc2cc4082d04db82488136e091e04db800e829920037001b03f3412d619aa04b582e4812d609b604b5826c8167a096304930258c1234096304fd0258c1c34096301a30258c182c096304cd038c412b6151e0acc8063c218c018f05bf0063c16ec018f04930063c1244018f05ef0063c12d4018d04a5824681296091e07868158c2f74056305410158c0bac056302f7056f40a16150a028582ab80a12023b0129008ec04741001025d829d809760522025d828981a3204b70bdd012dc16d404b705af012dc17e404b705ef012dc093c04b7024d012dc096c04bb025d0158c2a1c056302b104e2407ae136601eb82d1807ae0b8601eb80f58129614ba05d28123c16ac048f05b10123c1294048f04ad0123c17e4048f024702f9412be0f2a04af81b8812be096204af82578197e0ba6065f832f8276614ba0b94816cc2f7405b3036d016cc23bc05b309d9016cc1a9c05b30b2f016cc0b641639) (ReplayFast.packedGroup 3 0x4a90048c3354012305c90048c171c01230aa90048c169c012304910048c0404012300910346c15e40d1b07fd0346c27840d1b05bd0346c01240d1b08930346c29ec0d1b05b90346c01440d1b00c90346c137c0d1b05b30346c167c0d1b05af0346c02ac0d1b0b170346c1bbc0d1b05570346c000c0d1b0cb103dd415e617ba057982e1815e6166205d28269c2f7409a704830269c171409a704a90269c171c09a7052f0269c172c09a702950269c14e409a70cd50269c172409a708cb0269c124c09a704910269c11d409a704e30269c123409a700d30269c212c09a705ef0269c09bc09a707a30269c205409a701e90269c16f409a705c10269c024409a705b90269c174c09a709430269c282409a7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4e30370c13940dc304e70370c268c0dc304e90370c12340dc307fd0370c17840dc305bd0370c16e40dc305b30370c1a340dc3030d0370c0c140dc30b1f0370c23cc0dc304f9059741a360b8e068d829781a360b96068d814a81a360a72068d82e481a36192a068d847e81a360676068d813482c52012304d30048c04bc012304830048c17140123) (ReplayFast.packedGroup 0 0x370c2f740dc3))))
def a0 : List (Nat × Nat) := [(13,0x8f016c09e03e01d808003e011), (72,0x71018207103081580a80230100074032011), (99,0x18d42740ba01f008c03a01a), (101,0x71010007f02d80a804001f), (142,0x1abc1c007d02e81580a801d), (151,0x3880c104081840a80230100074032011), (177,0x1c404001fc0f207103080a4032011), (191,0x3811abc10007f03081680a805001b8080032014), (199,0x8003f81840ae05001b8080032014), (244,0xe203040f807002d01580a80230100074032011), (245,0x1dac2800c1038813808203e01e00e0040011), (290,0x5f8070830417c0b805782a014207a02000f8076023), (291,0xc6c5d1057829c082039), (301,0x65e2fc831415e0ab0538114074036), (302,0xec05f02ec1640ad055029011603a), (311,0x7f030815c07c0370118080032014), (322,0xe2835c17c0b805b82c814c036), (344,0x7f83ac1c80d706782f81760b7), (364,0x1cfc1fc0ee072034019a0b004081f80e0041), (594,0x25004901c00c0052023), (598,0x3880ee06782c015e084), (599,0x76b2d3038419e0c104f0138082039), (600,0x2000f206803081600aa05001e00e0046020), (602,0x38813a02e816c07c02a), (617,0x3880c103f81840a80230100074032011), (621,0x4b80e204f01f00bc046011), (683,0x7101820ae03f01e005c023), (700,0x76b0e203040fc078), (721,0x3880ff06082bc14008003c01c40b6023), (724,0x10006102f016c0a003b016808003a011), (756,0x3f41c20c105f02e013e040), (759,0xe201fc0c205b015008003a019), (764,0x1da82c008003f81840b4050011808003a019), (767,0x2e807101820a103f01e40e20610118074032011), (769,0xe203040fc07803881840aa0230100074032011), (815,0xed61c404081f80e2061), (838,0x6340e204b02000f1060809003a011), (880,0xed41c409603040fc075038008c03a011), (945,0xd5e1c406082040c2023)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc982728032609c600c982468032601920253850b8094e04a606f984f181be613d606f9856181be6048606f9802381be60df2075d858a81d760b66075d82dc81d760b7a075d852f81d760e92075d820881d760032075d828e81d760126075d804a81d7616fe075d83f0825ba0e93049103a4c12340e930011038841be60b9206f9802381be6142e06f9866a81be60b8a06f9823981be608e206f9823781be60caa06f9827481be609ce06f9824881be608ea06f9803f81be6010206f9804c81be6019e06f982cf81be60a3a06f9855c81be6156e06f9800881be616fe06f983d281be6147606f9830b81d6a0a3b0019052b4094e01920253850b8094e1962025381998094e0f2a025382e38094e11fe0253819d8094e11b2025381818094e0b96025381798094e0a5e0253814a8094e0b8a025384318094e0b7e025382dd8094e0b6a025382d88094e08e6025382388094e08de0253832a8094e09220253823a8094e091e025382d58094e1976025382d78094e0bee025382d98094e0b72025381f38094e0132025383c88094e14ae0253831a8094e0bd60253800c8094e06ba025385508094e1516025385ea8094e0d86025384cc8094e0a8a025383ee8094e0a9e025381418094e04a606b081f3c2f7407cf04e901f3c173407cf0af501f3c16f407cf062d01f3c205c07cf05df01f3c1ff407cf0a1701f3c1e5407cf05c701f3c23fc07cf033b01f3c26dc07cf032d01f3c0c0c07cf05cb01f3c0bcc07cf029501f3c335407cf086301f3c232c07cf049101f3c123c07cf048d01f3c1dbc07cf067501f3c0d6c07cf05e301f3c320c07cf068701f3c0b0407cf0aa101f3c0d3407cf05ed01f3c17ac07cf0c9d01f3c03b407cf013d01f3c1e4407cf014d02c7403260f2a00c982e5803260b8e00c9814a80326060600c984c980326196200c981998032611fe00c9819d8032611b200c984db8032606d600c9866a803260b8a00c98431803260b7e00c982dd803260b6a00c982d8803260b5a00c9824980326092200c9824780326091a00c9855f80326019203e784f480f9e0b5603e7865d80f9e190603e7819480f9e0b5e03e782fb80f9e06c203e7855080f9e0b6603e7858b80f9e0b7203e782de80f9e0bd603e783fe80f9e0f2203e782bc80f9e013203e7825580f9e0e2203e7830380f9e002203e7847380f9e046a0be88064c218c019305bf0064c16ec019305b50064c16c4019305c70064c1e54019309b70064c2afc019305f50064c17140193036b0064c16ac019305af0064c16cc019305b90064c16f4019307fd0064c15e4019304ab0064c032407cf08ff01f3c0cec07cf0cd501f3c0d6c07cf076f01f3c020c07cf03f701f3c17cc07cf0cb101f3c17dc07cf0b1701f340fde091e03f7824680fde02b6071481f3c2f7407cf05cb01f3c0bcc07cf053901f3c171c07cf029501f3c19bc07cf079501f3c26dc07cf0abf01f3c16ac07cf0cd501f3c218c07cf05bf01f3c16ec07cf05b501f3c16c407cf05f501f3c23fc07cf033b01f3c0d6c07cf076f01f3c026407cf03f701f3c0a4c07cf05af01f3c16cc07cf05b901f3c236407cf030301f3c2bd407cf052f01f3c171407cf049101f3c123c07cf033901f3c18d407cf079101f3c1b4407cf035d01f3c17ac07cf0a1501f3c1b0c07cf0aa101f3c2a2c07cf022d01f3c0a0c07cf099901f3c151407cf07dd01f3c153c07cf03e7028ec094c0d6103f785ee80fde0b5e03f782d980fde0b7203f783ca80fde0b8e03f7847f80fde067603f7846c80fde060603f782e580fde05e603f7857a80fde052a03f782e480fde10c603f782df80fde0b7603f782da80fde092203f7824780fde051603f782ba80fde193e03f782fb80fde0da203f7858b80fde0c6a03f783c880fde06ba03f782f580fde0d8603f7854580fde05d203f783ee80fde0a3a09c480f4c171403d304ab00f4c335403d305cb00f4c172403d3049300f4c123403d301e500f4c04a403d304f900f4c28b403d3060900f4c2e0c03d300c503cf404be0b8a012f8255804be19aa012f82e5804be0b92012f8249804be091a012f827e804be0246012f8245804be145a012f8304804be0efe012f8374804be018a012f8064804be0b82012f80f28214a01930bdd0064c1e54019305cb0064c218c019305bf0064c16ec019305b50064c16c4019305ad0064c11cc019304710064c11bc019306550064c2bd4019303030064c0fdc0193075d055e402ae00b600ab82e2802ae095600ab83ca802ae19aa00ab82e5802ae0b9200ab82e3802ae10c600ab82df802ae0b7600ab82da802ae08e600ab8238802ae08de00ab832a802ae092600ab8248802ae08ea00ab8247802ae091a00ab8241802ae022600ab80558032609fa00c980918032619c200c9830580326145a00c98303803260bfa00c98374803260dce00c9843e8032613fe00c9805f80326004600c9801780326005a00c9800180326016200c9837a803260e3200c985268032606da0bee8055c120c0157005b0055c1714015704ab0055c3354015705cb0055c1724015704930055c123c0157048d0055c04bc015700910055c1d240157003b0055c062c015709c30055c0144015700b50055c17f4015700b30055c1704015703610055c02fc015709990055c0d340dd1009185ee8024609a600918241802460b8a00918254802460b8e00918297802460b960091829c8024619aa009182e4802461196009182748024609260091823a8024608de009182398024608e20091824680246012200ab8055803260f4600c9840a8032603d200c9840f803260b7a00c982bc80326174200c985ae803260b7200c9827c80326067600c98134803260b6600c9830282c52015704d30055c04bc015704830055c1714015704a90055c3354015705c90055c171c015704930055c12440157048d0055c0124015708930055c046c015700510055c01fc015700c90055c0514015705fb0055c1b84015705790055c044c0157079d0055c1c6c015700ab037cc137c0b3d) (ReplayFast.packedGroup 3 0x5b303aec16e40ebb05bd03aec1be40ebb007d03aec02040ebb00bb03aec033c0ebb098503aec2c0c0ebb0b8b03d141be610c606f9824881be6091a06f983b781be60cea06f983a481be606b606f982f181be613ba06f9816281a1a04a708d90129c27ac04a70a170129c0cac04a707950129c171c04a708ff0129c0cec04a709b70129c0cb404a703030129c172c04a702f30129c0a5404a705c90129c171404a7048f0129c006404a7051d0129c231404a700950129c0d8c04a70bc30129c0d3c0d3500c983ca803260b9600c982e380326052a00c9818180326132600c986588032611fe00c9819d80326136e00c981968032611b200c981b48032606d600c9866a803260b9200c984658032609ce))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xc90129c171404a700370129c285c04a704a90129c1e5404a705cb0129c171c04a702950129c0c0c04a709930129c32c404a708ff0129c0cec04a709b70129c0cb404a708d90129c0bcc04a7036b0129c335404a705c90129c11cc04a704710129c11bc04a706550129c232c04a7048f0129c27ac04a7025303aec155c0ebb07b503aec2ae40ebb) (ReplayFast.packedGroup 0 0x4a7))))
def a1 : List (Nat × Nat) := [(72,0x3880c103081580a80230100074032011), (85,0x1dac3880ff06081e40e00610118074032011), (100,0x7101fe0fd06082a4046018), (151,0x3b587101fe0c103c81c00c2055011808003a018), (244,0xe201f40f2061011808003a014), (297,0x2e807101fe0fd06082a404601f), (499,0xd0e1c409603fc1fa0c101780b404601f), (507,0x4a00f207101c00c0052023), (654,0x4b807c030017808c03e011), (892,0x1a1cba012c08003f41f403c01800b4046011), (932,0x4b0078030016808c03a011)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4e50163c1244058f048f0163c138c058f06d10163c17dc058f0b170163c162c058f00950163c066c058f02610163c0b0c058f0a2b0163c1a6c058f0a890163c0d8c058f02e90163c0d2c058f09ed0163c1a1c058f098b0163c2a44058f05890163c1f8c14bd02c385ee80b0e15ae02c3800c80b0a04c307950130c171c04c308ff0130c172c04c307dd0130c15f404c30261064140b0e17ba02c381a780b0e0b9202c382e280b0e15ae02c3854982f0a045b0bdd0116c0324045b08d90116c1e54045b05c70116c23fc045b03030116c172c045b02f30116c2bd4045b02950116c2854045b06c30116c1554045b02e90116c08b4058706d10161c27b405870c830161c1a1c0587057d0161c15641511022d85ee808b60b8a022d82e3808b60b96022d8179808b60606022d814a808b60d86022d8140808b6142a022d81a7808b60582022d8064808b60f2a022d847f808b615ea022d84db808b606d6022d82e4808b60672022d864f808b6057e022d8145808b6045a02c3803b80b0e0cb202c384ef80b0e063a0bc28160c2f740583007d0160c0324058307950160c171c058308ff0160c0cec058308d90160c0c0c058305cb0160c0bcc05830af50160c0a5405830cd50160c218c058305bf0160c16ec058305b50160c16c4058304910160c16ac058305af0160c16cc058305b90160c0b04058706d10161c17d405870ce70161c327c0587076f0161c178c0587035b0161c2344058707650161c1a1c058709d70161c15f40587055b0161c2854058706c30161c1554151102c185ee80b060f2a02c182e380b0611fe02c1819d80b06019202c1843180b060b7e02c182dd80b060b6a02c182d880b060be602c182e280b06094e02c181b580b060b5602c182d780b060b6602c182dc80b060b7a02c183fe80b060af202c1827480b060b9a02c1857a80b060c5a02c1840b80b060bbe02c181fb80b06012e02c1818180b060b9602c1817980b06052a02c1824880b06091e02c1813280b060bee02c1858b80b060f2202c1831a80b060bd602c181ae80b06154202c1854580b06190602c1813081f7200fb0bdd003ec032400fb0795003ec171c00fb08ff003ec0cec00fb0af5003ec0dac00fb05c5003ec218c00fb05bf003ec16ec00fb05b5003ec16c400fb04e9003ec173400fb0083003ec01f4058305ab0160c17cc058305af0160c129c058305b30160c16e4058305bd0160c18b4058307fd0160c205c058305790160c0fdc0bbd007d85ee801f60132007d8041801f60192007d83ca801f60b8e007d847f801f60676007d846c801f60606007d82e5801f605e6007d857a801f6136e007d8598801f606d6007d8273801f609ca007d8248801f6091e007d8271801f613d6007d803e80b06057e02c1858b80b060f2202c1831a80b060a3a02c181ae80b06157e02c184ef80b06158202c1850a80b06047202c1816680b060c7e02c1821180b060bfe0420815fc2f74057f033b015fc1714057f0863015fc16fc057f05bb015fc16d4057f05b1015fc13a4057f05cd015fc20f4057f05b3015fc16e4057f05bd015fc18b4057f07fd015fc205c057f0579015fc177c057f04ab015fc0fdc057f0cb70202401f617ba007d846c801f613d6007d8067801f60176007d8040801f600fe007d8064801f60f2a007d82e3801f611fe007d819d801f6136e007d8196801f615ea007d81b4801f606d6007d866a801f60b92007d8274801f609ce007d8248801f608ea007d8247801f6066e007d8368801f6193e007d8193801f600fa02bf855f80afe158602bf850b80afe12b202bf800880afe171a02bf849480afe0dd602bf831980afe096a02bf826680afe0c2e075a803ec2f7400fb0795003ec032400fb05c7003ec23fc00fb08d9003ec2bd400fb0337003ec1b4400fb0c9f003ec0c9c00fb09eb003ec020c00fb0081003ec01f4057f007f015fc0cec057f09b7015fc0cb4057f0303015fc172c057f02f3015fc0a54057f0539015fc3354057f05c5015fc123c057f0253015fc2774057f0ac1015fc088c057f0a17015fc00dc057f0bb5015fc1b04057f059b015fc2a84080d0253800881e62019307950064c171c019308ff0064c0cec019309b70064c0cb4019308d90064c3354019305cb0064c1714019304930064c1234019300c90129c12a404a70253015fc0afc05830ac10160c27ac058304830160c0b04058707490161c00440587007f0161c1814058706e70161c0d840587034d04cc40b0617ba02c182e380b060f2a02c184db80b0604a602c1815f80b0613be02c1811c80b0611b202c184f580b06158202c1806480b060b9602c1814a80b06060602c184c980b0615ea02c1859880b0606d602c1823980b0608e202c1823780b060caa02c1820a80b06082602c182ff82aca057f0bdd015fc0324057f0325015fc32c4057f0333015fc1e54057f05c7015fc23fc057f033b015fc2364057f0303015fc172c057f02f3015fc26dc057f0cd5015fc218c057f05bf015fc16ec057f05b5015fc16c4057f0491015fc1234057f05ab015fc32ec057f05af015fc17dc057f05b3015fc16e4057f02c3015fc0264057f076f015fc19d4057f035b015fc178c057f0c83015fc1a1c057f02c1015fc0afc058f057d0163c0b14058f0a890163c1a7c058f02cb051540b0e162e02c383ca80b0e0b8e02c3847f80b0e067602c3818180b0e0b9602c3817980b0e136e02c3814a80b0e10c602c3824880b0e091e02c383c880b0e0c6a02c382f580b0e06ba02c3855080b0e151602c3850a80b0e133202c3816680b0e058e02c38161830aa04a705c50129c032404a704a90129c32c404a703330129c1e5404a705c70129c23fc04a7033b0129c0c0c04a705cb0129c0bcc04a702950129c218c04a705bf0129c16ec04a705b50129c16c404a704930129c123c04a70a170129c00dc04a7025301f3c16ac07cf0cbb01f3c16bc07cf05f701f3c16cc07cf05b901f3c0f9c0ebb009903aec02ec0ebb063503aec02cc0ebb035d03aec0d8c0d85) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xf184f5803c600fa00f18064803c60f2a00f182e3803c611fe00f1819d803c6060600f182e5803c605e600f1857a803c606d600f1814a803c619aa00f182e2803c609d200f182e6803c610c600f18465803c60b7a00f1837c803c60c5a00f183fe803c6102e00f182bc803c60bbe00f18255803c6045a00f181ae803c6059600f18368803c6058e00f183dd803c602b600f181fb803c602fa00f1807d803c6190600f18343803c6154200f182f5803c601e203e782c980f9e0bda03e7867682a4201f7035b007dc0b8401f706fd007dc03ec0bc502cb85ee80b2e19aa02cb82e580b2e05e602cb818180b2e0f2a02cb82e380b2e11fe02cb819d80b2e058202cb803e80b2e11b202cb84f580b2e0df202cb811680b2e06ba02cb827480b2e0b9a02cb857a80b2e0b7a02cb831680b2e102e02cb82ef80b2e06d602cb83fe80b2e0af202cb806480b2e10c602cb819c80b2e13ae02cb817280b2e057e02cb82bd80b2e0ec202cb82f580b2e02fa02cb864180b2e0bc602cb807880b2e06b60bd68163c2f74058f0cd50163c172c058f02f30163c0c0c058f07950163c171c058f08ff0163c0cec058f02c10163c01f4058f08d90163c27ac058f06f90163c08b4058f035d0163c1714058f036b0163c16f4058f07fd0163c15e4058f04ab0163c13a4058f05cd0163c2bd4058f062d0163c205c058f05df0163c0324058f09b70163c0a54058f08630163c16fc058f05bb0163c16d4058f08cb0163c139c058f) (ReplayFast.packedGroup 0 0x3c617ba00f1846c803c60582))))
def a2 : List (Nat × Nat) := [(62,0x38812d07f83f4182023), (100,0x3880ff07e8304152023), (120,0xd0e1c407f83f4182023), (278,0x7101fe0fd0770304058023), (297,0x8e00f005a02000e8068032011), (304,0x3880ff07e83541820ad), (351,0x38812807803041620a803f00b8058023), (352,0xba21c407f83f4182023), (353,0xba01c408f03fc1be0d4060828405e011)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbf8658802fe067200bf803e802fe166200bf81b5802fe0b9200bf8239802fe08e200bf8237802fe0caa00bf8465802fe107a00bf815f802fe13ce00bf820a802fe082600bf8559802fe0b6600bf80cb802fe037600bf827c802fe02b600bf8489802fe0b7200bf8386802fe0fc605bc8040c2f74010302650040c09a40103033b0040c32c4010303390040c01f401030b310040c0dac01030cd50040c1724010305c70040c1714010308630040c16fc010305bb0040c16d4010305b10040c11cc010304710040c11bc010306550040c232c010304930040c12440103048d0040c268401030081005fc20f4017f0cb7005fc0afc017f09e7005fc1054017f0413005fc16cc017f04a7005fc065c017f01e3005fc13e4017f015b005fc16e4017f070d005fc1804017f09a7005fc19b4017f05bd005fc1324017f00ad005fc1e8c017f08ab005fc06b40489008185ee802061342008181968020604d20081819d8020619620081803e8020616620081866a802060b96008182e480206019200818040802fe06ce00bf8078802fe142e00bf805f8088e157e022385608088e04a60223803f81d2201e30bdd0078c335401e3033b0078c2cc401e3007d0078c32c401e302690078c032401e305c50078c129c01e3022d0078c0cb401e305c90078c124401e302230078c03c404c301e70130c091404c300110130c01241179024582e280916094e0245866a809160b92024582488091615820245856180916009602458001809160b3e024580668208a045b00b90116c02ec045b08230116c1d24045b000305614088e17ba022382e28088e16620223803e8088e19620223819d8088e04d2022380648088e094e0223866a8088e09c6022382728088e09ce022384d18088e09d2022382e78088e0926022382488088e091a02238111808b6164a022d82ea808b609fe022d85b6808b602be022d80de808b60c0a022d826681c9a04470bdd0111c1714044704a70111c0cb4044702690111c0cec04470cb10111c171c0447052f0111c172c044702950111c1e5404470cd50111c1724044704e90111c1734044704730111c11c40447046f0111c1954044704e70111c1394044704930111c138c0447048d0111c13f4044702230116c056c045b05df0116c10ac045b08170116c18b4045b05bd0116c16e4045b05b30116c16bc045b02450116c2c84045b01e50116c214c045b0b8f0116c06d4045b0ac10116c303c1585022382498088e0922022382478088e091a022385dd8088e11860223824382b0a03cf0bdd00f3c171403cf04a700f3c01f403cf036b00f3c335403cf04e900f3c124403cf047500f3c11bc03cf047300f3c11c403cf081500f3c207c03cf057900f3c170403cf03f700f3c020c16d900f185ee803c60b8a00f18598803c600fa00f18658803c6067600f18134803c6019200f18253803c60b8e00f18297803c60b9600f1814a803c60f2a00f1866a803c60b9200f18271803c609ca00f18273803c6134600f18274803c60b9e00f18248803c601e201e782de8079e0b7201e782d98079e0b5e01e781228079e01f601e785928079e0baa01e782128079e16da01e780af8079e03ce022380418088e037a022383648088e1046022380948088e00060ac2807dc171401f70493007dc123c01f7018b007dc2e2c01f700b3007dc00ec157d00f185ee803c60b8a00f18253803c600fa00f181b5803c619aa00f18274803c60b9a00f18316803c60ffa00f1840b803c60af200f182e0803c60bbe00f180c5803c603c600f180ad803c602be09a88064c3354019305cb0064c1724019305c50064c11cc019304710064c11bc019306550064c232c019304930064c123c0193048d0064c2b440193040b0064c1034019307bb0064c078c019304f90064c057c019304ab0064c16bc0193076f0064c16cc019300bb0064c0664019301bd0064c1814019305b90064c18ec019307290064c16f4019304d90064c1334019300c10064c1e8c0193018b0064c1d2c0165008185ee802061342008181968020604d20081819d8020606d60081866a802060b92008182e28020609d2008182488020608ea0081823780206091e008182398020608e20081825380206019200818008802060e92008185dd8020600fe00818040803c6010600f1805d803c6019e00f18411803c6000600f1855f803c6142e00f18023803c6125200f18319803c60dd600f1825a803c6099a00f1840a803c6103e00f180ad815e2019305c50064c129c019309a10064c0cb4019305cb0064c171c019302950064c3354019305c90064c11cc019304710064c11bc019306550064c232c019304930064c123c01930ac10064c2b0c01930a170064c2e64019300030064c00dc019308230064c02cc019300730064c01dc019300cd0064c0d8c01930c1d0064c1e3c01930b030064c1b0c0193069b0064c133c019302e50064c0d3c019307a30064c1fd40f71007d83ca801f619aa007d82e5801f60b8e007d84db801f605e6007d8181801f611fe007d846c801f60676007d803e80326058200c984f58032601e200c982dc803260b6600c98064803ee067200fb864f803ee107a00fb83b7803ee0e9200fb81ad803ee13ba00fb811181a1a01930bdd0064c1714019300c9007dc03c401f705b9007dc16cc01f705af007dc1eec01f704a7007dc236401f702c1007dc27ac01f70795007dc171c01f708ff007dc0cec01f70303007dc172c01f702f3007dc2bd401f709b7007dc0da401f7036b007dc0a5401f70cd5007dc172401f704e9007dc139c01f70493007dc124401f70475007dc123c01f7048d007dc1b4401f707b5007dc0cdc01f70261007dc2c5c01f7022d007dc0d7401f70635007dc025401f70097007dc02f401f702c3007dc292c01f70a2b007dc1a6c01f70003007dc2a2401f70363007dc0ba401f70abf007dc2b0c01f7034b007dc02cc01f709ed007dc006401f7003f007dc011c01f70c83007dc22fc01f70361007dc1d6c01f70607007dc122c0c2d) (ReplayFast.packedGroup 3 0xf18237803c60caa00f18273803c609ca00f18271803c601e2022382ef8088e08560223820d8088e16420223840b8088e15560223859b8088e135a022383e98088e13be0223857d8088e126a0223860e8088e191a09e28078c2f7401e30cd50078c020c01e307490078c277401e3048d0078c124401e307110078c0c6c01e306750078c1dbc01e301490078c0c7c01e305cb0078c13a401e304e50078c056c01e30b6d0078c2d2c01e304270078c170401e3041f0078c16f401e30a390078c174401e30aab0078c2b1c01e309e30078c27bc01e308170078c2bec01e303470078c323401e3034d0078c1f4c01e307ef03d9402fe17ba00bf82e2802fe094e00bf8183802fe06da00bf8132802fe04d2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb310078c335401e304e30078c139401e304e70078c268c01e304e90078c173c01e304910078c020c01e300f10111c2c9404470b6d02ea403c617ba00f1866a803c6067600f18041803c60e9200f184ee803c6092200f18246803c60cea00f180cb803c600e600f182e2803c6094e00f18134803c6063e00f18274803c60b9a00f18239803c608e2) (ReplayFast.packedGroup 1 0x1e30bdd0078c020401e300bf0078c0c1c01e302a50078c0db401e302690078c01f401e3))))
def a3 : List (Nat × Nat) := [(62,0x1c407f83f4182023), (64,0x5d00e204001fe0c105882bc046011), (95,0x1c408083fc1820b105780b0052023), (100,0x1c407e03e01e00a801800b4050023), (120,0x174038812907f83041620af02d00a4046011), (125,0xba01c409b030414207902b80f8070023), (243,0x7101fe0f006081680ac05401800b4052023), (278,0x174026e0c105080f007003001680a4046011)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2382398008e08e2002382378008e0caa002382488008e08ea002382468008e01e2002384118008e00060023855f8008e15860023850b8008e004601e781fb8079e0bbe01e782158079e164201e7827c8079e109201e780948079e115601e785d58207200470bdd0011c1724004700470011c285c0047007d0011c2cc40047036b0011c138c004704e50011c139c004709a30011c13a4004705cf0011c123400470b250011c15e4004705d50011c1094004705d10011c2124004701290011c0404004708170011c25cc00470b090011c163c0047002300f3c051c0e0100f185ee803c6019200f182de803c60b7200f182d9803c60b5e00f182d5803c6065a00f1803e803c6166200f181b5803c60b9200f182e2803c609c600f18272803c609ce00f184d1803c609d200f182e7803c600ea00f18039803c6029200f180dd803c601e201e785928079e0af201e782ea8079e084a01e782e88079e020201e780a58079e03ce0245808c8091615d20245809a8163a03cf081700f3c0cb403cf04e900f3c11d403cf046f00f3c11cc03cf047100f3c207403cf074700f3c04a403cf0ac300f3c000c0f55014b81968052e19aa014b82e58052e0b92014b84298052e19ba014b80628052e11ee0ac28078c2f7401e301bb0078c065c01e300c90078c16f401e305b90078c16cc01e305af0078c16ac01e305c50078c129c01e3007d0078c335401e305c90078c13a401e305cd0078c11cc01e304710078c11bc01e306550078c124c01e3048d0078c03c4029705df00a5c10ac02970b2100a5c088c0297081700a5c13e402970b3700a5c1f4c0297060100a5c121c0297048b0561403c617ba00f180cb803c6029200f18066803c6017200f18039803c600ea00f182e2803c6094e00f18196803c600fa00f181b5803c60b9200f18274803c6092200f18247803c602b600f180788052e084e014b82e08052e15fa014b80808052e0ba2014b855f8052e1586014b840b8052e142e014b85c58052e0ca2014b83e98052e12e6014b825a8163a01e3015b0078c065c01e300cd0078c01d401e305c50078c129c01e30cd50078c172401e305c70078c232c01e304930078c124401e3048f0078c123401e304f90078c19b401e309a70078c265c01e308c30078c02b401e304c90078c03c4029705ed00a5c1f4c029701ad00a5c30e415d100f1866a803c6091e00f18249803c6091a00f182e2803c6094e00f180ad803c609f200f18461803c6032e00f184cb803c6099200f182e3803c60cda00f18058803c6015a00f184d3803c6037600f1803b803c600e600f18196803c60b9200f18274803c609ce00f18272803c608ea00f1857e803c6122600f18080803c6157e00f1830a803c6146600f1848c81cca01930bdd0064c1714019304a70064c01f40193036b0064c1724019304e90064c1734019308cb0064c139c019304e50064c123c019304e30064c12340193062d0064c1ff401930a5f0064c205c019305790064c1704019305df0064c13e40193015b0064c0294019307150064c065c019301bb0064c1c340193091303f14020617ba0081803e8020606d60081866a802060b8a00818431802060b7e008182dd802060b6a008182d88020609d2008182e68020609220081819d8020604d20081813280206017e0081825380206010200c982d5803260bea00c982d7803260b6600c982dc803260b7a00c98316803260ffa00c9840b803260af200c982e0803260bbe00c981fb8032601060b6c805fc2f74017f0269005fc0cec017f0cb1005fc01f4017f0b31005fc218c017f05bf005fc16ec017f05b5005fc16c4017f00c9065b4020617ba00818040802fe060e00bf8152802fe06da00bf8134802fe067600bf818f802fe00fa00bf82e3802fe0a5e00bf83ca802fe19aa00bf82e4802fe09d200bf8272802fe092200bf8246802fe017e00f180788052e097a014b80f38052e029602458041809160292024580dd809160ede0245833a809160e22024583a4809160636024584ee809160446024580ad8091616da024585a580916084e024582e080916083e024582de8091602020245851c809160ba202458555809160b720245862580916102e024584ef8091615f6024581a68091612e6058e8111c11cc044704710111c11bc044706550111c10ac04470b210111c13e41225014b82e28052e094e014b84118052e0296022380018278a03cf0bdd00f3c2cc403cf04e300f3c139403cf04e700f3c268c03cf05a305924052e0b8a014b82538052e1046014b818b8052e091e014b82468052e0f0e014b81a58052e19aa014b82e48052e08e6014b82388052e08de014b832a8052e09ce014b82728052e0926014b82718052e07ee014b82158052e1642014b849a8052e09f2014b84898052e191e014b83048052e064206a08078c2f7401e300810078c02fc01e305c50078c129c01e303070078c0a9401e3036d0078c09a401e3033b0078c0c7c01e30cd50078c171c01e304e90078c173401e304730078c11c401e3046f0078c195401e304e70078c139401e304910078c123c01e304e30078c123401e300f100a5c1e1c0297082300a5c000c029709e300a5c052c03cf03f700f3c177c03cf0b2100f3c24d403cf081700f3c322c03cf062d00f3c079c044706750111c1d24044707bf0111c323413b901e785ee8079e09d201e782e68079e0bbe01e7840b8079e0c5a01e7803e8079e085601e782718079e09ca01e782738079e134601e782f08079e13c601e782e28079e033201e780de8079e166e01e785a98079e03ce022383df8088e025e022386468277202970bdd00a5c0c7c0297007d00a5c2cc40297036b00a5c3354029705c700a5c138c029704e500a5c139c029709a300a5c13a4029705cf00a5c124402970b2500a5c15e4029705d500a5c10940297041900a5c174402970b6d00a5c057c0297010100a5c322c0297081700a5c052c044701bd0111c1e4c044707d30111c1d1c0447093d0111c04a40447041d0111c323413b9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1e785958079e0bc201e782158079e164201e7827c8079e015601e780f38091610920245843c82b0a03cf0bdd00f3c285c03cf04f900f3c13a403cf05cd00f3c177c03cf032d00f3c171403cf047500f3c11bc03cf047300f3c11c403cf00f100f3c046403cf012900f3c207403cf0ac300f3c03ec03cf019d053b402ae157e00ab805582b0201e30bdd0078c13e401e30cd50078c172401e305c50078c13a401e304910078c11d401e3046f0078c11cc01e304710078c285c01e30bab0078c207c01e301ad0078c244c01e3004b0078c07040b3d002385ee8008e0192002382de8008e0b72002382d98008e0b5e002382d58008e0b8a002382538008e065a0023803e8008e0b92002382748008e0b9a) (ReplayFast.packedGroup 2 0x8e17ba002381968008e00fa002385988008e19aa002382e28008e09c6002382728008e09ce002384d18008e08e6002382388008e08de0023832a8008e09d2002382468008e094e002380648008e0b7a002382dc8008e0b66002382d78008e0b56002380118079e014a))))
def a4 : List (Nat × Nat) := [(17,0x7101fe0f0070030414208001700a4046011), (64,0x7101fe0c105882bc046011), (85,0x3b597403880ff06082840f2070030808c03c011), (95,0x7101fe0c105882bc050023), (120,0xe203c010007d03c81c00c205c02a008c04001f), (165,0x5d00e205f02c011c060828410007d03881840aa011), (273,0x2f80fc0780380100079038016c076023)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcf82748033e092600cf823a8033e091a00cf804b8033e033600cf83038033e07ee00cf85908033e166e00cf840f8033e090e00cf82458033e157a00cf864882c8a01730bdd005cc0ccc017304f9005cc1714017304ab005cc02040173036b005cc171c0173052f005cc335401730863005cc16fc017305bb005cc16d4017305b1005cc11cc01730471005cc11bc01730655005cc232c017304e9005cc124c01730491005cc11d40173048f005cc1234017309eb005cc0e64017305ab005cc2c5c017305af005cc16cc017305b9005cc16f40173062d005cc205c017301bb005cc23b401730629005cc288c01730779005cc0e5c017300b90067c24b4019f0b4f0067c23d4019f03570067c175c019f03170067c033c04cb02610132c099404cf07a30133c059c04cf0ce70133c1c4404cf076f0133c0e6c04cf031b0133c0d6c04cf0c0b0133c0adc04cf039d0133c1acc04cf07910133c272404cf06070133c0aac04cf04870133c2a7c17a9016782738059e09ca016782498059e0922016782378059e091e016782388059e091a0167804c8059e0c0a016783ef8059e090e016780b38189a04cb0bdd0132c171404cb05c70132c14bc04cb09eb0132c16ac04cb05af0132c16cc04cb05b90132c16f404cb062d0132c205c04cb00810132c0e6404cb0b170132c06ec04cb08ed0132c1de404cb03970132c0dac04cb00b90132c23d404cb03170132c218c04cb05bf0132c2d3c04cb05d70132c123404cb092d0132c0d5c04cb04e90132c18a404cb03330132c12ac04cb04e70132c139404cb04910132c123c04cb04730132c11c404cb018b0132c099404cf00990133c02ec04cf06670133c1e4404cf07df0133c2e2c04cf016b039a4099617ba026582e3809960a5e026583bc80996072e026584f5809960b56026582d7809960b66026582dc809960b7a0265831680996102e026580408099607320265858b8099606d60265866a809960b8a02658431809960b7e026582dd809960b6a026582d8809960b5a026582748099609260265824880996091e026582468099619ce02658388809960ede026581cd809960636026581ad8099618160265815b80996073a02658359809960f22026584e480996017a026581558099601660265854f80996007608e48067c0e5c019f09eb0067c16ac019f05af0067c16cc019f05b90067c16f4019f062d0067c205c019f036b0067c218c019f05bf0067c16ec019f05b50067c16c4019f04e90067c1244019f048f0067c033c04cb00d10132c339c04cb076f0132c1e4404cb039b0132c302c0bd5026182e480986035a0261866a8098610c6026182df809860b76026182da809860b62026182d68098609220261861c809860b3e026180248330a01730b17005cc16ac017305af005cc16cc017305b9005cc16f4017301bb005cc0ccc017304f9005cc1714017304ab005cc3354017305c9005cc218c017305bf005cc16ec017305b5005cc16c4017304e9005cc139c017304e5005cc124c01730491005cc11d40173046f005cc123c01730473005cc11c40173048d005cc020c01730097005cc02e404c300cd0130c180404c30ce70130c1c4404c306670130c1e4404c307df0130c05a404c3016b0130c1c8c04c307350130c011c04c3048b0130c2e2c04c3059f0130c06b40c2901bb827c806ee0b8a01bb8255806ee19aa01bb82e4806ee119601bb8249806ee092201bb8246806ee07ee01bb80f1806ee02b601bb8066806ee032e01bb80dd809860c020261838680986134e02618264809860f46026180d680986096a079e8040c2f740103007d0040c2cc401030cd50040c1714010304910040c020404c302610132c0cec04cb02670132c09a404cb02650160c02fc058303a10160c0e8c0583039f0160c0e5c058304a70160c0fdc0583008305b64098617ba026180408098619620261803e809861662026182e5809860a72026183ca8098619aa026182e3809860b8a026182738098609ca026182478098609c60261824680986141e0261851b80986119a0261853680986124a026181b680986065a0261831e80986072a026181d0809860746026181cf80986094e026180ad80986048a02618085809860962026184cb80986032e026180e4809860e2a026180bc81e4a048b0a6d0122c27ac048b05ab0122c16bc048b05b30122c16e4048b05bd0122c13e4048b04e30122c139c048b04e50122c2334048b063d0122c28dc048b032d0122c1724048b05c70122c1714048b08630122c16fc048b05bb0122c16d4048b05b10122c16b4048b08cb0122c1244048b02450130c2cdc04c3066d0130c1e8c04c300ad0130c02c404c308ab0130c298c1985024585368091613d6024582d5809160b5e024582d9809160b72024582de8091609f2024582718091609ce0245827280916119a0245831e80916146e024582e3809160a5e024583ca8091619aa024582e48091610c6024582df809160b76024582da809160b62024582d68091611960245824980916091e0245824680916033a024580e4809160c160245848980916176e024583d180916171608e68040c2f7401030cb10040c0ce40103007d0040c2cc40103036b0040c172c010305390040c1e54010305c70040c1714010308630040c16fc010305bb0040c16d4010305b10040c11cc010304710040c11bc010306550040c232c0103048d0040c0204048b0a0f0122c28dc048b08cd0122c2494048b036d0122c008c048b0ad10122c102c048b05f30122c1034048b07bb0122c1024048b05af0122c0404048b05b30122c16e4048b05bd0122c0324048b01e70122c17fc048b0bf90122c2b04048b07a30122c1f64048b018b03254079e09f201e781968079e0b9201e782e28079e119601e782488079e157e01e785618079e142e01e784818079e025201e784558079e12ae07a28064c13e40193032d0064c3354019305cb0064c17240193010b0064c0484019308b90064c1c64019300c50064c051401930ce10064c2dfc1585) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x48f00b3c11cc02cf047100b3c123402cf066700b3c1e4402cf026500b3c1f7c02cf016900b3c05ac02cf008300b3c02ec02cf073500b3c24ac02cf082300b3c2e2c02cf0167040f40996124e026580dd809960f7a026582de809960b5e026582dc816ca02d3049100b4c123c02d3079100b4c171402d304ab00b4c335402d3047300b4c11c402d3046f00b4c195402d304e700b4c139402d3048d00b4c104c02d30b2100b4c1f7c02d3071100b4c19d402d301690132c05ac04cb07230132c1cd404cb01290132c015c04cb084900784033e17ba00cf827c8033e0b8a00cf82558033e19aa00cf84318033e0b7e00cf82dd8033e0b6a00cf82d88033e0b5a00cf82398033e08e200cf82378033e0caa) (ReplayFast.packedGroup 2 0x5ae10c6016b82df805ae0b76016b82da805ae08e6016b8238805ae08de016b832a805ae0922016b855d805ae0822016b81fb805ae01060b6c80b3c2f7402cf04f900b3c171402cf04ab00b3c335402cf04e900b3c139c02cf04e500b3c124402cf047500b3c11bc02cf))))
def a5 : List (Nat × Nat) := [(64,0x1c407f830415e023), (92,0x3880ff06082400fa07901800a4046010), (100,0x17403880c105082000fa07903081540a0024), (103,0x71025e0f007002440fa07902d00c0052023), (179,0xe204b81e00e005602000fc07d03c816807c03001780a4046010), (180,0x1c409704b01e00e005602000fc07d03c81c007c030017808c02000f), (181,0x3c015c0ac03e81e407803801800b8052023), (221,0x6af0e201f40f207101f00c0052023), (243,0x35797403880c105082000fa0790308150046018), (290,0x7101820b004001f40f206802a00e0046010), (304,0x38813a060828412007d02d80f8046010), (306,0x3880ac03e81e40e203e01800bc052023)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc8d02f1403a6035a0c388072c078c01cb04f90072c171401cb04ab0072c0cec01cb0cd50072c172401cb05c70072c218c01cb05bf0072c16ec01cb05b50072c232c01cb04930072c123c01cb048d0072c17dc01cb0ca90072c057c01cb076f0072c02ec01cb01bd0072c181401cb07290072c18ec01cb03210072c06b401cb04cd0072c2c1c01cb07a30072c2e2c07e900cf85ee8033e0b8e00cf858b8033e0a3a00cf852b8033e13be00cf818e8033e160e00cf83af8033e0a320ad6805cc278c0173033b005cc0204017305c7005cc12440173048f005cc16f4017305b9005cc16cc017305af005cc1ed401730ca9005cc2c5c017300b90067c1474019f07910067c295c019f09df0067c1ee4019f031d0067c0b340ebd00b985ee802e613c600b982e3802e60a5e00b9866a802e60b9600b982e4802e608e600b98238802e608de00b9832a802e6092600b98248802e6091a00b9804c802e60c0e00b9842d802e60e9200b98388802e60cea00b98190802e6158600b98591802e6063600b983df802e60d7a00b9810882b1a00e70bdd0039c13e400e705c50039c12ac00e7033b0039c020400e7007d0039c171c00e7052f0039c335400e705cb0039c172400e708630039c16fc00e705bb0039c16d400e705b10039c16b400e704e90039c173400e704730039c11c400e7046f0039c195400e704e70039c139400e704930039c124400e704750039c123c00e704e30039c123400e700b90039c0c7c00e700730067c0254019f00970067c0264019f00bd0067c03a4019f01bf0067c181c019f03f70067c208c019f03210067c0c5c019f00030067c02ac019f05df0067c2aec019f0abd0067c205c019f0b170067c2c1c019f062d0067c2dac019f05bd0067c0064019f0b8b0067c16e4019f05b30067c16bc019f05ab0067c033c01cb036d0072c0a9401cb03070072c088c01cb06bd0072c2c8401cb081f0072c0c8c01cb08530072c2bec01cb00c506574033e17ba00cf82748033e0b9a00cf82ef8033e102e00cf83168033e0b7a00cf82dc8033e0b6600cf82d78033e0b5600cf82728033e09ce00cf82718033e16d600cf82398033e08e200cf82378033e0caa00cf84318033e0b7e00cf82dd8033e0b6a00cf82d88033e0b5a00cf855e8033e0b9600cf82e38033e052a00cf83ca8033e0b9200cf82e28033e091a00cf84d08033e0e7a00cf81968033e158600cf85e18033e164200cf8424825ca01570bdd0055c1714015704ab0055c208c015700030055c0c5c0157048d0055c123c015707150055c0d5c01570b1b0055c0ccc0157036b0055c171c0157052f0055c3354015708630055c16fc015705bb0055c16d4015705b10055c13a4015704910055c0c14015707790055c02ac019f05b30067c16e4019f05d70067c16f4019f062d0067c05ac019f08170067c033c01cb05f50072c339c01cb07110072c1dbc01cb094d0072c178c01cb031b0072c00bc01cb035b0072c0adc01cb0c0b0072c1acc01cb05eb0072c0d7401cb09c90072c0aac01cb0b490072c1b3c01cb033f0072c0cf401c900cf83168033e144600cf84658033e13c600cf80b48033e048605ec8055c288c015705af0055c1a34015705ab0561401ce01720073819d801ce0102007382e3801ce0a5e0073866a801ce0b8a00738067801ce1446007383bc801ce00e600ab82de802ae0b7200ab82d9802ae0b5e00ab83da802ae0b5600ab83de802ae162e00ab828e802ae158200ab855f802ae0e9200ab8041824da00e70a230039c0cb400e705c70039c14bc00e707790039c0d7c00e704f90039c335400e705c90039c171400e708630039c16fc00e705bb0039c16d400e705b10039c16b400e708cb0039c139c00e704e50039c124400e704e30039c1ff400e701670039c05ac00e7051d0039c06ec00e70a5f0039c1d8c00e700ab0039c17d400e700730097c27a4025f07490097c22ac025f012f011fc0664047f0b3703d1401ce0b8e007382e2801ce126e00738001801ce022600738039808fe032e096a80ddc288c0377047300ddc11c40377046f00ddc1954037708d700ddc090c0377023f00ddc0fcc037709e500ddc004419c5016b80b3805ae0c5a016b82e3805ae0a5e016b83bc805ae1446016b82e2805ae0956016b8040805ae19aa016b8431805ae0b7e016b82dd805ae0b6a016b8465805ae0bee016b8208805ae0b56016b8116805ae01f6016b80b5806ee0bda01bb846b806ee048601bb81fa806ee07d201bb800182faa02d7016700b5c1ff402d70a2300b5c0cb402d7035f00b5c13e402d70cd500b5c172402d705c500b5c232c02d7048d00b5c1d8c02d700ab00b5c05a402d7087900b5c00dc02d70a6303d1405a60ec6016983fe805a6144601698196805a606be016980f3805a6025e0ac280b3c1ff402cf0a2300b3c0d7c02cf008100b3c218c02cf05bf00b3c16ec02cf05b500b3c139c02cf04e500b3c138c02cf0a1700b3c2c5c02cf05f700b3c0fd402cf05ab00b3c08e402cf00ab052f4033e17ba00cf805c8033e063e00cf81998033e09f200cf82e28033e095600cf819d8033e010200cf82e38033e09d200cf82e68033e091e00cf82468033e0da200cf80678059e0c5a0167840b8059e0bbe016780f18059e02b6016780dd8059e015a095a8067c0cdc019f033b0067c16f4019f05b90067c16cc019f083d0067c2c5c019f05c50067c1244019f048f0067c1474019f06670067c1e44019f031d0067c2f74019f0cd50067c171c019f04930067c1234019f05bd0067c1ee4019f05b90067c16cc019f05af0067c16ac019f09df0067c24cc019f02cd0067c2774019f075f0067c278c019f00030067c120c019f06010411402e60b8a00b98255802e6067600b98040802e600fa00b981b5802e619aa00b982e5802e60b9200b98248802e6017200cf813c8033e119200cf81368033e06da00cf81838033e02d600cf858b8033e04ca00cf80678059e0446016780de8059e037e016780b48199a019f0b170067c033c02cd) (ReplayFast.packedGroup 3 0xcf82ef8033e158600cf80f18033e131200cf84cb8033e0c7600cf852f8033e02ea00cf857d81c6201730bdd005cc278c01730073005cc13e4017305c5005cc12ac0173033b005cc020401730cd5005cc1724017305c7005cc218c017305bf005cc13a4017305cd005cc232c01730493005cc12440173048f005cc1234017300b90067c18b4019f08170067c177c019f01e30067c0394019f0b170067c033c025f00990097c02f4025f00d10097c066c025f01bf0097c181c025f085b0097c0c84025f0ca90097c2c1c025f05af0097c277c025f05b30097c2e2c025f05b90097c03a4025f07a30097c122c025f04c90097c1334025f0ac30097c2774025f090d0097c18ec025f05d70097c0574025f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1f10072c07bc01cb085b0072c1d2401cb07110072c2a1c01cb0ac30072c2c8c01cb031b03ff4033e17ba00cf866a8033e09f200cf82e28033e095600cf82498033e091a00cf83038033e037e00cf80cd8033e029a00cf82748033e0b9a00cf84658033e09ce00cf82728033e09c600cf83168033e0f4600cf840b8033e091600cf82648033e099a) (ReplayFast.packedGroup 1 0x72c278c01cb033b0072c335401cb05cb0072c172401cb04730072c11c401cb046f0072c195401cb04910072c123401cb07bb0072c32a401cb))))
def a6 : List (Nat × Nat) := [(57,0xe203fc1820b103e81e4052023), (85,0x1c40a704b02500ff07883040fa07901800a4046011), (92,0x2e807101fe0f006082c411007d03c808c030011), (103,0x1abcba01c409783fc1e00c104f02400fa07902d0158046018), (114,0x17e0ba01c409603c01820b104a02240fa02f014008c030011), (116,0x4e80fa05b01f00ec05401f)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x33b003bc0db400ef00c1003bc01dc011f09dd0047c3244011f09eb0047c0064011f08e10047c17dc011d00c185908030611360ab6803bc2f7400ef05c9003bc011c00ef05cb003bc171c00ef0295003bc1e5400ef052f003bc14e400ef02a7003bc0db400ef0a37003bc0cec00ef062b003bc285c00ef05c5003bc12ac00ef0473003bc11c400ef046f003bc195400ef04e7003bc139400ef04e3003bc268c00ef007d003bc020400ef04e9003bc124400ef0475003bc335400ef0057003bc030400ef05c1003bc237400ef08e1003bc174400ef0019003bc205c00ef09eb003bc09cc00ef026d003bc2b4400ef09e7003bc0fdc00ef015b003bc01d400ef00770068c020c01a300cd0068c052401a30c870068c194401a300cf0068c1dbc01a3059f0068c25cc01a3081d0068c05bc01a304d902c74030600ae00c182e5803060b8e00c1814a803060f2a00c18297803060a7200c181538030606da00c1851b80306142e00c182e280306095600c1804080306119600c1824880306091a00c182e480306025200c1827c80306109200c1803980306115600c185d5803060f4600c182de803060b7200c182d9803060b5e00c183da803060f7600c1800c80306185209ea805cc0b340ebd009985ee8026613be009982e5802660b8e0099814a80266043a00998617802661006009984d28026615ae009982c08026614aa0099810a80266185a0a86804bc303c012f019106064023e17ba008f84318023e0b7e008f82dd8023e0b6a008f82398023e08e2008f82378023e0caa008f80408023e146e008f819d8023e0b96008f82e38023e052a008f829c8023e0a5e008f83ca8023e0c56008f866a8023e0b8a008f84f18023e1922008f856c8023e13d6008f857d8023e13be008f850b8023e011e009782558025e017a009780398025e01720097828e8025e1952009783dd8025e0f6a0097855d8025e02be009780fa8025e0b66009783b78025e0bae009780cc8025e0222090c8047c2f74011f0a170047c0204011f04e90047c2cc4011f036b0047c172c011f05c70047c0a54011f07950047c14bc011f05390047c0a9c011f036d0047c28dc011f033b0047c18ac011f0cd50047c15e4011f04290047c105c011f05d10047c0064011f051d0047c205c011f00950047c023c012f01bf004bc025c01330bd1004cc214c12e5009785ee8025e0b92009780d68025e0b96009780608025e018a009782e38025e052a009783ca8025e0a5e0097829c8025e054e009781b68025e0c56009782748025e08ea009782378025e08e6009782388025e0b560097866a8025e0b8a0097804a8025e029a009780df8025e012e009984ee8026619220099856c8026613d60099857d8026613be0099808080266147a009983d28026616620099840e802660fb6009983c9802660832009980ae80266191a041c804bc2f74012f0099004bc025c01a30a370068c0cec01a305cb0068c171c01a302950068c14e401a3052f0068c1e5401a3062b0068c0a9c01a3048f0068c123401a305ab0068c172401a305c50068c034401cb09df0072c083401cb00e50097c2cc4025f00810097c2d6c025f04170097c216c025f0ca90097c129c025f08230097c1e1c025f04190097c0c5c025f0c8f03574039617ba00e581b4803960da600e5851e8039610f600e5802d827aa01a30bdd0068c034401cb00950072c024c01cb0cd50072c172401cb05c50072c2aa401cb05a70072c13a401cb04e70072c139401cb04910072c138c01cb0a170072c03a401cb00470072c167c01cb01a90072c15e401cb05d10072c0394025f07d10097c1944025f00cf04f040396060e00e5846a810b2019f005703d2402f6010200bd82e3802f60a5e00bd82e5802f60a7200bd83ca802f610c600bd82df802f60b7600bd82da802f60b6200bd805e8033e144600cf84928033e0ef200cf813a8033e158600cf855f8033e00e600cf82028033e11f207ae805ec2f74017b0cd5005ec1714017b04ab005ec124c017b048d005ec13e4017b0607005ec0c84017b0099005ec0204017b0863005ec16fc017b05bb005ec16d4017b04e9005ec1734017b0473005ec11c4017b046f005ec1954017b00cf005ec177c017b0abb005ec205c017b0b17005ec18b4017b05bd005ec16e4017b05b3005ec16bc017b00bd0072c28dc01cb00730072c0394017100bd866a802f60b8a00bd8255802f6092600bd8246802f609f200bd8303802f601a200bd805e804be0b92012f8274804be0922012f823a804be08de012f8239804be08e2012f8561804be157e012f807d804be0916012f807482072019f0cd50067c1714019f04ab0067c124c019f048d0067c13e4019f06070067c278c019f031f0067c06fc019f019b0067c02f4019f00970067c024c019f00810067c01f4019f05c70067c14bc019f05c90067c232c019f04e90067c1244019f04750067c11bc019f048f0067c11c4019f01e30067c04bc019f032d0067c090c019f02350067c2b0c019f0abf0067c252c019f048b0067c285c019f0b8b0067c1834019f07d30067c033c02cf05ed00b3c16f402cf010100b3c246c02cf05b900b3c16cc02cf093100b3c1ed402cf03f700b3c1c841955012f80f1804be19aa012f82e2804be0956012f8249804be091a012f827c804be0c0e012f818f804be037e012f80cd804be0132012f82e4804be1196012f8273804be09ca012f8271804be146e012f84c4804be0676012f8039804be025e016783a48059e0916016783a28059e1952016782d78059e0b66016782dc8059e0b7a0167852f8059e166e07a28097c2f74025f01e30097c3354025f05c50097c12ac025f04930097c1234025f04f90097c181c025f09e30097c06fc025f019b0097c0344025f00bd0097c1724025f04e90097c1244025f046f0097c123c025f09dd0097c2b64025f09df0097c285c025f0b8b0097c03a4025f00cf0097c2504025f05bd0097c1324025f04cd0097c2434025f063b0097c1ecc025f015d0097c32340f7d) (ReplayFast.packedGroup 3 0xc2b0047c0c94011f032d0047c1714011f04ab0047c11cc011f04710047c11bc011f06550047c1234011f08e10047c1ed4011f01e50047c2124011f05b30047c079c011f05bd02dc401de064a007782e2801de095600778239801de08e200778237801de0caa0077803e801de010200778246801de00ee008f81968023e0486008f85618023e0482008f84f58023e0032008f84708023e0f6a008f855b8023e03ca008f84248023e0b66008f80f38023e0b7a05b8803bc0c9400ef0863003bc16fc00ef05bb003bc16d400ef0473003bc11c400ef046f003bc195400ef007d003bc020400ef05c7003bc14bc00ef05cb003bc0a5400ef0539003bc1e5400ef0a37003bc0a9c00ef062b003bc262400ef))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xbd82e4802f6025200bd827c802f6109200bd805e80346115600d185d58034614ca00d1837a80346102a00d180788034606760b0e8047c0cac011f03510047c0ca4011f) (ReplayFast.packedGroup 0 0xbd850b802f60b8a00bd8255802f6092200bd8247802f6091a00bd82e5802f60a72))))
def a7 : List (Nat × Nat) := [(59,0x5d00e203fc18209903c808c03e00f), (71,0x2e807101f80c105702840f2061017008c03e01d), (75,0x1c403e81e40e406a03301900c2024010007c032011), (76,0x17403880ff060828013a01e), (92,0x3fc19e0c105b827c13208e), (94,0x2e807101fe0c104001f40f2061017808c04001f00e806002200e), (96,0x5550e203c01c00ae040018006001f), (103,0x8f01840ae03e01b807c03a01a)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1bd84c181eea0377034900ddc0454037706a302e9406a60a7a068e80ccc2a64033309b100ccc2b74033301f703344065e0ffe0197810f8065e0a46029080bec2f7402fb0a95034e405d60c5a01758408805d60b8601758597805d616ea080880b7c2f7402df053500b7c0b5402df077b00b7c0b9c138900dd813b8037605a606a4806dc036c01bb00dd0501405ae0612016b8171805ae17ba016b815a805ae04d6016b8372805ae0d4a016b816a8276a02d30271062d4015e06a20057852c8015e07e20057802b8100202cf07c700b3c16c402cf05ad00b3c286c02cf08e300b3c0174070d016582e2805960956016582e48059612c6016583a880596031607ec80b1c14540c41015f82e28057e0956015f80888057e06da015f85b28057e13e2015f80ac8057e121a015f807e8057e034a015f80d18057e0b0e015f82c18057e065a015f819d828da029b071b00a6c07140c7500f3807980536024a014d8434805360e3a014d80e2818ea02930bdd00a4c145c0293053300a4c141c0293050b00a4c1a84029306dd00a4c221c02930a5b00a4c154c029305450544404be0a92012f82a682cfa01e30bdd0078c172c01e305390078c27e401e305c90078c171c01e3062f0078c296c01e3028f0078c2a2401e302eb0363400760b8e001d82998007603e2001d8514800760d42001d82b2800760f360752800cc172c003305c7000cc0b3416e1001782e58005e0b8e0017818e8005e00320017800e8005e002e00f184ef803c60bd600f18326803c6059a0b72803fc2c8400ff0269055b401d600fe0075824c801d6111e0075803a803c6106200f1832a803c60e1e00f18007803c609d60b968001c12fc000704c10001c13140fa5000182e2800060b920001806980006094e000180e68000603260001803a800060b8e000180c380006116a0001858d8000601ae0001861280006174e000181fb8000602b6000183b680006111600018387800060d760001830d8000609fa000180008000e000600f1833b803c6098206ec806bc2f7401af05c5006bc061c01af0a2f006bc17b401af062d006bc16f401af05b9006bc16cc01af05af006bc2cd401af0463006bc073401af01b7006bc035c01e3007f0078c172401e300d30078c335401e307d10078c306c01e308a90078c22b401e305e10078c059401e304f10078c1e3401e305c10078c1ed401e300f10097c0cec025f01010097c32c4025f083d0097c1eec025f049503894040617be07b68078c16cc01e305c90078c171401e300d30078c073401e308a90078c059401e307b50078c13c401e308ad0078c16bc01e305ab0078c01fc01e30cd50078c326c01e300d90078c1eec01e307bd0078c125401e30a130078c1c4c01e309eb0078c2cb401e30a6d03db4039602a600e580ab81f4201b305cb006cc095401b30a0b006cc14ec01b305c5006cc172401b300d3006cc171c01b30359006cc22a401b30cd1006cc0d7401b3024f035a4024e17ba0093858c8024e08ce05d08017c16bc005f05ab0017c023c005f09eb0017c171c005f052f0017c0cdc005f05c50017c231c005f02390017c1cfc005f02430017c1b7c005f0ca90017c277c005f09e30017c211c17690029866a800a60b8a00298014800be005e009383338024e012606ea8066c0b840d8900bd82e2802f6030e00bd82e4802f601a600bd8255802f6119600bd8274802f609ce00bd8248802f608ea00bd8247802f609c600bd8246802f6093600bd82e5802f6128e00bd81fb802f603c200bd80ad802f600ea00bd806c802f602fa00bd8066802f6032e00bd8445802f60cda00bd835d802f6118200bd8452802f609fa00bd8268802f6017600bd83e9802f60f4600bd8309802f60b7a00bd82dc802f60b6600bd83db802f60b5e00bd841e802f60b5600bd851b802f6119a00bd8196802f60bda00bd85b1802f602c600bd839b802f6157e00bd809382fb2017705c5005dc1724017700d3005dc3354017701b3005dc01240b3d005b80f08016e0b92005b82e28016e00b600bb851d802ee16f200bb8080802ee105600bb83f181c7a01070bdd0041c1714010704ab0041c3354010707490041c020c01770823005dc000c017709e3005dc13a4017705cd005dc0fdc017705df005dc02ec017b007f005ec0044017b05c9005ec034c017b04e7005ec1394017b0491005ec11d4017b046f005ec11cc017b0471005ec138c017b032d005ec03ec017b0abf005ec090c017b0959005ec24a4017b07d1005ec06cc017b0123040f4025608e6009582388025608de0095832a8025609ce009582728025609c6009584d180256092200958247802561596009582078025611de009580ad82eea011f020b0536401de06560077803e801de0102007781a8801de012a00778194801de011e0077803b830aa012b0bdd004ac0cb4012b0a17004ac0cac012b0473004ac11c4012b046f004ac1954012b04e9004ac139c012b04e5004ac1244012b048f004ac138c012b048d004ac171c012b052f004ac1724012b05c5004ac2b0c012b09dd004ac2b6c012b0113004ac08f4012b09eb004ac025c012b05c1004ac2384012b05d1004ac0064012b0817004ac0344012b0973004ac2f0c012b00bd004ac025401cb07d5037a4034619aa00d1827e821e2017b0019005ec0cb4017b0a17005ec0cac017b0491005ec123c017b05c9005ec1714017b0955005ec2f0c017b0095005ec051c017b06f5005ec00cc0e3d008f81a88023e065a008f81958023e00fa008f80408023e0652008f86158023e064a008f81208023e13d6008f8047802f601a200bd80f2802f201a30bdd0068c23e401a305c90068c011c01a30a170068c11cc01a304710068c11bc01a306550068c139c01a304e50068c138c01a309a30068c01f401a304e90068c124401a304750068c123c01a305c70068c14bc01a305c50068c170401a309e70068c174401a307790068c237401a300a10068c299401a30cad0068c024c01a300950068c00fc01a306510068c1f841039) (ReplayFast.packedGroup 3 0x79500a0c0dc4028306ab00a0c2bb40283029700a0c0a740283029b00a0c0a64028308cf00a0c311c02830263050e4017604f2005d8189801760ee6005d84cd801760a7e005d82a5801760a8e0b4c8027c0d44009f036d0027c07b4009f05d30027c14dc009f05a10027c27dc0d7d0045807f80116110a0045838c8011609ae0045826a81fb2001f0ac1065c40016000a000f80a18003e0282000f836a8003e101a000f8007828d2002300ff0008c00140023005d0008c12e4002304830008c0044008b0c4d0022c013c008b004500f3c1b9c03cf074100f3c194c03cf034d00f3c12cc133d01e5813c80796057a064680dfc0454037f01bb00dfc0c440ba501bd818b806f6000a01bd8003806f613d6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x36700c1c060c030b018500d3c1714034f07ed00d3c0dbc034f037100d3c06bc034f01a700f3c06cc03cf02af00f3c0ab403cf054b00f3c154403cf086b00f3c170403cf06db05934050617ba0141813c805060f2a014181b88050613aa0141835380506028201e781508079e054601e7814f82f9a02830bdd00a0c275402830a8d00a0c09e40283) (ReplayFast.packedGroup 0 0x307066100c1c1fdc0307034500c1c1c0c0307070500c1c228c0307))))
def a8 : List (Nat × Nat) := [(0,0x38811d078038010007f03c81980c0030014809002200a), (1,0xdd8013), (2,0x15502c2058028012406002f0168080032011), (7,0xba01c4066030403c01c), (8,0xed60ec06081840920300168074032011), (11,0x1ac0d0e5d02aa07101fe0a0017804401e006), (12,0x3880ff067828013e084), (14,0xe203f01f00f506082a414c0a40500264128085), (20,0x1c402880f806002f01500a404001d00d0050022009), (23,0x18d038812808c03841820be0568284080030), (34,0xd6216004001840b0054024808002e011), (39,0xed60e506a032018a0c104c02040c2041), (43,0x33818009e04e018409c021), (45,0x70235787102f016008e01fc0f2071030807402200c), (46,0x7883841a00cc0640314182091), (58,0xaa811d03280ec07003001680a4022006), (59,0x5d00e203fc1820a103c818404601f), (63,0x15541c00c105881c00c002e), (65,0x5d00e203c01820a103f81e406002d014808c03a011), (71,0xe20304142091), (73,0x3a087101fc0fc07001f00c0020), (74,0x3f81e00ac05401f80f2038018008c03a011), (93,0x38813a03f816c05401d), (94,0x38807f03c81c406002c014808c03a011), (102,0x3f41f40f406e03341780ad), (104,0x7100f206102a809003e019), (107,0x71023a0f007002000fe07903801980c8060), (108,0x38817e07e82c015e0ad04001fc0ec06b), (109,0x3ab1c0caa812e062813c09204501f00bc05a029), (110,0x4001f20f10770340152091), (114,0x1d001c007903501a40c0029), (120,0x7101fe0ee06f03501820a004e826412808c), (121,0x1ac410007d03a01980c205e02c013409203c), (128,0xcb81c40a00300100030), (151,0x3880f506a830413a099), (160,0x8003c41c80d006603201820af0540244108041), (164,0x2f016e0a50500274132085), (166,0x10007d03a01b00c205e02e0160078020), (175,0xd621c408083040fa07903601840bc049), (177,0xea06d033819608d), (178,0x358871010007d03c81d00c205e02c01500a0020), (179,0x3001380980480184080021), (180,0x3c41c20cf056826412208e), (181,0x1fa0f9078833c15e091), (183,0x3f41f20f107683a01c80b7), (186,0x1abc2500fe07c01f80d406401800bc052024), (190,0x4001fe0fa077035019e0be), (193,0x1ac42fc10006a82000fe07903881b80bc03e), (203,0xbe05e02ec1540a004e823011603a), (204,0x34019e0c806283041600a8048823010c084), (212,0x1d80c105802b414808c), (221,0x3b584001e80e805c0164092019), (222,0x2fc17401d00c10520124032009), (223,0x76b07a03a01c20c105c0164092019), (242,0x1e20ec0740384182091)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5bd010dc2c3c04370779010dc18b4043707f7010dc2fdc043705ed010dc212c17fd021185ee80846146e02118196808460b960211829c808460f2a021182e3808460a5e02118321808460552021184668084605d202118173808460da6021185708084617ee021184258084617fe045680fbc171c03ef052f00fbc190c03ef066f00fbc15bc03ef056d0143407be0b9601ef829c807be0f2a01ef82e3807be0a5e01ef8321807be055201ef851b807be14da01ef8337807be066601ef828d807be03de01f78108807de131a01f78105807de042a01f780f8807de0ed201f7810d807da042b020b010ac146c042b0b01010ac172c042b0539010ac1e54042b05c7010ac14bc042b0643010ac0aa4042b0a6d010ac2334042b066f010ac1714042b055d010ac158c042b065b010ac3194042b0995010ac1ddc042b0281010ac09fc042b0c6f010ac1414042b0b33010ac32d4042b0755010ac2ddc042b07e9010ac271c042b06b9010ac1b4c042b02ff063b4082e17ba020b85718082e0aba020b86328082a04230bdd0108c146c042305c70108c14bc042305cb0108c14e40423066f0108c0844042b068f010ac2b8c042b080f010ac31c4042b0565010ac095c042b07770543408460b960211829c808460f2a021182e3808460a5e02118321808460552021181998084603de0211828d8084616020211851b80846119a02118337808460b92021182b380846041a021182b0808460f9e021181258084612a202118624808460ed2021182b5808460f4202118369808460ea60211814380846051a02118363808460a820211810c80846046209f28106c2f74041b05670106c146c041b0b010106c172c041b05390106c1e54041b05c70106c14bc041b06430106c0aa4041b0a370106c29b4041b08cd0106c19bc041b05c50106c2744041b09c50106c15d4041b05730106c25f4041b02930106c0884041b05130106c195c041b05030106c1a5c041b0b290106c0a04041b02ef0106c1b4c041b06930106c3324041b0c2703ac4082e17ba020b828d8082e0b96020b829c8082e0f2a020b82e38082e0a5e020b83218082e0552020b851b8082e0b92020b842f8082e15c6020b84078082e0a12020b81128082e0516020b812b8082e1666020b85bb8082e0eaa020b865f8082e150e020b81098082e0d72020b82a08082e15ce020b83bb8082e0602020b81688283203ef07bb00fbc146c03ef07cf00fbc2fcc0ed101f185ee807c6146e01f18536807c60b9601f1829c807c60c8601f18337807c613a201f184e2807c60aea01f182b9807c612fa01f18149807c60a1201f18112807c60a26065680f7c2f7403df0a3700f7c190c03df07bb00f7c328c03df051b00f7c171c03df053100f7c172c03df053b00f7c19bc03df01ed00f7c157403df07cf00f7c092c03df0c4900f7c1da403df0ae300f7c0a1c03df02fb00f7c086403df0bf304c6407b617ba01ed851b807b60a3601ed82e3807b60a6201ed82e5807b60a7601ed8337807b60b9201ed8440807b613da01ed8571807b6101e01ed82bd807b618e201ed8632807b6051a01ed84c6807b60d8a01ed82a7807b6044e075480f3c029403cf00a10669406c6067601b1851b806c6065a01b182e3806c60a5e01b183ea806c60b9601b1829c806c60fee01b180c6806c617420a2e80c6c2f74031b01cf00c6c1724031b05c500c6c034c031b07d700c6c1734031b018700c6c12ac031b019500c6c1d3410e5016d82e5805b60a72016d8321805b60b8e016d8297805b60f2a016d82bf805b6159e016d83ba82c8200ab089d002ac051c00ab058f002ac00c417610015809f800560b9200158023800560676001585368005613d60015851b80056065a001582e3800560a5e001583ea800560b8a001580698005619aa001580b680056002a005580c68015614fe005580158015600620055844e8015600aa01b180ca806c60dd601b182518247a031b05c500c6c04fc031b016d00c6c0054031b018700c6c046c031b012300c6c1724031b004700c6c0cec031b0a6d00c6c27ac031b0a3700c6c0cb4031b05c700c6c14bc031b07d500c6c034c031b014700c6c076c031b01a300c6c2f0c031b09b500c6c033c031b0b9b00c6c1f5c031b0a4f00c6c2e94031b06bb00c6c0084031b061500c6c06c4031b04ef00c6c05c40e61016d819d805b614da016d84f5805b6146e016d8196805b60b8e016d8297805b60faa016d82e4805b60b8a016d838d805b6028a016d80a3805b61252016d801282f0a002b0bdd000ac172c002b0539000ac190c002b0795000ac171c002b052f000ac0cec002b02a9000ac28dc002b032d000ac2824002b013f000ac1724002b0047000ac29b4002b09eb000ac212c002b07d5000ac1714002b00d3000ac3354002b034d000ac048c002b0127000ac046c002b001500b6c29fc02db088500b6c00d402db002b00b6c03bc02db003100b6c227402db005500b6c073c02db06eb00b6c1f5c02db049d00b6c05b4031b018d00f3c1f4c03cf0c1900f3c0c34035d016d85ee805b60b8e016d8297805b60faa016d82e4805b60b8a016d8069805b6039e016d83eb805b60b96016d829c805b60c86016d83ca805b60676016d8154805b6146e016d8196805b61412016d83fb805b61096016d824d805b60b0a016d8382805b606ce016d80d8805b602da01e783d18079e0fa601e783df8079e183201e78339806ba02db00b700b6c00fc02db078100b6c18dc02db00b300b6c11e402db06cd00b6c022402db016d0398406be17ba01af8408806be183201af82e7806be061e05d4800ac2f74002b011b000ac048c002b013f000ac1724002b0047000ac0cec002b0a6d000ac27ac002b0a37000ac0cb4002b05c7000ac14bc002b07d5000ac1714002b00d3000ac0514002b0147000ac076c002b0c11000ac2f0c002b09b5000ac2df4002b00cf000ac1f5c002b001500d7c1744103901a7838d8069e0c8a01a780a28069e0946077e80c2c12dc030b04f900c2c215c0e51) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x939011cc115404730abb011cc16cc0473030b011cc0b84047305b9011cc116c04730453011cc16f4047300f9011cc089c04730ac1011cc19ec15850227807c8089e065a02278093830f204470bdd0111c28dc0447032d0111c172c044705390111c1e54044705c70111c14bc044706430111c0aa4044708cd0111c0c3404470ae10111c1de404470bf70111c212c04470bff022b4087e17ba021f82e58087e0b8e021f81278087e13ae021d812a81ad204370561010dc0cec04370a37010dc0cb404370a6d010dc2334043705c7010dc14bc043705cb010dc14e404370643010dc19bc04370211010dc0a1c0437024f010dc094404370b11010dc2a1c043705b3010dc095c043705b9010dc1e840437) (ReplayFast.packedGroup 2 0x11cc2f740473033b011cc233404730a37011cc0cb4047305cb011cc14e404730795011cc171c0473052f011cc190c047302a9011cc088c04730a3d011cc21bc047305bf011cc16ec047305b5011cc28bc04730a6d011cc27ac047307d5011cc171404730b11011cc11740473))))
def a9 : List (Nat × Nat) := [(10,0xba01c406082780fe06102c00c403e01d), (42,0x4001840bc05c01f00ec06202000f807402200e), (182,0x15543880c105801f00e0060), (194,0xeac7030be02000fa07a03c81c40cc041), (198,0x381871023e08003f81e40e205e), (211,0x4001e40ec06102f01700b003b01c008003e01d), (215,0x76a37684041f80c103e01e00e4070), (216,0x381871023e0c103f81e40bc031), (243,0xc681c403880c4058011), (246,0x7101fa0e606082c015a0a9), (247,0xbf01c406082c015a0a9), (248,0x1c407683981c80c105802b4148095), (251,0x1c4074839c182096), (261,0x7101d80c105802b4152095), (262,0x1c407e03d41da0e606082c015a0a9), (264,0xe203f01ee0e706082c015a02e), (266,0xe203f01ca0c105802b4152095), (269,0xe203f01ce0e406082b41500a404b021006202e), (270,0x3b817c0bb05802bc15a0a6), (271,0xe203fc1ce0e405f02c015e0ad), (273,0x3880f106082c015a02e), (275,0x7023579740aa81c4060828410007f030813403a011), (284,0x17403880fe076830415c0ad05401c006202e)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x22982a7808a61882022983aa808a6064a0abe8110c2f74044305cb0110c14e40443033b0110c1e54044305c70110c14bc044306430110c0aa404430a370110c0cb404430a6d0110c27ac044300a50110c026c044302230110c00240443022f0110c08e404430b110110c16cc044305b90110c16f404430c170110c28240443086f0110c16fc044305bb0110c16d404430abb0110c2334044304550110c28bc044305c50110c129c044307d50110c19bc044305c90110c217c0443031b0110c08840453025f0114c09640453028d0114c14b4045309c50114c0c84045305090114c089404530c7b0114c08a4048708ff0121c1b14048709390121c0d340487054f0121c3104048707550121c0c94157d022985ee808a60b960229829c808a60676022983ca808a60b8e02298297808a60c8602298154808a6146e02298196808a6014a0229804d808a604460229860b808a61412022981b2808a6119a0229822a808a6145e022983ea808a614da022982e4808a60b8a0229822e808a618ce0229827c808a61132022983a0808a600a209608110c2f740443033b0110c08bc0443085f0110c0c6c044305cb0110c14e4044307950110c171c0443052f0110c190c044302a90110c28dc0443032d0110c088c04430a6d0110c08e404430b110110c16cc044305b90110c16f404430c170110c28240443086f0110c16fc044305bb0110c16d404430abb0110c2334044304550110c28bc044307d50110c1714044305c90110c126c04430cd50110c19bc04430a470110c0cbc044305210110c2714044302290110c117404430b190110c13e4044302f70110c0a4c044303270110c088404870c7b0121c04a4048709910121c064c048701b70121c17ec04870b370121c1d140487048b03d1408a606360229819d808a614da02298588808a60b66022982dc808a60b7a022984f5808a6146e02298196808a60b8e02298297808a60faa022982e5808a60a7202298321808a60f2a02298337808a611fe0229817a808a6127202298362808a60526022981a6808a60452024381938090e18f6024386208090e13220243855f8090e00a2024380c98257a04730bdd011cc088c04730a37011cc172c04730539011cc190c04730795011cc19bc047305c7011cc095404730b57011cc2f9404730527011cc14840473051f011cc081c047308ff011cc32f404730243011cc2714047302f5011cc08e4049b06c50126c0a4c049b02290126c156c0ead024382e38090e0a5e024383218090e0cde024381278090e0d6a0243835b8090e0ae2024382888090e050e0243828782a1a040f0bdd0103c172c040f02550103c088c040f05c70103c14bc040f06430103c19bc040f02070121c27140487024f0121c0844048706b70121c0a1c048705110121c143c150d020785ee8081e0b960207812a8081e0a72020783ca8081e0b8e020782978081e0c86020781548081e146e020784668081e0cde0207811c8081e150e020781268081e0d6a0207835b8081e0aee020784eb8081e040e024382868090e0a1e024381498090e0da6024381438090e0442024381768090e0d620b76811cc190c04730511011cc144c04730971011cc15dc14a1022f85ee808be0676022f8111808be14da022f84f5808be146e022f8196808be0b96022f829c808be0f2a022f82e3808be0a5e022f8321808be0552022f83ea808be119a022f866a808be0cde022f82e2808be045e023982ae808e60ad20239816f808e605ba0239811c8090e0a5a0243857f8090e04aa024381908090e0636024382848090e044a0243832b8090e13ba024382888090e0a260243835b8090e0dc6024385288090e04fe0243817e8090e0c3e0243851e8090e140e024382328090e08d20243822f8090e13be0243809f8090e01f2080a8117c2f74045f033b0117c088c045f0a370117c29b4045f05c70117c14bc045f05cb0117c14e4045f06430117c19bc045f022f0121c27b4048709d10121c271404870c130121c15d4048705730121c0a4c048702390121c1974048709710121c19ac0487024d0121c08ac0487059d0121c2a1c04870b810121c21fc13c5023985ee808e613a2023984f6808e606b60239819d808e6044602398437808e60b7e023982dd808e60b6a02398517808e614da023984f5808e60b8e02398297808e60faa0239851b808e6119a0239866a808e616220239822e808e608aa0239855d808e60472024382298090e0b66024385988090e024a024382dc8090e08b6024382de8090e09f2024381208090e0c760243855f8090e001e024380db82cf2045f0bdd0117c0d6c045f033b0117c088c045f086f0117c16fc045f05bb0117c16d4045f0a2f0117c29b4045f09eb0117c28dc045f032d0117c172c045f05390117c1e54045f05c70117c14bc045f06430117c0aa4045f07d50117c2334045f05c50117c1724045f049b0117c3354045f022f0121c2cc4048703030121c087c0487045b0121c2c440487045d0121c115404870abb0121c13e4048705b30121c16e4048705bd0121c090404870abf0121c2b04048704830121c044c04870a410121c04a40c750241811e8090609f202418196809060b920241850b80906047e024180db80906036a024180e48090614a6024184af82b0a047f0a17011fc3354047f05cb011fc1724047f05c5011fc213c047f0915011fc1e4c047f00c5011fc1e940f45023d866a808f60b92023d82e2808f6032a023d80dc808f6166e023d848a808f60f2607a28117c2f74045f033b0117c088c045f086f0117c29b4045f09eb0117c28dc045f032d0117c172c045f05390117c1e54045f05c70117c14bc045f06430117c0aa4045f07d50117c2334045f066f0117c28f4045f02390117c093c045f02550117c193c045f021d0117c1adc045f035d0117c15c4045f02870117c0c8c045f050f0117c08bc047b059d011ec277c047b0a05011ec285c047b0367011ec0be4047b0465011ec11a4047b0461011ec2ac4047b0919011ec073c0e05) (ReplayFast.packedGroup 3 0x28d010bc1574042f0539010bc0cec042f0795010bc171c042f052f010bc190c042f02a9010bc28dc042f032d010bc088c042f0a6d010bc08bc042f0239010bc2c44042f05b3010bc16e4042f05bd010bc305c042f0a09010bc21bc042f05bf010bc16ec042f05b5010bc2aec042f08cd010bc1154042f0a2f010bc19bc042f031b010bc097c042f052d010bc0c84042f0509010bc0894042f0c7b010bc08a4042f045d010bc086c042f0741010bc0c8c042f02170121c014417c50229819d808a614da0229863d808a61622022982d9808a60b72022982de808a613d60229851b808a6065a022982e3808a60a5e022983ea808a60b960229829c808a60f2a0229847f808a60d8a0229849c808a6069a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x20f829c8083e0676020f83ca8083e0a5e020f83218083e0552020f851b8083e065a020f81118083e14da020f85888083e0b66020f82dc8083e0b7a020f860b8083e1412020f84668083e08aa020f85178083e0cde020f822e8083e0422020f81438083e0426020f81078086e18d6021b86158086e06520c04810bc2f74042f05c9010bc172c042f) (ReplayFast.packedGroup 0 0x20f85ee8083e0b8e020f81288083e0b96))))
def a10 : List (Nat × Nat) := [(259,0x7101f80e406082c015e0ad04a023410802e), (263,0xe203f01ce0c105702b415008703800c405c011), (267,0xba01c407a039c1820ad05582a011a07001c00c405c008), (272,0x5d00e203d01cc0c105682a0062029), (279,0x17403880f4076830415a0a803800c405c008), (284,0xe203d01d80c105802bc15a02e), (286,0x702357871023e08003e81e40d8061), (287,0x3811abc38817c08f02000fa074036018404001f), (288,0x1c08d5e5d02aa07101820a104001f40f206c030807c022008)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3390117c172c045f09750117c0b8404710229818d808a60026022985f2808a605c205e28110c1724044305c50110c042c044307e30110c20ac04430ba30110c0124044301cd0110c076c044309910110c00c40b1d021785ee8085e0b960217812a8085e0676021784668085e0b7a021783168085e0bda0217851b8085e065a0217829c8085e0f2a021782e38085e0a5e021783218085e0552021783ea8085e0b920217851e8085e09f2021780948085e042e02218245808860442022983f1808a60e8a02298024808a6036e022984c8808a6063602298009808a615fe022985f2808a60bc602298290808a6043e09d08110c0cec044308cd0110c18b4044305ed0110c04a4044304f90110c28dc0443032d0110c171c0443052f0110c1f5404430cd50110c1724044305c50110c086c04430b370110c1e8c044307450110c06b4044300490110c06dc044308b90110c00c41321021b80948086e0676021b851b8086e065a021b82e38086e0a5e021b83ea8086e19aa021b82e58086e0b92021b80c98086e0346021b80e48086e0e32021b83cf8086e0062021b806282642042f0129010bc13e4042f05cb010bc0954042f05bd010bc0cec042f05c9010bc2264042f0b05010bc1f8c042f0805010bc26bc042f05e3010bc17ac042f082f010bc3214042f051f02564083e17ba020f82e28083e094e020f83168083e1022020f819d8083e146e020f81968083e0b96020f829c8083e0f2a020f82e38083e0a5e020f83218083e0552020f83ea8083e14da020f84668083e0b92020f84f58083e014a020f80048083e145e020f860b8083e0ff2020f83fd8083e0bda020f85048083e0b9a020f82ef8083e102e020f84e78083e0b4e020f854b8083e0056020f82e18083e0606020f846e8083e09f2020f80648083e0252020f81038083e093e020f80368083e1132020f85828083e0fc6020f838c8083e0e1a020f80188083e032607408103c2f74040f033b0103c2334040f062d0103c17b4040f0a370103c29b4040f09eb0103c0324040f01290103c13e4040f07f90103c1734040f032d0103c171c040f052f0103c1f54040f05c90103c1714040f01f90103c2afc040f0a170103c2eac040f08490103c29a4040f09030103c1224040f0683002a407e60b8a01f982e4807e6093601f9866a807e6022601f98241807e60bfa06f28064c300c1585006982e5801a60a720069819d801a60f2a006982e3801a60a5e00698321801a605520069851b801a614da00698337801a60b8a006982d5801a60f7a006984f5801a603de006983dd801a6013600698111801a600d200c98294803260a5600c98064807e6183e01f9812a807e616ae01f984ba807e615fe01f9810e807e60dc601f9817d807e60ace01f98348807e604fe01f98288807e6040e01f9866d807e60ae601f98281807e6052601f98115807e60eae01f985bb807e60a8601f98358807e605e207528064c2f74019300690064c0d84019305290064c0cec01930a6d0064c27ac019300a50064c026c019302230064c21bc019305bf0064c16ec019305b50064c28bc01930a370064c0cb4019305cb0064c14e4019307950064c171c0193052f0064c190c019302a90064c233401930b110064c1154019304590064c2aec019305b30064c1734019305b90064c16f401930c170064c28240193002b0064c170c019303030064c1174019300c900fcc3014158500c985ee803260b9600c9829c80326067600c983ca803260b8e00c98297803260c8600c9815480326146e00c981968032614da00c984f580326014a00c9804d80326044600c9860b80326141200c9851780326001200c982e280326094e00c983ea803260b9200c9824d8032619aa00c98064807e6157e01f98089807e6090601f98379807e614e601f98036817f2019301290064c29b4019309eb0064c28dc0193032d0064c172c019305390064c1724019305c50064c285c019302410064c2eac0193035b0064c29a40193068b0064c122c019303350064c22ac0f45006985ee801a6067600698536801a613d600698052801a6013600698111801a610de006982df801a60b76006982da801a6145e00698004801a6146e00698196801a60b960069829c801a60f2a006982e3801a60a5e00698321801a60552006983ea801a6119a006982e4801a6045e0069811c801a616220069822a801a61576006982d9801a60b72006982de801a6182e00698504801a604420069810b801a617ca00698523801a6063600698197801a60a3e00698015801a60b8600698181801a608ba00698107801a6150e0069854d801a603f200698229801a618f600698092801a601f2006984ae801a60192006982c7801a60e3200698481801a602260abe8015c0cec00570a6d0015c27ac00570a370015c1724005705c50015c034c005700690015c2b0400570ac30015c04fc0057067b0015c00ac13710069819d801a614da006984f5801a600120069851b801a6065a006982e3801a60a5e006983ea801a600d2021b84f18086e157e021b811a8086e1882021b800a8086e023607e28034c0cec00d30a370034c0cb400d305c70034c14bc00d307d50034c044c00d304830034c2f3c00d30a730034c01a4106d021785ee8085e0442021782e58085e0a720217819d8085e0f2a021782e38085e0a5e021783218085e05520217851b8085e065a021785368085e13d6021780528085e0136021781118085e0012021781178085e0472021785888085e0b66021782dc8085e0b7a0217860b8085e1412021784378085e0b7e021782dd8085e0b6a0217855d8085e119a0217822a8085e145e021782e28085e094e021783ea8085e19aa021782e48085e066a021781468085e042e021b85518086e041e021b847f8086e0d8a021b849c8086e069a021b80698086e04360229863d808a618820229861e808a6157e02298018808a6175e022984b0808a609060229802881b9a04370329010dc0b1404370ac1010dc2b0c04370453010dc03e40cf5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x22f82f6808be11fe022f8117809060b86024182f18090601f2024181208090e1982024384f48090e027e0243838f8090e0b1e0243808b81f8a048305c50120c061c048305c90120c034c0483032d0120c050c048301470120c076c048301a30120c19fc0483095f0120c2de4048307a30120c1e9c13d1021785ee8085e0b960217812a8085e0a720217819d8085e0f2a021782e38085e0a5e021783218085e05520217851b8085e065a021785048085e119a021782de8085e0c5a021782f68085e0faa0217866a8085e0b8a0217810b809060b820241847f809060b86024180c380906045202418117809060bc60241807c80906024e0241811080906112e0241851f8090609460241841581d42045f) (ReplayFast.packedGroup 2 0x4830bdd0120c172c048302550120c0ce4048305390120c190c048309750120c20bc048302390120c14840483021f04e8408be17ba022f82df808be0b76022f82da808be0b62022f82d6808be0b96022f829c808be0f2a022f82e3808be0a5e022f8321808be0552022f851b808be065a022f8504808be119a022f82de808be0c5a))))
def a11 : List (Nat × Nat) := [(21,0x1c08d5e5d02aa071018207f03c8184062029), (52,0x5f80e2030406202c), (100,0x3811abcba05540e2030414207d03c8184038011), (252,0x38807903a01840700240100074032008), (259,0x3811abcba05540e203040fa07901c00c4048008), (263,0x1abcba01c40780304062029), (267,0x76b3811ac0d0e1c4078030415e0ad01c00c403a011), (269,0x38817906081f40f206102c00c403a011), (272,0x702357871010007f03c81840b8059018808003a011), (276,0x6b034383f41600ad055007402200d), (279,0xed67023581a1c3880fd06082c015e0ad0400070022008), (288,0x7101fe0cd06082c015e0ad)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x52f0131c1f5404c705c90131c265c04c701c90131c244c04c707ed0131c062c04c701a30131c065404c7033b0131c28dc04c7032d0131c29b404c70cd50131c172c04c701650131c228404c701790131c330c04c709a90131c285c04c700c503d2409360676024d84668093614da024d81d980936146e024d8196809360b8e024d8297809360faa024d82e4809360b8a024d806980936030e024d83f580936049a0263835d8098e03be026380d18098e1146026380b98161a049b07eb0126c1714049b01870126c0dcc049b07cd0126c0e5c049b09cd0126c2f4c049b03650126c1724049b01130126c27ec049b03790126c2e8c049b023b0126c08d4049b01df0126c0e0c049b08e70126c1d341791006d85ee801b60b96006d829c801b60676006d83ca801b60b8e006d8297801b60c86006d8154801b6146e006d8196801b61412006d81b2801b60b8a006d8253801b60faa006d8466801b619aa006d82e4801b60472006d81ad801b60456006d82e0801b61632006d827c801b60482006d8036809360b5a024d82d8809360b6a024d82dd809360b7e024d83e0809360cc2024d84328093610de024d841a8093601ee024d844a80936024a024d82358093602b6024d81a7809360c76024d80e380936038a024d80e0809360392024d853e809361772024d838c809360cda024d81ae809360216024d81b180936015a024d810e809360d8e024d84fd80936049e024d81b3809360ae6024d8270809360bca024d82cf8093609e205dc8036c2f7400db033b0036c28dc00db032d0036c08ac00db0b190036c020400db05cb0036c14e400db07950036c171c00db052f0036c190c00db02a90036c282400db05c10036c13e400db02390036c0d6c00db0a6d0036c210c00db05c50036c129c00db05b30036c16e400db05bd0036c1f5400db08cd0036c335400db05c90036c01b4049b09cd0126c21bc049b08350126c056c049b025f0126c0cac049b024d0131c225404c701250131c08bc04c701350131c04e404c7063b0131c179c04c707ed0131c06dc04c7023b05004097e09f2025f85368097e1086025f851b8097e065a025f84668097e0b8e025f82978097e0f2a025f82e28097e0b92025f824d8097e19aa025f86618097e11ce025f80948097e046a025f85db8097e0c76025f82f38097e1132025f85ac82902049b033b0126c0904049b07c10126c16ec049b08cd0126c20d4049b00810126c13e4049b02390126c0d6c049b0a370126c0cb4049b05c70126c14bc049b07d50126c1e54049b05cb0126c1724049b05c50126c285c049b013d0126c1eb4049b0c850126c090c049b06e30126c2fc4049b031d0126c04a4049b08670126c2524049b07e10126c2eac0fd9013d827c804f606ca013d8076804f6027a024d84b180936116e024d8085827ea00db033b0036c28dc00db032d0036c08ac00db0b190036c090400db05b30036c16e400db006d02f1408ae17ba022b811c808ae0b96022b812a808ae0a72022b83ca808ae0b8e022b8297808ae0c86022b8154808ae146e022b8536808ae0cde022b817c808ae13da022b8149808ae049e022b8342808ae0d6a022b835b808ae0ae2022b8502808ae0456024d8143809360a1e059c8036c2f7400db05bf0036c16ec00db033b0036c08e400db035b0036c172c00db05390036c1e5400db05c70036c14bc00db06430036c0aa400db0a370036c0cb400db0a090036c29b400db08430036c16cc00db05b90036c16f400db07d50036c233400db05c50036c172400db049b0036c335400db05c10036c2c6400db04f90036c020400db09cd0036c01b4049b012d0126c093404bf09ab012fc094404bf08e7012fc08d404bf0bb7012fc179c04bf0899012fc2d6414810239819c808e60b960239811c8097e0a520b568128c0cec04a305cb0128c172404a301b70128c071404a309290128c165c04a3031b0128c17ac04a30aff0128c321404a3051f0256409360652024d80408093609f2024d819d8093614da024d8421809360b4e024d82e280936094e024d851b80936065a024d82e3809360a5e024d83ea80936119a024d82e5809360b92024d81ec8093602b6024d80ae809361356024d80db809360372024d80e480936132e024d8385809360162024d80568093601d6024d81bd80936046a024d84e580936192e024d802380936063a024d82cd809360dc6024d863680f4a01d7081305ac401b617ba006d8040801b609f2006d82e5801b604aa006d819d801b614da006d8421801b60b8a006d8253801b60b66006d82dc801b60b7a006d8316801b6146e006d8196801b60b8e006d8297801b60faa006d8466801b60a72006d83ca801b619aa006d82e4801b611d6006d8661801b617e2006d8119801b6142e006d801b801b6129e006d8036803ae02b600eb80ae803ae045e00eb82f6803ae107600eb8235803ae0b9a00eb8121803ae07a600eb866c803ae01d6024d82ae809360abe024d81a9809361112024d8644822ea04870c8505c0408be09f2022f8092808be0226022f831d808be0392070c8036c171400db00370036c285c00db04f90036c172400db0a2f0036c0f6400db01250036c044c00db0a630036c2eac00db07a30036c034400db04870036c01ac00db006d05394085e17ba021780348085e0b5e021782d98085e0b72021782de8085e041e021782e28085e094e0217819c8085e0c5a021784088085e06760217851b8085e065a021782e58085e0a72021783ca8085e0b8e021782978085e0c86021781548085e0faa021784668085e19aa021780528085e0012021785178085e10de0217860b8085e0bda021782df8085e1412021782dd8085e0b6a021782d88085e0b5a021782fa8085e042e022f81178090e11ba0243858c8090e09f2024381208090e0bc6024380928090e0486024d831d8093606b6024d811c809360a520b568121c03e4048701250121c0cb4048701b50121c0714048701c90121c20140487058f0121c257c048707e30121c04d413d1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x2170036c210c00db00690036c16bc00db05b30036c16e400db05bd0036c083c00db05c50036c129c00db0a370036c0cb400db05cb0036c14e400db07950036c171c00db052f0036c190c00db02a90036c1f5400db08cd0036c172400db049b0036c335400db0a090036c01b402b707cd00adc17d402b7039700adc0dcc02b703b300adc0ed402b705b100adc273402b7015b0126c16d4049b0bd30126c16ec049b05bf0126c093404cb04fd0132c042c04cb070d0132c064c04cb01910132c099404cf0cc30133c239c04cf048b0133c048c04cf02350133c1b9c04cf07430133c29ac0bcd026583e6809960b92026582e2809960656026584808099614020265811d80de2049b0bdd0126c1f34049b033b0126c29b4049b03970126c2734049b08cd0126c0ecc049b05cb0126c14e4049b07950126c171c049b052f0126c190c049b02a90126c28dc049b032d0126c2824049b03650126c01a4049b05af0126c16cc049b05b90126c16f4049b07d50126c1724049b05c50126c093404cb05c30132c0c0c04cb03b70132c13e404cb02630132c044c04cb09fb0132c0de404cb09130132c08d404cb01c90132c239c04cb066d0132c285c04cb00b105314098e09f20263819d8098e146e026381968098e0b8e026382978098e0faa026385368098e0b92026384cb8098e0346026380e48098e1226026383f68098e04c60265809c8099619860265812f8099602f208a68131c171404c704f90131c171c04c7) (ReplayFast.packedGroup 0 0x36c2f7400db033b0036c29b400db))))
def a12 : List (Nat × Nat) := [(54,0x3b587101e00c105780c4058029), (117,0xd5e11c07001f40f205901d808003a019), (158,0x35882000fa07903881a00c204f01d80e004001f), (267,0xe203c01820af01880b0052011), (277,0x3880fd06082c015e0ad), (279,0x10007d03c81b00d006102680f0070019), (284,0x3880ec06082c015e0ad), (289,0xe203fc19e0c105782b4062019), (296,0x1ac0d0e1c40be83fc15e0ad04001840b804d018808003e01d), (303,0x6af2e916a03880c105802000fa079036018403c010), (305,0x3589abcba45a80e203040fa07903881a00c205802a00e0062010)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x250005c002c04bf0655012fc1f8404bf096f012fc2a5c04bf08cb012fc273c0b4d025185ee80946021a0251808980946020e0251853c809460f460251850481fda042f033b010bc171c042f052f010bc1f54042f0069010bc16bc042f05b3010bc16e4042f05bd010bc0144042f006d010bc32c4042f0a37010bc0cb4042f05cb010bc14e4042f0795010bc190c042f02a9010bc163c042f0747010bc04d4042f0209010bc16fc042f05bb010bc16d4042f05b1010bc17cc042f07af010bc2f74042f05cb010bc14e4042f033b010bc1e54042f05c7010bc14bc042f0643010bc0aa4042f0a37010bc0cb4042f07d5010bc1d1c042f058f010bc04d4042f0209010bc0d24042f05bd010bc3354042f0239010bc08ac042f0267010bc0d6c042f05e3010bc085c04a309030128c1fdc04a30a090128c2c6404a305c10128c13e404a301130128c18ec04a3025105614085e065a021784128085e12ee021782648085e158602178009825fa04130bdd0104c1984041307ed0104c1fdc0413010b0504401b617ba006d8658801b60f96006d851b801b6065a006d82e5801b60a72006d83ca801b60b8e006d8297801b60c86006d8154801b614da006d8466801b619aa006d82e2801b60752006d81d3801b613d6006d81ca801b6074a006d82f9801b6139a006d811c801b60456006d82d8801b606b6006d81d6801b60b6a006d851e801b60b76006d8598801b60482006d82df801b60756006d83e0801b604be006d827c801b601ee006d844a801b6024a006d831d801b61756006d809a801b6038a006d83f6801b6021607188028c01a400a305af0028c16cc00a305b90028c16f400a3062d0028c0cec00a30a370028c0cb400a305c70028c14bc00a307d50028c29b400a308cd0028c1e5400a3020f0028c085c00a308430028c169c00a3006d0028c1fdc00a30c190028c1ff400a306610028c1fec00a305ed0028c16fc00a305bb0028c16d400a305b10028c16b400a305f50028c273400a30bd30028c01440413024d0104c082404d30cc30134c239c04d302350134c2edc04d305e70134c09a404db026b0136c163c04db07190136c20ac04db07e50136c044c04db0a6f0136c090c0bd5026b866a809ae028a026b80a182f2a04d30bdd0134c08ac04d305bd0134c18b404d308110134c1fe404d305cf0134c233404d305ed0134c198404d30a370134c0cb404d30a6d0134c171404d302650134c046c04d301270134c05fc04d303cf0134c09040b490209819d808260472020981ad80826119a020982de808260c5a020983fb808260bda0209860c80826041e0209851b80826065a020982e3808260a5e020983ea808260b96020982e480826142e0209848180826041202698134809ae0e3e026b80a3809ae0302026b853e809ae06ba026b8371809ae063a026b83f0825ba04d3033b0134c233404d305bd0134c18b404d307f70134c17b404d306610134c306404d30cb10134c28dc04d30a6d0134c1e5404d303490134c099c04d305e30134c049c04d301170134c32cc04d3010704f04099e17ba026781158099e0472026782e58099e04aa0267819c8099e0a72026783ca8099e0b8e026782978099e0c86026781548099e119a026784ba8099e0482026784e88099e0da6026785388099e042206ca8132c2f7404cb0a370132c0cb404cb05cb0132c14e404cb07950132c171c04cb052f0132c190c04cb02a90132c233404cb0a3d0132c049404cb024102f14093617ba024d8115809360472024d82e58093604aa024d851b80936065a024d829c809360f2a024d82e3809360a5e024d8321809360552024d853680936119a024d807b8093601da024d82f18093604820a3c8104c240c04130a170104c172c041305c90104c163c041301470104c060404130a7d0104c0d74041306e30104c0c74041307e104b7403b617ba00ed807b803b601da020981e78082607ae020983428274200a30bdd0028c0cec00a302390028c0d6c00a3022b0028c172c00a302550028c16e400a305bd0028c1ff400a307f70028c198400a305bf0028c16ec00a305b50028c16c400a305ad0028c273400a3062d0028c204400a307f90028c173c00a300710028c233400a305ed0028c171400a304a70028c32c400a30a370028c0cb400a305c70028c14bc00a307d50028c29b400a305390028c1e5400a305c90028c126c00a30cd50028c0144041302090126c32cc049b09490126c122c049b06510126c048c049b01450126c093404cb010b0132c131c04cb03e10132c17ec04cb0b310132c0cbc04cb08f30132c20bc04cb013f0132c1d3c0bc5024d811580936146e024d81968093614da024d838d809360e32024d809f8093601ee024d82d280936048203ce8104c0cec041302390104c0d6c0413022b0104c172c041302550104c171c0413052f0104c1f5404130a6d0104c14e4041305c50104c17240413049b0104c33540413010d0104c2404041304870104c050c041301b50104c1e4c041302090126c047c049b04cb0126c0f3c049b05fd0126c0cbc105d0209819d8082604560209851b80826065a020982e3808260a5e020983ea8082614da0209838d80826135e0209809f8082607ae020981218169200a30bdd0028c08e400a3035b0028c29b400a305b90028c16f400a307fb0028c2f4c00a3022b0028c198400a305bf0028c16ec00a305b50028c16c400a305ad0028c233400a3062d0028c17b400a308430028c28dc00a3032d0028c190c00a305c70028c171400a30cc30028c239c00a301230028c08d400a305e70028c043400a3015b0028c082400a300510126c0514049b01b70126c259c049b0b470126c1c64049b09af0126c242c049b03e10126c175c049b00f70126c0f5c049b08270126c2744079d020985ee80826021a020980918082609160209866a808260b96020985e5808260dce020980a180826036a0209818d80826135e020984858082615fe020981eb808260412096480adc335402b7019300adc06441795) (ReplayFast.packedGroup 3 0x22b010bc16d4042f035b010bc16ec042f05bf010bc1984042f07f7010bc2824042f05c1010bc13e40c75002585ee800960676002582e3800960a5e002583ea8009600d2002582d7800960b66002582dc800960b7a002580288009600da0025865880096146e00258196800960b960025829c800960f2a002583218009605520025866a80096042e002580a280096028e002580e28009604a200258005800960be6002583d8800960b620025811c800960456002582da8009606b6002582dd800960b7e00258330800960fee00258504800960b820025827c818ea00170a170005c0cec00170a370005c0cb4001705c90005c2b0c001706510005c1dfc00170c110005c24a400170b7d0005c11fc0017))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb810b8002e0016002782548009e006e002784808009e16aa0027836a8009e14f2002784108009e17f6002780138097e152e025f84b78097e0b4e025f84658273a042f0bdd010bc32c4042f0a37010bc0cb4042f05cb010bc14e4042f0795010bc171c042f052f010bc190c042f02a9010bc3354042f05f3010bc1ec4042f05b1010bc08e4042f) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xb82d78002e0b66000b82dc8002e0b7a000b80288002e00da000b851b8002e065a000b82e48002e0b8a000b80128002e0e32000b80a28002e0286000b80a38002e038a) (ReplayFast.packedGroup 0 0x2e0676000b82e38002e0a5e000b83ea8002e00d2))))))
def a13 : List (Nat × Nat) := [(5,0x3880f006082bc0c205c02800c405801f), (40,0x7101e00c105780c4058029), (54,0xd5e1c407803041600af04000b0050010), (118,0x1f80ed05f02dc1600af05682a812007c03881840a2010), (173,0x702357955038817903080a403a019), (260,0x6b10e2040418206102d01640ac020), (267,0xba21c40be03041600af0400170058028), (294,0x3581a1c3880f006082c015e0ad03881840a2010), (296,0xd5e1c408f040418206102c808003e019), (306,0x1ac0d0e1c407803041600af05681f40c205d), (307,0xe203c01b00cd06082c015e0ad), (309,0x702357955038816103080a403a019)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8990005c29040017021b0005c2284001709af0005c18ec0017079f0005c2e14001709970005c1cec001701ab0005c0624001704eb030e4002617ba00098034800260b5e000982d9800260b72000982de800260c5a000984088002606760009851b80026065a000982e5800260a72000983ca800260b8e00098297800260c8600098154800260faa0009853680026119a000982e280026067200098658800260016000981af80026161e0009818680026061e0009857080026124a00098236800260fee000983fe800260cc2000983fd800260bda000982df800260b76000982da800260b6200098674800260f5e000984f580026139e00098253800260012000d82d380036152e000d8015800361096000d8006801b6165e006d8103801b6093e006d853a8014609f20051809480146146e00518196801460b8a005185d5829a200570bdd0015c1fdc005707fb0015c1ff4005709cf0015c169c00570a970015c18b4005708110015c1fe4005705cf0015c0cec005708cd0015c17b4005705cb0015c14e4005707950015c171c0057052f0015c190c005702a90015c06bc0057002b02d2400360c5a000d840880036065a000d84258003601920b2e8005c2f7400170cb10005c01a4001705af0005c16cc001705b90005c16f40017062d0005c0cec00170a370005c0cb4001705cb0005c14e4001707950005c171c0017052f0005c190c001702a90005c1f5400170a6d0005c23340017066f0005c1724001700510005c01b40017000b0006c20d4001b05ed0006c10bc001b05bf0006c1fdc001b02550006c08e4001b022b0006c16ec001b0a090006c0d6c001b04450006c2c64001b05b50006c13e4001b02410006c16c4001b043b0006c17cc001b000d008bc0cac022f00ef008bc2774022f0ac3008bc090c022f0cd9008bc1484022f0567008bc2bfc022f02250296403be025a00ef85f6803be036e09aa8006c20d4001b05bf0006c16ec001b05b50006c16c4001b05f30006c0cb4001b08410006c2b04001b048305754002e0676000b82e38002e0a5e000b83ea8002e00d2000b82d78002e0b66000b82dc8002e0b7a000b80288002e00da000b86588002e146e000b81968002e0b96000b829c8002e0f2a000b83218002e0552000b82e28002e001a000b8005803be004e00ef83d8803be0f5e00ef8218803be0b6200ef82da803be0b7600ef82df803be0cc200ef83fb803be005a00ef8560803be157e00ef8091803be025200ef808d803be090600ef83f6803be0b8200ef80c7803be11fe05c28016c2f74005b032d0016c1ebc005b05b10016c16d4005b05bb0016c16fc005b06610016c1fdc005b0a090016c0d94005b03e50016c100c005b07b10016c273c005b05a70016c2a5c005b05c90016c285c005b002d0077c048c01df011b0077c1fb401df09fb0077c04e401df0b9f053f400b617ba002d8195800b6065a002d83d7800b60b62002d82da800b60b76002d82df800b60cc2002d83fb800b61412002d81b2800b607ca002d8201800b60f62002d84e7800b60b4e002d854b800b60b8a002d8561800b615b6002d8089800b617f2002d833d800b617f6002d82e1800b6144e002d8181800b60272002d821a800b6024207ec8013c32c4004f05bd0013c28dc004f032d0013c172c004f05390013c1e54004f05c70013c14bc004f06430013c0aa4004f08cd0013c1724004f05c50013c08ac004f00250013c009c005b01250016c047c005b01270016c045c005b05c10016c2b44005b03ef0016c1fdc005b02330016c08ec005b07a30016c0ff4005b03eb0016c041c005b09030016c254c005b071f0016c1214005b01470016c1a0c17b1002785ee8009e065a002782f18009e087e002783308009e147a002780908009e02520027808c8009e0fee002785988009e07da002783f68009e1412002784fd8009e04660027827c8009e02ca0027809c80fea004b0bdd0012c08ac004b02390012c172c004b02550012c32c4004b03390012c28dc004b032d0012c14e4004b07950012c171c004b052f0012c190c004b02a90012c2334004b066f0012c1724004b05c50012c0904004b082f0012c2744004b02670012c28f4004b051f0012c093c004b06850012c0844004b03490012c111c004b04490012c1adc004b04430012c0a1c004b00d30012c2ab4004b077d0012c0c8c004b03fd0012c051c1231000d85ee800360676000d82e3800360a5e000d83ea8003600d2000d82d7800360b66000d82dc800360b7a000d80288003600da000d8658800360c86000d82e580036006a000d807c8003601de000d8218800360882000d821e8003604aa000d811c800360d0a09d08005c2f740017033b0005c171c0017052f0005c1f54001700690005c16bc001705b30005c16e4001705bd0005c01440017006d0005c32c4001707cb0005c28dc0017032d0005c172c001705390005c1e54001706430005c0aa40017000b0006c0034004b058f0012c1d1c004b07190012c0d24004b00250013c17cc004f07b10013c085c004f05b10013c08e4004f02670013c070c004f05b50013c0d6c004f05bb0013c16fc004f07c10013c1984004f02090013c1fdc004f04dd0013c2824004f07090013c044c004f001304f44009617ba002586588009600d2002582d7800960b66002582dc800960b7a0025819d80096146e00258196800960b960025829c800960f2a002582e3800960a5e00258321800960552002583ea80096157e0025856080096125e00258089800961412002583fb800960cc200258415800960fca002582f58009614de0025859880096048604328006c0cec001b05c70006c14bc001b07d50006c01a4001b05af0006c16cc001b05b90006c16f4001b00510006c01b4001b0a370006c0cb4001b0cd50006c1724001b05c50006c0514001b01430006c0714001b02170006c2afc001b0ac10006c0c94001b04a90006c120c001b0b3b0006c2ce4001b06e70006c0034004b002d0012c1ea4004b06ef0012c232c15a9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5b50015c17dc00570b170015c0284005700210015c18a4005708170015c002c005700510015c2eac005700550015c122c0057013503d14003609f2000d8094800360b5e000d82d9800360b72000d82de800360676000d851b80036065a000d82e3800360a5e000d83ea800360b92000d82e28003608da000d83fb800360ffa000d8330800360ff2000d82df800360b76000d82da800360bee000d858b800360042000d80058003600a2000d85d58003600aa000d824580036026a07a28005c13e4001705c50005c12ac001701290005c0cec00170a370005c0cb40017084b0005c171c0017052f0005c1f54001705c90005c126c00170cd50005c2afc001704830005c044c00170b050005c270c0017) (ReplayFast.packedGroup 2 0x15c2f74005704f90015c04a40057033b0015c28dc0057032d0015c212c005705af0015c16cc005705b90015c16f40057062d0015c172c005705390015c1e54005705c70015c14bc005706430015c0aa4005707d50015c1724005705c50015c1984005707f90015c16fc005705cd0015c16ec0057))))
def a14 : List (Nat × Nat) := [(4,0x1c406082bc06202c), (5,0x2e8071018207d03c81c80c2031011007803a011), (6,0x3b517e4ba01c406082b80fa07903080c403a011), (18,0x3880f006683041600af0568184050011), (19,0x6870e203c01820b005782b410006102e8140050011), (21,0x38117e4ba01c406082b80fa07903080c403a011), (22,0x7102020c105602a014208003881840ba05001600a003e011), (40,0x3ab1abc3880c105802000fa079030807c03a014), (119,0x10007d03a01b009a03b010007c03a011)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3182e2800c6030e00318432800c60cc200318255800c606ca00318018801b60fd6006d8577801b60ea2006d80ed801b609f608728018c2de4006301230018c068c0e31001585ee8005600d20015800480056001600158009800560b5e001582d9800560b72001582de800560c5a001584088005606760015851b80056065a001582e3800560a5e001583ea800560f2a0015866a800560b8a001582df800560b76001582da800560bee0015858b80056014200158036800561832001585178005611ba001583fc8005611fe001582e6800560b86001582ef800560056001583f180056022e0015800a800c60e320031838d800c600620089809b802261056008985fe802260916008980c981b9a002b0bdd000ac171c002b052f000ac1f54002b0069000ac16bc002b05b3000ac16e4002b05bd000ac0024002b000b000ac004c002b05bf000ac16ec002b05b5000ac17dc002b00a1000ac01b4002b0a2f000ac1fe4002b05cd000ac177c002b062d000ac3064002b0795000ac0cec002b0811000ac2374002b08ff000ac170c002b0a37000ac0cb4002b0b17000ac00ac002b07e3000ac045c002b009b000ac16c4002b0127000ac048c002b05e3000ac1e8c002b082b000ac1fc4002b071f000ac175c002b0033000ac0224002b0015008fc2bc4023f08f102f94005606760015851b80056002a0abe8044c20ac011305c50044c061c01130b170044c17240113049b0044c120c0113003b0044c1a0401130c550044c2ea4011301cb0044c0224023f04fb04bd40056065600148036c002400db00690036c16fc00db05bb0036c16d400db05f70036c026c00db0b170036c16c400db000b0036c004c00db05af0036c16cc00db05b90036c16f400db062d0036c204400db033b0036c28dc00db032d0036c172c00db05390036c1e5400db05c70036c14bc00db06430036c0aa400db07d50036c2c3c00db030d0036c249400db07f70036c1ff400db0be10036c23cc00db07fb0036c00ac00db07e30036c045c00db006d008fc049c023f0123008fc178c023f07a3008fc1fc4023f05d7008fc2abc023f09cf008fc169c023f0a97008fc30fc023f032b000a4045e0b8a011780c38045e162e011782558045e0c5a011782e48045e03b6011780d18045e123e0117866f8045e09f6011784158045e10ea097a8036c172c00db05390036c0cec00db0a370036c0cb400db0b0f0036c1fdc00db00090036c01a400db05bf0036c16ec00db05b50036c17dc00db009b0036c16c400db05af0036c16cc00db05b90036c16f400db05c70036c14bc00db07d50036c1c6400db071b0036c03fc00db00f90036c00cc00db013f0036c04dc00db05d70036c178c00db0bcf0036c2abc157d002b82e2800ae030e002b82e4800ae0266002b808d800ae0cfe002b8110800ae03b6071a8009c2f74002705af0009c16cc002705b90009c16f40027062d0009c0cec00270a370009c0cb4002705cb0009c14e4002707950009c171c0027052f0009c190c002702a90009c2824002707f70009c1984002707f90009c16fc002705bb0009c16d4002705f70009c028400270c170009c0c34035d000b85ee8002e0012000b80348002e0b5e000b82d98002e0b72000b82de8002e0c5a000b819d8002e146e000b81968002e0b96000b829c8002e0f2a000b82e38002e0a5e000b83218002e0552000b84258002e0016001385048004e14de001383fb8004e124a001383308004e1832001382df8004e0142001382dd8004e0b6a05f68005c04a40017033b0005c28dc0017032d0005c212c001703690005c0024001700690005c172c001705390005c1e54001705c70005c14bc001706430005c0aa4001707d50005c3354001705c90005c13e40017000b0009c01b4002701ad0009c0124002709130009c06dc002709910009c00c4002700130015c2ecc005701170015c1984005709f10015c1fdc0057035f0015c0294005700a10015c2c64005705f70015c1f24005705b50015c17d4005705f30015c16ec0057002b03e24045e0012011780348045e0b5e011782d98045e0b72011782e38045e0a5e011783ea8045e0b960117829c8045e0676011782e48045e0b7e011782f18045e0b76011782da8045e0b62011782fb8045e0bea0117858b8045e0136011784558045e0be60117819a82c3200db006d008bc01a4022f0009008bc002c022f04f9008bc1714022f04ab008bc04a4022f05af008bc16cc022f05b9008bc16f4022f033b008bc28dc022f032d008bc171c022f052f008bc1f54022f0cd5008bc172c022f0117008fc16fc023f05bb008fc16d4023f05b1008fc17dc023f05f5008fc026c023f00a1008fc17cc023f0b01008fc146c023f0a2f008fc1e8c023f07e3008fc122c023f021b008fc225c023f0b05008fc265c023f05e3008fc1fbc023f0357008fc2d0c023f05d7008fc2a741329011780368045e06760117851b8045e065a011784258045e0b960117829c8045e0f2a011782e38045e0a5e011783218045e0552011783ea8045e13e20117801a8015200db05c50036c041400db021b059b4015609f2005582e280156095600558094801560fda005581048015609160055858281c62005705bf0015c13e4005703650015c04a4005703690015c0cec00570a370015c0cb4005705c70015c14bc005707d50015c33540057066f0015c1724005704bd0015c258c005704e10015c2f6c005708990015c220c005701b70015c0c84005707c30015c2644005709c10015c32140057031b0015c1a240057020d0015c331c121d000d827c800360252000d82e4800360b8a000d85d58003618c2000d83f680036026a09628005c13e4001701290005c0cec00170a370005c0cb4001705c70005c14bc001707d50005c172c001705390005c1724001705c50005c003400170ba10005c00ac001708cb0005c28bc001700350005c0284001705f70005c16d4001705bb0005c16fc001709bf0005c002c00ab0bab002ac318400ab07ed002ac04d412c5) (ReplayFast.packedGroup 3 0x1382dc8004e0b7a0013851b8004e065a001382e58004e0a72001383ca8004e0b8e001382978004e0c86001381548004e0fc6001381048004e13c20013833e8004e0b7e001385d08004e0b82001384768004e0b76001382eb8004e0b6a001382d88004e18fe001382d68004e0bea0013828d8004e03da001384728004e03ea07688005c0024001700690005c0cec00170a370005c0cb4001705c70005c14bc001707d50005c172c001705390005c1e54001705c90005c17140017000b0009c004c002b0365000ac005400db06610036c1fdc00db0ba10036c170400db0a2f0036c23fc00db00350036c170c00db00d30036c061c00db00310036c042c00db09fb0036c1fac00db067f0036c076c15dd))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1db000ac1ba4002b0785000ac28ec002b00bb000ac163c002b04a3000ac1224002b047d000ac0384002b0623000ac1244002b04f3000ac222c002b00a9000ac05ec002b0707000ac054c002b0157030c4004e020a001380888004e0226001380858004e0676001385368004e1086001382d38004e13d6001380048004e00d2001382d78004e0b66) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xa37000ac0cb4002b05c7000ac14bc002b07d5000ac1e54002b0cd5000ac130c002b0133000ac06cc002b011b000ac0124002b067f000ac0734002b01d7000ac077c002b) (ReplayFast.packedGroup 0 0x2b05c5000ac061c002b05c9000ac034c002b000b000ac0cec002b))))))
def a15 : List (Nat × Nat) := [(5,0x71018206101880b003a011), (6,0xd621c404001f40f2061028008003e01d), (9,0x3880c103e01e40c205a02c80c4058010), (10,0x1c406081fc0f206102d80c405801d), (21,0x702357871010007f03c81840b603e018808003a011), (24,0x1ac438808003f81e40e206102c014004001d), (42,0x6b10e2040418208003e81e40c205a02b014004001d), (139,0x1d00e046af0e2058410007f03c81840b002f)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4d0033c049c00cf01230033c017c00cf07eb0033c16fc00cf05e30033c16ec00cf05b50033c16c400cf05f70033c31fc00cf05f50033c251c00cf01ed0033c157415e1005f80c38017e00be006782c38019e02e6006780bd8019e1146006780ef81aea00bf01db002fc068c00bf0705002fc05c40d75004d8005801360676004d851b80136065a004d842580136002a004d8009801360b8a004d80c3801360b92004d8069801360956004d82e3801360a5e004d83ea8013619aa004d82e580136009a005f838d8017e0c8a005f80a28017e03b6005f82518017e0dd2005f80628293a009b03650026c172c009b05390026c0cec009b07950026c171c009b052f0026c190c009b02a90026c2334009b036b0026c011c009b035f0026c1b4c009b000b0026c28dc009b032d0026c212c009b00150026c004c009b05c50026c061c009b05c90026c034c009b04ab0026c01a4009b05af0026c16cc009b05b90026c16f4009b07d50026c013400bf091f002fc337c00bf06bb002fc19e400bf074d002fc13d400bf082b002fc05ec00bf0a1f002fc1c6400bf01db061240136026e004d82e2801360b92004d8069801360676004d8536801360016004d84f5801360012004d8034801360b5e004d82d980136146e004d8196801360b8e004d8297801360faa004d866a801360b96004d80c98013603be004d80d1801360e32004d807e8013601ee004d80b9801360e56004d831880136018a004d85bf801360dd2004d84c8801360fd6004d823f801360912004d82df801360c1e004d82dd801360bae004d8311801360b6a004d818c801360b62004d863f80136199e05f48023c002c008f033b0023c28dc008f032d0023c212c008f00150023c004c008f05c50023c12ac008f0a6d0023c210c008f00090023c01a4008f05af0023c16cc008f05b90023c16f4008f05c70023c14bc008f07d50023c1724008f049b0023c3354008f00890023c0134008f0a2f0023c21bc008f08ed0023c0dd4008f039f0023c16fc008f01170023c16ec008f05b50023c16c4008f05ad0023c2734008f0bd30023c011c00bf071b002fc04fc00bf0137002fc20ac00bf08e7002fc2ff400bf048b002fc13f400bf0235002fc064c00bf06e7002fc1d0c00bf0a6b02f34011e17ba004780268011e10de004782df8011e0b76004782da8011e0b62004782d68011e0676004785368011e0016004784768011e146e004781968011e1096004781ee8011e145e004780238017e0012005f80448017e002a005f80098017e0b8a005f80c38017e0b92005f80698017e0956005f84f58017e00d2005f82d78017e0b66005f82dc8017e0b7a005f83168017e0b8e005f82978017e0faa005f82e58017e0a72005f83ca8017e0936005f866a8017e069a005f80938017e0246005f82f18017e1056005f85278017e0e0a005f81b38017e0116005f843a8017e15e6005f827d8017e15e2005f83968017e0932005f80ca8017e0c16005f84b78017e176e08e68026c011c009b033b0026c0024009b000b0026c28dc009b032d0026c212c009b00890026c0054009b00130026c1714009b01870026c1724009b00d30026c12ac009b0a6d0026c210c009b05a70026c01a4009b05af0026c16cc009b05b90026c16f4009b062d0026c172c009b05390026c1e54009b05c70026c14bc009b06430026c0aa4009b07d50026c126c009b0cd50026c2c3c009b030d0026c1fdc009b07fd0026c2f84009b03b70026c1984009b01170026c2c04009b05bf0026c0eb4009b05bb0026c019c009b05b50026c16c4009b05ad0026c2734009b004d002fc1c1400bf071b002fc21d400bf0123002fc13ec00bf0499002fc055c00bf09e1002fc1cb400bf0969002fc00fc00bf060b002fc2edc0725004d8196801361096004d81bb8013617a6004d8421801360b8a004d809f80136026e004d81c98013617fa004d811a8013602b605e68023c002c008f033b0023c28dc008f032d0023c212c008f00150023c004c008f05c50023c061c008f04ab0023c29b4008f08430023c169c008f00690023c16bc008f05b30023c16e4008f05bd0023c171c008f052f0023c1f54008f05cb0023c14e4008f01db0023c077c008f0cdf0023c011c009b071b0026c04dc009b082b0026c2784009b0ba105174011e0b8a004782e38011e0a5e004783ea8011e00160047819d8011e146e004781968011e10960047800a8011e0026004780ef8011e123e0047827d8011e06c20047827a8011e0946004780c38011e0d76004782558011e19be004780e58011e039a004780048011e0112004781b28011e0b960047829c8011e0f2a004783218011e0552004785368011e19aa004782e48011e069a004780938011e009a004783758011e008e005f80708017e061a005f80548017e076e005f802f8047e160203ac8070c002401c300690070c16bc01c305b30070c16e401c305bd0070c0cec01c30a370070c0cb401c30a6d0070c172c01c305390070c172401c305c50070c28bc01c303dd0070c0ed401c303cb0070c0e3c01c307a30070c033401c302e10070c08d401c309110070c0a3401c3080f06354013617ba004d80eb8013603aa004d80e7801360676004d851b80136065a004d8425801360b8a004d82e48013601a6004d82558013606ca004d8034801360b5e004d82d9801360b72004d82de801360b8e004d8297801360faa004d8536801360f2a004d866a801360636004d80268038616f600e180368038606aa00e180328038602a600e18533803860e0e00e18240803860c2200e1849d80386015200e181ee80386110203b48054c28dc0153032d0054c212c015305cb0054c14e4015307950054c171c0153052f0054c190c015302a90054c29b4015308cd0054c2c3c0153030d0054c2fd40153023501c94022614da008982e3802260a5e008985ff802260eea03bc8036c18b400db0a370036c0cb400db0a6d0036c171c00db052f0036c172c00db05390036c198c00db08090036c2e8411d9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xc750026c1704009b06d30026c0edc009b03cf0026c146c009b0b0d0026c1fdc009b028d0026c1984009b09030026c1f94009b05eb0026c0e4c009b0c850026c08d4009b06c70026c0ba418f9004785ee8011e00120047819d8011e14da004783ca8011e0b8e0047847f8011e0772004781e88011e1272004781708011e03da004782ae82b8a002b0bdd000ac0d94002b033b000ac29b4002b000b000ac27ac002b0009000ac01a4002b05af000ac16cc002b05b9000ac28dc002b032d000ac172c002b0539000ac1e54002b05c7000ac14bc002b0643000ac0aa4002b07d5000ac2334002b05c9000ac1714002b036b000ac034c002b084b000ac0054008f00130023c011c009b035f0026c1b4c009b) (ReplayFast.packedGroup 2 0x26c0d3c009b00150026c0d94009b000b0026c0024009b00690026c16bc009b05b30026c16e4009b05bd0026c172c009b05390026c0cec009b07950026c171c009b052f0026c190c009b02a90026c28dc009b0a6d0026c2334009b05c90026c049c009b01230026c011c009b))))
def a16 : List (Nat × Nat) := [(10,0xe203040fe07903080c405801d), (35,0x1c407e83c018207e02600c4058010), (38,0x7101e00c103e01e40c205f02e80c405801d), (47,0x2000fe07903881840bc05801f00dc062020), (54,0x6af0e2030416007003501980c8010)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4782d98011e0b72004782de8011e0c5a004784088011e0676004785368011e0b960047829c8011e0f2a004782e38011e008e00e78045801ea008f0bdd0023c0cec008f00090023c002c008f00150023c0384008f004d0023c01a4008f05af0023c16cc008f05b90023c16f4008f0a370023c0cb4008f05c70023c14bc008f07d50023c29b4008f05cb0023c0d7c008f008d0023c011c01cf03b70073c31d401cf05c10073c146c01cf07f70073c198401cf05bf0073c039c024f011f0093c03f4024f00f70093c175c024f03cf0093c2d0c024f0a9d0093c3174024f076904e94047e0b8a011f82558047e0b92011f853f8047e116e011f80d18047e0946011f827e8047e0d76011f86288047e031607a28073c170401cf07f70073c198401cf05bf0073c0cec01cf05c70073c171401cf03570073c05ec01cf01590073c265401cf0a7f0073c175c01cf03170073c050c01cf01a30073c07d401cf096b01c04011e06be004780058011e0652004780048011e06760047851b8011e065a004782e38011e0a5e004783ea8011e14da004782e58011e0a72004783ca8011e11fe004780238039e077200e7849c8039e068200e7807b8039e0e9e00e780f68039e197e00e780c08039e049600e781ad8039e11a600e781ab81bea01c305cb0070c14e401c307950070c171c01c3052f0070c190c01c302a90070c29b401c303c10070c0c0c17fd004d800a801360b8a004d8255801360016004d8004801360676004d851b80136065a004d82e5801360a72004d83ca801360b8e004d8297801360c86004d8154801360faa004d85368013619aa004d8070801360152004d80268039e162e00e781e08039e06060bfe8070c005401c3033b0070c29b401c3000b0070c27ac01c300090070c01a401c305af0070c16cc01c305b90070c16f401c3062d0070c204401c30a370070c0cb401c305cb0070c14e401c307950070c171c01c3052f0070c190c01c302a90070c1f5401c309f10070c16fc01c305bb0070c16d401c305b10070c17dc01c305f50070c022c01c3007b0070c038401cf0b0f0073c249401cf0b010073c11b401cf07f70073c17cc01cf0a750073c014401cf048b0481403860b8e00e1819d803860f2a00e182e5803860a7200e18536803860c5a00e1840880386011600e1803d8038609f200e18094803860a5e00e1832180386055200e184f8803860b7e00e182dd803860b6a00e182d8803860b5a00e182e280386095600e183ea80386146e00e1866a803860b9200e180708039e018a00e780d58039e01ce011f80c98047e036e011f84cb8047e149a011f831d8047e09d6011f80c4801b201cf0a2f0073c0cb401cf0b7f0073c2e0c01cf09030073c2edc071d00e1819d8038614da00e181ef8038609f200e1809480386011600e181a7803860b8a00e182558038606ca00e1851b80386065a00e182e5803860a7200e183ca803860b8e00e18297803860c8600e18154803860faa00e1866a803860b9200e183cf80386117200e180da80386039200e1807380386132e00e185268038607aa00e181ab8038606c600e1805880386190a00e183ce803860d8e00e181be8038618d200e181468038605ee00e1828d8038611a600e183d08038604960c648045c29b4011705c70045c14bc011707950045c1dd4011708ff01ef401ee11ba007b849280f8a009b034f0026c0054009b05c50026c12ac009b03650026c002c009b00090026c0cec009b0a370026c0cb4009b05cb0026c14e4009b07950026c171c009b052f0026c190c009b02a90026c1f54009b0a6d0026c2334009b0cd50026c1724009b035f0026c02a4009b004d003dc022c00f70135003dc04c400f704df003dc01ec01c300f70070c011c01c303cf0070c31d401c306d30070c0edc01c303930070c0f5c01c30b0d0070c146c01c302350070c31f401c3028d0033401ee0b92007b8024801ee19aa007b82e3801ee0a5e007b83ea801ee0676007b851b801ee065a007b82e2801ee0956007b8054801ee06be007b800a801ee0016007b8004801ee00d2007b82d7801ee0b66007b82dc801ee0b7a007b8536801ee0f2a007b82e5801ee0e32007b8628801ee028a007b80a7801ee0346007b8251801ee1476007b82cf801ee0e1a007b833c801ee0636007b819a801ee02aa007b803d8038611fe00e181dc80386127200e1828d825f200f703bf003dc170400f7007b0404402a6025200a9827c802a6015200e1831d8038602ee00e180bc80386132e00e180d18229a015301c50054c0724015308a70054c05ec132d008b81af8022e069e008b800a8022e0016008b81948022e0012008b819d8022e146e008b81968022e0b8e008b82978022e0faa008b85368022e0b96008b829c8022e0f2a008b80268022e011600a9847f802a6008e00a981dc802a6127200a981e0802a6068200a9807b802a603da00a98046802a6197e00a9838c802a6049600a981ad802a6030200a98469802a606ae06fa8045c0d7c011703650045c002c011703290045c0024011700690045c16bc011705b30045c16e4011705bd0045c0cec01170a370045c0cb4011705cb0045c14e4011707950045c171c0117052f0045c190c011702a90045c1f5401170a6d0045c233401170cd50045c171401170c750045c0efc011705c10045c0ddc011703a30045c1b4c011703b70045c0234011707f70045c1984011705bf0045c16ec011705b50045c16c4011705ad0045c273401170bd30045c022401170cbf0045c178c0117035b0045c03dc011707190045c318c011701430045c0604011703930045c1bec011702350045c0d5c011703810045c26540117031703d44022617ba0089828d8022606520089851b80226065a00898536802260b8e00898297802260b960089829c802260c860089866a802260b9200898586802261686008981468022600ce008984e98022613a2008986328022618ba008983478022618fa008985f4802260636008984bc8163200cf02e90033c2d7c0d8d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5b50073c16c401cf05f70073c16b401cf0b170073c239401cf02350073c239c01cf004d0073c1f8c01cf09230073c22ac01cf008503f040136146e004d8196801360b8e004d8297801360b96004d829c801360fee004d85d0828ba008f0bdd0023c0054008f05c50023c12ac008f00690023c16bc008f05b30023c16e4008f05bd0023c0cec008f0a370023c0cb4008f05cb0023c14e4008f07950023c171c008f052f0023c190c008f02a90023c1f54008f0cd50023c1724008f004d0023c011c01cf01290073c13e401cf08a10073c02a401cf06450073c255c01cf0b050073c051401cf01c50073c13dc01cf048b0073c252c01cf06290073c19f40f450047800a8011e0016004780348011e0b5e) (ReplayFast.packedGroup 2 0x1cf01130073c16bc01cf05b30073c16e401cf05bd0073c18b401cf08110073c0cec01cf0a370073c0cb401cf05cb0073c14e401cf07950073c171c01cf052f0073c190c01cf02a90073c1f5401cf0a6d0073c172401cf09f10073c022c01cf05bf0073c01ec01cf05bb0073c13e401cf))))
def a17 : List (Nat × Nat) := [(35,0xe203040f206102c00c405801d), (38,0x7030e20304160070), (51,0x3fc1f40e706f02f81700b705802ac1520a4), (61,0x39f83f01820bc05b82c012007e03e01c0080010), (68,0x2e907101fe0de06683041600ad05482000e206102e016003a010), (69,0x7101fa0c105801f80e0010), (84,0x2000fa07903881840b003c01c00c404001d), (112,0x1c406082c015c07e03e018405c010), (115,0x2fc87101820ae03f01e40e006102c80c403a010), (143,0x702357871010007903881a00c205e02c014004001d)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5390086c19bc021b05c70086c1714021b02150086c3194021b098d0086c30ac021b05650086c0834021b05950086c32fc021b028105734042e17ba010b80848042e0a36010b82e58042e0a72010b83378042e0b8e010b85718042e03e2010b83a982632020f0bdd0083c0424020f051b0083c0d7c020f03290083c28dc020f05c70083c14bc020f06430083c19bc020f055d0083c1584020f024b0083c0ba4020f07690083c2b8c020f06910083c0a1c020f00890083c08c41931010385ee8040e14da010384f58040e0b960103829c8040e0f2a010382e38040e0a5e010383218040e05520103851b8040e065a010385048040e0fee010383308040e0b7e010382dd8040e0b6a010382d88040e0bea010380848040e0b7a010380818041e020e03e08084c2f740213051b0084c172c021305390084c1e54021305c70084c14bc021306430084c0aa402130a370084c29b40213066f0084c07b40213055d0084c092c02130c490084c1da402130ae30084c0a1c021308d30084c0bec021302190084c2fcc1381010785ee8041e0a36010782e58041e0a72010783ca8041e0b8e010782978041e0c86010781548041e146e010781968041e1412010783fb8041e0cc2010781948041e0b7a010785368041e0cde010781858041e1662010784268041e14de0107808380426069e0109809f804260276010981c9804260bd60109811a8042618fa0109865f80426041a010984e080426042a01f08083c048c020f0cd50083c172c020f05c90083c1c6c020f01450083c076c020f0b7f0083c03140e05010385ee8040e14da010384f58040e0b960103829c8040e0f2a010382e38040e0a5e010383218040e05520103851b8040e065a010385048040e0fee010383308040e0b7e010382dd8040e0b6a010382d88040e0bea0103828d8040e0206010781858041e1662010784268041e14de010784158041e10ee010780ed8041e14fe010783a78041e194e010781e78041e105a09d28081c2f7402070a6d0081c27ac020705cb0081c14e4020707950081c171c0207052f0081c190c020702a90081c28dc0207032d0081c2824020707f70081c1984020705bf0081c16ec020705b50081c16c4020705f50081c18b4020708110081c1fe4020705cf0081c1754020708ff0081c07b402070b2f0081c15740207082b0081c21dc02070af10081c076c0207074f01e6400f617ba003d8004800f600d2003d82e5800f60a72003d819d800f60f2a003d82e3800f60a5e003d8321800f60552003d851b800f6065a003d800a800f61412003d83fb800f60cc2003d82df800f60b76003d82da800f60bee003d8046800f6013a003d8536800f60016003d84f5800f618fe003d858b800f60b62003d82fa800f60b5e003d82d9800f60b72003d82de800f60c5a003d8408800f60faa003d82e4800f6097a003d808d800f60092003d801e8040e0206010781858041e11fe010780f68041e165e010782ae8041e10560107843b8041e15e2010780ed8041e0e9e03cc8081c2f7402070a6d0081c172c020705390081c1e54020705c70081c14bc020706430081c0aa402070a370081c0cb402070a090081c1fdc020707fb0081c1ff4020706610081c16fc020705bb0081c16d4020705b10081c16b4020709cd0081c2f4c02070b170081c3354020703e10081c2cc402070a6f0081c20ac020708770081c073402070bad0081c1ba402070bb701c94039e17ba00e782e58039e0a7200e7819d8039e0f2a00e782e38039e0a5e00e783218039e055200e7851b8039e065a00e7800a8039e141200e783fb8039e0cc200e782df8039e14da00e780058039e108600e782d38039e008e00e780938039e020600e7808482782008f01070023c043413c1003d85ee800f60676003d8466800f6146e003d8196800f60b96003d829c800f60f2a003d82e3800f60a5e003d8321800f60552003d81af800f6147a003d8598800f6002a003d8504800f60fee003d8330800f60b7e003d82dd800f60b6a003d8536800f60016003d84f5800f60012003d863f800f600d2003d82fb800f6162e003d82d8800f60bea003d82d6800f60b92003d80d6800f6007a004781c88011e046a004785db8011e06fe004784498011e1722004780db8011e066a004784848011e161a03cc801ec2f74007b05c9001ec0cec007b0a37001ec0cb4007b05c7001ec14bc007b07d5001ec248c007b01ad001ec12f4007b05cb001ec14e4007b0795001ec190c007b02a9001ec0054007b0a09001ec1fdc007b0661001ec16fc007b000b001ec01a4007b05af001ec16cc007b05b9001ec16f4007b0a79001ec240c007b0127001ec03f4177900158005800560012001580348005606760015851b80056065a001582e5800560a72001583ca800560b8e00158297800560c8600158154800560faa00158536800560b92001581b280056002a003d8023800f60216003d8089800f60222003d8073800f606be003d8093800f60b7e003d8330800f613f6003d83fb800f60236003d8024800f60b86003d8181800f60b82003d827c800f6035a003d8491800f61226003d844c800f6127e003d80db800f60382003d8244800f610ba003d84c8800f60636003d8096800f6176e003c8096c0024025b05cb0096c14e4025b033b0096c1e54025b05c70096c14bc025b06430096c0aa4025b07d50096c29b4025b0cd50096c1724025b05ad0096c1f34025b07c90096c2c5c025b0c690096c22ac025b051b0096c0cd412f9003d8431800f610c2003d82e4800f60b8a003d84e6800f611ce003d85e9800f6142e003d842c800f601d2003d83f0800f6130e003d801e804b608f606388093c2f74024f033b0093c29b4024f09eb0093c0024024f00690093c16bc024f05b30093c171c024f052f0093c172c024f05390093c19bc024f05bb0093c175c024f05b50093c16c4024f0c7f0093c16b4024f05f50093c146c024f08e50093c07d4024f0c5f0093c1da4024f0ae30093c07c4024f01ed0093c08341319) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x7f90005c002c007b0c17001ec0c34007b030f001ec2494007b01af001ec212c165d000b85ee8002e0012000b80348002e0b96000b829c8002e0676000b83ca8002e0b8e000b82978002e0c86000b81548002e146e000b81968002e002a000b85048002e0fee000b83308002e0b7e000b82dd8002e0b6a000b82fb8002e162e000b85368002e0016003d84f5800f60b62003d82fa800f60b5a003d8194800f60b5e003d82d9800f60b72003d83ea800f6119a003d8337800f606be003d863f800f6013a003d8046800f60a36003d801e8039e01ce010380848040e0206010780948041e147a0107808380446021a011185718044603e20111810682632021b01090086c28dc021b08cd0086c172c021b) (ReplayFast.packedGroup 2 0x560226001582e2800560956001586048005602ae0015824380056090a001584cb80056032a0bcc8005c2f74001700690005c16bc001705b30005c16e4001705bd0005c18b4001708110005c0cec00170a370005c0cb4001705cb0005c14e4001707950005c171c0017052f0005c190c001702a90005c005400170a090005c1fdc0017))))
def a18 : List (Nat × Nat) := [(5,0x3880c103080c405801d), (10,0xe046af2aa071010007d03c81940c202f014808003e019), (35,0xed45a703081680b2019), (132,0x3880fd06082c015a0a9), (133,0x1c407c03981c80d406082c015a0a9), (134,0xe203981ca0c105802b415209c), (147,0x6880e203040e204801880b0030010)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb10057c00ec015f0b850057c0644015f01a30057c0724015f09130057c1e8c015f07a90057c00cc1031003f82dc800fe0b7a003f8316800fe1022003f846e800fe09f2003f858b800fe009a003f851b800fe065a003f82e3800fe0a5e003f82e4800fe0b8a003f8037800fe18a6003f8057800fe0162003f801f802de016a00b78489802de037207e0805ac2f74016b051b005ac13e4016b0661005ac16fc016b05b9005ac16f4016b05cb005ac1714016b07e3005ac1e8c016b0a4d005ac0484016b0195005ac068c016b01c9005ac2014016b07ef005ac08fc016b05e3005ac175c016b035b005ac2d0c016b0c5d0571402be0a3600af827c802be0b8a00af8255802be0cc200af82dc802be0b7a00af851b802be065a00af82e3802be0a5e00af82e4802be14c600af83f1802be015e00b580a3802d6032a00b5811e802d6100a00b584cb802d606b600b582f1802d606ae00b58344802d60eee0a9a8057c16e4015f05bd0057c1724015f04f90057c298c015f07e30057c146c015f05c50057c12ac015f06610057c16fc015f0cd50057c172c015f096f0057c1bdc015f01210057c0314015f079f0057c22e4015f096d0057c0724015f00ff0057c178c015f09970057c175c015f0b430057c0d5c015f0a9d04ca401be09f2006f82e2801be0b92006f824d801be19aa006f82e5801be0b8e006f801b801be0226006f8531801be00de00af83cb802be12de00af8062802be090e00af85208214a00df01130037c12ac00df00530037c065400df09ff0037c2cdc0f45001585ee80056067600158026800560cc2001582df800560b76001582da800560b62001582d68005600d2001582d7800560b66001582dc800560b7a00158316800560b960015829c800560f2a001582e3800560a5e00158321800560552001583fc80056007a001581b5800560c520015840b80056139a0015840880056124a0015846e800561662001585928005609f2001582e280056095600158004800560bee0015858b800560ff60015800580056146e00158196800560faa00158536800560b920015824d80056108600158475800561986001585e980056076a001585f880056006e001580898005614c60015800a801be00de00af8029802be032200af80da802be132e00af8526802be047e00af8057802d609d600b585e0802d6016a00b780d5801b200df0bdd0037c146c00df062d0037c204400df0b250037c044c00df0a370037c08cc00df05c50037c12ac00df004d0037c0cb400df0a6d0037c233400df05c70037c14bc00df05cb0037c1ea400df06f10037c0c5c00df0c790037c1da400df076b04e9400560b920015827c8005606760015851b80056065a001582e3800560a5e001583ea80056162e001582e280056006e00158531800560226001585368005613d60015825580056009a00158330800560b7e001582dd800560b6a0015824d8005607520015842280056002a006f84a7801be00da006f80d5801be016a006f83d4801be13fe006f8037802de0f4600b780c5825a2016b05c5005ac12ac016b0cd5005ac02d4016f01b5005bc2e2c016f085303d1400f617ba003d8004800f600d2003d819d800f6009a003d8330800f60b7e003d82dd800f60b6a003d82fb800f6162e003d82d8800f60b5a003d82d7800f60b66003d82dc800f60b7a003d8316800f61022003d83fc800f60b9e003d8005800f6146e003d8196800f60b96003d829c800f60f2a003d82e3800f60a5e003d8321800f60552003d83ea800f614da003d82e2800f60b92003d824d800f61632003d83fe800f6182e003d8187800f6007a00b782ea802de11e600b78255802de030e00b78073802de13d600b78421802de198600b781db802de17e200b7809f802de160200b7801b802de113e00b78422802de016600b78527802de016e010380628164201cf0bdd0073c172c01cf05390073c0cec01cf07950073c171c01cf052f0073c190c01cf02a90073c0c3c01cf00690073c16bc01cf05b30073c16e401cf05bd0073c18b401cf08110073c1fe401cf05cf0073c175401cf00090073c198401cf05bf0073c16ec01cf05b50073c17dc01cf05b10073c002c01cf0a370073c0cb401cf07d50073c171401cf009b0073c039c02070b010081c17cc02070ad10081c2b0402070ac30081c00dc020701130081c2fec188500e785ee8039e0cc200e782df8039e0b7600e782da8039e0b6200e783168039e102200e783fc8039e0b9e00e781968039e0b8a00e782fa8039e13ce00e785608039e158600e7801b8039e022600e785fd8310a007b0069001ec16bc007b05b3001ec16e4007b05bd001ec305c007b033b001ec0134007b0661001ec16fc007b05bb001ec16d4007b05b1001ec002c007b0a37001ec0cb4007b0a6d001ec212c007b0a6f001ec00f401cf00e70081c2c04020705f50081c0ee402070acb0064400f60676003d851b800f6065a003d8425800f60012003d8034800f6009a003d8330800f60b7e003d82dd800f60b6a003d82fb800f60016003d82d7800f60b66003d82dc800f614da003d804d800f6007a03b88073c0cb401cf084b0073c198401cf05bf0073c16ec01cf05b50073c16c401cf05f30073c0ebc01cf08db0064400f60b7a003d819d800f6146e003d8196800f61096003d8537800f609f2003d8026800f60cc2003d82df800f60b76003d82da800f60b62003d82d6800f60ffa003d84e6800f6182e003d858b800f60ff6003d82e5800f60a72003d83ca800f60b8e003d8297800f60c86003d8154800f60faa003d8536800f60b92003d82e2800f60136003d853a800f61086003d8475800f617a6003d82d3800f617e2003d801b800f6129e003d8531800f6002a003d8036800f60356003d801e8039e0bc600e780ff8039e05b600e784578039e0d1e00e781a68039e065e00e785d58039e01a209e0801ec044c007b05c5001ec00dc007b04f9001ec12ac007b0cd5001ec0494007b0ceb001ec2eac007b01b5001ec27fc13c1) (ReplayFast.packedGroup 3 0x9e90057c17d4015f01130057c146c015f00af007fc039c01ff00b7007fc1e8c01ff0119007fc06b401ff0913007fc22e401ff01b5007fc00cc137500b78089802de09f200b782e2802de0b9200b7824d802de19aa00b782e3802de090e00b78520802da01cf05c50073c12ac01cf0a370073c0cb401cf05c70073c14bc01cf05c90073c126c01cf0b370073c062c01cf01910073c067401cf09bb0073c02cc01cf03170073c0cc40d2d00b78089802de09f200b782e2802de095600b782e4802de093600b7866a802de024200b78243802de13fe00b783c9802de10a600b785d4802de0bfa00b783c1802de035600b780c4802de09da00b7823b82512015f04f90057c1724015f05c70057c1714015f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x150057c0084015f009b0057c16bc015f05b30057c16e4015f05bd0057c18b4015f08110057c1e54015f05c70057c172c015f05390057c00f4015f09250057c2374015f0b310057c2c94015f04f90057c2c5c015f05b10057c16b4015f07f90057c002c015f0a370057c0cb4015f052f0057c1f54015f0cd50057c1724015f003f0057c2b04015f) (ReplayFast.packedGroup 1 0x15f0bdd0057c0024015f00690057c0cec015f004d0057c1984015f05bf0057c16ec015f05b50057c17dc015f))))
def a19 : List (Nat × Nat) := [(10,0xe203f018207003080c4058010), (30,0xe203f81f80c1038018406202c), (31,0x32e87101f80f006082c015208003c81c00c202f016007c02200e), (55,0x702357871010007d03c818407c02000f806402200e), (87,0xe203f01820a9038018406202c), (90,0x70232e87101700b005682a410007d03c81d80c205a02b008003e011), (91,0xe202000fa07903901840aa02c0140080032016), (115,0xe203041600a905201f40f206102b80f8032016)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xff828d803fe0b6a00ff8081803fe01fe010581ab8041602aa010580a880416199a0105846980416143e01058483804160496010581ac80416021a09c48081c2f740207035b0081c0574020708570081c1a2402070ae30081c1f04020703550081c07fc021900ff827c803fe19aa00ff82e4803fe0b8a00ff837d803fe117600ff80d2803fe035a00ff859b8026a01ef0bdd007bc004c01ef0661007bc1fdc01ef05c1007bc005401ef0069007bc002401ef000b007bc00d401ef00a5007bc027401ef0b17007bc0cec01ef0a37007bc0cb401ef05cb007bc14e401ef0795007bc171c01ef052f007bc190c01ef02a9007bc1f5401ef0a6d007bc03f401ef00f7007fc05ec01ff0179007fc1f0401ff00b1007fc330c01ff05ad007fc1f3401ff07cb007fc16c401ff051b007fc16d401ff0b43007fc1f1401ff0a9d007fc317401ff076904e9402c609f200b182e2802c6095600b182e4802c60b8e00b1807c802c6166e00b184cb802c60cda00b18104802c601620a62807cc335401f305cb007cc172401f305c5007cc065401f301c9007cc245401f30793007cc1ca401f307ed007cc03140f4900a582e280296095600a582d7802960b6600a582dc802960b7a00a5819d80296146e00a58196802960b9600a5829c802960f2a00a582e3802960a5e00a5832180296055200a583ea8029614da00a5866a802960bee00a583e48029617fe00a581cc80296070a00a582da802960b5a00a584e680296047600a582dd80296198600a58472802960b7e00a580898029601c600a580bd8029602f200a584cb8029604c600a580e481e4a006b0bdd001ac0054006b035f001ac172c006b0539001ac0cec006b0795001ac171c006b052f001ac190c006b02a9001ac2334006b0365001ac004c006b06d3001ac1714006b04ab001ac002c006b0009001ac01a4006b0a37001ac0cb4006b07d5001ac3354006b05c9001ac0294006b0035007cc028401f305f7007cc1f2401f30bff007cc16d401f305ad007cc13e401f305bb007cc16fc01f300e3007cc2b0401f309e9007cc17d401f305f3007cc0c9401f30113007cc146c01f30c31007cc1f0401f30b0d007cc2d0c01f30259007cc0a3401f30cc5007cc333401f308b7007cc0d3c01f30067007cc0434138900e3827c8038e0b9200e380578038e013600e3809a8258a015f04f90057c12ec015f01050057c04e402c9009b866a8026e0fda009b81048026e0242009b838c8026e0346009b80e28026e14860b9c801ec285c007b09bf001ec13e4007b0a37001ec0cb4007b05c9001ec1714007b0037001ec02dc007b0a63001ec039c0fd90033850b800ce0cc20033827c800ce065a00338561800ce180e00338089800ce17f200338600800ce0fda0033809c80592002700150009c002c002700090009c01a40027033b0009c28dc002707950009c171c002705c50009c23fc002700130019c0294006700350019c0284006705f70019c1f24006705b50019c16ec006705bf0019c1984006707f70019c170c006700210019c2b040067067b0561400860bea00218084817ca002707950009c171c0027033b0009c23fc002703690009c00540027000b0009c002400270a370009c29b4002700210009c16c4002707c90009c16d40027009d0009c16ec002705bf0009c1984002707f70009c170c002700130019c330c006707cd0019c04240f950013858b8004e002a0013819d8004e146e001381968004e0b8e001382978004e0faa001382e48004e0b8a0013809f8004e00be001380d88004e002600338065800ce010a07e08010c0cec00430a6d0010c27ac004307950010c171c004308ff0010c00540043035f0010c002c004300090010c28dc0043032d0010c14bc004307d50010c1714004305ad0010c17d4004308eb0010c330c004301090010c08ec00430a170010c24e400430c6b0010c04fc00430113002f4005617ba001580058005600d2001582d7800560b66001582dc800560b7a001583168005610220015819d80056146e00158196800560b960015829c800560f2a001582e3800560a5e00158321800560552001583ea8005614da001582e280056009a00158330800560ff2001582df800560b9a001582dd800560b6a001582d8800560b5a0015800a800860616002183ba8008611fe002185928008611de002182ef80086030e0021840b80086004200338421800ce11d600338661800ce076a003385f8800ce027e00338619800ce006e00338089800ce0cf6003381e5800ce0b320033807181c6a004300690010c16bc004305b30010c16e4004305bd0010c18b4004308110010c1e54004305c70010c0cec004300150010c23fc0043052f0010c1dd4004308ef0010c172c004305390010c190c004302a90010c0c2c00430b250010c00240043004d0010c1984004305bf0010c16ec004305b50010c17dc00430b170010c16c40043000b0010c28dc0043032d0010c1714004300210019c00f4006701090019c17d400670ac10019c2b0c0067013f0019c00dc006701130019c19ec0067003304aa400f60012003d8034800f60676003d8026800f60cc2003d82df800f60b76003d82da800f60bee003d804d800f60b5e003d82d9800f60b72003d82de800f60c5a003d8408800f60f2a003d82e3800f6002a003d847f800f60a5e003d83ba800f611de003d82e5800f60a72003d8321800f60552003d8185800f6164a003d82d8800f60016003d851b800f614da003d82e2800f618f6003d82f9800f60f5e003d8560800f61586003d8619800f60cf6003d807c810f2002b0bdd000ac0024002b0069000ac0cec002b004d000ac1984002b05bf000ac16ec002b05b5000ac17dc002b05b1000ac16bc002b05b3000ac16e4002b05bd000ac1fec002b000b000ac18b4002b0811000ac28dc002b05cb000ac14e4002b0795000ac171c002b003d000ac2cc4002b0925000ac2c94002b08dd000ac0054015f009b0057c02bc01ff0905007fc17cc01ff05a7007fc2a5c0191) (ReplayFast.packedGroup 3 0x69001ec0024007b000b001ec004c007b0035001ec0294007b009d001ec0cec007b0a6d001ec210c007b09eb001ec171c007b052f001ec1f54007b0a37001ec1e54007b0661001ec218c007b07f7001ec1704007b00f7001ec16ec007b05b5001ec2fc4007b05b1001ec31fc007b05ad001ec17d4007b051b001ec00f4198500f785ee803de002600f78330803de0fee00f782e0803de137e00f78432803de002a00f78034803de001200f78005803de006a00f78052803de011a00f7804e803de067600f7851b803de065a00f782e5803de0a7200f783ca803de0b8e00f78297803de0c8600f78154803de0faa00f78536803de01ee00ff8071803fe198600ff82d6803fe0f9a00ff83e5803fe0b62))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4ab0082c28dc020b032d0082c29b4020b09970082c0644020b01950082c066c020b08210082c245c020b09010082c2da4020b04850082c018c020b02450082c273417a50063858b8018e0b8a006383388018e130e0063832a8018e00c60a64807fc0d6c01ff015d007fc1d9c0bc500f781ab803de02b200f784ca803de153a05d6801ec0054007b) (ReplayFast.packedGroup 0 0x20b01130082c1714020b))))
def a20 : List (Nat × Nat) := [(9,0x7101fa0c103c818406202c), (10,0x3880c1038018406202c), (16,0x2fd17443880fd06082c0058028), (25,0xd625d00e2030414208003e81e40e2061028007c038011), (26,0x71018207903080c4058011), (30,0x1ac43880c103c818406202c), (49,0xaa81c409704780e202f010007c014004), (77,0x6b10e2040418208003e81e40e206102d01580a0020), (82,0x2fc87101f80c105701e40e206101880b8038010), (87,0xd621c404001f40f206102b814004001f), (88,0x6b10e2040418208003e81e40d806803080f804001f), (113,0x35887102020c104001f40f2071030814004001f), (123,0xd1065d05c02c015a0a904501e40e2069), (124,0x1ac438817904001f40e806c03080f804001f), (127,0x6b0343830415a0a904e81f40e206d), (129,0x1d58e066890e203041600ad05481f40e206d), (130,0xba41c406082c010007d03c81c40d0061017807c032010)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x37801b800f6065a003d85c4800f60a3e003d85ab800f615fe003d8417800f60a12003d8296800f6183e003d82b3800f6043a003d810f800f605020cc8801bc13e4006f0483001bc1714006f04ab001bc1724006f049b001bc3354006f0899001bc263c006f0997001bc29cc006f006b0305400d606be003581b2800d606d200358649800d609f200358241800d60b8a00358255800d60b920035824d800d619aa003582e3800d60cca0035802c800d619de0035844c800d601aa003580cf800d615ee00358490800d6131e0bbe800fc27ac003f05b5000fc23a4003f05b1000fc028c0be5001585ee8005606760015841a800560b7e001582dd8005600160015864d80056158a001581d380056014603c68005c16d40017000b000ac027c002b0c45000ac028c002b05f7000ac328c0f75000b82f88002e11d2000b86518320200130bdd0004c0cec001305c50004c17240013049b0004c3354001305cb0004c171c001307950004c190c001305390004c14bc001308cd0004c29b400130a370004c1f54001302a90004c0cb4001300690004c16bc001305b30004c16e4001305bd0004c18b4001300090005c002c002b0835000ac17b4002b05bf000ac1fdc002b004d000ac16ec002b0a09000ac16d4002b05b1000ac17dc002b05ad000ac0284002b009d000ac27ac002b03b3000ac0084002b03db000ac13e4002b0015000fc007c006b038d001ac08d4006b0bb7001ac0dec006b0899001ac270c006b0b59001ac2004006b0a41001ac04ac006b08fb001ac1e24006b0a43001ac0314006b0c23001ac064c0dd1001f85ee8007e00d2001f82d78007e0b66001f80058007e0012001f819d8007e119a001f841a8007e0b7e001f82dd8007e0b6a001f82fb8007e14da001f82dc8007e0b7a001f83168007e0bda001f80268007e0142001f81d98007e0b62001f804e8007e13d6001f80108007e07b6001f800a8007e0652001f82e58007e0a72001f83ca8007e0b8e001f82978007e0c86001f81548007e146e001f81968007e0fee001f85048007e09f2001f82f98007e011a001f83ea8007e0656001f84588007e16ee001f865f8007e0bc6001f81928007e06b6001f84d58007e024e001f80e38007e02b2001f807a81bea002b0bdd000ac0cec002b08cd000ac20d4002b05bf000ac16ec002b05b5000ac16c4002b0a6d000ac16e4002b05bd000ac18b4002b05ed000ac0134002b00a1000ac27ac002b009d000ac17cc002b051b000ac210c002b05ad000ac1714002b05cb000ac14e4002b0795000ac171c002b052f000ac190c002b02a9000ac28dc002b032d000ac1fdc002b0a09000ac12ac002b08cb000ac1f54002b0389000ac330c002b0bf1000ac241c002b00ff000ac00dc002b00f7000ac004c002b0015000fc12ec003f010f000fc2984132d0015827c80056162e001582e28005609560015866a800560b920015800a8007e1352001f83948007e0316001f80e08007e1002001f80258007e01d2001f804281bda002b04f9000ac2c5c002b05c5000ac1724002b049b000ac172c002b00c5000ac06b4002b06f7000ac2004002b0087000ac062c12d10013827c8004e19aa001382e48004e0b8a001380298004e032a001380dc8004e130a001384468004e0e52001380d68200200170bdd0005c0024001700690005c16bc001705b30005c16e4001705bd0005c18b4001708110005c0cec00170a370005c0cb4001705cb0005c14e4001707950005c171c0017052f0005c190c001702a90005c1f5400170a6d0005c1724001705c50005c002c002700150009c004c003f0a09000fc1fdc003f07fd000fc1984003f07f9000fc16fc003f05cf000fc16ec003f05b5000fc16c4003f05f7000fc16b4003f0b17000fc0284003f009d000fc0234003f08eb000fc330c003f09eb000fc210c003f05f3000fc0084003f05f5000fc2fc4003f051b000fc007c006b0053001ac051c006b01b9001ac073c006b0901001ac240c006b0877001ac29bc006b0b31001ac1754006b00ff001ac2454006b07a9001ac1e8c006b0317001ac24f4006b0769001ac28440799001f85ee8007e0b96001f819d8007e0a72001f83ca8007e0b8e001f82978007e0c86001f81548007e146e001f81968007e1412001f83fb8007e0cc2001f82df8007e0b76001f82da8007e0b62001f85368007e0142001f84f58007e013a001f82f98007e0a36001f84838007e0b8a001f801b8007e011a001f82de8007e0c5a001f84088007e0ff2001f82e78007e0faa001f82e48007e003e00358480800d6036a003580e5800d6178e00358537800d61662003582ea800d601fe0035827f808fa003f0bdd000fc0cec003f0a37000fc0cb4003f0b69000fc29e4003f0a6d000fc172c003f0539000fc1e54003f05c7000fc14bc003f0643000fc0aa4003f0a09000fc1fdc003f07fb000fc0284003f07fd000fc1984003f05bf000fc16ec003f05b5000fc16c4003f05ad000fc2734003f0bd3000fc27ac003f009d000fc17cc003f008d000fc2c5c003f07d5000fc1724003f05c5000fc1e8c003f0903000fc25bc003f0bcd000fc1e94003f0087000fc007c006b0485001ac0314006b0839001ac1764006b0851001ac29bc006b0249001ac03f4006b0b31001ac2894006b0a9d01e44004e002a001380058004e0012001380348004e0b5e001382d98004e0b72001382de8004e06760013851b8004e065a001382e38004e0a5e001383ea8004e14da001382e58004e0b8a001382558004e00260035801a800f613d6003d8421800f60b4e003d8052800f6007a010582df804160b76010582da804160b620105863f804160b5a010582fa804160a36010584758041619860105811d80416120e010584728041602260105807b80416020a011182e0804460746011181bb804460fee011184e68044617a6011180838044612ce0111835d804460e1a011180298044603160111827e8044614f209e08083c0644020f01950083c245c020f09010083c12141799) (ReplayFast.packedGroup 3 0x3b80c8800ee0c16003b824c800ee00d6003b8435800ee0e72003b81aa800ee0076004b862c8012e1682004b83e08012e02ba063a801ec2ad4007b04f9001ec1714007b04ab001ec1724007b049b001ec3354007b05cb001ec171c007b01c1001ec0724007b0609001ec2244007b0b87001ec265c007b066d001ec0cbc007b0499001ec125c007b0451001ec02b4007b0771001ec3394007b05db001ec0aec007b0ad3001ec07ec0d51003785ee800de06d2003782e5800de0a76003781b2800de06be00378004800de067600378337800de0b8e003782e2800de14160037864d800de158a0037812a800de003e003782dd800de0b7e00378649800de006a00378650800de071600378038800de0592))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4b81b28012e06be004b866a8012e0872004b86398012e189e004b80fe8012e0572004b84c081aaa007b02bb001ec2b4c15c9003b82df800ee006a003b827c800ee0906003b82e2800ee0956003b81af800ee0676003b82e4800ee0936003b866a800ee0666003b804e800ee00e2003b85a8800ee007a003b83c4800ee0e8a003b84c7800ee132e) (ReplayFast.packedGroup 0 0x12e1946004b84308012e06d2))))
def a21 : List (Nat × Nat) := [(4,0xe2030406202c), (5,0x32f07101800ae05681c4062010), (9,0x357871023e0e004001f40f206c030008003e019), (10,0xe203801800ad0388180062010), (15,0x19781800a804801c4062010), (26,0x1ac43880e106002000fa079038810403a019), (27,0x7101c20b805782b410007d03c81c406202c00f0074032010), (29,0x3449a1c3880e106002b815a0a004001f40f207101880a403a019), (30,0x7083241600ad050027c12208a), (37,0x35887101c20c806002c015a0a004f82440fa07903881b808002f01600a003a019), (131,0x1c08d5e5540bc81840b0037017808003e019)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x44f0020c16ec00830a2102df400de00120037800a800de0016003782dd800de0b7e00378330800de0fee0037801b8010603c6004180f0801060b82004185108170a006f0009001bc002c006f05b7001bc16ec006f05bf001bc1984006f07f7001bc0104006f003702e040106001200418005801060b76004182df801060cc2004183fb801060b960041829d801060906004182e2801060956004181af801060676004182e48010609360041866a801061442004182e180106030e00418025801060082004980248018600c2008783e28021e02b2008783c58021e0326008780ef8021e034a008780358021e09f6008783058021e065e008782768021e013a008780468021e0df60087807a8021e0f82008781708021e010e082e804ec0eec013b0ca3021b4021e17ba008782e58021e0b92008781448021e0516008781a98021e0a760087819d8021e0b8e008783478021e15c6008785a88021e07f2008785538021e13020087810981b62010b0bdd0042c14ec010b09ed0042c2714010b02590345401ae17ba006b82e4801ae0b8a006b8069801ae184a006b8432801ae0cc2006b82e5801ae0a76006b866a801ae1052006b8395801ae10d6006b81b3801ae018a006b81aa801ae1102006b84f6801ae0636006b8392801ae069a006b8362801ae0a52006b82bd801ae0d16006b812c8271200c30bdd0030c0cec00c305cb0030c171c00c300610035c2d4400d705310035c146c00d70ccf0035c095c00d7080f0035c0b5c00d702dd0035c27b400d706410035c0b3c0d2900618651801860576006181fc80186046e0061801e8018604020ac88024c1714009306610024c1fdc00930a210024c170c009301870024c0d7c0093033b0024c0ccc0093009d0024c2d44009303ff0024c08dc009300430024c012400c301df0030c1e2c00c304510030c0aec00c3003d0030c08041591004985ee801260b8a004982e48012601a600498432801260cc2004982e5801260b8e004986128012610e60049843580126069e004981aa801261102004985538012603f60049810182dca008705c50021c12ac008705c90021c126c00870cd50021c13ec0087074d0021c12640c15004185ee80106001200418005801060b76004182df801060cc2004183fb801061442004182e18010600960041819d801060b96004185628010604aa0041865080106071600418038801060082004380218012606ba004980b080126100e07c28021c1714008705bf0021c1984008707f70021c2884008705c30021c061c008705c90021c034c0087006b03954010617ba004185628010610c200418330801060fee00418510801060b860041802580106186e004182e58010604aa004182e280106030e004182558010619aa004182e480106039a004180e88010603aa004180eb8010603be004183a6801060d760041838580106131e00418250801060092004180208010e0f32004385188010e0636004381e18010e05c20be48020c1714008305c90020c034c008304ab0020c0cb4008300430020c010400c30b890030c1c5c00c308710030c0c5400c300610042c33940ca9006b8038801ae0b96006b812a801ae1416006b82e2801ae0b7e006b8330801ae0fee006b8510801ae0b86006b80c3801ae0a76006b8255801ae0676006b82e4801ae0b8e006b80d9801ae018a006b84c7801ae0d76006b80d2801ae00b2006b8196801ae1712006b828f801ae168a006b85ab801ae105e006b8668801ae06b6006b83e0801ae0d0a006b84de81f0a00b30191002cc064c00b30483002cc171400b305c9002cc126c00b30cd5002cc244400b306e9002cc247400b307ed002cc132c0c15004b82e28012e030e004b82e48012e01a6004b84328012e0cc2004b82418012e0956004b866a8012e00b2004b86778012e16de004b85e28012e033e004b80ec8012e1052004b86108012e148a004b80d981fb2007705c5001dc061c007704ab001dc0774007701a5001dc03640077074d04354002e17ba000b819d8002e0016003b864d800ee158a001e801bc2f74006f0009001bc171c006f0037001dc14c40077003b0025c16fc009705bb0025c002c00970ac5000f400ee17ba003b82e2800ee0b8e003b801b800ee04f6003b813e800ee0a62003b8292800ee06d2003b82e5800ee0a76003b81b2800ee06be003b8004800ee0676003b8649800ee006a003b801d8012e158a004b812a8012e16ae004b835a8012e1942004b84178012e0c9e004b81ad8012e06ba004b866b8012e00e2004b81e18012e078a004b81a98012e182a09bc801dc002400770035001dc1f1c007705c7001dc00dc00770531001dc0d7c0077000b001dc31fc00770b51001dc16ec007709df001dc08dc0077003b0025400de09f200378241800de0012003782e2800de0b920037824d800de19aa003782e5800de0b8e0037801b801ae0016006b82dd801ae0b7e006b803580216065a008584e1802161132008583f680216131e00858095802161482008583cf8021614860085806280216173a008580c981ba200d7035f0035c0d9400d703690035c002400d700370035c002c00d705bb0035c16fc00d70c930035c27e400d700350035c0cec00d705cb0035c172400d705c70035c00ec00d7004b0035c2d4400d7038b0035c146c00d702c90035c01ac010b06990042c2dcc010b0a490042c084c010b00690042c0a2c12f9006b819d801ae0a36006b8029801ae13f2006b82e5801ae0b92006b82e3801ae0b8a006b8312801ae150e006b836b801ae190a006b8034801ae12fa006b8145801ae051a006b82c0801ae050606c68034c2f7400d3051b0034c27e400d305cb0034c14ec00d3066f0034c171c00d305c50034c31c400d305030034c2a6c00d30ae30034c1a5c00d307690034c0a041991005382e58014e0a76005382e38014e0a020053812b8014e16e60053828881922009700090025c0cec00970ca30025c10dc009703f90025c02340097004b0029c0aec00a7003d0029c08041591) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x6186128018610e6006183958018610d6006181a78018609be006180618018602a20061803280186131e0061835d801860336006180ce801860dfe006185b080186063a0061819181a62000f00090003c0ec4000f02370003c1714000f01870003c1724000f00d30003c1ef4000f05af0003c0124000f05bb0003c16fc000f033b0003c3284000f02050003c2e24000f00710003c010c000f0af90003c0d0c000f02bb0003c0acc000f044b0003c1f0c000f078b0003c0454000f00070030c077c00c301a10030c1cbc00c30c250030c037c10d50049819d801260b6a004982f8801260b620049862b801261936086c8020c1ef4008305af0020c0024008300a70020c0784008305f10020c11340083) (ReplayFast.packedGroup 2 0x1cc0184007301d3001cc0754007301df001cc1e2c007307c5001cc0aec007301f3001cc267400730a81001cc1ab4007300b3001cc0c7400730aa5001cc00e400cb0a650032c0c5400cb0079032a4018613fa006182e280186030e006182e48018601a600618432801860cc200618255801860b96))))
def a22 : List (Nat × Nat) := [(3,0x7101c20af056027c10007f03c81c40800310160064028010), (5,0x19783880c005681c4062010), (27,0x71015a079038818006202c00f0074032010), (28,0x1d58e066b132f95503880e105c02c01520a004f824410007f03c81d80e206e03200f807603801b80c805e019), (29,0x35887102e20fd05802bc15a08003f81e40e2066), (32,0x1c407e82b0102079038818006202c), (33,0xe202000f20760388194052014), (36,0x1978c6a1c406002b00e2031), (37,0xd621c406002000fe079038810403a019), (41,0xe203781600ad052028013e08b), (44,0x35887102f205a02c00e00620290100074034019), (52,0xe203fc1f80f006f02e01600ad054823410c085), (53,0xd621c40bf04701fa0b005682000fe076038819003a014), (66,0x3f41cc0e405d82c015a0a4), (78,0xe2030015c0ad02000b8050010)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1656 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1656 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1656 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1656 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1656 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1656 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1656 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1656 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1656 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1656 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1656 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1656 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1656 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1656 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1656 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1656 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1656 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1656 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1656 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1656 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1656 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1656 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1656 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1656 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1656 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1656 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1656 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1656 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1656 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1656 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1656 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1656 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1656 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1656 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1656 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1656 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1656 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1656 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1656 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1656 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1656 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1656 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1656 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1656 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1656 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1656 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1656 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1656 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1656 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1656 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1656 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1656 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1656 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1656 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1656 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1656 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1656 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1656 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1656 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1656 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1656 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1656 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1656 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1656 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1656 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1656 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1656 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1656 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1656 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1656 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1656 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1656 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1656 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1656 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1656 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1656 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1656 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1656 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1656 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1656 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1656 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1656 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1656 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1656 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1656 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1656 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1656 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1656 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1656 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1656 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1656 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1656 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1656 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1656 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1656 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1656 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1656 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1656 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1656 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1656 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1656 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1656 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1656 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1656 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1656 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1656 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1656 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1656 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1656 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1656 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1656 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1656 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1656 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1656 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1656 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1656 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1656 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1656 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1656 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1656 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1656 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1656 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1656 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1656 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1656 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1656 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1656 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1656 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1656 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1656 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1656 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1656 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1656 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1656 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1656 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1656 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1656 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<1656 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<1656 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<1656 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<1656 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<1656 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 64, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<1656 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg143 : ∀ i : Fin 64, outRef (9152+i.val)%2≠0 → outRef (9152+i.val)/2<1656 ∧ newAt (outRef (9152+i.val)/2)=(9152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg144 : ∀ i : Fin 64, outRef (9216+i.val)%2≠0 → outRef (9216+i.val)/2<1656 ∧ newAt (outRef (9216+i.val)/2)=(9216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg145 : ∀ i : Fin 31, outRef (9280+i.val)%2≠0 → outRef (9280+i.val)/2<1656 ∧ newAt (outRef (9280+i.val)/2)=(9280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<9311) : outRef i%2≠0 → outRef i/2<1656 ∧ newAt (outRef i/2)=i := by
  by_cases he0_73 : i<4672
  · by_cases he0_36 : i<2304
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
        · by_cases he27_31 : i<1984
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
              · have h := routePg30 ⟨i-1920,by omega⟩
                rw [show 1920+(i-1920)=i by omega] at h
                exact h
          · by_cases he31_33 : i<2112
            · by_cases he31_32 : i<2048
              · have h := routePg31 ⟨i-1984,by omega⟩
                rw [show 1984+(i-1984)=i by omega] at h
                exact h
              · have h := routePg32 ⟨i-2048,by omega⟩
                rw [show 2048+(i-2048)=i by omega] at h
                exact h
            · by_cases he33_34 : i<2176
              · have h := routePg33 ⟨i-2112,by omega⟩
                rw [show 2112+(i-2112)=i by omega] at h
                exact h
              · by_cases he34_35 : i<2240
                · have h := routePg34 ⟨i-2176,by omega⟩
                  rw [show 2176+(i-2176)=i by omega] at h
                  exact h
                · have h := routePg35 ⟨i-2240,by omega⟩
                  rw [show 2240+(i-2240)=i by omega] at h
                  exact h
    · by_cases he36_54 : i<3456
      · by_cases he36_45 : i<2880
        · by_cases he36_40 : i<2560
          · by_cases he36_38 : i<2432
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
              · have h := routePg39 ⟨i-2496,by omega⟩
                rw [show 2496+(i-2496)=i by omega] at h
                exact h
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
        · by_cases he45_49 : i<3136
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
              · have h := routePg48 ⟨i-3072,by omega⟩
                rw [show 3072+(i-3072)=i by omega] at h
                exact h
          · by_cases he49_51 : i<3264
            · by_cases he49_50 : i<3200
              · have h := routePg49 ⟨i-3136,by omega⟩
                rw [show 3136+(i-3136)=i by omega] at h
                exact h
              · have h := routePg50 ⟨i-3200,by omega⟩
                rw [show 3200+(i-3200)=i by omega] at h
                exact h
            · by_cases he51_52 : i<3328
              · have h := routePg51 ⟨i-3264,by omega⟩
                rw [show 3264+(i-3264)=i by omega] at h
                exact h
              · by_cases he52_53 : i<3392
                · have h := routePg52 ⟨i-3328,by omega⟩
                  rw [show 3328+(i-3328)=i by omega] at h
                  exact h
                · have h := routePg53 ⟨i-3392,by omega⟩
                  rw [show 3392+(i-3392)=i by omega] at h
                  exact h
      · by_cases he54_63 : i<4032
        · by_cases he54_58 : i<3712
          · by_cases he54_56 : i<3584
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
              · have h := routePg57 ⟨i-3648,by omega⟩
                rw [show 3648+(i-3648)=i by omega] at h
                exact h
          · by_cases he58_60 : i<3840
            · by_cases he58_59 : i<3776
              · have h := routePg58 ⟨i-3712,by omega⟩
                rw [show 3712+(i-3712)=i by omega] at h
                exact h
              · have h := routePg59 ⟨i-3776,by omega⟩
                rw [show 3776+(i-3776)=i by omega] at h
                exact h
            · by_cases he60_61 : i<3904
              · have h := routePg60 ⟨i-3840,by omega⟩
                rw [show 3840+(i-3840)=i by omega] at h
                exact h
              · by_cases he61_62 : i<3968
                · have h := routePg61 ⟨i-3904,by omega⟩
                  rw [show 3904+(i-3904)=i by omega] at h
                  exact h
                · have h := routePg62 ⟨i-3968,by omega⟩
                  rw [show 3968+(i-3968)=i by omega] at h
                  exact h
        · by_cases he63_68 : i<4352
          · by_cases he63_65 : i<4160
            · by_cases he63_64 : i<4096
              · have h := routePg63 ⟨i-4032,by omega⟩
                rw [show 4032+(i-4032)=i by omega] at h
                exact h
              · have h := routePg64 ⟨i-4096,by omega⟩
                rw [show 4096+(i-4096)=i by omega] at h
                exact h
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
          · by_cases he68_70 : i<4480
            · by_cases he68_69 : i<4416
              · have h := routePg68 ⟨i-4352,by omega⟩
                rw [show 4352+(i-4352)=i by omega] at h
                exact h
              · have h := routePg69 ⟨i-4416,by omega⟩
                rw [show 4416+(i-4416)=i by omega] at h
                exact h
            · by_cases he70_71 : i<4544
              · have h := routePg70 ⟨i-4480,by omega⟩
                rw [show 4480+(i-4480)=i by omega] at h
                exact h
              · by_cases he71_72 : i<4608
                · have h := routePg71 ⟨i-4544,by omega⟩
                  rw [show 4544+(i-4544)=i by omega] at h
                  exact h
                · have h := routePg72 ⟨i-4608,by omega⟩
                  rw [show 4608+(i-4608)=i by omega] at h
                  exact h
  · by_cases he73_109 : i<6976
    · by_cases he73_91 : i<5824
      · by_cases he73_82 : i<5248
        · by_cases he73_77 : i<4928
          · by_cases he73_75 : i<4800
            · by_cases he73_74 : i<4736
              · have h := routePg73 ⟨i-4672,by omega⟩
                rw [show 4672+(i-4672)=i by omega] at h
                exact h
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
              · by_cases he80_81 : i<5184
                · have h := routePg80 ⟨i-5120,by omega⟩
                  rw [show 5120+(i-5120)=i by omega] at h
                  exact h
                · have h := routePg81 ⟨i-5184,by omega⟩
                  rw [show 5184+(i-5184)=i by omega] at h
                  exact h
        · by_cases he82_86 : i<5504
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
      · by_cases he91_100 : i<6400
        · by_cases he91_95 : i<6080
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
              · have h := routePg94 ⟨i-6016,by omega⟩
                rw [show 6016+(i-6016)=i by omega] at h
                exact h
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
              · by_cases he98_99 : i<6336
                · have h := routePg98 ⟨i-6272,by omega⟩
                  rw [show 6272+(i-6272)=i by omega] at h
                  exact h
                · have h := routePg99 ⟨i-6336,by omega⟩
                  rw [show 6336+(i-6336)=i by omega] at h
                  exact h
        · by_cases he100_104 : i<6656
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
              · have h := routePg103 ⟨i-6592,by omega⟩
                rw [show 6592+(i-6592)=i by omega] at h
                exact h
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
    · by_cases he109_127 : i<8128
      · by_cases he109_118 : i<7552
        · by_cases he109_113 : i<7232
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
        · by_cases he118_122 : i<7808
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
              · have h := routePg121 ⟨i-7744,by omega⟩
                rw [show 7744+(i-7744)=i by omega] at h
                exact h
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
      · by_cases he127_136 : i<8704
        · by_cases he127_131 : i<8384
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
              · have h := routePg130 ⟨i-8320,by omega⟩
                rw [show 8320+(i-8320)=i by omega] at h
                exact h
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
              · by_cases he134_135 : i<8640
                · have h := routePg134 ⟨i-8576,by omega⟩
                  rw [show 8576+(i-8576)=i by omega] at h
                  exact h
                · have h := routePg135 ⟨i-8640,by omega⟩
                  rw [show 8640+(i-8640)=i by omega] at h
                  exact h
        · by_cases he136_141 : i<9024
          · by_cases he136_138 : i<8832
            · by_cases he136_137 : i<8768
              · have h := routePg136 ⟨i-8704,by omega⟩
                rw [show 8704+(i-8704)=i by omega] at h
                exact h
              · have h := routePg137 ⟨i-8768,by omega⟩
                rw [show 8768+(i-8768)=i by omega] at h
                exact h
            · by_cases he138_139 : i<8896
              · have h := routePg138 ⟨i-8832,by omega⟩
                rw [show 8832+(i-8832)=i by omega] at h
                exact h
              · by_cases he139_140 : i<8960
                · have h := routePg139 ⟨i-8896,by omega⟩
                  rw [show 8896+(i-8896)=i by omega] at h
                  exact h
                · have h := routePg140 ⟨i-8960,by omega⟩
                  rw [show 8960+(i-8960)=i by omega] at h
                  exact h
          · by_cases he141_143 : i<9152
            · by_cases he141_142 : i<9088
              · have h := routePg141 ⟨i-9024,by omega⟩
                rw [show 9024+(i-9024)=i by omega] at h
                exact h
              · have h := routePg142 ⟨i-9088,by omega⟩
                rw [show 9088+(i-9088)=i by omega] at h
                exact h
            · by_cases he143_144 : i<9216
              · have h := routePg143 ⟨i-9152,by omega⟩
                rw [show 9152+(i-9152)=i by omega] at h
                exact h
              · by_cases he144_145 : i<9280
                · have h := routePg144 ⟨i-9216,by omega⟩
                  rw [show 9216+(i-9216)=i by omega] at h
                  exact h
                · have h := routePg145 ⟨i-9280,by omega⟩
                  rw [show 9280+(i-9280)=i by omega] at h
                  exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<9311 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<9311 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<9311 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<9311 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<9311 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<9311 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<9311 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<9311 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<9311 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<9311 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<9311 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<9311 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<9311 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<9311 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<9311 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<9311 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<9311 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<9311 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<9311 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<9311 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<9311 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<9311 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<9311 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<9311 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<9311 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 56, newAt (1600+i.val)<9311 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1656) : newAt i<9311 → wantedMask (newAt i)=get4 s23 i := by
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
  · by_cases he13_19 : i<1216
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
    · by_cases he19_22 : i<1408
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

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
