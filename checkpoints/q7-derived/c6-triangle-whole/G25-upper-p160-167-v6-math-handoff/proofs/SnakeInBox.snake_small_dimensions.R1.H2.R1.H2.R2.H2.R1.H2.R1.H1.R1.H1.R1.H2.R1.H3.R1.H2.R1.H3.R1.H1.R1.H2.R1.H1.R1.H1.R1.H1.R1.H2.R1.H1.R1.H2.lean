import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
  let v : Nat := (if page < 17 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0xa67297b15dd28f0ded2900dea99a44701f0444c1ef44441ee4440b8c3530b1b2c68e3c2d18b453450d132bfa97838ec9e615909ec27ac56530d0569353496730b436a0da436730b83660b909610b8c2e527789ef07889e327809df077856e07101bf0d103420cc42f20ba411206b81ac else 0x7e9960657c1630589940057993a64e193364ca9dda75e9cda70a9b3a67e992a5fa9693b314473c4cecf39593f73948e664ff8e544fc140657f0e5e4fd97004ff55d2a75a9cca6c8c0049c4c424a64c3d5c0e9cba6c699da5f09a526990f3270112057fd22e4ce93e61fcd2084c669b0) else (if page < 3 then 0x506141950694326b7542d6b5da1f6895a24688dc56494525049792574969259a7a69d8a74298139fdac83a48e7e6b25ac435c4d6e35f4d7b6e1cbc42f58bc366e59b62f08bd066adaae66c19af68319a9a6d45451539acc1615aac0e14384674838167299c9a73a9b40be42f60bd5939 else 0x7b79edd627d8a062b9bf16285bf262ddc9e6fd1bf9727dca2734ea2ca8aea29a886a0fa7b69e3a7729d4a6ea9a7a666a2aa8a29eca78a9dba74e9b95c7171e5cadb8e5ca972f6e45c5ba89e9eba76a9d2a6e2997a60db7ea559610586d60f586961d7106a1ea8329eaa7469b7a65941b)) else (if page < 6 then (if page < 5 then 0x81165e081125dd810e54c7c8e5427c7e541884e1bf86fa1dd877219f87c21ef86ae1d28bae2b28f3a03280be02e80b602c8f1a02b7ebdfb37eca2e78ab1fad8bc5f0d8ba1f0b7c2a2e58b91f097eb1f9e7e81f9b85221428505ef2805201382ea0b482f20b58005fab7e99fa578ddedf else 0x655d857616190a64267b591fa65891ea48999766dd995248d998247d92166569d3248899723b45b256ca5ce973e5cde3d58f4d7395cf65e98f522d056715a6589d624589a2fb8bd62f88bd22498922229895a25588b6241856e15a9796548952a51c833651b977e5de946a0479792046) else (if page < 7 then 0x928249fa2468caa2328e2a3a64569116878a2da45291128758e7a3a88e763a38e6e3a5a10628389f227b89fa2818a0227a89f613b69c1ae96bddae56bd1af36bd9af56bbdaf2a036809a022050813e857813604ca1528537f11fc3a01e8057f067fe9ff68237c9e81ba0699536569959 else 0x4a8126044b90cb3fb8d803124bdb281497820f458b11003860bf01ff05a67e79fa28fea3fe903a41693e9ef67be9efe8eaa3b292da3ae8efa4ba7669dca765a392774a4f26f19bce6fca3368ce99c289b98ba63798fe63698b263c98ee5c096fe84b96fa84fa13a8a0a34e89ea2868f3))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x36e8d9f3674d983654d8d332ccc8331ccc63310cc33300ca43284c9c3200c752ad4aab2aa4a912a10a6e29b0a652980a3f286088f61da7f864b1cf773d1cd97355cbc7291c767191c5c7141c4270a1bfd6ed9b9e6e49b7f6db1b4d6c59a2667719c465c57fd5e4167f553553350e9360 else 0x6075814604d812604180c602d80a60258066015804600d80260017fe5a616975a596825a0157355b956955a15675595564558954f4e5538c4e2d3894e213874e193844e0d3794da92dc46b11aa46811994655194464d192464518f461117b4074deb37a0de73798de4378cddf3728dc2) else (if page < 11 then 0x2365b4335a577b35a13455ba0d635b9d23b2e80bb848e95d02eb923125dd0ca25b09724310970430954955190b8053d031406100e403496804e496204e096021fc86f0dac33f0cbc1e307041ad069815104e811f04501b003f6a5968099fd67cd9df65d182a60a58286089821608181f else 0x8ad62b9948a7318ae25219caa2b794826be9af26b99479e89945de698ac1e688ab604980ce0308072009801e0047c39efa7be1ee57b8dee07b6de8a79a9e4b78fdee97901e326d29c2072d1ca84a7d29d715dc5544b10c5653594c652dc5a4161c40415dc1b705ca042809b6365148db)) else (if page < 14 then (if page < 13 then 0x52d8f7443a17b052ed9aca44e93a97ba5eda4a2925955a91c9556523a062817a05a91ba43e90b8f763dfa38e85a8f7a859a37e3018c028cba09a2ffa31e2bda0528b8a04e812a3228b5a2c5e2890ea61d908e43998726179d0a38996ca3719cba38896c66d68dfa5aa9b5629f8b02526 else 0x5494056f93ce4c491c861c56e06fb5b246d81aa52ba5c2f7055b846cf1a087275c54714c0656699ccc73498749f058156a367405b926d2571dcf373a6a61a982a58a95ea56a952a53a94aa51a942a4fa93aa4da93004284924b20a8670730162229e96880a1349892fc93dea0e53da) else (if page < 15 then 0x88b96a7465d6884e35a205f91c04a9762bb2acd1d22b85bda608d8357ea9ec1803de6384c403a743207e3c494a281543c38235d3273214438da542352997630025ad2817205d5eeea5a5074bc8213005038c23eda145ff37f7ded0214c013004486c21ac869217c85d216486600a001a else (if page < 16 then 0xa0be30e7d442a06dc23e98faa8618fadf2f847e120918a4d87e51f3f7cba0567cb5f35935a4da9a6669d9c7df579ec60fc83c20f18431ed59596567a18e093823e504749e8e773c94487a9409732283c4a9916195d9005e942d62e8a3e285508a00d027e6c15d0608a80c52252771cfc else 0xec0cd4141cf726be429541bc2980a503f5595d658599041208357b1128c50114014c852f44ff146839209602518378ab70ebde80793a6197d4e642990e2dc937025e9f0a0699f0e7c49f1e646a3ee78c917e3027ad253b82a1ff597560ac9c79b938efe7aea3c278b9e4278d5a8230f))))) else (if page < 26 then (if page < 21 then (if page < 19 then (if page < 18 then 0x9a7e4db7c7a3ac94f1e6581ed8d78081e77893e2388074f2209ae1cc88e557c55edb5e5a843100654cb32a6dec09b3e6ce7b25eca7b2dfee9cea3c27b0dec2a2bdaf83b2d23e2bd8b7c35848ec5d514b189623aa2434d650dd9ed60eed7b4094800416b52ef0af440e6e9176e5d95762 else 0x5c824d72f524d987a5f308651eab6ca1abe39e11c94f3d872669daa66825a0a4c511ca6fb1b8561cd6e257013d066a1b256ef59e75a2568a6c727639cb585a81b1ea77c4959079b10e54355bb709b83b350f8bb15ca506b2be03240c84325068019f441127c429d0a649fcf6739a2631) else (if page < 20 then 0x8635abc9c5de7c8a11c9986250ec700c514688494c41f653e0b0ea5e00048e85c7dc358880cc981991d444911237bf8cd66a6dbc00abd7456fadabf525c0cb44e99846615be26b448e58da1c34822ea62215e0227a1540202008ed2271b17239dcada9946b67a59b1d6b01abb903a6f6 else 0x504572c23ec4c24921a1d887ce88921e6ee436db672c1e61860e56047399c9260b503b293ccfb3190a2e6039c8c560906814b8e2f211051726f544400f4bbc141545524d50d214d42b53e3005f43508455e8d0804fc96ff12fd5f505e44e72eb52463d54e2c5c5032e48de25c5870159)) else (if page < 23 then (if page < 22 then 0x6adc16c9c21eaaa4597df5b31ea959666c993fe73b7af83d66d421b970a9cb58c4a28950a094e13ea8bd39ecd3a0ae1931029a0ec5244f50793d22a5f8d22b44c270b5ea5ad09575c0809fd07030389a830213d348fcc06130c9b1483025b5cc89a9666176c6ee0b3181f507941e14bc else 0xa0b4fbd45b9417225c8961355ad487f5d107ec015c0d749945f619fe1a5980760611982bada06388cd023328de9402d00c360d7869d9dc0c532e49692c1f7599161879581ced8a89caf82b57f448a583b5445aea2dec29f39e8d7286e1fe058e5755595682c84790dc43d137726a9c29) else (if page < 24 then 0x6ac80a85ea949259114a0142cb047e1cd7349494ac6aa5c31437dc4b88ec9696ee57845449e663f5606f3ea23103eed0a53f98fa9842924c9731b595d802b409b5e8c482983623c62d257d1c9b9a6816446692166ffe3c496bdade23e8bfa4f6e06d99855a0a4558916d440815059382 else (if page < 25 then 0x63713f935155eb64895aa83be0d974a826a8a0a2017455d198519f32769e8bc7436062a2ac062775df9876b1d3376add6b38720ea3f9e0e72af8df24e38ab455ddd207addf9775b5eb59e6e05475bdd5e21b9d6e73f95ed7fd816d650cf108b222db7d7df3d828200e6bed48b5eb979b else 0x488d42b392245a436a1927bf50e22f4e5d76aea090610e18a625e1fb7b3cb2b4845bcf73421a87219e593850cf460b15446f4e44c023484d0c6d0d75030540392815338fdf38485c9c97c5e4ce613646b3f4cfd62e361d88214fd13ed1d3a3f521b63ef89bb863a70671ba1b174622c6)))) else (if page < 30 then (if page < 28 then (if page < 27 then 0x43b5f7e826426487502ab3045adb748aa5b6efe1d78b4690a3f4242607d9c2c7f5e00a02252283059a183dd49c25010b382eed45d2bdc29c7734b51866d62f14e42aa14a92130ab16ec704dd90779637c0acd0f789143d93911cea6b3924b2e8413e49256349859db2303c36377a542a else 0x78547dc86a639c5c913e22e649a12d3dc1014e14b05135dec5f50fa154d186e548984454a5528891c632741524a49168d0285d8d1637590d80de57d518d5dc27fdb5878061905b6a7c8827dd9748b16185ff1c9a60b9c11a19025380a22658a9e5fe6d385048b81b3a3d2948c4635837) else (if page < 29 then 0xa2ba673757e53a8a55e1ea22a2fe98ae896729a908a22e4a3a25e8c199b649ca2aa90730666f4972554ea9a15214b122536c812c37f1a01f7280d129e3a1c48ef5e5218498a22f142eb2f1a25f838a61b39326d956ccd743f6025a9b94fbc597975a701d8905e4a24b878e22c7720255 else 0x3f4a0db7ab50f97931dc0515dc23567a4985191e6f9ad547a7d156cb7f380a17594c016f861c9703a2598935d9277c194f784e13077e27469c0678586b9dd898d27a0741a51d759234a9e7e04048d1d6077aa4c59331e1698e60a2879a874876e450821e24382120a18e9c0359ae2287)) else (if page < 32 then (if page < 31 then 0xed1a4993758e1634df5663797d669e97bd49cda7778495ee7afddbf94fdd39522178789a551c8f94262895223396a58ec9d48e3e7124c6d7116a4ba9292583599ca14a540e73fbc0f3748662476794847b5cfd97411e5779d9eb6795a143755a299904dfbe3ed408603c40ef75151f8 else 0x6d19bbe6f7a0d76f91ba671be24069f978295926da2cfa1f56f75751841017c96456f253ba0e45e45c9c39015ad51895a194b66db39e4200152d5d1786889848cc25448517524191ce47c094c784f1be088be6d83511ab06b2816b89b1c276b06011263c3ac54a9bcd7e249816aa0c48) else (if page < 33 then 0x4345c1e482e0dc872923603a5fde66ba0525f4a12c23f087c6a10cff8b8890635a8cfd0a45da679817ac59c23dc76816fe0ac1676742dd9d07a5d9c495652aa0ba5f25fcd7f27aa12397dcd9495fedf339d1d7c629361a2756dad539b179a9df926f7400fe13e9c8cd514869f5f22133 else (if page < 34 then 0x18863768dd66356351bd7010d70d7bbe359169ceec59ee1d67d18ff00bf53f161c248e0a7a199764e1914868d6b8f88dd419824c297ed8d277f1c2e53c18c262f28436f3112f02a573433e69148e65be93f5ddfe5e0e3db51c521c4879175488121f8d757ca630d44b6091ca38dde1c8 else 0xa9ada072d1d9838780cdc2e4803e2e45d9f3fd183f2b1567c838416a7a4e0605c1a00b))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 17 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x1d9dbb4a6e04c400656f495e12148a9dbc48bc0fd6c912b57e70fae7ba450e7dfe1e5998cfa68bc0e518605a315944d787f1cfaa7560ba53f61224848170c1410fd909021fc0ef4317018a1d58c58db287f40db4445a30017d6552c284f4403556048c1a405d64fab4030fa83e9c856 else 0xaaf6abdaaf42a543ceabdaaf6abd9f2eabd182c0498c5eabd8015f7e7539d69521828f43dd0058045d4180d233b0aa52317dda2128b45b0c5bb60033e94ce95348e08403c0007f4cc1f400860a5d982b4887e29380e1a2e68bcfa961c627d3fb5ef47cd5687878622554a9f6587362f9) else (if page < 3 then 0x40117e8aaf6abdaaf6abd403aabdaaf6abd48c990eaaf6abdaaf6abdaaf6abd75deabdaaf6234aaf49cbaaf44af3e55d70aaf6abd2f30b813f6a0f37731c12aaf6abdaaf4b38aaf6abdaaf6036aaf6abdaaf42baaaf620d8eca04d7a2d8e56426abdaaf6abdaaf4fd6aaf50137566abd else 0x7c06abd750c263772eabd7466abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abd0c66abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abd7729d48aaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abd58e6abdaaf6abdaaf6abdaaf6abdaaf6abd826aabdaaf6abdaaf6abd)) else (if page < 6 then (if page < 5 then 0xaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abd756aabd755e485aaf404daaf6abdaaf4144aaf6abdaaf6abd else 0xaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abd) else (if page < 7 then 0xaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abd else 0xaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abd978eabdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abd))) else (if page < 12 then (if page < 10 then (if page < 9 then 0xaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abd else 0xaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abd) else (if page < 11 then 0xaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abd else 0xaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abd)) else (if page < 14 then (if page < 13 then 0xaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abd else 0xaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abd) else (if page < 15 then 0xaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abd else (if page < 16 then 0xaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abd else 0xaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abd))))) else (if page < 26 then (if page < 21 then (if page < 19 then (if page < 18 then 0xaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abd else 0xaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abd) else (if page < 20 then 0xaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abd else 0xaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abd)) else (if page < 23 then (if page < 22 then 0xaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abd else 0xaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abd) else (if page < 24 then 0xaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abd else (if page < 25 then 0xaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abd else 0xaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abd)))) else (if page < 30 then (if page < 28 then (if page < 27 then 0xaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf4b5faaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abd else 0xaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abd75e6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abd) else (if page < 29 then 0xaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abd else 0xaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abd)) else (if page < 32 then (if page < 31 then 0xaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abd else 0xaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abd87e2abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abd) else (if page < 33 then 0xaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abd else (if page < 34 then 0xaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abd else 0x2abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abdaaf6abd))))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 17 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then (0x25e11f978467101780ac01ff80ec05e02bd602f015802f580ec05e02bec05e02b005ca423f9c06e02f013e7014809c00f9c06e029013ee029013801f380bc052027bc052027003ee02f014809f08104042019c204101080770808403a0198202100e80670810404201fc202100f80660808403e019c202100f80760808403e01d8403e01d00cc7c2330407e02100ffe01f00d805fe01b00b803ef808403e017fc04201f00bc201f00b803ff010807c0370807c03600fc205d0108076e808403a0158403e01d00ddb00f806c017d807c03600bec03a01b005f601f00e806fe01d00d802ec806402a009b202100c8056100c80540130806402e0098403e01900bd701b807c02f5c03e017003d701b806402f5c03e01900bee01f00c805fe01900b801e780bc03e00f9e02f007801e7807c01e0079e02f007802e7807c01e00b9a01d006802f481240520099202900c8026480a401200592029004801e48064012007,0xb060af00ada0aad0a800a520a2409f709e109b309850957092a08fc08cf08a208740846081807ea07bc078e07600732070406d706c106930666063a060c05df05b205850558052a04fc04cf04a104740447041a03ee03c0039203650338030b02dd02af02810253022601fa01cc019e01700142011400e600b8008a005c002e0000) else (0x13c092047003e7027812408f5c09e049023e2819408a005c502a811400b8a055026811714092045002e28194092045c502a812408b9409a049022d5026812408b4109dd0426f41097d0425b41094d0423f4108ed0423341088d0010004101f00f007003001050018008002080f807803801850018008002080f807803801050018008002080f00700300107f01f80bc03ffc07e037017fe037017807ff80fc07601ffe03f01d80bff01d80bc03ff80ec06e02ffe04101f80bff810407e0378203f01b807e080fc06e02ffe04101f80ee080fc07602f8203f01d80de761379d84be761299d02e807c03c01d80c805401a9d02e80f403e01e00ec06402abb03d80ec0377607b01d80aeec07602b00ddd81ec07e03b9b84be6e1299b847e6e1199b01d807c03801b80c804c0169b02d807c03801b80c804c0169b02d80ec03e01c00dc0640269b02d80ec03e01c00dc064016b703b80dc04f6e07701f80df88104062029e204101880b78810406202f820310178046080c405e0298203101780b65e129,0xc0d0bdf0bb10b830b540b250af60ac70a980a690a3b0a0d09f709e109cb09b5099f09890973095d094708e3087f081b07b70789075b072e070006d206a50678064a061c05ee05c00592056405360520050a04f40490042c03fd03ce039f0370035a0344032e031802b4025001ec01880159012a00fc00ce00a00072004400160000)) else (if page < 3 then (0x37819c09e02fde06b02780bf881bc09e02ffe07103780bff81c40de04fe206f03380bf881bc0ce04ffa06d0328137e81c40da04dfa06d0358137881b40d604dfa07103681afc81a4092029e206902480a7c81c40d2029f206903280a7c81a40ce029e206903380a6c2141b084dec212fb08467f817c09e01ffe05f02d813ff81840be01fc205f027807ff81840be04fc205f02b813fe817409a01dba0550268077e81840ba01dc205d02d8077e81840ba05bf20590248067c81840b2019c20590248067c81840b2049f205902a8126c815c092019c205902b80678814409a049e2061028813f8814409e049c205102781278814409e04da204f02681269e129a701b80bc050027812808c00ea703380dc05e028013c09400ecf037817c09f9e051027803f7817c0a204fd604f025802ed813c09600bd605b027812e7813409600bd604f026812ed813c09a04ba484be92129b205102480274812408a009b2049022802748164092045,0xb460b180aea0abc0a8e0a600a320a0409d609a8097a094c091e08f008c2089408660838080a07f407de07c807b207840756072806fa06cc069e06700642061405e605b8058a055c052e050004d204a404760448041a03ec03be03900362034c02e802840255022601f801ca019c016e0140011200e400ce00b8008a005c002e0000) else (0xa9048822410f32091044821e040e2061020c081e40c20418103c81c4083020790388186040fa061020c081f40e20618103e81e40830207d03c81c6040fe071030c081fc0f20618103f81e40e30207f03e81c6040fe07d03cdfc2fb7f0bcdfc2e37f0b0dfc29f7f0a0dfc2777f09bdfc25f7f094dfc23f7f08edf42f37d0b8df42837d09ddf426f7d097df4253ec0d605b01dff03d816c077fc0f606b01dff03d81ac0b7f40f606b01dff03e81ec077fc0fa07b02dff03e81ec0d7790b8de42837909bde425f79094de423b7908cc081e40ee059bb8437f81dc0ae037fe07703380dfc81dc0ae037f207703380dff81e40ee037fe07903b819ee2161b8853ee2141b884bee2129b88477f81bc09e02f,0x8780849081a07eb07bc078d075e072f070006d106a206730644061505e605b705a1058b0575055f05490533051d050704f104db04c504af04990483046d04570441042b041503e703b9038b035d032f030102d302a5028f02790263024d02370221020b01dc01c60198016a013c010e00e000b2009c00860070005a0044002e0000))) else (if page < 6 then (if page < 5 then (0xeb05682ac117d60bb05682aeec15a0ab045f582bc15a0abaf05682ac1177e0b7057829f9c15e0a7043f382bc1520a7af054829c10f6e0af054829f841820a1048f08284132091c10508264123c20a104e82470414209d048d08274132091e1050827c123820a104f82468413e099048d0827c13a091bf04f826c12fba09d04d8256fc17609f04ded82ec13608bdb04f826c1177609f04d822f6c13a09b045dd827413608bbb04f82741373e09d04d822f64132095044ec826412e089b904c825c113b20a104c825f6413209704acc825c12a089bf05b827c12fae09f04b821f5c16e09904beb826412e087b704c825c10fae09f04c825edc13e09904bcf826412e087d10588244113a20910468226c412208f044c8823c11a089cf057824411f9e09f048823ebc13e091047e7824411e087cf048823c1175e091047822ec415a091046d0827412208dcd056824411b5a09d0488236b412208d045e482a4122089c904c824411352099048822664122089042e48244112087,0xbc00b910b620b330b040ad50aa60a770a480a1909ea09bb098c095d092e08ff08d008a108720843081407e507b607870758072906fa06cb069c066d063e060f05e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x6a832418a045c105f02f01700b00500102000c105e02e01600a00204041820a1020e082fc1420418083fc1820bfff05f82bc13ffe0bf05b82befc16e0af04fff82fc17609fff05f82ec15ffe0bf05d82defc1760b7057ff830417e09fff06082fc15f820bf057827f0417e0b704fe082fc16e0afff06082fc177820bf05d827f0417e0bb057fd02f81780bb05902a81357c0bc05d82c815409a01d7d02f01760b20550268075f60bb04d80efec1760ab01ddd82ac13603bfb05d82ac137760b3055826efc17609b01ddf82ec15603bfb05f82ec1577e0bb055826fd817c0b805b82c814c096be05c02dc1640a604b00dbd817c0b805b82c812c036f705b825c06f6e0a704b80defc16e09701bfb82fc16e097bf05b829c12f7e0b7059825ee416e0a704bf882c415a091c105882b4123620ad0548247c41620af048e082c415e091b105782a4123620af0568247bc15e0a7047df82bc14e08fef05f82bc1577e0af055829efc1620af053f682c415a0a5ed05682ac11bda0ad0558297b41620ad055de82c415a0abb105682ac14bd60af055822fac1760af055dd82bc15608b,0xcfb0ccc0c760c1f0bef0bc00b900b610b320b030ad40aa50a760a470a1809e909ba098b095c092d08fe08cf0879082307cd079e076f0740071106e206b306840655062605d0057a052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000)) else (if page < 7 then (0x7f837c19e09fe106f833c13ffe0e106f833ffc1c20df06bf0837c1ae0cfff070837c1b70107e83841bbfa0e106e8277841ba0cd04efe83841ba0cdfd07083741abfa0dd06d8277741b60cd04ef083741b60cdf906c8324133f20e106c8267841b20c904cf083641aa099d906b8324133c20d906b8267841b20d7064f883841a2091f10688324123c20d10648247841a20cd048f8834419e091e1068833c123a20cf06482474419e0cd048f703781a00cf065031811ddc0de068033c19408e02777833c11e04fef06f833c09f9e0c7047813fbc19e0cb027ef833c19604fef068833c09fbe0d1067813f4419e0c7027e8833c19604fed06e833418bda0cd06583177419a0cb062f5833c19608bdb067832c117d60db067832f6c19a0cb045e7833419608beb0678334197b60cf066832fa41920c5044ec832418a089e906c832418bd20d106483172418e0c5044f4832418e0c5d9064831c18bce0d7067831f3c1920c7043f3833c1920c7d7067832418fca0c50428117941aa0c5022ea833418a045,0xc0f0be00bb10b820b530b240af50ac50a960a670a380a0909da09ab097c094d091e08ef08c0089108620833080407d507a607770748071906ea06bb0665060f05e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x5580aea40534e027a5012d080867403b3601b9900ccb805e5402b220118f007c680362c0171200987003c28016020f90708306020fd0708306020fd0788386020ff0788386020ff07c8386020ff07e8386020ff07e83e7fc1f60f705fc041fe0f705fc041fe0fb05ffe83d41da0dd8083f41da0dd8083f41ea0edfd07d83b41bb0107e83ec1bb0107e83ec1dbfe0fb06d82effc1f60eb05dfe83ec1b60bbfd07d83ac1b7fe0fd07d82ee020ff07c83dfdc1ce0d705bff83dc1ae0b7ff07b839c16ffe0f7073835ffc1f20f706bff83bc19e0afff07883bc19ffa0ed06682b7f41da0e5056fe83c41da0adf1076839415bda0eb06682b7f41da0eb056f883b41d60adf90748324153e20e906482a7c41d20e5064f4839c1920a9f9074839c193e20e90738326020e106c8346020e106e8367841ba0d9068f0837c1ba0d18083fc1c20df,0xa170a0209ed09d809c309ae09990984096f095a09450930091b090608f108dc08c708b208820852082207f207c2079207620733070306d306a406740644061505e505b505860557052804f904ca049a046b043c040d03de03af03800351032202f302c4029502660237020801d901aa017b014c011d00ee00be008e005f00300000)))) else (if page < 12 then (if page < 10 then (if page < 9 then (0xc0057027808002e00f7c02a013c078014007bc015009e03800a003d800a804f010005001eae054027805c02800f66027809802300f66032013804c0240073f818009c03f0100039f80c004e01f008001cf806002700f004000e78030013807002000738018009c0300100039900c004e012008001cfc05702700f802e00e7802b813807001700730015c09c02000b8039800a804e010005001ccc04e013004601ccc064026009804800c7003001300600200063301800980260100031800b604c010006c018c0057026008002e00c7c02a01300780140063c015009803800a0031800a804c0100050018ae054026005c02800c60027813004000f00630013809802000700319809e02600780279e0c5060813c08a041e283138a044808207fc0fff607bf903cfb81dfc40e3de06fed036f581afa40d3ce067e5032f081877c0bfba05ddb02dec81675c0afaa055d1028e681372c09792049c7023df80fef407b72039b3019d880c6bc05f5a02d,0xb680b1f0ad60a8d0a4409fb09bf0976092d08e4089b0852080907c00777072e06e5069c0660061705ce0585053c04f304aa0461041803cf0386033d030102b802a2028c02760261024c02370222020d01f801e301ce01b901a4018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000) else (0xf007003000e00600207f033818007e0270103f019c0c003e0138081f00ce06001e009c040f006703000e004e0207e033018007c0260103e01980c003c0130081e00cc06001c0098040e006603000c004c0207f032018007e0240103f01900c003e0120081f00c806001e0090040c806001cc090040f006403000e00480207003201800600240103301900c00260120081f00cc05d01e009803af006602e80e004c01d70033017406002600eb801800ba0300100075900c005d012008003af006602d80e004c01b66032016c04c02400dbf81800b603f010006df80c005b01f0080036f806002d80f004001b78030016c07002000db801800b6030010006d900c005b0120080036c005d02d808003a01b66032015c04c02400bbf81800ae03f010005df80c005701f008002ec005701cc08002ef006002b80e004001770030015c06002000bb381800ae027010005d980c0057013008002ec806002b80900400176002e815c04001d00bb0016c0ae02000d805d980c0056013008002cfe06602a00fc04c0147c033015007802600a3c01900a80380120051980c80540130090028fc06002a00f80400147c030015007802000a30015007302000a3c01800a80380100051c00c00540180080028cc06002a00980400146002e815004001d00a33016c0a802600d8051980ac02600b0047980c804f013009001efe06002780fc04000f7e030013c07c020007be018009e03c010003de00c004f01c008001ee006002780c004000f64030013c048020007b0016c09e02000d803df80ae04f01f005c01e,0x120c11c3117a113110e8109f1056100d0fc40f7b0f320ee90ea00e640e1b0dd20d890d400cf70cae0c650c1c0bd30b8a0b410af80aaf0a660a1d09d4098b094208f908b00874082b07e207990750070706be0675062c05e3059a0551050804bf0476043a03f103a8035f031602cd0291024801ff01b6016d012400db009200490000)) else (if page < 11 then (0xaa013b6055fa03d00efd02080f6080f403b0407a02dfa03d01dfa03b00ec101e80efc80e4053c80a40330407201982039014f901c80df901b8067901b80a7a8057a8096500afa015f404b980573012fa033ec06e033ca029012d2025002e6023ac0473808e5011d500e8057a015002d500c80572015002f4032015d804ea013ac03600bd803c017b006802e700b801e7007801e7004801fc0120078a025002c500a80162803400b14012005b003f002ec2357fe03e019807c03c0133f81e00cc03f01c0099f00e006601e00c004cf806703300f004e0267003301900600260123f81e00c003f01c0081f80f006001f00e0040f807803000f00700207f038018007e0300103f01c00c003e0180081f00e006001e00c0040e006001cc0c0040,0x8f408e008cc08ab088a086908480827080707e607c507a50784076307420722070206ee06da06c706b406a1068e067b066806480627060705f405e105ce05bb059a057b055a053b051c050a04f804d804b9049a047a045a043a041c03fb03da03b9039803870377035f031602cd0284023b01f201a90160011700ce0085003c0000) else (0x29412b7a095bd052fa82e6e412b720a5bd05cd98256cc14b7a0b3b9059dd82dc167ca0ad052d6829410b5a0a9052ce825410baa09904acc825410b3a09904ae582ac1179609b045d5826c1179608f045e582341175608d045cd82341174e097043e3823c10f4e08f043e3822410f4e089043cb822410f1e089043e2829410b8a095042e2823410b8a089042c5821e2c10b0e085f207502af903a8197e81e40ebdc0e7ec0d602bda06b015fb03681af781b40d7dc0ce027ca045012f503281176819408ba40ca045e606bce023e6067ca023d6065ce065ee05700bd902b805fb81640af740aa045b6013,0x74a07350720070b06f606e106cc06b706a2068d067806630641061f05fd05db05b90597057505530531050f04ed04cb04a9048704650443042103ff03dd03bb0399037703550333031102ef02da02c502b0028f026e024d0239021801f701d601b50194017301520131011000fc00e800d400c000ac009800770056003500140000))) else (if page < 14 then (if page < 13 then (0x17003c81c40dc06803081400616004001840bc05c02800825c06e01f00c005e02a0135f80fe07a03b01b80bc03eb802000e206c0340140061c50268127f41ea0e5fd07c83d7ec1d60abef07582afec1de0ebef07683afbc1ce0a7f7077839fa41ce0a7e50628297d41ca0c5ed0728317a41ca0c5eb073f583979c1cbb60cb04def836c137f60df06def836c197ba0db04dee836c197be0dd06dfb835c12fbe0d704bfb837c1afbe0d7063ec835c12fee0d906bea831412bea0d5062fa83741abba0d5062ec835418bb60d7db06aeb8357901a80cc0640314109fa0bd04efe82f415b7a0ad04ee082f413b820bd056de82ec15b820bd05dfc82e4133f20b9054dc82a4133f20c105ce082e4133820b9054fc82e416f720b704cdc82dc153820b905bfa02f01700b20520253d412bea0a5,0x97d091908c2086b081407bd079a077807560734071206f006ce06ac068a066806460624060205e005cb05b605a1057f055d053b051904f704d504b30491046f044d042b040903e703c503a30381035f033d0328031302fe02b502930271024f022d020b01e901c701a501830161013f011d00fb00d900b700950073002a00150000) else (0x212022009002800c0049481d007803801900900298d8bf20b601b6362fc82b805d7e8ba20ac0165fa2e882a0051978c6a0c002065e31a82e8075c08dda0e00306da35783581a805602a6d836183580adac0d0e0ce0275a82bf8260031d00e2a0ea07301a80cdcb0e060e403270236c83680b5b68d620d402a6b03438330099d58e820f003875639683a80d5d00e2e0ea0355540450210014004d1065d0640123b483f01f007c03c76b07c01e38a0ce02071419c0c0e28138081c5060013b880bae200eb880b6e200dbb583f80fddac1f807ce286ede046dbd60689d5c687d1065fd0c65dcbc637cb8635c6c5fbc685f9bf45d3bf05d1ba05a9b4c57faa80860420018009dc0bb05802bc14c08efe07e03c01c20de06e03401800a094019409203801480980110007c83941b00c505c4e80f403e01e00ec05401aee06782f815e0a90530246000ff07b039c1c20cf05f7141ca0cde283941931e02780f804001f00d005a3c05902b80f804001f00d5c0100071036018409e030017f1419a0c9b802000e2068027812406002f,0xc5a0c100bb90b870b550b230af10abf0a8d0a5b0a0f09dd09ab0979092d08fb08c9089708650833080107cf0790075e071f06fa06d706b40691066e06580642062c061605f105cc05b4059c0584056c0554053c0524050c04f404dc04c404ac0494047c043d03f40384032d02e3028c023601df01bc0199014200eb008700640000)) else (if page < 15 then (0x77033c17c0b705782a4123c00cc06402e80c003ae283301900c00540100051980c806002e808003ae283301900c0057010005dc503281378804101ff4037681a80cc064e046b1e4066032018a095e2830013008502000625c06e01f00dc06002f01500a78a0f8066032013007800c7141f80e006603200f8060e283801980c80600180081c507e03301900c003e0103901a80cc06282a4122089d604f026012e086bb05b82c015e0a6047022edc15e0a90488217b817c0b005782a811d55001400600268033014009c04882381140880426e02f014009d04d0232800c0038810407c03c01c0082e008003f81c40d804f02680c3241600a004882381197807603700f807403200cbc05802b41540a40466803201600a8050026012208c04276b08083040f8078a0030010004101f00ec070030fd06a82f01700b20520267ab1c0c0e206f03200bee008003881b80d004d0185f010007d03a01b00b803c9c02e011004802000f0050018009d58e06071037819009f7809d04d026412208cdc05e02741320910465f810007f03981b807dbb0d5fd00e2e06f02780bef007d03c81c4092019fe07903901c40dc06803201780a805001f00ec06002200943009802c0080034014004a0030010004101e00dc04001ffc07003741b40d404e75036819c0cc065f503681980cb0456d02e813c09b0456b03381900c70437203501980c805a02b0150044012e406a03301900440120050018009c80b405602a008802400a0030012f607202d01580a8012bb81c80b405602a004ada07202d01580a80129381c80b405602a004a3607202d01580a80128481c80b405602a004aba07202d01580a8012bb808802400a003001242022009002800c004,0x13b3135d131412bd1274121d11fa11d711981180114410fa1096103f0fe80f910f3a0ee40ea80e520e160dcd0d9b0d2b0ce20c7e0c1a0bd10b7c0b330ac30a840a2009ca097e092708d00861081507cc07830739072106e2069805db0584052004d7049b045f042303e703780309029a0250020601bc0172012800de0094004a0000) else (if page < 16 then (0x7c03801b20d606a0323801b20d606a0320131700a004c82581280889401a00600290130022f008003c81d80d0058e006e83681a80cc04e7e03741b40d40660273f01c00dd06d0350199f80e006e835019809cd0058024411c08c0445f02c015e0aa053023bb81600af055029811dfc0df06d035819c09e8003841b80d80680283a01b00d00648318111a00b0050024411c088d0050024411c08c0446802c01400910470232c01400910470230111a00b00500244118088e106f03701b00d00504001c20de06c03401410007883b01d00d00584001e20ee07603401610007c83d01d00d805c6c02e014009904a0222000ff07d03b81bc0bede05f028013e0960475f028013e09a04b023b7814009f04d025811dbc0be050027c13408ec6053025811c088043fc03c01d20e406402a3e01e00e90730390151f80f007683a81c80ccec05e02c015a0a40467602f015a0aa0520233b01780b005682a8149980ac04e02341140848003f41f40ec06e76b08003e81ec0ee06f01fb2f18d42800c004000f8078038018714192085aa801f008803c009c506a82a013802800e47007601f00e8064019d00e077804001e40e807103380def808003e81cc0b803ce406a03200dc0520270090028009e20eb05d82c015a0a4e282dc06fae0c705c0280132094d805c028013209604a74037681c40de064017e502ec15a09d047022eaa00bc03e00f002710167c505d80efd41b80a004e8233b817c0b0057826c117d58e0617004001c40c804f02680c00537c0b6050027c134098047022c02d900a804c022410c084,0x121711ce1185113c10f210a8105f10160fcd0f840f3b0ef20ea90e600e160dcd0d840d3b0cf20ca90c600c170bcd0b830b390aef0aa60a5c0a1309ca0981093808ef08a6085d081407cb0782073906f006b3065a05e705c40585053b04f104d90482043803c90380035d031402cb027f023601f701e101be0182013900b900490000) else (0x4700b803c00e806802800cae01800ba05a02a01300392e03700f806002f013003ac008003081780b005001058010006102f01700b00509401a007002901300900112803400e006002901300925006801c00c00520240044a007003001480980480089601b007803001680900197803c81d80e806802c00e2f008003c81d00d005801c5e010007903b01d00d0038a601b00b8050026812801910028008002200e0060022fc08003f81d80dc05e01f4780bc03e00f806802c00e9701b807c02f015009801d2e03700c005e02a013003ae008003881b80d80680185c010007103701a00a00309700f806002f015009801d2e03700f806002f015003a20050018008002200e0064600b003801000640280088c00e004001900b00500119e0c905802801320910475600c005902b01500900188e00f004001d00d00500198a0bc0500274134085d0062828012208e042c001fa0f407582ec15bc20b804c8258128088fe06002fc1740b60577803bc1d40e606702bbd81bc0d806b831812d0007083781b80d00504600b002000c80580110107e03e01e00e00605e028013a09a04a0232020fe07c03c01c00c08083f81f80f00700302020fe07e03e01e00c0fe07803bc1d40e60574041fc0fc07c03c01c10007e83d01d80dc05e7f030017e0ba057027b801800a104f02701319c0ae04f023c114086f607703a01ce0c60537603701a00cd06202332815409a0470230117f40ee07603ac1940aaec06e034019a0ca0467c83d81e80e806c02e2f808003e81e80d805cfa06f03701b60ca04d7f83e81ec0ee06f02fa000ff07d03d81dc0defd07d03d01d80dc05e4001fa0fa07a03b01790007e83e81e80dc05e5e80fc07b0350168075f00d906b0350190098,0x13e3138c133512de1287123011d91182112b10d4107d10260fcf0f780f210eca0e730e1c0dc50d6e0d170cc00c690c120bbb0b640b0d0ab70a600a0909c00977092d08e4089b0852080907bf0775072b06e20698064e060405bb0571052704de0495044c040303ba0371032802df0296024c020301ba0170012700dd009300490000)))))) else (if page < 26 then (if page < 21 then (if page < 19 then (if page < 18 then (0x3c41dc0ec0740384161f20e106f03701a00a0e805c02c01520a4043ea83141780a004e826bd81e20e7067832414de20e10628304122085e106682f013a0990467f03f01f00e00408106ec1600ad0520244117b00c505c02801320858003c41dc0cd0568247c419a0bc05682a8123760a004e825012208ba002ec10004101d8082300580208074032008e106682f013a09a048f883941780ad0550246ec07e03b81980ac036bb01e00ee06602b00daec07e03c01dc0cc056bd01f80f807b02d00ea3405a01d007003600a93019805c028013801b5416c09c01b00739416c09801b0062d813c09804b821bf81f00f706b02dbf81ee0e606b02dad815c0a8053821b9815c0a8053821b9816c0a8053821ba81740ae055822bf81f60ea06d02eb6817409e04e026f5816c09e04b821b5816c09804b821bf01f00f50720353880cf027c001fc0f406e02f010407c03c01c00c00418008003881b80a004902080f80780298f017807c037010007c034019b002000c205e02781240400199d02e80fe05b01f00ec06401d8c012407002000c80580297c04001f40f405502280f2e008003881b00d004f0187f83841820bc05c02bc1239a0cb06282f014009d04d4600c205701b8080032014be02000fa07402d80ec03b2e03700f806002f013002f3c1920a604b02381100878e01f40c202000e80500197e03f81e80ec07102f00fa3005801c006402c014004420090028008002400c00490018008002100f00600216c03e01c00da06402600b29006802c01400920460045300b8050026812808800cbf02000fe07a03b01b80bd7c04001f40f407403600f2f808003e81e80e805c01e5f00fa07a03a01b00b803c,0x1356130d12c4127b123211e911a01157110e10c5107c10320fe90fa00f560f0c0ec30e7a0e300de60d9c0d520d080cbe0c820c460c0a0bce0b920b560b1a0ade0aa20a660a2a09ee09b20976095308c9084c07e80784072006c90672061b05c5056f051804c1046a041403bd0366030f02b80261020a01b3015c010500ae00570000) else (0x17c04001f40e206b02e00effc1c20dc06c0340141c08d5e07902d0164033fa0e106f03601a00a0fd07883841b009d048f082c012208e04602238419e0be04f8258123ab838a085d620d702d01535883500fe05f02a013f5783801a805f02a013c03f74c150028bf60ae01763706001032f8320091a2419c04ed120cc0266ae0660132fc02b00597e0150028db60e00306db06d016b2e030008197017403ac680b601b63405700bb430320091ac41ac0d402b01538b03901c00640306b0067033009c04cc6a0c005d01000759781800ba02000eb811abc0b405602a4001fa0f4070836c177e00e907203201820b980030417c0b005001038417809d04d0250119c50668217b81bc0d0067832812e087be05c02c815c0a8053825810c036c505c0280132096042cb809e03e01800bc0540269401a00ca03801800a404df00e003c01a80cc0640304600b0037010007c0320088e017007801f00e805001940060020008203b01b80c2f007f03c81c409203700cdf010007d03a01c40d603b94012407003001480980491e027810406e01f00d00669a04a015006801c00c005cbc09402a00d003801800ba7812805401a00700300172f023009802c00e004001e52046013005801c008003cbc0ec06e034019c08c0269781e80dc06c03581280552903a01b00d006502200923e07403601a00ca0440125040f406e03601ac09402ab001fc0e206102c013c0417e03f81f40e204f01d807e000f107703a01a00ad,0x10f1109a105110050fbc0f730f2a0ee10ebc0e8a0e3e0de50dc00d9b0d760d510d2c0d070ce20cbd0c980c730c4e0c290c040bdf0bba0b950b560b170ad80a990a5a0a1b09d10988093e08f508d2087c080c07c3076c071506bf0668061105ba0563050c04b5045e040703b00359030202ab025401fd01a6014f00f800a1004a0000)) else (if page < 20 then (0x1c20cd05e0274128091d6206102f815009ffe0fd07c83d81920b8f405e02e01640ad04c8217880f9048eb107801c37017809d04d02501232e03881ac07c03b01800bc04dac40d40660324b80e206e01f00dc05e0290076b103e81b40cc04dfa07103280f007003201800a404c0148003881b80d806801b80bc052024c705702a014f5500520190050027ab9ac758808f58804fab1c0c2f808003e81c40cc05c01df5638181f40e206d0337883ac1760ad05202472f071018009c0200072f015a0aa05482441192e03881b807c03701780a80538d015c0a801b809f1b174415c0a801b809f6016e0a004c824410f5c030017c0ba0540260073b81ce0de06b834019e0ca02770235787102fc17c04001fc0fa06e0360182000fe07a038819c07c03701800a40110007f03e81cc0dc05c01f00f35883800c1abc1c007f02f815009fd58e0617003f81f40e20640280124061c80c805a02b015009804802280480098d8ba20ec05d80b8058028d6065d0e28130091ab838a04c02470235783b01ac0d40678334118060ed46af03881bc0c804faa8013f906482c01520a404cf6a35781f40e206d03376038419e0cd0650274119cf8ddbe00e406002d01640ac054024004aec15a0a004e8250117760ad050027c13a085bf02000fe07d037017807602feac7032aa04b80dc06401f00c005e0290070012000c205e02c014007002000c80580293605b00f8070037013004f5783800c005a02b0153811abc027c08d5e073ed47038f017809e03e010007c02c011ec06282f015a0aa042eb102d01580a9c08d5e07f02f815009fc08d5e06102f815009ffc0fc07803841bc0cf066830014009dff07e83e41b00b7,0x1351130812c91280122a120711e2119911351103109f10600fe40f740f450f060eee0ed60ebe0e4b0dff0db60d6a0d210cbd0c7e0c320be90b920b2f0aa20a2509c2099d095108d1085507fc07bd078b071806cc06b4066b061f05c905b1054204f904b0044c03b2033502de0292026d0248023001cc01830151010500b9003c0000) else (0x17003f81c40d806802080bef808003f81f40e806c01dc600b0037010007c0320148f017808203700f806401d7003c81c40d804f02080a6f807d03d01c40c204df106682ec15a0a4048eaf07001fc0be05400ffc835c19e0c905b827fe41e80e706c032416f2803c81940600290135e00fe07903401840af1802c00dc03e01d00cff83ac19e0cd05d82b70417c0ad04c82440817803f81f40f204901bf3f07f03f00fc07ce7e0fe07801f80e1d041e00c00380102e809804801d008ee9027813001e00c57f07e02700f801cba409e04e007803974813809800e0062aa833018004c02073f07e03c00f8070e006a82d80c0036e06023bb04001f40e807103701b00d003e01d80c005e00ebf04781760b704001fc0e204f01d80dc04001fbc02000f207403401800b405402400e0030012c004001b808203e01e00e006002f015003ad810007f03b01b80bc03e01c00dc064016c004001c40dc06c028010407c03c01c00c23010801c00a004001d00c80580200060026002000c205e02e014008203e01e0066000e206e034013407c030017809801dfc0fa07603881b80a004d01f00ec061d00d003c01c00c806002901300900290007d03d01c40ca03c01c00c00520268003f81c40ce05e02800f806002f0075e025008003c81d80d00300148023801b00c005e827813809904b0083901a80c8037017809c02400a0024001c40ca05002680e00600290137e03c81c80be05a02c8138032012bf02000fe07d035817809e03e8003e81e40ce03701800a40497e04001fc0fa06701d80dc05f7e04001fc0fa07603700f80771e02b813c07c02000f806401d7e03f81e40e206e02f00f806fc80b4056011006402a00a0034b80dc03701800bc05201f0077d03c81c40dc05002480c00337004001c40dc05002481040536004001fc0c205802781240414004001c4082037016808003f7c04001fc0fa07402680ee3c03e010007c02c00d005de010007d03c819c06e029f107703b01d00c90578246f008003f81e40e806801bcb00d804501e00c005a005,0x1771171a16c3166c161515be1574152b14df1496144d140313b9136f132612dd12931254121511d6119a115b111c10dd109e105f10200fe40fcc0f280e900df80d6e0ce40c5a0bcf0b520ad50a5909dd096008e3087208020793072306b4065005ed0589052504c1045d03fb0397033502d1026d020901b2015b010400ae00570000))) else (if page < 23 then (if page < 22 then (0x6b032e87140e2051027eb032e871400bf20f6072838418a0b8cbe1c5042e5f0e283975416c0ae02080ffe817c0bb0550268075ac0cba1c5042de010007d03c81a00b00388083e01ee0d605f82db441920c505c02c01520a4fe07d83bc1b40baed07582d81600af054023810d1c02e008003a01a0066b032e87140abea0d80648280132091cbe1c5032f6b08003e81d80bb03c81d7e01c00d90640263e41ae0b8050027c132094d6207f037819005f6e08003c819407803701900c0052014d003e01b80c005e02a014809001dac0cba1c506aeb102f815009e01fd6216004001840a804f024811404001d8003881b80d0058028012408c03000465f0628130090045aa804f017803c009b20c906282c01400910475c0100071037019408a030b002000c205e02a8114041a00c5058024411c085ed46af0b802000fa0710370140060029c680b6057010407fd58e0617004001f40e206e02800c00538d016c0ae054009e000f9073836018e0b8e806af0bf02000fe07d03701900bc05401f6af07f01c40de064027c001f20f407803601900c505c02a3ab1c0c1cc0e4033019300100079034016008203e01e0080032008c004001a008203e01e00c00520260125b82000fe06b01e00ec06e030017806a000f207603a01a007c037019009802de80dc06c03581780b805b02500a80356e08003f81ac08203b01b80c005f8007903881b80a004101f00f00530007d03d01d00d803e01d80a80351e03f818408203700f806401dc404001e40e806701f00a402d7607f03c81c407603701780a70008203e01800740320160047603701760b0056827411803b9b02d808203b01b809802de00c803801a80cc0640245f00fe07d03a01c40d603cfe07001f80d40660320182c008003081540a001d00cf602b41540a004e82681192803400dc06002f01480925004901b80c005e0290125c00fa07103701a00a0030,0x15bf1573154114f814d314ae1472142913f713a01356130012c41261121711e5119c1177111e10e2108c104d0fd00f610f2f0ef00e700df30db40d750d1f0cc80c710c280ba80b690ae90aaa0a6009d30987091608ca084007c3074606c9064d05dd056d04fd0499043503d2036f030c02b5025f020801b2015b010500ae00570000) else (0x65f0e2833019174813c09c03081040438d8ba20ee06782f815409f01700a3ab1c0c0de06402780bf0010004f02080f8078038010007c0278004f02080f8078038018008003e013d6211e02b015009e03e010007c03a00eeac6af07801fc0de064027f141c20d504f8247401980b805802ac1520a60488238110084d604f026012e089e28394180040002c7807602f010007c02c00b8f01840bc03e01d807c03a016c680b604f010407f5541e00cc0380132e802400215541900c00240102aa838018006002a0102aa83001500400145d004c0062aa83f819807e0265d004f007ae8027003955418009c0200072aa830013c04000f5d02d3808ae916a4045748b4e09e011007b8a0fc066032013804101eff83f41e80e106e02eff819c0ae03881bc0c9ac0cba170066032010007903881b8061c20d5060827fe41c20c105f02f01600a0f807803901900b805802a4148088fe07803bc19c0aed805c02a414009904a0247e41e00e407083541900c506082a35887101fc0f807801f7d01820b805902b4152094d62073fd076036c1a00cf06682331a02d815c07f01fdc010007903881b80a0030014c001820bc0580264122040bf00ac054010406300070835419e0c5050013ec0080030817009e0490100067e81c40dc06802800c0052026004702357817c0a804f00fdf010007d03a01b009a01d8003e41d00c905c0280132091df05d027813608a8003e81e80f207603601a0078038be02000fa06502e01140797804001f40f206802b80e358197438a0cc0647883b817c0af054829811d7809402000f207603380c00520269b02d80ec03e01d80e006e026c680c105f80d805d3605b01d807c037013005b58197438a065,0x13931361131512a2125611d9115c10dc108310460fbc0f800f430eec0e880e490e0a0de50da60d5a0d1b0cf60cb70c920c6d0c2e0bef0bca0ba50b660b0f0ac60a7d09fd09ce0978090808cc0876080607ba0764074c06f606b7065305fc05bd056605020493044703f0038c035002e00289023201f3019d012c00c8008900320000)) else (if page < 24 then (0xcbe1c5030814409fac4ba009e042013c01e004d6217e04001fc0fa06e03201780a803eeac7030b802000fa071032013c092030bc02000f206502c01140717004001c40d604f02680c25c06e01f00bc0540290075e02480ec06e01f00e80679c1920b805802bc152088b002000c205e02c014003b7004001c40dc06c02800a6000f207603881b00d005802780c38a0ff07c813b2f87140d4066b882000f207603400c0052026d0c09104481e40e2069ff06782f81600af0550246e9027813809800f00575783800d40660320183f017409c02080f71b174415c0a802080c7141780ba050027813a094042f141ca0e004f0270082021db05e028013a0940465d2070032013c0980240104043c00df06c8350190098ba409c04c0184082021cb863409602e815c0ac0360104078024ba409e04e02600c2021e0066027813004c02080877816e0a004f826811dac40e206a0348114053ca0c505e02c015a0aacbe1c502d015af808003e81c40ca05c01e71028208003c81240600290044600f204901b808003e0190046282e01600a90530216fc02ec14809104580c405e029aaa0fc06001f00813c09203e01b808003e01a00c80538a0f605c02dc1640a604b4001fc0f207403701a00bc03e01bf0307801c3f41e20ee0740340161c50268016aa871415004c02400a28208003c81c40ce03701800a78181c80d40660326582e813809bf9078835418a0c105c02a7ab1c0c38a0ae04281c40de04f8c012406e02000f80640293a05d00f807803b011806ae008003c81c409e04901800befc1760a004f827412808ce202fc15fec0be05b829812c036d6065d0e283970017e06102a81072f87140abd58e0655409701b80c804101f00bc05200e00276a35781bc0c804f017e5c05f827c07402e,0x1458141913c0134012c01269121211bb1166111010b910620ff20fc20f900f2c0ee00e8a0e3e0df20db60d6a0d070cb00c670c010bb80b6c0aec0aa00a4a0a0109b5096c093a08e3087f081b07d2076c072d06be066705f705d205890566051a04b60477044803f2038c033502de027a0224020101b80186014a0125008b003f0000) else (if page < 25 then (0x35887101fa0e10408106fc08003f81e40bc04f01b80bf5885801f008003081780a002000edf80fe079038817809e03e01be5f0e28107e41d00d806b82f816e09601b7703601ae0d006783281700a004c825011d97c38a0de06b03401980a004f82701300910476f035c14009f04e02381140848c018409204100e806401197c38a0d106782472f871419e0b005682801239e0c9056828013a0910440212f013e09d04c82441180890425b82bc152091047ea02f016e0a404e826412208c04472035019e0c505802a414009104276a2aa87141ab9e0cd050024411808804268033c18a0b00500244119f60df06b0352e8026006e02200b8028009bc0cf05f02ec14009f04c82132412208a044e783341600ad0500244109a00cf058028012208c0426783241600ad0500244109c407702c015e08e04255507e02780f801ed006482c015a0a0048823ae80270130061010e802b41520a0048823aaa832013004800c555064027809001eaaa0c0057010005d55418009802000631b15541980b602600db7817c0a004f8258112084ad048823410d8a0a904882281133e0910478213b01760b0056823010dfe0f907703901bc0d406082fb4019a0a9050024411c08ccf048823c109dc0be05782b415208e04257e2aa804abc12208f042450218109ac42fc08003f81b80c805e02a00f806f940bf05d82b413e08e046022f2f871400b97c18a071028813c08b4006002000fe04101d80e0041ec0de06b833c19209904b7f839c1bc0d806b831812db00a004c8258111e00d006002b81500a00488238111fa0fa07603701600ad0466f036c16e0a004f82381170007d03d01c40dc06c03401700a197c2e00c504001f40e20640278114061ac438a17e08083040f0064030815007dac42fc0d404001fc0fa06e032015009e03e,0x14b6146a14061393132f130a12a7121d1183112010c9108a10310fce0f6b0f2f0ebf0e4f0e1d0dc70d710d420ce90c860c570c010bab0b550b0b0acc0a760a3709ee09af0970093108f208a60850082107e507b6076d070a06b40685062f060a05db05b9053904d604b10465040103ab0355031902a9025301fd018d010d008d0000) else (0x1c404001e40ca04101800a79f83f81e00ce037819005f2e038813c06e02f014807e000fe070835418a0a004f4001e40ec06501800a404dc20cf05d827c12c091b804f8274132091043ca00e206502080a404dabc1c007902d0164033fe0fd075833c19a0aad5e0fe030817c0a804ffd06682b41540a40467f83841820af04881037015a0a004e82501237c03e81e40d805c020f083701b00cf04f8247c419a0bb05802b410d1c030816c07601d00cf1025c07103580bc053d041e00e003801839f83f81f007e03c7e833413a099048f3f07c03c00f0070b704f8264122085aaa0f004f01c003d5541e009c0380072aa83c018007002056416403a01b00cf5783800e60608003841bc0d80680277ab1c0caa812e037019007c03b01800bc01c004bf02000fe07d03701900bc05401f00dc044012e805c02c0154094044015006802800e006002f0010007903b01a008203e01e00c0052026e200fc05f8d038812e07882b80dc03e018003a7406b02d80f807803b015007efc155038809101280165c06e02780f805e02a013007fc419e0af04882301117809402000f206701b80c005397026c0ba05b02b815003e01c005ba01b00d00678324132087ff07e83841bc0d00668283c41820bb05c028013e040fd070836019e0c9050027ee80278130041010dd004f0270082021ba409e04e0104042019e406e033c1980c505d82b414009d048ea83141780a004e8232e80270130041010da82aa838013809803001040439809c04b824411e08d0427e83e4138099020808758197438a0cf0580280132091f904e0184082021e2830010007602080ec06e03000b72034419e0c504a8247e41ec0e506c031417197438a0fe0660320108071037ea83141700a90500264123c80cc06403141700a004c8220109b00d505b8280132096,0x14c91472141913c2136b131512cc1283123911ed11a41158110f10c6107d10330fea0fa10f570f0d0ece0e8f0e530e140dd80d990d5a0d1b0cde0cac0c620bc80b300a9a0a1009ed097a091608ca0866081d07b9074606f0069a064405ee05af0570052404a7045e041f03b90363031a02b40278020701be0175010f00b900490000))))) else (if page < 30 then (if page < 28 then (if page < 27 then (0x12e067814409e03e01800bc04dd00b00548298111d80b005682a811974023009c04c00e004001600466827c13a091e284a01f007103501a409803801780a401197c38a0fe07e01c40dc06b030815809e04a01f00c0035cfc1fc0f003781ac09f900a80538260112084ed4741357e5d0e283800d406603066832c18a0ad055028013a091e2839c1ae0b805b82c814c096e2c6b032e87141c974813c09c04c0104043fa0d0066832815a09d9701b809e03e01800bc052007cba1c507801c00d4066ea07083781a80d0066032c1900a004c022b781ac0a004f827413008e045f563819550180080037019008203b01c00c005e00e0027563819ac0cba1c50b802000e204f01800a78a08003f81f40dc05e01e00ec06e01aeac7030be039010007d03301900b604de046af0b002000f607703081780a0020b603f81e40e206e02f00f806e03200b74035785f80fe07d03201840a803e017cd82300b603b016007c037010007c03380080030817809e04902080f8078019c003f81f40f406e02f017008203e0184001840bc04902280f806e01f00d0067e81c409e04901800bc05202600472035c1a00cf065032415e0970425002300c0040016008203700f80678a0e106682c015a0a80500260123fc0fa07903b01b80d003e01d80e3880ae03f81e409e04101800bc01d80080034010407603701780a4011e40ce04f02480f806e030017803a820b603f81c40ce03e01b80c0053da8d5e12803881a807002f0148023f81f40f206e02f013407c03bd621c40be05e00fa07903881933c19a0cb062828013209104277037817c0b0057828013e084ff07e83e41c80db06002d81336104001e40b004901800a40113605b01fc0f203e01d80dc04d0007e83b01c20cd05802b41230006102d814007801f00e80338813603c815c07002600ff0306082b414008103f81f78a0fe07803800de060027dd307883000fe07d02080a6f008003e81e409202900cc6006e029010007c032005b801e40e206e02801040534005f828410004101e00e38a0ff07582f81760b2056ff83901820af05482441093a03f81ac07803b017806a3c05e01d80bc03e019005ef033c1760b7050027c109c541fc0f006701bc0c802f,0x194918e518a9186d180717d8174d1699164d160415df1593153014cc148d144113f81394134812be125b11a7111a109c101c0f9c0f1f0e9f0e210da40d270caa0c3b0bcb0b5a0ae90a7a0a090999092a08b9084607e4077e071b06b8065505f1058d052904c6046f041603bf0366030f02b80261020a01b3015d010600af00590000) else (0x1c80cf06082ec15e0ad0424b80dc04f01b80c005e02a008f1013a099048ed0364192099e0607d03d81980c803be806ed0e204b80f2077037019006002fd6217809403e01c007101c00c005202600cf6a35781e40e206401f00ec07003701800bc05202400b75635887102f00f803e81e40e206401c00c005e01f00ceb10e204bc0fa0790388193ab1ac43880f804001f40e807103200f806002f0076b132e85c01980c804001e40e206e032013c0618d02820b605702a010806e02780f8070030ff06a033c16e0a004f82132f18d81740ae04f010407fc00cc064030017409801d0087fc1de0cf018ff83e41820be05e02c0081c507803941c00ae0540180063fe0e106082f816009102063405702a00e2031c6c5d105702a00e2031e2039819a0b00568247880c005701e008002e00868033c1600a004e824410c084d621c506002040e2041014dc0100071037013c092041014c001f20f607403632e037011804000e00637683e01e00e004081079f83f01f00f004081070415a0a9020fa837015a0a004e822f8a0e505e02e01600ad054e5d0e283f81f80f007001a80c004f01f00c32e87141fc0fc07c03c00e006a02780ec06f74013c09801b805f81197438a05a02b7203301900c505e02e01640a4042708324132096048fd03041760b205782a80758dc38a0c0e506282f01600ad0466e033c18a0b0056828013a0910426b10e205c410007d03c81c4060029d6217807c02000e8071035019006fc407f030013c03fed46ed07801c3b503c01800700206b10e205040fa0790388193f01e00ef07683901991801c00dc04001f00c8050011c507d02f81760af04d022e000f1077039c1920b0048f283141780b80590253b01ca0bc05d02c015c0adcba1c50728156d80ec06e01f00e006e03201800bc04c00ed605b029c130097d6217807083641a809904001fc0d0054d5e16007f02000c2058028013c08a020b802000e20650278114061fc0c005b02b815004001f80a3f01e00e006002040fe040,0x16f5169f163b160b15dc15901510148313cf131b12c2121b118110f4109e10450fe20fb30f5d0ef90ea30e640e180dce0d770d140cbb0c570c1a0bce0b820b360b070abe0a6709da094d090e08cf085f082307cd07a8075f06ef067c060905cc059a055b050204b9045503fe03a7035e030802d6024c02100190011000b900560000)) else (if page < 29 then (0x7f83841be0d4ff077839015fdc0e405f02c015e0a90470213ab1cb41ec0ee07503a01c80c60537203581a80c806282f014009f04e8253901bc0d0067832818c0af04270837c1a80cfdf06e835012fda0e606682b7c41de0e4067f570397f83c41de0e4ff06f835019ffe0df06a027ffc1de0e4067fe83841ba0d6ef072033c15fbe0d4067827f681ac0d4ea07303938813a03681ac07c01aff07c83d01d00d805bfc83a81d20a9e200cfb41cffc01c00c005702a00e0060018f100e20310167101c80cf05802bc123ac41fe0d806a033c18c0b704b01580a9c4038818006202ce203d81ae0be05802b414a0a00488230115760b0056828013a091045eb10e20384102079038f5635887102fc17804001fc0f2071010007c03bfa0fa07a03b01c20bce106782c015a099048fe83d01c20db06c83581940bb04d6702b813c08f042f101800ae056810005c02800876b07283501900c50608260102061020f6b07a03a01c20c105c0164092019bf05d0074030414804900c8027b584001e80e805c0164092019fd07c83c419e0af048f8838419e0ad04c824411dfa0fa07a037019a0bc056ce80fa05b01f00ec05401fff07583901ae0cf05f02ec16fc506b82f81700b7059029806dabc1c007d02e81580a801dba01c406001040432801b80c005e02900a8022000ff07d03841ae0be05bdd204f02600c2041010eb10bc02000fa07903401740b4038be02000fa07a03c8134079ac438807b03801980c9ac438814107801f40f2054020f1007bc407f83d81e20e106f02f015a091e203f41c20bc0568274123c405682a4123c407a02e014809e04e026c12e084c0040010407803700f8064028008,0x1337130812d9127612031186112310f410c510961067104f10200ff10fc20f930f640f350f060ee40ec20e780e2f0e000dea0dd20d6f0d3f0cf50c750c380bad0b570b0b0a710a2809df096f093308cf084f07dc0776071006c70671061b05c4056104fd04a40465040e03b7036b02f802a1025501ef01d90168011100e100700000) else (0x2e907141ca0e004f0260082021e406a034418a0c1058028013a099048823b841700b60500278132094044021bb583f81f00b603701840bc03b01b809b141600a0048823810bc80e106a034418a0910424001f40e206502e013c08a03c01865d0e282140cb8d8bf20be05c02c814c09601b70837c18209feac65d0e283f81f80f0070018009e03e0186282e016c0a004f026412e085f407203501980c806282f01700b2e205001000410187083241600ad0500264122088cbc63507d02f01640aa04d00eb041740b7050027c138096047022aaa013c03e00f00278839017c0b705802bc11c084e284e807c03c01d80c805401af8078038018008103f8183f41c20de06b8340132091d620fe03881bc0c9c406082bc123c406082b4123c507f03e41c80de06b834019a0c0050027c1380910427703501a00cf05f028013e084cf06282ec1600af050027c132084022f2033c17c0b005782b4109fe0e405f02c015e0aa04772033c1760b0057827c1090007f83d81c20d606a02f81770007e83e41be0d405e02e2000fd07a037c1b20d405e71018009f04c82475019e0be050027c132084ed610007f83f41f40f9077037815bfe0fa07b03901a80cf05f6b02e014009f04d826412c0860424001fa0f407302ec15a0a5ee07202f816e0b00578238109800be05b828013e099ff07c83901c20d406782fb9019e0b005782b414c08be8213607802d815c07001f00dc053dc0e406082f815e0a904702135019e0be05b828013e0848003841b00d40678324141fe0f907083501a00cd05072033c1820be05782b4109fa0ed07302b7880fd07302c015a08c80038419a0bb04e8247841ba0d6066eb03341760a004e8247841ba0d604eef83701ac0bc0500274119c405782b4123c20d605d828013a08ce203b01cc0b00568233e41b40d904ceaf03901a80cc064011002800c004ba05b02cf7c1a80b8050026c132094,0x15ca156414da146a13ea13a1134b12db12a9124312141187112410b4107710140fae0f3e0eff0e9c0e380de20d8c0d4d0d1d0ced0c3b0bd80b5b0b050aaf0a5909f5099e0947090a08b4084107eb077b072406c10678062205cc055904f604a0044903f3039d036e032402da02ab0262023301dd01ad0164011a00eb007800560000))) else (if page < 32 then (if page < 31 then (0x2000b804101f00e006002000e8050019c5040813bf41f20e106f0340141dac1f80f804081077683f81e00e00408107e01c00d406402e014009904a02239f83f81f00f004081072f03f81740b604f010407fc5057824409d97438a17e072838010007f03c81b807d9702740ba04f027007c03c01900ab8a0b6057824409dec0e8072033c17e0af05682ac109ac4cba1c50bf03f81980c804202000e2064030815007c037e506282f01600ad048821b901a80d10678314122084c705b02a014ffe0e406603041600af04e023811a084f907803a01b00c102080c32e17e015e0ab02080f7c41c20cc0640314182091e281380630007e83941c00d4066031417809cba00b604e026007c03801b80c804c02000b0023c41d80e806782c015e0918003f81f20e6064830416c0a9048c001fc0f906a83141700b6054f883901a80c506082bc15209104201078a0ff07e83781820bbd6212e032013c07c02f015009803fac438814103e81e40e2069ba01c40708078039ac40f207103501a7589740aabda8d5e5d02aaeaf07c01c40d406903300a7ab1c0c2f808003e81c40cc06101d8077588710102079038dc010007103581a006002baa817903701a007c03001780a404c004c105d82dc160021eac7032aa04b815c084032013c07c03b01800bc009900a804c025c112084fd07a03c41b80c1056f203801b40d6066032018a0c105782a413e0910427c83541820a902080c3901820af054827c11c088043e08104043c507203681ac0cc06082bc15a0a804e026412e09104302138a0c805e02e014009d04c824410bae0c505c0280132085c504e824411a086d406282f01700a004f0274132091042e783141600a0048823f781a80be050027c13a08e0426f836c1780a004e8252000e106a034019e0c90500277e01e00e906282a01136a0aaa0e004f02700c0041010f56381955010007f037019c0c805e01f00dc06002f0070013ab1c0caa80ae04202000fe06e03581900bc04f01f00ec06002f0026af2aa038010007f03701ac0c806002a013c07c03701800bc009e20e406a03141820a004c824411c0848003e81e40e205802780e005a029,0x1892181517f217a9176a171e16ae1662160915d9155914e614a914391378132212cc129d122011ca117e1128110510940ffa0fa40f330ecf0e520e080d950d3c0cfd0cbe0c990c670c0e0b8e0b4f0af80a780a3c0995094c0903085f081607b3079106d20661061805dc055f051604b3046a040603bd0357029601bb00ed00700000) else (0xe283801980c803001578a0e006603200ca060e283f81c00cc06401f80c1bc0d806803141820be058027c1280910477f83c418209f04881838a0ff07883901bc0cc064030413e091042017b5787141fc0cc06402b80e206fd4066032018a0c105d02b815a091e2838419e0910275fa056027008203df807783a41c80c80544001fe0ee06f035017c0bb05beb10b0038010007102a012404001f00cff83f41820b8058027c123ac43880ff03e0182f808003e81e40d605c02080f38a0c105b828013e0990475d005b020008a04101f00f006e030013008003e019005001a000ff07d03c41c80d4067030417c0b805b02c015e0a9bf02000fe06b02f013c07c03bbf45d106081c4082031c906082b414009d048823b3807bda8e7e0f00384001fc0ec04f01f00c005e02600fec835c17c0b805b82c8132036eac6af07002000fe07903881ac0c806002f01500a004d01f00c31b17e41820bb053025806da20c906282c01520a68003fc1dc0e406f02f81760b7d5e0fe02f815009e01fba0555003f6a357853819c06e03201780a8050027812401dc0c2fc08003f81c80dc06402f00f8076037e4067830416e0b005782138a14008f010407c03c01c008003e0138003f81e40e807102f013c07c037014c6006e02000f8064028008d5e17809403f01f008003e01a80c803701800a74487102f80ff07883841a00b004001f40f407902080f2aa008fb5840418207e03e6c032417009904b025010fac438807d03c81c40dc0650187101dc0de068033c18c08ee820fe07001f80c1c405782a4123fe0e7072036c1a80cf05f02ec16fa1c2c00f806602000c205e028008003be00cc06401840a204fe2835413c06102f813f5807141980c8002ff83841aa0cf062830412397438a0cc06401975881fc0be054027f703ac1bc0d6068033c19008e045db013c07c03b01c00dc04c02000f807402d1c01e008003a0130066082f8140081018f141e00e006603200e0060e506282e01600a90444600aa04501c0080032016e283fc1fa0e10275d004f02700b601b,0x177c173216e81691160715be152614c01450141313d4138b132712a71251121211ae115710960fe40f800f340ede0ec90e970e270dc40cf60c9d0c540bf00ba40b7f0ae50a580a020984090708b008160762074a070b06b5064f05f805b90589051904990450040603c70371033202f3028301f901af0173011c00d3007c003f0000)) else (if page < 33 then (0x1c506001e40e204101c00dc06002f014809b8a0f006603200e0065f806603201800b605702a0100071030814008203801b80bc053a20b005682741320910474001fa0e106f0340132091bc02000fe07903280dc053d58e0612e06002e815c0a804f02100c804f02000c0050004dd05d027013608ae28138093820a904c824411c08cc6c0b6057027808203fe2830416e0af054823b58997438a11806a01840b405402600e004001f00c80523004901c0080032013e2827c09dac4ba455504e00731c16c09804bd04100071037014009204501c00c004001900a4001fc0ec06e03081780b005001f0076e803781a80c105f027c11c08400e5d008c03781a80be050027c13008e04200e0040008de06a030417c0bb04f82441099e0c50580280122085e7e6af0bf03f81f80f803c01b80c806102a00fbe01c00a80300104073d40cc065826f5019e0c506082b815a09f04882132e87142fc0ef072038019e08003801b807c03b94019408a03801800a40117e815009802080e7901980c80628304140099048821c109c5067830415e0a804f82441093605b00f807003701900a4032007ff072035019e0c505f028013e0910425d20b883fc1dc0de05f027013008003e81e40e2061014f283141700b0054829b5707141980c8f107703a81d00e406803301600acc680b604f01fc07f97838a0cc06402e816c09e03f80ff8a0d5042de010007d03c81d80e2038014fc03c01c80c806082bc1520a404465d066032018a055022e5c05d02d813c03fc1057827c12208c0444001fe0ee07203781a80be05de081fc08203fba01c506082dc11c01e00c7141760b704e8264123c00d906a033c1900be050027c11c084d6207f037819009f97cba01c5067833413008a03f81e409e03e00feb10bf03901a80cd03f81e40c805e02a013c07d0007e83d01cc0dc06282f33c18008003881b80d804f02080f807803801780abf41c20de068033c18a0a004c024411c08c0430212e803f41c80d4067831416e09e042018404374018a0bb05b827808a041010ea8314098048022804e000f207603a01c40dc06802800e00611801b80a404001f00c8050023bc0d406782b814009f047021008203fe283b01820bb05802bc15a08e,0x196d18e2189817cd1777172016c9160815cc15a91560151414ca141613cc13a9136a133b12a3122611b3110c10a910600fc60f7d0f4e0ede0e440ded0dae0d310ccd0c5c0bdf0b2b0ae20ab00a400a01098e096b09070897084b080c07c3075f073006d7068d061005d10537049d044603a202fe0271020b01c2014500e100640000) else (if page < 34 then (0x19783880c002000b8058010e204001fe0ee06f02b4133c4072835415a099e204001fe0fd07082b77687101e00e00408107a083e01c007803055404c82441120060025f00fa07903601ac08203bcf06482dc15e099047021fd81ce0e106b833c13e099cbc1c4060010003801800870235783c018008003f81900c2050027810407c03001063605b02a0082039f106782c01520a004e8247c41a00ad0500274122088cb81c40600086fc02a0130090004ff03e01980c005d82a00e204c02000ec06e02fed455506001038a10107c83dc1c20cf05f827e5e0b603b00f806e0300148098011c507c838419e0c005f82b814009f04c02478a0f907083781ae0d0060028013e09c04882138a0f9070833c1800bf057028013e096048eb132e83e01e00cc06402000fa06e02c013c08a03801800a758997c38a0ff07083501a00a0048810003bc20dd06b83501a00cf066032414009ccbc1c507f83841a80d0060028012204001d007b8a0ff07083541400400084001fe0e106c034018a0a0fc07803b41980acdda0fc0780380102041e283fc1dc0de068032818c0bf04f82132e87141980c8035019b9f97e038a10007883b81800af04881f80f807802080c77687101c00910408106040fe0418003e41ce0d7064f141e00d106782440e0060c681c506b82f81700b205702a004f8d8aa80ae04f013c01e0048003f41e20e605d82c015a09101ddd22aa83e013807800e76a358155438a0e58003e41ca0e10628267579740aaa0e00305d0076833c1740ad04f01040430007c83901c20d40678314140084e283301900ba04e010407bba0d6062826f8a17007c03301900a804001e00e204f02080c2820fe07c03c01c00cf06602d815809c04001c40dc06a027812008203e01800a6820fe070033c1980b604001e40e206e027810407c030014f142e00f807003301900c005402000e204101f00c005197438a17007c03c01c0071030013c082030014eaf0b803e01980c804001c40dc0500278104060029f006602e415c0a004cea02e415c0a004c821008203fdda0f006482e414009904081079f85001f80f807803000e004101f00e0061f80f806002040e206102076b07e03e0102071f006603201720ae04cc001fa0e106f033c132091,0x19ad195418fd18c01876182a17eb179f174816f2169c1643158f155014fa14a414721433139c136a13061295120a117210e710260f990f1c0e820e2b0dd40d980d4c0cce0c820bce0b820b600b230acc0a590a00098f0943090408ba087b081507a4074d071e0686058604c70415037b02d4028b022801c2013500df00a000570000) else (0x3ab1c0cd62555067833018a0b705802bc1520a004e8244108071037014009e04c0248114033ac4aaa0cf06602bc1520a104e824409955419e0cc05782a414209102600dc04401f00cd550660320098048cf066032415e0a904e8246d4155419809c0260072aa833c1980c105782a4142091026008c03318032013008a03801b80a004001f00e8064020006002555066030415e0a9050024409804001180673c1820af054827c122084b5057f2aa833c1980af05482440980400116082ec15e0a905002440815541980980260062aa833c1980af0548244098039cf06603141820b805802a413209104765d0e28330190005e806282e01600a9042f2033c18a0bc058028013a0910466af0bf03f81f80f003801900a804f02080ef7816e0a004f827411c08b,0x92607fd077d06e306a4064e0602057504c3043603e0035302fd02be025801db019c015300e300560000)))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<2196 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<10859 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank) i else 0x40000000000000000000080000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009020008182012002001000024000000192200000000002000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<10860 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<10860 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<10860 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<10860 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<10860 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<10860 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<10860 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<10860 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<10860 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<10860 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<10860 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<10860 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<10860 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<10860 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<10860 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<10860 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<10860 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<10860 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<10860 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<10860 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<10860 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<10860 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<10860 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<10860 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<10860 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<10860 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<10860 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val)<10860 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val)<10860 ∧ rawSeed (1792+i.val)=rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val)<10860 ∧ rawSeed (1856+i.val)=rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg30 : ∀ i : Fin 64, refAt (1920+i.val)<10860 ∧ rawSeed (1920+i.val)=rootMask (refAt (1920+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg31 : ∀ i : Fin 64, refAt (1984+i.val)<10860 ∧ rawSeed (1984+i.val)=rootMask (refAt (1984+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg32 : ∀ i : Fin 64, refAt (2048+i.val)<10860 ∧ rawSeed (2048+i.val)=rootMask (refAt (2048+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg33 : ∀ i : Fin 64, refAt (2112+i.val)<10860 ∧ rawSeed (2112+i.val)=rootMask (refAt (2112+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg34 : ∀ i : Fin 20, refAt (2176+i.val)<10860 ∧ rawSeed (2176+i.val)=rootMask (refAt (2176+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<2196) : refAt i<10860 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_17 : i<1088
  · by_cases he0_8 : i<512
    · by_cases he0_4 : i<256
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
          · have h := seedPg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
      · by_cases he4_6 : i<384
        · by_cases he4_5 : i<320
          · have h := seedPg4 ⟨i-256,by omega⟩
            rw [show 256+(i-256)=i by omega] at h
            exact h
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
    · by_cases he8_12 : i<768
      · by_cases he8_10 : i<640
        · by_cases he8_9 : i<576
          · have h := seedPg8 ⟨i-512,by omega⟩
            rw [show 512+(i-512)=i by omega] at h
            exact h
          · have h := seedPg9 ⟨i-576,by omega⟩
            rw [show 576+(i-576)=i by omega] at h
            exact h
        · by_cases he10_11 : i<704
          · have h := seedPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
          · have h := seedPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
      · by_cases he12_14 : i<896
        · by_cases he12_13 : i<832
          · have h := seedPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
          · have h := seedPg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
        · by_cases he14_15 : i<960
          · have h := seedPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
          · by_cases he15_16 : i<1024
            · have h := seedPg15 ⟨i-960,by omega⟩
              rw [show 960+(i-960)=i by omega] at h
              exact h
            · have h := seedPg16 ⟨i-1024,by omega⟩
              rw [show 1024+(i-1024)=i by omega] at h
              exact h
  · by_cases he17_26 : i<1664
    · by_cases he17_21 : i<1344
      · by_cases he17_19 : i<1216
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
          · have h := seedPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
      · by_cases he21_23 : i<1472
        · by_cases he21_22 : i<1408
          · have h := seedPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
          · have h := seedPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
        · by_cases he23_24 : i<1536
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
    · by_cases he26_30 : i<1920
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
      · by_cases he30_32 : i<2048
        · by_cases he30_31 : i<1984
          · have h := seedPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
          · have h := seedPg31 ⟨i-1984,by omega⟩
            rw [show 1984+(i-1984)=i by omega] at h
            exact h
        · by_cases he32_33 : i<2112
          · have h := seedPg32 ⟨i-2048,by omega⟩
            rw [show 2048+(i-2048)=i by omega] at h
            exact h
          · by_cases he33_34 : i<2176
            · have h := seedPg33 ⟨i-2112,by omega⟩
              rw [show 2112+(i-2112)=i by omega] at h
              exact h
            · have h := seedPg34 ⟨i-2176,by omega⟩
              rw [show 2176+(i-2176)=i by omega] at h
              exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<10860, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<2196) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<10860, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<2196
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb5814f802d6149e00b5810f802d6081a00b5805a802fe1cbe00bf8141802fe1cf600bf82db802fe0b7200bf855f802fe20a600bf8578802fe12ea00bf8658802fe082e00bf80a083cf2016b040d005ac3e8c016b0441005ac10fc016b029f005ac257c016b06b1005ac1ab4016b068b005ac0c14016b03b7005ac30dc016b00bf005ac02d4072b0b5501cac0e9c072b0bdf01cac1a44072b039502a3c09bc0a8f0b0d02a3c307c0a8f0f3d02a3c0a040a8f06a302a3c1bc40d4d03b7830480ede04da103881cac1034072b029f01cac257c072b06b101cac1ab4072b021f01cac1dfc072b069101cac1d5c072b0c3701cac09bc072b00b501cac307c072b028104a840a0e081a0283814f80a0e12be0283835880a0e0d5a0283810f80a0e1cbe028383bf80a0e0d22028383ab80a0e186e0283813880a0e016a0283872c80a0e05060950805cc293c017306a3005cc1a9c017306ab005cc1abc017306dd005cc26fc0173095f005cc1ac4017306ad005cc1aa4017306a5005cc3d9401731061005cc017c01730577005cc3e8c01730f6f005cc04b401730441005cc10fc0173110d005cc0ff401730433005cc1dbc0173098f005cc07cc0173021f005cc100c01730141005cc1a2c01730305005cc197401730d8f005cc448401730acd005cc056c01730d0d005cc1d3c017300d1005cc022c017306f7005cc26dc01730c25005cc1bc4017303a7005cc02e416a901418351805060d4e01418355805060d5e0141836e8050612be01418358805060d5a01418354805060d4a014187b28050620c2014187d1805061ede014188868050607fa014184df805060ede014184c780506149e014180f98050608060141872f8050602820395830480e560c2a0395861b80e56221e0395841080e5602620395820680e56016a039585bd80e560d220395837880e5604e2039581418396202830e5f00a0c1a8c028306a700a0c1aac028306af00a0c1b740283095f00a0c1ac4028306ad00a0c1aa4028306a500a0c3d940283106100a0c3e8c02830f6f00a0c11040283110d00a0c0a7c028303fd00a0c26fc0283076f00a0c263c02830a4f00a0c07cc0283021f00a0c100c0283039500a0c443c0283082100a0c04c40283040d00a0c1dfc02830b7b00a0c39ec02830c3700a0c1eac028305b700a0c16f40283110700a0c02d402830b3900a0c394c028302830378404c600be013182bb804c601a6013180ad804c61512013184fe804c614720131843c804c602820131809882622072b0e5f01cac293c072b06ab01cac1abc072b06dd01cac257c072b06b101cac1ab4072b06a901cac1a94072b0f6501cac4184072b005f01cac15dc072b0fa301cac3dbc072b044101cac10fc072b110d01cac0a7c072b076f01cac263c072b01f301cac2774072b0c2301cac1a7c072b09df01cac087c072b020501cac096c072b0b4701cac0534072b054701cac034c072b00df01cac056c072b0c7b01cac2b04072b067d01cac21e4072b0acd01cac050c072b014101cac1b4c072b06bb01cac2624072b096f01cac1eac072b02ff01cac26ac072b0bef01cac0e54076f058701dbc1a1c076f0e7b01dbc396c076f05fb01dbc17bc076f0e5901dbc35f4076f0b6501dbc0fcc076f029501dbc0edc1dc1054784af8151e0d62054783568151e081a0547805e8151e0efe0c36804ac293c012b0e5f004ac0fdc012b0fa3004ac3dbc012b095d004ac3cf4012b10a5004ac1b74012b06af004ac1aac012b009502a3c2d840a8f012d02a3c07e40a8f040d02a3c1dfc16c501f98527807e612ba01f9879d807e603e601f9879e807e60dba01f98357807e60d5601f98353807e61f4601f987b7807e616a601f980a6807e616a201f982bb807e6221a01f9810f807e6087e01f9814f807e612be01f98358807e60d5a01f985ba807e601a601f98611807e601ce01f98074807e602b601f9834f807e6158201f9833e807e610f201f985a5807e6028201f982a2807e60a8e01f982a4807e6149201f9849f807e61ed601f982c3807e60b0a01f9834d807e6013201f98136830da012b0a4f004ac2574012b0f3b004ac07cc012b0f3d004ac1b74012b06af004ac1aac012b06a7004ac2d44012b0577004ac2d4c012b0e5f004ac0fdc012b110d004ac087c012b0fa3004ac1104012b029f004ac257c012b06b1004ac1ab4012b034d004ac32c4012b0abf004ac0f9c012b0e7b004ac1034012b0b89004ac3434012b0b75004ac0374012b00e7004ac03a4012b0c23004ac1a7c012b0b4b004ac1514012b0547004ac1524012b0a49004ac3dac012b02e7004ac0bac012b0c37004ac025403f30b5500fcc066403f3093f00fcc050403f30f810572407ce03f201f380fd807ce03e60e298367838a616c20e29871481aea16eb0a4f05bac3dbc16eb095d05bac1cb416eb09a505bac2ddc16eb0b75085dc10f4217701f9085dc42dc217701fb085dc07cc217710bb05b043f9e0c2a0fe787d183f9e08820fe7814f83f9e040a0fe787c383f9e20a60fe786428317a1ecb111f07b2c3e8c1ecb044107b2c0a7c1ecb0b0d07b2c44941ecb105307b2c3d941fcf110f07f3c08141fcf061507f3c3e1c19050f6587d183d9608820f65821f83d96223e0f65889083d9601de0f6587b783d96161a0f65814f83d96043e0f65889283d9620a60f6586e783d9606960f6584df83d9613fa0f6584ef83d9612be0f65835883d960d5a0f65835483d960d4a0f6585a483d9613ba0f65861183d9622260f65887283d9616c20f6580fd83d96066e0f65819a83d9608860f65834f83d9601e20f65889383d96186e0f65803083d96115a0f65869e83d9603b60f6585a383d961a4e0f65820683d9605e60f64869ec01541a7b09bf069ec04e41a7b0fe7069ec056c1a7b0155069e4373e1b9e112980ff81f82224f0fa30893c3dbc224f076f0893c10fc224f04410893c447c224f11210893c03c4224f09e10893c0a7c224f11250893c4394224f0b610893c1cd4224f012b0893c414c224d) (ReplayFast.packedGroup 3 0xb9872f802e6053e00b98357802e60dba00b9879e802e6017e00b9873d802e60ede00b984c7802e6149e00b984af802e60d6200b98356802e60d5200b98352802e61eca00b98830802e60aee00b9805a802e6221a00b987d1802e61ede00b98220802e6087e00b984df802e603e600b9802f802e6171200b98069802e601ba00b980ad802e6038a00b98566802e60da600b9817f802e6069200b98104802e618be00b983f6802e60172014181f38050616c2014181c980506140a014185d380506085e0141835d8050602860141844b805060abe0738805fc087c017f0fa3005fc1104017f029f005fc16dc017f05b9005fc2afc017f1053005fc25d4017f0cb1005fc105c028100b587d1802d60882))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x44100a0c257c028306b100a0c1ab4028306a900a0c1a94028303f700a0c097c0283026900a0c2d1c0283110f00a0c448c02830c3700a0c18240283026d00a0c0bc4028302e700a0c1fa402830b5500a0c1bc402830b6d00a0c42dc0283015300a0c30540283020900a0c30c4028301d700a0c3e540283028500a0c3f64028306d90371402e6043e) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xf3d00a0c02fc02830e7b00a0c1a8c028306a700a0c277402830c2300a0c1a7c028309e100a0c277c0283076f00a0c02d402830a4f00a0c443402830fa300a0c3dbc0283) (ReplayFast.packedGroup 0 0xa0c02e40283034b00a0c087c02830e5f00a0c0a7c028306af00a0c1b740283))))))
def a0 : List (Nat × Nat) := [(74,0x1740aaa0e4070033c1980c005782a414209e04e024411004c), (90,0x55506783301800af054824409803f), (92,0x1974aaa0e4070033c1980c005782a412204c), (95,0x1744aaa0e406783301800af054824410a04c), (152,0x1ac4180080030814009e04101f00e003a019), (160,0x1974aaa0e406783301800af054828412204c), (249,0xed6555067833015e0910408184098041), (252,0x2e815541dc0cf066030015e0a904f0270122061028013007c020), (475,0x1ca0c505b82c015e0a9), (1694,0x1ac41c00c004001c40a804902080dc03e019), (1767,0xd006782c01520a004e824411c084), (1970,0x65d2aa833c1980af054827412204c), (2035,0x19e0af0548280132091)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbf8888802fe222e00bf84a8802fe204e00bf8889802fe0a9e00bf8611802fe0a6a00bf829b802fe017e011d8345804760cbe011d8330804760cb6011d881c804762242011d87168047607f6011d85d780476012e011d802b804760136011d8852804761c5e0892805fc1a84017f0fa3005fc1104017f0f6f005fc10fc017f0443005fc087c017f029f005fc183c017f110b005fc443c017f00b9005fc445c017f1113005fc308c017f0537005fc15fc017f0535005fc3cf4017f06dd005fc1abc017f1111005fc2544017f1053005fc257c017f06b1005fc1ab4017f1069005fc30dc017f095d005fc317c017f0d09005fc4024017f0fc3005fc2ebc017f0bf1005fc015c017f111d005fc4294017f034b06e7402e612be00b98358802e60d5a00b987d1802e6043e00b98834802e6186e00b9814f802e6088200b98307802e6221600b98887802e622361122804ac087c012b0fa3004ac1104012b029f004ac02e4012b06ab004ac1a9c012b06a3004ac02fc012b05b7004ac16e4012b1053004ac25d4012b011d004ac0984012b025b004a40476149e011d84ae804760172011d8355804760d4e011d8351804761e76011d814f80476043e011d87d1804760882011d805f804760b6e011d82dc8047612ea011d88528047603e6011d86588047616c2011d821f804760f56011d88908047601de011d84af804760d62011d8356804760eb2011d861b8047620a6011d81fb80476157e011d820b804760d42011d805a804761cbe011d8886804761ede011d8887804760282011d812c804760286011d888e804760d22011d83ab804760aee011d829c8047604e2011d8069804761a8e011d872c80476023a014b813c8052e20ba014b80458256a0283013900a0c2d4c02830db700a0c05340283099900a0c15641a8d00bf84ae802fe017200bf8355802fe0d4e00bf8351802fe1e7600bf805a802fe149e00bf872f802fe043e00bf87d1802fe1ede00bf8220802fe087e00bf814f802fe1cf600bf80a0802fe1fce00bf862f802fe017e014b88878052e0832014b83198052e05fe014b88528052e00c2014b88908052e03e6014b80948052e0286014b87cd8052e03f2014b86a38052e1b52014b82ba8256a0287040300a1c0bcc02870b8100a1c33ac0287056f06a340506043e0141872f80506053e0141873d80506017201418355805060d4e0141835180506016a0141852780506221a014187d1805061ede014184ae805060286014181088050607c60141810480506040a0141889080506221e014180a08052e16a6014b87618052e05e6014b812f8052e04b2014b884f8052e16aa014b88528052e02960d4680a0c0fdc028306ab00a0c1a9c028306a300a0c1a8402830a4f00a0c2574028301410132c447404cb02650136c429404db014d0136c04e404db0d470136c22b404db05590136c0554109d0211805c808460d5602118353808460d4602118108809b604c2026d812d809b604d200948108c293c042300b50108c02e40423021f0108c397c0423029f0108c39ec042301430108c0fdc042306ab0108c1a9c042306a30108c3cf4042306dd0108c1a840423110d0108c3e8c04230f6f0108c257c042306b10108c1ab40423095d0108c100c0423110f0108c084404db02ef0136c0bcc04db0b810136c097c04db02590136c30dc04db0b550136c15bc04db0c150136c429404db111d0136c052c04db00dd0136c036c04db0b890136c14e404db0d470136c337404db089f0136c252c04db093f0136c0d2404db0a490136c1fb404db0b4b0136c0f9c04db069f0136c3e3418450211888780846149e0211805a8084601720211810f808461cbe0211814f808461cf6021180a1808460d5602118353808460d4602118350808461f46021187b7808460882021184ae8084604da0211888e80846223e0211810880a0e04ca0283889080a0e0c520283885280a0e1f36028386a380a0e0816028382ba80a0e1eb2028384e98256a04db06ab0136c1a9c04db06a30136c2d4c04db110f0136c293c04db00b50136c050c04db03f70136c3f0404db110d0136c087c04db0fa30136c3dbc04db043f0136c0a7c04db03fd0136c257c04db06b10136c1ab404db03eb0136c0fd404db05770136c050404db08210136c2ddc04db00d30136c147c04db09750136c308c04db00dd0136c036c04db03e70136c1a7c04db07a50136c2d2c04db09510136c163c04db02e70136c4464186d014381fb8050e12ba014383558050e0d4e014383518050e1e76014383508050e221a014387d18050e1ede014384af8050e0d62014383568050e216e014380f98050e16aa014388528050e05e6014381788050e05d6014381348050e04ca014385a98050e186e014384a88050e221e0143888e8050e1b6e014388918050e0a8a0f8e80a0c293c0283057700a0c14e4028306ab00a0c1a9c028306a300a0c257c028306b100a0c1ab402830b7700a0c034c02830e0100a0c308c028300e900a0c30dc0283069f00a0c0b9c02830b4b00a0c25440283002f05ca402fe069600bf805c802fe0d5600bf8353802fe0d4600bf8350802fe149e00bf872f802fe043e00bf87d1802fe1ede00bf8220802fe053e00bf84af802fe0d6200bf8356802fe0d5200bf87f3802fe18be00bf862c802fe188200bf83f0802fe1b9e00bf8887802fe16de00bf8590802fe1fda00bf83d9802fe07c600bf888e802fe0a7200bf85a9802fe087a00bf82e7802fe1c0200bf83f4802fe04da0c36805cc293c01730e5f005cc087c01730fa3005cc3dbc01730441005cc0a7c0173095f005cc1ac4017306ad005cc1aa4017306a5005cc1abc01730f65005cc1b7401731061005cc2774017309df005cc3cf401730577005cc308c0173069f005cc02fc017300b900a0c0d2c0283014100a1c3f9c02870c5f00a1c316402870c4100a1c1f840287110f00a1c2dbc02870b2100a1c1ecc028703e300a1c14e402870b4700a1c10f4028705cf00a1c3804028707e900a1c09b4186d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x549005fc1514017f0c59005fc3104017f07e1005fc373c017f07b3005fc1734017f03e3005fc3264017f07c5005fc0fbc1ea100b987d1802e61ede00b98220802e6087e00b9814f802e6088600b9805f802e60dba00b98357802e60d5600b98353802e60d4600b9805c8047604ba011d882984452017f095f005fc1ac4017f06ad005fc1aa4017f06a5005fc2774017f09df005fc308c017f0b490889402e612be00b98358802e60d5a00b987d1802e6043e00b98834802e6186e00b9814f802e6088200b98307802e6221600b98887802e61ede00b9821f802e6088600b98886802e612ba00b98350802e61e7a00b9879d802e616a600b986db802e60dba00b98357802e60d5600b98353802e60172) (ReplayFast.packedGroup 2 0x11d87f380476221e011d87d180476087e011d8220804760172011d804a804760606011d872e8047612ba011d8355804760d4e011d8351804761e76011d8345804762242011d807780476060a011d805a80476149e011d87b780476053e011d819b804760696011d869380476214a011d80f98050a017f))))
def a1 : List (Nat × Nat) := [(74,0x555072033c1980c005782a412204c), (92,0x2aa833c1980c105782a412204c), (95,0x2e803781a00cf066031416c0b0054828013e098048823810804101f00e006e023), (142,0x1970aaa0d1067833015e0a9050027c12204c), (160,0x174018009e04c02000c2050027812408203e01c00dc040019), (161,0xd5e65c06002fc15e09f04001840a804f024810407c019)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6b1002dc1ab400b7095d002dc1a2c00b7065f002dc196c00b70303002dc0edc00b71039002dc3e1c00b71121002dc30dc00b703fb002dc0f8c00b70c31002dc03bc00b7008b002dc02d400b700bd002dc006400b7009b002dc22a400b70835002dc155400b7005b004ac025c012b10a9004ac0564012b0e2f004ac25ac0129009b800c8026e017a009b82b48026e009a009b804d802e6123600b984cb802e6152200b9804b802e607e600b98611802e60a9200b98203802e60d3e00b985a5802e60d4600b98353802e60de200b9830d802e6050200b9816b80b4a016b095f005ac1ac4016b06ad005ac1aa4016b06a5005ac11d4016b0445005ac2d1c016b069f061140256087e00958220802560606009583458025607e20095879080256012a00b585c5802d6215200b58355802d60d4e00b58351802d6214a00b58094802d6027200b58718821e2012b065b004ac197c012b03f1004ac3c84012b076f004ac016c012b09bf004ac263c012b0129004ac38c410f1008b87d18022e0882008b800e8022e0d96008b83078022e053e008b87c38022e1862008b81f18022e2072008b81fd8022e12be008b83588022e0d5a008b81db8022e186e008b832d8022e0cc2008b847d8022e087e008b81828022e1842008b83458022e2242008b81818022e0cbe008b81f88022e0d9a008b87908022e1ede008b81708022e04ba008b804a8022e0ede008b879e8022e00b6008b8045802d6131e00b58351802d6013600b580aa802d60d4e00b5805a802e61dda00b98732802e6137e00b985aa802e61c620a0e805ac0974016b1055005ac30d4016b06f1005ac0fbc15210095812e8025607c6009584af802560d620095835680256186e009583458025622420095821f8025608820095818180256060a009584ae80256171600958854802560d5600958353802560d460095804a802d6013600b580aa802d6016a00b98776802e620aa00b9861a802e612a200b981f782a42016b00ef005ac0c0c016b0305005ac0fc4016b0f21005ac4294016b0129005ac04e4016b0e31005ac2c7c016b0879005ac361c016b0423005ac0524016b0fe5005ac4164016b0e1d035d402560d420095812e802560ad2009581f8802561e42009584ae8025620ae0095877680256214a0095809c8025618da0095842780256223a009581f680256048a00958310802561e3208308045c3c840117095f0045c1ac4011706ad0045c1aa4011706a50045c277c01170b490045c016c011708350045c238c011703ef0045c44740117024503e34016e0ede005b84c78016e1c5e005b809c826fa003b0fa3000ec3dbc003b0441000ec10fc003b029f000ec257c003b06b1000ec1ab4003b06a9000ec1a94003b110d000ec02e4003b0a4f000ec02d4003b0095000ec109c003b068b000ec0c14003b065d000ec196c003b0303000ec0edc003b1121000ec3d3c003b0c37000ec03bc003b0b61000ec0474003b110f000ec052c003b0e5d000ec02fc003b0f65000ec2e2c003b1061000ec1dbc003b09e1000ec3cf4003b0577000ec14e4003b005b000ec263c003b0735000ec1d3c003b00db000ec0624003b08a9000ec0074011709490045c07cc011703e30045c3e1c01170d7d0045c17cc011706170045c09bc01170f630045c1b3c011706f70045c07dc0117008b06f4407ce0ede01f384c7807ce00b601f3829c807ce18da01f38427807ce137e01f3809e807ce069601f3812f807ce21a606ce80a5c0a7c02970fa300a5c1104029700b900a5c02540297011d00a5c443c0297065d00a5c196c02970f4f00a5c2d840297095f00a5c1ac4029706ad00a5c0edc02970c3700a5c1a2c0297112100a5c02d402970a4f00a5c4434029706a900a5c1a940297014b00f9c1a8c03e706a700f9c1aac03e70f6500f9c2e2c03e7106100f9c327c03e709dd00f9c277c03e7057700f9c14e403e70c2300f9c1d3c03e7069f00f9c036c03e70b9705a34052e053e014b87d18052e0882014b805c8052e012a014b808e8052e221e014b832e8052e0cb6014b87a78052e16c2014b84af8052e0d62014b83568052e076e014b861b8052e0d16014b88908052e0cbe014b805a8052e149e014b88868052e12ba014b879e8052e1e76014b87e08052e16a6014b836e8052e1716014b83558052e0d4e014b86518052e1b6e014b80a5807ce07c601f380ff807ce03e60211881c8084607f6021181088087e0e9e021f80fc8087e01b6021f821e8087e1c5609268108c102c042305750108c3d8c12b501f98391807e61c0201f98073807e60aaa009680f9c07fc03e703e300f9c17cc03e7061700f9c3d8c03e706cf00f9c256c03e701f700f9c2f8403e7013d00f9c15d41555014b814f8052e1f46014b82208052e076e014b832d8052e087e014b81828052e1f0e014b86be8052e0be6014b830b8052e07f6014b81378052e1ec6014b83678052e183e014b84ad8052e03ee014b81f28052e0aea014b804583f72023b0205008ec18541f0d00bf84ae802fe0d5600bf8353802fe0d4600bf879d802fe0d4200bf87d1802fe088200bf805c802fe012a00bf832e802fe053e00bf832d802fe1e9e00bf85b0802fe087e00bf8345802fe224200bf8077802fe016a00bf8527802fe221a00bf87b7802fe017e011d81fb8047604b6011d812f8047604b2011d888780476214a011d888e8047603e6011d82bb804760e9e011d86a38047601b6011d84c28047620ca011d8524804761846011d85a581a7a017f0fa3005fc10fc017f0441005fc02e4017f0095005fc0c0c017f0e5d005fc1aac017f06a7005fc1a8c017f06a1005fc1974017f029f005fc196c017f0f4f005fc2d84017f068b005fc4484017f00f3005fc257c017f06b1005fc1ab4017f03b7005fc30dc017f0305005fc02d4017f0a4f005fc4434017f021f005fc3f9c017f110f005fc0474017f0c59005fc3104017f07e1005fc373c017f00bf00a5c1ecc0297095b00a5c0f8c0297111d00a5c0f940297008b00a5c31541529) (ReplayFast.packedGroup 3 0x9b84df8026e2032009b85078026e03b60c1c804ac183c012b095f004ac1ac4012b06ad004ac1aa4012b095d004ac04e4012b013d004ac4294012b0513004ac2e6c012b0f25004ac3f5c16c1008b802d8022e1f46008b800e8022e0d96008b83078022e0d9a008b87908022e0882008b84af8022e0d62008b83568022e0d52008b84ae8022e07c6008b82db8022e0412008b83af8022e1842008b86848022e2242008b862e8022e20d2008b861b8022e124e008b85db8022e0272008b83678022e1736008b87a58022e1e4a008b85b08022e07ba008b87eb8429200b70fa3002dc007400b706cd002dc15a400b706cb002dc183c00b70f21002dc3dbc00b70441002dc10fc00b7029f002dc257c00b7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xf21004ac10fc012b0569004ac0064012b0f85004ac02f4012b005b004ac3dbc012b0441004ac2574012b102f004ac0bfc012b0d09004ac4484012b0b55004ac3f0c012b00f1004ac2e5c012b10b7004ac14e4012b0095004dc026c01730b0d005cc1aac017306a7005cc1a8c017310a5005cc2d4401730d43005cc098c01730621005cc0fcc11f1) (ReplayFast.packedGroup 0 0x12b0fa3004ac0074012b06cb004ac1b34012b))))
def a2 : List (Nat × Nat) := [(14,0x155419e0cc05782a412204c), (45,0x2aa83941980af0548244098019), (69,0xaaa11806602bc152091044813003e019), (74,0x2aa84601c00d506602bc15209102600dc03e019), (90,0x555066027809801e), (142,0x1ca0c505802a4132091), (252,0x1800b6040010407c03c01c00dc04c02000f806402c008)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9d887b802761bf6009d875d802761d1a009d8305802760172009d805a802760f66009d802880276005e009d8391802760eb6009d806e80276056a009d84238027607da07fa804dc081c01370411004dc01340137095d004dc1cb401370ed1004dc0a8401370611004dc099c0137043f004dc110401370f6f004dc1a2c013707ab004dc2e8c013702ff004dc308401370f03004dc1f84013707db004dc2b140137084b004dc2d8401370417004dc3bd401370315004dc3bf4013703e7004dc1f3401370fd3004dc1b34013700b9004dc3d74013703ed004dc3c840137008d004dc159c01370b55004dc3ddc01370f5b004dc408401370177004dc035c01370f7f004dc056c01370189004dc075c01370583004dc343c013709bd004dc144c013706cf004dc22cc01370861004dc263c1a9d004d814f801361f46004d822080136003a004d8365801360c1e004d804a80136009a009b88878026e040a009b81338026e190a009b808e8026e00b6009b83d58026e1842009b83f08026e158a009b85758026e0bfe0b34802dc099c00b7076d002dc18a400b707fb002dc16e400b710250774401361f46004d800e801360d96004d822080136053e004d81f88013600b6004d80268026e0436009b812e8026e1dee009b80458026e0c52009b83158026e0c5a009b859e83c9a01170fa30045c11040117029f0045c086c0117025d0045c3bdc011702e10045c0254011702090045c1d2c01170f230045c307c011705cd0045c1f1c011703ef03c14013600b6004d87d180136003a004d8366801360ad2004d84af801360d62004d8356801360d96004d804a80136186e004d8790801361b82004d87e9801360882004d821f801360d52004d805a80136017a004d80458013601b6004d80268026e1f72009b86118026e0d3e009b804d802760f56009d817f802761a12009d87a48027616aa009d85b080276216e009d8506802760dee009d824982d2a0137009b004ec257c013b06b1004ec1ab4013b0fa3004ec0074013b06cb004ec0254013b0c37004ec022c013b0155004ec02d4013b005b004ec183c013b06cd004ec3c84013b0f6f004ec0a7c013b095d004ec4484013b009d009ec04e4027b014d009ec22b4027b043d009ec42dc027b01fb009ec2d54027b0b61009ec39f4027b02e3009ec3424027b0ec5009ec2c2c027b102f009ec09c4027b0fdb009ec19bc1cb101398852804e6137e01398351804e6161a0139835581a9a013b1121004ec026c013b095f004ec1ac4013b06ad004ec3e8c013b001d004ec1b2c013b0095004ec30dc013b008b004ec067c013b005b004ec1104013b029f004ec09ac013b0f57004ec3bdc013b0b61004ec3424013b0629004ec2d54013b0c5d004ec33e4013b0921004ec0f740d9d009b84af8026e0d62009b83568026e1f46009b800e8026e0d96009b804a8026e186e009b80458026e009a009b805a8026e00b6009b83078026e0d9a009b87b78026e0882009b821f8026e053e009b84ae8026e07d2009b810a8026e1842009b853c8026e1862009b83d58026e205e009b82de8026e176a009b82118026e02a6009b88908026e0536009b814c8026e16aa009b80778026e1856009b84b58026e11ea102a804ac3e8c012b0c6308344022e016a008b80458025600b6009587d180256003a00958366802560ad200958365802560c1e00958790802561ede0095822080256087e0095814f8025612ba009583cc80256017a0095800c802561f0a0095804a8026e04d6009b804e8026e2242009b87ab8026e01e2009b85cb8026e16c2009b82aa8026e0a72009b805c8026e0c42009b84518026e16aa009b87e18026e1562009b804d804e61a9a0139862e804e619f2013981ee81b3a013b0fa3004ec0a7c013b07ab004ec0d44013b0c2103f0402561f460095800e802560d9600958366802561e420095821f802560ad20095800c802561f0a0095805e802560f32009580458025600b600958307802561ede0095822080256053e009584af802560d6200958356802560d52009583528025612ba0095839680256012a009d84b5802760136009d8890802760f56009d85f7802761842009d8684802761e92009d872c8027616aa009d85b0802761eee009d804e804e614f60139809c804f604c6013d817b804f605f2013d805c804f61d4a013d87a6804f60cda013d8335804f60fd6013d81fd804f604de013d87c7804f6183e013d809e8052615e6014986d7805260b9a014982f78052615d607ec809ec136c027b013b026f404e612be01398358804e60d5a01398354804e60d4a013987d1804e6003a01398366804e60d9601398045804e6017a0139800c804e61e420139821f804e60ad2013987c2804e61ede013984ae804e6012a013984b5804e6053e01398220804e600b6013983cc804e6013601398890804e60f5601398684804e616aa013987a4804e616c201398396804e61eee0139804e804e60c1e013985f7804e61cb201398610804e61fa6013983f0804e60fb60139820b804e61f8e01398575804e607ce01398137804e60bf6013982f7804e6183e0139878c804e6050a013982e6804e60172013983a4804e6017e013984a8804e609b6013984da804e61a3a1066805fc0b5c05a500b984af802e60d6200b98356802e60d5200b98352802e6223a00b9822e82d22013b0fa3004ec3dbc013b0177004ec1eac013b0c21004ec183c013b029f004ec2fbc013b0799004ec15a4013b0441004ec1554013b0539004ec28fc013b0d4d004ec10d4013b009d005cc1f84017307db005cc2b1401730fc7005cc2bac01730315005cc09bc01730601005cc204c01730f1908554027604c6009d817c802761e9a10aa804dc0064013700bd004dc15a40137060f004dc3c840137095f004dc1ac4013706ad004dc1aa4013706a5004dc104401370b97004dc18a401370555004dc14e401370bb5004dc0fec01370097004dc027401370a79004dc0fa401370ef7004dc098c0137111d004dc11741691) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xf5f009ec230c027b0e75009ec198c027b0423009ec399c027b07e3009ec2d54027b041d009ec0d8c027b0c79009ec24140a2500dd872f803761d5e00dd88778037604ea00dd860f803760b9e07e8806bc308401af095d006bc1cb401af06bf006bc1b0401af06c3006bc1b1401af0773006bc27dc01af10b9006bc392401af0b8f006bc312401af0edb006bc239401af0431006bc39f401af0b61006bc037c01af01a9006bc075c01af0b55006bc291401af072f006bc251401af0511006bc39ac1c79009d8610802760136009d852780276040e009d84ae802760e5a009d83f0802760fb6009d84258027606a6009d81a88027607ce009d87e9802760d96009d835f802760d82009d8361802760d8a) (ReplayFast.packedGroup 2 0x52603ae014985278052616c2014980468052612be01498358805260d5a0149861b8052612ba014985aa80526156201498397805261a62014985cf8052617b601498096843a2027b095f009ec1ac4027b06ad009ec0374027b0c37009ec397c027b05b5009ec173c027b05d1009ec1fa4027b))))
def a3 : List (Nat × Nat) := [(38,0xaaa0cc05782a412204c), (45,0x7203501980c806283041700b60578264122088), (69,0x7203241820af054827c130091), (74,0xc105b82bc152091), (77,0x2aa83301920c1057826412204c), (78,0xaaa0cc06482c015e0a004c824410804c), (92,0x555066027009801c), (95,0x6082f01760b205782a813403a), (107,0xaaa1c407203801980b0057824410804c020808003e01d), (110,0x1c80cf06482dc1600af04c823811a084), (156,0x1abcaaa1c50700330190060), (158,0x2aa85f82c00e407003501a00cf06603241600af054026411c08d0458220108071027813007c020), (164,0x2aa85041fc0f007003301800b604001a80c804f02600f8052020)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2d80c4800b60a3a002d80168086e1122021b85a88086e10fa021b853b8086e19c6021b85d48086e12ee06ba810ac1a9c042b06a3010ac2d2c042b069f010ac308c042b0055010ac0064042b00db010ac15a4042b043f010ac3e14042b093f010ac263c042b0209010ac037c042b06cf010ac268c042b0211010ac053403fd0211821280846017a0211802a8084617ce0211835e8084614e20211854d80846115e02118293808460f52021183c7808460a62073680a7c0154029f00db00a7c10fc029f020900a7c0064029f056900a7c3e14029f09b900a7c163c029f098900a7c26d4029f06ab00a7c1a9c029f06a300a7c2d2c029f069f00a7c308c029f058b00a7c26cc029f070f00a7c1c14029f079900a7c02f4029f00e700a7c037c029f0fb500a7c249c029f055500a7c024c029f009700a7c0844029f09a300a7c2364029f014f010ac2a6c042b01ff010ac22bc042b07a9010ac1e3c042b052b010ac14c40e6d021182b480846017a0211800c808460f32021180738084601b60211802a808461f6a021182aa8084601260211849380846083a0211829c8084607da021182ac808460d4e021183518084607e2021186bc80846087e021187c280846127e021184c7808460b1e021180e28084601be0211806c8084602760211867780846033a021180c88084610fa0211835e8084616220211835d808460c4e021181b88084607a6021187c1808461236021180ff808460022021181f98084608460211849b8084613e6021186628084607ce021185af80846082e08628104c147c0413052307da407fe01be01ff848d807fe0a6e01ff8353807fe0d4601ff85a5807fe0d3e01ff8611807fe017a01ff800c807fe01b601ff802a807fe14f201ff84c6807fe002a01ff876e807fe002201ff85af807fe129a01ff8688807fe087e01ff87d1825620023001100ffc003403ff0edd00ffc285c03ff051f06cc407ce0d7a01f381e9807ce076a07ae8024c15dc0093014707f04011e071e0047818481f8a003706af000dc1acc003700e7000dc037c003700db000dc36d400370b1b000dc161400370a1b000dc263400370b03000dc004400370a3b000dc15140dfd001780168005e0a72001784f18005e1f6a001784268005e129e0017800b8006e0092001b80238006e003601f38355807ce0eaa01f385b982bf203b7098f00edc3cec03b7093f00edc278c03b7001b04264067e16a6019f85a88067e14ce0b56806bc058c01af0873006bc157410d1009d861080276040e009d872f802760be6009d82fb802760c16009d80ad8027601a2009d836080276087e009d82208027605fe009d872d8027601ae009d86d8802760fc2009d8150802760c32009d815180276181e009d818780276068a009d873380276105e009d8323802760bf2009d862b80276100a009d820e802761ed2009d820480276053e009d814e80276013a019f82798067e0932019f82778067e09e2019f82568067e09ea019f884383c02013b095d004ec1cb4013b09a5004ec1044013b060b004ec1b04013b043f004ec1104013b0ac9004ec0bfc013b0207004ec3084013b015b004ec0344013b0e5b004ec397c013b05f3004ec17dc013b00d7004ec303c013b030f004ec0d14013b0651004ec315c013b07df004ec1f84013b029d004ec3c44013b07b3004ec1864013b0e67004ec232c013b0317004ec173c013b02a3004ec36c4013b02a1004ec20bc013b0647004ec17e4013b0805004ec430c013b0817004ec3964013b081d004ec0a4c013b0d97004ec0fec013b0423004ec36b4013b06a9004ec3da4013b0409004ec0a7c013b0405004ec0274033f0f7100cfc3fb4033f00d500cfc039c033f019f00edc137403b7051500edc135403b70d2106694067e03ae019f80c48067e12ba019f83608067e087e019f86c28067e1562019f80cf8076e095601db82548076e1432049480cfc2574033f018900cfc1b04033f043f00cfc3614033f0ab100cfc075c033f072d00cfc2694033f109900cfc425c033f0cd700cfc288c0a2d015b83058056e0d82015b821f8056e0882015b817f8056e040e015b83ef8056e0ba2015b860f8056e0ea6015b80aa8056e1cb6015b86fc8056e04620c0e80aac17dc02ab05f300aac194c02ab064904f94035e117600d782da8035e126600d7878881d4a005f0f8d0017c211c005f0c230017c00bc01af069f006bc1bc401af0a59006bc1a9c01af06a305a54034606b600d1869f8303a013b043f004ec1104013b02ff004ec10f4013b0f77004ec3714013b108b004ec399c013b0b17004ec0c441ce9009b86108026e0136009d852780276040e009d820880276009a009d84ae802760e5a009d804e8034607ee00d1812d8034604c200d1813480346016a00d1805c8034601ae00d1821f80346088200d187b780346174600d183658034605fe00d181a4803461cbe00d183f68034601ba00d180a58034601a2015587bb805561b8a01558860805560c32015584fd805561a4a015581d48396a02970c2100a5c081c029707ed00a5c04f40297065900a5c0524029707e900a5c230c029705b500a5c172c029707b300a5c0e5c02970a0500a5c0c5c02970a2b00a5c1ed4029705f500a5c17fc1f55014981428052604f207b2809ec3964027b038b009ec2814027b1035009ec0a3c027b0c33009ec09cc0fd100d185278034612be00d18358803460d5a00d1806e80346186e00d1805e803461cbe00d182b380346017200d182bb8034607ee00d185b080346011a00d18068804f601be013d80ad804f60312013d80eb804f61b0a013d809e80526183e014983d9805260292014b844c8052e0fd2014b834d8052e07de014b811e8052e04f2014b83448052e1956014b872c8052e005e014b81c68052e09b6014b84a88052e029a014b80968052e1f3e06ae80a4c0c2c02930e5f00a4c09cc029305cb00a4c39640293042d00a4c052402970e6700a5c0d140297032500a5c396c02970df900a5c304c02970cab00a5c0ea40f79) (ReplayFast.packedGroup 3 0x1182c780046029e0011810a8004619de0011809d8004600560011820e800460d4e001183518004616960011834f8004618460011849f80046131e001182cd800460b32001182c6800460b1600118213800460e0e00118388800460e160011838280046017a001180728004601be0011806c800461236001180ff800460022002d8211800b602a6002d87e1800b6033a002d8294800b60eaa002d8297800b60a66002d80168021e200a008784698021e010e011986fe804660232085080cec1e64033b01c500cec039c033b0a9100cec2c0c033b009700cec2544033b080300cec10d4033b019d010dc154404370885010dc1aec04370f47010dc07cc04370e630365400b616be002d84c7800b6038a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb4b0008c1a7c00230c230008c166c002305970008c26cc002300bd0008c06a4002300df0008c0854002300110015c3df400570a030015c289400570a790015c22bc005705270015c1ea40057078f0015c14c40e6d001184d98004600aa0011800c8004601b6001182b480046087e001187c2800461312001184da800460d5600118104800461372) (ReplayFast.packedGroup 1 0x8c053c002300550008c036c0023043f0008c0824002300190008c15a400230f850008c26e40023058f0008c2624002309b50008c1aac002306a70008c1a8c0023))))
def a4 : List (Nat × Nat) := [(8,0x1c50a081c80b405902b013009004101b807c032012), (11,0xaa81c508f046016c05402780e005202000f8074036019), (13,0x70232e87142820b602d01640a804f01f00e006e028010007c03a01900b0048014004), (23,0x32f15542380ba026012007802000f807402800c), (35,0x39c1b00d00678324152088), (36,0xbe02000fa079035813408201d), (77,0xaaa0e406603241600af04c824410804c), (78,0xe4068033c1980c905c82bc14009e04c824410804c), (104,0x3901ae0d006783281920af0500264110084), (107,0x2f012804001e40e205801c00c0052026), (158,0x7883b81d40e406803301920b0057824411c08d), (164,0x3ac1980af055827011a084), (165,0x3c41dc0e407003401980c9062830016c0b005782a013c09c04c8244108020), (167,0x1c50a081c80b4056026012008203700f8064024008), (170,0xdb06582e413a091), (173,0x1a00cc06583241720a004c824411c084), (207,0x174023009e04e02600b0037), (237,0x76a357974023005a02a00e005202000f806402800a), (249,0x3b583f41ec0ee070837817607e), (255,0x6340a081c80bc05a02b013c08203801b808803e019), (260,0x46008a037010007c032005), (264,0x76b357955038a11e07c81840a804e02080dc04401f00c8048012004)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1198217804660b32011984c5804661182011982168046617b60119885e804660d56011984a9804660d4e01198030804660d460b56808bc1eac022f1083078e4041606960105820d804160f560105822080416087e010586f080416020a011784a98045e0ec6011783bb8045e15e2011788148045e217a011784fe8045e00ea011784b78045e02fa011780dd8045e02260aa28082c0d2c020b0af90082c1ab4020b06a90082c25c4020b072d0082c1eac020b03df0082c4114020b0105008bc2d5c022f0061008bc26fc022f10a5008bc331c022f06ef008bc42cc022f0ffd008bc3ffc022f0b0d008bc39ac022f0b9f008bc2e64022f0995008bc1aac022f01bb008bc044c022f094d008bc02dc022f0ac7008bc01d4022f090d0661404160ade0105857c804160d5a01058354804160f5601058351804160dea01058353804160df20105835580416016e0105857880416217a010584fa8041600ea010580be804161b9a10108081c35dc020706230081c11040207020d0081c326c02070c2f0081c18a4020700df0081c3f540d9500e3832b8038e0cba00e383308038e118207b6806fc3d8401bf0629006fc31440fbd009381fb8024e0882009387908024e0d96009380448024e05520093814e8024e041a009383118024e0e66009383988024e213a009380498037e1aee00df81168037e048a00df88478037e125e00df86798307a012703f70049c110401270f210049c1b2c012700890049c0a74012702a90049c0164012706230049c0834012707330049c1cc40127109d0049c176c012705670049c36b4012706f90049c101401270c9b0049c31dc012706a70049c1aac012706af0049c1acc0127072d0049c034c012705b30049c085c012709a10049c175c012705d50049c3d84012706f10049c378c012707df0049c15bc012703e30049c081c012706290049c33540127036f0049c0cbc012710c10049c1edc012700d50049c17bc012705f50049c0fe4012700e10049c3a04012707970049c21bc012703450049c0fec012700630049c398c012706fb0049c208c1c3d0059831180166041a005982ed8016617a2005983998016608820059864d80166087e00598182801660cba00598330801660126005983db8016618c20059880e801660baa0059863281c6a0097020d0025c188c00970f210025c0fdc00970e1b0025c328c0097043f0025c1104009706cb0025c176c009707330025c022400970bd10025c0a74009702a90025c012c00b3065d002cc198400b30093002cc1edc00b3100b002cc17540e35004b81fb8012e1e42004b870d8012e0882004b83658012e0112004b81548012e054a004b814e8012e080a004b83118012e041a004b86518012e0e66004b83988012e213a004b864d8012e0bb6004b85a98012e00960059802c8037e0d8e00df80698037e0b6600df810b8037e134200df82eb8037e0baa00df87b08037e214600df83ef8037e0f6e00df81f18037e040e00df82fa8037e07f200df83148037e1d0200df83cb8037e19aa00df81b78037e068a00df82188037e1cc600df806d8037e0bde00df84118037e0d5600df83538037e129a00df88588037e12b200df800a8037e0ace00df843d8037e0102086e806dc3bac01b70dbb006dc16541cd500d9835380366129a00d9855b8036612b200d9800a8036610de00d98040821ea01a704410069c022401a702a90069c0a7401a706230069c083401a70c9b0069c02f401a7108f0069c3c5c01a70c270069c3d8401a70c1f0069c07f40fbd00bd849a802f618b600bd80fe8307a012704410049c1a340127065d0049c19840127108f0049c1edc01270d930049c0b1c1d0500898106802260c46008986d584412010f04050043c2c8c010f0f150043c414c010f10790043c08341899008383118020e041a08308016c1a9c005b04010016c1e2c005b056f0016c10fc005b09ef0016c00ac005b05250016c2bf4005b0a010016c2f24005b0fe70591400ae0d4e002b83ce800ae1452002b84ac800ae1fce094c800cc034c003300d5000cc0fdc00330ca1000cc101400330623000cc083400330dab0882400460b46001182d2802aa001b07750006c19d4001b06b50006c2e2c001b06d30006c36d4001b0aad0006c23dc17510001802a8000600320001806d800060ad20001821f800061f0a00018384800060e1e000183cc8000608820001805e8000603ae000180738000601be000180088000620de0001807880006172e0001848d800060aaa0001829c8000601260001804b800060a8a000182cf800060e2e0001800080036176e000d846c80036216e000d80a9800361fb2000d853c80036001a08d48000c0154000300190000c036c000305690000c3e14000305450000c167c000307170000c2e5c0003055f0000c1c34000307110000c1c3c0003070b0000c0824000300bd0000c06a4000300e50000c037c000300070000c040c000301050000c0004005708d30015c1c4c005700150015c05f400570b670015c01dc005701170015c29e4005708530015c054c005700890015c020c005708d90015c21a4005701ef0015c235c0057088d04834004600aa0011800c8004601b6001182b480046087e001187c2800460e1e0011838280046131200118104800460f320011805e80046038a001180d48004601ce001180718004601be001181f8800461366001184da8004613720011849f800460d5600118213800460b16001182c7800460b32001182ce80046131e00118353800460d46001185a5800460d3e0011861180046029e00118008800ae14f6002b8533800ae1a92002b82ac800ae0aaa002b821a800ae012e002b8294800ae0eaa002b8504800ae0056002d848d800b603fe002d8019800b60846002d80a9800b6029a002d87e1800b61392002d84a8800b611b2002d84ca800b619c6002d85fb800b60d76002d80fb800b603e6002d873482ea2005706a70015c3d54005706c70015c21b40057095b0015c3704005709cf0015c3dbc21bd) (ReplayFast.packedGroup 3 0x15d008cc3cf402330ac7008cc216c02330187008cc0204023301a5008cc215c02330df3008cc10f4023306710403402de0b2200b78735802de15f200b78356802de0d5200b78352802de0b2600b785a4802de0b1600b781a5802de07be00b78822802de016e011983558046615e2011983b78046613ba011984fa80466137e011985cc8046603f6011980308046616ae01198373804660d4601198611804660df2011985638355a016f056f005bc1a9c016f094d005bc1a8c016f0959005bc02dc02330067008cc05fc02330b57008cc19ec02330061008cc0204023300b1008cc42cc02330ed9008cc0574023305530439404160696010584b8804160f56010582d98041608820105821f80416020a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x21d005bc1014016f029d005bc0a94016f02a9005bc0a9c016f0843005bc045c016f0417005bc0d2c016f0de1005bc1fc4016f0105005bc10a4016f0e59005bc3a6c016f098b005bc0ffc016f066f005bc02dc02330953008cc1bcc0233077b008cc1dac02330777008cc2bc4023306a7008cc15ac02330067008cc05fc023309f5008cc1a8c0233) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x623005bc2114016f03f3005bc0834016f0c9b005bc1eac016f043f005bc0c14016f0e77005bc2f44016f099f005bc2be4016f03df005bc35dc016f1063005bc0224016f) (ReplayFast.packedGroup 0 0x5bc0fdc016f0441005bc16ec016f0ce5005bc1084016f))))))
def a5 : List (Nat × Nat) := [(0,0x71428207202d015809804101b807c032012), (6,0x3ab1ac0cba1c507b033c14c07003301680ac04d), (8,0x9d02e80da06b01f00f0076032), (12,0x5d00a0033c18a0c0056827812208002080f8078038), (21,0x634067828013209103901a80c80370138048014004), (22,0x18d038a12c067828013209103901b00d40660320104076037016809c02400a), (37,0x174015a09e04e8244082021), (44,0x1c5078039415c0ad0500274132091), (65,0x15a0a004e8268128091), (67,0xbf00cf06282a014009d04c8244082031), (68,0x33c18a0b0056828013a091), (73,0x5f90e282b413a0990488104052021), (91,0xe2833c15a09f04e824410a021), (94,0xe2833c19a0a004c824411808a), (105,0x38a0e406782b414009e04e826412208a), (108,0x31a02d815c0a8037013c07c038018009003e008), (109,0xcba1c507f03f01e00e0030013c07c030), (111,0x3901a80cf06603141400910470230114084), (113,0x7283141780ba05702b411808a), (129,0x1c507202b414009f04e8244114084), (139,0x38a0f006602f015c0a004e8264122085)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x14f808c8053e033a014f81258053e0bae014f82ea8053e1cb6014f81a28053e1072014f80a7806e60cca01b98672806e61cb201b982ff806e60cd207b680cec0fdc033b044100cec0414033b008900cec0a74033b02a700cec02dc033b062300cec0834033b0c9b00cec309c033b068b00cec0d24033b0c6700cec0c4c033b068300cec037c033b031900cec081c033b020100cec2334033b011900cec0324033b031b00cec0f8c033b095300cec1abc033b06b300cec1cb4033b09a500cec36b4033b06a900cec1b1c033b02a900cec0a94033b040500cec020c033b075100cec17dc033b060300cec053c033b0e9100cec396c033b041f00cec0c9c033b036900cec2064033b034500cec20b4033b00db00cec0ffc033b043100cec1f3c033b017f00cec1a8c033b06f500cec1a9c033b06f900cec1bec033b06f300cec018c033b076900cec2b7c033b0b8700cec2ef4033b01d100cec435c033b01950828405fe16a6017f802b82d5a029f00c900a7c1044029f06c700a7c0414029f03f700a7c106c029f083900a7c10d4029f017d00a7c1a9c029f094d00a7c253c029f0ab700a7c1a8c029f095900a7c053c02ff10d700bfc2d4c02ff0ea100bfc33ec02ff043d00bfc3f3c0a19017d8363805f60882017d821f805f60de6017d84a1805f60d62017d856f805f6170e017d860c805f6177a017d8564805f60d6a017d83b7805f613c2017d84fa805f6131e017d839a805f6182e017d835e805f612da017d80dc805f6146a017d844a805f60d76017d80e8805f603ba017d81b8805f620e6017d83c2805f603d609be8064c05f4019306f30064c250c019306b10064c1ad40193076f0064c263c019306bd0064c032402ff00c7023f405f6129a017d84a7805f62066017d80658123a029f06a700a7c2534029f0ab700a7c1a8c029f095900a7c435c029f0b5300a7c2d5c029f0cfb00a7c015c09fd0119873180466068a011981938046606520119872d8046618220e58805bc0fdc016f0441005bc0414016f0089005bc0a9c016f02a5005bc0a74016f0405005bc188c016f020d005bc326c016f0d77005bc0874016f0e5d005bc02dc02330f13008cc0464029f014f00bec05f402ff068b00bfc0d2402ff0c6700bfc0c4c02ff010300bfc081c02ff020100bfc0c6c02ff0d5900bfc091402ff110100bfc231c02ff07c500bfc20f402ff064500bfc398c02ff081d00bfc0d1402ff0329072c405f612a6017d8311805f60882017d864d805f61e26017d8206805f60d8e017d85bf805f60c52017d83bd805f60ef2017d83bb805f61f2a017d8586805f60de6017d832e805f60cc2017d8071805f60ede017d84f0805f60f6e017d8122805f62202017d85bc805f607fe017d83e2805f6129e017d855b805f60cf6017d81f7805f60a9e017d82b0805f60142009680a7c1104029f008900a7c0a9c029f095300a7c0874029f062300a7c0834029f0c9b00a7c3974029f0f1300a7c1034029f0d7700a7c1b1c029f02a900a7c0a94029f029d00a7c1014029f043f00a7c091c029f0d0300a7c0bb4029f0b9100a7c04ec029f073300a7c1f14029f05ff00a7c2dfc029f062900a7c3cac029f077700a7c40a4029f0f9500a7c2c34029f06f300a7c1974029f07df00a7c1dbc029f09e100a7c1b7c029f09f500a7c253c029f0ab700a7c1edc029f034b00a7c263c029f0b7900a7c255c029f03ff00a7c1af4029f067b00a7c27f4029f01eb00a7c074418390119808280466043a0119805b8046607ee01198311804660882011981068046619360119872e804661e2601198206804661aee0119804480466054e011986d6804660d52011983638046605520119815280466053a01198202804660232014f83c58053e048e014f86818053e05da014f85c88053e0e66014f83a88053e0f8a014f88738053e0bfe014f82fb8053e0c06014f809d8053e0c52014f881b8053e1e56014f832a8053e0cae014f832e8053e0cb6014f83968053e0fbe014f84148053e0f6e014f84d28053e0696014f81ff8053e04f6014f81608053e1eee014f860f8053e046a014f872d8053e0ffa014f84648053e06d2014f84098053e1066014f80308053e0d56014f85c08053e0d4e014f84a78053e156e014f84ac8053e125a014f80728053e030e014f88448053e20fe109a8030c40dc00c3072d0030c3ddc00c304410030c197400c3043f0030c40a400c30b0d0030c036c00c3076f0030c27d400c309fd0030c0184029f098f00a7c2d5c029f08cf00a7c1d9c029f07af00a7c1bd4029f0add07db404ee0c46013b8106804ee048e013b8399804ee0882013b864d804ee1cba013b8681804ee043a013b83e2804ee20be013b8044804ee054e013b8363804ee054a013b814e804ee0d16013b8633804ee0206013b8100804ee0636013b86ac804ee0f22013b8463804ee0c8a013b819d804ee0652013b840e8396202330105008cc0874023300b7008cc0fdc02330623008cc11040233020d008cc326c02330e5d008cc3c4c02330089008cc0a9c023302a5008cc0a7402330119009dc1a2c02770349009dc319c02770313009dc040c02770207009dc08040277031b009dc356402770245009dc4404027707c5009dc231c0277083d009dc191402770e63009dc207402770345009dc0ca41cb10119808280466043a0119805b8046607ee01198311804660882011981068046619360119872e804661e2601198206804661aee0119804480466054e011986d6804660d52011983638046605520119815280466053a01198202804660c520119881b80466084e0119832f804660cb60119802c8046601c60119839680466208a011982da804661ab201198122804662202011983c0804660106011983e2804660fbe011982fb8046607de0119831e804660c8a0119820b80466069601198409804661bc2011986e2804660e82011980738046603120119865680466161a011983b78046613c2011984fa804660e6a0119884884252020b06cd0082c3c840d95) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xe7300b9c108c02e7095300b9c36b402e706a900b9c0aa402e702a500b9c101402e70ce500b9c1e2402e7075100b9c3a3c02e705ff00b9c17dc02e705d500b9c190402e707b700b9c207402e7081300b9c3a6c02e707bb00b9c036c02e7042d00b9c05fc02e706a300b9c1bd402e706a700b9c1be402e706fb00b9c1bcc02e7094300b9c018c02e706b100b9c2f9402e70db900b9c1ad402e7017300cec1dbc033b0ef904c74053e020a014f81fb8053e18ce014f81038053e016e014f81008053e119a014f82208053e0632014f81f18053e041a014f83118053e1936014f83418053e184e014f83458053e01be014f81898053e0692014f80448053e054e014f81548053e054a014f814e8053e080a) (ReplayFast.packedGroup 2 0x5f60192017d84a9805f60d5e017d8359805f60e5a017d84d2805f61b5a017d8353805f60df6017d8379805f602fa019d85f2806760326019d80cb8335a02e703f700b9c110402e7010500b9c022402e7029d00b9c0a9c02e700b700b9c188c02e7020d00b9c326c02e70e6700b9c032402e706c700b9c0cfc02e7))))
def a6 : List (Nat × Nat) := [(48,0x65d2fd07142000fe07e03e81f00f607803b81ca0e006f03301900bb05b02a013004f02080f8060021), (91,0x38a0ad04f8274122021), (100,0x7f03001740b6057027808003f), (130,0x71419c021), (140,0x3fc1c80de06c03501a00cf063025811c08b), (157,0x38a0cf06482ec15a0a004f8274122084), (167,0x7141bc0c905d02d815a09d0488210080021), (185,0x38a0e8072037c1b80d806603181740b6056829813a098048822c080021), (190,0x2fc87141fc0f807803741a80c005d02d815c0a804f027410806a02b0120080030), (191,0x5d004f02600c2021)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf6100cec1bcc033b076300cec0164033b06a700cec1a8c02fd01738613805ce011201738152805ce053a01738311805ce041a0173864d805ce0fbe017381a2805ce029e0173838d805ce01c601738450818a2029f05b500a7c175c029f073303c04031e020a00c786138031e016e00c781fb8031e088200c780448031e055200c783118031e041a00c7864d8031e0d1600c783418031e069200c786338031e062600c7806f8031e040e00c7818c8031e029e00c78063805ce1cc601738733805ce068a0173808c805ce0bae017382ec805ce0652017385b5805ce0ea201738543805ce075e017383dd805ce0786017381e38202a018f014f0063c1e64018f01050063c0fdc018f0c670063c0804018f02070063c1104018f020d0063c188c018f0c9b0063c1a0c018f0c270063c1a2c018f00df0063c0c4c018f03490063c02dc018f00890063c0a9c018f02a50063c0a74018f08230063c05cc018f00c700cec396c033b075d00cec0c9c033b0bd100cec0d14033b05f700cec17c4033b01ff015d4031e07ee00c780828031e184e00c783458031e0d0600c781a48031e18ce00c782208031e062600c781068031e0c4600c7864d8031e01be00c780a78031e011200c7814e8031e016e00c781538031e104600c780b98031e033a00c782108031e082200c786d68031e0d8e00c781548031e080a00c7821f8031e083600c780fb8031e0bea00c782fb8031e0c1a00c780418031e07e600c782eb8031e0baa00c781a28031e0f6e00c782188031e085e00c786cd8031e1d3600c781b88031e085200c78063806e6037201bb8351806ee0d4e01bb837c806ee0de601bb84a1806ee0d6201bb85c3806ee177a01bb8564806ee17ca01bb835a806ee021a01bb80dd807ee00ea01fb84df807ee13fa0aa280fbc106c03ef03f700fbc041403ef0c2700fbc1a2c03ef068300fbc0d2403ef0c6700fbc110403ef031300fbc083403ef062300fbc326c03ef00df00fbc053c03ef008900fbc0a7403ef00b700fbc0a9c03ef082300fbc05cc03ef019d00fbc1e6403ef031900fbc0c6c03ef020100fbc104403ef02a900fbc0a9403ef040500fbc07dc03f7008300fdc0fcc03f705d700fdc175403f7034500fdc10c403f701ff00fdc387c03f705ef00fdc1edc03f70d9b00fdc0dc403f501ff83338231203f700c700fdc108403f70dad00fdc1b1c03f7044100fdc10fc03f7042f00fdc0f2403f703c700fdc3a6c03f707cf00fdc10a403f701b900fdc1a8c03f706a700fdc1be403f706f300fdc250c03f706b100fdc2e1c03f70bbd00fdc2b2403f70be500fdc1ad403f7010d00fdc06ec03f7007500fdc26fc03f709fd0551407de083601f78411807de0f3201f78341807de0d1601f784a9807de0d5e01f78359807de0e5a01f784d2807de1b5a01f78363807de07ee01f78311807de088201f7864d807de020a01f782f8807de0c0601f7812a807de1c3e01f781fd807de118a01f7832c807de085201f78333807de14da01f781a2807de082601f782ec807de150e01f78217807de0f7601f781b8807de018e01f780dc807de0d4601f78353807de0df201f78379807de128601f785de807de17ca01f780dd807de1ae201f7803a807de121a092c80dcc254c037306af00dcc1acc037306c700dcc04140373044100dcc2d4c0373100d00dcc1404037309bf00dcc141c037304ef00dcc13fc0373050300dcc35ac03730e6b00dcc2c0403730ae300dcc29c403730ed700dcc2bfc1f9500c786d68031e020a00c782208031e02fa00c783518031e201a00c7825c8031e0a0e00c7806381362033b079900cec1104033b008900cec0aa4033b062300cec0834033b0c9b00cec3394033b075100cec17fc033b05f700cec17c4033b024b00cec175c033b05d500cec1edc033b0e5b00cec0d14033b0d9b00cec387c033b0667074d405ce07ee01738220805ce020a01738044805ce053a0173805b805ce054e01738411805ce029e017383cc805ce18ce0173818c805ce063601738100805ce0d0601738345805ce082201738154805ce054a01738202805ce0c4601738106805ce1936017380b98067619ca019d8747806760bee019d82f8806760c82019d832180ae202e7010500b9c39cc02e7082300b9c1e6402e70dad00b9c110402e7064700b9c1fc402e70e7100b9c396c02e70c7500b9c106c02e7064100b9c2e3402e703fb00b9c231402e7042900b9c05cc033b017d00cec1a8c033b100d00cec12e4033b050700cec031c09b1017d8353805f60df2017d84a1805f6018e017d80628123a02e7095300b9c1abc02e706b300b9c1cb402e709a500b9c36b402e706c700b9c110402e7043f00b9c05cc02fb06a300bec1a9c02fb06f900bec1bcc02fb094300bec1ac402fb0bbd00bec2b2402fb0be500bec1ad402fb010d00bec06ec02fb0d7100bec01d402fb09f500bec24b402fb016b0486405ce020a01738739805ce0846017384a9805ce0d5e01738359805ce0e5a01738363805ce088201738806805ce0a02017384df805ce214a01738377805ce097201738283805ce1a2e0173826c805ce1ad601738735805ce16020173857e805ce1dae0f0680a7c1104029f010500a7c0fdc029f0c6700a7c0c64029f031b00a7c0804029f020700a7c0834029f062300a7c326c029f068300a7c309c029f068b00a7c037c029f031300a7c1044029f008900a7c0a9c029f095300a7c1abc029f06b300a7c1cb4029f00b700a7c1b1c029f02a900a7c0a94029f029d00a7c1014029f08c700a7c053c02e7042300b9c39cc02e70e6700b9c0ce402e7033f00b9c032402e7017300bec191c02fb07f100bec396c02fb041b00bec190402fb081d00bec396402fb0e9b00bec10b402fb027f00bec1edc02fb081700bec17d402fb03c100bec3afc02fb017d00cec1a8c033b0b5300cec05fc033b050100cec26fc033b10a500cec1bbc033b04b900cec1324033b050700cec345c033b0d6b00cec39ac033b0b0100cec2bf4033b0edd00cec3b5c1e11) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x66d00fbc205403ef0a8700fbc0d9c0e3501bb8311806ee041a01bb864d806ee0c5201bb8613806ee0fbe01bb8044806ee054e01bb8152806ee053a01bb82da806ee0f0201bb82ed806ee0e6601bb8398806ee0c1601bb82ea806ee213a01bb8197806ee0f2e01bb8119806ee0f6e01bb80b9806ee0f2a01bb82f7806ee1cc601bb841183f320373020d00dcc188c0373044100dcc0164037300e300dcc16d40f0101738613805ce01120173814e805ce041a01738311805ce02e601b981a2806e617a201b9818e806e6064e01b9807181db2033b00b700cec0fdc033b044100cec0414033b008900cec0a9c033b02a900cec0a74033b062300cec0834033b0c9b00cec0d1c033b0c6b00cec0d2c033b) (ReplayFast.packedGroup 2 0x1f7860f807de162a01f782e0807de0b8601f78041807de0bee01f782f880aea0377062300ddc083403770c9b00ddc18a403770c2700ddc1f7c0377008900ddc0a9c0377029d00ddc06ec03ef0c1f00fbc170403ef05c300fbc171403ef017300fbc0cec03ef0e6300fbc208c03ef0b8d00fbc199403ef0e5900fbc39bc03ef))))
def a7 : List (Nat × Nat) := [(99,0x1c506482e815a09d0488210080021), (167,0x1960c805e02a013a091046022c112084), (185,0x1dc0de068033c1900c606282e815a0a004f0274122084), (190,0x6362fc83f81800ba057027808003f), (206,0x1c5068832015a09d0488210080021), (220,0x1c507803941900ba05702b41500a004e8244112084), (221,0x7203781a00cf06403141740b7056828013c09d048821009e036), (251,0xdf05f02e816e0ad050027813a0910450224108036), (255,0xef05702a014e086)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2c7010bc3394042f0789010bc2024042f0699010bc3964042f05f7010bc085c04370429010dc359c043706a3010dc1bec043706a7010dc1be4043706f3010dc1ac404370be5010dc1ad404370d71010dc1dbc043709f5010dc26fc04370d73010dc263c043700cd035e404fe0d1a013f86d6804fe0d52013f8363804fe07ee013f8311804fe0882013f864d804fe020a013f86b0804fe027e021b872c8086e1cde021b82168086e134e021b810b8086e0d46021b837a8086e0d4e021b837c8086e0de6021b83588086e12c6021b85f28086e0d6a021b80338086e0ede021b84fa8086e1a82021b835d8263a027f041b009fc36b4027f06a9009fc1b1c027f0105009fc1104027f043f009fc0fdc027f0429009fc086c027f0431009fc0cfc027f0983009fc085c027f06a3009fc1bd4027f06a7009fc1bcc027f06b1009fc258c027f0bbd009fc2f94027f06b5009fc1dbc027f09e1009fc27d4027f09bf009fc263c027f0c17009fc0594027f06bd009fc1aec027f01eb009fc06d4027f013f010fc2764180d021b82148086e0836021b84a98086e0d5e021b83598086e0e5a021b84d28086e0d8e021b80828086e0882021b821f8086e068a021b87398086e0c82021b840e8086e0856021b810b8086e0d46021b83538086e0de6021b83588086e177a021b85f28086e0d6a021b86b88086e0ede021b84f08086e13ea021b84df8086e131e021b860b8086e0d7a021b835d8086e03d6021b80da8086e027e021b84ec8301a042f0953010bc1b1c042f0b53010bc05fc042f04b9010bc141c042f00cf006d40856020a021582208085607ee021585bf808560c5202158379808560caa0215832b808560d4e02158414808560d46021580bf808560ec602158739808561ab6034480fdc1e2c03f70c2700fdc110403f7008900fdc0aa403f702a500fdc083403f7062300fdc268403f7079100fdc09ec03f7024900fdc0ca403f705f100fdc053c03f7032100fdc2a1c03f702d100fdc1d4403f7068b00fdc0f0c0f7501f781fb807de0c4601f78220807de041a01f7864d807de020a01f78733807de184e01f783ef807de00ae01f78044807de054e01f784a9807de016e01f78363807de054a01f7814e807de183e01f78628807de03fa01f782e0807de0b8601f782e2807de019201f781a2807de086201f78731807de16d201f78346807de0cba01f78330807de15ee01f785c5807de1b1e01f783bd807de0eee01f783db807de0de601f781ff807de0d4e01f78351807de16a601f785ab807de02fe01f785fe807de1e7a01f78567807de004601f783b1807de0daa01f78745807de12de01f7801a807de029a01f78206807de019601f784a7807de075e0b8c80a6c2fcc029b007f042f40326041a00c9831180326088200c98063803260cae00c9834680326209a00c9838e803260c9207508063c188c018f020d0063c326c018f06290063c3a4c018f0a650063c2284018f0d690063c3964018f02bf0063c0b24018f03ab075a4015e020a005786138015e016e005781fb8015e0882005780448015e0552005781528015e053a005783118015e041a0057864d8015e018e005780ce8015e0fbe005780dc8015e029a0057860f8015e0b8a0057802b803261cc600c98733805ca00af03f7002bc02dc00af0441002bc041400af0089002bc0a7400af02a5002bc0aa400af00c7002bc083400af0c27002bc067400af07df002bc06e400af014d002bc034c00af01bb002bc188c00af0c9b002bc18a400af02a7002bc36b400af06c7002bc032400af01f7002bc1bec00af094f002bc120c00af0455002bc134400af06a3002bc1bcc00af005700fdc405c03f704c900fdc133403f70e7300fdc3dec130501f781fb807de088201f78082807de011201f7814e807de054e01f7805b807de018e01f780ce807de037601f78064807de041a01f78613807de0fbe01f780a6807de183e01f782e2807de054a01f78154807de037201f78069807de0c4601f7864d807de0c5201f7820a807de07c601f784a9807de1b5a01f78354807de0d8e01f78202807de03ee01fb80b9807ee1ce601fb819c807ee162a01fb85e6807ee1ac201fb8041807ee0ea201fb8416807ee01b601fb82ff807ee0bee01fb8301807ee065e01fb8557807ee02fe01fb83db807ee0d4601fb837a807ee139a01fb81ff807ee118201fb8353807ee0df201fb82b0807ee125a01fb8216807ee128601fb8040807ee1b7201fb86ba81fe203ef095300fbc36b403ef06a900fbc1b1c03ef010500fbc0fdc03ef033f00fbc0cec03ef0d6100fbc260c03ef00db00fbc05fc03ef06a300fbc1bd403ef09cd00fbc1a9c03ef06f900fbc1bcc03ef06b100fbc258c03ef06b500fbc1dbc03ef09f500fbc263c03ef0d41035d405360376014d8220805360c46014d8106805361936014d804480536053a014d8152805360552014d8613805360fbe014d80dc805360c52014d81f180536054e014d84a9805360d8e014d8202805360b6a014d8190805360f02014d86b0805360bb6014d8399805360e62014d84798053607e6014d82ea80536213a014d8197805360f6e014d82fa8053607f2014d8740805360f2e014d80b9805360862014d8731805360192014d806d80536029a01f780fb807ee0d4e01fb8351807ee12b201fb85a9807ee0ac200d880fbc254c03ef06af00fbc1acc03ef06c700fbc1bcc03ef094300fbc1ac403ef0b8700fbc1ad403ef0ceb00fbc1dbc03ef098f00fbc1af403ef06bb00fbc360403ef057306a9405360d8e014d822080536087e014d8263805360996014d84a780536098a014d8257805360906014d82678053609a2014d8078805360de6014d80a6807de03e201f78602807de03ba099c80ddc11040377008900ddc0a74037702a500ddc0aa40377020d00ddc309c037707df00ddc06e4037702a700ddc1b1c0377062300ddc326c0377079900ddc06ec03ef0e6700fbc208c03ef01f700fdc16d403f7078100fdc176c03f7073300fdc182c1d01) (ReplayFast.packedGroup 3 0x19d83d1806760ace019d87d2806761eee019d8060806761aaa019d845880676030a019d82ab821c2027f0105009fc1104027f034b009fc3bfc1ec1005780828015e00ae013f81a48067200af0057009fc0fdc027f0441009fc0414027f0089009fc0a9c027f0953009fc1abc027f06b3009fc1cb4027f09a5009fc309c027f00b7009fc36b4027f06c7009fc0aa4027f02a5009fc0a74027f0405009fc188c027f020d009fc326c027f07df009fc0f8c027f01fb009fc307c027f0c51009fc07dc027f01fd009fc1704027f05c3009fc1714027f0215009fc1a34027f0e93009fc106c027f013f010bc104c042f0339010bc2284042f0d69010bc0cac042f031f010bc0cb4042f03f3010bc0b24042f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xc9b0063c04fc018f07df0063c0f8c018f0e150063c1a9c018f06ab0063c0a74018f06f90063c0aa4018f04050063c1e04018f0bcf0063c1714018f019d0063c399c018f0e630063c05cc018f00c701a2406760d5e019d8359806760e5a019d8377806761752019d80b2806760d8e019d84df8067615fe019d8663806761cd6019d85808067616f2) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1050063c0224018f02a70063c36b4018f06a90063c1a94018f00570063c012c018f06a30063c0a94018f06f50063c024c018f0eff0063c0834018f0c270063c188c018f) (ReplayFast.packedGroup 0 0x63c02dc018f03f70063c1104018f))))))
def a8 : List (Nat × Nat) := [(43,0x71415a09d0488210080021), (99,0xe283801900ad04e8244108021), (100,0xe283fc19e0cb06402ec15a0a004e8244114084), (159,0xba41c506a034413c0980488210082021), (166,0xdc05e01f00bc05402900f806802c00e), (206,0x65d0e283f81e00e0060018009204101800bc052008), (221,0xe2834019e0c805d02dc15a0a004f0274122084), (253,0x38a0cf05d82b414009d048822c112084)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x93833a82f3a009704410025c10fc009700570025c0c14009701050025c16ec009700b70025c0fdc009706230025c2f54009709350025c3274009708450025c4274009703f30025c0224009702a90025c0a74009701170025c1eac009703df0025c0a9c00970dad0025c1aa4009706c70025c0a94009704050025c083400970c9b0025c0d2c009703710025c210c009703e90025c0d040097033d0025c024c009700c70025c012c02e7104500b9c1a8c02e706f500b9c1a9c02e706f900b9c1aac02e70af100b9c3bc402e7076f00b9c278402e709f500b9c263c02e706e300b9c2e6402e70dcd00b9c1aec02e7057900b9c05cc043f00d5010fc0394043f0189010fc266c043f0dcb010fc1e14224101738739805ce081a01738835805ce204601738755805ce0bd2017381d7805ce1c42017381c3805ce116e017383df805ce1dce0173841c805ce05560e788063c1b1c018f01050063c1104018f03f70063c0d2c018f08430063c0cf4018f03410063c0fa4018f0e730063c106c018f078b0063c10fc018f03050063c2be4018f07ab0063c24d4018f03df0063c254c018f076b0063c1dec018f07770063c1bcc018f10c90063c2bc4018f0ef10063c40a4018f06a70063c2b3c018f00230063c1dbc018f09e10063c27d4018f06a30063c1b8c018f0b990063c3cf4018f007f0063c1034018f00cb0063c408c018f0eab0063c253c018f03870063c22dc018f07bf0063c17a4018f03af0063c3884018f0e470063c3b9c018f02ab073c401fe1336007f803f8217a012700570049c1104012703f70049c04140127034b0049c210c012703e90049c10fc012703050049c16ec012700b70049c188c01270bd50049c24d401270c9d0049c0dc401270af90049c1eac012703df0049c0224012702a70049c1b1c012702a90049c0a940127029d0049c10140127020d0049c326c012700930063c254c018f077b0063c1ddc018f06f30063c1d84018f0af10063c3bc4018f10290063c1a9c018f076f0063c2784018f09f50063c3b4c018f06a30063c263c018f0b530063c3cf4018f06bd0063c033c018f01e50063c3004018f01d104cd4024e08820093821f8024e00ae009381828024e020a009382dd8024e016e009381fb8024e0c46009385ea8024e126a0093864e8024e0842009384228024e213a009383d58024e0112009381538024e1b5a009383638024e05520093814e8024e080a009380258024e0d46009383538024e0df2009383558024e15e2009387788024e2052009383b78024e13ea009387698024e12de009384c78024e0d7a0093835d8024e0182009380a88024e035e0d44802bc02dc00af03f7002bc110400af0105002bc022400af02a7002bc36b400af06a9002bc1a9400af06c7002bc0aa400af02a5002bc0a7400af0623002bc083400af0c9b002bc309c00af00570049c012c012706a30049c1bd4012706a70049c1be4012700930063c1aac018f013f0063c1f7c018f00c700b9c39cc02e7016b00b9c1e0402e70d6f00b9c3cac02e705b500b9c171402e700c900b9c086c02e701b900b9c05cc043f0629010fc0cec043f0d6104c14086e0c46021b81068086e1936021b87398086e184e021b80448086e054e021b81548086e053a021b87458086e0c5e021b810b8086e13fe021b84708086e06de021b84c18086e0bfe021b83018086e0746021b87128086e059207b6810bc18a4042f0655010bc195c042f0829010bc1c74068900c9831180326088200c9810680326193600c9873980326184e00c9804480326054e00c986d6803260d8e00c9815480326053a00c982028032603ee00c980648085e1d16021781a28085e0862021787318085e084e021783468085e0cbe0217832e8085e0cc2021785c58085e0f6e021783b78085e13c2021784fa8085e07fe021786e68085e042a0217810b8086e131e021b835d8086e0af2011a810bc1034042f106b010bc02ec042f03af05c64085606e20b42808dc159c023700d5008dc290402370189008dc00540237011b010ac2844042b07850248407de041a01f78613807de0fbe01f78220807de011201f78154807de054a01f7814e807de037201f78731805ca02d7062300b5c110402d7020d00b5c326c02d70e7300b5c309c02d707df00b5c0f8c02d706ab00b5c159c02d70c7700b5c022402d702a700b5c36b402d702a900b5c0a7402d7040500b5c10fc02d7041100b5c1a2c02d7068300b5c0c4c02d7020100b5c314402d7031900b5c3a8402d7100f00b5c07ec02d707d700b5c10f402d70de300b5c1bc402d7042100b5c1d0402d7056f00b5c038402d7104700b5c05ac03ef01f7010ac398c042b0345010ac175c042b05d9010ac0ca4042b07bb0543405ae0ace016b821f805ae208e016b8357805ae0d66016b8396805ae0d8e016b84c7805ae1b42016b84d7805ae0ede016b857f805ae147a016b8697805ae02d609b480fbc159c03ef074100fbc075c03ef01c500fbc062403ef056f00fbc1abc03ef06b300fbc1b1c03ef043f00fbc1aec03ef06bd00fbc06c403ef079f00fbc060403ef08a700fbc351403ef0e6b00fbc300403ef110300fbc3554130d00c781068031e020a00c786138031e07ee00c783118031e088200c7864d8031e011200c781538031e1b5a00c783548031e0d4a00c7805b8031e00ae00c780258031e0d4600c781528031e0dea00c780498031e027e00c783ef8031e0d4e00c783558031e0d5e00c783598031e0e5a00c7870a8031e0ace00c7814e8031e0df200c7863b8031e0d8e00c781548031e080a00c7877f8031e198e00c784df8031e0dde00c787358031e160200c784c78031e175200c785bc8031e15fe00c78063807de082201f78341807de062601f78100807de18a201f7818d807de063201f784da807de03f601f786f1807de0de201f782b7807de153e01f78367807de03ee021587bb808560f0a021580c481d0203ef0e6700fbc046403ef08cd00fbc2dac03ef0e5500fbc260403ef062f00fbc1fc41b7d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x6c7002bc110400af03f7002bc041400af1053002bc101400af0971002bc1cb400af05bb002bc16dc00af102f002bc1eac00af0935002bc0f7c00af0057005bc02dc018f0cc70063c26fc018f06ef0063c3ff4018f0f890063c04e4018f0e6b0063c2bc4018f0b990063c1aac018f06a70063c2534018f06a30063c2564018f0ac70063c3284018f0c990063c0874018f0cd10063c420c018f0f750063c210c018f0abb0063c324c018f04170063c266c018f07650063c4304018f0187055c402de07ee00b785e5802de191e00b7884183dd200af06c7002bc110400af03f7002bc041400af1053002bc101400af043f002bc0c1400af05bb002bc16dc00af102f002bc2be400af07ab002bc24d400af0953002bc1dec00af0763002bc1bcc00af0af1002bc40a400af0f9d002bc27f400af06a7002bc1dbc00af09e1002bc27d400af06a3002bc263c00af0b99002bc2d4400af0c43002bc014c00af003b002bc420c00af0f75002bc2d4c00af08ed002bc3c6c00af0cd1002bc107400af0e87002bc252400af094f002bc015c016f0761005bc3494016f06bd005bc07ac016f0b29005bc066420b5005780f88015e1572005780c6821da009701050025c1104009703f70025c188c009700890025c0a74009702a90025c0a9c00970dad0025c1aa4009706a50025c02dc009700570025c24d4009707ab0025c2be4009701170025c012c018f00930063c1d8c018f06f30063c05fc018f06a703514024e178a) (ReplayFast.packedGroup 0 0xaf0af9002bc1ab400af06a9002bc1a9400af))))
def a9 : List (Nat × Nat) := [(37,0x1c50568274122021), (43,0x38a0f0070030015c0a804e024410a021), (63,0x1d58e0655403701900bc03e01800bc05201f00d005801c004), (73,0x5d20e283801980c804f0260082021), (100,0x32e87141fe0e1068033c1900c6056829814009e04e825812208a042010405e029), (141,0x1d58e060cf066032018009e04001c40dc064027810407c03c01800bc054029), (181,0x31a87141c20d0067832415a0a004f0274130091042010405e029), (251,0x38a0ff06f034019e0c806302e815a0a004f0274122084), (266,0x1fe0fd07a038417609d), (267,0x3f81e00de06d03501a00cf066032018c0c50570238114084), (269,0x1fc0e1068033c1900c606282ec15a0a004e8244114084)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3586ea800d6006a003f852b800fe14a6003f82b5800fe007e007d87cb801f60606007d8590801f61666007d835e801f6087a007d81ed801f60d9e007d835d801f602c6007d86f4801f60b56007d82bd801f60356007d80e3801f6151a007d8433801f6031e10bc801fc309c007f034b001fc0a9c007f07e1001fc3104007f0e39001fc1e04007f05c5001fc1f74007f020b001fc39cc007f0ff1001fc18a4007f0655001fc195c007f0d5b001fc0d14007f0829001fc0b6c1bb100358025800d6020a00358153800d61c7200358220800d600ae00358063800d602e6003581fb800d6184e003581a5800d61882003585bf800d60d5a00358351800d60d4e00358355800d6161a003584fa800d61baa003584f0800d60df2003587ca800d61fde003583b7800d616f200358884800d6087e00358814800d60d520035837a800d60fc2003581f1800d60fba00358105800d607ce00358795800d61ade00358352800d6002a0035808a800d614a200358830800d60046003582b5800d60daa0035810e800d61fe200358065800d61e5e003587e4800d6007e0035801a801f600c6007d850a801f621ae007d84c4801f600fa021f80408087e0b0a021f870c8224a043b0015010ec2784043b076f010ec2de4043b098f010ec27d4043b0f97010ec0c0c043b0b21010ec2ccc043b06bd010ec10f4043b06cf010ec033c043b0de9010ec061c1335011585bf804560d5a0115802580456020a01158153804561c72011582208045600ae011580638045602e601158351804560df2011587f780456002a011581fb80456184e011581a580456188201158353804560d56011585868045613ea011586ea804560d52011583528045613be011585a48045613c2011587ca804560ede011585bc80456131e011584ee8045622120115837a804560fc2011581f1804560fba011581058045607ce01158795804561ade0115821f80456009e0115801b804560dce01158611804560daa01158065804561f2e0115818180456164201158599804560d7a0115821e804560d9e01158067804561bd2011580c38266a01970b7f0065c1ab4019706f90065c0054019706a70065c1aac01970b0d0065c10fc019704410065c40a401970acf0065c278401970f950065c1dbc01970b790065c44240197061f0065c0a9c019700570065c3fc4019706290065c3cbc01970fc90065c2efc019700630065c2854019700cb008ac435c022b03ff008ac245c022b007f008ac1624022b011504c4405ce16a2017385ab805ce009e0b528063c2cf42095001f85bf8007e07ee001f80828007e00ae001f86138007e0696001f86208007e0096001f86068007e0de6001f83538007e0d46001f80628007e03fa001f86198007a018b0b510062c0414018b0c270062c0fdc018b0b570062c1e04018b0f2b0062c013c018b05b50062c2d4c018b037d0062c25cc018b0b6f0062c33d4018b07c50062c31bc018b10d50062c41c4018b080106704007e12a6001f88848007e0eee001f80828007e1fde001f85868007e16fe001f83798007e0d4e001f83518007e1e7a001f85638007e0096001f85a88007e07ee001f802b8007e184e001f81a58007e1882001f84fa8007e1bae001f84f08007e1f2a001f83b78007e16f2001f84c78007e087e001f82208007e2052001f83bd8007e181a001f81f58007e2106001f80fe8007e21e6001f860f8007e003e00c58863803160c6200c5831c8031616de00c5835e803160f2a00c585a980316019e00c587c98031607de00c5801b801fa003f0065000fc254c003f1109000fc2c34003f0b7f000fc1bcc003f06a7000fc1a8c003f0f3d000fc2b1c003f09e1000fc3e54003f076f000fc2de4003f03e3000fc0414003f0441000fc0fdc003f0629000fc007c018b0b530062c3ae4018b040d0062c266c018b00810062c1fe4018b01650062c058c018b04e90062c2bec018b10d908534007e0882001f83308007e0cba001f80828007e1ce6001f80328007e12a6001f88848007e161a001f85bf8007e0de6001f83538007e0d46001f879e8007e158e001f84f08007e1f2a001f83b78007e16f2001f821f8007e2052001f81f18007e07ee001f85678007e006e001f800f803160bfa00c58121803160f6e00c584bc8031607fe00c5813d803160ec200c5842d80316128200c586a08031603a200c580c380316016e00c58481813b2016f076f005bc263c016f10c5005bc10f4016f03d5005bc37a40d9d001f83538007e0d46001f879e8007e13c2001f83b78007e016e001f803f8007e07de001f800f803160f2a00c581ac82522016f00c5005bc032c016f0779005bc253c016f061d005bc17a41b25005780258015e020a005782208015e087e005781fb8015e0b62005781ef8015e126a005783d58015e15f2005788178015e0b6e005782dd8015e060a005788298015e080a0057814e8015e054a005781548015e054e005783638015e00ae00b781a5802de108600b781f4802de043a00b7805b8031e12a600c783bd8031e0eee00c783798031e15e200c787788031e205200c783538031e0ede00c784f08031e13ea00c783518031e131e00c785cc8031e1e7a00c785a88031e16a600c7801b8031e159e00c780278031e16ae00c788418031e1df600c7841f8031e1e3600c781f78031e1cb600c7803f8031e081a00c780628031e019e00c783bc8031e0d7a00c787d08031e0bd200c7868583962016f0105005bc1104016f03f7005bc015c016f034b005bc210c016f021d005bc40bc016f0e73005bc2be4016f06ad005bc1aa4016f06a5005bc1b1c016f1053005bc1014016f07ab005bc24d4016f043f005bc3284016f0d63005bc1a8c016f06f5005bc420c016f06a7005bc159c016f08ed005bc1aac016f041d005bc0d84016f0af1005bc3bc4016f1029005bc1dbc016f09e1005bc27d4016f0dcd005bc263c016f0b99005bc1b3c016f10cf005bc37a4016f0163005bc1aec016f01ab005bc4204016f0d89005bc0f4c0d79) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x35001fc1b3c007f08fd001fc4284007f0e95001fc0e1c10710035821a800d612da003580f3800d61726003580c8800d603ba0035837d800d6202a0035820682e32003f03f7000fc0414003f0057000fc309c003f034b000fc3104003f004b000fc1104003f0b7f000fc007c006b0e27001ac3d5c006b02a9001ac1bcc006b07e1001ac1a9c006b06a300624007e16fe001f83568007e0d52001f83528007e07ee001f80828007e00ae001f86138007e0696001f86208007e1fde001f80258007e0882001f821f8007e003e00358153800d61c7200358063800d602e600358351800d60dea00358353800d60df200358355800d61f2a00358586800d60ede003584f0800d613ea003584c7800d616f2) (ReplayFast.packedGroup 2 0x1ac0594006b09e1001ac1dbc006b0b79001ac263c006b06df001ac25b4006b0035001fc00fc00fb06cf003ec079c00fb0b93003ec061400fb01ab0516400fe131e003f8739800fe11fa003f87bd800fe2142003f81b2800fe0d76003f821e800fe12aa003f85fc800fe035e003f80ee8221a006b076f001ac263c006b0e73001ac10d4006b))))
def a10 : List (Nat × Nat) := [(15,0x1c507083301900ae0568244080021), (26,0x6b131b17e41c80e106a034019e0cd063031414c0a004b02100fe071032015009e04901800bc052008), (43,0x1c5056824410a021), (91,0x35899742e00ff07083601a00cc0640314140071037019009e030), (98,0x5d00e283841900c005702a01380980488224108021), (185,0x5d004f0270130021)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4383148010e0cae0043832e8010e177e004386ad8010e2002004381a28010e0de20043814b8010e12720043817e8010e1676004381ed8010e0c0e004383678010e0d7600438818834b2007f06ab001fc2c34007f043f001fc1104007f1029001fc3e4c007f076f001fc263c007f0303001fc2c84007f0b33001fc3eec007f0dff001fc0f6c007f06cf001fc40c4007f06f1001fc34b40d7500358082800d6006a003f833a800fe187e003f85ae800fe2082003f80b9800fe187a003f8351800fe009e003f8353800fe20c2003f858681aaa006b0105001ac293c006b00b9001ac443c006b1041001ac013c0169001f81fb8007e020a001f802b8007e184e001f81a58007e1882001f87f78007e0096001f82208007e087e001f82008007e003e00358180800d6189e00358107800d618b600358739800d6080a00358154800d6054e003581f1800d612a600358357800d60d6600358396800d6134a0035801a800fe07e2003f805e800fe07ca003f8062800fe007e004384ac8010e008600798275801e6097e00798526801e6176200798079801e60256007980b2801e60eaa0079807f801e600ca007983fc801e6030a00798084801e60d0200798445801e6087a0079820e81f52008703e30021c00d4008703f10021c00fc008709590021c254c008706af0021c1acc008704150021c041400870fef0021c010c00f3098f003cc436c00f30d9f003cc1dbc00f30aff003cc1ad400f30b01003cc2bf400f309b5003cc1ac400f309af003cc1d5400f30165003cc1bcc00f30b1d003cc01941299004381f18010e006a004381f88010e007e004383518010e16a2004382bd8010e12b2004382208010e020a004381fb8010e1a520043821f8010e0602004387398010e0d1a0043820a8010e1fde004381a58010e084a004386138010e00fa004383798010e129a004380638010e1cc60043874f8010e068a004383678010e081e004382b68010e0b560043803c8010e13ba004384fa8010e1e7a004380bd8010e210a004380b18010e008600cb82928032e0a4600cb807b8032e01e600cb807c8032e10e200cb837e8032e030a00cb80d18032e037a00cb82038032e114a00cb85878032e15de00cb85218032e02d200cb84248032e113a00cb86d283322008703f70021c2b1c008707550021c0194008707f90021c0204008709110021c21ec0087040d0021c010c01970ecb05a9401e60d9e007982d5801e60ada0079821d801e60de6007984a6801e60af6007984a9801e607c600798082801e61ce6007987f7801e60696007981fb801e607d60079857e801e61aca007984da801e602ce0079803c8032e15fe00cb80bd8032e1a8200cb88428032e150200cb85658032e00c600cb80328032e00ce00cb855b8032e200e00cb80c18032e030a00cb820e8032e0b0a00cb88798032e1bca00cb846e8032e10e200cb83eb8032e169a00cb80cd8032e0ab600cb82108032e0e4a0924803cc041400f30fef003cc0d2c00f303f7003cc332c00f30a5b003cc2b1c00f30755003cc1cac00f30065003cc1fe400f30081003cc244400f3087b003cc216c00f30043003cc01e4219100c785a88031e0af600c784a98031e0d5e00c783598031e020a00c7821f8031e088200c781808031e1ce600c7820a8031e1fde00c781a58031e07ee00c7835e8031e0d3200c780c08031e084200c7874a8031e06b200c783ea8031e087a00c784158031e21a600c785a98031e002a00c780a98031e019e00c7801b8031e138200c780638032e160200cb857e8032e15c600cb84da8032e0196011386658044e14b6011383aa8044e1566011380e88357a01970afd0065c2c04019701810065c1abc019706b30065c2bfc01970d410065c059401970a2f0065c1514019700650065c2a0401970e850065c0774144500c782bd8031e030200c780678031e138200c787358031e02a600c782208031e087e00c784fa8031e1e7a00c787798031e018e00cb82908032e0a4600cb807b8032e124a00cb80e582fea018f076f0063c033c018f01530063c0054018f01810063c01fc018f07550063c266c018f052d0063c0744018f00810063c1fe4018f0a2305e0401f6087e007d8220801f60602007d8358801f615be007d85c3801f61832007d84b1801f60d6a007d83b7801f613c2007d8596801f613ea007d836f801f61e7a007d8866801f60e6a007d860b801f602ca007d83aa801f60d7a007d834c801f6163a007d8540801f60a56007d807f801f612da007d81b2801f600da007d80c5801f60242007d84aa801f602260b9e801fc36b4007f06a9001fc0414007f043f001fc1104007f0301001fc39cc007f0fef001fc0d2c007f0425001fc0fdc007f03eb001fc1a9c007f06f9001fc1bcc007f06b1001fc2b7c007f0b87001fc3064007f0963001fc1ad4007f076f001fc2784007f09f5001fc263c007f0b79001fc305c007f003f003ec1af400fb096d003ec1aec00fb09bb003ec079400fb007d0063c0774018f06f50063c2674018f0c010063c125c018f0d830063c033c018f0d0305a9403161ce600c5810780316069600c5876a80316074600c585958396a00fb09e1003ec1dbc00fb0b79003ec277c00fb09dd003ec26ec00fb0d41003ec079400fb01dd003ec019400fb0c01003ec1c0400fb00cf0447400fe0d62003f835a800fe1832003f86d6800fe0d52003f8352800fe087e003f8220800fe0602003f8866800fe1952003f8830800fe08be003f8237800fe0eaa003f803283502006b0dad001ac1aa4006b06a5001ac0f8c006b0105001ac10fc006b0441001ac0c04006b0e73001ac1a34006b0fef001ac0d2c006b03f7001ac1e04006b0d6f001ac3cac006b00c5001ac1714006b06a3001ac1bd4006b06a7001ac1be4006b06f3001ac1ac4006b0adf001ac2e1c006b0963001ac1ad4006b076f001ac2784006b09f5001ac263c006b0b79001ac305c006b0035001fc1af4007f10cd001fc3a7c007f0ca9001fc2944007f046d001fc284c08dd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xe39001ac1f84006b0f2b001ac1f74006b020b001ac010c006b0173001ac1bd4006b0d3b001ac1a8c006b06a7001ac1aac006b0b0d001ac3fbc006b043f001ac1104006b1029001ac1bcc006b0ce7001ac1dbc006b098f001ac1af4006b0f93001ac1a94006b0035003cc3ebc00f309ad003cc1e0400f305c5003cc00fc00f30c87003cc04ac00f30165003cc10cc00f306ab003cc2c3400f3076f003cc263c00f30b2d003cc3e5400f3043f003cc110400f31029003cc1bcc00f30079003ec0c0c00fb0b33003ec3eec00fb0dff003ec1b3c00fb1031003ec1c9c0de100798355801e6161a007983b7801e6131e00798596801e60de60079830f801e61f2a0079821f801e6088200798814801e61ce600798314801e60cae0079832e801e6177e007986ad801e62002007981a2801e60de20079814b801e605fa0079859d801e60c0e00798367801e6206207268021c0d2c00870c270021c0df400870b6f0021c33d4008707c50021c31bc008710710021c3384008708fd0400400fe0866003f8082800fe00ae003f8613800fe07ee003f81a5800fe003e003f814e800fe0fc2003f8620800fe1c72003f83c0800fe0b8a003f83ee800fe0416003f869d800fe18d2003f87f7800fe0096003f8220800fe087e003f830f800fe2082003f8673800fe02e6003f8351800fe0d4e003f8355800fe2052003f8586800fe190e003f8369800fe0ede003f84af800fe131e003f835e800fe1f26003f801f8010e1ce6) (ReplayFast.packedGroup 1 0x6b0105001ac0fdc006b001f001ac0a74006b0c69001ac1ab4006b06a9001ac015c006b0c27001ac0d2c006b0c41001ac012c006b))))
def a11 : List (Nat × Nat) := [(15,0xe283841900ae0568244080021), (26,0x1c5070832015a0910388100060021), (31,0x38a0e1064030415a0910388120080021), (33,0xe2838419e0c8050027c13809804b0244114084), (98,0x7e83841a80cf06682b4132091)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x213005dc0aa4017707df005dc00fc017701fd005dc01f401770ca1005dc1a8c017706f5005dc030401770113005dc420c017700bb0063c18c4018f063903ca402ee0d4e00bb8355802ee161a00bb84f0802ee1b5a00bb837c802ee1f2a00bb84fa802ee0ede00bb839e802ee131e00bb86e6802ee0ace00bb860f802ee18ee00bb8220802ee087e00bb8314802ee017600c780638032e0cba00cb83308032e01960151820e8054606c2015183db80546219e0151831281aea0227004b0089c3284022706a30089c1a9c022706ab0089c1abc022706b30089c1cb4022709a50089c0a7402270f210089c36b4022706f90089c1aa4022703f70089c0414022700570089c309c0227034b0089c3104022706f50089c084c022707df0089c07f402270c1f0089c0f8c022702a90089c101402270c770089c3fbc022704410089c10fc022704150089c1a34022703010089c34a4022700c50089c39cc022700bb0089c044c02a3017b00a8c045402a300f900a8c0fec02a3006300a8c1bec02a3060b00a8c046c02a3012100a8c1f5c02a3079500a8c3a5402a3032f00a8c17f402a305ff00a8c17c402a307b700a8c359c02a3027f072c40486080a0121820a8048602f60121807c8048600ce0121821f80486088201218180804860d56012182b38048618ee012181ac80486070e0121872d80486102a012182178048605160121840c8048604a2012183788048617b2012183a080486147a012188088048601c20121857f8048600ea01218823827ba023707d5008dc20dc02370359074a40456087a011588508370a02270ca10089c1a8c022706a70089c1aac022706af0089c1acc0227072d0089c269402270f210089c041402270fef0089c1104022703f70089c2ea4022709f50089c0424022709910089c2bf402270d650089c43cc02270e6b0089c044c022b06db0395402ee0df200bb8206802ee20d600bb86f1802ee211a00bb805d804560bd20115849883bba02270a4d0089c15e4022705670089c357c022700e50089c4224022700d50089c10f42141010986678042600a20ccc8060c012c0183001f0060c0fdc018301050060c015c01830f210060c00d401830c270060c0d2c01830c410060c084c018307df0060c00fc0183007d0060c3284018306a30060c1a9c018306ab0060c1abc018306b30060c1cb4018309a50060c0a7401830dad0060c1be4018306a90060c1bd4018303e30060c0aa4018304050060c3fbc018304410060c10fc0183023f0060c08e4018302410060c0304021304150084c1a34021303010084c34a4021300c50084c39cc021307d70084c1f54021304210084c3a540213043d0084c106c021302330084c31cc0213106b0084c1bec021304310084c398c021300630084c03e402130ba90084c293402130a5d0084c36d4021301510084c06bc1a8900f98355803e618ee00f9807b803e6136a00f986e5803e602ca00f980c281fe201ef0567007bc1dbc01ef09e1007bc263c01ef06bb007bc15e401ef07ad007bc039401ef0189007bc35fc157100c1808280306069600c1802b80306184e00c181fb80306006a00c18109803060fbe00c1802580306188200c1800f80306007e00c181208030607de00c187908030600fa00c18650803060d4600c18353803060d5600c186d6803060d5200c1837a803060ace00c1814e803060df200c180fe80306183e00c1815480306080a00c183528030618ee00c187f780306088200c187ca80306161a00c18884803060ede00c184ee8030613be00c184f08030613ea00c186e680306131e00c1839e80306018e00c183198030612fa00c183eb803060d7a00c1821180306067200c18060803de019600f7840c803de07e600f7807b803e60aee00f98028803e60f5a00f985a3803e601ca00f9834f803e61abe00f98611843ca01ef09e1007bc1dbc01ef06a9007bc1a9401ef1061007bc294c01ef10af003f4032e0e7a00cb81ff8032e04f600cb884f8046a018f073d0063c36b4018f0c770063c39cc018f07d70063c25e4018f07f30063c1924018f064b0063c2d14018f08190063c0ffc018f027b0063c378c0235007d81a5801f6184e007d8109801f60fbe007d80fe801f6183e007d8154801f6053a007d8220801f606fa007d85b7801f61d72007d803c801f6047e007d8116801f6046e007d811c801f60482007d812b801f61cb6007d83eb801f6064e007d81b2801f61032007d860d801f60c52007d8144801f61d060d92803cc2dbc00f3037d003cc0d2c00f30441003cc1f1400f310d1003cc093c00f305d7003cc175400f30e5b003cc3b5400f30359003cc1f5c00f307d5003cc1fcc00f3032f003cc20ac00f3068d003cc398c00f303cb003cc0f3400f30817003cc43b41cb1003f8790800fe1b5a003f8354800fe0d4a003f8082800fe07ee003f86b1800fe0f02003f8795800fe0b6a0042801ac007c006b0f21001ac36b4006b06a9001ac1a94006b03f7001ac0414006b0057001ac309c006b034b001ac3104006b004b001ac38e4006b07dd001ac1f84006b0d63001ac3cac006b020b00214007e07ee001f80828007e00ae001f86138007e0696001f86208007e1fde001f80258007e0882001f821f8007e003e0035814e800d618d20035871c800d61a76003583ee800d60fc200358356800d60f02003586b7800d61e5600358105800d60d52003582e2800d60086003580b9800d60d4600358353800d60d5600358379800d6205200358586800d60c3e00358673800d60ede003584c7800d60d7a003587c9800d60dea003587ab800d613ea0035801f800d6190e0035801a801e602ca0079803c801f61ce6007d8314801f60cae007d832e801f6177e007d86ad801f62002007d81a2801f6052e007d849c801f605fa007d859d801f61f16007d81ed801f60c0e007d8367801f60d76007d837d801f62062007d82d582eaa00f3062b003cc0c0c00f30b21003cc2ccc00f30fbb003cc3a7400f30e5f003cc3c3400f30aed003cc3d9c0fd1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xaf5005dc331c017709bf005dc1bbc01770ffd005dc3e2401770139005dc292c01770e6b005dc2b4401770f99005dc263c01770735005dc43cc01770069005dc1aac0177094d005dc379c0177107f005dc0354017706cf005dc324c2181003582b3800d608820035831c800d60c62003581fb800d62106003583ca800d61e42003586d6800d60d5200358352800d60d8e00358353800d60df200358355800d6161a003584fa800d6137e003586e6800d616fa0035802f800d6191e003587ce800d604560035883d82342003f0105000fc015c003f0c27000fc012c003f0441000fc0fdc003f034b000fc3fbc003f0c41000fc007c006b0f21001ac36b4006b06a9001ac00d401770405005dc0a740177) (ReplayFast.packedGroup 2 0xbb84ac802ee0f4e00bb8353802ee00be00bb8355802ee137e0b0c801ac1104006b0639001ac18c4006b03f7001ac420c006b0795001ac0814006b1037001ac1cb4006b0f21001ac1b1c006b0567001ac00d4017706a3005dc328401770b51005dc08ac01770577005dc017c0177))))
def a12 : List (Nat × Nat) := [(15,0x38a0e106402b4122021), (26,0xe283c01c00d5066032015c09c04c824411208402080c0052021), (31,0x7141c20c805402701300910448210082021), (60,0x7141e00e1067830017e0ae050027c13809904b024411c08b), (62,0x1c5070833c1900c005882b414009f04e0264122084), (93,0x38a0e006a83301900a804e0104050021), (123,0x3589978c6a0fc0678300100071037013c08203e01800bc052026), (124,0x6350e283f019e0c004001c40dc04f026010407c03001780a404c008), (132,0x15541e009e04e01c0082021), (138,0x39f83f01e00e4070835019e0c50500210102041), (141,0x4001c20de0680334140099), (144,0xc6a1c508083f01c20d9068033c19a0ca06002c415a09c04c823811808b04001c409e04101f00bc052008)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5f82028017e053a005f81548017e07c6005f802f8035616fa00d5865080356137e00d58351803560dea00d58353803560df200d58355803560d5e00d5857e80356136a00d58359803560e5a00d5837780356149200d584c780356175200d585a48035602ca00d587858035621e600d58032803560ff200d586a080356030a00d5835d8035619261092802fc041400bf0057002fc0fdc00bf008d002fc083c00bf0c5b002fc07f400bf03e3002fc313c00bf02a9002fc0a7400bf0405002fc02f400bf0441002fc34a400bf0347002fc309c00bf0c29002fc10fc00bf0301002fc1a3400bf0f21002fc1b1c00bf001f002fc012c00bf0eb9002fc397400bf0c1b002fc103400bf00e7002fc1f1400bf03f3002fc093c00bf05d5002fc396c00bf0183002fc20f400bf0ecd002fc182c00bf082f002fc062c00bf042f002fc0e8c00bf0e6f002fc0e6c00bf0bd9002fc23c400bf0429002fc0c3400bf0345002fc07fc00bf0d67002fc101c00bf005f006ac413c01ab00ad006ac035401d305970074c167401d300f10074c038401d301890074c229401d3087102534017e0862005f87908017e1b5a005f83548017e0d8e005f863b8017e020a005f802f803a616a200e98351803a60dea00e98353803a60df200e982b3803a60d5600e98378803a60f5a00e980c4803a603ae00e9834284122015b08f10056c1b1c015b104f0056c036c015b09470056c0354015b06ab0056c2544015b00e90056c0624015b06a70056c2534015b00ad00c7c2564031f007500c7c1b5c031f0a8b00c7c24a4031f0cd900c7c058c14fd018b872d8062e102a018b83908062e0c4a018b86748062e0bfe018b83008062e0f2e018b84038062e15d2034480c1c396c03070e6300c1c0d140307030d00c1c396403070e6f00c1c33b403070721040a4039e081a00e7860d8039e020a00e7821f8039e088200e781808039e1cba00e782028039e0d1a00e7820a8039e1e4200e786d68039e0d8e00e781f78039e047e00e781168039e047200e781208039e045600e7812b8039e1cb600e788738039e1d0600e7841e8039e103200e787318039e050e00e781448039e04fe00e781458039e068a00e783028039e1cb200e785958039e116e00e782148039e17b200e786478039e156a00e784df8039e087a00e7806a8039e01ce018380c48060e195a018383578060e1ad6018385808060e136a018383598060e0b2a018384d88060e1cd6018384c78060e1752018385fc81aea011b0f210046c36b4011b001f0046c0414011b00570046c309c011b004b0046c1104011b03f70046c02340307062900c1c109c0307065d00c1c198403070bd300c1c3ae403070e5d00c1c10340307011300c1c0814030701fd00c1c30cc03070c1f00c1c05a4030707b900c1c30b403070d7b00c1c3164030705f300c1c102c0307062500c1c1764030705d500c1c09dc0307034d00c1c1fbc03070bc300c1c1f140307083d00c1c0fbc0307022d00c1c090403070e5b00c1c203c030703cb00c1c1a540307015100c1c2f5c03070ddb00c1c017c16a101698089805a603fa0169860f805a6186601698102805a61d7201698206805a61cba01698220805a60c5201698330805a60cba01698213805a60caa0169881b805a60e5a016986d6805a60d8e01698613805a6080a0169814e805a6055201698113805a6210601698462805a602d2018383e28060e0bae018382ea8060e1d66018381298060e0f6e0183884f8060e0bda018382fe8060e0c4a018383ca8060e15b2018383cb8060e21820183831d8060e068a018385d68060e0862018388738060e01aa018380c48060e1bce018383558060e161a018384fa8060e1bd2109a80b4c08b402d3023900b4c08ac02d3025700b4c396c02d3032700b4c306c02d3081900b4c3a0c02d3028906c94044e1d72011382068044e1cba011382208044e0c52011383308044e0cba011382138044e0d8e011386138044e018e011380608044e080a0113814e8044e0426011381528044e2106011386068044e0662011380658044e183e0113860d8044e213e01138089805a607de01698115805a604ae01698741805a6107a0169840c805a60512016986c9805a60476016980a8805a60d2a016981d98322202a30dad00a8c439c02a3103700a8c1cb402a306c700a8c371402a300d500a8c039c02a3018900a8c32b402a30b0d00a8c1dbc02a309e100a8c27d402a3073500a8c37a42135011383e28044e0ff6011382ea8044e0bfa07b68065c16d4019702290065c1f14019707fb0065c094c019705fd0071403061cba00c1875c803060cba00c18613803060fb600c183f080306041600c1861980306066600c1863780306045200c183e080306181e00c183e2803060ffe00c18129803060c3200c183fd803060bfa00c186c880306052a0bbe8046c40dc011b072d0046c3c84011b0dad0046c1aa4011b06a50046c007c011b01050046c015c011b0c270046c012c011b04410046c10fc011b03f70046c0c0c011b06310046c0304011b0c830046c303c011b06150046c1864011b060b0046c0fbc011b00bb0046c031c011b108f0046c3714011b07bf0046c0a74011b0e5f0046c3b1c011b07db0046c30cc011b02290046c172c011b0b7d0046c1a6c011b07e90046c3e24011b0a4b0046c1df4011b0f670046c02340197043506464031e069a00c7815481f82018301050060c1104018303f70060c07f401830c330060c0304018f034d0063c0aa418b100c1802b8030603fa00c1860f80306186600c1810280306088200c1831c803060c6200c1821f80306060600c18315803061e4200c1836380306003e00c1808280306184e00c180258030607ee00c1801a80306053a00c187638030604ee00c183ee803061d5200c186bd80306066200c1813a8030615ce00c1840c803060f7600c18312803060e8e00c182fa803060f2a00c1812b822ea006b0205001ac02ec006b0f21001ac00d40183008d0060c021401830e4d0060c017c08c5) (ReplayFast.packedGroup 3 0xe780298121201ab0441006ac10fc01ab00f1006ac03cc01ab0715006ac1c0c01ab01b5006ac236c110d00cf84a98033e020a00cf82208033e0d6a00cf84da8033e0d6200cf80b28033e0de600cf83fc8033e0d4e00cf855b8033e0d46100c8046c254c011b06af0046c1acc011b072d0046c1b24011b09bf0046c12e4011b05010046c121c011b04ff0046c126c011b06ef0046c141c011b0d170046c2c04011b0ae30046c2bf4011b0e6b0046c0054011b00cf0046c3554011b0b5b0046c061c1335005f800f8017e020a005f802b8017e184e005f80258017e07ee005f87908017e0d8e005f86d68017e0d52005f83528017e011a005f820a8017e189e005f81a38017e041e005f86148017e18b6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9530067c1abc019f06b30067c1104019f043f0067c03bc019f0ceb0067c0774019f01850067c0634019f08770067c0404019f00cf006ac1dbc01ab09df006ac2cb401ab0989006ac263c01ab00d5035e4063e08be018f8029811e201ab0581006ac03540ff100e98230803a600a6047e806ac05ec01ab0063006ac019401ab0067006a4039e08ce) (ReplayFast.packedGroup 0 0x19f06c90067c04b4019f))))
def a13 : List (Nat × Nat) := [(26,0x38a0f007003541980c805702701320910448210082021), (47,0x7141900ad04c8244082021), (70,0xe283f81e00e006002b815009e0400180080030), (86,0x38a0fe07e03e01e00ea07203801800ba05702a00d8066032018008203e01e00c806001a), (96,0x7283801a80cf06403141600ad050027c138099048822010804f), (99,0x3c419e0ad050024411c088), (101,0x1ca0de06282fc1700ae056828013e0990470230110087), (103,0x38a17107f03f41c80d406002b815009e04202000f007103081700ac04c024810006002f0148084014008), (115,0x64030013c09c0308120080021), (116,0x6002b813c09c030810005c021), (137,0xe283801a80cf06603201800ad050027c1380990488220108041), (168,0x1c507c03c01c00cc06403001740b605702a00c804101f00f0060016), (180,0xe283801a80cf06603201800b1056828013e09c04c8244108041), (193,0x3fc1c80e006f03681a80d006783341940ad055027011c08c), (197,0x8003f81d80e006f03681a80d006783341940ba05c02b41540a004e026411c08c), (199,0x6002a013c09c0308100050021)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1383518004e16a2001382bd8004e12a6001385868004e0ede001384c78004e0d920013821f8004e0882001388148004e13fa001384f08004e1f2a001386138004e1f3a001384fa8004e0e6a001380f88004e002600cf819a8033e066200cf819b8033e019e00e7814e8039e1d9200e786938039e0fb600e784a08039e05e600e781778039e03fa00e7835e8039e129e00e7860f8039e1aa600e7813b8039e07e608188067c1b24019f09530067c3e54019f0b0d0067c2784019f076f0067c27d4019f07350067c2dfc019f06f30067c1a9c019f06a30067c3cf4019f11090067c1104019f07770067c420c019f0ac70067c019c019f00e70067c1dec019f0dd700674039e040a00e781528039e190a00e780608320a019f0ab90067c061c1335006783798019e081a006787568019e18a6006784a78019e018609408009c254c00270b0d0009c27d4002701f10009c1b2400270f950009c27840027076f0009c1cd400270f9d0009c2dfc002706f30009c1a9c002706a30009c3cf4002711090009c10fc00270c410009c1f7c002707dd0009c1dec002703e30009c43cc002704050009c0a7400270ab90009c1ddc002701870009c071c002700130033c019400cf0b1d0033c350400cf085b0033c2f0400cf04e10033c169c14e90053802f8014e003e005380828014e00ae005386138014e0096005381fb8014e189e005381a38014e041e005386148014e18b6005382028014e053a005381548014e054e005380298019e00da006780338033a00db0c270036c083c00db00bd0036c10fc00db04410036c0c0400db0eb90036c34a400db0c1b0036c397400db0c4f0036c0a9c00db02a90036c0a7400db03470036c1a3400db03a30036c2cac00db0e5b0036c04a400db022d0036c3b3400db082f0036c20f400db07c50036c182c00db05d500c54019e00ae006780828019e07ee0067821f8019e0882006781808019e00a60067875c8019e081a006786138019e041e0067805e8019e1a520067860d8019e07ca0067862d8019e03fa006781f18019e189e006781538019e05520067814e8019e080a006781a38019e18520067802f8019e003e006780258019e00da006780738019e0d46006784ac8019e16a20067801d8019e00ce00e9861d803a6096600e98079843ca00cf09530033c1b2400cf04410033c10fc00cf00e90033c306400cf00f30033c2bf400cf09410033c139400cf04eb0033c1dbc00cf09e10033c04b400cf017b0033c07c400cf0ab90033c071c00cf097f0033c3cdc00cf0bc10033c019c163900e984a9803a60d5e00e98359803a60d3a00e98665803a616ba00e985d8803a61e7a00e98096803a602f600e980b2803a601e200e980f8803a61a8200e982bd803a60d6a00e98540803a60a8a00e98033803a60d6200e980e3803a6128200e984bf803a60f3e0e848073c36b401cf06c90073c1a9c01cf06f90073c1bcc01cf09430073c1ac401cf0adf0073c306401cf09630073c2ffc01cf06b50073c1a7401cf076f0073c278401cf09f50073c2d6401cf0b4f0073c2ec401cf07350073c059401cf003b0073c07c401cf0d410073c2a0401cf00670073c071c13b5006d86d6801b60a36006d80368039e0df200e780468039e16b200e7807382d3a00db06c90036c110400db043f0036c1a8c00db09590036c2d4400db00e70036c253400db04bd0036c12ec00db04b30036c12fc00db04b10036c1bcc00db0e6b0036c03c400db01650036c07c400db06b10036c301400db06b50036c061400db01c70036c1dbc00db07f90036c01b41e6d00e7821f8039e088200e781808039e1cba00e784a98039e0d5e00e783598039e0d1a00e7820a8039e0d9200e780098039e00ca00e78073803a61b3e00e98272803a614b600e984fa803a60a1600e98078803a601de00e9807f803a61aca00e98395803a61abe00e980e8803a6122600e986a5803a607de00e9835e803a60f8a00e98127804a201cf00650073c254c01cf06c90073c05ec01cf0d5f0073c020401cf01bf0073c1fe401cf01650073c057401cf04e70073c13ac01cf09b50073c135c01cf0e6b0073c07c401cf0f3703b7402361b5a008d8364802360882008d821f802360d4e008d837c802360de6008d84a1802360d62008d856f802360d6a008d83b78023613c2008d84fa80236131e008d8796802360d76008d80c38023603e20c048029c041400a700570029c0fdc00a7020f0029c316c00a703e30029c313c00a702a70029c0aa400a7029d0029c101400a700bd0029c110400a70d290029c0d1c00a70c270029c30a400a7005f0029c1b2400a7001f0029c012c00a7043f0029c023400a700cf0029c039c00a700e90029c063c00a700f30029c035400a706a30029c1a9c00a706f30029c1ac400a706b50029c1dbc00a7098f0029c1aec00a70053009bc27d4026f0d41009bc019421e5005385a78014e00a60b4c806ac2d4401ab005305a94033e12a600cf81f18033e0d9200cf84df8033e097200cf827f8033e093600cf82718033e0a0a00cf85718033e15fa00cf86a08033e16b600cf8032843ca011b03e50046c10fc011b04410046c0c04011b068d0046c1054011b01050046c0e8c011b08150046c2cac011b04210046c396c011b041b0046c0354011b01290046c033c011b05070046c3b5c011900cf80738033e01d200cf80678063a02530e5b0094c399c02530e630094c060c025303450094c09fc0253030d072c4033e12a600cf83578033e0d6600cf83968033e134a00cf8067804a6025201378284804de03d60cd68094c07d4025301e902864033e088200cf821f8033e01de00cf83648033e12a600cf83578033e0d6600cf86758033e025200cf8067804de026e018d8691821da019f00cf0284403561cb600d5820d80356088200d5821b803560c3200d58743803560ce200d5855780356087a00d581e880356011a00d580738035601d200d580c780356019e00d582358035600a604888067c1b24019f00cf006ac05940d01) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xcf0034c0fbc00d3022b0034c253c00d305610034c01a401cf00e70074c1f0c01d308190074c103401d30c1b0074c09dc01d309410074c1ddc01d30dd70074c3cb401d3054f0074c0284012d00e783bd8039e16fe00e783798039e129e00e782b08039e07de00e784a98039e161a00e783538039e0d4600e7879e8039e13c200e783b78039e221200e787ca8039e0d9200e7812b8039e049a00e783c38039e128200e783bb8039e1bae00e780618039e1e5a00e782a78039e014200968067c1e54019f07c50067c17d4019f05d503a340306186600c181098030603fa00c1811480306181e00c1831880306018206288009c309c002700130067c0d34019f02a903ee4004e16fe001383798004e0d4e) (ReplayFast.packedGroup 2 0xd309530034c2c3400d30b7f0034c1bcc00d306a70034c1a8c00d30f3d0034c278400d3076f0034c442400d30f950034c1b2400d30c270034c110400d307db0034c316400d30dab0034c081400d301fd0034c43cc00d303350034c0d3400d303310034c0cdc00d30f610034c322c00d3077b0034c307c00d309f50034c18c400d3))))
def a14 : List (Nat × Nat) := [(9,0x1c5070033c1980c806002b414009f04e026412208c04201f40c2040), (41,0x71419a0c80568264122021), (51,0x19781bc0cf060028013e099042010007e02f), (52,0x71419e0cc06403001780b0056828013e0990488230108040), (54,0xe283f41c00cf06682b414009f04e0264122084), (70,0xbf25540e283f01e00c005d02b810806102000f8060004), (96,0x1c00cf066032018a0ad050027c138099048823410804f), (103,0xde06c02f01600ad050027c13209604a023811808b), (106,0x5d004f02700c2021), (148,0x1fe0e407003681a80d006783341940ad04e023811808b)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5f0009c1b24002700530009c40dc0027072d0009c004c00d307630034c26fc00d30ffd0034c3ffc00d306ef0034c04e400d302a70034c187c00d306110034c2c9400d30a630034c324400d30f990034c263c00d3110b0034c10f400d302f50034c1aac00d306bd0034c1a9c00d306a30034c2d4400d3003b0034c01a4012f00370010401a6206e00698663801a61cd6006987fe801a6184e00698153801a60076006985b8801a60e5a00698377801a61752006984df801a6192200698355801a60d4e00698351801a61ffe006984de801a6081a00698308801a6088200698885801a61f320069809c801a607e2006985a9801a6203e00698060801a605c2006984a7801a618b2006984a6801a61bae00698782801a6082e00698563801a6145e0b9e801dc0d34007700c7001dc1f74007701fd0619400861dba002183538008612b2002184de80086081a00218663800861cd600218396800860dde002185d48008616e200218010800ee129a003b86eb800ee1336003b80c3800ee0f0a003b8287800ee02ca06808010c10340043072d0010c1bbc00430cc70010c100c004302d70010c2c140043077d0010c3ef40043054f0010c0734004301d50010c22ac0043085f0010c00841329001380298004e16fe001383568004e0d520013802f8004e0d920013800f8004e020a0013802b8004e184e001380258004e08820013821f8004e07ee00138009800ee01aa003b8351800ee0d4e003b8355800ee0de6003b8814800ee1f2a003b8586800ee054e003b830f800ee0c22003b8592800ee14c6003b83b7800ee13fa003b8885800ee087a003b817a800ee081a003b84c7800ee0dea003b835e800ee2032003b801d801a6041600698619801a603fa00698821801a6018e006983a9801a60606006985df801a61f3a006984fa801a6066600698033801a60e86006987b6801a602c6006980ee801a603be0069842b801a614d2006986ea801a612920069814a801a6046207c08033c1ab400cf06a90033c1bd400cf040d0033c278400cf076f0033c1a8c00cf06a70033c2fec00cf01d30033c077400cf0beb0033c2ae400cf09d90033c375400cf02dd0033c0b5c00cf06fb0033c1bc400cf05610033c01ac00cf01970583400ee00a6003b8025800ee0026003b806a800ee0d46003b8353800ee0d56003b87ca800ee00be003b8364800ee161a003b85bf800ee0de6003b8531800ee054e003b830f800ee164a003b817a800ee0ede003b84c7800ee0d7a003b880c800ee081a003b821e800ee020a003b8308800ee0882003b802b800ee184e003b8885800ee087e003b8814800ee13fa003b84f0800ee2212003b8356800ee07ee003b83ed800ee18b2003b86d5800ee03fa003b81a6800ee0666003b8198800ee066e003b87b0800ee0dc6003b860f800ee13ea003b8315800ee0c5a003b8319800ee01ce003b878f800ee1176003b8158800ee055a003b837c800ee1baa003b8797800ee055e003b86d9800ee117a003b8378800ee1032003b813f800ee051a003b845f800ee0db2003b873c800ee1816003b87ec800ee036e003b8783800ee0856003b835d800ee03ba003b80f0800ee14ea003b834084482002700530009c40dc0027072d0009c26940027005f0009c1b240027001f0009c0414002700570009c309c0027004b0009c11040027043f0009c0fdc002700c10009c004c007702a7001dc187c0077106d001dc184400770b25001dc298c00770fdf001dc1f6c00770c59001dc36ac00771041001dc10f4007702f5001dc1034007702d9001dc0f8c007701fd001dc0d3400770331001dc3d8400770e83001dc307c0077062d001dc106400770633001dc039c00770db3001dc33ac00770257001dc0fe400770819001dc0ffc0077027f001dc0a3400770e59001dc22fc00770429001dc302c00770827001dc10dc0077003b0033c1dd400cf05970033c166400cf00f10033c41f400cf04a50033c130c00cf04d30033c3fcc13cd003b81fb800ee0882003b8308800ee01ce003b81f7800ee0c66003b8082800ee18b2003b81a6800ee082e003b821e800ee0d92003b81f8800ee087e003b801d8019e1922006783558019e1b8e006784a88019e0d4e006784a78019e156e006782b88019e0a9e006784ac8019e0ac20067804b8019e013e006780ac8019e0166006784378019e10ea006785f68019e0156006786eb8019e0202006785268019e03660a8e801dc10640077043d001dc1dbc007709e1001dc27d400770c03001dc27bc0077098f001dc1cd4007701dd001dc0784007706bd001dc1aec007701ad001dc276400770beb001dc20440077003b03d34004e0882001383648004e0182001385bf8004e184e0013821f8004e12a6001387ca8004e161a001388848004e0ede001384c78004e00260067835d8019e0c4a006780348019e053a006781528019e0552006783bb8019e2106006783bd8019e00ce00cb80fe8032e045200cb83ef8032e190600cb86078032e01ce00cb819a8032e0196101a8033c0aa400cf0f9d0033c0a7400cf10830033c189400cf06f30033c1a9c00cf06a30033c3cf400cf00c10033c309c00cf0c1f0033c1a7400cf00650033c019c01df00e70077c18a401df0e5d0077c197401df06610077c1f1401df05d503db4039e0c6200e7831c81e5200cf06f30033c1a9c00cf06a30033c3cf400cf0ac70033c278400cf076f0033c2de400cf04050033c263c00cf0c270033c0fbc00cf022b0033c253c00cf00e70033c1f7c00cf03e30033c03a400cf00670077c2ca401df037f035e403a60ac200e984cd803a6010200e98050803a610de00e982a98025a01cf06f30073c08ac01cf094f0073c08b401cf03ef0073c1a9c01cf06a30073c3cf401cf0ac70073c278401cf076f0073c2de401cf04050073c2d4401cf09530073c40a401cf09fd0073c0cd401cf02270073c019c01cf0c830073c266c01cf03030073c3d4c01cf01570073c028401cf09490073c10f401cf0bed0073c16141605) (ReplayFast.packedGroup 4 0x17e137e005f85868017e0d56005f83538017e0d46005f85ab8017e206e005f83968017e0dde005f84c78017e0f46005f86638017e1cd6005f87cc8017e0272005f830f8017e054e005f82208017e087e005f82218017e184e005f85d48017e0e6a005f802f801a605fa0069849c801a60bd6006982fb801a6081200698309801a60c1e00698303801a6087a0069856d801a621ea006984ac801a62082006986eb801a6156e006984a7801a602c600698825801a6129a00698315801a606060069849d801a600d2009784a88025e012e00ab8594802ae1ff600ab87d6802ae06fe00ab8731802ae1a1600ab82d5802ae0f9200ab87fc802ae1cb200ab882f802ae1b1600ab820b802ae103a00ab821a8401a012f0ac7004bc058c012f0735004bc266c012f0a37004bc061c012f0b930287401a6158e0069839a801a6018600698796801a6146e006980c3801a61726050e802fc26fc00bf0b0d002fc1aac00bf06a7002fc3e6400bf1037002fc04e400bf0fff002fc110400bf040d002fc0b9400bf02e1002fc0b6400bf02df002fc3fec00bf104b002fc253400bf0e83002fc1df400bf094f002fc18dc00bf0639002fc2b1c00bf054f002fc158c00bf0053002fc256400bf0dd7002fc2adc00bf09ed002fc363400bf00b1002fc066400bf08ab04ca4014e0c1e0b2e8009c007c002701050009c015c00270c270009c012c002704410009c0fdc0027))
def a15 : List (Nat × Nat) := [(9,0x38a0c80568264122021), (16,0x35798d0aa80f007003301900c105f82a010007f03201800a804f00f8074034004), (29,0x78833c1600ad050026412208e), (41,0x1e80c105902b4152094), (47,0x1c5078038019e0cc064030415a0a004f8260122084032018009e01d), (51,0x1ac4cbc5d106082fc15008003f81f40e206e03201780a8050), (115,0x1aa0c505c0280132096), (116,0x3ab1c0caa80b6037019007c03701800bc05202600b0038010004)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2ff002ec1a2c00bb0683002ec084c00bb00df002ec326400bb0bcb002ec358c00bb06a3002ec1bd400bb06a7002ec1be400bb06ab002ec1abc00bb06b3002ec1cb400bb005f002ec1bbc00bb0cc7002ec292400bb0e6b002ec2d2400bb0c97002ec2ea400bb0b79002ec1a9c00bb06ab002ec1abc00bb06b3002ec309c00bb043f002ec110400bb02ff002ec1a0c00bb068b002ec312c00bb0213002ec037c00bb0349002ec310400bb02a7002ec0aa400bb029d002ec303400bb0207002ec080400bb0319002ec017c00bb0cc7002ec39ac00bb072d002ec1bbc00bb098f002ec397400bb1003002ec36b400bb06f9002ec0c6c00bb03e3002ec1b1c00bb0405002ec0174011b0ba50046c2b1c011b0b850046c061c011b07850046c424c011b043d0046c3ddc011b10c10046c3724011b0e630046c40f4011b03cf075b4017e1cba005f81a48017e194a005f86708017e0fe6005f88658017e049e005f86048017e117207c4802ec1a9c00bb06ab002ec10fc00bb0441002ec0bfc00bb0e5d002ec36b400bb06c7002ec1a0c00bb0411002ec26d400bb09bf002ec373400bb0ca5002ec338400bb00f9002ec1fcc00bb0063002ec30240df5001f86d68007e0d52001f83638007e0d06001f821f8007e0882001f817f8007e0822001f80828007e07ee001f82c58007e0b1a001f856f8007e0eea001f803b8007e003e005d864c80176208a005d8351801760dea005d8823801760d4e005d837c80176030a005d835580176136a005d86ae801761b9a005d80bd82b0a003f04ef000fc1264003f0457000fc12d4003f04f1000fc3a84003f056b000fc05ec003f043d000fc411c003f018505614004e020a0013802b8004e184e001380258004e08820013821f8004e07ee0013800f8004e0026005d802e8017e0d1a005f81808017e189e005f81a38017e041e005f86148017e18b6005f82028017e053a005f81548017e054e005f81f18017e0f02005f87958017e0b8a005f82da8017e011a005f84a98017e00be00c382c58030e0b1a00c3856f8030e00ee0d6a8046c36b4011b06a90046c1a94011b01050046c0fdc011b0c990046c2f2c011b0d630046c1a8c011b06f50046c26fc011b0e5d0046c1a9c011b06f90046c1ad4011b07c90046c1f14011b06ab0046c1b4c011b02530046c0674011b0b9d0046c398c217d005f86d68017e0d52005f83528017e087e005f82208017e0602005f80828017e07ee005f802f802361886008d85e38023600ee008d8351802361cba008d8358802361832008d83e4802360f8a008d835a80236081a008d81298023620e2008d805580236173a008d840a802360746008c802fc254c00bf06af002fc1acc00bf072d002fc1b1c00bf0105002fc0fdc00bf09bf002fc255c00bf0501002fc138c00bf0469002fc1bbc00bf0459002fc126c00bf04ff002fc12e400bf0ae3002fc2bf400bf0e6b002fc04ac00bf0165002fc013c00bf0735002fc2d6c00bf0487002fc2b1c00bf0e5d002fc1f2400bf0c6f002fc103400bf06ed002fc266c00bf00fb002fc04cc00bf010b0445401760026005d800f801760096005d802e8017e0166005f87908017e00be06c88059c2dfc016700770059c1d8c016709bf0059c326401670b0d0059c1a8c016706ab0353401de0d5a00778354801de0d4a007785e5801de188600778379801de0d4e06a2802ec110400bb043f002ec1dd400bb00f1002ec3ff400bb045b002ec017408e5005f830f8017e054e005f82208017e087e005f80828017e0886005f85bf8017e0d5a005f83548017e0d4a005f80098017e00ae005f80258017e07ee005f802f801de1886007785e3801de0d4600778353801de0d5600778586801de01560077804b801de00ee00b38307802ce0bc600b386de802ce05fa00b386d9802ce05b20e82804bc0b7c012f0607017e401de0d4600778353801de0d5600778586801de13c2007783b7801de16fe00778356801de20820077837c801de16f2007784c7801de087e00778220801de2052007784fe801de0c3e00778153801de08860077837d801de00ee009784e68025e087a00968055c277c01570b490055c2774015710610055c308c0157005d03734025e05f60097849c8025e0c26009781728025e05b20097877c81bc200ef06a3003bc1a9c00ef06ab003bc442400ef0b7f003bc1ab400ef1041003bc1be400ef0ac7003bc1bec00ef0b0d003bc1dbc00ef043f003bc110400ef104b003bc0c0c00ef06e3003bc278400ef0b79003bc1aa400ef06f5003bc263c00ef1029003bc27f400ef061f003bc0a9c00ef0443003bc1a9400ef0077004bc1af4012f037f004bc398c012f02e5004bc3774012f0ff5004bc24e4012f06cf004bc3e74012f09f5004bc3eb4012f0163004bc3754012f103b033f401de0ede007783d1801de13c200778153801de184e00778066801de183a007780e8801de03a6007784f6801de17e600778753801de069a007783ee801de04160077836a801de00e60077803b8025e0de20097836c8025e194e009782fa8275a00bf02a7002fc110400bf043f002fc041400bf0443002fc40dc00bf072d002fc004c00bf001f002fc015c00bf0c27002fc012c00bf03f7002fc26fc00bf0fff002fc331c00bf06ef002fc04e400bf0b0d002fc3e6400bf0e6b002fc292400bf098f002fc26b400bf06ab002fc1a9c00bf06a3002fc2d4400bf0173002fc017c012f034d004bc031c012f0ff7004bc3104012f07dd004bc3cac012f0ffb004bc2564012f1041004bc082c012f09bd004bc412c012f094d004bc1b54012f0633004bc0c0c012f0637004bc2de4012f0ac7004bc1b8c012f0f29004bc1aec012f0d19004bc025c0157094f0055c2ca401570cc10055c074401570bf30055c01cc015700770055c2544015706d90055c329c015705f504eb4025e07ee0097879783b7a00d3094d0034c2b1c00d30cc70034c39ac00d3072d0034c1bbc00d30b790034c26f400d3094f0034c2ca400d30f090034c3c1417b5) (ReplayFast.packedGroup 3 0x8d80468032e01b600cb86f28032e023200cb82648032e07de00e88061c26fc018706b50061c1ac4018706f30061c103401870ea30061c40f401870b2902834023600ca008d80bd802360ad6008d8280802361cd6008d84a9802360d5e008d8359802360e5a008d8377802361abe008d8040802360142008d83fc8023610de008d80b18023602ba008d82a9802360a06008d8556802360ce2008d853680236207e04c8802ec012c00bb0013002ec0fdc00bb0105002ec015c00bb0c27002ec0d2400bb0c41002ec312c00bb0405002ec0a7400bb02a9002ec0a9c00bb0c0d002ec0f8c00bb0207002ec110400bb0319002ec007c00bb0dad002ec1aa400bb06a5002ec080400bb06c7002ec10fc00bb))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8d872e8023612a6008d8357802360d66008d83968023607ca008d8613802360692008d8606802360632008d8103802360626008d81f1802360d8e008d8341802360d16008d82808023609de008d822c8023609fe008d825c802360dde008d824d802361cd6008d85d28023601ea008d80bd8023616b6008d83aa80236158e008d8032802360186) (ReplayFast.packedGroup 0 0x236087e008d82208023605fe))))
def a16 : List (Nat × Nat) := [(9,0x1c506402b4122021), (15,0x1c507803601920c005702a013809803280c0042008), (46,0x1c50568244082021), (47,0x1c20d806a033c1980c9050027c1380980488238116086), (52,0xd5e6342aa038016c0ae04001fc0c806002a013c060004), (59,0xcbc0c004e02600c2021), (70,0x1c5078038019e0c906002b81500a004f82441160840320180080030), (75,0x3041780b7058028013e040), (85,0x1ac4ba455504e02600c2021), (89,0xe283801980c80600270130021)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8d84f7802360326008d807e8243a00f7010f003dc05b400f701b304864019607fe0065803a8019611be0065836c81b8a008305ab0020c1afc008305610020c32ec008309650020c1aa4008306a50020c394400830e0b0020c1b0c008308750020c01c40083009f0020c02bc008306fd0020c2f7400830d1b0020c010400cb0065003dc14e400f70541003dc30e400f70989003dc1d5400f700730711401960082006584b2801960d52006583528019614a2006585a7801960a7a006583aa80196159e0d048020c14ec0083053f02234003e0b56000f80b98003e0d46000f83538003e0de6000f83588003e0d6a000f83b78003e0f46000f852d8003e02ce000f84c78003e0d7e000f82b08003e12ca000f83548003e0d4a000f87288003e1c16000f80208003e03c6000f835e8003e009e000f84b08003e002a000f800780196169a006585ee801960eaa006582a5801960dfa08748027c0dec009f03a507d34010602ce0041835f801060ac2004180b9801060d4600418353801060de600418358801060d6a0041865d8010612ca00418354801060d4a00418705801060d8600418027801060ff20041843a801060d2e0041803d801060ab600418020801961c22006580e180196039200658349801961a260065801e81122008305ab0020c382c008306c50020c1b0c008306bf0020c383c008300a90020c2a6400830a070020c010400cb01a10032c294c00cb0147043f4013e0b56004f80d18013e037a004f86898013e140e004f82238013e13d60b18801cc004c007309f7001cc1ad40073076f001cc263c007306cf001cc059c007309e1001cc1afc00730561001cc109400730e05001cc3a3400730ecf001cc394400730e0b001cc1b14007306c3001cc1004007303f7001cc10cc00730e45001cc2a5c00730e3f001cc1af400730fe3001cc369c0073005d001cc2e4c007303e9001cc25840073034b001cc3034007303e3001cc1fe4007301a3001cc06f400730729001cc281c00730d2b001cc111c007309db001cc00e413d1001f84fb8007e0d6a001f83b78007e131e001f83678007e13c2001f835f8007e0ac2001f82128007e1c0a001f87468007e1d9e001f83618007e0802001f81a88007e003e004f8027801961662006584fa801961c8a0065871f8019602c60065802e8019607d2006586068019607c6006583fc801960346006580de8019615de0065850380196083a006584ed801960842097c802ec1dbc00bb098f002ec1b3c00bb0163002ec16ac00bb09e1002ec1afc00bb0561002ec32ec00bb0e0b002ec1b1400bb06c3002ec37ac00bb054d002ec28c400bb00a705694013e06a2004f835a8013e0ede004f84c78013e0552004f86228013e07d2004f8027801760d7a005d81eb8017600ae005d81c5801760722005d872c801761cd2005d81cb81f4200af0901002bc1f4c00af039d07344013e0552004f84fb8013e0d6a004f83b78013e131e004f83678013e0b56004f835f8013e0ac2004f865d8013e1c16004f83618013e03c6004f80c88013e0362004f80278015e00ae005d869c80176143a005d80b08017602be005d80e88017603c2005d84f78017617e6005d82d28221200af01e3002bc10c400af0ad7002bc23fc00af0161002bc10bc1625004f83618013e0362004f835f8013e13ee004f835a8013e0ede004f84c78013e0d9e004f80c88013e03c6004f81548013e1976004f87058013e0856004f81c58013e1a72004f85898013e1ba6004f856b8013e02e2095e8025c06c4009701e30025c16ac0097004b0027c10ac009f0d390027c2c4c009f04310027c10bc0fa1004b84808012e0fa6004b82188012e085e004b850e8012e03c20a7c800fc0d44003f09f7000fc1dbc003f098f000fc1b3c003f07a3000fc1094003f0ecf000fc1b14003f06c3000fc1afc003f06bb000fc3f8c003f06bd000fc2a5c003f0a5b000fc0aa4003f03d9000fc42b4003f039f000fc0e2c0fa5001381fb8004e087e001382208004e020a001380258004e00ae001386138004e0026001f82088007e0d16001f817f8007e0d06001f81a48007e1896001f86208007e080a001f814e8007e0426001f81548007e054e001f86068007e01be001f83638007e1b5a001f81f18007e0626001f81038007e0402001f818c8007e003e004f802e8013e009e00658750801961ce6006584bc801960fae0065802f80196087a006583f9801960c92006580b9801960c96006581a2801960d460065840c80196086200658731801960d4e0065813f8019604f600658379801961cb2006580be801960d62006585c380196159200658214801960d6a006585f2801960ede006584fa8019617ea006584c78019603ba0065835d80196180206bc8027c0174009f00570027c0fdc009f01050027c004c009f0c4b0027c0a9c009f0dad0027c1aa4009f06a50027c309c009f03490027c3104009f02a90027c0a74009f0c0d0027c081c009f004b0027c0194009f0bc70027c121c009f04690027c013c08b10065802e801960096006580098019607ee006580828019600ae00658613801960692006586208019618960065820280196053a0065815480196054e006586068019607c6006581038019608820065818c80196003e006586d6801960d520065835280196087e0065817f801960d16006583418019604260065806f8019607ca006583638019608220065872e80196011a006586218019600ee00658351801960dea0065835880196170e0065860c801961592006585ff8019618e20065837c801960d6a006583178019612de006583b78019613c2006584fe801960156006584fa801960fea006584c78019616f2006583aa8019600ca00c38061803360d7600cd831280336019600cd83678033614de00cd837d8033601de00cd821e8033607a200cd83c2803360d7a00cd80ee80336019a0c1c8077c19c401df10b508094032e02c600cb833f8032e030a07f88061c07c401870b1d0061c2ae40187015d0061c071c1aa1) (ReplayFast.packedGroup 3 0x6a70007c3b3c001f06f30007c1ac4001f06b50007c1dbc001f098f0007c1b3c001f05ab0007c1e8c001f0e050007c3a34001f06bf0007c2594001f09cd0007c1be4001f06a90007c1bd4001f03f70007c007c001f09630007c00e4001f0a5b0007c0aa4001f03550007c1b0c001f07e10007c1f74001f03e30007c0f9c001f0c330007c083c001f03e10007c1714001f095f0007c003c011b00410046c2584011b004f0046c1af4011b01e30046c2984011b01c90505401060552004184fb801060ede004184c7801060d9e004180b38010613c20041865d801060d8a0041830e801061d9e00418361801060d7e004180208023607f2008d82a6802360f36008d85bc8023600ca008d842e8023600f6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2a90054c27dc015306cf0054c1b140153061d0054c1b0c015302190054c309c01530c330054c30b4015305e50054c10bc0153039d0054c1d1c01530e6d0054c0b0c015302cd0054c0234015306bd0054c0f5c0153037b03e5402361c16008d8361802360d7e008d80f1802360322008d80d882c4a001f00130007c27dc001f01730007c1a8c001f) (ReplayFast.packedGroup 0 0x153))))
def a17 : List (Nat × Nat) := [(7,0x1c20ad04f027013009104701f4080021), (9,0xe282b4122021), (15,0x1a243880e106482b414009102000bc052026), (28,0x68907082b413809804881c409204001780a404c021), (32,0x1ac43880f1056827813809804881f409e04d024810005e0290130038010006), (37,0x10007883401600ad03f81f40f207601f00f0076038), (39,0xe203fc1e20e1068033c18c08e), (43,0x4001fe0f107403401600ad), (46,0x1ac43880f804001f40e203001780a404c00e), (50,0x1d58e060f107502f015a09103200ec05e02b), (61,0x9781f40dc06b027813407602a), (70,0x7100fe07d03c81b00d0038), (84,0x1dac3880f1070833c15a09104781f40d0038), (101,0x7903881b80c205001800a404c008), (119,0x8003f41f20dc06b832418a0bc)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1bf001ec2a74007b003d042a400a60d7e002982b0800a61ca200298705800a60d82002980b0800a615aa00298495800a6005200a380d1821a2012301b30048c01d4012300390048c06fc0cf5008f865d8023e13ee008f83678023e0b56008f83628023e041a008f87458023e0c56008f830e8023e1c0e008f87678023e1ca2008f87058023e0d86008f83608023e0d7e008f821e8023e03da008f80f18023e1d2e008f835e8023e05d2008f81d78023e06f2008f870b8023e1c12008f87f48023e0872008f81678023e059a008f852d8023e0862008f80418023e0ea2008f85438023e0bfe008f82108023e085e008f86cd8023e0e8e008f84408023e084e008f82028023e037e008f80e08023e1bea00988013c0104004f00130013c27dc004f06cf0013c1b14004f03f70013c001c004f020d0013c3a2c004f0ecf0013c1b04004f076f0013c1e8c004f006b0013c009c011f043d0047c3cd4011f01e30047c296c011f06bd0047c02a4011f02e90047c0eec1c2d006b8106801ae1d9e006b8200801ae080a006b8725801ae14b6006b8054801ae0cb2006b81cb83a22004f076f0013c1e8c004f00410013c004c004f09f70013c1b3c004f06c50013c0fdc004f00070013c0834004f0e8b0013c3a34004f0ecf0013c3944004f0e0b0013c1b0c004f06c10013c1afc004f00250013c023c004f01610013c1534004f0ad50013c0fb4004f0ce50013c020c004f04210013c0b14004f02cf0013c009c00d701a30035c06f400d710750035c2eec00d706bd0035c296c00d703d7070b4009e0ac2002784388009e150a002780138114a004b05ab0012c1afc004b05610012c382c004b06c50012c1b0c004b03f70012c281c004b015f0012c01ac004b01930012c2884004b01a30012c0694004b01c90012c1fe4004b03f90012c152c004b00910012c028c004b00a70012c2a64004b00250057c114c015f08550057c30e4015f078f0224402460b560091830e8024616260091844180246085e00918210802460f6e0091816581d42011f0b2d0047c1dbc011f05ab0047c3a34011f0ecf0047c1b0c011f0df70047c2e7c011f042d0047c02a4011f09f50047c058c011f0da70047c37b4011f0f330047c336c011f0c3b0047c114c011f047f0047c023c012301c9048f4023e02c6008f835f8023e0ac2008f87058023e0d86008f83608023e205a008f86958023e011e00918048802be038600af8349802be006600af84f1802be037a07f88054c1b140153020d0054c3a2c0153062f0054c3a34015303550054c438c015302a90054c1f74015305bf0054c390401530cdf0054c30b40153081f0054c1c740153039d0054c22d401530e6d0054c0ddc015309c7072c401060026004184fb801060d9e00418362801060c3a00418003801061c0e004187678010621c200418357801061d1a00418361801060d7e004181fb801061946004187bc801060d4600418020802a60df200a98356802a60d6200a9835a802a6015200af8491802be01c200af80d4802be195e00af867f802be015e09ee8054c1ac4015306b50054c27dc015306cf0054c1afc015305610054c083401530e8d0054c1b14015304010054c101401530e4b0054c3904015309f50054c0d54015310e30054c1f74015305bf0054c31440153081f0054c258c015301670054402be041a00af8705802be0d8a00af8361802be038a00af86ce802be21e200af87f0802be13ea00af8217802be084200af815482a4a008309f70020c1b140083061d0020c381c00830f790020c1dcc008306cf0020c083400830e8b0020c3b3c00830e0b0020c1b0c008306c10020c1afc008300850020c018c008309230020c33fc008300e10020c0394008301a90020c071400830caf0020c007c008300390020c10e4008301b10020c029c008306bd0020c19ec008302e90020c0ebc008303790020c10c41019003982d5800e6041a0039830e800e61c2200398441800e6110a0039836e800e6084200398217800e6069e00398470800e610360039840a800e605960d68800fc0714003f00e5000fc16ac003f0e0b000fc1b0c003f0d9d000fc383c003f09ef000fc2214003f0075000fc16840cf5000780098001e1c0a000787468001e1d9e000784fb8001e1c16000783618001e0d7e000780038007e1ac6001f83528007e12d2001f83548007e12ce001f83568007e010a001f83588007e0d6a001f83b78007e131e001f83678007e001e001f80f78007e1246001f867f8007e01c2001f80d48007e038a001f86ce8007e195e001f85d48007e1c1e001f81aa8007e0552001f868a8007e1f6206bc8007c1dbc001f098f0007c0214001f06bf0007c018c001f04250007c1b0c001f06c10007c1aec001f0fe30007c31fc001f06bd0007c248c001f0aa10007c33fc001f01910007c0384001f01a90007c2c2413dd000780b98001e0d46000783538001e0026000787028001e1d1a000787678001e13ee000783628001e0d860007835f8001e07ee000784b28001e0de6000783548001e139a0007837c8001e0d620007837a8001e0d6a000783b78001e0f46000784c78001e003e000784b18001e00720007852d8001e06aa000781548001e000e000f835d8003e07b2000f88568003e073e000f832a8003e0fa6000f87f581f42000f00130003c3b3c000f01730003c1a8c000f06a70003c1bcc000f06b10003c1ad4000f076f0003c1e8c000f0e050003c3a34000f06bf0003c2594000f09cd0003c1be4000f06a90003c1bd4000f03f70003c007c000f09630003c00e4000f0a5b0003c0aa4000f03550003c27dc000f098f0003c1b3c000f01670003c1584000f0cbb0003c1b0c000f000f0003c0fa4000f00a90003c2584000f0e350003c1d14000f03e70003c30cc000f020f0003c0f84000f095f0003c0104000f01250003c0014000f00070057c30e4015f04470057c1124015f07550057c051c015f00370057c01cc015f01110057c245c015f09190057c2194015f0f450057c16641111) (ReplayFast.packedGroup 4 0xa990035c0fd400d706a70035c1a8c00d70f410035c43ac00d700a30035c1b1400d7020d0035c3a2c00d7062f0035c187400d70e510035c382c00d706c30035c1b0400d7006b0066c296c019b00290066c00f4019b01630066c2a5c019b0aa50066c1af4019b05a90066c10d4019b02e90066c0de4019b0b9f0066c264c019b00a90066c02bc019b042f0066c033401e303ed0078c178401e30a330078c150c01e3054b0078c2d2c01e3069f0078c308c01e3078f0078c291c01e304310078c05ec01e3080d0078c1ba401e302cf0078c0eec01e3034b0078c309c01e308e10078c303401e30fa70078c0d0c01e303070078c053c0e3900cd8106803361d1600cd81bc803360c3a00cd867280336010600cd84ff80336084200cd8167803360dba00cd839c80336101a00cd80e3803360862073a8061c0834018706c50061c17fc018702910061c239c1c8500af8106802be1d1600af81bc802be0c3a00af8543802be0f6e00af8167802be0bfe00af81fc802be101a00af84ff802be150a00af8218802be0dba00af80c281cea01530e8b0054c0de4015302cb0054c0b34015307510054c23840153080d0054c1084015306dd0054c10c40153016f0054c1cec015301c7039c4028e041a00a381548028e015200a3832c8028e072e0e88801ec004c007b0cbb001ec16ac007b0ecf001ec4384007b06af001ec382c007b06c5001ec1b0c007b03f7001ec06cc007b0075001ec0244007b0039001ec1684007b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x6b50035c1ac400d710ff0035c32ec00d703f70035c438400d706af0035c1acc00d7072d0035c1afc00d705610035c3a3400d70e050035c1bcc00d709cf0035c023c00d7) (ReplayFast.packedGroup 0 0x35c004c00d709f70035c1b3c00d705ab0035c0fac00d70ecf0035c100400d7))))
def a18 : List (Nat × Nat) := [(3,0x38415a09e04e0260122021), (7,0x6b10e2038418007c03c810405e029), (15,0x358871028208003e81e40cc06401f00c005e026), (18,0xe2030015c0ad04f027413008c04001f40f206702000c0052021), (19,0xed66b107082b413c09804881f4052021), (20,0x38808003c81d00ca0300148098042019), (28,0x1ac0d0e17c07082ec15a0a004e824410007d03d01e407803b), (30,0xd600e1056827412208003e81e40d6030017809804201f), (32,0xed60e1056827813009103e8104052021), (53,0x76b3a09ac01c20ad04f027412207d02000a4042016), (71,0x1dacdda1c407082b414009d04882040fa04001c00bc04c016), (72,0x1ac0d0e0e105d82b414009d04882000fa07903701ac07c03c01d80c005e026), (81,0xe203c41c20ad050027813a091), (84,0x6b034383fc1ec0e105f02f01760ab050027412208c04001f40e807103400f0076030), (87,0x6b034383fc1ec0ec07082f81760ad055028013a09104001c40d003b01b80c005e029), (97,0x3880f6076835c17c0ad052828013a091)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6bf0037c159400df05ab0037c01bc011f0ca30047c248c011f06f50047c06a4011f01c50047c1aa4011f07a10047c1ab4011f06b10047c1ad4011f076f0047c2784011f0e0d0047c3d0c011f09db0047c15f41c25006f8200801be084a006f8009801be1c8a006f84fb801be1d9e006f8702801be21c2006f8357801be0d66006f8396801be134a006f8362801be0c3a006f8003801be1c0e006f81fb801be0146006f8012801be004e006f84ac801be0d4e006f8106801be1d16006f8361801be0d82006f8379801be093e006f8226801be08f2006f8358801be1cd6006f8011801be0d6a006f8598801be05d2006f81d7801be06f2006f80378023e084e008f87d48023e0862008f84068023e059e008f81668023e0776008f84708023e0f760a868037c16ac00df06bf0037c159400df0cbb0037c394400df06c30037c37bc00df01c90037c247c00df09ef0037c3cfc00df01930037c01bc1549002786e18009e093a002780f681282004b03f70012c004c004b00070012c028c004b06c50012c0834004b0e8b0012c18ac004b061d0012c381c004b0ecf0012c4384004b06af0012c1acc004b072d0012c2694004b0e050012c3a34004b09f70012c1e34004b06c30012c1b04004b04010012c0fac004b00270012c263c004b0da10012c1dbc004b06b50012c1ac4004b006b0012c0094011f043d0047c07b4011f01e50047c3a5c011f0cd70047c0ba4011f03af0047c0de4011f0e170047c3fa4011f02cf0047c0b34011f03bb0047c020c011f0a870047c1eec011f05f70047c1784011f06550047c20ec011f034b0047c309c011f0f0f0047c1f7c011f0d6f0047c3cac0579006b8356801ae0df2006b887f801ae0d460ca28012c1004004b04250012c004c004b0ecf0012c4384004b06af0012c1acc004b072d0012c0fdc004b00070012c028c004b00270012c3684004b0e450012c35b4004b06c50012c0834004b0e8b0012c27dc004b06c30012c1afc004b00630012c009400d7006b0047c023c012309230048c0384012300e50048c33c401230cdb03b84023e0d7e008f80318023e1ada008f82b08023e0e5a008f84d28023e1c16008f83628023e0d82008f8047802460862009180bd802460f26009180bc8024609f2009185188024619ae009181bb8024608720091817480246075e080c8047c1afc011f00630047c32ec011f0d6d0047c1584011f072d0047c382c011f06c50047c1b0c011f008f0048c1da401230cdb0048c029c01230a3103b84023e1352008f84c78023e084a008f83968023e134a008f83618023e03a2008f80c38023e037e008f84e28023e157a008f842c8023e19ae008f820b8023e02ca008f879c8023e09d2008f84bf8023e06ae008f8210825f200d700130035c1afc00d700630035c32ec00d7098f0035c1dbc00d706b50035c1ac400d704010035c109400d70ecf0035c438400d706af0035c1acc00d7072d0035c0fdc00d700a30035c368400d70e450035c158400d7020d0035c0fd400d709a50035c1b1400d7061d0035c27dc00d70e510035c382c00d706c30035c1b0400d703eb0035c057400d701750035c00f400d710db0035c43ac00d7048b0035c008c00d7006b0047c0744011f01870047c0204011f00a10047c287c011f08590047c21cc011f00990047c335c011f042f0047c0fe4011f055d0047c10d4011f02e90047c02a40f6d006b835a801ae0d62006b8767801ae0d7e006b8361801ae1c16006b8362801ae0c3a006b8106801ae0802006b8212801ae1c8a006b865d801ae007a006b8379801ae0d4e006b81fa801ae07d6006b8875801ae02ea006b80ae801ae00c6006b8745801ae0d66006b8396801ae134a006b84fb801ae0d82006b844d801ae0ed2006b843d801ae13c6006b81ff801ae014e006b83c7801ae1386006b865a801ae19ae006b84f3801ae05d2006b81d7801ae085e00ae8020c0384008300e50020c34bc0083089b04f1400f602ea003d80ae800f600c6003d8491800f61552003d8072800f60312003d81fc800f60ed2003d842c800f607fe003d821781eda004b04010012c1094004b00130012c3b3c004b10e10012c1abc004b06b30012c1cb4004b03f70012c001c004b00a30012c009c004b0da10012c3914004b020d0012c3a34004b06bf0012c00f4004b0ba10012c3b940049003d82d5800f60026003d835f800f600c6003d865d800f6004e003d84c7800f60ede003d835a800f60d62003d8356800f60d52003d8352800f60802003d8212800f61d9e003d8870800f60d5e003d8359800f60e5a003d81fb800f6000e003d8051800f61b42003d8722800f61ada003d8705800f60d8a003d8361800f6007a0041852b801060052004183b8801060f260090801ec004c007b06bf001ec018c007b06b5001ec1ac4007b03f5001ec3b3c007b10e1001ec1abc007b06b3001ec1cb4007b03eb001ec00f4008300cd0020c1dc400830cff08754009e00260027835f8009e0ac2002781fb8009e000e002780518009e041a002781fa8009e1d9e002788708009e0d5e002783598009e0e5a002783628009e0c3a002787028009e1d1a002784fb8009e0d86002782008009e07d6002783678009e0b56002780208009e004e006b835a801ae0d62006b8379801ae21fe006b8875801ae0d4e006b84e7801ae1976006b8351801ae1e82006b86db801ae011e006b854c801ae00d600c380668030e080a00c38061803c60f7200f186bd803c60bfe00f181658020a018709f70061c1b3c018705ab0061c3944018706c30061c1afc0187042f0061c030c01e306bd0078c064401e30a7d0078c0704013100c382028030e0d8a00c3830e8030e1c0e00c381068030e1d1600c387468030e0d8600c383608030e05d200c381d78030e06f200c38061803c60e8e00f1813e803c6059600f18166803c611c200f18406803c60f7600f186ef803c60caa083a8066c16ac019b00130066c3b3c019b10e10066c1abc019b06b30066c1cb4019b00290066c00f40ee1) (ReplayFast.packedGroup 3 0x558705801560d860055835f801561b86005584918015619fe0055801e8015601ca0055866d81dc2004f06bb0013c263c004f076f0013c1ad4004f06b10013c1ab4004f06a90013c128c004f06f506514009607ee0025800980096000e00258051800961c0a00258746800961d9e002584fb8009607d6002580128009e00de002780478009e004e005587198015608960055802a811da011f044f0047c1274011f0055023d401be08a2006f8250801be00aa047c8013c1004004f04250013c004c004f0e450013c27dc004f0ecf0013c3814004f10e10013c1abc004f06b30013c1cb4004f09a50013c1b14004f061d0013c001c004f0e070013c0fdc004f00a30013c0094004f00270037c1b0c00df))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8f80b18023e0aca008f86b68023e131e008f83968023e0f26008f86f88023e0ee2008f82ae8023e0a96008f84f88023e00ea008f87988023e0162008f865b8023e12f608688037c1afc00df00630037c1cb400df09a50037c393c00df06d10037c038400df00e50037c06a400df0a6b0037c336c1f650055865d80156134a00558362801560c3a) (ReplayFast.packedGroup 0 0x23e00c6))))
def a19 : List (Nat × Nat) := [(18,0x38415a09e04c02440fa021), (19,0x7e030015009e04c01f0050021), (30,0x3001780ad04602000e206702080f807803b01b80c005e029), (32,0xed46af2aa05040e206e03500f807003001780a404c019), (42,0x1d00dda1c407e03e01e00c005682300f207102080c005e029), (53,0xcbc1c406002b813c09801700b0042010), (55,0x1abc38814107e03e010007c03880c005e029), (71,0xed46af2aa02000f2071033019007c03c01d80dc06002f014807c032016)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7183ee801c60fc2007180fe830ca00a302a90028c263c00a3076f0028c1ad400a306af0028c1acc00a304310028c2e0c00a307d10028c23ac00a304270028c16b400a3054d0028c24ac00a3042f0028c0e5c00a306dd0028c396400a3090b0028c365400a300ed036940056002600158767800561d1a00158003800561bf60015802a80056010a0015835d80056131e001583b78005621c200158357800560d660015839680056134a00158012800561fa200158154800561c72001583748005606aa0015835f8005600c60015865d800561326001584fb800561c9e00158368800560ac200158362800560d86001583608005607ee0015802880056002a0071852a801c61a6e00718611801c614be007181eb801c600ae00718215801c600660071843d801c6125a00718218801c6170600718052801c621fa00718495801c608460071873f801c600e200a1842f8028607de00268019c1ba4006700150019c0aa4006700810019c1fe4006708730019c0f8c006703f90019c152c006707e10019c1f6400670a730019c23bc00670e350019c0f9c006706dd0019c1b54006700730019c044400670033048b401ae010a006b835f801ae00c6006b865d801ae1ada006b82b0801ae0e5a006b8705801ae0d86006b867f801ae0e82006b865e801ae1706006b8072837d200ab0465002ac12fc00ab00510240400960026002584fb800961d9e00258870800960d5e00258359800960e5a002584d2800961c9e002583688009602c60025820080096084a00258722800960d76002584c7800960ede0025835a800960d62002586b680096000e002586fd800960d8a00258361800960d820025835f8009607ee0025865d8009600c60025854b8009614be0025802a8009600de002587728009613aa002585d880096091a0025801b8009600d60025801280286070200a18050802a609f600a980bd802a619f600a980c3802a6010200a98058802a6034a00a9842c802a614d600a9872b83eca014306c50050c1b04014302e90050c32ec014304010050c109401430e450050c10cc0143098f0050c1dbc014306b50050c182c014306af0050c187401430e050050c3a3401430ecf0050c39440143078d0050c1b0c014306bf0050c0d2c0143008f0050c0244014303ef0050c08cc014300a10054c1b4c0153035f0054c2b84015302070054c27e401530c2706064028600c600a180b180286131e00a1835b802860ac200a1835980286014200a9872d802a6077a00a98406802a61d6a00a98218802a6084e00a986f8802a60aba00a982a5802a6154a00a98798802a6032a00a98434802a6026a06ec8050c018c0143098f0050c1dbc014305610050c1acc014305df0050c0d740143097d0050c18d401430e950050c1814014306dd0050c0fe40143012f0050c289c1be1009181a5802460d8200918305802460d8a0091830e802461c0a009187468024613ee009183c680246057a009180138024613ca009184628024603fe0091832a802461f4e0091845b8024613f20c268047c07f4011f02190606401ae00c6006b80b1801ae0d76006b84c7801ae0ede006b8357801ae0d66006b86b6801ae084a006b8396801ae086a006b81d7801ae056e006b85f1801ae19ee006b86d8801ae004e006b83c9801ae09d6006b842c801ae167e006b8340801ae085e006b8107801ae136206e8802ac1b1400ab06c1002ac1acc00ab072d002ac269400ab06c3002ac27dc00ab0e4f002ac1b4400ab06bf002ac2a5c00ab0a5f002ac0ba400ab0063002ac32ec00ab0163002ac100400ab0425002ac391400ab0433002ac1aec00ab098f002ac1dbc00ab0d6d002ac158400ab061d002ac3a3400ab0ecf002ac1e3400ab043d002ac370c00ab048d002ac008c00ab0025002ac10d400ab03ad002ac0adc00ab0db1002ac13ac00ab0027002ac396c00ab0e7f002ac0ef400ab10fd002ac10c400ab0029002ac107400ab00550035c0d2c00d708370035c192c00d702d50035c0ffc00d709d10035c020400d701a50035c21cc00d7055d04354015600c6005580b1801560866005582b08015609f60055841d80156002a005586998015619f600558216801560ee200558040824aa0053060b0014c272c005307950014c303c005307d50014c17fc005305dd0014c089c005308ef060f4009e06ba0c808012c008c004b06c50012c1b04004b02e90012c1afc004b00630012c32ec004b01630012c1004004b04250012c3914004b05610012c182c004b06b30012c1cb4004b06b90012c3944004b0ec10012c43ec004b05df0012c0d74004b09cb0012c3204004b07cd0012c0fbc004b03e30012c080c004b02070012c1fe4004b0c1f0012c0204004b009f0012c336c004b0cfb0012c0264004b06e90012c064c004b034b0012c0dec004b068f0012c398c004b0c270012c3e440dc9002383628008e0d82002381748008e0c16002387028008e1d1a002383c68008e06b2002381198008e075e002381bc8008e13960023815e8008e03fe10fc8003c1094000f00130003c3b3c000f10e10003c1abc000f06b30003c1cb4000f09a50003c393c000f06c50003c1874000f0e050003c3a34000f09f70003c1e34000f06c30003c1b04000f06bf0003c1004000f03f70003c0fac000f00070011c0fd40047020d0011c3a2c00470e070011c18ac004700a30011c0094004706bb0011c1b4400470a4d0011c263c00470d6d0011c39140047076f0011c1ad4004706b10011c01ac004700270011c2a5c00470a5f0011c0ba4004703af0011c0de4004700550011c43ac00470bb10011c1234004700230014c10f400530e970014c385c00530fe90014c0b3c005302cd0014c0eec005300830014c2a1c005307bb0014c17dc005305e10014c19540053083b0014c0d2c00530c270014c3c3c005307df0014c35bc00530f2b015e4008e00460029835f800a600c60029865d800a60aca00298705800a60d86002980148023e1be2008f8047802460aba0a988014c16b40051) (ReplayFast.packedGroup 3 0x1586fd8005600aa00158012800561fa200158154800561c72001581fb8005606aa00158038800561c6a001581f480056131e001583b7800560dd20015835a800560d6200158356800560d52001583528005613ee00158727800560da20015804280056002a00318529800c6188e00318018802861a6e00a182158028614be00a181eb8015a006300850018c0aa4006306bf0018c018c00630cbb0018c263c0063076f0018c1584006306af0018c1acc00630ecf0018c1b14006306c30018c01ac0063043d0018c01440063087b0018c0204006307f90018c21cc006303e30018c0fe40063054b0018c1f6400630a730018c23bc006306d50018c0f9c006306dd0018c01cc006300310050c0444122d))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x338374800ce06aa0033835f800ce00c60033865d800ce13ee00338359800ce0e5a003384d2800ce1c9e00338368800ce0ac200338746800ce0d8a00338361800ce00660051865c801460302005180288028607ae0a5e8018c081c1dc500158003800560026001587678005621c200158357800560d660015839680056134a0015835d800561d1a) (ReplayFast.packedGroup 0 0x33835d800ce131e003383b7800ce0d5e))))
def a20 : List (Nat × Nat) := [(3,0x1c20ad04f0260122021), (10,0xfc07082b413c09103e0104052021), (17,0x1c408003fc1c20d70568280132091), (18,0x1f80e1056827812207c03880bc052021), (19,0x1c20d505b8280132096), (20,0x4001c20de06c02ec16e0ad050026412c091), (24,0x3841920b00568280132091), (25,0x1974c685540e203f01e20e106702b414009e04881f00d003001780a403e00e), (42,0x7e030015c09e04e01f005c021), (53,0x1da8d5e1c406002000f2068027810405e029), (56,0x3401600ad050026412208e), (71,0x1e00d0067830015c0a80500264122087), (72,0x1c407e03d81c20de06782f815a0a004c8258122086)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe390040c004c010306c30040c1b14010309f70040c38140103000b0040c3a340103078d0040c1b04010306bf0040c43e401030b370040c0284010300810052c0294015300a70054c0e8401530e9b0054c1efc015300a90066c24f4019b00b10066c17fc019b00c30066c08bc019b02330066c0ad4019b02b70066c1c64103900c383058030e004e00c383ca8030e06b20e5a8058c182c0163061d0058c1cfc016308ef0058c396c016300af0058c0d64016302330607402a61c7200a98305802a60c0200a98301802a611de00a98054802c6015e00b183ed802c6107e00b181178207a015f02030057c07f4183d00a98305802a6186600a98112802a6045e083e8053c1874014f08250053c1ec4014f06010053c0b340f6900a5873080296070600a581c280296046600288050c0e8c1a3d00818003802061c7200818009802061d1a008181fb8020600e20081871a8020620ee00818211802061d9e0081887c802061b4600818018802060d86008183628020613ee0081870280206001600818360802060c16008186fd802060c3a00818870802061c160081835f8020600e6008180018020608520081874c8020618660081864a802060442008184e580206004e008183fd802060c060ebc803ac18041d6100738369801ce0d6a007384af801ce12c2007383b7801ce13ea007384c7801ce024e00738367801ce0d7a0073854b801ce02ee0073854f812ca000700130001c3b3c00070da30001c001c00070e390001c109400070e8d0001c27dc000706bf0001c1004000703eb0001c000c00e700550039c374400e704bb0039c130400e704b70039c31e400e70e450039c04ac00e701e70039c05dc00e701dd05934015621c200558357801560d660055839680156134a00558705801561c36005587b9801560d460055837c801560d5a00558358801560d6a005584af8015612c2005583b78015613ea0055809280156131e005584588015602ee06bc8001c0fdc000700070001c01c4000703e90001c004c00070ecf0001c368c00070e390001c1afc000705610001c4384000706af0001c1acc0007072d0001c2694000706b90001c27dc000706c30001c018c00070003002ac021400ab0f73002ac1d0400ab00e1002ac039400ab091d002ac21ec00ab054d06804000e07ee000380038000e00e2000381f48000e0026000387678000e1b460003871c8000e1bf6000382128000e13ee000383628000e0d860003835f8000e004a000380018015609ee0055827c80156152e04fc8012c1224004b048b0012c2a5c091d000380098000e13ee000383628000e0d860003835f8000e002a00038001800960ede002584fa80096131e0025854b81b3a000701810001c004c000706bf0001c018c000705610001c3b3c000710e10001c1abc000706b30001c1cb4000709f70001c382c000706c50001c1b0c000703f70001c1ad4000706b10001c2754000700370001c0094000706cf0001c064400070a970001c296c00070ccb0001c000c00ab0051002ac1a5c00ab0771002ac01d400ab0d07002ac02c410b9005180c0801460d8a0051836180146039e00518040801460cf200518053832ca0067087b0019c02040ff10025835f8009600c600258359800960e5a00258767800960d8600258200800961b420025886d800961c8a002580b28009619f60025800180096010207f8800ac004c002b06bf000ac018c002b0ecf000ac4384002b06af000ac1acc002b072d000ac2694002b09f7000ac1b0c002b0401000ac0fdc002b06bd000ac1434002b0cd7000ac11c4002b098f000ac436c002b0e45000ac058c002b017b000ac33ec002b0037000ac1dbc002b0003000ac02040ff1000b81aa8002e0552000b81ec8002e215a000b81cf8002e0062000b832a8002e0fa6000b87f581f42000b00130002c001c000b0dfb0002c3b3c000b10e10002c1abc000b06b30002c1cb4000b09a50002c393c000b0e8d0002c27dc000b06c50002c1b0c000b06c10002c1afc000b03f70002c1aec000b06d10002c263c000b076f0002c1ad4000b06b10002c0154000b0cbb0002c0094000b0fd10002c0d54000b02a90002c38e4000b06e90002c01c4000b03e90002c38d4000b00150002c2754000b06f30002c2ec4000b048d0002c00dc000b06a70002c00c4000b04eb0002c059c000b00330002c0144000b00a10002c297c000b00230002c0014001704310005c2e0c001710fd0005c1f44001708eb0005c16b40017054d0005c108c00170e7f0005c10bc001706dd0005c009c001700ed0005c0fbc00170909042f4001602ce000583b7800160dd2000581548001606aa0005835f8001600c60005865d800160ac200058359800160d8a00058361800160006000580528001610ea000581fc800160ab6000582ae800160a96000580028002e14e6000b85d98002e1636000b836e8002e0daa000b80758002e028a000b809a8002e0222000b80398002e00160cbe8052c1b14014b06c10052c0ba4014b076f0052c1ba4014b0cbb0052c1acc014b05190052c1874014b00810052c027c014b01230052c32cc014b0d1b0052c0ffc014b06eb0052c23a4014b08df0052c1b74014b0e690052c3f14014b01250052c108c014b03750052c047c014b010d03704028602ce00a1837480286055200a18031802860ac200a180c880286030200a180a980286000600a180028028610ea00a180e780286010200a1833c80286014e0cb28002c1ba4000b03f90002c152c000b0a730002c2ecc000b06dd0002c1b54000b01250002c0444000b00730002c002c000b0915008f4000e07c6000380028000e000600a183ec802860eaa00a181f380286041e00a18039802860dba00a1842e80286022209168028c059c00a300630028c1aec00a305610028c1cb400a309a50028c10f400a303d70028c297c00a301910028c060400a301530028c31f400a30bab0028c073c00a301d90028c077c00a3055d0028c16bc00a305ad0028c1fdc00a308750028c041c1f7d) (ReplayFast.packedGroup 4 0xe8d0022c0f4c008b0b370022c3b3c008b0da30022c0dcc008b043d0022c00c4008b06bf0022c1584008b060b0022c1094008b10e10022c1abc008b06b30022c1cb4008b06b90022c1874008b0e0b0022c1004008b03eb0022c1fec008b0c0f0022c180c008b05dd0022c1074008b03890022c3894008b0e3b0022c307c008b00710022c01cc008b042f0022c0e84008b0e9b0022c171c008b05c90022c0fa4008b07bf0022c10a4008b081d0022c000c008b04350022c02a4008b00630022c0114010b0085004cc1d04013300e1004cc039401330a83004cc21ec0133054d06804011600260045835f8011600c6004581fb80116000e004580388011607d200458767801161b460045871c801160ac2004586fd80116084a004584fb801161ca200458362801160d860045820080116004a00458022802660132009f804f80336034e00cd800a8033609ee00cd827c803361c8a00d6800ac054c002900a9802a802a61ba200a9825d802a6096e00a980b3802a61c8a0be88052c38e4014b06c30052c1b14014b09f70052c3814014b000b0052c3a34014b03d30052c2cdc014b00310052c1b04014b060b0052c17fc014b06010052c179c014b07bf0052c0294015307fb0054c1e54015300c30054c02bc015303590054c0e24015302510054c01c4015305d3071b402960d8200a5835f80296045e00a5811980296056a00a5815b80296186600a5838c80296103a0e988040c0fdc010300070040c00c40103))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x6c50022c0fdc008b06c10022c1e34008b00070022c0204008b00a50022c02c4008b03b90022c23bc008b00af0022c38e4008b06c30022c27dc008b0e050022c002c008b) (ReplayFast.packedGroup 0 0x22c004c008b))))
def a21 : List (Nat × Nat) := [(1,0x1fc0f007083401980b0056827812206602f0124052021), (2,0x7e038415a09e04881f0052021), (5,0x3f41f00f107082ec15a0a8050026412203b), (10,0x1fc0f006802c015a09c04881800be04f024810007c02f014808403e00e), (18,0x7f03e01e00c005d827808003b01b80bc05201e), (25,0x6e03400f806002f014809801c008), (34,0xfd07082c015a09e04b0244052021), (40,0x38812903f81d80bc04f01f00bc04c01f), (42,0x3880fe07c03c019c0cc06002b809204101f00b8052021), (57,0x32e83f81f00f006703301900c005d82b809003e01e00ec06e029), (58,0x2000fd07302ec15a0a5), (64,0x10007e83841600ad04f0244052021), (80,0x4001fa0e106682c015a091), (82,0x38810107e83841600ad0528280132091), (83,0x8003f41d80dc05d82c015a03b), (84,0xe203f81f00f006703301800ae04001d80d806002c012407c02e01600a4042010), (87,0x4c8244114089), (97,0x3841b40b7050026412c094)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x9830e800261c1600098361800260d8200098712800261c7600098039800261d36000980758002608520009803180026006e000983a080026014a000980708002601ca0009800480336125600cd867e821ea006f0063001bc1584006f0025001bc00dc019b10dd0066c0594019b012f0066c289c019b0b41051b400de00c600378284800de08d60037852d800de0a1a003780c8800de19ee0037801b80336154e0770804cc011401330213004cc001c01330013004cc0fdc013300990066c033401db07df0076c0e24181d00cd81fb80336002600cd836080336000e00cd802280336013200cd8013803361b6200cd87678033607a600cd86d180336087a00cd810980336080a00cd8361803360d8a00cd84fb803361c0a00cd80058033621c200cd8357803360d6600cd839680336134a00cd8746803361c1600cd835f8033607d600cd81f180336044e00cd80578033604f600cd8066803b6083a00ed81ac803b61cb600ed8128803b6103200ed8191803b600e600ed8075803b600c600ed8052803b6004a00ed8076803c60a1200f18286803c609ee00f180c883f3a01db00630076c158401db10dd0076c059401db012f0076c289c01db07f90076c2d0401db0185039d403ae0d7e00eb802a803ae1ba200eb825d803ae096a00eb8260803ae096e00eb80b3803ae032200eb83fb803ae025e00eb80bb803ae035608568066c1b14019b027b0066c0f4c019b0da30066c10f4019b06c10066c182c019b10e10066c1abc019b06b30066c1cb4019b061d0066c382c019b078d0066c1b0c019b06bf0066c0fdc019b09790066c1e54019b05ff0066c0fb4019b07b70066c33a4019b042f0066c0e64019b0e9b0066c01cc019b04290066c027c019b071f0066c1f9c019b08190066c0ec4019b03f30066c0b14019b02bd0066c0fec019b00b10066c0154019b0dd10066c12ec019b04b50066c1304019b04b70066c059c019b01910066c2f8c0e9900b184d2802c61ca200b18705802c60d8a00b18361802c60d8200b1835f802c6014a00b18058803360a1200cd852d803360a1a00cd856a80336154e07708058c4374016301650058c04bc016306770058c06140ff100a5835f802960ac200a58361802960e8200a5869a80296177200a580b28334a013f0251004fc19341031009981e980266042600998360802660c16009986fd802660d8a0099830e802660f1a0099835f802660466009981598026601020099804280266044e0099812080266015e009984bc8026604f6009983f3802660c9e0099832880b52010b07df0042c0e240f9900818360802060d7e0081815980206046600818117802060c1600818362802060c3a008183c6802060bfe00818301802060bbe008182ee802061c060081872d80206183e008181dc8020604f602d48022c001c008b00130022c3a34008b06c50022c1b04008b03f70022c38e4008b00810022c0294008b08ef0022c02bc008b00450042c08bc010b0c330042c207c0fb5) (ReplayFast.packedGroup 4 0x9986fd8026621c200998357802660d6600998396802660c3a00998705802660d820099835f8026607d6009980318026607c60099810380266044e0099811180266015e0099883b802660fca0099813d80266013e009981b5802661cc2009981b6802661ce20099831f802660c8200998039802660186009982ff8026607da00998301802660f6e0099842080266085e009981d0802661d360099838f802660f7e009982148026610320099840e8026607e6009981fd8026601620099802a802661ba20099825d8026609820099825b8026602ce009980c88026617c608a48031c1b0400c7060b0031c1f3400c70081060740026008a0009810980026080a000981fb80026002600098361800260d8a000984fb800261c0a0009800380026001600098360800260c16000986fd800260c3a00098746800261d9e000983c68002607d60009821e8002606e6000981e9800260132000981f48002604460009803180026019a0009871d80026052200098070800260c0a0009800480396010200e5820e8303a01c306c10070c182c01c30dfb0070c0d7c01c30db10070c02040f9900cd8305803360c3a00cd81dc80336059a00cd81df803360f6e00cd82ff80336107e00cd83e680336046600cd81ae8396a00c7060b0031c187400c706010031c180c00c703c50031c20fc00c707b70031c08bc00c7027b040f400261b460009835f800260ac200098870800260d5e00098359800260e5a000984d2800260d8a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x28b0058c1efc016300cd0058c1fec016302230058403360d8200cd835f80336045e00cd815a80336056e00cd838c82072016302270058c02bc0163009f083b4026607ee00998009802660d86009983628026613ee0099870280266000e00998005802661d1a009980048026621f20099859b802661d9e009986d180266008a0099810980266080a) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x10f90058c2cdc016302130058c1b040163060b0058c0d74016303590058c0d7c01630e610058c396c016303b90058c24f4016307b10058c180c016306730058c3a6c0163) (ReplayFast.packedGroup 0 0x163000b0058c3a340163))))))
def a22 : List (Nat × Nat) := [(4,0x10107e838419c0ad04f0244052021), (27,0xdda0fe07c03c019c0cc06002ec16e0ae0540278138080033012408003e01e00ec06e03001780a404200e), (34,0x7e83841600ad04f0244052021), (49,0x1c407e836015a0a004f0270132088), (64,0xe203f415a09e04e026412e095), (66,0x2020e105c02801320940488238118088), (76,0x1fa0e106c033815a09e0488200052021), (79,0x37c1b60bb055023811808b), (82,0x73f0e203e01e00c0040012408203e01800bc052008), (88,0x7102000fd07c03841b20ce05d82c415a0a8050026412203b), (102,0x1c407703a01ce0d60670320132097), (112,0x3880fd070832415a0a004f0264122088), (117,0x1c407f03e01e00ce066030015c08002c012407c03001700a4042010)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<2197 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<2197 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<2197 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<2197 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<2197 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<2197 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<2197 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<2197 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<2197 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<2197 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<2197 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<2197 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<2197 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<2197 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<2197 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<2197 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<2197 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<2197 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<2197 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<2197 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<2197 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<2197 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<2197 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<2197 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<2197 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<2197 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<2197 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<2197 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<2197 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<2197 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<2197 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<2197 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<2197 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<2197 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<2197 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<2197 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<2197 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<2197 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<2197 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<2197 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<2197 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<2197 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<2197 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<2197 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<2197 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<2197 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<2197 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<2197 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<2197 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<2197 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<2197 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<2197 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<2197 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<2197 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<2197 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<2197 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<2197 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<2197 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<2197 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<2197 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<2197 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<2197 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<2197 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<2197 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<2197 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<2197 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<2197 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<2197 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<2197 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<2197 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<2197 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<2197 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<2197 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<2197 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<2197 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<2197 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<2197 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<2197 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<2197 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<2197 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<2197 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<2197 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<2197 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<2197 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<2197 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<2197 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<2197 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<2197 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<2197 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<2197 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<2197 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<2197 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<2197 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<2197 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<2197 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<2197 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<2197 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<2197 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<2197 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<2197 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<2197 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<2197 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<2197 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<2197 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<2197 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<2197 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<2197 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<2197 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<2197 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<2197 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<2197 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<2197 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<2197 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<2197 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<2197 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<2197 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<2197 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<2197 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<2197 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<2197 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<2197 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<2197 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<2197 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<2197 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<2197 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<2197 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<2197 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<2197 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<2197 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<2197 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<2197 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<2197 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<2197 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<2197 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<2197 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<2197 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<2197 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<2197 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<2197 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<2197 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<2197 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<2197 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 64, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<2197 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg143 : ∀ i : Fin 64, outRef (9152+i.val)%2≠0 → outRef (9152+i.val)/2<2197 ∧ newAt (outRef (9152+i.val)/2)=(9152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg144 : ∀ i : Fin 64, outRef (9216+i.val)%2≠0 → outRef (9216+i.val)/2<2197 ∧ newAt (outRef (9216+i.val)/2)=(9216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg145 : ∀ i : Fin 64, outRef (9280+i.val)%2≠0 → outRef (9280+i.val)/2<2197 ∧ newAt (outRef (9280+i.val)/2)=(9280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg146 : ∀ i : Fin 64, outRef (9344+i.val)%2≠0 → outRef (9344+i.val)/2<2197 ∧ newAt (outRef (9344+i.val)/2)=(9344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg147 : ∀ i : Fin 64, outRef (9408+i.val)%2≠0 → outRef (9408+i.val)/2<2197 ∧ newAt (outRef (9408+i.val)/2)=(9408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg148 : ∀ i : Fin 64, outRef (9472+i.val)%2≠0 → outRef (9472+i.val)/2<2197 ∧ newAt (outRef (9472+i.val)/2)=(9472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg149 : ∀ i : Fin 64, outRef (9536+i.val)%2≠0 → outRef (9536+i.val)/2<2197 ∧ newAt (outRef (9536+i.val)/2)=(9536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg150 : ∀ i : Fin 64, outRef (9600+i.val)%2≠0 → outRef (9600+i.val)/2<2197 ∧ newAt (outRef (9600+i.val)/2)=(9600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg151 : ∀ i : Fin 64, outRef (9664+i.val)%2≠0 → outRef (9664+i.val)/2<2197 ∧ newAt (outRef (9664+i.val)/2)=(9664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg152 : ∀ i : Fin 64, outRef (9728+i.val)%2≠0 → outRef (9728+i.val)/2<2197 ∧ newAt (outRef (9728+i.val)/2)=(9728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg153 : ∀ i : Fin 64, outRef (9792+i.val)%2≠0 → outRef (9792+i.val)/2<2197 ∧ newAt (outRef (9792+i.val)/2)=(9792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg154 : ∀ i : Fin 64, outRef (9856+i.val)%2≠0 → outRef (9856+i.val)/2<2197 ∧ newAt (outRef (9856+i.val)/2)=(9856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg155 : ∀ i : Fin 64, outRef (9920+i.val)%2≠0 → outRef (9920+i.val)/2<2197 ∧ newAt (outRef (9920+i.val)/2)=(9920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg156 : ∀ i : Fin 64, outRef (9984+i.val)%2≠0 → outRef (9984+i.val)/2<2197 ∧ newAt (outRef (9984+i.val)/2)=(9984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg157 : ∀ i : Fin 64, outRef (10048+i.val)%2≠0 → outRef (10048+i.val)/2<2197 ∧ newAt (outRef (10048+i.val)/2)=(10048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg158 : ∀ i : Fin 64, outRef (10112+i.val)%2≠0 → outRef (10112+i.val)/2<2197 ∧ newAt (outRef (10112+i.val)/2)=(10112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg159 : ∀ i : Fin 64, outRef (10176+i.val)%2≠0 → outRef (10176+i.val)/2<2197 ∧ newAt (outRef (10176+i.val)/2)=(10176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg160 : ∀ i : Fin 64, outRef (10240+i.val)%2≠0 → outRef (10240+i.val)/2<2197 ∧ newAt (outRef (10240+i.val)/2)=(10240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg161 : ∀ i : Fin 64, outRef (10304+i.val)%2≠0 → outRef (10304+i.val)/2<2197 ∧ newAt (outRef (10304+i.val)/2)=(10304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg162 : ∀ i : Fin 64, outRef (10368+i.val)%2≠0 → outRef (10368+i.val)/2<2197 ∧ newAt (outRef (10368+i.val)/2)=(10368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg163 : ∀ i : Fin 64, outRef (10432+i.val)%2≠0 → outRef (10432+i.val)/2<2197 ∧ newAt (outRef (10432+i.val)/2)=(10432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg164 : ∀ i : Fin 64, outRef (10496+i.val)%2≠0 → outRef (10496+i.val)/2<2197 ∧ newAt (outRef (10496+i.val)/2)=(10496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg165 : ∀ i : Fin 64, outRef (10560+i.val)%2≠0 → outRef (10560+i.val)/2<2197 ∧ newAt (outRef (10560+i.val)/2)=(10560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg166 : ∀ i : Fin 64, outRef (10624+i.val)%2≠0 → outRef (10624+i.val)/2<2197 ∧ newAt (outRef (10624+i.val)/2)=(10624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg167 : ∀ i : Fin 64, outRef (10688+i.val)%2≠0 → outRef (10688+i.val)/2<2197 ∧ newAt (outRef (10688+i.val)/2)=(10688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg168 : ∀ i : Fin 64, outRef (10752+i.val)%2≠0 → outRef (10752+i.val)/2<2197 ∧ newAt (outRef (10752+i.val)/2)=(10752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg169 : ∀ i : Fin 64, outRef (10816+i.val)%2≠0 → outRef (10816+i.val)/2<2197 ∧ newAt (outRef (10816+i.val)/2)=(10816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg170 : ∀ i : Fin 61, outRef (10880+i.val)%2≠0 → outRef (10880+i.val)/2<2197 ∧ newAt (outRef (10880+i.val)/2)=(10880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<10941) : outRef i%2≠0 → outRef i/2<2197 ∧ newAt (outRef i/2)=i := by
  by_cases he0_85 : i<5440
  · by_cases he0_42 : i<2688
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
      · by_cases he21_31 : i<1984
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
              · by_cases he29_30 : i<1920
                · have h := routePg29 ⟨i-1856,by omega⟩
                  rw [show 1856+(i-1856)=i by omega] at h
                  exact h
                · have h := routePg30 ⟨i-1920,by omega⟩
                  rw [show 1920+(i-1920)=i by omega] at h
                  exact h
        · by_cases he31_36 : i<2304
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
          · by_cases he36_39 : i<2496
            · by_cases he36_37 : i<2368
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
            · by_cases he39_40 : i<2560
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
    · by_cases he42_63 : i<4032
      · by_cases he42_52 : i<3328
        · by_cases he42_47 : i<3008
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
        · by_cases he52_57 : i<3648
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
          · by_cases he57_60 : i<3840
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
      · by_cases he63_74 : i<4736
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
          · by_cases he68_71 : i<4544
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
        · by_cases he74_79 : i<5056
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
              · by_cases he77_78 : i<4992
                · have h := routePg77 ⟨i-4928,by omega⟩
                  rw [show 4928+(i-4928)=i by omega] at h
                  exact h
                · have h := routePg78 ⟨i-4992,by omega⟩
                  rw [show 4992+(i-4992)=i by omega] at h
                  exact h
          · by_cases he79_82 : i<5248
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
            · by_cases he82_83 : i<5312
              · have h := routePg82 ⟨i-5248,by omega⟩
                rw [show 5248+(i-5248)=i by omega] at h
                exact h
              · by_cases he83_84 : i<5376
                · have h := routePg83 ⟨i-5312,by omega⟩
                  rw [show 5312+(i-5312)=i by omega] at h
                  exact h
                · have h := routePg84 ⟨i-5376,by omega⟩
                  rw [show 5376+(i-5376)=i by omega] at h
                  exact h
  · by_cases he85_128 : i<8192
    · by_cases he85_106 : i<6784
      · by_cases he85_95 : i<6080
        · by_cases he85_90 : i<5760
          · by_cases he85_87 : i<5568
            · by_cases he85_86 : i<5504
              · have h := routePg85 ⟨i-5440,by omega⟩
                rw [show 5440+(i-5440)=i by omega] at h
                exact h
              · have h := routePg86 ⟨i-5504,by omega⟩
                rw [show 5504+(i-5504)=i by omega] at h
                exact h
            · by_cases he87_88 : i<5632
              · have h := routePg87 ⟨i-5568,by omega⟩
                rw [show 5568+(i-5568)=i by omega] at h
                exact h
              · by_cases he88_89 : i<5696
                · have h := routePg88 ⟨i-5632,by omega⟩
                  rw [show 5632+(i-5632)=i by omega] at h
                  exact h
                · have h := routePg89 ⟨i-5696,by omega⟩
                  rw [show 5696+(i-5696)=i by omega] at h
                  exact h
          · by_cases he90_92 : i<5888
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
        · by_cases he95_100 : i<6400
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
          · by_cases he100_103 : i<6592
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
      · by_cases he106_117 : i<7488
        · by_cases he106_111 : i<7104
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
          · by_cases he111_114 : i<7296
            · by_cases he111_112 : i<7168
              · have h := routePg111 ⟨i-7104,by omega⟩
                rw [show 7104+(i-7104)=i by omega] at h
                exact h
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
              · by_cases he115_116 : i<7424
                · have h := routePg115 ⟨i-7360,by omega⟩
                  rw [show 7360+(i-7360)=i by omega] at h
                  exact h
                · have h := routePg116 ⟨i-7424,by omega⟩
                  rw [show 7424+(i-7424)=i by omega] at h
                  exact h
        · by_cases he117_122 : i<7808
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
          · by_cases he122_125 : i<8000
            · by_cases he122_123 : i<7872
              · have h := routePg122 ⟨i-7808,by omega⟩
                rw [show 7808+(i-7808)=i by omega] at h
                exact h
              · by_cases he123_124 : i<7936
                · have h := routePg123 ⟨i-7872,by omega⟩
                  rw [show 7872+(i-7872)=i by omega] at h
                  exact h
                · have h := routePg124 ⟨i-7936,by omega⟩
                  rw [show 7936+(i-7936)=i by omega] at h
                  exact h
            · by_cases he125_126 : i<8064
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
    · by_cases he128_149 : i<9536
      · by_cases he128_138 : i<8832
        · by_cases he128_133 : i<8512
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
              · by_cases he136_137 : i<8768
                · have h := routePg136 ⟨i-8704,by omega⟩
                  rw [show 8704+(i-8704)=i by omega] at h
                  exact h
                · have h := routePg137 ⟨i-8768,by omega⟩
                  rw [show 8768+(i-8768)=i by omega] at h
                  exact h
        · by_cases he138_143 : i<9152
          · by_cases he138_140 : i<8960
            · by_cases he138_139 : i<8896
              · have h := routePg138 ⟨i-8832,by omega⟩
                rw [show 8832+(i-8832)=i by omega] at h
                exact h
              · have h := routePg139 ⟨i-8896,by omega⟩
                rw [show 8896+(i-8896)=i by omega] at h
                exact h
            · by_cases he140_141 : i<9024
              · have h := routePg140 ⟨i-8960,by omega⟩
                rw [show 8960+(i-8960)=i by omega] at h
                exact h
              · by_cases he141_142 : i<9088
                · have h := routePg141 ⟨i-9024,by omega⟩
                  rw [show 9024+(i-9024)=i by omega] at h
                  exact h
                · have h := routePg142 ⟨i-9088,by omega⟩
                  rw [show 9088+(i-9088)=i by omega] at h
                  exact h
          · by_cases he143_146 : i<9344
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
      · by_cases he149_160 : i<10240
        · by_cases he149_154 : i<9856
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
          · by_cases he154_157 : i<10048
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
        · by_cases he160_165 : i<10560
          · by_cases he160_162 : i<10368
            · by_cases he160_161 : i<10304
              · have h := routePg160 ⟨i-10240,by omega⟩
                rw [show 10240+(i-10240)=i by omega] at h
                exact h
              · have h := routePg161 ⟨i-10304,by omega⟩
                rw [show 10304+(i-10304)=i by omega] at h
                exact h
            · by_cases he162_163 : i<10432
              · have h := routePg162 ⟨i-10368,by omega⟩
                rw [show 10368+(i-10368)=i by omega] at h
                exact h
              · by_cases he163_164 : i<10496
                · have h := routePg163 ⟨i-10432,by omega⟩
                  rw [show 10432+(i-10432)=i by omega] at h
                  exact h
                · have h := routePg164 ⟨i-10496,by omega⟩
                  rw [show 10496+(i-10496)=i by omega] at h
                  exact h
          · by_cases he165_168 : i<10752
            · by_cases he165_166 : i<10624
              · have h := routePg165 ⟨i-10560,by omega⟩
                rw [show 10560+(i-10560)=i by omega] at h
                exact h
              · by_cases he166_167 : i<10688
                · have h := routePg166 ⟨i-10624,by omega⟩
                  rw [show 10624+(i-10624)=i by omega] at h
                  exact h
                · have h := routePg167 ⟨i-10688,by omega⟩
                  rw [show 10688+(i-10688)=i by omega] at h
                  exact h
            · by_cases he168_169 : i<10816
              · have h := routePg168 ⟨i-10752,by omega⟩
                rw [show 10752+(i-10752)=i by omega] at h
                exact h
              · by_cases he169_170 : i<10880
                · have h := routePg169 ⟨i-10816,by omega⟩
                  rw [show 10816+(i-10816)=i by omega] at h
                  exact h
                · have h := routePg170 ⟨i-10880,by omega⟩
                  rw [show 10880+(i-10880)=i by omega] at h
                  exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<10941 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<10941 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<10941 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<10941 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<10941 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<10941 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<10941 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<10941 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<10941 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<10941 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<10941 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<10941 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<10941 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<10941 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<10941 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<10941 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<10941 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<10941 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<10941 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<10941 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<10941 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<10941 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<10941 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<10941 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<10941 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<10941 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<10941 → wantedMask (newAt (1664+i.val))=get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val)<10941 → wantedMask (newAt (1728+i.val))=get4 s23 (1728+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val)<10941 → wantedMask (newAt (1792+i.val))=get4 s23 (1792+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val)<10941 → wantedMask (newAt (1856+i.val))=get4 s23 (1856+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 64, newAt (1920+i.val)<10941 → wantedMask (newAt (1920+i.val))=get4 s23 (1920+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg31 : ∀ i : Fin 64, newAt (1984+i.val)<10941 → wantedMask (newAt (1984+i.val))=get4 s23 (1984+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg32 : ∀ i : Fin 64, newAt (2048+i.val)<10941 → wantedMask (newAt (2048+i.val))=get4 s23 (2048+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg33 : ∀ i : Fin 64, newAt (2112+i.val)<10941 → wantedMask (newAt (2112+i.val))=get4 s23 (2112+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg34 : ∀ i : Fin 21, newAt (2176+i.val)<10941 → wantedMask (newAt (2176+i.val))=get4 s23 (2176+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<2197) : newAt i<10941 → wantedMask (newAt i)=get4 s23 i := by
  by_cases he0_17 : i<1088
  · by_cases he0_8 : i<512
    · by_cases he0_4 : i<256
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
          · have h := newPg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
      · by_cases he4_6 : i<384
        · by_cases he4_5 : i<320
          · have h := newPg4 ⟨i-256,by omega⟩
            rw [show 256+(i-256)=i by omega] at h
            exact h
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
    · by_cases he8_12 : i<768
      · by_cases he8_10 : i<640
        · by_cases he8_9 : i<576
          · have h := newPg8 ⟨i-512,by omega⟩
            rw [show 512+(i-512)=i by omega] at h
            exact h
          · have h := newPg9 ⟨i-576,by omega⟩
            rw [show 576+(i-576)=i by omega] at h
            exact h
        · by_cases he10_11 : i<704
          · have h := newPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
          · have h := newPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
      · by_cases he12_14 : i<896
        · by_cases he12_13 : i<832
          · have h := newPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
          · have h := newPg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
        · by_cases he14_15 : i<960
          · have h := newPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
          · by_cases he15_16 : i<1024
            · have h := newPg15 ⟨i-960,by omega⟩
              rw [show 960+(i-960)=i by omega] at h
              exact h
            · have h := newPg16 ⟨i-1024,by omega⟩
              rw [show 1024+(i-1024)=i by omega] at h
              exact h
  · by_cases he17_26 : i<1664
    · by_cases he17_21 : i<1344
      · by_cases he17_19 : i<1216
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
          · have h := newPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
      · by_cases he21_23 : i<1472
        · by_cases he21_22 : i<1408
          · have h := newPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
          · have h := newPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
        · by_cases he23_24 : i<1536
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
    · by_cases he26_30 : i<1920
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
      · by_cases he30_32 : i<2048
        · by_cases he30_31 : i<1984
          · have h := newPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
          · have h := newPg31 ⟨i-1984,by omega⟩
            rw [show 1984+(i-1984)=i by omega] at h
            exact h
        · by_cases he32_33 : i<2112
          · have h := newPg32 ⟨i-2048,by omega⟩
            rw [show 2048+(i-2048)=i by omega] at h
            exact h
          · by_cases he33_34 : i<2176
            · have h := newPg33 ⟨i-2112,by omega⟩
              rw [show 2112+(i-2112)=i by omega] at h
              exact h
            · have h := newPg34 ⟨i-2176,by omega⟩
              rw [show 2176+(i-2176)=i by omega] at h
              exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
