import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
  let v : Nat := (if page < 15 then (if page < 7 then (if page < 3 then (if page < 1 then 0x105c41661158440b7584005c984d611e8eda39e8dda34e8c6a2d68a8a26288651b546f3a20e6b5568e795988e8154b28b4477cc6d482a8b3a21106228e48741fcc81ca30e8b2a20c567a2042d641f907da24a880318c34fa1f82cd2878a1d153c54515101c307043220c803fe0afc116 else (if page < 2 then 0xa47691655fda3a6c0a919a3e28e1a32a8baa22d9eb67b19ee4e8d3a54e9d9b44e899ad6bfd3a466bdb164b0d2d264852c6647db1446e91cb6bee8f7a3a28e0a3268b9a26e88a690ce9b3abceb23a6999d695d9186859a54644cc062ff9a123001a3222e88aa22a48aea3d857515d19a0 else 0x7f31fcf94be5367d1e53394c65307876499786e491786648e786235988ee2658cca22186fa2fe8c1e3037cba2ff87e9e0087c5dfe87b60447f25d327c0ddd55f857ea5fae920a472912a3ee8e4a2f688e69dda7869ea91fa46e8fa69916785a19a5a5a2da5da47a91aa3e68bba231a48)) else (if page < 5 then (if page < 4 then 0x8fd67c98e4e39c8e8e3929eca3a08e462dd9e162d88b6a7fb9de27a0656595465459d07f51fd27d467929e3a7437aea740788e7629d6e75a61898619cf981f609181d609d81e60963d6968a3d296aa3d498725a08f565a9986e2ea589563558a56985a756955a7e1db543e4e5930a494 else 0x6cbdb216c65b0f6c0dac269f5a696979a4d68eda1f67c99225d916e657a949c4eb92d448451cf426903c3adcc7529049be15e041b0b8c1779c96834a0da838a1b26fca08685ba08a86e9abe6bba0626ae9aea6bda0668599902642992a8029906649a00664da00e84f9ef251390fa3f6) else (if page < 6 then 0x36e8db136a4da43444d10343cd0433f8cf933cccee33b0ceb3378cda3360cd4334ccc5330ccc23304caf329cca13208c8031fcc7a2c48b102c20b022bd4af12b08ac02afcab62accaac29fca7529d0a5d2968a4f2938a4d2930a4824e0932246d7c99cd58346f05bb06e59b926dd5b70 else 0xc5c31406d014504a6963a581b3d6ce5a8f6a3593463c98a562918a36271886620d60d57ed5fa53714d352ed32c4c813114c3d30e4c313094c213064bc52ef4b91260495524e487912b448d0df43710b73efce1f3878e1d3844e0c380cdfd37ecde83778ddc376cdd03738dcd3704dbe))) else (if page < 11 then (if page < 9 then (if page < 8 then 0x9191d5675521bb754e1b97c6df057c09e1e7809de97751d7d7555d3574cdd2a746da1c6b91b6c6d89210483db174839b156c4d0974259b004255afd6148c736960c716959a5328fca3e68cda31613984c5b552b659115e12fad1a254949bd40ed6e426dd03557a503452c54ae52b0fa1 else 0xa526948a515ba800e221a8079eef7dfcc3355849dc91ee77786a01143cdd44c5c554519fc67f0a1a653c950253f94fa4a2928684d8c62315881a2059d4a751871e7509fadd118e0e36a9b5e3829a1e37495ba6868ade5068ada61693fe615869e1c991ca6d999e2673981a1c29801d7b) else (if page < 10 then 0x347cb22921201c7dfa2934e615573e28a0066a16c85c652806c152cba550ea12fe5dc77b680133e6cf9100555194ce927544e163a6acd9fd65f0d1e2c85adb6941a0f6d55b1201818ad6e11b8f9c0196c9a1163d984d51f6eedbaba58a95fa566952a546950a53a94fa53694ca52e94a else 0x8669f688eb61e69f560559c05f6d9c0a6d2815dda2798e52981adfb299c66688be26f1a08e6d19b566d368fe427791a42599a5bc381826f29bd9ffa910e4b09e75f967e49e5aa06a652765da7667c4090a57557a2ddd570565e4074e5e6075a85f8d7b0cc359d3991c1dc574f6b26956)) else (if page < 13 then (if page < 12 then 0x94381ca43e22e19a74fada091e6e808a6cd53681a2335664b99dddb07359ed671f27e567566b42ca070d57456af57089673cbe5277fc91124c58af369bd6c213e40053cd0f323f9028a0a1d5d65c4171212804bc13c145351544ef14282300dd825b25402550871d8795c26b295ea1b4 else 0x9945d88763c7ed6b0d9f8681265c0dd44136659992690a6451358c0481604bd5c502a09999d9d6bbda014ba9adc49d91394ced8ae65f590749dd13a65f9a5258f151b4cf18af67f8a6b43298e71bb8e4c8de8c1f67dda005b10c4314255b09e89f69766652d60a56b841556835a11513) else (if page < 14 then 0x578199375a42784e79a6b9a89b516b2248aa55cfdd25296796be16b95af5a0879a197748adab121b8ea7680dad037e1f7096910a48f9189462550a5669c86d2521ffe6bdc86b8cdc90b2ec0baf3f7a95b75d00930e45ac7253c7a966b002a02444363f7012e2525b65a57869b5c0d945 else 0x5280ed55969418506cf0f3c3519666dd19742701613aa4ea55c217216b3d39666993ac6b3542311bd4570ff03d27bf87fc4aa46c6469c23831951da15287b91fed6ca514967359d096512d15b675a229e8f7e63a5438ea36d20a892a28c8e29b62546d044aa481565f2de849e59ba6e7)))) else (if page < 22 then (if page < 18 then (if page < 16 then 0x2720f2e40c63eb67fe6ff5b250e6332a063291ca655ce973734698fd3234b232c74e2e34808db3e78f9f366dbcf513db677ece36e8be5a2a247868b3a596b012315c422e67f59da9a2427a5aed22e086c05e96275d15d9b38d17465d0e45856ac43368892122fb9ae805f27f39964076 else (if page < 17 then 0x7e1db2a54197d8733a7f258d809b38a0a6e2c4d32e4c79c316f45c3223fdc346f1e1e56c817d5819582a7f3a481128941c58c66f350aa7e694aa6aa4720a076a012c98bc1550552e00656ccfc05bac20f1e15d7f3f8db53553cf3605cdac46e867b4991c85796c1ff65f5c3192368eba else 0x3ce14a22d896bb65bc7fe2e8c80013b0f1510b49511a581d3551c6bf8ab26304d866273938e0f5f30c0a46ca2e31d9cff17e31cbb22323a7386d66a1ffdf827cf4c031b2619b5f757dc4b318236a51b8c6cea1dd88c1b3b57e0e203449a936a5e39945940833d791802ed0870890967d)) else (if page < 20 then (if page < 19 then 0x9b5094b1d6475673fd5e65ad41d61b708512ec44395ba119c42a64c892ed04988f855373be685507dbf2322280560398224b6d5e528eda28540670755e1b526d426c11de022f73e44f497e90d73c2599079ca5185b74bd96bd695572ea36d4c11af04811f0c34888c011512d903440e1 else 0x8690ffc8fb65fc0545ad26b4dcc373ba86d4285e8690367a3931a6e364f59389b8a2319b80e336555c1d7391cfc73c21de9f21cd88ef5ac68e75f86009e2dc00b65c17066485801dd049f0e4908c25b5e9f123f994667d19fda80696ea3f29f8283a31266433b4a2f11b494b3a585d78) else (if page < 21 then 0x5a9db668d993d07b896d95748c8931e56556cb96e713b5b5458e1219587162f8d3d22742c54c5531d0b257302ad04b47ac0b2162b65a9df57629c9e68b199e05e55449a41b466a49812603c7aa02555125cf16dc52199377460ea48174fd56c1a9431a08b69a50922a40c002e3a1dec7 else 0xfe58311e6d4153c2d5e739a42e49e115d76d31b4758fc08651e63585fc5a8c8e923a51524470345daaf734d402325988062d104f681c4df100193f01ed7336e7d6e114499671c40fb634708c41e3dc303af8a6264955e456b9bb83979d8d7668de349cd7222e6e6c3734a3806895851))) else (if page < 26 then (if page < 24 then (if page < 23 then 0x6d353b38bb546e73f4ed141acf2450c12bb4f252ae51193f1511e6e19850f0a2f70b932e54e396a216e966c954051152913b8974d2f2561d5d263d0762d7202b816d4732915f14a85143ad44ac31bc05b3d9d616701232c5581d768fa17d35ff93be5442199075086f529e55451523f7 else 0x4bd4854622008e624988922c089c624662f50d8855624263d4f10f46a519b4f5a648734d15d645a913e0817163e96a009260448b49556268216d689727229721d8e2d8af58e59d1db4e969808154b90a80f95cd91f8089441a469386d436c6069a265f417da55f9ca33ce53dc6d9133d) else (if page < 25 then 0x1be045511a52f621784853c5c530114c52f128d3e11140a59113c4270ac442e88a00c21d944564f18832225cf2d88f11811bd40b5361544b1d5268f147c487023d44989c93e451b17cf22b1600228c8ab64f8773657c7661d912d54b5d61951f089b23412d8218087e5c084db1548871 else 0x7835b722a20dd793b0fa85cd956793a11aa60713ee63ae3c55d2233f5ce60249aadd598b648a2520948451fd413a491814520581560b11a84ef00c41e1076c72d164e3485d8412254c0598c85c58e40b45678a63117447712287441e3078e1f3223d11f047220a843d5f2a39e3c70486)) else (if page < 28 then (if page < 27 then 0x561dc9588d94f63c0ced82f8658522051a9401c9d24e159698a694005a94a0a599c884708e22632296ae8b5161f69f22505c624eb93f9d8c3c887c12f68e761d6d3829dea48039fe621205e48239f959b75cd3d64f2ce92542d3b9220d59f39dd3c256813c54f05cab733d38f46d23bf else 0x4ff5477289902310d00b3110141712040df940944466e92dd54ad44e3b082344e852b93945c8f5cfd6d38df8ba5555581b4a983891a507c051582354f7d3eb247d16845812ad4f953e64f8d3c070453ea5c8d8005fd19c7896dc125f6e3db616e00d51ea22b5250a7b323ca5611a0701) else (if page < 29 then 0x1b697f04ffc89f894635e8d7623f1db86f9120d9b88d4d7f6347443a11a9e3167204845d0174a20ad7311d8c84e2040775213d0c42a2e36f86717301d2067f3b0c84d60ac48834923122266375218a5ac1fc23739b157298cf22495b7c3ce53085134fe08593cd482e01ba2985934f07 else 0x296442b085d5fd488666ed7ff8ce08851dc876d115c887928234423213fb21fd5201bfc8a01dad55b5cbd664222562e5c9972510ec6fa58508961e354b53bfc2471d447ef093c8a175de36823514391fd6244235e2a098653c8233c76072cc7761bf48d1227877e6aba26e8a0ded3)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 15 then (if page < 7 then (if page < 3 then (if page < 1 then 0xa3b68eda3b44734a0c834a3b68ed632046e02d68eda3b68eda3b53a002ca8ed57a28ed56658c929613f8991cea138f86694e7a5264f9a8ed5d71680214a8ed218484aa3b56824e4a5ce000263400044c48b853a7212c85a3ad00a263d8862209085e4e308665d90867213088920dc84e else (if page < 2 then 0x794d8d4a3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b53a5a3b4e8870de8eda3b68eda3b53a4a3b58ce53228eda3b68eda3b68eda3b68ed96c68ed5b7a8eda3b68ed9a1a8eda3b68eda3b6332a3b68ed535a8eda3b68eda3b68eda3b68eda3b535e98493bf else 0xa3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68ed244a8eda3b68eda3b63031c928eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b4843a3b68ed3a08e01a3b5995a3b68eda3b68eda3b68eda3b54b8)) else (if page < 5 then (if page < 4 then 0xa3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68ed else 0xa3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68ed) else (if page < 6 then 0xa3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68ed else 0xa3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68ed))) else (if page < 11 then (if page < 9 then (if page < 8 then 0xa3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68ed else 0xa3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68ed) else (if page < 10 then 0xa3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68ed else 0xa3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68ed)) else (if page < 13 then (if page < 12 then 0xa3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68ed else 0xa3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b5c3ba3b68eda3b68eda3b68eda3b68eda3b68eda3b68ed) else (if page < 14 then 0xa3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68ed else 0xa3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68ed)))) else (if page < 22 then (if page < 18 then (if page < 16 then 0xa3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68ed else (if page < 17 then 0xa3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68ed else 0xa3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68ed)) else (if page < 20 then (if page < 19 then 0xa3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68ed else 0xa3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68ed) else (if page < 21 then 0xa3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68ed else 0xa3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68ed))) else (if page < 26 then (if page < 24 then (if page < 23 then 0xa3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68ed else 0xa3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68ed) else (if page < 25 then 0xa3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68ed else 0xa3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68ed)) else (if page < 28 then (if page < 27 then 0xa3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68ed else 0xa3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68ed) else (if page < 29 then 0xa3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68ed else 0x28eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68eda3b68ed)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 15 then (if page < 7 then (if page < 3 then (if page < 1 then (0x36813408a00dba04d02280376814409a045ba0510268116c812408a009d20590248117140ca045002e281940aa045c502a813408b4109dd0426f41097d0425b41094d0423f4108ed0423341088c0810407a031c102080fc063fc08203f00fc101f80bc03ffc08203f01bc101f80dc03ffc08203f01dc101f80ec03f0407e03b01bcec23f3a05d01e807c03c01d80c80557607b01d806eec0f603b015cdc23f37088cd816c07601f00e006e0320135b81dc06e017e20410188046080c40520118203101680465e12997847e5e111de02f015803e52111d20290128027380bc052027dc05e029013c7c2331f088db01d807c037d807c03600b8c8446c806402a009ae01f00c805f700f806402f3c05e011007cf00f804401f7807c02200f9e011007801fe011007801e7804401e00bf804401e00b9a02d0088036900c804401348044012005,0xa2209f409c60998096a093c090e08df08b00881086b0855083f0829081307fd07e707d107bb078c075d072f070106d306a506770649061b060505a105720543052d051704b304840456042803fa03e403ce03b8038a03740346031802eb02d502bf02910264024e022001f201c501970169013c010e00e200b40088005a002d0000) else (if page < 2 then (0x5dc2d3770acff03c81dc06ffc0f207702bff03c81dc0cf710b0dc428371097dc42537108fdc4223c40da069028f103781a40a3c40de06d028ff037819c05ffc0de06b017ff03881bc05ffc0e206f027f1037819c05fc40de067027ff03881bc0cfc40de06b017f103781ac09ffc0e206f035f1036813405bf40e206d016fd03881b409bc40da065016f103681ac09bf40e206d035f10348124053e40e2069014f903881a40cf610a0d8426f61097d842536108fd8423361088e102f81740b3fc0be04f00fff02f816c03ffc0c205f00fe102f813c03ffc0c205f027ff030817c0b7f40c205d026fd03081740abf40c205d02de102e816c09be40c205900ce102c8154033e40c205902ae102c815c033e40c205902bf10308144023c40a204d008e10288134023c40a204f008d3c2839e06f027803f3c0be04f007e781bc0be04f,0xa0309ed09d709a9097b094d09370921090b08f508df08c9089b086d083f081107e307b507870759072b06fd06cf06a106730645061705e905bb058d055f0531050304d504bf04a90493047d04670451043b040d03df03b103830355032702f902cb029d026f0241021301e501b70189015b012d00ff00d100a3008d005e002f0000) else (0x5882b414a08db105682ac11b620af05682afac1760af055f582b415608beb05d82b4157d60af05682aeec15e0ad055f382dc14e087e705b82bc14f6e0af053821f9c16e0a9053db82a414e087e705782a414f5e0a9053821f841820a104ef0828413a099e1050827c133c20a104f82768413e09d04cee828413a095a104f8274137b60bb04f826f6c17609d04ddd827413608bbb04f8274137ae0b704f825edc13e097043eb82dc132097b704c825c10f6e09f04c825f3c15e09f047e682b413a08dcd04e823410b5a09d046822ea4132089043c081c40c20418103c81c40830207d0388106fe171bf8586fe14fbf8506fe12fbf847efe111fe077037817ff81ec0de05ffe07b03b817efa171be8586fa141fa0750368177f81ec0b603bfe07b03580eff81ec0d605bfe07d03d80eff81f40f605bbc85c6f2161bc8506f211fbc8447c81dc0d2059,0xa3f0a1009e109b209830954092508f608c708980869083a080b07dc07ad077e074f072006f106c2069306640635060605d705a80579054a051b04ec04bd048e045f0430040103d203a3037403450316030002ea02d402be02a80292027c024e022001f201dc01c601b001820154012600f800ca009c00860070005a0044002e0000))) else (if page < 5 then (if page < 4 then (0x3841be0cf04fff83841be0cffd06e833413bfa0dd06a8277f41c20dd04ef0837419a09dfd070837419bfa0dd06d8277741b60cd04efc83841b2099f90708364193f20d906a8267841b20d704cfc83841b20d7e1068833c193c20d10678337b81bc0d0067832811c04eee06f034019e0c6047013bb81bc0cf065031811c04edf067832c09fda0cd06282374419a0c5046ed833c19608beb06d833c197b60cf066832fa41b20c9062e8832418a089d9068832418bae0cf063821f9c1ae0cf063f3833c1920c7d7067832418faa0cd0628117541920c5022ea83341920c5808304142041808304162041c105882840830106082fc083820bf05081070417e0b9020ff82fc15e09fff05f82dc15f7e0b7057827ffc17e0bb057df82ec15e09fff05f82ec16f7e0bb05b82bf0417e0af04fe082fc1760afc105f82ec16ff40be05e02ec1640aa04d5f02f01760b20550268075f40be05e02ec1640aa01d7d02f81780bb0590268075f60bb04d80efec1760ab01ddd82ac13603bfb05e82ec077ec0be05c02dc1640a604b7b02f81700b7059029806d820b105782a6c415e0ad054df82bc1560a7,0xd220cf30cc40c950c660c370c080bd90baa0b7b0b4c0b1d0aee0abf0a900a610a3209dc09860930090108d208a308740845081607e707b80789075a072b06fc06cd069e066f0640061005e005b105810552052304f404c5049604670438040903da03ab037c034d02f702a1024b01f501c601970168013900e3008d005e002f0000) else (0xef037f681b7ac0d7d2069e7033f081877c0bfba05ddb02dec81675c0afaa055d1028e68136fc07f7a03db901cd880c6bc05f5a02dab015d480a69c04f4a0259f00fcd806e5c02f2a0158f007c68036240130a0058083f41c20c18083f41f20e18083fc1f20e18083fc1fa0e18083fc1fa0f9ff07d83dc17f0107e83d41bbfa0fb07a83b6020fd07d8376020ff07e83effc1f60db05dff83ec1d60bbff07d83ac1b7fa0fb06d82eff41f60eb05dff83f41f60bbff07e83ec1b7fe0fd07d83afdc1ce0d705bff83dc1ae0b7ff07b839c16ffe0f7073835fe41ee0d705bfc83dc1ce0b7f907b839c1affe0f907b82dffc1f20f706bff83e41ee0e7fd07683ac19bf20e906482a7841ba0d9050ff837c19e09f,0x8880873085e08490834081f080a07f507e007cb07b607a1078c07770762074d07380723070e06f906e406cf06ba06a50690067b06660651063c0627061205fd05e805b805880558052804f804c90499046a043a040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000)) else (if page < 6 then (0x5702b013c02e016007bc015009e03800a003d5c0a804f00b805001ef004f01c004601efe07802700fc07000e7e03c013807c0380073e01e009c03c01c0039e00e004e01c00c001cf006702700e004e00e78033013807002600733819809c0270130039e00c804e01c009001cce064027009c04800e66032013804c0240073f817409c03f00e8039e00ba04e01c007401cc805d027009003a00e7f02d813807e01b0073c016c09c03800d8039e00ae04e01c005c01cce057027009c02e00e6602b813804c01700732015c09c02400b80395c0ac04e00b805801cce054027009c02800e5702a013802e0140073c013c09c03800780399c09e04e013803c01ccc04f027009801e00e57027813802e00f0073f81e009803f01c0031f00f004c01e00e0018f007002600e006000c7803381300700270063c01900980380120031980c804c0130090018f005702600e002e00c6702b813004e01700633015c09802600b8031e00ac04c01c0058018ce056026009c02c00c5702b013002e01600633813c09802700780315c09e04c00b803c018ac04f026005801e00c78027013007000e00633813809802700700316c09c04c00d8038018ae04e026005c01c00c56027013002c00e0062a013809801400700313c09c04c0078038018f005d01c0074013f005701c005c013f004f01c003c013cf062830409e045020f14189c5022404103fa07dfb03dfc81e7dc0efea075,0x106f10260fdd0f940f580f0f0ec60e7d0e340deb0da20d590d100cc70c7e0c350bec0ba30b5a0b110ac80a7f0a3609ed09a4095b091208c90880083707ee07a5075c071306ca0681063805ef05a6055d051404cb0482043903f003a7035e031502cc0283023a01f101a8016c013000f400ab0095007f00690054003f002a00150000) else (0xac01a00bd80340177004801e2805400b1401a005ed4757e8072dfe07e03c00fc07c0387f03e01e007e03c01c3f81e00e003f01c00c1f00f007001e00e0060fe07803380fc0700277803801980700300133f81e00c803f01c0091f80f006401f00e0048f807803200f00700247803801900700300123f81980c803f0130091f00cc06401e0098048fe07802e80fc07001d7f032017407e02400ebc01900ba0380120075e00e005b01c00c0036cc06402d809804801b7802e816c07001d00dbf81e00ae03f01c005de00e005701c00c002efe06602b80fc04c0177c033015c07802600bbc01980ae038013005d9c0cc057013809802ef806402b80f004801778032015c07002400bb381900ae027012005de00ba05701c007402ecc05d02b809803a0177802d815c07001b00bbc01c00ac0380180059e00cc05601c009802cf006402b00e00480166702b815804e01700b3e01e00a803c01c0051e00e005401c00c0028f005702a00e002e0146602b815004c01700a3c01580a803800b0051e00ba03800e8047fc0f004f01f80e001efc07802780f807000f7c03c013c078038007bc01c009e038018003de00ce04f01c009c01ece066027809c04c00f78032013c070024007b3819009e027012003de00ba04f01c007401ef005b02780e003600f6602d813c04c01b007b2016c09e02400d803de00ae04f01c005c01ecc057027809802e00f6402b813c048017007bc015809e03800b003d900ac04f012005801e,0x110410e410c510a610851064104c10340feb0fa20f590f100ec70e7e0e350dec0da30d5a0d110cc80c7f0c360bed0ba40b5b0b120ac90a800a3709ee09a5095c091308ca0881083807ef07a6075d071406cb0682063905f005a7055e051504d90490044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000)))) else (if page < 11 then (if page < 9 then (if page < 8 then (0xad05482975412a0859d04a8217541320959904a821674132095cb047822eac11a08b9b046822f1c14e087a704b821e9c11e08797044821f1414a085c504a82171411a085a504682162c10b0e085f207502af903a8197e81e40ebec0e7ec0d602bde06b015fb03781af681ac057ec0da06bde06d035f7033809f7819c04fdc0de067d2067013f7034819f4819408bec0b601bf605f02ddd02d806fd81740b77c0ba05bbe05700bd902b805fb81640af7c0b2057ea055022dd02a8117e810407b0407a02d8203d01df902080e6080e4033040720298203901bf500af5012f501efa015f404bd4073c8097a80cfd019f6037019ce023,0x7a407820760073e071c06fa06d806b6069406720650062e060c05ea05c805a605840562054d0538051704f604d504c104a0047f045e043d041c03fb03da03b90398037703560335031402f302d202b10290026f024e022d020c01eb01ca01a90188016701460125010400e300cf00bb00a700940081006d005a0046003300130000) else (0x5fa2e9df82e8da62bff6907f03f00fc07caa80860420018009b80c104e8268133dc0bb05802bc14c08eea067033019608adc05c827413408c9d01e807c03c01d80a8035820b702080de3c05e02d80f807602000f805bd41d00b0054829b8a0cd064fa03041760b705202530402200f0048016c008003081780b80500105c00fa07503881b80ba0500185f810007f03d01d80bc03eb802000e206c0340140061fa0f506afc83d41abfa0f907af5832c157f60eb055f783ac157da0eb055f7839c14fd20e7053f5839fec1b609bdb065826f7c1ae097d906b825fd41aa0c5dd06a8317641aa095d906a83176c1abc80d4066032018a084fd05e8276f415a09dfd06082f70417a09dfd05e82eef417609dbd05d82b70417a0bbf905c8267e41720a9c105c8267e41720b7b905b82a7041720b7f405e02e01640a404a7a8257d414bea0bdf505cde82e7d416766095bb05b82cea414a085,0xaab0a930a7b0a630a2409e509a90960092408e80891086207fe07c2079f0756071a06c3065f060805b1058f056d054b0529050704e504c304a1047f046a04480426040403e203c0039e037c035a034502fc02da02b80296027402520230020e01ec01ca01a8018601640142012000d700c200ad00980083006e0059004400220000)) else (if page < 10 then (0x5a604e0072d30260031dc0e8073835c19e0b70537702f815e0aa053023b701780a004e8268119fa0d505e02e01640a404cf5638181c40de064017df810007f03d01c40ce03e01bfe03901bc0d4066032013805c0229b01bc0ce03e01c00dc064016eac70303881bc0c804fbe02000fa07a03881940797e04001fc0e606e01f4b00e206501d80bc05bd58e060e403c81c40d4069eac70307201c40da066016eec357eec361817c09e01fbc01f40f207102480679819c0c8063821b6817409e04d822b901a80cc06401100480140060025bc0e406a03301900452703901a80cc06401142404401200500180098d8bf20b601b6362fc82b805d7e8ba20ac0165fa2e882a0051978c6a0ba01d70237683800c1b68d5e0d606a01580a9ac0d0e0ce0275a82bf82700396a0afe09800c72c38183900c9bb0d860da02d6da35883500a9d58e820f003875639683a80d55501140840050013441974190048ed20fc07c01f00f1dac1f0078e28338181c5060013b880bae200eb880b6e200dbb583f80fddac1f807ced0741e7c717e046dbd60689d5c687d1065fd0c65dd0c65fcbc637cb8635c6c5fbc685f9,0xd3f0d1a0cf50c9f0c560c0d0bb70b6b0b070a980a3409e80991094708fd08a4084b083307f407aa076e073206c30679062f05e505b30581054f051d04eb04b9046d043b040903d703a503730341030f02dd029e026c022d020801e501c201ac01960180016a01450120010800f000d800c000a80090007800600048003000180000) else (0x3701780a004e8268129b80bc04e826812808cfe06002fc1740b604f7b03781b00d7063025a000e106f03701b00d0e006002841380980484041f80f80780380181b80bc050027412808c8083f81f00f00700302000fd07a03b01b80bce0060028413c09804857027812008f045021ba01700a90530290111f40ee07603ac1940aaf006002c41580a80487603701a00cd0650232000f907b03d01d00b8f907b03d01d00d805c7d03781b80db065026bfc1f40f6077037817d0007f83e81ec0ee06f7e83e81e80ec06e02f2000fd07d03d01d80bc8003f41f40f406e02f2f008003c81d80d00588003841b80d806802836017009904b0250111c20de06e03601a00a08003e41e80e806c02e3201300900448218109c00c005082781380908003fc1ec0ee06f02fa000ff07d03d81bc0bede05f028013e0960477402e01600a90530293e01e00e90720320151f80f007683a81c80ccec05e02c015a0a40467602f015a0aa05202336018209d04c8222000fd07d03b01b90007c83a01aa0c505c714192085d620d503f81840bfc507803801aa090028d5400f804401e004e80703bc02000f2074038819c06ffc0f206102800dc03e019bc02000f2071033816006fc505b80dff41c20de06e03401820a0e806ed03881bc0c802fe202cf8a0bb01dfa837014009d0467141b80c905e02b013a09a04802341153a05d01e807c03b015006a000e106f03541a00c5e2819409b4003c81c408203b00f80478804101ff4037681a80cc064e046b1,0x114210f910b01067101e0fd40f8b0f410ef80eae0e640e1b0dd20d890d400cf70cae0c640c1b0bd20b890b3f0af60aac0a620a1809ce0985093c08f208a90860081607cc0783073a06f106a8065f061605da059d0553053004f104a70468045003f903a4034d032a02d402880272024f02130195013e00f400d1007a005700180000))) else (if page < 13 then (if page < 12 then (0x8003e41e80d806482a65006801800a401e007cc06402d81500360146a83141780a004e826a000fd07d035418a0bb9601b0078030016808f880ff07d03e41dc0dee706482dc1520a40447702f815e0aa054823bfc1fa0f4070836c1797603c01dc0cc05601b4980cc036017009c00daa0b604e00d8039fe0fd07c83a016f0007e83e81d80b9b604f026012e086e405602a014a084da04f027013608ad404e026012a084fc07c03d41c80d4e2033c09f0007f83f41e80dc05dc780bc03e01b808003e01a00cc780fe04f01f008003e01a008de010007903b01c40ca038be02000fa07a02a81140797804001e40e805f02b80e23006102b80dc04001900a58010006102e015c0a0020ff07603ac19e0ca05d82abfc19e0be04f826812c08eb401e00d206603201200516e03801bc0d406602700bab007802c81580a804800c5f810007f03d01d80dc05ebe02000fa07a03a01700792e03700f806002f013003a10048014006001200600258010006102f01600a0020b002000c205c02c01400412803400e006002901300925006801c00c00520240044a00700300148098048008bc02000f207603a01a00717e04001fc0ec06e02f00fafc08003f81e80dc05e01f4780bc03e010007c02c00e8f017807c02000f806801d2e03700c005e02a013003ae008003881b80d00500185c010007103701b00a00309700f806002f015009801d2e03700f806002f015003a20050018008002200e0044400a0030010004401c00c8c016007002000c80500111802c00e004001900b005230038010006402c0140044400a00300100044018008c505e02c015a0aa042c001fa0f407582ec15b0007e83d01d80dc05dc001fa0f406e033415be80dc06c0354188094,0x13dc1392134812ff12b6126c122211d8118f114610fd10b31069102d0ff10fb40f780f3c0f000ec40e880e650e1b0db70d530cfc0ca50c4e0bf70ba00b4a0af40a9d0a4609ef0998094108ea0893083c07e5078e073706e00689063205db0584052d04d6047f042803d1037a032302cc0275021e01c70170012700dd009300490000) else (0x7c83d81d00d506282e3b018a0bc05682a810bf20dc06c035418808594019409203801800a4023da8d5e07203501980c9ac40b405602a6b103f81840be054f907b03a01aa0c905c4001840bc05c02800c00400110070032f808003e81d009a04501e0037811abc0fe05f02a013f811abc0c205f02a013f811abc0f206102d0167fc1fa0f906c02de3c06102d80f807602000f803b811abc0f205a02c8066000e106f03601a00c004f02601211e03f818407c02000f806801d7e04001fc0e605e01f4a00e206501c00c0052008fd07c83d81c20d805c6ae0e282175707140cbac41ae05a02a63605b02b806c02ee280e40325d305600b2e982a00517ec15c02ecbe0c8024689067013b4483300997e015802cbf00a80146ae067013b6d83680b597017403ac680b601b63405700bb430320091ac41ac0d402b0152bf827013001c00c5fa05602a0058028d0e0ce0660138099c409404600b00410148064023c40bf047810007f02b808003f0007e83d01b60bb04ec780c205701f00dc04001f00d70235781680ac054e046af06b81680a97c04001f40f407902e00f38a13a03d00f807803b01b806a5c07f03580f806002f015003af008003c81d80aa04501c4001fa0e106f036019e0cde105e027413409404671419a085cb05702b0157c40608106f808003e81b00c205501e4b809e03e01800bc054026be02000fa07903601ac0777c04001f40e807103580efd81ce0be05b82c8152036,0x10bb107210290fe00f890f3d0f0b0ecc0e830e060da20d560d0a0cbe0c820c1e0bd20b610afd0ab30a5c0a1309ee09c9099709580933090e08e908c4089f087a08550830080b07e607c1079c07770752072d06ee06af0670063105cd0569051f04bb047c043d03e60382031e02c702700227020401d501b2015b010400ad00560000)) else (if page < 14 then (0xf005b02600e004101ceb1030817c0a804ff405e02e01640ad04c82163006102a80e004001900474037681fc0de064017f5638187102fc08003f81c40c805efd07a03ac1b80cd05deb107801c35881a80cc064c705702a014fd5cd63ac4047ac4027d58e0617c04001f40e206602e00efab1c0c0fa071036819af808003e81e80c205501e76a3a01abc2f808003e81c40d406602e00f3811a1c19c07f02f8153e41920b705782a4148088ee07383781ae0d0067832809d8d01820b101700b35883800c17004001fc0e206c02780c0023c08d5e07f02f815003fc08d5e07f030817c0a9d58e0607f03881bc0c9c507802780e004c024007b6c19a0bb04e8250119f20e7067832416e0afc6c5d107602ec05c02c0147d03781b80db06502ec13fac0cba1c50260123570714098048c680ec05d80b8058028ed46af03881bc0c804fb802000fa0710370134060011aa8013de05d82dc13e09a04c823bb51abc0fa071036819ae008003f81c40d604d01800478419e0bb057827c13b1802c00e0040019009d8010007f030815c0a002000cd8010007d03081540a002000cf40376808f9f1bb6ec15a0a004f827410b55009e0110078012aa04400a004f02280c004001100676a35781a80cc0648003081780b005001c008003201600a58010007d030816009a020008f4037681fc0de064027da011007803801b005001800955005e01100780122004f02480c0040019008803bb51abc0471002800c00400110070017811abc027c08d5e073ed47038f017809e03e010007c02c011bf02000fe07302780fbb81bc0d0067832810e04e,0x1268121f11e0118a113310e71074102b10060fd40fa50f8d0f750f5d0eea0e9e0e470dba0d6e0d180cb50c760c510bed0ba10b550b090ab20a690a2009c709710932090008b40868080407ec0796074a06e6069d065305ef058b0566054e050504c6045304140397033302e70285024601e201bd01660141011c010400a000560000) else (0x9b02d80de06701f00e006e032bf82000e206e030817809a0450180083a01c08d5e17e04001fc0dc06402f015007c03bb802000e206502801140617004001c40dc06502280c2c008003081780aa04501058010006102a814008a020ed46af0b802000fa0710370140060029e7c71503f81bc09fd58e0617004001f40e206e02800c00538d016c0ae054009e5004501c00c0052026002eec03f817c0a801fdd806102f815003fd00d5e17e04001fc0fa06e03201780a803ec6c0b605701fc08203fed46af03f81c40de064d5e0fe03881bc0c802fd5e0fe03881bc0c804fe7c71503f81bc05fd58e060e607201980c9d58e0617004001f40e206e02801240614104001c40dc04902280c004001100775638185c01c807d03c81c40dc0500185c025008003881b00ca038014804401b0007103701b00a003c01800b404800cdc06602f01580a004a024011a08bed46af0b802000fe07102680a4023d58e061c40a082000fa06601800b6f016009e04901f00dc03e019008e001e40e206e028010407c03c014de02c00f804001f00c805801c008d621c40bf02000fe05400f806e5c07103380f806e03001780aaaa044009e045018008002200f9401c409203801480900237004001c40ca04d0148046f807f03e81d00e206b01e5c00fa07103701a00a0030be02000fa06c030816c0777c04001f40e806102d80ee3005802b80dc04001900a4780bc04101b807c03200ebc01f40f207102c0124071e80bc05902a4132085e203e41920ad0548267e41ae0cf06482dc13ff20f407383601920b7f906b82ec16e09f01b70235781840be05400ff3f07f03c00fc070aaa09e04c007803174813c09800f0062e9027813801e00e5d204e0260038018e106d82ec13a099e7e0fc07801f00e16c05e02c00f806e026010007c03200e8003f81c40d605e02800f806002bbf02000fe07603701ac07c03bbf82000f207603080dc03e0198f017807602000f805801d7c04001fc0fa07402680effc1f20f6077038419e0be,0x16f816941616157c152514ce1477142013a0136112e112a2124b120c11cd114010f410a8105c10100fd10f850f050e870e070d890d0c0c9c0c290bb60b470ad70a680a02099e093808e1088a083307dc0785072e06d70680062905e00596054d050404bb046f043003f103b20373033402f802b9023c01cc0168010400ad00560000))))) else (if page < 22 then (if page < 18 then (if page < 16 then (0x8c01600aa038010006402d6004001840bc0550280082e008003881940a0030012f1017e09fd620f803081680b2054e203fc17fd58e0617c04001f40f407403881980798d8ba20ee06782f815409f01700a31a037819e0be04f825805c01ce283541820ac050027412174816e09c04b8078038018ba00dc0608230038018c680b604f010407f8d015c09e02080feaa83f813807e00e55507803300e004caaa09e04e0078039740130018aaa0fe04c01f803174013c01eba009c00e7f03f01f20c0008dd02d3808ae916a4045748b4e09e011007aec13e09b0430212e008003881b80ca0500186b1039fe83b01b60d006783341190007e83d019a0ad04efe83e81bc0db0678334135bb038a05a02b4780bc03e010007c0270006102f012407001900a0047811abc0be054027807ef808003e81940b804501e47807c02000f804c01d7804001f40f206802b80e35707140a204f008eae0e2835758197438a0cc0646ae0e281566c0b603b00f806e02600b6b032e87140cbac0cba1c5028813c023d58e0617007202000f20710370134060011d6065d0e28017e817c0bb0550268075be0b6057010407fac0cba1c5042eb12e803fc1be0d400f6362fc82d815c04101fdd02d815c04101fe6832c18a0bc05802b41497e0bc02000fe07903a019c0bc03e01c4400e205001480800320110076b032e87140ab9701740ae05600afc81d00d006102f0140082019d601c5042819757071400bac0cba1c506ac001f20f4073831c171bb0aa811e02f015007c037010007c01c004,0x11b01159110210ab1088103c10190f990f260ec00e690e100dc40d850d460d070cc80c890c640c250c000bdb0b9f0b7a0b550b160ada0a830a6b0a1509cb0975094308f90896084a07f307a90752071306ee06af068a0633060105b5052804f604ad0471043f03f303a7036b031502970233020101c20160012e010900d7008d0000) else (if page < 17 then (0x6a83141780a004e823358197438a0fe06701c40dff20e806c035c17c0b704b00daf007f03e81e40c2057020f101dc0b0057827c109da8aaa1c506af7031417c0bb05802bc15a03af005702400e001f0078012aa83f013c07c00f5d00608284038018ba455507802600e0018c6c55507802b80e002eae04f01fc0c205f02a00babc13e08f04277039817c0b605782a813e08604267827c11e084afc5550096782bc11e0848a0430213fc1ce0de06c035c18c096d620f9074839c0fa06dd6214103e81e40d806802a0106000f907b03d01c20de06c034018009e04865f0608107bc15c0ac05582378a0f605f02e016e0b20534780c205e02080f803e01600775638185c010007d038819009e0490187e836c17c0bb059027c075fe0fa07c83b81bc0beb802000e206b0278134061b0838a0d4fa07703b01d60cf06682abfc1f20f6077038419e0bbe806ed03881a80d2029e204d80d206701f00e002dabc1c006a03301900c1da8d5e07203881b40cc02de203e815e0ad04d5f80fe07a03c81840bc03e01bdf810007f03d01e409e03e01bef02dc14009f04d023af008003c81d80ca04501c4e817407a01f00f0076023bf01fc0f407903b01b808203ed003801800a40480200088038018008d6065d2aa071422004f01800a4040011c505c02c01520a6042c001c40dc06802800e006002901300938183c00e10007f03d01e40e805e02c00f806fac42c00f804001840bc05a02800838a04d002f0303901a80cc064e7e10107083040fc07c8003f41f40eb0708336000ff07d03b81bc0b7ed60fe07e03000dc05e02080f806e030008f1017e0afe2037813e09a04b023b0017e06102a8106740ba01f00f0076032006802ff81f20f506000468208003081540a003c01c00c8048020,0x143f13f6139d133a12e312991267120411ae116f113010e41098104210130fa30f740f4f0f200efe0ea80e5c0df60d6b0d460d0a0cb30c4f0bcf0b790b300ad90ab40a5e0a0809bc0965091908c00883081f07bb0772071b06c4066005e40564051b049e0479040903960373033402e8029e025401c701a4015a011e00ba007e0000) else (0xe046af0b002000f607703081780a0020bc04d816c08003e81e40ce03e01b80ca6c11805b01d80b003e01b808003e019d621c50be01fc0fa07103501980ac03cee07383781ae0d0067833018c04e8003c81d00e206e02c0140052011dd816004001840bc050026808003355023e06e01f00f005e02d0150047881b80d004101b80bc0520240076b10b002000fa06102f0140092020d005001800a404802000c804401d0007903b01d00b002000c80580292808c00c0052026010006402c0118f017809e04101b807c022007bf02000fe07102b813c07c0379b80dc060029013007c032011ff07e83e41c80db06002d81330007f83f41dc0e406f02f816f3605b01fc0ce03801b80c805fac42000ff07703901bc0bb05bf102fc11e04001fc0b602000fcf02600f206102d016403d7c03e81d00e20610268106f008003c81d80e806100cdc00f207103701400820298003f41d80dc05002741356e05e02080dc05e01f008ca00f206701800bc0520248003f41d80dc0500274119bc0cf05d82dc14009f0425800f206102f01240820118003f81c20d5062828013de009e03801a80cc06400f5f010007f03e819408a03bb801e40e206c03080a4023c407e83b01b80ad04d8233880fa05e02bc13e08bd5e0e003c81680b20198c015c09201f00c80477019a0ad04e82681297c03e81e40d805c020df00fa079036016c083abc1f8071036819805bf40c105d82dc154041e820f007001c00c1cfc1fc0f803f01e2aa83e01e00780387101ec0af054825bf41b609f04e82679f83e01e00780386a82e809804801d55507802780e001eaaa0f004e01c00395541e00e003801835783800e60608003841bc0d80680277ab1c0caa812c09401c40d406601e00e005a029eac7032aa04b80dc06401f00ec06002f0070013b587101fc0fc0105e025008003c819c06e030014f102f011804001e40d00610100066e008003881b00d00610180047841920c10548274133dac2f80fc07c01fc0b803b,0x16b4163415b6153814b8144813d8136512f21283121011a1113110c0105c0ff80f940f310ecd0e690e030d9f0d490cf20c9b0c440bed0b970b400ae90a930a3c09e5098f093808e1088a084007f407aa0761071706cd0681063805f905ba057b053e050204c304870448040903ca0398034e02b4021a01db0177010600a200590000))) else (if page < 20 then (if page < 19 then (0x7e83e81e80ec07082f376004e5c03e01800bc04601f008c780b604f01f00ec04001f008f101dc0cf05802bc1098d8ba20af05381040737c04001f40f407902680f22005002680c005a020008801f5884600b404901b8080032011b802000fe071032814005e011d6216004001fc0c205e02d0140040019aa8110038813406002000c804401dc401ede00fe07903880f406e029c681c401700b0051c405782b4153c407e83a81d00c905e02c415a0ab054f903b01c40c203d01800a404dc407e83901600ad0548274133ab819c09e008803f9019e0c105d82bc15a084ff07e83d01d80dc05e02eee008003c81c40dc04f02480c37819e0be05b827c13408a0425d006a033c17c0a004200780390007c83d81d00d8e7e0fc07c03c0102041c105682a40839781740b605700cc05df00b604c010407374013c09801b805f81197438a05a02b7382f81700b7059025806d8dc38a0c0d6217807c02000e8071035019006fda8dda0f003876a35783c00e10007e83e81aa0c505e6b032e87142c0079030816c08201f008c401e00e0066032008a030010004401c008e406782f816e0b00578212d80ec06e01f00e006e03201800bc04c00ee2839c18e0be05c02dc1658d01820b204b00d805c028d5e16007f02000c2058028013c08a020fe07801c00c205f02a013fa01600a90530223e41ec0f407403601539781740ac02080f680080030810407c03c01800679f07140d4066ed4741357ea033c1760b7050027c109fa0d0066832815a09de282b810a04c02400bb2e87141e0070035019bb518d417406601780af841bc0be04f827411c08bba010006082bc15209f00e6ae0e281840a20118f044018209d04c817807c030010007c02200ee806ed31a05c017608003881b80a004d01800baaa04440dc05e01f00c005e02000f8064009c08d5e55408f01840a8037017808003e004,0x1567151e150614af144b140113b5135e12fa1294123011b0113d112710d0109110610fe30f810f1d0ede0e880e320dce0d6b0d050cc80c7c0c4d0c010bc50b860b470af10acc0a590a2709f509ab092b08a0084a07c0076907100690063a05fe05b50576051204e004bb0465041c03d20386033a02e4028b024c01b4011a008d0000) else (0x1be0db05e028013a094d6065d0e284bc10007103701a00700300148093841be0c104ffa03901a80cc06403141780b80597141980c804e007000b7e41fc0ae03881bc0c9ac41fc0710378193b81a80d006782f814009f04272033c17c0b005782b4109c407f83f41f38d8ba20e406782f811c08401700b0051fa0f907403841a80cf06483141110007e83841a80cf0648314141fa0f907083781b40cf066fe83e41c80af05682a7fc1fa0f9072035019e0beaa80e406f03501a00cf06282bc10804eaa80ee07203781a80d0067831411c0840277f83e81ec0e406a033c17dc404f8274133fe0f907203841a80cf05f5d007f837c1a801eee07203781a80d0067832411c04eee072030417c0af0548238109c80cf06082f815e0a904272033c17c0bb05802bc109c80cf06082f815e0ad0427101f20ea07202f8152096e203fc1f20e6072037819fc80cf05f02bc1540a604272033c17c0af055029813fc0cba055503501980c9c20dd06b0277841ac0bb0500274119e007203801680ac054009002800c004f906d0364133abc0e406a033019004400a0030013fc1de0e4057f7039017c0af054829c11c084eac72d07b03b81d40e8072031814da80cf05f028013e09a0477203781a00cf065031815e084e106f835019fd40e405b82a414fc407f837c1a80b8053026fab81cbfc1be0d4067ff837c1a809f8003e41ec0ea06c02a7fc1de0e4067fe83841ba0d6f907083681b3de0e406782bf7c1a80cf04fed03581a9d40e607271027406d03580f8035fe0f907a03a01b00b7e205c02c013a04001c40d606102d814007c0300107101fe0eb05e02bc135c40a083e41ec0f401800a4040019008f10067da0e7f760b005782b413a085,0x13a9136012c61297122711dd1191115210ef109910690fe90f790f150ebf0e760e200da00d130cbd0c8d0c370bf80b880b250acf0a790a2309cc0975091f08c9087d084e08050788075906e606b7065405e1058b052804f904bd0466044e041f03f003a603770348031902ea02bb02990277022d01e4013f00f50077006100490000)) else (if page < 21 then (0xa082000fe07d03a01ac0bc03e01e75635781cff41e80e606683241760a904ec001e40ec07403881b80d005001c00c38a0ea05b82bc14e08abf40ac04e010407bd58e0617807f83dc1c80b704001e40e206601c5d006a033c1820be042007803997019e0c506080e805c01e00e5f810007f035817809e03e01deb032e87141fc0f006701bf3807be40e206e02080dc05e029012003bb51cfc1e0070ee06283041760af05680eb1b17441dc0c506082ec07402e0165f02f01760b2056827411603afd06d83041780bb05b82740750007e836c1780bb05002771b17442000c105e02ec1700a001700b2fd174418204101600a32e03d818209601d00db2e037c1a80c105e0274074036bf00c102080b00517804001e40e605801c554022805c014009880114060020008803800b6004001840bc05802780800237401b40c90608274052011004fd03041780bb05b8268075f20b90276c032417009904b025010fe80d505e02e01640ad042f101f20e405682ac132084e046af03e81840ba056e2835413c06102f813f5807141980c8002eb10bf02000fe079037015009e03e01bc001fe0fd077037817c0bbe283f81e00cc06401f80e1c507803801980c80380183b583f01f0081020f3f07f03e01e0081020eb10b003e010006102f0134040011ba0554070830416e099008803c009ae0c806382f81700b7059029c06d97017409e02080ff2e17e015e0ab02080f78a04e018c001fc0ee072038419e0c5050027811c0840277203841a80d10678314109ac40c205f02a007f880f907803241800ae0548264121da81e0070011eb103c81c40d4069d625d02aac7807c02f010007c026011d621c408c015404001f00cf6a3579740aab8d8ba20c105880b80598d8ba20c105882a005c025ed455503501980c802200500180097e04001fc0e606101f007f601820a004c825011a08a,0x156414f314ce146b13ee13a4136512cb126511ff119b1142112d10be108c10360fc30f600efd0ea60e260dda0d8e0d280ce90c9f0c600c090ba50b3f0ae90ac70a710a1b09c40978092e08ef086f081807c1076a072b06df066c05f90589054a04fe04db044303ed03ae033d030b02cc02a7025001f701c50179012000ad00560000) else (0xbf45d12aa044018204d02080bc040011006fe83e41dc0e406e03601980c505f02ec16e0af052827c0894106782000e2061028013c09a0450180080023abc2e00fe07802000fc06c028013c08a030d5e16007f02000c205c028013c08a020c6c0b605401040737e04001fc0f207103080dc05e01fbf00a804c0240013c20da06c8327b587102f00fd07082000f207403400e2aa87141e00d50385550e283f81e00e403f01c2e815542740ba03d00f807803be7c5540e284b80dc03e01d80c005e00e00263407c83b819e09d0480210082031d5c1c508003841bc0d00500276040fe041e283e01e00d106781e00e00608003f41e80eb0708276000fd07a03b01c209de045540e283040c004f01c00c0040011007d5408f83380dc05e028013c08a030010004401d748aaa0f804e01e0039abcba05550700182000f907203841a80cf06282801097e42800c005d02d81000410186b00e2832418209c04001fc0e206102f013408202000e7141e00d50380130091c502701268208003c81d80ce030014809b811abc19c09e03f817c0a9bb0ba055408f03901a80c102f010407c01f0075d00708334178099016804401bc80e106a033c19a0af042013bb51abcaa812e037019007c03001780b401c004c6c0b6057027808203fed60f406e030417607e03e5d107703141820af02080f71b17e438a12e06a030417c0bb05901b807c03601800bc01dc504f813ae9155438a0f004e0144038011e284b81fc0f0026012007c030017808f589748aaa09c00e65d0e283800e2051008f0335895502e012e08802000f2071028011408203e01800bc040011c104e826411e084d6217e0b805801fc0f007002000a004501f00c0052020ba40de06a030417c09f0470210038018d0c1c5067015409d7e815009802080e6f008003c81a00aa04501c5550e283f81980c803f6b032e030415e04101f80b003faa0c506082178a0d5042de01f80f807802780ec070030816806e01ec680c105d82bc14808c0166081fc08203fbc046010007903b012408a02000cc001fa0f4073037018a0bcfd07203841a80cf0628304140084fd07083501a00c105e027758197438a07203501980b4056d6207d03081740ac045,0x193818ab17ed175516c81648160915981559152a14aa146b141213ac131f12ac1246122411c01176112c109f10050fb90f7a0f090ea30def0da50d820d1e0cc50c2b0bc50b620ac80a7c0a2309ca090908e60880080207c30777069c066005ac052c04ed04ae0457040b03a50376035302c8026f024001cf0178010800b2004c0000)))) else (if page < 26 then (if page < 24 then (if page < 23 then (0x6af2e815541e0070e061780b803e0100071030812407003701871417c0bc05d82dc15409ae283c01c80cf05782b013c08e042010407e031ff072033c1760b005782132e87142820fe07c03901c00d404001c409e03e01800832e04d81740b604f0260082026cba5d00e285801f00e004f0260100061028013c0417004001f40e206e02781340617c03e81e40e205c02080b72e04e825c0ba05702b010006e02781140820380184001c40dc061026810407c038016eb032e87142e00fc07c02000e206e02780c3819ac0cba1c50bf05c01fc0f804001c409e03e01876b358197438a17007e03e0100071037013c061fe0fd07203841a80cf05f7141be0d405f02f01760b805beb10b002000c2058028013c08a020c004001e40e206e027812408203000ceb132e833019008003c81c40dc06102f013c08a03001000672e87141f00d504001c40c204f01800800338d02820c105d82b813005e02780f8074030010007fa007141e00e006602b80fe0700378183f81e00e006602b015008003f01c00bc04502080fb8a0fe078033815c070037813fb583f81f00c0037017808203c01be5d0e285c01f00d504001c40dc04f0186b032e87142e00fc06002000e206e02080e006002dd625d008f046013c098042013c08a03e01c00dc0419701740b602080ffc81d00e206102f014008202900cdf02ec1640af04e822c0759701740ae02080ff8a0ff07803901c00c005f02ec16e0ae04ff141f80f805e02e0164085c6c0ae04f01fc08203fc6c0ae04f026008203f00c7802e813807002080f79019e0b705802bc13e084eac7030b80390100071037014006002d014e340e284b81a80c105f02ec1700b205702a00dc04101f00c005e00ec6c5f909703501820be05d81b807c03601800bc01d97438a0e006a817c03f8d02820c105d817807c03a01800bc04001f00c803b5885801c007102b015009e04100deaf2aa04782300fe0278114076038010007c03200a00241010f2035019e0c905f02ec15e0ad050027413208401d7703901ae0be05d82bc1520a004c825011c084ff06783141780bb050027c13b7e03f81e40e206e02f010406fb80c505e028013a085ff07c83b81bc0db05d827f2f850419c08002f0150083cfc1f40f807a03c01c20d505e0204083abc1fc0c004001c40d8064028013c08203e01e00e0061ec0c105d82dc14c036f907a03601ae0b705602941320948801c40c20300138080022007b802000e206c03381840600119d02e80da06b01f00f0076032e283fc1dc0bb05802bc15b7003c81c40dc06c02800c38810007f839019e09f,0x1d8b1d4c1cbf1c681bd01b7a1ac61a6019b9195518fe185717e7175a16b3161915c3155f14ec146f13ae1321127a11fa115610f2107f0fff0f580eb10e720e030dad0d6e0ce30c8c0c400be70b9e0b480abb09e0093908ed084607d3071f070b066705d0056d050904c0046a0411039102dd0294022401c0015c00f800a1004a0000) else (0xcbc5f9072033c16009f04200e805d978cba5f909703f81a80ce05d827c09e03e01d00d8060011cba1c5042813009174813c02f011004802200f0026b00e28354098048d601c50428130091ac038a085028813c023fc0fc0780300102041008e5d0e28354098048e283fc1fa0ee070837817c0b7b802000f2071033814009e030d6265d0e285041e00b6040013c07c03c01d80e006e030008d550e28354098048fd07c83841bc0d806802df5807142800ff07082e813c08002080f0070030ed61c407081e0041cf8b4fd04d5e0f00387101fa0fb06f035019e0af04f80ef9f997438a0fe06002040e00410188047b59c0cbf21c407f02b81000710320104076030017f141f00e005c0280132085d605d10e285001820af040013808203e01e76b35783f81e00e006002000e206402a014009e04101f00c38a0d505c02a014009904865c2bf155438a13a09b04001fe0ee06f02d808203e01e00ef8a10007f83f41dc0de05b82bff813c07e027804401e004d620fc0780204083c507803800a204f008eb032e871419e0be05802bc15bac0cba1c507f038419e0ba05b02c015e0ad04f82672e87142fc17c0b803f81f80c004001c407c03c01d80c0023740aaa0fe07e03c00f607001dff83841a80cf057827c132084cf06282dc15e0ad0548266fd17441820410188047b51abcba455504f007bf41c20d40678324182099cba1c507e838419e0c104c81380990007e83e81c20d10668317b515541e00708003fc1c80de06a02dc15f7e0aa812e06081fc09e04101f00ec06002f00700135885041f80790308104076037c6c5d10e200b8058028ed46af09601c80e206a03300f006002d0067f833c17c0af0550298109d58e065540e204b825007101f00ec06002f0148046c007103081780b8041008f10282080030815c0a00410136b10e205041fc0f004001840bc0380180050023fa0d806a8334192094ba0555005c881075887102f00e003c81d80b4056cbe16007002000bc0500278107b585e01f80f803b0160083dac2f00fe07c02000e806801bf141bc0cf05d82dc15a09f04d02135885801f008003e81840bc05001076b3581974bf45d10e285041f80f805602a010003c0185d02aa81cf5885e025c0b704001e40e206102d015807c03b01c00dc06002f,0x1a10199d18dc189d183717f817b9176d171716d816741610154f151014ba142013e113c91397132612a611ff11a8111b105a10030f420ede0e880e490dff0d990cf20c310bcb0b680b120ac60a7a0a2409b1095a092808d1082a07c4077806eb069505ee0597053304990450042b041603b0034a02f1028b021a01a700f300ce0000)) else (if page < 25 then (0x5f80b083040f206102080f8060019008d0418209d04c817807c030010007c02200eba01c508803781800be05d82dc15c0ad04f8274098030017008002200ed621c50b0035019e0ae04001e40c204f026010407e02ed6265d2aa07141aa0c004001e40c204c02080c0023ac4cba1c506a83001000790308130082030008803b58997438a16006a82000f206102781300417e038a11007003040c204d02080c005e00e8f02f014009d04a02000c205e02800f806002000f804401d7e02200e006a03040c204d02080c005e00eba0110070035018205002080c003000ecb81c50a003501820ae040018409e04101f00c3b51abcba0141070030413a05402280f806002000f804401d740aa80ee07203501a00cf062830410804e00e0063b51abcba014106082740bc05402280f806002000f804401dda8cba5d00e2838010005402680c004001f00c804401d974ba01c508f038013c04f01f008804000e00680262004d01800bc05202000c804401d800be05b827c13a099bf45d12aa0440182050026810406002f00880132e050418209d02f013408203e01800bc03e011ed46b032e974038a141070030413a03e018008003e011007714280080027810407c03801876b35807142f80fc05702700f204e02080c005e011e046b00e285801c009c04001e4082011e046b032e87142c008003c818409e020e203d014809d04ceb10bc04a016e08003c81a806e030014d540e202000f206102080c005e019008d5408f0178076037010007c0220048201ded465d0e285c01f80f8078020009e0308f015c09e03e01b808003e0118003fc1f20ee072037817c0bbbc04b80fa079038819c07c03801800bc01dabcbf45d10b803e018208003881b809a041018004401dabcba40f00570278120070009004401e004cba1c50b803fc1aa0bb04001c409e030e106002f816e09f04ceb106001fc0e206402f014008203e01872c38b85f81820b704202000fe079037017808203a018d5407f03901c20d006783141820bb057827810804e020e5d0e283901820af038814409c011d6065e31a83901820b00578138075da8d6065d0e283c00a2048008eb02e807141fc0e405781f80e20510270046aa03901c20d4068033c18a0af042013bb5174038a11e078039018207f038010407c01f008eb032e87141dc0e4070823809dd58e066342aa05041820bb05702000fe071022810406002f00f8046820c105d82dc10007f037010407c03601800bc03e011d625d10b803c01c80c005f02ec16e09f04001b80a004101d00d806002ed626362e885c017608003c81c40dc064028010406002efd07c839019e0bb05b82bc10803ad601c505d82bc10a041018eb032e87141fc0f007203001760b10408104023fc0f906002ec16e0a404a0047581974ba21c50b803901800be04702000f2071037014008203001776b358197438a17007f03f01e008003881b809e0410180046000fe07e83e41c20c506002ec16e09f01b004758197438a17e07f03c01c80bb05802b415208003f81c009e03ec6c5f909703501820bb03700f806002f014807c01d7401c20d406082ec10804f008803efc83b819e04101d00d8062011,0x2413239323082220216c20c5201e1f911f041e451db81d381c9e1bdd1b361a7519c1191a18a9186017c6172c166b1607156014e01460142313a3132312b0129c121c11b8115410c910150f880f080ebf0e3f0d8b0cd70c640bf10b8b0afe0a7e09d70971089607e406fc064805d8057f04e5048203a702e6024e018000d900660000) else (0x67832416e0af04c821e100fe07d03d81e40ef7401820b704700780317e818209e02080c403dab819e0c105f02bc1532803c81c4060029011e3605d02b813c04101fde00fe079030815406fc507b02ec16e0af054d000fa07102080f8053fa0cd06082b413a041a0030010004101f00c358071419c04e0266082dc15e0a904fdf905d02b808203ff9070830013e09dba05b027808203fc105b82bc15208efd07c83841b20bbf9064826412c0858003e41ec0d504cf102f2041008e082b8082031bf00c102080c6fc02a0082031e20500082030e2c6b032e8717588710102041bf00ac02080c72f8714102041cbe1c5020d000e206102080f8078029a001fc08203c01b80c35897e82200cc06402b013804f02080c0022004cba5540e2844010a04f01800a4040011bf25540e2850419e0ba05b013c08203e018007c023c507203781a80d006782ec16e0af04e8213b51abc2fc08003f81900a804f01f00ef1a03841a80cf05b82bc13e09d00e6282dc1600af0548216fc04401c80e106282ec15009d0420140082030008803b8a0e406f03501a00cf05f02ec16e0af04e8210074036ba00e106a033c10804101f80eefc955038a14105b014009e04101d80c0023978c6a0ee062830415e0ad01d57e08f017809e03e01d80dc04001f008801358830010007f03701840a8050027811408203e01e00e2e8030411e08400e0062aa04400a004d01800a40400110075f80e284401c00c10280104060029008803b2f17e4aa8141072033c16c0b0057827c10805002080c002200eba05540a083040a004501f00c005a02000f8047b59974ba05540e285041c009f04e820009e0300168080023ab8aa81c5088013c06002d010004758847819c0a804f02700a804101d80dc050011fd06c03541780b805902b015009d04cf563819744aa81c50a083040dc06402080f806002f008803b58197438a14106701b80bc04f018008002200ed601c506a830414009e04e820008203e01e00c005e011bf05540a0830409a04502080c005e019008803af008003c81940b0045020ff83f41f20e106c82775885801f008003f81840bc0500268082e815502200e006a03040a004d02080c002200e,0x190b18c21879182d17e11795174b16ff16b5166b162115d8158e154f151314d41498145c142013e413a8136b133b130c12da12a812781246121411e211b0118b113410ea10500fd00f290e9e0e1e0dab0d620cae0bfc0b960b090aa30a160962091608a30816074806ae05ed057a04e0046303a20308025401ba0163011a009a0000))) else (if page < 28 then (if page < 27 then (0x7f83dc1c80bb05b82bc11c037e406f835018a0c104e8264109c506a03041760b70500274133fe0d806b82f816e09904400db58871018007d0388134082020f207103701840bc04901800838a14103c815c08203b01b8067b583fc1fa0fa07c83b81bc0ada001fc0e204101f00f0070011fa079038813408a04101f00a7f81f40e807101d80bc05a024d621c408f01840a801f00d005b58871418007f038810405fac0cba1c505b82c015e04ee283f419e0af05682a41339741e00d506081e0082030bf014003c818408203e01e65c09b02e816c076020805afc07f038816c09e04101dfc02dc13807802080f8023fe0e405b82c015e08e0427141fe0cf057827c13a099ba01c506082ec11c01e00e5f00fa079035817008203c8003f41c20de0678334133f40be05e02ec16408b01d7141fc0e0066032013c05fe283501820bb05b8274133c40bf01fc0f207103580fb58197419e0c105f02bc1530007f03e41aa0c505b02a78a0fc07c02f01700b2042d800fa071030817809a0209601c409a03c016809002340040010407c03c01800666c0b603c815c07603700fcb80dc041017809803e011e203000fe07102f010405f0007f83f41f20e106783278a0d705f02e016e0b20535f80fe07a03c818406e01fff07583901ae0cf05d82de5806b02680ec06002d008f141f20e705f02dc1640a6bf01fc0f206e03080dc03f4006002000fe04101d80e3141780ba050027813a085a001e40c204101f00f00614006001f40e204101c00c2fc07f03d01b809e04100fff835c17c0b7059026406d40060010407c03c01b80c28007d038810407c038008d0018007102080f8078038a0030010004101e00dc03f40060010407c03c01c00c2800c0040010407c03c01c50018008002080f0070030a0020008203e01e00e0061c20c1057827c13a084e106082ec15e09f0427141fc0f0037813c05fac41e00c00408104053fe0cf05782a814c09f,0x161f15bc155914f51492142c13ca13661300129c123a11d81172111910c0106910100fb70f5e0f070eb10e5b0e040dab0d540cfd0ca70c500bf90ba20b490af20a9b0a4409ed0996093f08e80891083a07e3078c073606df0688063105da0584052d04d6047f042903d2037b032402cd0276021f01c80171012800df009500490000) else (0xd625f80b803040f207103701900a004101865d07f83c01c20ba057827013008102080c7811974aa81c50a701b80a004f00f806c02f8d8ba20b605702a010007f03c81d00e2024aa812c088013408a02f016808003201100755408881b80bc04101f00bc04001f0088012fc1550258110060813408203b00c804401d9742e00cc06402000f2071037013c08a030ed60fc07c014009a04502080f80600110075540a081b80bc03e01800bc04001f0026b032e84001fa0f9070837819e0b7054e5d0e285c010a08003c81c40dc04f0184001c80e106a033c18a09d04c821009f970ba00d406082f813e09d01d00d805dc0c2fc08003f81b80c805e01f00ec06fc0c2e007f03c81c80e206a0320140061978bf20ba05b02000f404101800a8041800800280104078038018004401c008d621c40bf04b816e08003f81c40c802fd621c40b803f80e2061024810405b97438a13602d00f8070037011807f58197438a0e1067827c13a09904265c08003fc1dc0e406f027808203ff0070033418207c038018008203dfd07083781a80cc062830417809dd6216004001fc0c20500268080033ac42e207f03c81c40dc06101f00df8119741c20d406082bc13e09d020eb10b802000f2071037014006002daa8110038818405202000f8044019c40a082000e206503080e00280118003881b80a004d01e00b4048011eac7030b801fc0f2071036014006180080028010407c03000880380118008003081540a004502080f80618008003f81d80dc05e02080f80618004f02080f8078038018007c0270006102f013408a04101f00b4053ab838a14104001f40f203001680a6000e206e028013408203e01c00b7000fe07103381780a004101f00c3000fe07103581780a004101f00c30010006102f01700a004101f00c3f81e80dc05e02080f80780380187702ec15e0ad054827411c084ed60fc07c01b00b804101f00c3fc1e00e407082e810204101feb107f83c01c20cf05f0204083ac438814107f83c01c2080020c001f20e1067831413e099027c001f20e106a033c18a09d04cfc83b815e0ad054827411c084bf01c4094046015009802c0106000ff07c83b81c80d4057827f8419e0c906282dc13a099022f0837817c0bc05b827c13a08ebf00e406782f815e08402080c76819e0c505e02ec13e09d04cff833c15e0ad054827c11c031d406082ec16e09e02080780317401c20c105e02ec14001e00e5d006a83301900c1020807003100071037013405a020008803b58850410006102a0124032011,0x1cd81c4b1bbe1b311aa41a17198a18fd187017e3176316e3166315e5156514e5146513e5136812e812751202118f111c10ac103c0fc90f560ee30e700dfd0d8c0d1c0ca90c390bc90b590ae90a790a060996092608b6084607d70774070e06ab064505df057b051704b4044e03ea0387032402be025b01f80195012f00c900660000)) else (if page < 29 then (0xc6c5d10e205041f20f4072033c15e0aa04f80c0040019008f690e203f41f20e406a833c15e09f04c81f00837e8ba21c406a832413e09904001e40e20410186b0072030015c041008f083501760b704e826758197438a10007f83f41c20d906802c015a0a904ec001fe0fd07083641920c505802b415209dd6065d07082b415209d04ceb032e955038a0c0040010407c03000f8047581974aa81c5060020008203e0180064023da8d1065d2aa83841b20d4060027813007102a013c08203e018004401dc508003841a80cf04e82640f8078027c001fa0e106a034419e0c505002778a0fe07203841a80cf04e8264102041ed45d22aa8270039ac0cba5540e2844009e030010006402200ed6065d0e285041fc08003881b80a0030017808002200ee104e82681320960460223fc1fa0e1067831413e09d027eb032e871418008003881b80a004101f00c002200ec6c5f90e283fc1c80e006002b813e04101fc001fe0e406a033c15c04101fe002000f8071028013c08a04101f00c005e011c6c1c507f83f41c80d406782b813c09d02080feaa071018005e028010405a01f008d540e203fc1f80f907203801bc0d406002b415209f04e810405e011aa81c4028010405e02d008f032aa071018007f030813808201f008f032fd07101fc0c004e810405e011bf45d107a02f016e0b204a00b005174038809d00f0063880fd06682b413bfa0cd0568274134094c6c1c507f83901c00c0057027008203faa81c40a0814006002f010007c023748aaa1c40a082701000610208048023c40b004e810006102d814007c02a01076b38197e83880fe070030015c09c02080bc023e2041d5c5f82e804401f00e006a030409e041018004401dac038a10007f03841aa0c100e4001fa0f406d82f0137c507f03901c20d506002f81760b705782b013a08102080478a10007e83841b60be05d8277589974bf41c508802a013808502781040600118003fc1c80d406782ec15fac0aa81c5088021409e04101800a40230007f03f41aa0c505d0276000fd07a036c1960bccbc6362fc839019e0b0057821008203fd6065d0e2838419e0be04f827758197438a0e106782dc15e09d04ce5e2fd17441dc0c505f02c015e04101ef5638185f82580e405d82000fe07101f00ec06e0300168090019fa0ee07203781a80d006782ec16e09f04200e806d8d8bf212e06a03041760b703700f806c030017803b5885041f80f007202000fa079038814008a0410185d02aa071023c11c08c04401c209d01f00e0060011d625d00b0027c13a08c03c81840bc059028008358830010006e03681a409e04101f00c005e011e046af2aa04780a804f01f008003e019007001358197438a0f907703781a00cf05782b4152099e8070235785f81e008003f81900a804f01f00ef5785801fc0f807802000e0061028013408a020,0x20601f9f1f051e6b1e1f1dd61d2f1ca41c4b1bbe1b311a4919cb195a18dc189d1810175c170616a315fc156f150b147413da1367128c123311b3114010cd108e105110080f880f150e950e170d7d0d680cc10c5b0c110b520aee0a5409fd097d092608dc085c07f6078307030635059104ea0443039c0302026801ce0134009a0000) else (0x1cb0e2e0f607703641920c5053019b58197438a0ff07703841b20d005b02c015e09d047021010207002080d8058028d605d0072030008203e0180047581974ba05550e283fc1c80e10678210102041d605d0072030017c04101f0046000e4070837819e0c504e826410804fd6065d0e283fc1c80e106782f81020418003fc1dc0e1067831417c0af04f82775817401c80c0040010407c011ba05550e284781740b6038013c08203e00f804758155038a0c005d02d810004101f00c003e011d5e17c0bc03f01f00cf06282000e005f027811408203e018008803e0110076b02e803f81c80c002080f80230007c839c1b00a78003f41c20cf062827c13bcfc1fc0ec070830013a07e03c0047b51abcbf017007702f815e08e04202000f2071037014009e0410185540a082e816c071027811408203e01d80dc023abc2fc17807f03e01e0080038013c08a03e01d80e006fac0cb8554072030017c09f04e821010004100c80475803901c00c00208046aa07141800ba05b010407c03b01b80c003e011aaa0fe04f010407e037ba455507f027813804101fd5507f027808203f01deb02e895501c80c004001c408203f008ff836c17c0bb0590274075970ba01c506002bc1560a904c821008203fcb81c5060027c13a099042010407fac0aa81c508802140e2030010006402200ed6065c2aa03901800be04c021010005002080c0032011fd06a033c18a0be05e02ec15809f04e824011408401d6b032e97e0aa80e406002f815209d04001f80e2041008eb032e955038a11002780c005a020008e5e2fc839019e0c0057827413208402080fc074036e046af0a082000fe06e03081780a003e0105d02aa850407003001480800320110047023619ab838a14107002000c205002780c004001f008eae2aa07142200500278104060029008d54088014009e0450180080022008d601c40720300082011cd06482a413a085f4072033c17c0bb05c02dc1640af0568277880f9072033c1920c005782a413a011eac7030b8039010007903881b00a004f0185540e201c40c204902080a4023e80e406782f81760b705902bc15a09d04cf101f20f5072033c1800af008f101f20f4072033c1780af0548267fc1f00f607803b81c80e006f030017c0bb05bf030e205f82f017004001fc0f2072038814007c0380187101f20e4067830015e0a904f8268128011aa81c404001e40e2041014807c023c80cf05f02ec16e0af0568274109c0caa81c407f03000c204e020807c0235503880c0038818409204100c8047880f9072033c1920c005e02bc134011e203f81f20ee075833c1800bc05782b415009904301040237e8ba21c409604401dc0e406482bc0c204d01800a0040011e7c0e40700183880fd07c83d01c80c9057827c133c407e83e41c80d506782bc140099e203e41e80f0072035019e0bc057827c13208a,0x208920161f141eae1e141dae1d301cb01c321bcc1b321a9819a3193d190018a91836175b16c1160d1566151a1480143413db138f130f12b9122c11b9112c10780fc70f130e930dec0d5f0cdf0c2b0bab0b380aec0ab00a2609a8091b08b5082b07c7075606bf060b0580050d049d041d03aa032c026d01ac017a010900980000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1919 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<10596 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank) i else 0x1000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040400002000220000000400000000000000040000000000000000000000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<10597 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<10597 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<10597 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<10597 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<10597 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<10597 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<10597 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<10597 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<10597 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<10597 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<10597 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<10597 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<10597 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<10597 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<10597 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<10597 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<10597 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<10597 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<10597 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<10597 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<10597 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<10597 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<10597 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<10597 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<10597 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<10597 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<10597 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val)<10597 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val)<10597 ∧ rawSeed (1792+i.val)=rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 63, refAt (1856+i.val)<10597 ∧ rawSeed (1856+i.val)=rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1919) : refAt i<10597 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<10597, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1919) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<10597, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1919
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5b87198016e1726005b842e8016e0302005b82428016e00b601cd83f380736144601cd8497807361d2601cd82b1807360bde01cd86778073602f201cd810b826420303002300c0c00540303026300c0c310c030307d700c0c3b5403030ead00c0c129c030304a500c0c0a3403030e3300c0c2c8c0303048b00c0c1e14030307a700c0c386c0303048f00c0c275c03030b6100c0c1f640303001100c0c0604039b0b7f00e6c282c039b04a900e6c1264039b039d00e6c0e8c039b0d1f00e6c0f54039b0ddd00e6c0174039b010700e6c0464039b059300e6c19b4039b06c100e6c01dc0e510181800a806061d5a01818621806060fae01818131806061daa01818253806061c36018183ec8060600a201818252806060022018183c2806061956018180118060616c2018184eb8060603fa0181873c806061c660181859180606030201cd866f8073616ee01cd80af807360fba01cd84a2807361cc201cd802e8073601d601cd868680736188201cd81d18126202bf028f00afc129c02bf078500afc286c02bf085d00afc265c02bf0e3300afc2e4c02bf015f00e6c0fd4039b071100e6c264c039b01e700e6c2c7c039b054900e6c158c039b01f500e6c2c840f5d01818621806060fae0181870d806060fb20181800880606051e018183c2806061436018185b08060613ae018180fe806061c6601818591806061c3201818656806060fba018181cd806061cc20181802e8060601d6018185f1806061882018181d181262004700150011c310c004707d70011c3b5400470ead0011c129c004704a50011c0a3c00470e790011c096c00470e330011c2c8c0047002300c0c19540303060f00c0c14ac03030a9300c0c0fec0303079d00c0c2fcc0303078900c0c0f94030304df00c0c1214030306a500c0c0524030307d900c0c288c030307e700c0c015c03030e7700c0c303c0303049b00c0c1c6c030308a500c0c1f740303091900c0c1d6c03030b5b00c0c0d740303090500c0c004403030a9900c0c03ac1d8501498242805261886014983578052619660b448011c0054004702630011c310c004707d70011c3b5400470ead0011c129c0047028f0011c39e40047002300a4c01240293048500a4c016c029307d900a4c288c02930ecd00a4c3b44029307e700a4c015c0293049b00a4c21d4029309ab00a4c286c1959005b842e8016e04c6005b80ff8016e02b6005b83578016e121a005b829e8016e168a005b80a48216a009302630024c310c009307d70024c122c00930e1b0024c123c009307d90024c282c00930057024d4008e1d5a002382538008e1cf20023842e8008e002a002381318008e1886002383eb8008e132e002382528008e1c66002385c98008e004600498242801260092005b83ec8016e1446005b83f38016e00ae005b87498016e139a005b824d8016e0ac6005b82f78016e1d8e005b83ee8016e1d82005b80448016e126e07b28024c0054009302630024c310c009307d70024c3ab400930ec50024c3b5c0fb9002387568008e094e0023873c8008e10ba0023800a8008e04c6002386218008e0fae0023876a8008e132e002382528008e051e002381468008e0922002382468008e090e002387198008e0916002383d48008e1996002383d18008e0f4e0023870d8008e091e0023824a8008e0d42002383ec8008e00ae002380288008e09360023838d8008e0eb6002380118012619be00498266801261d7a004986578012601d60049857c801261dba0049813e83b7a0047048b0011c123c00470ead0011c1294004707a90011c332c004704950011c38cc004700150011c310c004707d70011c098c00470ed50011c129c00470e1b0011c1f64004700570011c1c6c0047075b0011c126c004707a30011c1a84004707850011c32ac0047028f0011c286c004709ab0011c1e9c00470e790011c2174004709970011c0a34004704910011c123400470b230011c386400470cb70011c1f74004704c50011c3984004704810011c03ac00470af90011c3b740047027d076f400561886001583eb800561daa0015873c800561d5a0015825380056132e0015825280056051e001587728005603fa001587768005605160015877a80056035a001580d3800560356001583ec800561df20015801c8005600b600158011800561de60015800a801261dd60049877b80126008200498024806060c6e018185b980606179a018181c0806060fa6047a8011c0974004701a70011c06b40047028f0011c38cc004703dd0011c183c004703fb0011c1e74004703e50011c0f84004704850011c120400470cc70011c333c0047042d0011c14d4004705890011c18440047044b0011c0604004704d70011c14dc004708210011c102c0bd90015801b8005600b60015801c80056006a0015812e800560022001581458005603fa00158621800560fae001584cb80056051e0015871980056172600158591800561de6001583ee80056004600158242800560c6e00158240800560c6a0015857180056198e0015866780056002a01cd8216807360a1601cd842080736143601cd84488073604da01cd830c80736129601cd8516807360d4a01cd849b8073609ba01cd8247807360e1a01cd83a2807360e8201cd8129807360c6201cd812180736039a0922830cc0ffc0c33042d030cc39cc0c330431030cc1e541229050b87198142e103a050b81458142e04ea050b81478142e1646050b81348142e0f62050b821d8142e0a16061983dd8186609be0619856e818660d0a06198352818660082061980248186616260619869c81866050e0619830f81866003e06188011c217400470e330011c2074004700110011c0a2c004701fd0011c265c0047028f0011c124400470b230011c122c004707850011c1e3c00470ccb0011c1e8c0047048f0011c286c004707bb0011c381c00470bdd0011c224400470023047dc010411f70373047dc09b411f70efb047dc1c3411f708fb077ec1d141dfb0253077ec0f141dfb0283077ec3bf40959) (ReplayFast.packedGroup 3 0x4983c2801260f1e00498665801260092005b82478016e1356005b87328016e1436005b824a8016e0aee005b83ee8016e1456005b87308016e19b6005b80f58016e03ca005b800d8016e06ae005b845981302004700150011c098c00470c430011c1f5c00470ed50011c39e400470ead0011c129c004709970011c38cc00470023002dc016c029303dd00a4c14ac02930a9300a4c1e74029309d700a4c2d840293048500a4c0524030307e700c0c1f6403030a2300c0c01340303042500c0c100c03030d4100c0c3b240303041700c0c264c0303053900c0c34b40303099100c0c29dc09f5005b80118016e002a005b81318016e1886005b83eb8016e1daa005b873c8016e1d5a005b82538016e132e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4a50024c2e4c0093085d0024c012400b70485002dc288c00b707e7002dc3a4c00b709cd002dc100c00b70e29002dc38ac00b70563002dc264c00b709b3002dc105c1a6100498147801261886004983eb80126051600498770801260fb2004980268012600220049856f80126093600498343801260926004980fb801261c6600498591801260916) (ReplayFast.packedGroup 1 0x24c3ab40093028f0024c129c00930ed50024c310c009307d70024c008c0093028b0024c38cc00930bf10024c3b84009300150024c098c00930e790024c265c0093))))
def a0 : List (Nat × Nat) := [(10,0x1ac0ba00e4060010407c011), (17,0x35817401c80c00400104060011), (36,0x6b02e803f81c80c00420104060011), (175,0x358197438a0e407083781800be05d82c415e09d04c821008203a), (780,0x2000ff07e83901c20d906a034018a0b005682a413a084)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5b82438016e1c66005b86218016e1646005b87658016e05e6005b817a8016e073a005b81d18016e1a1a005b802e8016e1046005b875d827aa009300230024c098c00930ead0024c00540093047d0024c1204009304850024c1e7400930ed50024c0a3c009304a70024c1e1400930a1b0024c26ac0093048b0024c123c009307a90024c39e4009309970024c1294009304910024c1234009304870024c120c0093047f0024c38cc00930c430024c012400b70897002dc398c00b70ecf002dc1f8c00b7075b002dc27c400b7015d002dc014c00b7004f002dc1c4c00b704cd002dc131400b7039b002dc384c00b70c0b002dc126400b700f3068f40126004600498131801261d5a0049800a8012608fa0049824080126090a004983ce801261daa0049814780126094e004983c2801261436004984d580126091600498247801260f460049873c80126132e004982528012609220049824680126090e004982418012608fe0049871980126188600498591801261d960049835080126126e0049817b8012600a60049802b80126009e0049816d801260e2a0049817080126186600498709801260e260049824c801260736004987308012607460049802e8343200470ed50011c3ab4004704a70011c00540047047d0011c1204004704850011c1e14004709ab0011c129400470e790011c12440047048d0011c121c004704830011c11fc00470c430011c2c8c004700230024c0a2c00930049002dc3bc400b70bab002dc389400b701ad002dc133400b704c5002dc1c5400b70397002dc0e7c00b70ed3002dc36dc00b70d11002dc217c00b70063002dc01ac00b704bd002dc25e400b70dd703e84012600460049856f8012605160049875680126002a0049823e801260902004982428012619960049824a80126094e0049873c801260f3a0049842e801261daa00498147801260f0a0049850d80126132e0049824880126091a0049824380126090600498719801261886004985f8801261456004983f1801261006004980248016e073e005b853a8016e05c6005b86088016e08e6005b866d8016e0b0e005b877182642009304a70024c11f4009304810024c1214009307850024c26ac009304a50024c12440093048d0024c121c009304830024c11fc00930c430024c2c8c00930049002dc1c4c00b70d4f002dc07b400b707af002dc2f9400b705ff002dc133400b704c7002dc346400b7005d041140126094a004983d1801260d4200498591801260736004987308012600ba0d108011c00540047047d0011c1204004704850011c3ab4004704a50011c39e4004704910011c1234004704870011c120c0047047f0011c310c00470b230011c33a4004700630011c01ac004700230024c012400b701ad002dc069c00b701ab002dc1c5400b704c5002dc3ba400b704cd002dc004400b707b7002dc25e400b70397002dc217c00b70dd7002dc1f440979004980118012619d2004980838012601e60049875680126094a0049800a8012608fa0049824080126090a004983d3801260f3a004983c2801261daa0049825380126051a0049873c8012609220049824680126090e004982418012608fe00498719801261886004984eb8012616c2004986208012609320049825480126073a004980248016e0e26005b85dd8016e0e2a005b80088016e1cde005b86de8016e1bde005b844b8016e0d82005b803b81ca200930ead0024c129c009300150024c11f4009304810024c1214009307850024c3b54009300230024c275c00930ce90024c03cc00930e330024c129400930b610024c3104009304a90024c1264009301070024c39e40093079d0024c2174009307a70024c0a340093025b0024c310c00930e6d0024c225c00930c0d0024c136c009300850024c37bc0d810023800a8008e08fa002382408008e090a002382458008e091e002387568008e094a002383d38008e0f520023873c8008e0922002382468008e090e002382418008e08fe002387198008e188600238011801260092005b838a8016e0022005b87378016e112e005b83ad8396200930ce90024c04ac009304810024c12140093048b0024c123c009304a50024c1e9c009307a90024c129c009304910024c1234009304870024c38cc00930c430024c0694009301a90024c1314009304cd0024c32a4009308970024c1f8c0093075b0024c356c009308e30024c3964009309410024c020c1bc5002386748008e00ba002387568008e094e0023873c8008e002a0023823e8008e0902002382428008e0f3a0023842e8008e094a0023812d8008e0922002382468008e090e002385918008e004600498411801261d7609ea8011c33a40047012b0011c03cc00470ead0011c129c00470e790011c00540047047d0011c1204004704850011c1e740047085d0011c122c0047048f0011c1294004707a70011c1ea400470ed50011c096c004704910011c1234004704870011c120c0047047f0011c38cc00470c430011c225c00470e630011c1f8c0047075b0011c3034004706d30011c396400470c0b0011c1674004704a90011c09f4004700830011c09e4004708030011c08f400470db90011c1694004702830011c0a1c004705e302af400561daa0015875680056094e00158147800561cf200158621800560fae0015800a8008e04c6002380118012604ba004980248016e090a005b82408016e198e005b86678016e1b1e005b84c08016e19620b448024c0974009302630024c38cc0093079d0024c386c00930bc30024c217416f10023800a8008e04c6002386218008e0fae0023876a8008e1cf2002387568008e094e002384cb8008e051e00238011801260516004980248016e03fa005b87788016e1dde0dd28024c008c0093028b0024c005400930c430024c1f5c00930ed50024c3ab4009304a70024c0a3c00930e330024c2fc400930ee10024c012400b70655002dc0fec00b7079d002dc0f9400b704df002dc121400b70a23002dc1a9400b707e7002dc303c1455) (ReplayFast.packedGroup 3 0x230024c098c00930ead0024c1294009300150024c11f4009304810024c1214009307a70024c1e1400930ed50024c129c0093028d0024c12440093048d0024c121c009304830024c11fc00930e330024c310c00930b230024c012400b709d7002dc2d8400b7005b00a4c225c02930e6300a4c2b4c0293049900a4c0e74029303a300a4c347c029303d500a4c0174029300f300a4c041c0293011900a4c2d8c0293008500a4c37740293059300a4c19b4029306c100a4c01dc0e51005b87568016e002a005b823e8016e0902005b82428016e0f0a005b876a8016e094e005b80118016e04c6005b80248016e16c2005b84eb8016e1cf2005b83ce8016e10ba005b82528016e04b6005b82488016e091a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2383c28008e1436002384d58008e1cf2002382488008e091a002382438008e1c66002386218008e1726002380118012604c60049870e801260092004b81458012e15be004b87788012e1822004b85f88012e1456004b82628012e1006004b85678012e0096005b816e8016e1bd6005b85f28016e0ac6005b81018016e03d6005b82c181eba0093) (ReplayFast.packedGroup 1 0x8e1d5a0023800a8008e08fa002382408008e090a002386658008e092a002383ce8008e1daa002381478008e094e))))
def a1 : List (Nat × Nat) := [(10,0xd605d00720300082011), (17,0x1ac01c80c004e0104060011)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x818266802060302008181cb8020600d60081802e802060046008183d3802060f460081876a80206094e008182418020608fe00818591802061b7a008182c9802061cb20081812180206048a008180408034e01a600d98342803660b4200d984bc803660e5600d9865280366049600d98126803661bae00d9872e803660fa204ba8069c3ab401a700150069c11f401a704810069c121401a707a90069c129401a70ce90069c018c01a701490069c012c01a70e790069c057c01a701ad0069c124401a7048d0069c069c01a704c50069c121c01a701ab0069c133401a701810069c122c01a7048f0069c1e9c01a70e590069c1aec01a700d3006cc0364039b005d00e6c008c039b079d00e6c3b54039b028f00e6c129c039b078500e6c286c039b09ab00e6c120c039b047f00e6c2c8c039b01cd00f2c057403cb023b00f2c366c03cb089100f2c1c5c03cb01eb00f2c1a44095901cd81cb80736020e01cd802e807360f3a01cd8147807360f0a01cd850d80736135601cd824880736091a01cd824380736090601cd823f80736164601cd811c807361bce01cd8448807360e2e01cd813680736190a01cd834880736095201cd8256807361ae601cd85278073615de01cd813782a0a03030e3300c0c2c8c0303081d00c0c22640303097900c0c30fc1281015f80258057e0292015f86748057e0232015f80838057e01e6015f80318057e00ba015f80118057e002a015f823e8057e0902015f82428057e0916015f82478057e09be015f87568057e094a015f83d38057e0f0a015f876a8057e094e015f81478057e051a015f82488057e091a015f82438057e0906015f823f8057e1c66015f85918057e1c36015f84eb8057e16c2015f86208057e02ba015f85ee8057e1132015f83538057e0022015f87738057e0d0a015f82d08057e1b7a015f82c98057e1bde015f81258057e049a015f81218057e048a015f83608057e1cba015f8348821aa02bb0ce900aec03cc02bb0e3300aec129402bb0c4100aec12a402bb039d00aec126402bb010700aec1e9c02bb04a700aec0a3402bb0b6700aec021402bb0dbd00aec37bc02bb06c100aec01dc0e51004b80a48012e19d2004b80958012e0232004b80798012e0046004b87568012e002a004b823e8012e0902004b82428012e1996004b824a8012e0916004b82478012e094a004b83d38012e0f46004b83d48012e0f1e004b876a8012e094e004b873c8012e0922004b82468012e090e004b82418012e08fe004b87198012e0096015d80ae8057e02be0181826280606073e0181802d806060eb6018185df806061cb2018182cd8060603ee01818008806060106018185e48060604fa018185da806061b5a01818341806061ab6018186d7806061b72018182d280606102a018184a080606050e0181807c806060a5e0181811e812a202bf0ce900afc04ac02bf00f300afc018c02bf048100afc121402bf0ccb00afc125402bf048b00afc123c02bf04a500afc1e9c02bf07a300afc1ea402bf04a700afc124402bf048d00afc121c02bf048300afc11fc02bf01a100afc133402bf015f00c0c1d6c03030e5900c0c16740303001100c0c020c03030bc900c0c09e403030bb500c0c203403030b1b00c0c36e4030304a900c0c0a0c0303023d00c0c336c1299015f82458057e091e015f826f8057e1c66015f85918057e103a015f85ee8057e0e36015f844c8057e0d2e015f82e88057e1a3a015f861f8057e0772094080aec33a402bb012b00aec03cc02bb006d00aec120402bb048500aec332c02bb049500aec122c02bb048f00aec129402bb07a700aec1e8c02bb07a900aec1e3c02bb079d00aec129c02bb049100aec123402bb048700aec38cc02bb0ce100aec1abc02bb01a900aec375402bb04c500aec133402bb094500aec0e7c02bb005b00aec0e0c02bb0b1100aec1d6c02bb0b0700aec396402bb000d00aec020c02bb000900aec2d3402bb0cb500aec1a3c02bb0a0500aec2fac1149014986748052600ba01498011805261d5a0149825280526002a0149823e80526090201498242805260f4e014983d1805260f3a0149876a80526094e0149873c8052609220149824680526090e014982418052608fe01498591805260d4201498736805261cde01498411805261d7601498263805260992014987388052603060149838b8052616660c9a8025c33a40097012b0025c0464009700f30025c0174009700230025c3ab4009700150025c11f4009704810025c121400970ccb0025c1254009704a70025c39e40097079d0025c21740097048b0025c123c009704a50025c1e9c009707a30025c1ea40097078f0025c3b540097025b0025c12440097048d0025c121c009704830025c11fc00970e330025c2c8c00970e1b0025c01240097004b00a4c13140293039f00a4c016c0293075b00a4c2efc02930e5900a4c30340293059b00a4c16740293001100a4c020c02930bc900a4c09f40293027900a4c2ed402930db900a4c1694029304a900a4c0a0c0293028700a4c200c0293023d00a4c178c0abd005b840e8016e17ba005b870181c6a00970b230025c39e40097025b0025c3ab4009704a50025c129c009700150025c11f4009704810025c12140097079d0025c217400970ce90025c0174009700490025c008c00970ed50025c386c009700f30025c018c00970ccb0025c12540097028f0025c1e1400970a1b0025c26ac0097048b0025c123c009707a70025c1e8c009707a90025c1e3c009704910025c1234009704870025c120c0097047f0025c38cc00970b930025c144c009709cd0025c32dc0097015f0025c13340097004b002dc1d6c00b70e59002dc303400b70011002dc020c00b70bc9002dc2ed400b70db9002dc12a400b70283002dc200c00b70c0b002dc08f400b70cdb04294012e1c66004b840e8012e0e36004b844c8012e10d6004b83358012e0022072a8024c11f4009304810024c12140093079d0024c12440093048d0024c121c009308230024c3aec13d5) (ReplayFast.packedGroup 3 0x980d580026098a0009826680026073e000981cb800260706000980c08002601020009800880026001a000980048030e010a00c385da8030e0b3600c382ce8030e04fa00c385838030e01a600c3824c8030e02ba00c385a48030e16de00c382648030e0d8200c386cc8030e018604c68069c286c01a709ab0069c07dc01a702390069c379c01a708910069c2b6401a7052f0069c1c5c01a7026d0069c321401a702810069c0a1c01a706ad0069c12a401a705210069c20a401a70a4f026a402061d5a0081825280206002a0081823e802060902008182428020619d20081803180206029200818025802061cf2008180af80206035a0081824880206091a008180d380206098a00818243802060356))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9823e80026090200098242800260f3a0009842e8002609160009824780026094a000983d3800260f46000983d4800260f0a0009876a80026132e000981478002609220009824680026090e000982418002608fe000985918002619d20009802f8002600c6000980368002601e600098083800260292000980258002602be000980d680026034e) (ReplayFast.packedGroup 0 0x2600460009875680026094e0009873c80026002a))))
def a2 : List (Nat × Nat) := [(4,0x358039018008002080f8060011), (36,0xd605d12aa07142200e406782f811c04f01800b8040011), (45,0x39f9abc2fc0fe07802000e006402a013c07c03b), (192,0x32e955438a11e04f01c009e04101f00ec06e011)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x575000ac050c002b06b5000ac054c002b07cd000ac26e4002b0015001ac264c006b0213001ac071c0af100158251800560a02001583438005616460015844580056084e0015824d800561c6600158378800560072001586668005600ca0015824e80056072e0015828a800561886001581fc8005609ea00158294800561482001582a58005604a20015869a8005605a60015809c800560e7202cc8006c310c001b07d70006c11f4001b06870006c120c001b0e350265400261c66000985c98002609220009824680026090e00098241800261cf20009875680026051e0009825380026132e0009876a80026002a0009823e80026090200098242800260f0a000983ce800261996000984d58002614360009842e80026092a000980048003604ba000d801a800360072000d801b800360992000d826380036001a004981458012617b200498712801261b1600498024801360cbe004d86fe801360c32004d86cc8252a00930ccb0024c125400930e330024c381400930d6304a540036002a000d824880036091a000d8243800360906000d800480036006e000d82638003608fa000d824080036090a000d824580036091e000d8719800360072000d849b80036006a000d8264800361cf2000d8756800360f3a000d82538003604ba000d870e800361996000d824a8003610ba000d876a80036051e000d83c2800361436000d84d5800360f52000d83c780036132e000d825280036001a004986d3801261b3200498262801260952004981cf80126073a004986878012600d60049803680126020e0049808c8012602560049802d801261aae00498266801260706004980118012609320049847e8012612220049858381812004702390011c39d41121000d800a800360922000d824680036090e000d8241800360012000d801b80036098e000d8719800360072000d840e80036006a000d82648003604ba000d875680036094e000d873c8003608fa000d824080036090a000d83ce8003610ba000d824580036091e000d83d1800360f1e000d82528003608fe000d8621800361646000d844b80036001a002386ab8008e16ee002386c58008e099a002382628008e166a0023838a8008e1a26002383dd8008e00c60c448006c3ab4001b04a50006c0054001b047d0006c1204001b04850006c1e8c001b0e330006c310c001b00090006c00e4001b08970006c1a84001b04a70006c39e4001b079d0006c2174001b00350006c096c001b04910006c1234001b04870006c00dc001b09eb0006c120c001b04c70006c122c001b048f0006c24dc001b081d0006c1324001b025d0006c3874001b0ccb0006c1254001b07a90006c1e3c001b0ed50006c265c001b047f0006c126c001b066b0006c0034004707150011c008c009302e10024c3004009304730024c301c009301630024c049c009308e5023b4008e18860023838a8008e1c660023844b8008e103a002382538008e094a002381478008e1646002382898008e00b6002382bd8008e024e002385dc8008e1c0e07128006c1204001b04850006c122c001b048f0006c38cc001b09370006c126c001b04910006c1234001b04870006c1e74001b04a70006c3874001b0ccb0006c1254001b07a90006c1e3c001b04a50006c096c001b01a50006c06a4001b0bc10006c2ffc001b06ff0006c3494001b012b002d400261d5a0009800a8002608fa0009824080026090a000983ce800261daa0009814780026094e000983c2800261436000984d580026094a000983d3800260f1e0009873c80026092200098246800261c6600098011800260012000d8145800361bce000d844880036001a004987788012617560049871280126035a00498262801261b46004981cf80126091a0049824380126099a004981cb801260902004982428012609160049824780126094a004982418012608fe004986888012600c6004986548012603020049809a80126026600498024801360022004d8735801360952004d86428126200930bb50024c21bc00930c850254400360046000d876a800361d5a000d825380036002a000d823e800360902000d8242800360f0a000d84d5800360f3a000d8147800361436000d8004800360516000d84488003615be000d866580036092a000d873c800361c66000d85f8800361456000d80fb80036085e000d8142800361006000d84cc8003603d6000d8544800361dbe000d870f800361c5a000d83d78003603ae000d84d68003608de07828004c008c00130ead0004c129c00130e790004c00540013047d0004c1204001304850004c1e740013085d0004c3b540013028f0004c1e1400130a1b0004c26ac0013048b0004c123c001304a50004c1e9c0013028d0004c096c001304910004c1234001304870004c120c0013047f0004c38cc00130b230004c0024001b02630006c386c001b000d0024c275c00930b610024c0124009b004b0026c2264009b0bb50026c21bc009b04a90026c0e8c009b039d0026c0f54009b0d0d0026c0174009b00f30026c041c009b01190026c3034009b00850026c3774009b05930026c19b4009b06c10026c01dc0e51004b81318012e0902004b82438012e009a004b80288012e098a004b86568133200930ead0024c00540093047d0024c1204009304850024c1e1400930ed50024c129c009300090024c098c009300230024c003400930b610024c275c00930ccb0024c125400930e790024c1e740093085d0024c12940093025b0024c38cc00930b230024c3b2c009300490025c22740097070f0025c01740097039d0025c0e8c1a19000d824880036091a000d873c800361d5a000d825380036002a000d823e800360902000d8242800360f0a000d83ce800361daa000d84d580036051e000d850d80036001a004b81318012e1c36004b86658012e092a004b82438012e1c66004b838d8012e1d96004b87688012e1d9a004b82668012e195a04c48006c098c001b04810006c121c001b00530006c013c001b04cd0006c32b40989) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x803000ac175c002b0a43000ac02f4002b06e7000ac310c002b0b23000ac0054006b0273001ac2654006b0c31001ac34d4006b0dab001ac16cc006b0b99001ac191c006b0271001ac09b4006b0249001ac11fc006b0581001ac00d4006f0713001bc3734006f02d5001bc06ec006f0e39001bc3a3c0c8900358323800d61886003583eb800d6094600358280800d60d0e00358591800d6111600358213800d6199a00358079800d600ca0035824e800d6072e0035828a800d6093e00358719800d60de2003585c9800d60286003582a5800d604860035832c800d6059a00358722800d6142e003586ec81912002b0861000ac175c002b0a43000ac1b54002b04a3000ac127c002b0b93000ac2314002b) (ReplayFast.packedGroup 2 0xd6188600358323800d6058a0035823f800d61c720e90800ac1404002b000d000ac121c002b0505000ac127c002b0e33000ac1bc4002b0039000ac3354002b049d000ac0e5c002b0ccd000ac03cc002b012b000ac1f24002b0687000ac126c002b06d5000ac023c002b0e99000ac3564002b))))
def a3 : List (Nat × Nat) := [(4,0x6b00720300082011), (6,0xe066360e203f81c00c00570270082011), (10,0x6b10e203f81c00cf06002b813e09c0420200082011), (17,0x358197438a0ff07e83841bc0d005802b415209d), (26,0x1c0c38814107f030015c09e04e02000c204e02080b8024011), (37,0xcbc5f90e283901bc0d4068033c15e09d042010407e01f)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc380338030e01e600c380958030e094600c382808030e0d0e00c385918030e111600c382138030e0daa00c380478030e093e00c3866a8030e0f9200c3824d8030e1d3200c386ac8030e100600c3800a8030e006a00c383738030e0bae00c382918030e092e00c381ee8030e148600c380408030e009a00c380248030e010a00c3823f8030e090600c382438030e132e00c3805e8030e094200c386218030e1c9200c3814c8030e1d1e00c386e68030e0c8a00c381638030e0d8e00c387468030e132200c380c88030e031a00c38103820fa010b05d70042c290c010b05010042c1a1c010b049b0042c1454010b04a30042c1284010b049d0042c1bac010b0e9d0042c0fdc010b06fb0042c1924010b04130042c192c010b0b310042c0944010b0e150042c27cc010b00c903a7401361016004d825180136093e004d85c9801360282004d8026802160aea008584ca80216135e0085829e8021602a6008580a58264a010304a30040c1404010306870040c2c8c0103088b0040c109c0103049b0040c3334010300bd0040c1414010305150040c14a4010303fd0040c36ac010305b30040c104c010302710040c09b4010303e5033d401360946004d8213801360512004d8719801361cfa0e80801ac0024006b0015001ac1414006b049f001ac1404006b0e33001ac1bc4006b0039001ac3354006b049d001ac0e5c006b0ccd001ac03cc006b012b001ac1f24006b0687001ac126c006b06d5001ac023c006b0e99001ac3564006b0803001ac175c006b0a43001ac128c006b0b23001ac222c006b0427001ac018c006b0985001ac259c006b0515001ac1b9c006b0c43001ac00d4009b004d0040c01dc010305db0040c104c010302510040c2004010306730040c0204010b085f0042c1f7c010b062d0042c1cfc0ba5008182828020600120081836a802061c660081837880206011e0081801c802060a0200818343802060936008184b38020616460081824e80206072e008184c280206199a008182eb80206093e0081866a8020601e600818095802060f920081874c802061ab2008185218020609460081844580206084e0081828a8020610060081801a80206009a0081800a8020600ee008182ed8020608260081812880206100200818339802061b5600818138802060dce008180248020608fe0081824180206090e0081805e8020618860081872480206053200818747802061b9a0081832280206058e00818363802060de60990803bc265c00ef0977003bc202c00ef0803003bc128c00ef0009003bc140400ef0687003bc2c8c00ef088b003bc109c00ef049f003bc38cc00ef0b93003bc3a7400ef0563003bc28f400ef09c5003bc05ac00ef016d003bc3a2c1321004d85c9801360a86004d800480136002a004d828280136093e004d8280801361c66004d8378801360072004d866a80136093a004d81cb80136199a004d8079801360256004d83e4801360d0e004d824d801360daa004d8047801361d32004d86ac801361006004d82eb801361646004d844580136017a004d8031801360dce004d86218013604d2004d8741801360a52004d86d5801360b66004d85cc8013604e2004d8136801360492004d82c080136009a0077842f801de0fbe00778316801de0e7e05d28026c1404009b06e70026c38cc009b06f10026c00e4009b0ccd0026c0124009b047f0026c120c009b04870026c023c009b00bd0026c310c009b0b230026c3924009b02990026c3a3c009b0dcd0026c1914009b01bb01634012618860049871c801261c920714801ac0024006b0015001ac265c006b080b001ac1414006b049f001ac1404006b0e33001ac1bc4006b0039001ac3354006b049d001ac0e5c006b0ccd001ac03cc006b012b001ac1f24006b0687001ac126c006b06d5001ac023c006b0e99001ac3564006b0803001ac175c006b0a43001ac128c006b0b23001ac222c006b0427001ac0a24006b00bd001ac0194006b0515001ac148c006b0497001ac310c006b0049001ac09a4006b0e7d001ac14a4006b00350026c30c4009b0dab0026c16cc009b0b990026c121c009b07790026c09c4009b026d0026c0924009b05810026c104c009b0afd0026c2e5c009b06450026c3764009b0d810026c19e4009b029d0026c258405350049825180126084e0049825080126093e004987198012617260049848b80126132a004982ba8012617b60049845b83a02006b0483001ac11fc006b0505001ac127c006b0501001ac38cc006b06f1001ac00e4006b0cd5001ac1274006b0397001ac3334006b00f3001ac04ac006b07c9001ac1a1c006b049b001ac023c006b0e99001ac3564006b0c43001ac1f5c006b0b23001ac222c006b0289001ac02f4006b006d001ac148c006b0497001ac39f4006b0529001ac1c4c006b096b001ac39fc006b0257071b400560a0a0015824f800560a0200158719800560de20015801c8005619aa0015824e80056072e001586668005601e600158095800560f92001583438005609360015836a80056011e0015874c800561ab200158401800560bae00158521800561886001583eb8005608fa001582518005616460015844580056084e0015805e800560dce0015800680056090e0015801b800560c8e0015801a8005608fe0015800a801261c720049802480136132a004d8026801de0e2600778747801de1b9a00778322801de05aa00778391801de1326007780a9801de044a07c28026c1454009b049f0026c310c009b01430026c1c9c009b0cd90026c0b34009b0ea3032240126094600498280801260d0e0049859180126111600498213801260936004986668012600ce0049803280126093a004981cb801260a0a004984b3801260a2a00498719801260de2004983758012618860049851f801260a52004981fe8012605a2004986d6801261b5e0049820980126111e0049820080b32006f0501001bc1a1c006f049b001bc38cc006f06f1001bc00e4006f0ccd001bc03cc006f04a1001bc25b417ad) (ReplayFast.packedGroup 3 0x4d840a801360dea004d8278801360752004d808a819d2006b05d7001ac128c006b0009001ac1404006b0687001ac2c8c006b088b001ac109c006b049b001ac38cc006b06f1001ac00e4006b0ccd001ac04ac006b00f3001ac019c006b0065001ac018c006b005f001ac1274006b0397001ac3354006b0505001ac127c006b0523001ac125c006b07c9001ac1b9c006b0c43001ac1b54006b008f001ac3a64006b0d59001ac290c006b0803001ac0054006b00350026c0f74009b00810026c0134010b00490042c0214018700c30064c217c019307df0064c18b401930a0d0064c02a40193073f02e94030e001200c387198030e0de200c3801c8030e0a0a00c3824e8030e072e00c386668030e00ca))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x47d001bc38cc006f06f1001bc1b54006f008f001bc1404006f0687001bc126c006f0039001bc3334006f00bd001bc0034006f00370040c0b5c010304870040c0294171d004d8280801360d0e004d824d801361116004d825080136093a004d83e4801360dd6004d85f0801361a8e004d82718013601f6004d8576801360a9e004d82e78013607b2) (ReplayFast.packedGroup 0 0x6f0c43001bc1f5c006f))))
def a4 : List (Nat × Nat) := [(10,0x1ac43880fe070033c1800ae04e0200082011), (26,0x3880fe072038019e0c004e0200082011), (27,0x1ac43880fe07003381800ae04e0200082011), (36,0xe065d20e2050418009e04e02000fe0610270104024011), (38,0x35887102fc17807f03901c208003880f8070020), (59,0x7101fc0f9072033c1800af04c8210082011)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7784cb801de1d520077803b803660ce600d984008036604a200d983fd80366189600d986078036613e600d981fd803660b3a00d9842e80366139a00d9813c803660ac600d982f780366136600d982b3803661d4e00d980bc803660a8a00d981f38272200ef00d9003bc00a400ef080b003bc002400ef0501003bc1a1c00ef0505003bc38cc00ef06f1003bc00e400ef0cd5003bc127400ef0397003bc333400ef00f3003bc04ac00ef07c9003bc126c00ef0b23003bc013400ef06d5003bc023c00ef0e99003bc12a400ef0803003bc128400ef0085003bc290c00ef0035003bc128c00ef088b003bc109c00ef00bd003bc145400ef049f003bc2e4c00ef0dab003bc16cc00ef0b99003bc09c400ef026d003bc092400ef0413003bc01dc0267056b0099c15fc026705710099c053c0267018d0099c0f7c0267085b0099c05ac138900778251801de001200778280801de0d0e00778591801de111600778213801de0a2a00778401801de08260077824f801de101600778754801de1d3a0077803b804ce161a01338648804ce07be013384c9804ce02a2057c806cc002401b30501006cc1a1c01b30505006cc38cc01b306f1006cc00e401b30cd5006cc127401b30397006cc333401b300f3006cc04ac01b307c9006cc126c01b30b23006cc013401b306d5006cc023c01b30e99006cc12a401b30035006cc222c01b30985006cc259c01b304a3006cc127c01b300d90099c09cc026706730099c14a4026708010099c034c026702510099c0fec181d00d9801a80366094600d980a680366005200d9824f80366001200d98280803660d0e00d98282803661c6600d9837880366007200d9866a80366093a00d981cb80366199a00d9807980366025600d983e480366093600d9859180366009a00d9836a80366011e00d9874c80366095200d98401803660a2a00d9825080366010a00d9852180366101600d9875480366111600d98213803661b5600d985cc8036604e200d9812480366082600d9874b803660afa00d981ef8177a005300090014c1404005306870014c141400530e330014c1bc4005300390014c33540053049d0014c0e5c00530ccd0014c03cc0053012b0014c1f240053049b0014c2c8c0053004d0014c1b540053008f0014c3a64005304a90014c200c005300350014c222c005300bd0014c01a40053005f0014c2614005309670014c128c0053049f0014c0364005301330014c19cc005300a30014c02a4005308010014c0944005307fb0014c312c005309f30014c376c005302a90014c167400530dcd0014c25bc005306f90014c00a4027f0307009fc0c14027f0243009fc0bec027f05f1053d404ce001201338280804ce0d0e01338282804ce1c6601338378804ce00720133866a804ce093a013381cb804ce199a01338079804ce0256013383e4804ce093601338591804ce009a0133836a804ce011e0133874c804ce095201338401804ce11160133805e804ce00c601338374804ce0dce0133869a804ce0ffa013385cc804ce0c8e01338124804ce08fe0133808a804ce0fb2013383e7804ce08f60133842f804ce027201338182804ce018601338099804fe060e013f86e681c5a027304a3009cc140402730687009cc2c8c0273088b009cc109c02730e33009cc1bc402730039009cc3334027300f3009cc14540273049f009cc376402730ea30722404ce164601338004804ce1c6601338378804ce007201338666804ce00c601338095804ce0a0201338343804ce093601338282804ce19aa0133824e804ce072e01338026804ce0daa01338047804ce017a013383fe804ce022a0133869a804ce186201338079804ce0f920133874c804ce095201338401804ce1116013385c9804ce01860133850b804ce060e0133839b80bea022b08d7008ac18940ce900d98004803660a0200d98343803660a0a00d98719803660de200d9801c8036619aa00d9824e80366072e00d986668036601e600d98095803660f9200d9824d80366164600d98026803660daa00d98047803661d3200d9825480366006a00d9844580366130a00d984b380366094600d9824f80366019200d98139803660ce600d9829480366100200d9812880366181e00d981fd8034e094600d380a68034e0ff200d3824f8034e10c200d384a88034e101200d380a58034e132600d381128034e03e200d380e981b0a019300350064c128c0193014d0064c27640193024f0064c0024019305010064c1a1c019305050064c38cc019306f10064c00e401930cd50064c1274019303970064c3334019300f30064c04ac019307c90064c126c01930b230064c0134019306d50064c023c01930e990064c12a4019308030064c222c019304270064c02f4019300670064c0174019305150064c12840193049f0064c1bac01930c310064c34d401930dab0064c16cc01930b990064c1fec019306470064c09c4019302490064c15f4019302450064c162c01930e150064c0064019302ad0064c390c0193013f0064c3914019307370159400d6001200358280800d61c6600358378800d600720035824e800d6094200358282800d6199a00358079800d6025600358343800d6093600358591800d619aa003581cb800d6009a0035836a800d6011e00358042800d60f920035874c800d611160035805e800d600ca0035802f800d6130a003584b3800d6093e00358373800d61886003583eb800d6006a00c986ac80326100600c9801b8032604b600c9832180326091a00c9824380326090600c9823f803261c7200c9802480326010200c98173803261d0a00c98151803261b9a00c9817580326018600c9833980326012e00c9837c80326100200c9831380326048600c98128803260db602ce8061c3334018700bd0061c1414018704a30061c127c01870b230061c36ac018705b30061c09c40187026d0061c1bcc0187072104c84021601ba00858052802160f960de28040c38cc010306f10040c00e401030ccd0040c03cc01030dd90040c3a8c1749) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x88b003bc02f400ef0065003bc017c00ef0985003bc259c00ef04a3003bc127c00ef04cb003bc11f400ef0a11003bc392400ef07d9003bc390c00ef09d9003bc032400ef0dcd003bc3a3c00ef0673003bc18a400ef033d003bc200400ef0097003bc1be400ef01fb003bc1bcc00ef0251003bc365c00ef0243003bc17c4132100298004800a60a0200298343800a60a0a00298719800a60de20029801c800a619aa0029824e800a6072e00298666800a601e600298095800a60f920029824d800a6164600298026800a60daa00298047800a61d3200298254800a6100600298250800a6010a00298521800a6006a002984c2800a612ce0029828a800a609460029824f800a6172600298014801de1016) (ReplayFast.packedGroup 2 0x3bc00d400ef0009003bc140400ef0e33003bc1bc400ef0039003bc127400ef04a1003bc141400ef0ccd003bc03cc00ef012b003bc1a1c00ef049b003bc2c8c00ef0cd5003bc0e5c00ef004d003bc1b5400ef008f003bc021400ef0029003bc190c00ef048d003bc121c00ef0483003bc391c00ef07c9003bc3a6400ef04a9003bc200c00ef))))
def a5 : List (Nat × Nat) := [(20,0xe203f81c80cf0600200082011), (26,0xe203f81c80c004e0200082011), (59,0x6870e203f81c80c00570200082011), (64,0x1ac4c6c5d12aa07101fc061024810405c011), (66,0x7030bf05c010007f03881840a004f01f00ec06e030), (97,0x3880fd07c83d01c80cd064830010006102f0140082030), (105,0xe203f41bc0d4067827c13a084), (138,0x6b10e205f823c08003f815004001f), (156,0x35897e8ba25540e203f81e80940308124082011)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x778375801de160200778100801de00ee00c9814080326018600c9811b803260be600c984e380326093200c981438032604ee07f28061c1a1c018704a90061c3a6c018705210539401de09460077803b8030e029a00c384ec8030e084a00c381008030e160200c384ce8030e1c6600c380048030e0de200c3801c8030e199a00c386cf8030e0daa00c380478030e0fea00c3808c8030e01e600c3802f8030e093a00c381cb8030e19aa00c384b38030e094200c3824f8030e0a0200c383438030e0dd600c385918030e010200c3811b8030e0be600c384e38030e162e00c3824c8030e050e00c3813b8030e1aee00c383708030e09d200c383728030e013a00c383f98030e0dde00c383a38030e04e200c3833a8030e0ca200c381ca8030e08ba00c3806a8030e012e00c382e48030e132600c381598030e086e00c3845880ab2010304250040c3a6c010305730040c0204018702190061c07c4018701f904c94025e133a009783788025e0daa009780478025e0fea009782518025e093e009782808025e0d0e009783758025e01020097811b8025e138e009784c68025e09320097813c8025e10ae04588040c1a1c010304a90040c3a6c010305730040c29cc010309550040c09f4161100778100801de1602007784ce801de1c6600778004801de0de20077801c801de199a007786cf801de0daa00778047801de023200778079801de00be0077824e801de072e007784c2801de12ce00778251801de09420077824f801de0a0200778343801de0dd600778621801de164600778040801de072a007781c9801de0502007786e1801de10020077803b8025e006a0097811b8025e138e0097858b8025e09320097813b8025e0dca0097808b8025e08ba009781d88025e110a009782798025e0cea009783288025e04f2009782e48025e1326009784c68025e03d2029e801ac310c006b07d7001ac38cc006b0009001ac1bc4006b0039001ac3334006b0d9f001ac1b54006b008f001ac1fd4006b00f3001ac02f4006b005f001ac1274006b0397001ac3354006b0505001ac128c006b049f001ac1bac006b0501001ac2c8c006b0d59001ac2df4006b0e9b001ac00d4012f0219004bc29cc012f0271004bc02fc012f05c7004bc221c012f059d004bc18bc012f00db004bc191c012f029f004bc39ec05a500818100802061602008184ce802061c6600818004802060de20081801c80206199a0081808c8020612ce00818280802060d0e008183758020601020097811b8025e0be6009784e38025e0932009781438025e04ee07f28040c38cc010300090040c1bc4010300390040c333401030d9f0040c1fd40103049d0040c0e5c01030cd50040c1414010304a30040c127c010306eb0040c140401030d590040c3a6c010305210539401de1c6600778004801de0de20077801c801de199a007786cf801de0daa00778047801de017a00778591801de0b6600778136801de0a0a007786d5801de04e200778100801de1602007784ce801de01e60077824f801de0a0200778343801de006a0077811b801de138e007784c6801de09320077813c801de10ae0458801ac0024006b0e33001ac1bc4006b0039001ac3334006b0d9f001ac1b54006b07f5001ac03cc006b049d001ac0e5c006b0cd5001ac1414006b04a3001ac127c006b06eb001ac1404006b0d59001ac3a6c006b0573001ac29cc006b0427001ac2554006b027d0584400a61c6600298004800a60de20029801c800a6199a00298095800a601e600298032800a600be0029824e800a6072e0029866a800a60a0a002984c2800a612ce00298250800a6093e00298280800a60d0e002983e4800a60dd200298373800a616460029824d800a6009a0029836a800a6011e0029874c800a6010a0029801a800a6095200298401800a6005200778321801de091a00778243801de09060077823f801de1c8e0077803b80206003200818061802060ce600818054802061002008183ec802060f9e008181288020608f6008186258020610be008181558020601020097804b803260df200c98189803260c4e00c98121803260db604c68061c0064018700090061c140401870e330061c1bc4018700390061c1274018704a10061c141401870ccd0061c03cc0187012b0061c1a1c0187049b0061c2c8c01870cd50061c0e5c0187004d0061c1b540187008f0061c0214018700290061c190c0187048d0061c121c018704830061c11fc018707c90061c3a64018704a90061c200c0187088b0061c02f4018700670061c018c0187005d0061c1ba4018706e70061c30c4018707fd0061c2e64018707cb0061c0454018702490061c09fc018707d90061c1f3c0187047b0061c217c018701390061c0c4c018700c30064c0c5c01930737074440066001200198280800660d0e00198282800661c66001983788006600720019866a80066093a001981cb80066199a00198079800660256001983e48006609360019859180066009a0019836a80066011e0019874c8006609520019840180066006a001982518006611160019821380066130a001984b380066093e001980a680066003200c98139803260ce600c9829480326100200c98128803260ff600c986078032613e600c981fd803260b3600c984328032604fa00c9841680326101200c980ab80326029600c982aa80326044a0992800cc00d4003304a3000cc0534003309d9000cc00a400330009000cc140400330687000cc141400330e33000cc1bc400330039000cc33540033049d000cc0e5c00330ccd000cc03cc0033012b000cc1f240033049b000cc2c8c0033004d000cc1b540033008f000cc3a64003304a9000cc200c003304a1000cc021400330a43000cc222c00330427000cc02f400330067000cc017400330515000cc1bac00330c31000cc36ac003305b3000cc2e64003307cb000cc1fec00330271000cc09240033027f000cc104c0033057d000cc0914003303df000cc162c00330e15000cc21dc003300190064c05fc055d) (ReplayFast.packedGroup 3 0xd581cb8035619aa00d5825180356093e00d58280803560d0e00d5837580356188600d5825480356019200d581398035611b200d5874d80356018600d585398035607b200d5805f80356143200d582ce8035601b600d5804080b12019304a30064c33340193049d0064c128401930e330064c367c019306d50064c1404019306870064c12a401930ba70064c109c019300f30064c02f40193006d0064c1414019306f10064c2c8c01930dab0064c2064019302710064c262c019309550064c284c0193027d022c401de133a00778719801de001200778378801de007200778666801de1b3e007783fa801de02320077824e801de072e0077866a801de12ce00778251801de093e00778280801de0d0e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x397006cc141401b30985006cc127c01b306f1006cc1bac01b30b23006cc36ac01b307fd006cc16cc01b3009d006cc09b401b30675006cc263401b303ad006cc09e401b3059d006cc116401b304ed03714035600ee00d584ce803561c6600d58004803560de200d5801c80356199a00d586cf803560daa00d58047803560fea00d5807980356093a) (ReplayFast.packedGroup 1 0x1b30501006cc1a1c01b309ed006cc126401b30ccd006cc38cc01b30d9f006cc1b5401b300f3006cc02f401b3006b006cc127401b3))))
def a6 : List (Nat × Nat) := [(12,0x1c407f03901800af04f8200082011), (20,0x34387101fc0e40600200082011), (26,0xe204041fe0f807a03b81c80de06002b813e09c0400150082011), (59,0x3880ff072033c1800ae04f8200082011), (64,0x3ab1c0c2f017008083fc1f00f407803b81c80e006f030017c0bb05b827410007103080e0060011), (75,0x35887102f017008083fc1e80f007203801bc0dc06c033c1800bc04000e0060011), (97,0x1d58e0617807f83e01e00ee07203801bc0c005f02ec16e08003a01c4070037), (100,0x1ac43880ff07c03d018008002f0140082030), (106,0x7101fe0f807a039019e0c00570200082011), (108,0x1ac43880ff07c83d018008002f0140082030)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9383eb8024e08fa009387198024e0de20093801c8024e199a009386cf8024e0daa009380478024e0fea0093805e8024e0a2a0093824f8024e093a009385918024e0ffa009382d98024e162a0093833a8024e090e009385cd8024e012600af8241802be099600af8129802be08fe00af8465802be0fd601888016c0a04005b04110016c102c005b040f0016c1034005b00770016c38cc005b00090016c1bc4005b00390016c3334005b0d9f0016c1b54005b008f0016c1fd4005b00f30016c02f4005b006d0016c01a4005b005f0016c1274005b03970016c3354005b05050016c259c005b05150016c128c005b04a10016c127c005b05010016c1a1c005b06eb0016c2c8c005b04a90016c2e9c005b05210016c0884005b0a730016c02bc005b002d0099c09cc026705cb0099c3a6c0267053f0099c09fc026702330099c1f2c026707430099c1e940267059b0099c16740267093b0099c262c0267098f0099c2e44026706750099c2e040267024d0099c00ec026701010099c06640267057d0099c1ffc0267084f0099c39040267017d0099c0acc0267095b0193400b60a02002d8343800b60952002d8719800b60de2002d801c800b6199a002d86cf800b60daa002d8047800b601e6002d805e800b600da002d8031800b6093a002d81cb800b619aa002d8282800b6093e002d8591800b61b56002d83fe800b60b66002d840c800b6005a0133804c804ce1316013381da804ce1c8601338509804ce1ad20133801d816a2015f0e330057c0024015f06f10057c1404015f06870057c12a4015f06eb0057c127c015f0cd50057c1274015f03970057c1484015f0a730057c128c015f00390057c3334015f04a10057c367c015f06d50057c2e9c015f02210057c03cc015f0b7d0057c01dc015f008f0057c1fd4015f00bd0057c01b4015f00690057c1414015f09670057c1454015f0c430057c2c8c015f07d70057c00b4015f02730057c172c015f0e9b0057c09fc015f07cb0057c1d0c015f059b0057c371c015f059d0057c24ec015f07570057c09e4015f027b0057c262c015f098f0057c1124015f0b810057c0934015f02d30057c0b34015f02d10057c0664015f095f029d400b608fa002d8251800b61c66002d8378800b60072002d8666800b6093a002d8250800b61b3e002d836a800b60a02002d8343800b60952002d85d3800b60442002d8047800b60fea002d8079800b6017a002d8036800b600ce002d802e800b619aa002d8282800b60a2a002d8591800b61b56002d83fe800b61032002d8138800b6162a002d84c5800b61c6e002d8243800b61426002d849d800b604ae002d8241800b60996002d82ce800b608b2002d8272800b60332002d8264800b6005a00af813e802be117200af81228164a006b0029001ac01dc006b0e33001ac0024006b06f1001ac00e4006b0ccd001ac367c006b06d5001ac023c006b07f5001ac0464006b00f3001ac02f4006b006d001ac01ac006b005f001ac1274006b0397001ac1414006b0967001ac128c006b04a1001ac127c006b0501001ac1a1c006b06eb001ac310c006b0b23001ac00d4015f09ed0057c0834015f00d90057c1264015f02730057c35dc015f01170057c09fc015f05590057c0a1c015f02290057c0644015f00db0057c1b84015f04e90057c2644015f06fd0057c12e4015f04f30057c09dc015f06290057c12c4015f07470057c1b94015f07f30057c262c015f032f0057c09c4015f00af0099c0e54026706750099c22c40267072d0099c0fd40569011782808045e0d0e011784f68045e09320117824f8045e0dd6011783998045e0b360117813c8045e0dc6011784c68045e1072011781368045e075e011782d88045e013e011781d8819d201b706eb006dc140401b70287006dc08a401b706e1006dc13a401b70991006dc1bf401b70277006dc0b5c01b706e3006dc13cc0b350035803b800d61c6600358004800d60de20035801c800d6199a003586cf800d60daa00358047800d60fea00358079800d6017a00358036800d6093a003581cb800d619aa00358282800d6094600358250800d6093e00358280800d60d0e00358375800d6188600358591800d6095200358064800d6174e00358139800d601aa0035813f800d611b20035874d800d6018600358040800d614e6003581ec800d6006a00db85f58036e143202c8806ac128c01ab0427006ac140401ab0687006ac12a401ab059b006ac167401ab027d006ac284c01ab0955006ac262c01ab0271006ac16c401ab009503fb400d6001200358719800d60de20035801c800d6199a003586cf800d60daa00358047800d6019200358139800d60a0200358343800d60952003583fa800d6093a003581cb800d619aa00358251800d6093e00358375800d611b200358061800d607b20034803bc38cc00ef0009003bc1bc400ef0039003bc333400ef0d9f003bc1fd400ef0119003bc335400ef0967003bc128c00ef04a1003bc127c00ef049d003bc140400ef0687003bc1bac00ef0077006ac0a0401ab0097006ac114c01ab020d006ac115401ab0499006ac268c01ab09db006ac271c01ab0287006ac09dc0fe5009781408025e133a0097836a8025e072e009782808025e0d0e009787198025e0de2009783758025e0952009780618025e174e0097822b8268a00ef0077004bc2674012f0e33004bc0024012f06f1004bc00e4012f0ccd004bc367c012f06d5004bc023c012f07f5004bc0464012f00f3004bc1274012f0397004bc3354012f0967004bc128c012f04a1004bc127c012f0501004bc1a1c012f06eb004bc310c012f0b23004bc0354012f09ed004bc0834012f0499004bc35dc012f00d9004bc09cc012f0c3d004bc1564012f09c7004bc0a1c012f022b004bc062c012f0191004bc09dc012f07f3004bc1b84012f04e9004bc1d1c012f06e3004bc1b94012f045d004bc2864012f04f3004bc1cc4012f0271004bc0b14012f02ff004bc0c1c012f0651004bc025c01b708b1006dc10dc1325) (ReplayFast.packedGroup 3 0x56b006dc051401b7085b006dc090401b7013d006dc2fe401b70307006dc30fc068500af81f8802be108a00af82ad802be089a00af8427802be116204708049c127c0127020d0049c38cc012706f10049c00e401270ccd0049c367c012706d50049c023c012707f50049c0464012700f30049c02f40127006b0049c01a40127049d0049c0e5c012705050049c259c012704a30049c1284012706eb0049c140401270c430049c2c8c012700930057c09cc015f00db0057c2114015f027f0057c1f2c015f07330057c1d54015f059b0057c1db4015f06ef0057c0334015f08390057c0ebc015f06750057c1aa4015f06e10057c010c015f073d0057c0b4c015f02cd0057c0b44015f0725014f4024e1886))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5d006dc141401b70515006dc128c01b7049d006dc1ba401b706e7006dc2e4c01b70b23006dc36ac01b707fd006dc09c401b70b15006dc12d401b70675006dc121c01b70639006dc2e6c01b70483006dc08ac01b70151006dc094c01b7047f006dc066401b7057f006dc15f401b70189006dc0fc401b70245006dc164c01b700af006dc268401b7) (ReplayFast.packedGroup 1 0x1b7049f006dc083401b70e33006dc1bc401b70039006dc333401b70d9f006dc1b5401b7008f006dc1fd401b700bd006dc018c01b7))))
def a7 : List (Nat × Nat) := [(22,0x3880ff07c03d41c80c00570200082011), (26,0x6870e203d01c80c00570200082011), (59,0x1c407f839019e0c00570200082011), (73,0x1ac43880ff07c839019c0b8057027010007d0350168082011), (75,0x6b10bc05041fe0f807a83901c00cf06002f81760b70400104076037), (87,0x1fe0fa07c83781b80db06702f815c0ab04e826812808d), (106,0x6b10e205c02c013a07f83f41f00f404001c40dc06102800f8060020), (109,0xd621c407f83e41a80ce06002f01700ae04e825010005e02d0130082011), (139,0xd621c40b8058026c0ff07c83d010007103701840be05001f00e0060020)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x39001ac1204006b047d001ac310c006b07d7001ac1414006b049d001ac0e5c006b0ccd001ac0184006b0063001ac0174006b005f001ac2844006b0e0d001ac1b54006b008f001ac3354006b04a3001ac1284006b049f001ac1404006b0687001ac1bac006b04a9001ac2e9c006b0035001dc0a0400770457001dc030c00770273001dc275400770e95001dc393c12c500358719800d6001200358378800d6007200358666800d6093a00358250800d6005200358245800d6090a00358240800d608fa00358621800d60fae00358282800d6072e00358030800d600c60035802e800d600be00358508800d61c1a0035836a800d60a0200358343800d60952003585d3800d6003200358016800d60c66003584da800d60fea00358047800d601e60035866a800d609460035824f800d60dd600358064800d604e600358040828ca005b00190016c38cc005b00090016c1bc4005b00390016c00a4005b048b0016c1214005b04810016c11f4005b0c430016c1f5c005b05050016c1274005b03970016c3334005b00610016c018c005b005d0016c017c005b0a110016c3834005b06d50016c023c005b00690016c0194005b04a10016c127c005b05010016c1a1c005b06eb0016c2c8c005b0e3b0016c2e7c005b0e4b0016c1f64005b0e430016c18f4005b063f0016c311c005b0e8f0016c105c005b04a90016c18c4005b09ed0016c0834005b02050016c19c4005b079b0726400661c6600198004800660de20019801c8006600520019824580066090a001982408006608fa00198621800660fae0019828280066093a001981cb80066199a001980308006600c60019802e8006600be00198508800661c1a0019836a80066011e0019824480066090e001982418006602560019807980066094200198280800660d0e0019824d800661c8e00198042800660c660019874880066003207d88014c38cc005300090014c1bc4005300390014c3334005301190014c259c005304a30014c12840053049f0014c1404005306870014c00a4005b07f50016c367c005b06d50016c023c005b002d001ac26d4006b0035001dc10340077040b001dc0a040077003b0022c114c008b020d0022c1154008b0e9f0022c1264008b072f0022c010c008b02730022c1564008b02870022c08ac008b06e10022c18e40969004386668010e1c66004386cf8010e0daa0043808c8010e0942004383978010e136a004383fa8010e017a004380318010e0a0a004384b38010e09460043824e8010e0de2004383758010e0a02004385918010e0ffa0043858a8010e096a0043833a8010e090e0043831c8010e1736004382418010e0456004381298010e108a004384d38010e1312004384198010e13220043813b8010e0e8e004383f98010e0992004380228010e0c4209d4801dc00d400770281001dc00a40077002d001dc26d400770e33001dc0024007706f1001dc00e400770ccd001dc367c007706d5001dc023c007707f5001dc03cc007700bd001dc01b400770065001dc018c0077049d001dc0e5c00770cd5001dc1414007704a3001dc12840077049f001dc140400770687001dc1bac00770b23001dc12a400770097001dc030c00770ba7001dc148400770273001dc115c00770a73001dc1ff4007705b3001dc2064007709a1001dc2c5400770099001dc02440077098b001dc121c0077062f001dc312400770a13001dc120c0077043f001dc16a4007708a1001dc00ec00870c930021c131c008704690721400d6005200358016800d6136a00358719800d6001200358378800d6007200358666800d61b3e0035836a800d6011e003583fa800d6023200358079800d6017a00358036800d600d60035802e800d6093a003581cb800d60a0a003584b3800d6094600358250800d6093e00358280800d60d0e00358375800d60dd200358621800d616460035801a8010e13da004381068010e01b20043824c8010e04e60043808b8010e0ab2004381438010e0452004380c78010e0dc2004382748010e13220043850c8010e0972004380b68010e09620043827c8010e1316004381e78010e048e0043833a8010e08da004382c98010e0d1a004385cd8010e06fa0043858581a52006b0029001ac00b4006b09b5001ac38cc006b0009001ac1bc4006b0039001ac3334006b0d9f001ac1b54006b008f001ac1fd4006b00f3001ac02f4006b006d001ac01ac006b0065001ac017c006b005d001ac1274006b0397001ac3354006b0505001ac2614006b04a3001ac1284006b049f001ac1404006b0687001ac1bac006b06e9001ac1b9c006b0b23001ac12a4006b0b7d001ac0324006b0ba7001ac09cc006b00d5001ac3a6c006b00c3001ac29cc006b0d7f001ac0f64006b0889001ac02fc006b051d001ac13b4006b0247001ac221c006b07f7001ac36f4006b0593001ac1a34006b0e37001ac0dec006b037f001ac133c0b69002d8719800b60012002d8378800b60072002d8666800b60052002d86cf800b60daa002d8047800b60fea002d808c800b601e6002d805e800b600d6002d8034800b6093a002d81cb800b60a0a002d84c2800b612ce002d828a800b60946002d8250800b6093e002d8280800b60d0e002d8375800b61726002d8591800b600ee002d801a800b6081a002d8205800b60822002d8140800b6005a004382298010e041a0043822a8010e0932004386bb8010e0e5e004383018010e01260043806d8010e04e6004380578010e0d52004384008010e0c120043804f8010e0dc2004383fd8010e0dc6004382d88010e050e00438021804ce09720133813b804ce0e7a01338136804ce108a01338258804ce04fe01338226804ce0e66013380cc804ce1072013380a8804ce029e01338125804ce1326013380c4804ce0af201338376804ce07da0133842d804ce09b20133850b804ce1d5602b28057c09cc015f07f50057c1454015f04a30057c1bf4015f04b50057c18a4015f06390057c1b24015f022b0057c0544015f01ef0057c02bc0331) (ReplayFast.packedGroup 3 0x3b8004800ee0a02003b8343800ee0032003b801a800ee13da003b824c800ee093e003b8106800ee0052003b8245800ee090a003b8016800ee0c66003b84da800ee0fea003b8719800ee0de2003b801c800ee0902003b823e800ee1886003b83eb800ee0a0a003b824e800ee072e003b8666800ee00c2003b8031800ee00ba003b802f800ee1422003b8706800ee0daa003b8047800ee0232003b84b3800ee0946003b8375800ee1646003b806c800ee04e6003b82ac800ee050e003b8114800ee0dc2003b84c8800ee1432003b813b800ee1c86003b83a3800ee130e0962801ac0064006b0029001ac122c006b0485001ac00b4006b0633001ac26d4006b07f5001ac38cc006b0009001ac1bc4006b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x48b000cc121400330481000cc11f4003307d7000cc284400330425000cc3834003306d5000cc023c003300190016c1fd4005b002d001ac18cc006b09b5001ac00d400770419001dc27b40077020d001dc12640077003b0021c0a04008704550021c3a7c0087072f0021c010c008b02730022c1564008b02870022c08ac008b06e10022c18e40969) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x687000cc310c0033049d000cc127c003304a1000cc128c00330967000cc141400330ccd000cc0e5c00330061000cc01740033005f000cc018c00330119000cc00a40033) (ReplayFast.packedGroup 0 0xcc38cc00330009000cc1bc400330039000cc14040033))))))
def a8 : List (Nat × Nat) := [(12,0x3880e40600200082011)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x358252800d601ba00358253800d6051a0035801c800d6005a00358674800d61a1a0035859c800d60742003580ff800d602b60035831f800d60d4608c48016c11f4005b0a110016c38cc005b06f10016c0224005b00390016c1bac005b05010016c2c8c005b005d0016c03cc005b0eaf0016c1de4005b059d0016c2fac005b08cf0016c371c005b02430016c1d5c005b02790016c18f4005b063f0016c05a4005b04170016c0ffc0acd00298004800a60a0200298343800a60952002981ce800a61c6600298378800a600320029824d800a61ace00298252800a6011200298253800a6198600298147800a6051a0029801c800a6188600298591800a6014a0029801d800a6005a00298206800a6082200298203800a60876002982ec800a6006a00298674800a61a1a00298131800a600a60029802b800a6071e0029801480116098a00458240801160c6a0045823e801160fae004583ec8011618b6004584ca801160fba004583f78011601320045812581a6a00530e330014c0024005306f10014c00e4005305010014c1a1c005304a90014c0e74005300190014c0a34005304a50014c00d400530d0d0014c0e8400530ce90014c015c005300530014c098c005300890014c00ec0053093d0014c310c005300290022c011400ef04cd003bc11f400ef063f003bc1f5c00ef07d9003bc05c400ef014d00cb401161c6600458004801160de20045801c8011600320045814680116094a0045801a8011619d20045802b8011600a600458131801160a0200458343801160952004581ce801161a1a00458044801160076004582538011600c200458022801de044a007780a88064a00c300190030c129c00c309970030c38cc00c300090030c1bc400c304a50030c037400c30d670030c24f400c304830030c11fc00c300890030c330c00c3028f0030c00e400c30c430030c1f5c00c30a750030c1c5400c3047d0030c385c00c301710030c306400c304810030c060c00c30b7b0030c270c00c300eb0030c121400c30e270030c05ac0f9900358052800d60a0200358343800d6095200358719800d60de20035806e800d601120035801c800d616460035805e800d601e600358095800d616ba003585ce800d61032003582ce800d6076600358080816ea005304a50014c0294005305010014c1a1c005304a90014c0e7400530e330014c1bc4005300dd0014c359c0053093d0014c129c0053028d0014c00e400530c430014c2c8c005306330014c132c005304850014c11f4005307d70014c00a4006b0ce9001ac3434006b0263001ac2ce4006b0761001ac0e84006b0c5b001ac0534006b0995001ac18fc006b07dd001ac2e24006b0e3f001ac14ac16b1002d8004800b61c66002d8378800b60072002d800c800b6051a002d8252800b60112002d8280800b60d0e002d824d800b60952002d81ce800b60076002d813a800b60ade002d8052800b61ace002d8253800b61986002d8147800b61886002d8591800b6005a0035801a801860c6e006182628018609020061823e801860fae00618030801de19d20077868f801de1a1a00778131801de00a60077802b801de0932007781c7801de0c6a007783ec801de1c420077862d801de132a007783ee801de0fde0077804c801de0496069a8030c029400c305010030c1a1c00c304a90030c38cc00c306f10030c037400c306eb0030c2c8c00c300bd0030c03cc00c3012b0030c206400c30b1b0030c09bc00c30043031a400ee1c66003b8378800ee01ba003b81cf800ee009e003b86dd8328a006b0019001ac129c006b002d001ac265c006b04a5001ac0294006b0009001ac1404006b0687001ac12a4006b039d001ac38cc006b06f1001ac0224006b093d001ac0a3c006b0039001ac144c006b0035001dc33a400770d1f001dc343400770263001dc014c00770057001dc126400770261001dc0e44007703a1001dc00ec00c306230030c011400c304cd0030c11f400c3063f0030c1f6400c308730030c363400c301830030c1f7400c30b43031e4011607420045813080116008a006182428018609020061823e801861442006183ec80186029a0b7a8022c144c008b04030022c2d04008b0b230022c0294008b0e330022c1bc4008b05010022c1a1c008b04a90022c0374008b0d750022c0a3c008b028d0022c1bac008b0b930022c010c008b00f50022c2d74008b0c830022c0264008b0c730022c2fec008b0e930022c216c008b0ebf0022c0a9c008b0cff01804010e132e004383438010e0952004381468010e0ef2004382ce8010e17d6004385a58010e0eae0043813c8010e1326004380b6813ea00770997001dc120c0077047f001dc310c007707d7001dc1c5400770a75001dc11f400770141001dc05c400770587001dc1334007704f9001dc05b4132100358052800d61c6600358378800d601120035801c800d60a0200358343800d616460035805e800d601e6003585ce800d6170e00358369800d604e20035824c800d604fa05848016c0064005b04a50016c0294005b00090016c1404005b06870016c12a4005b039d0016c38cc005b06f10016c0374005b0d670016c0224005b093d0016c129c005b00390016c310c005b0b230016c18cc005b04cb0016c1214005b047d0016c1f5c005b00290016c33a4005b0d1f0016c3434005b02630016c014c005b0b390016c1d84005b04990016c0e44005b03a10016c316c005b063f0016c1f74005b07c50016c2d0c005b00990016c1e2c005b0b570016c18f4005b0a490016c284c005b002d001ac3494006b0339001ac03d41085002d8201800b60c46002d82c3800b61322002d84c9800b6043606008014c284400530c430014c1f5c005306330014c1214005302750014c1404005306870014c12a400530e330014c1bc4005300890014c0a34005300390014c1ba400530b230014c0174005300630014c02f4005300f30014c2bec0053073b0014c3abc0053069f0014c2d7400530b4b0014c31e4005302450014c382c18bd) (ReplayFast.packedGroup 3 0x1830022c3a84008b0e930022c217c008b04c70022c13f4008b02410022c0304008b06a10475400ee0342003b828d800ee0a26003b8280800ee0d0e003b8254800ee1c66003b8378800ee0112003b8147800ee051a003b801c800ee1886003b8079800ee005a003b83bc800ee0902003b860b800ee090a003b83eb800ee1696003b86f4800ee1356003b850d832b2006b039d001ac38cc006b0009001ac1bc4006b0019001ac1294006b00dd001ac359c006b093d001ac0a34006b0039001ac00d400770761001dc193c00770ce9001dc03ec00770107001dc04ac00770615051a400d6188600358719800d6001200358378800d60032003586b3800d6127a00358265800d608fa003583eb800d6073a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xe33001dc1bc4007704a5001dc037400770d67001dc24f400770483001dc11fc00770089001dc330c0077028f001dc00e4007706e9001dc1b9c00770b23001dc146c00770403001dc06840077003b0022c33a4008b0d0d0022c015c008b02610022c0e34008b03a10022c0184008b06af0022c1f64008b07cf0022c385c008b04c90022c11ec008b) (ReplayFast.packedGroup 1 0x770019001dc129c00770009001dc140400770687001dc12a400770035001dc265c00770513001dc0e740077))))
def a9 : List (Nat × Nat) := [(20,0x7f03e01c80c00400184082011), (22,0x35897e02820e405b82000f206e0278114082011), (26,0x1c80e106002ec15c08003f81e4082011), (29,0x3e01e80e407083001760b704001fc082011), (33,0x756381997438a17007c03901b40cf05b82bc100071037014009e030), (48,0x72030017c0bc05d82dc15e09c04001fc08203d01d00d803c011)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4f0040c1314010304810040c18d40103047d0040c1f5c01030a110040c1f6401030c5b0040c1f740103039b0040c34340103038d0040c0e3c0103091f0040c1ef4010309e30040c18f401030af10040c3abc0103001b0040c00ac010300b10040c1be4010305910040c1634010305ad0040c3734010306ab0040c09b40103024b0040c09e40103089b0040c21ec0c5d00778052801de1c6600778378801de01120077801c801de188600778079801de0076007783bc801de085e00778618801de0fae00778027801de08fa007782628120200eb0e33003ac1bc400eb0039003ac310c00eb0633003ac132c00eb04c5003ac11f400eb004f003ac1f5c00eb0ce9003ac10bc007500358014800d60faa00358401800d6001200358280800d60d0e0035824d800d600320035849e800d6094e00358252800d6051e00358146800d61c6600358378800d6007200358621800d6084e0035801a801d6007600758674801d600a60075802b801d6008a00758266801d608fa007583eb801d60fb200758030801d60736007583ee801d6113e0d8c8030c310c00c300090030c140400c306870030c126c00c30e330030c1bc400c300390030c33a400c300530030c006400c3093d0030c129c00c300290030c200c00c307d50030c011400c304cd0030c11f400c307d70030c015c00c307d90030c053400c30a110030c098c00c304270030c144c00c304a50030c022400c3028f0030c0a3400c30b930030c2c8c00c30d0d0030c0e3400c303a10030c18fc00c309e30030c05c400c3063d0030c270c00c307a10030c094c00c302250030c363400c30af10030c3abc00c3002b02d540116084e0045828980116051e0045860a8011608060045820c801160c1e0045829580116152609f8801dc029400770285001dc38cc007706f1001dc037400770089001dc00e400770b93001dc2c8c0077005d001dc02f4007700f3001dc04ac00770b5d001dc1dcc00770b9d001dc1de4007706d3001dc16740077026d001dc09c400770c31001dc09f400770279001dc01d400770053001dc155400770287001dc16ec00770283001dc0ef4007703ab001dc24840077055d001dc17ac0077025f001dc10640077041f001dc03f4007700ff001dc133400770af1001dc16f4007705c1001dc11f400770eb50757400d60052003583ea800d6084e0035800c800d60a2600358401800d61c6600358004800d60de200358280800d60d0e0035824d800d61ace0035849e800d6051e0035801c800d6188600358265800d608fa003583eb800d614220035801a800ee19d2003b8131800ee00a6003b859c800ee0ec2003b838f800ee029a003b8201800ee0832003b80c9800ee108e003b8111800ee1326003b84c8800ee086a003b8108800ee1a52003b822381572006b0633001ac1214006b048b001ac123c006b0c43001ac24f4006b04cb001ac11f4006b07d7001ac09d4006b04a5001ac126c006b00dd001ac0224006b04a7001ac0a34006b0039001ac38cc006b0b23001ac0174006b00bd001ac03cc006b0afb001ac1cec006b0773001ac1de4006b0753001ac2f44006b0bef001ac098c006b0b39001ac1d84006b0c97001ac2654006b0c7b031f400a61c6600298004800a60de20029800c800a60a0200298343800a60936002986b3800a6127a00298253800a6094a00298147800a6051a0029801c800a6188600298254800a6073a00298014800d60daa0035803b800d6006a003b801d80116008a0061821d8018619d200618686801860bb2006181318018600a60061802b8018600c2008182668020608fa008183eb802060d5e07d88030c0e8400c304070030c103400c300190030c129c00c309970030c144c00c3093d0030c120c00c30cc30030c0a3c00c300610040c1abc010307d90040c385c010304c90040c05ec01030e930040c065401030231033e401de001200778280801de0d0e00778254801de073a0077800c801de094e00778661801de094a00778719801de0de20077801c801de18860077803b802060102008386748020e1a4a008386868020e04c6008380298020e00ae008382628020e04c2008382408020e0c6a0083823e8020e0fae008383ec8020e03fe008380a083642010305010040c1a1c010304a90040c38cc010306f10040c0374010300890040c330c0103028d0040c00e4010307c90040c1bac01030b230040c0174010300f30040c1de4010306d30040c167401030beb0040c233c01030dc70040c1d5c01030de10040c09e4010303cb0040c0f24010300810041c377c0107047d0041c18f40107063f0041c2844010701830041c059401070eaf0041c090c124500818375802060a0200818719802060de20081801c80206011200818343802060952008180798020617d600818146802060ef2008183ab80206088a0081806e802060ea20081824c802060b3a0081813c802060da60081813e802060f92008186f0802060972008180958020600ba008184cb80206198600818147802061646008180168020602da0081824080206090a00818262802061696008186f4802060086008180278020614da0081838480206143600818041802060506008182c980206136200818122802060386008183e3837c200ef039d003bc38cc00ef0009003bc1bc400ef0019003bc129400ef00dd003bc359c00ef093d003bc330c00ef028d003bc00e400ef0633003bc132c00ef0485003bc131400ef039f003bc013c00ef0d25003bc00b400ef0be90327400ee0012003b8280800ee0d0e003b8254800ee1c66003b8378800ee0032003b86b3800ee127a003b8253800ee094a003b8146800ee0072003b8621800ee006a003b801d801de008a00778674801de00a60077802b801de099a0077823e801de0fae0077835781f62008b0e330022c1bc4008b00dd0022c0224008b00390022c1f24008b05010022c310c008b00f30022c04ac008b07790022c1b4c008b0c170022c3784008b07d70022c0f24008b06af0022c34740fb1) (ReplayFast.packedGroup 4 0x30c08f400c30e330030c1bc400c300dd0030c022400c3028f0030c0a3400c300390030c310c00c30b230030c017400c300f30030c1b4c00c3059d0030c09f400c302790030c2b6400c307d70030c2aac00c3047d0030c1cec00c30eaf0030c1a7c00c304810030c1d4c00c302430030c091400c3007f0030c121400c30bef0030c2fec00c309ab0030c27a400c30a1b0030c10c400c309e50030c07cc00c301cf02b04014e0052005383ea8014e00120053801a8014e0daa0053811e8014e0512005384018014e050a005382808014e0d0e0053824d8014e00320053849e8014e094e005382528014e051e005387198014e0de20053801c8014e18860053803a8014e01e6005386748014e00a60061803b80186008a0061803080206099a0081857a8020607360081823e802061a86008183ee802061cd207d6803bc014c00ef07d5003bc08f400ef093d003bc0a3c00ef0b39003bc30240ec10075866d801d6084e0075811e801d601ba00758044801d60da6007582ce801d604fa0075813c801d612fe007582b6801d6129a00758111801d613360075810782642006b0029001ac1f54006b0803001ac38cc006b0009001ac1bc4006b0019001ac1404006b0687001ac126c006b0d67001ac1294006b0089001ac24f4006b0cc3001ac0a34006b0039001ac310c006b0b93001ac2c8c006b00a5001ac00d400eb0075003bc01dc01030ce90040c098c010300530040c015c0103))
def a10 : List (Nat × Nat) := [(20,0x3f81f00e40600200082011), (26,0x3f81c80c00400184082011), (29,0x1ac4c6c14107e83e41e80c005e02000fe0610278114082011), (34,0x1c507e83e41e80e406782ec16e0af), (41,0x3f81c80c005d8200082011), (48,0x1ac4ba41c50a083f41f20f4072038419e08003f813c082011), (58,0x17007e83e41e80e407082ec10007f038813c060011)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x358280800d60d0e00358254800d6073a00358014800d61c6600358378800d6003200358252800d601120035849e800d6094e00358661800d6051a0035801c800d6188600358591800d6006a004f86748013e1a3e004f86868013e04c6004f824c8013e071e004f81c88013e073e004f8027801860c6e006182628018609020061823e801860fae00618030801de04b60077803b8020e19be008381008020e1aaa008383f78020e0fba008381258020e0132008385ae8020e0166058e803bc120400ef047d003bc284400ef0275003bc140400ef0687003bc12a400ef0e33003bc1bc400ef0089003bc0a3400ef0039003bc1bac00ef0b23003bc146c00ef00770041c1f64010700a70041c010c010700eb0041c03d401070eaf0041c2d74010707730041c2dc401070a290041c090c0107026d0041c024401070c730041c35e40c5d004383438010e0952004381468010e0ef2004385f58010e09d6004383ab8010e0086008385a58020e042e0083810f8276a00ef025b003bc310c00ef0481003bc11f400ef07d7003bc267400ef0b23003bc080400ef0d55003bc237400ef07ef003bc1f7400ef022d003bc092c00ef0099003bc156400ef02830474401861886006183eb8018604c6006184ce80186164600618679801860f2e006181008018618b60061846e801860fba00618116801860132006182ac8018616ba0061814180186021208d08027c38cc009f00090027c1bc4009f00390027c1404009f06870027c12a4009f039d0027c00d4009f0d0d0027c0e84009f039f0027c0e44009f038f0027c0e34009f02610027c347c009f04990027c33a4009f02630027c0064009f04a70027c00a4009f099d0027c1294009f00890027c24f4009f028d0027c1bac009f0c430027c2c8c009f02210027c013c00c300570030c018400ef047d003bc18fc00ef07d7003bc284400ef0b05003bc05c400ef00770041c060c0107024f0041c18f4010707e70041c0304010704850041c0204010700eb0041c03bc01070cbb0041c16bc0107025305d0401860742006181cf801860722006181c780186071a0061813180186073a006182418018608fe00618719801860de2006180448018619860061814780186051a0061801c801860dd600618374801860dce006182808018616460061824080186090a006182668018600a2006180308020e00ee008382648020e1c2e008380b88020e0306008383d08020e098e008380a68020e0182008383e78020e08f60083842f8020e0102008380758020e01de0083865d8020e0b5e0083812982e82010307790040c13ac0b39007783ec801de028200778100801de1aaa007780a6801de0ab2007783ee801de0b8600778141801de013200778125823a200c3025b0030c120c00c3047f0030c310c00c307d70030c1c5400c30a750030c080400c301710030c156400c30d010030c1fc400c302830030c094c12b9005782538015e1c66005785c98015e0806005780ca8015e02e2005780bc8015e13220057810b8015e13b6005786778015e1526005782b182732009f00090027c1404009f06870027c38cc009f06f10027c00e4009f04a90027c0e74009f00350027c347c009f04990027c00a4009f02210027c3434009f03910027c0984009f0ce90027c098c009f02750027c0064009f04a70027c2674009f04a50027c0224009f093d0027c0a3c009f028d0027c2c8c009f0e3d0027c013c00af047d002bc015c00c302010030c2c7400c305590030c056400c302830030c1f7400c300990030c234400c3010905ae4015e0012005780278015e08fa005785088015e00320057849e8015e00520057813a8015e1c66005783788015e00720057801a8015e19d20057871e8015e0a02005783438015e0952005781ce8015e1a3e0057824c8015e094e005782528015e1646005783f28015e1ca2005783ec8015e090a0057861a8015e16560057863b8015e01ea0a288027c0064009f093d0027c00a4009f02750027c38cc009f00090027c1bc4009f00390027c00d4009f0ce90027c38f4009f05010027c1a1c009f04a90027c0e74009f0d1f0027c1264009f04a70027c1294009f0b230027c1204009f04cb0027c395c009f04850027c004c009f0e510027c30d4009f0a390027c31d4009f00f50514400d604ea00358004800d60a0200358343800d6095200358014800d61c6600358378800d6003200358252800d601120035849e800d6094e00358661800d6051e00358146800d60072003583e4800d60dd600358591800d600d200358035800d6017a00358079800d616ba003583b9800d60ef2003585f5800d61d4a00358136800d6013200358048800d60dfa003583fb800d6097200358275800d6102a00358270800d60eae0035813e800d60dc600358593800d6173a00358137800d60766003582ce800d6119e0035813d800d607960035824c800d604e20035813c800d602020035801a8013e009e005780298015e0902005786ef8015e008604848029c11f400a7063f0029c18f400a70d6303ee4013e1c66004f80048013e0de2004f801c8013e0032004f82528013e0a02004f80448013e0dd6004f80798013e1d4a004f81468013e0ef2004f83e48013e17d6004f840a8013e0796004f83718013e09d6004f80368013e1986004f80278014e19c60053801681e5a009f00890027c00e4009f0e530027c1434009f04c50319400d6133a00358375800d6084e003584aa800d604420035821d800d6134600358317800d6038a0035842c800d6042a003584d8800d60496003584ed800d604a600358131800d60346003580d3800d60c0e003583d58193a005300190014c24f4005304830014c11fc005304a70014c330c005304a50014c38cc005300090014c1bc4005300390014c1404005306870014c310c0053049b0014c00a4006b0803001ac1f54006b00350027c1b54009f00530027c0184009f0ce90027c015c009f004f003bc131400ef0481003bc11f400ef07d7003bc33840fb1) (ReplayFast.packedGroup 3 0x350027c1b54009f00290027c38cc009f06f10027c00e4009f00190027c0a34009f04a50027c0224009f05010027c1a1c009f04a90027c0184009f02390027c129c009f028f0027c109c009f02210027c013c00ef0935071240186073a00618280801860d0e00618719801860de20061824c801861c1e0d1e8027c00a4009f00190027c129c009f00090027c00d4009f06d50027c07f4009f05010027c1a1c009f04a90027c2674009f0e330027c1bc4009f04a50027c0224009f093d0027c0a34009f00390027c1bac009f0c430027c0a24009f02390027c0884009f0a330027c098c009f0ce90027c394c009f00f30027c132c009f0ea50027c11f4009f027d0027c1f5c009f01f70297400d60012))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2d8280800b60d0e002d8254800b60032002d8252800b60112002d8375800b601e6002d8752800b617d6002d83e4800b6051a002d83bc800b6102a002d81e5800b60792002d8275800b600da002d8027800b600c2002d8144800b6127a002d8661800b61ca6002d8319800b60996002d8262800b6005a004781cf8011e128e00468027c0024009f) (ReplayFast.packedGroup 0 0x2d8719800b60012002d8378800b60072))))
def a11 : List (Nat × Nat) := [(20,0x1fc0e40600200082011), (22,0x14107c03901800ae040010407c011), (26,0x3e01c80c00400184082011), (33,0xeac70332e87142e00ff07e83e01c80cf05f02dc15e080038814009e030), (39,0x3e01c80c005d8200082011), (41,0x2fc07141fa0cf05780b0050018), (43,0xe283fc1f40e406002f81780bb05b82bc08203a), (48,0xd620fc07203001000790280114082030), (64,0xeac7030b802000e2068028013c08a030)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2790057c02f4015f099d0057c0a3c015f0c430057c2c8c015f04530057c08dc015f05e50057c027c015f09e10057c3654015f00a70057c09b4015f0b5d0057c1b54015f0ad90057c1f5c015f0aab0057c1c54015f0cb9023e4029e046e00a782298029e129a00a782a38029e046a05e2804fc114c013f0439004fc14b4013f040902b64024e006a009380168024e0032009382538024e0052009384ce8024e127a009387198024e0012009383788024e0072009382808024e0d0e009386218024e0126009f86748027e04c6009f86718027e19e6009f83cb8027e08fa009f81008027e041a009f83eb8027e0a82009f862d8027e046e009f83ee8027e0932009f81cd8347a012700350049c00b4012700190049c129c012700290049c267401270e330049c0024012706f10049c1294012700890049c24f40127028d0049c00e4012705010049c1a1c012706eb0049c310c01270b230049c01740127006d0049c03cc012707790049c0204012704b90049c13ac0127059b0049c09f401270093004fc1264013f03a3004fc2124013f076d004fc2dbc013f00cd004fc0314013f04b1004fc027c014f02630053c338c014f0cf30053c11f4014f063d0053c18fc014f02010053c1f5c014f0a110053c0ffc014f08450053c10b4014f069f0053c113c014f024502994027e04fa009f813c8027e1c66009f83788027e094a009f80448027e127a009f86618027e051a009f801c8027e1886009f85918027e1c12009f83198027e0996009f84898027e098a009f823e8027e0c7a009f831f8027e0fae009f85088027e083a009f81ff8027e085a009f839d8027e1d5e009f834f8027e0d1a009f81218027e048a009f82b38027e0a66009f80bb8027e10b6009f82578027e02ce009f84a382012012705010049c1bac01270e330049c1bc4012700390049c0a34012704a50049c0224012700f30049c0204012702790049c24f401270cc30049c0a24012705e50049c1e5c01270e530049c18cc0127064f0049c1214012704c50049c0e5c0127039f05f4400d6005a0035800c800d6094e00358014800d6133a00358004800d6006a009380d38024e0126009f836a8027e03fa009f811d830f201270e330049c0024012706f10049c00e4012705010049c1bac012700190049c1294012704a70049c0224012700290049c00b4012700350049c096c012701a70049c01dc012700f30049c1a1c0127028f0049c020c012704990049c347c012703970049c0e2c01270ce90049c0474012700f50049c26740127028d0049c2c8c012707730049c234c012706fd0049c23b401270b9d0049c0274012706510049c024c013f0635004fc1214013f0bef004fc268c013f0993004fc08ac1089009381cc8024e072e0093812f8024e034e009382898024e127a009382418024e094e009386618024e1886009382018024e041a009380c38024e19de009384ba8024e0c7a0093854e8024e0fae009382408024e1d72009385fd81212010704270041c0884010702370041c24d413c1007784ce801de051a00778343801de0ef20077825c801de09d6007782cd801de04fa00778027801de0932007783b6801de019a00778062801de0d7a00778258801de090a00778114801de186a007784d182112009f04530027c109c009f02210027c08dc0aa500358016800d6003200358253800d60052003584ce800d61c6600358004800d60de200358252800d6011200358147800d6051a0035801c800d60a0200358343800d60dd60035801a8013e0932004f8027801de19d20077868f801de04c6007781cd801de072e0077803b8020e0daa008380fe8020e04760c3c803bc140400ef0687003bc1bac00ef0e33003bc1bc400ef028d003bc0a3c00ef04a5003bc129c00ef0035003bc126400ef099d003bc24f400ef0275003bc38f400ef0425003bc01dc0107079f0041c2ae4010707990041c2c5c0107047d0041c36340fb90077849e801de04ea0077871e801de04c600778289801de094a00778147801de051a00778719801de0de200778591801de08060077859e801de1d92007783f2801de166e00778242801de1a36007784c9801de186a0077851c801de037e007780de801de01ea00778476801de1a7e00778320812b2009f00090027c1404009f06870027c1bac009f0e330027c1bc4009f00390027c0064009f028d0027c0a3c009f04a50027c129c009f00890027c00a4009f002d0027c00d4009f04990027c2674009f093d0027c2c8c009f005d0027c01a4009f00f30027c1de4009f00810027c12e4009f04eb0027c166c009f076d0027c09f4009f00cd0027c1b8c009f00c50027c0efc009f04b10027c08a4009f004f003bc382400ef0013003bc167c00ef0263003bc095c00ef0845003bc07640b89004f82658013e0d8a004f831f8013e0c7a004f85088013e0846004f80ba8013e07fe004f834f8013e048a0532801ac114c006b0427001ac0884006b0237001ac154c006b05f7001ac09f4006b0e55001ac33a4006b00f3001ac1de4006b04eb02cd400b60032002d8253800b60052002d84ce800b61c66002d8004800b60de2002d8252800b60112002d8661800b6051e002d8146800b60072002d8280800b60d0e002d83e4800b60dd6002d8621800b60952002d801a800b60daa002d80fe800b600c2002d811c800b6009e002d8016801de179600778023801de01e600778674801de159a0077866f801de08fa0077872d81f5a008f0c430023c2c8c008f07790023c2fac008f0ea50023c0204008f08150023c1d5c008f04e10023c09f4008f02790023c0304008f03c90023c0f2c008f0ddf0023c11f4008f063f0023c18f4008f07d70023c060c008f01650023c119c15b1002d8027800b60012002d8719800b60de2002d801c800b60032002d8146800b6094a002d8044800b60a02002d8343800b60952002d8030800b60052002d8253800b6006a002d836a800b603fa002d84ce800b6008e002d8016833a2008f02630023c2fb40f2d) (ReplayFast.packedGroup 3 0xfd80de803f6113600fd85f3803f6041a00fd876d80d4201b70501006dc0a3401b70e33006dc1bc401b700f3006dc1de401b704b9006dc1bac01b704a5006dc13ac01b7059b006dc031401b704b1006dc020401b706e3006dc0ef401b70b6f006dc212401b70279006dc02f401b7006b006dc129c01b7099d006dc0a3c01b70b23006dc36ec01b70b5d006dc1bf401b70dab006dc027401b70a81006dc194401b703ad006dc02cc01b70d5d006dc2fbc01b709a3006dc264c01b702270422402ce083200b38106802ce0cfe00b384c9802ce044e09da8057c38cc015f06f10057c0224015f00f30057c00e4015f06eb0057c1404015f028d0057c1de4015f04eb0057c166c015f027d0057c0204015f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xdb80048036e0de200db801c8036e003200db82528036e0dd600db82808036e011200db81468036e01e600db83bc8036e09d600db83438036e094e00db849e8036e090600db823f8036e005200db80168036e006a00db80498036e015e00db824c8036e16de00db84248036e133a00db81478036e01b600fd836a803f613ae00fd8380803f6037e) (ReplayFast.packedGroup 0 0x36e1c66))))
def a12 : List (Nat × Nat) := [(22,0x1f00e40600200082011), (26,0x1c80c005d8200082011), (35,0x3ab1c0ccbc17008003f41c80e105d02d815e08003c81c80e20500278114082030), (39,0xff07e83e41d80bb), (59,0x3ab1c0c38a17007f83e41c80cf05f02ec100071028013c06002e), (65,0x7f83f41f20e4067831417c0bb), (73,0x1c80c00570200082011), (79,0x4001fa0f907603a01aa0c5), (83,0x3fc1fa0f907603a01b00bf), (87,0x358974838a14107f83f41f20e406782e815e080027810407c011), (89,0x1fe0f907583a01c80d6067831417c0b7), (109,0xa083901800be040010407c011)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x937001ac2994006b0bad001ac123c006b0787001ac1ec4006b0655001ac1afc006b0bdf001ac122c006b04ff001ac1214006b0481001ac11f4006b0a71001ac1494006b0019001ac3a1c006b0161054340066091e0019824580066090a001982408006608fa00198305800660f620019813a8006612120c808004c38cc00130c430004c002400330501000cc1bc400330687000cc00e400330019001ac0a2c006b0adf001ac2f1c006b0d03001ac3324006b0137001ac04d4006b049b001ac0a3c006b0cc5001ac129c006b06d5001ac12a4006b099d001ac3684006b01fd001ac114c006b0263001ac00a4006b002d001ac00d40127009f0049c024c018b05570062c35c4018b02090062c082c018b091f0062c2644018b09930062c3454018b0d190062c2b6c018b08df0062c0e6c05410093810f8024e13320092804fc098c013f0c43004fc10d4013f0093004fc24d4013f0261004fc10bc013f0d1902f34024e04c60093810e8024e046a0093832b8024e133e0093812f8024e0c7a009386888024e0902009381cf81312006b0019001ac0a2c006b0009001ac38cc006b0bc7001ac1404006b0687001ac2b7c006b049b001ac1bc4006b0137001ac1b54006b0135001ac12a4006b0cc9001ac129c006b099d001ac07f4006b002d001ac00a4006b093d001ac120c006b047f001ac114c006b0d33001ac3684006b04a5001ac0a3c006b0d03001ac00e4006b0c43001ac0174006b005f001ac018c006b00350049c024c013f009d004fc155c013f0d71004fc0824013f0991004fc2b6c013f0811004fc27dc1979009d80fe80276043a009d810f80276046a009d84c8802761332009d84f2802761326009d832b80276038a009d842c802760862009d820f8027607b605e08049c00b40127028f0049c0a3401270e330049c1bc4012700390049c1404012706870049c310c01270b230049c2a4c012704350049c06fc01270093004ec24d4013b0d71004ec10bc013b09f7065e4024e04c60093810e8024e046a0093832b8024e133e0093866b8024e04be009382638024e168e05fa801ac0174006b0d33001ac38cc006b06f1001ac0224006b028f001ac0a34006b0039001ac310c006b0b23001ac396c006b0d9d001ac1f5c006b0aab001ac1c4c006b047d001ac1cec006b0691001ac32a405bd002d8332800b6101e002d810f82662005304530014c17540053083d0014c082c1335001987198006600120019837880066007200198280800660d0e0019862180066003200298147800a6094e00298014800b6005a0035801a8024e0126009d804f8027619d2009d8057802760932009d868f802760736009d804e8031619be00c585668031608fa00c583eb803161aaa07dc804ec38cc013b0009004ec1bc4013b0039004ec027c013b0501004ec1a1c013b0019004ec0a3c013b04a7004ec00a4013b002d004ec00d4013b0ce9004ec02bc013b0499004ec347c013b039b004ec0e2c013b025f004ec0e8c013b0263004ec2674013b04a5004ec0224013b028d004ec1bac013b0b23004ec0834013b0701004ec1b54013b00c5004ec03d4013b011d004ec1dcc013b08d3004ec1bf4013b08ed004ec2e74013b009d006dc194401b700db007ec276c01fb0993007ec0a1c01fb0227007ec1fcc01fb027704c84036e051e00db81468036e188600db85498036e037e00db80de8036e17de00db815c8036e05ca00db87628288a018b099d0062c0834018b07010062c1b54018b03a30062c38cc018b06f10062c0224018b00390062c1bac018b05010062c1de4018b00810062c12e4018b04eb0062c09e4018b059b0062c19fc018b00c5006dc276c01b704b1006dc0a1c01b700db007ec02cc01fb011b007ec09ac01fb0a8102dc402be04c600af84ce802be046e00af84f0802be086a00af8332802be19be00af8100802be108a00af82a0802be043a00af810482642013f0093004fc096c013f0035004fc00b4013f0019004fc129c013f0029004fc2674013f0e33004fc0024013f06f1004fc1294013f0089004fc24f4013f028f004fc0a34013f0039004fc1404013f0687004fc1bac013f0c43004fc02f4013f00f3004fc1de4013f0081004fc12e4013f04eb004fc09e4013f059b004fc09f4013f00af004fc098c013f009f007ec126401fb0849007ec1db401fb0b6f007ec033401fb06e3007ec031401fb0277007ec12c401fb00db007ec2d1401fb0cdf007ec2fbc01fb0bfb007ec093c01fb0141007ec080401fb09eb007ec211401fb07d7007ec253c01fb044f007ec055401fb0d01007ec218c01fb03eb02e14036e133a00db87198036e0de200db80448036e164600db81068036e016600db83808036e04d600db836a8036e150200db83b98036e0dfa0b9c804fc08dc013f009f04f0402be1c6600af8004802be0de200af800c802be094a00af8044802be01e600af801c802be0dd600af8280802be051a00af83bc802be09d600af82cd802be04fa00af8040802be04f200af825c802be012600af801a802be005a00af8253802be005200af84ce802be127a00af8241802be08fe00af8661802be0d0e00af80578036e093200db81d18036e109200db85b78036e019a00db80628036e096200db806d803f6035a00fd80d5803f601fa00ff836a803fe03fa00ff811d803fe01fe01018080804ce0aae01338105804ce1326013380e8804ce0aca013380b9804ce0c7e01338240804ce099a01338242804ce098a013381cb82fa20203023b0080c08d4020302270080c2664129900ff8147803fe051a00ff80df803fe037a00ff844d803fe17ce00ff876d80d4201fb0501007ec1bac01fb0e33007ec1bc401fb0039007ec0a3401fb04a5007ec022401fb00f3007ec020401fb0779007ec13ac01fb059b007ec1b8c01fb03bd007ec0efc01fb0b6f007ec212401fb00bd007ec01ac01fb0063007ec2c8c01fb0807007ec2d7401fb06fd007ec36ac01fb0a81007ec0eb401fb0685007ec1eac01fb030d007ec11940615) (ReplayFast.packedGroup 3 0xdb85468036e00ca00db80318036e00be00db83058036e143e00db85588036e10a200db82438036e090600db823f8036e051a00db87198036e164600db84c88036e135200db80b68036e127e00db81258036e01b600fd83b4803f611ce00fd86c4803f610d600fd8292803f60152084a806dc38cc01b70329006dc0bf401b7000f006dc02a4109500c580ee803160db200c581f9815a2013f0421004fc182c013f028f004fc06e4013f022f004fc2c64013f085b004fc053c013f0b7b004fc0fc409ed0093813a8024e051a009387198024e1726009385918024e0a4e009383d88024e1c020ac8801ac0024006b060b001ac0a3c006b028d001ac0a44006b0a1f001ac2b1c006b0e33001ac310c006b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xdb81488036e156200db85c98036e082a00db82358036e1a9200db852e8036e080600db85af8036e132600db86988036e01b6011b81118046e1152011b86a68046e02f2011b80ba8046e0c1a011b807f8046e0202011b82268076a020301c10512403fe07d20568807ec1a0401fb056900ef4036e04a600db82018036e001200db82358036e082a) (ReplayFast.packedGroup 0 0xdb80048036e0c1600db82898036e084200db81478036e051a))))
def a13 : List (Nat × Nat) := [(4,0x720300082011), (12,0xd5c55408803040c204d02080c002200e), (20,0x8003fc1fa0f9077038419e0bb), (22,0x8003fc1fa0f907703841bc0b7), (26,0x76a08803f41c80cf05f01c0082011), (73,0x38a16007f03e01aa0800380184090041), (78,0xff07e83ec1f20e4070835019e0c806282fc16c09e), (79,0x2020fd07d830417c0bb05b827410c041), (87,0xff07e83e41c80cf06282e808203f), (98,0x77039c1bc0d7068033c18c0ae04f024010c04e), (109,0x5041fa0e406a033c17c0bb05b82740fe0700308104070011), (126,0x1dc0de068033c1940ae04f024011404e), (127,0x15c0a704f024011e08a), (128,0xd7067831c17c0b805b82c814e036)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x143832e8050e077204b6809fc182c027f0a1f009fc2b1c027f0ab1009fc2144027f0487009fc120c027f0e33009fc0c24027f0899009fc1f64027f06cb009fc205c027f008b062c404e60c160139850f804e6158e01398719804e6126e013985d6804e6091e013983c3804e60d7e01398245804e6003201398242804e60d260632806dc002401b7060b006dc287c01b70ac7006dc2ac401b70e33006dc0d3401b70ae9006dc126c01b70321006dc003c01b70937006dc00640d7d009f80958027e00c6009f802e8027e0012009f82108027e0c16009f81478027e051a009f81488027e158e009f85588027e1c66009f86218027e006a009f82548027e0936009f806d8027e0236009f84208027e013e0139809f804e60272014380a1805161356014580a080516112e0145817480516026601458295830b202870a8d00a1c38cc0287081d00a1c182c02870c4300a1c2c8c028702f100a1c22540287031b00a1c130c0287035300a1c04d4028704df00a1c12dc0287078700a1c1eb4028700ab00a1c14940f0101398305804e6108201398033804e600ba01398210804e6051e01398146804e605220139850f804e6158e01398558804e610a201398243804e6090601398719804e6188601398591804e60272014384d58050e0282014383eb8050e112e014381658050e05d20143816c8050e08ca014385d98050e001e014381768050e054a0143862e8050e1bee0a56809cc2a340273012b009cc018c02730e33009cc207402730c43009cc2c8c027302f1009cc0c6c027304c3009cc0d2c02730135009cc12dc0273000f009cc04e4028700ab00a1c0ee40b41013f8305804fe1082013f8546804fe0842013f8147804fe051a013f8148804fe158e013f8558804fe1c66013f8621804fe050e013f8112804fe0446013f84c9804fe1322013f80e2804fe0272013f84d5804fe0282013f816d804fe05d2013f8099804fe01f6013f8232804fe11ee013f813f8209a0273081d009cc0c6c027304c3009cc0d4c027304b7009cc03ec027300ab022d4027e0012009f808d8027e00ba009f801a8027e0936009f85468027e00d2009f83058027e0a26009f82108027e051e009f81468027e0522009f850f8027e1562009f87198027e082a009f82018027e16be009f804f804e6115201398522804e61a9a0139812b804e60272013f84c9804fe0bba013f8698804fe04a6013f80a0804fe027e014380bc829da02830dcf00a0c07841509013f818d804fe0696013f80078166202730009009cc11ac02730a8d009cc182c02730513009cc10840273028f009cc0a3402730291009cc287c02730ac7009cc2ac402730851009cc121c02730e33009cc310c02730b93009cc297402730441009cc1f5c027302f1009cc225c027302cb009cc0ba402730133009cc11f40273052b009cc30b4027300fd009cc132c0273027f060d4027e0012009f83058027e0842009f820a8027e16be009f82018027e08d6009f81478027e051a009f81488027e143e009f85638027e1562009f85c98027e044a009f81118027e1326009f84c88027e1a62009f84958027e127e009f81298027e1352009f82248027e02de009f80b68027e0496009f821e8027e028e009f80628027e0266009f804f804e60272013f83098373a02730065009cc017c02730e33009cc2c8c0273032b009cc239c057d01338719804ce188601338178804ce03c602e8808dc38cc023706f1008dc182c0237028f008dc0a3402370c43008dc06fc023701bd008dc28bc0237023f07174036e00ba00db801a8036e095200db81ce8036e093600db805e8036e001200db83058036e0a2600db81478036e051a00db81488036e158e00db85588036e1c6600db840e8036e0de200db813a8036e189e00db80498036e01b6011b808d804ce026a013384c9804ce04d60133809c804ce04b60133809e804ce00d60133831a804ce061e01338242804ce126609408035c09ac00d70a8d0035c0e7400d7012b0035c041c00d7006b0099c38cc0267081d0099c182c0267028d0099c310c026700fb0099c33c402670133009fc20ac027f03d3009fc2694027f04b3009fc1b3c027f0111009fc169c027f077f009fc0e1c0f25013d812d804f6151a013d8305804f60a26013d8147804f6051a013d8148804f6158e013d8621804f6091e013d832a804f60d7e013d867b804f60916013d84e6804f6090a013d8537804f60dae013d8240804f60152013d86da818f202730a8d009cc0e740273012b009cc041c0273006b009cc01740273060b009cc0a3c0273028d009cc0a4402730e33009cc20740273011d009cc03ec02730cf1009cc20ac02730137009cc2f74027306cf009cc116c027305a7009cc04440273077f009cc0e1c0f250137813a804de0c1601378147804de051a01378148804de143e01378563804de1c6601378621804de172601378247804de0f0e0137832a804de0d7e01378245804de090a01378240804de0c660137823e804de18da01378438829c2022304df0088c1874022301110281404d60c1601358289804d60842013580a8804d603e2013580c9804d6080a01358203804d60afe013580dc8188a02370009008dc2a340237012b008dc02f40237060b008dc144c0237028f008dc0a3402370291008dc2ac402370e33008dc2074023706f1008dc310c02370287008dc089402370223008dc264c02370991008dc09ac02370277008dc046c026b025b009ac04cc026b0635009ac0c3c026b0485009ac24cc128101338147804ce106201338697804ce0146013384a0829ba02370a8d008dc041c0237005d008dc182c02370ab1008dc0a340237011d008dc33c40235011d813a804760c16011d850f80476158e011d8558804761c66011d83788047610a2011d824380476066e011d831a80476099a011d818780476001e011d8636804760d820484808dc0e740237012b008dc041c02370e33008dc03ec02370831008dc34bc0237082b008dc209c02370867008dc0384117d) (ReplayFast.packedGroup 3 0x35300a2c0d2c028b0a5b00a2c137c028b000f00a2c12dc028b078700a2c1eb4028b00ab03c04036e051e00db849b8036e14ca00db832a8036e150e0e868035c002400d7009f0035c066c00d701b10035c06cc00d7019d0035c098c00d7012b0035c041c00d700bd0035c018c00d7005d0035c182c00d705130035c108400d7028f0035c0a3400d702910035c2b1c00d70e330035c207400d706f10035c2c8c00d702750035c024c00d7011d0035c210400d703970035c036c00d701390035c12a400d70c4f0035c03ec00d70a5b0035c20ac00d709930035c04fc00d70d2f0035c349c00d70a030035c269400d704b30035c050c00d706330035c01ac028b048500a2c123c0915014380078050e0dee))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6b8147801ae051a006b8148801ae158e006b8558801ae1c66006b8621801ae00c6006b804f801ae04c6006b80ce801ae0366006b80d8801ae0336006b8035805160236014584208051601b60145824d80516028a014784d58051e0282014784f380ba2028b0e3300a2c2074028b0c4300a2c2c8c028b02f100a2c2254028b031b00a2c130c028b) (ReplayFast.packedGroup 0 0x1ae0012006b8210801ae0c16))))
def a14 : List (Nat × Nat) := [(53,0x5041fc0fd07c039019e0bb04001c0082011), (109,0x1da838a0fd07803901a80cf06082800e0060), (136,0x7403811abc1ae07f03d81980c8054), (141,0x3f81fa0d506081c00c0041), (142,0x4401a80c105b02b80e0061027010406c011), (153,0x34419e09c0380180090041), (154,0x7e83e81b60c105f02ec13a041), (155,0xd5c11006a033c1820be05701c00c2041), (156,0x76a088030415c0700308138082011), (158,0x1ab81c80cf06082f81760af04001fc0c2041), (159,0x11006082b80e0061027010403c011), (160,0xfd07083781a80cf062830417809d), (161,0xe806c308f03680fe07b03781900c203e017808003e011)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9583c980256134a0095825980256012a0135831a804d6090a0135849982502012b0a03004ac03ec012b0d2f004ac349c012b003d004ac20ac012b03cd004ac050c012b0381004ac134c0b7d004184c980106028e0041813a80106017600418210801060c160041850f80106158e00418558801061c66004183788010610a2004182438010609060041823f8010617260041859180106023a00418020802560c660095826580256067e0095814a8025614b2009582428025614a200958245802560f460095836080256148e0095824780256186e0095804581652008302750020c182c00830a1f0020c2b1c0083000f0020c0104012b048f004ac1afc012b048b004ac31b4012b0485024040106073a0041830580106143e0041871980106103a004185918010617ba0041802080252020b00090082c182c020b0ab10082c2144020b04870082c120c020b047f0082c38cc020b09370082c24e4020b0bad0082c2854020b01390082c123c020b07870082c1eb4020b097d0082c0084020b048b0082c1214020b04810082c18cc020b047d0082c2fe4020b07d90082c1d94158100358004800d60c1600358147800d6051a00358148800d605120035804f800d600d600358289800d6143e00358563800d6156200358719800d60de200358591800d6006a01058254804160936010581ce80416151a0105868580416070a010581c8804160742010580a280416020a013584cb804d614c60135809e804d6156a01358181804d60c7e01358198804d616fe01358240804d608ca01358295804d6090a01358199804d6139e013583d1804d6011601358192804d60a4a0135864f804d601620e008082c182c020b028f0082c0a34020b02910082c0a24020b009f0082c2b1c020b0e330082c1bc4020b0b230082c0414026b0635009ac0474026b0485009ac02c4026b048b009ac1b04026b048f009ac022c1c010105830580416051e01058146804160522010580a38041601520105813a8041601760105854680416073a01058420804161c66010585918041601f601058082804d6004201358092804d6007e01358081804d61406013583c9804d61a5e01358693804d6007a01358415804d6134a01358143804d6079a013581c0804d609660135809a804de09a6013780a1816fa020b060b0082c0a3c020b028d0082c0a44020b01470082c09d4020b00bb0082c287c020b0ac70082c38cc020b06f10082c2144020b04870082c2e4c020b0b230082c04dc020b010500a4c18cc029304cb00a4c21a40293048500a4c2944029307a300a4c1b040293087100a4c022c193d010587198041617ba0105854680416073a0105830580416143e0105840e8041616460105804a80416050e0105802080416026a09928020c003c008300fb0020c02a40083028d0020c09ac008301490020c0104020b00b50082c0414029b08db00a6c1dd4029b082b00884052601520149850f805261562014982d1805260cba01498483805261286014981dc8052608fa014984a080526090a0480804ac2c8c012b060b004ac0a34012b000f004ac292c012b00fb004ac02a4012b0a8d004ac38cc012b081d004ac2144012b0487004ac120c012b047f004ac20c4012b081b004ac049c012b0707004ac02540293090700a4c21ac1201014785468051e073a014783058051e1562014784288051e090e014782418051e1c66014781848051e0fb2014781878051e027e0147852b8051e01f60147801f8051e004a003c805dc2a340177039d005dc38cc0177081d005dc1bc401770851005dc121c01770483005dc182c01770c43005dc1f5c017702db005dc313c017702d9005dc295c017700fb005dc02ec028f0025001e405160742014581c780516071a01458004805160c16014582898051608420145814780516051a0145814880516158e0145842880516090e01458241805161c660145820a805160806014580a28051e132e014785318051e06620147853a8051e0a560147852e8051e1682014784c98051e10b6014780b5834c2028b000900a2c182c028b042100a2c1054028b0b5f00a2c100c028b046b00a2c0e74028b027500a2c144c028b028f00a2c0a34028b029100a2c2b1c028b0ab100a2c38cc028b0b9300a2c2c8c028b014500a3c3524028f0a5d00a3c264c028f0d3100a3c094c028f010100a3c051c029300a900a4c0524029b099100a6c24fc029b044900a6c05bc029b024b00a6c0314029b026700a6c052c029b02bb00a6c0ac4029b052b00a6c297c10b5014b804c81a6a0293040300a4c182c0293051300a4c10840293028f00a4c0a340293029100a4c2ac402930b9300a4c088c029308a900a4c35340293044d00a4c1144029300ff00ed4051e0c160147850f8051e1562014784288051e090e014782418051e1b12014783ec8051e027e0147852b8051e005601478001816aa028b0a8d00a2c182c028b0a1f00a2c2ac4028b0e3300a2c2074028b06f100a2c2144028b048700a2c120c028b0c4300a2c1f5c028b02cb00a2c313c028b02d900a2c11f4028b0a5700a2c02dc028b00b900a2c003c028b048100a2c2cb4028b08c900a2c1214028b00e10488400d6001200358305800d6051e00358146800d6052200358563800d6156200358719800d6188600358591800d6126e00358532800d61272003585d6800d6006a01458247805160f0e014583d6805160caa0145835f805161212014585ef805160042014580588051609160145827f80516090a014582408051608fa01458538805160eca014582928051615820145847980516151a014583f3805161a9202c2804fc09d4013f060b004fc287c013f0ac7004fc2ac4013f0e33004fc1bc4013f028f004fc0a34013f0b93004fc2c8c013f0aeb004fc1ec4013f043b004fc10e4013f01bf004fc06f4013f0093004fc149c013f0937004fc2adc013f0315004fc28dc013f0d4b004fc02d4013f00b1004fc2a34013f0525004fc168c013f05a1004fc24c4013f0593004fc0df41499) (ReplayFast.packedGroup 3 0xab3004ac038412210041830580106051e0041814680106052200418558801061c6600418621801060596004180a080c6a007f060b001fc38cc007f0c43001fc2994007f00db001fc2f7c007f0e87001fc058409fd00358035800d6051200358004800d6084200358305800d6051e00358146800d605220035850f800d61c660035840e800d60de200358591800d604ea0035804f800d610820035801a800fe04c6003f80ce800fe035e003f80d9800fe0362003f80cd800fe020a003f8254800fe0936003f81ce800fe1a42003f81c2800fe0722003f81d0800fe0176003f80a3800fe14b6003f8054800fe1326003f8135800fe0082003f8010800fe024a003f801f80256016200958081802561406))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x410017c100c005f046b0017c2a34005f028f0017c0a34005f02910017c287c005f0ac70017c2144005f04870017c120c005f0e330017c310c005f0b230017c1f5c005f02f10017c0ba4005f02d90017c11f4005f0a570017c1194005f0bb30017c003c005f04810017c0bb4005f02a50017c3174005f04850017c00ac005f002f004ac2324012b) (ReplayFast.packedGroup 0 0x5f04210017c182c005f04150017c2d7c005f))))
def a15 : List (Nat × Nat) := [(23,0xfd06a033c1820be05d82dc15c09c03f81e40e006002080b0048011), (26,0x3f81fa0f8072033c1760800380184082011), (31,0x76a07e83901a80cf06081c00c0041), (32,0x1fa0de06a033c1820bc038018008201e), (79,0x7f03e01aa0c105d82000f80700308138082011), (130,0xed40e406a02b80e0061027010407c011), (165,0x10007903081780a0038010006402c014)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6b8020801ae0232006b8083801ae0842006b8563801ae1c66006b840e801ae1886006b820a801ae0806006b859d801ae00d60095804a8027e067e009f816c8027e0c66009f82328027e1b26009f82428027e068a009f815b8027e0916009f84b98027e091e009f80868027e19fa009f833082e32012b046b004ac182c012b0a1f004ac0e74012b0499004ac0e8c012b0d0b004ac0464012b0069004ac018c012b0513004ac2b1c012b0e33004ac2074012b06f1004ac0a34012b0b23004ac3144012b097b004ac283c012b000f004ac306c012b0d49004ac038c012b00e1004ac2444012b0485004ac1204012b047d004ac1f4c012b07dd004ac11ec012b0b29004ac217c012b0121004ac3224012b05cd004ac1b440d7d006b8235801ae0c16006b850f801ae158e006b8719801ae114e006b81af801ae0696006b8232801ae16a60c1a8020c182c00830a1f0020c2b1c00830ab10020c2144008304870020c120c0083047f0020c0a3400830e330020c2c8c008308990020c0be4008302930020c1f64008306cb0020c0c2400830aff0020c205c00830bf90020c164c0083007b0020c01e41b4900318004800c60c1600318147800c6051a00318148800c6143e00318558800c610a200318243800c609060031823f800c61c6600318621800c6126e00318532800c61272003185d6800c6142a00318247800c60ca6003183c3800c60f5a0031832a800c617be00318743800c612fa00318245800c60c9a0031850d800c609fe003184d5800c602c200318242800c6185a00318570800c6090200318319800c603660031823e800c617f2003183ac800c614e200318610800c60ece0031801880106024e004182d3801060b2e004182db801060b4a004181e880106078a091a801ec00bc007b0025001ec0024007b060b001ec0a3c007b028d001ec0a44007b0a1f001ec2b1c007b0ab1001ec38cc007b06f1001ec310c007b071b001ec2ba4007b049b001ec0dc4007b02f7001ec0dbc007b036d001ec0c84007b0365001ec1254007b06a5001ec24dc007b03a3001ec0f54007b039d001ec14ac007b01e3001ec332c007b06bf001ec342c007b0c2d001ec041c007b0119001ec0d34007b0973001ec315c007b05cb001ec0edc0f8100358004800d60c1600358147800d6051a00358148800d6143e00358563800d6156200358719800d60de200358621800d6152a003580df800d6037a00358517800d6146200358174800d606c600358717800d602c200358546800d60746003580db800d6036600358645800d6139a033e8017c0094005f00090017c182c005f028f0017c0a34005f02910017c287c005f0ac70017c2ac4005f0e330017c1bc4005f0b230017c00bc006b0a8d001ac1c6c006b0ae9001ac126c006b0371001ac0c84006b0495001ac1a94006b0937001ac0154006b0ccb001ac1e1c006b07ad001ac1afc006b0909001ac0d34006b0525001ac1d94006b00a1001ac19bc006b0005054b400be0012002f8305800be051e002f8146800be0522002f8017800d6004a0035850f800d6158e00358558800d61c6600358591800d6006a003d801e8010609520041824c80106073a004181d1801061a160041805e80106020e0041808c80106007e0041832a801060d7e004184848010601420041834c8010612e60041822f801060132004180868010619fa00418054801061b120041854880c3a007f0499001fc12a4007f0879001fc0e8c007f0e33001fc2074007f04df001fc2f74007f0a3b001fc3544007f061b001fc1ee4007f0503001fc0434007f00f7001fc199c1719003d8004800f60c16003d8147800f6051a003d8148800f61c66003d849b800f6020a003d80ce804f2006b0275001ac0024006b060b001ac0a3c006b028d001ac0a44006b0ac7001ac2ac4006b0e33001ac1c6c006b049b001ac0c84006b0365001ac1a94006b0937001ac0414006b0465001ac14ac006b07ad001ac0674006b09cb001ac273c006b076505a8400be0c16002f850f800be158e002f8147800be051a002f8719800be037e002f80de800be0126002f804f800be1462002f81b0800be017a002f81d1800be151a002f81ce8342a004b00090012c182c004b05130012c1084004b028f0012c0a34004b02910012c287c004b006b0012c00d4004b011b0012c00fc004b04a90012c126c004b039d0012c2a34004b0d0b0012c00f4004b002f0012c0094008309970531400be0012002f80cd800ba007b03a1001ec2144007b0487001ec120c007b060b001ec0a3c007b0e33001ec0cd4007b0a75001ec26ac028100258020800960742002581c28009605120025830580096051e002581468009605220025850f80096007a0025801280256135601408012c0e84004b03850012c2a34004b039d0012c182c004b0e330012c229c004b034b0012c3744004b03350012c0d4c004b000f0012c2d4c004b09490012c03ec004b092d0012c00940655003d8546800f6073a003d8305800f6051e003d8146800f60522003d850f800f6158e003d8428800f6090e003d8241800f61c66003d8621800f60fae003d8178800f605b6003d8174800f605b2003d852b800f601f6003d85d9800f6004a003d8152800f611c2003c8017c0e84005f00090017c182c005f05130017c1084005f08510017c121c005f04830017c0a3c005f0e330017c1054005f0b5f0017c00bc012b0997004ac298c012b0335004ac050414e90041830580106051e0041814680106052200418558801061c660041818d80106135600408017c0e84005f038d0017c2a34005f060b0017c2104005f02890017c144c005f04210017c0a3c005f028d0017c0a44005f0a1f0017c38cc005f081d0017c2c8c005f04150017c2d7c005f00410017c00bc012b0141004ac3524012b0a5d004ac2254012b08a7004ac130c012b034b004ac3744012b0335004ac0afc012b04b7004ac137c012b000f004ac0d9c012b0b53004ac2524012b00ab004ac1e1c012b032b004ac240c18b9) (ReplayFast.packedGroup 4 0x318012800c6005e0031801a800c60bb200318004800c60c1600318289800c6051e00318146800c605220031850f800c6156200318719800c60de200318428800c6090e00318241800c618860031801e800c6006200418254801060932004181ce80106074600418685801060082006b84cb801ae033a006b8531801ae00d6007b803d802560caa009581f28025607c6009582318025200f7060b003dc0a3c00f70513003dc265c00f70a63003dc067400f7028d003dc0a4400f70a1f003dc2ac400f70e33003dc207400f7085d003dc273c00f709cd003dc06d400f701b7003dc287400f704c3003dc0cd400f7032b003dc137c1b65006b812d801ae051e006b83ec801ae14de006b86a282e120083060b0020c0a3c0083028d0020c0a4400830a1f0020c12a40083039d0020c1264008303a30020c342c0083005d0020c2b1c00830e330020c2e4c008300410035c01ac00f70095003dc1e1c00f706bf003dc21c400f30def003cc01ec00f3007906d2402560232009580838025609520095840e80256051a0095804a8027e0da2009f830a8027e023e05cc804ac2f74012b04df004ac04ac012b0107004ac12a4012b03d5004ac0a34012b0a7f004ac1e4c012b0911004ac140c012b0485004ac0eec012b0b8b031a401ae0c16006b8147801ae051a006b8148801ae143e006b8254801ae073a006b824c801ae0746006b8685801ae00ba))
def a16 : List (Nat × Nat) := [(18,0x1fc0fd07c039019e0bb04001c0082011), (23,0x1fc0f8072033c1760800380184082011), (24,0x1fc0f8072033c176080038010407c011), (26,0x3f81f80e406a833c1760800380180082011), (31,0x3b59abc2f817807e03e010007f038018408a041), (60,0xed60fc07c013408a04101f00c002200e)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3d8147800f6051a003d8148800f61562003d800c800f6002e003d8017800f60062003d850f800f61c66003d840e800f609be003d849b800f60986003d801e80106132e00418020801ae04ca006b802a801ae1356006b8035801be0852006f80b0801be1a46006f842e801be1436006f84e9810c200d70ac70035c0a3c00d70e330035c310c00d708970035c0ba400d701330035c14ac13bd0055830580156102e00558146801561c660055857580156023600558292801e2008309970020c2b1c008306f10020c0a3c00830bf50020c2fdc00830abd0020c217400830a1b0020c26ac008307e104ee400f61c66003d840e800f60012003d8305800f6051e003d8146800f60522003d8558800f6004a003d800c800f6002e003d826f800f60986003d8095800f60232003d8017800f60062003d8563800f60de2003d8020800f60d82003d801e80156073e06368020c38cc0083081d0020c137c008304c30020c2f74008309370020c182c0083028f0020c0a34008302910020c2ac4008300190020c287c00830c430020c2e4c008305090020c205c0083006f0020c21c4008306d10020c01e40083042b0020c046c008309ab0020c0504008302e10020c0b64008306f703bd400f61c66003d85ee800f6126e003d826f800f60c16003d8147800f6051a003d8148800f6143e003d8563800f6103a003d8378800f61886003d8360800f617ea003d85fb800f6090a003d831b800f61436003d8240800f60c66003d823e800f60fae003d8214800f6150a003d8440800f60932003d81d2800f6021e003d845e800f60da2003d837b836a20063060b0018c0a3c0063028d0018c0a4400630a1f0018c2b1c00630ab10018c38cc00630c430018c0b2c0063031b0018c0c440063031d0018c1b2c006303150018c05840063039f0018c0e740063052b0018c06f400630a870018c342c0063031f0018c0464006303d50381400be0012002f8305800be051e002f8146800be0522002f8558800be004a002f800c800be002e002f850f800be158e002f8719800be0de2002f8621800be1726002f838d800be15d2002f824d800be06de002f81b6800be0642002f81b2800be06b2002f824a800be126e002f81ce800be03c6002f8295800be037a002f81cf800be1996002f83c3800be0d7e002f8611800be1a16002f8242800be10e2002f81a6800be00ba002f8033800be00d2002f8240800be1be6002f8572800be08fa002f813f8319200330e33000cc1bc40033060b000cc2a3400330a23000cc1c6c0033049506654005e04ea001780128005e0012001783058005e051e001781468005e05220017850f8005e158e001785588005e1c66001783788005e10a2001780178005e00620017800c8005e09520017801e8005e04b6001784cb8005e00820017800b801561a42005581cf8015607420055855a8015606460055831b80156098a0055814b801560dae005583e9801560916005583d1801560d82005586b28015608f600558247801560116005581a78015610be0055801a801560a3e005582928015601620c6a800bc0024002f060b000bc0a3c002f028d000bc0a44002f0ab1000bc2b1c002f0a1f000bc0094002f002f000bc0064002f04a9000bc00f4002f0041000bc02a4002f0e33000bc2c8c002f005d000bc018c002f00bd000bc04ac002f07bf000bc1dd4002f0a03000bc005c00ab0787002ac1afc00ab0909002ac117c00ab007d002ac026c00ab0593002ac002c00ab0007002ac26ec00ab009102d94005e1646001780048005e0c16001781478005e051a001781488005e1562001785638005e143e001780128005e005e0017800c8005e09520017801e8005e0082001780548005e017a001783ba8005e1c660017840e8005e0de20017813a8005e189e0017802f8005e00ba001784cb8005e073a001780188005e18860017801a8005e0d82001785fa8005e090a001782408005e08fa001785bf8005e002e005582928015608c2005581bb8015606f2005582c58015604ce005586328015601320590800bc18dc002f0063000bc31f4002f00170382401060c160041856380106156200418719801060de20041814680106164600418188801060fb20041836580106073e0041823e8010617a6004180458010609020041805e80106090a0041870080106091e048a801ec09d4007b060b001ec287c007b0ac7001ec2ac4007b0e33001ec1bc4007b028d001ec2144007b003d0020c34840083039f0020c0c44008306370020c13140083033b0020c122c008306c10020c12040083000f0020c123c00830c710020c02c40069003d813a800f60c16003d850f800f6158e003d8719800f6103a003d8378800f6051a003d85c9800f61646003d802e800f600c6003d805e800f6027e003d8627800f60152003d801e801060f0e0041835f80106121200418438801060b260041803e8117a007b0b23001ec182c007b028d001ec1dd4007b0e33001ec2074007b06f1001ec00d4007b06c1001ec1214007b0633001ec003c007b0907001ec005c0b4500358719800d616460035804583802002f0485000bc18dc002f0481000bc198c002f047d000bc187c002f001703ee4006600120019830580066143e001985638006615620019871980066126e001985d680066091e001983c3800660d7e0019824580066090a001982408006608fa001983ec8006618420019829280066004200188018c38cc006306f10018c0a3c0063028d0018c1e14006301bd0018c024c006306370018c0d84006300bd0018c0e7c1a41002f8004800be0c16002f8719800be15d2002f824d800be06de002f8190800be06b2002f849b800be073e002f83c3800be0d7e002f8690800be0a4a002f802e80062004b00090012c182c004b028f0012c0a34004b02910012c2b1c004b0ab10012c38cc004b00250017c00bc006300350018c00c4007b0a8d001ec2ba4007b036d001ec0c84007b0365001ec26ac007b01e3001ec0154007b052b001ec277c0699) (ReplayFast.packedGroup 3 0x28f0020c0a34008302910020c287c00830ac70020c38cc0083048f0020c1e1c008307ad0020c1ec4008306550020c1afc0083048b0020c18c4008304850020c12040083047d0020c3084008300410035c265c00d7085d0035c01ac00df09ab0037c286c13a5006b8247801ae0916006b8242801ae0902006b823e801ae0012006b8305801ae0f62006b83d6801ae0f0e006b8719801ae103a006b844a801ae0986006b8292801ae0ece0ac08020c310c008304850020c12040083047d0020c1f5c008304290020c099400830e330020c20740083060b0020c0a3c0083028d0020c2e4c008308710020c18cc008300790020c315c008302730020c1d9c00830dcf0261400f60012003d8012800f60c16))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4a90018c0e7400630d0b0018c09840063039f0018c0e8c00630b350018c18dc006303550018c1c3c006307850018c078c1509002f8004800be004a002f8305800be051e002f8146800be0522002f8558800be0032002f800b800be005e00318018800f61c66003d8020800f6126e003d801e801ae073a04a88020c018c008300090020c182c0083) (ReplayFast.packedGroup 1 0x18c182c0063028f0018c0a34006302910018c287c00630ac70018c38cc0063081d0018c1bc4006304df0018c24dc006306a50018c130c0063))))
def a17 : List (Nat × Nat) := [(11,0x1fc0f8072033c100070030810407c011), (12,0x3f81820ba04f01c008203f), (18,0xfe07c039019e0bb04001c0082011), (23,0x14107f03e01c80cf04001c0082011), (24,0x1abc2800f80678304174080038018008203e), (26,0x1abc2c00fe07c02000e00610268114082011), (42,0x76b07f03e01aa0c1038018009a04101f00c003e011)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x11830580046025600118012800460022001d800e800d619a200358240800d6090a00358262800d60f1e003583d48380a003b0e33000ec24dc003b04a9000ec0094003b0011000ec04ac003b0107000ec01a4003b0063000ec017c003b005d000ec0e74003b049b000ec2074003b04df000ec130c003b0bdd000ec1bc4003b060b000ec0a34003b0c43000ec2c8c003b002f000ec1214003b0637000ec1204003b0ed9000ec11f4003b0635000ec1f5c003b0b7f000ec2b5c003b0a4b000ec2ea4003b0633000ec00d4003b07d9000ec02b4003b05d1000ec31f4003b001d001ec2c940fb900358621800d608fa003583eb800d60c1600358684800d619ca00358711818f2005f039d0017c29a4005f04930017c38cc005f048b0017c1e14005f078f0017c1ea4005f0a6b0017c1b74005f0da90017c169c005f00f70017c03e4005f0111026040046010e00118031800461c660011849b8004609360011840e8004609be00118261800460de20011842880046090e00118241800460c1600118591800460022002f85db800be19a2002f8669800be1826002f85bf800be0902002f8683800be090a002f867c800be0f4e002f8535800be015a002f82e8800be1bf606848008c182c002305130008c1084002301070008c018c0023005d0008c0e7400230e330008c24dc0023049b0008c2074002304df0008c130c0023028d0008c310c00230b230008c0044005f04850017c1204005f047d0017c1f5c005f0b7f0017c0584005f0ad70017c361c005f0a4b0017c093c005f00ad0017c1a14005f0c7d0017c092c005f07dd0017c250c005f0a550017c381c005f0283030a400460c1600118289800460256001180348004600ba0011871980046103a0011837880046051a0011842880046164600118245800460f0a001183ce800460f1e00118535800460dba00118646800460b4e00118601800460e7600118008800be01f6002f823e800be17fa08988012c019c004b00630012c0174004b0e330012c24dc004b049b0012c2074004b04df0012c130c004b06f10012c182c004b028f0012c0a34004b0c430012c2c8c004b0ab10012c287c004b02ef0012c12fc004b0a9f0012c339c004b03190012c10a4004b048b0012c2b0c004b02650012c205c004b00550012c1214004b04810012c11f4004b0b7f0012c1494004b0c7d0012c01e4004b05a30012c0af4004b09430012c373c004b0df305294004e002e001387198004e0de2001380048004e0c16001385918004e04ea0013800980096151a0025802c800960e3600258574800960936002581b48009606de0025824a800960d4a0025849b80096178a00258665800960f0e002583d6800960f6200258242800960d42002584928009609020025823e800961c62002580588009608be002582d980096118600258048800960d7e0025804d81f02002700170009c29a4002700090009c182c00270e330009c310c002700250009c004c005f002f001ac123c006b07b1001ac1954006b063b001ac122c006b0485001ac1204006b047d001ac3344006b0d5f001ac2474006b0c53001ac31a4006b0ca1001ac0e5c006b0399001ac18d4006b0cdd0196400be1c66002f840e800be0de2002f8428800be0c16002f8591800be126e002f85ee800be0952002f824d800be1abe002f8690800be0902002f850f800be090a002f8262800be0f1e002f83d4800be189a002f80978380a002702750009c005c002700090009c2144002704870009c120c0027047f0009c182c0027028f0009c0a3400270e330009c310c00270b230009c0174002700bd0009c00bc0027048f0009c1eb4002707b10009c19540027063b0009c24240027048b0009c2494002705b30009c1214002704810009c11f400270cd10009c38c4002707d70009c091c002709590009c1cec00270013001ac228c006b0869001ac0264006b019f001ac1f74006b0d7d0550400be0256002f8083800be017a002f8031800be004a002f813a800be1c66002f840e800be0de2002f8305800be051a002f8621800be1646002f849b800be006a002f8254800be0936002f8673800be073a002f85e2800be014a002f8626800be124e002f8461800be090a002f831b800be0cce002f804c800be17ea002f8240800be1db2002f84bc800be08fa002f831a800be19420cfa8012c29a4004b060b0012c38cc004b0c430012c0094005f002f001ec123c007b07b1001ec18ec007b048b001ec1214007b0481001ec11f4007b0cd1001ec357c007b07d7001ec2474007b0c53001ec0b04007b0397001ec35240c69002f8305800be0a26002f8534800be1c66002f840e800be0de2002f8428800be090e002f8591800be126e002f85ee800be0952002f824d800be06e6002f86af800be1a42002f8240800be143e002f8669800be1826002f8242800be014a002f8665800be189a002f8535800be025e002f8617800be0b4e002f807d81332004b02750012c38cc004b081d0012c182c004b0c430012c2c8c004b005d0012c0094005f048f0017c1ec4005f063b0017c2424005f048b0017c2104005f04850017c1204005f047d0017c3344005f0e310017c3acc005f024706a94009602560025805e8009600c600258305800960a260025813a800961c660025840e800960de2002581468009616460025849b80096006a002582548009609360025867380096189e002585e280096189a002580528009615ee00258493800961d6e0025824280096118600258333800961a0a002585a780096090200258049800960766002581da80096033a0025823e80096105e002582e8800961bca07d8800bc0024002f060b000bc0a3c002f028d000bc38cc002f0c43000bc0a44002f0ab1000bc2b1c002f0a1f000bc0094002f0019000bc005c005f002f001ec00c4007b048f001ec122c007b0631001ec1214007b0637001ec1204007b039f001ec11f4007b0d0b001ec34ec007b07d7001ec0e74007b0399001ec0b04007b036b001ec220c0659) (ReplayFast.packedGroup 3 0x1d87588294200230a690008c38cc0023081d0008c1bc4002308510008c121c002304830008c182c00230c430008c2c8c002304df0008c24dc00230bdd0008c130c002304a90008c126c002303730008c0e7400230011000ec342c003b0a1f000ec2edc003b0cd1000ec334c003b07d7000ec2dfc003b0481000ec1214003b048b000ec1e14003b079d000ec1e3c003b07a9000ec332c003b07a3000ec1e9c003b0a6b000ec3724003b06dd000ec1a84003b0cf9000ec0094003b077b000e40096024e00258096800960b46002586fd81682003b0cd1000ec2144003b0487000ec169c003b0c2f000ec03ec09990011871980046126e0011824d800460952001185ee80046103a001183788004610a2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xcd1001ac182c006b028f001ac2c8c006b0513001ac300c006b0d87001ac32bc006b0593001ac093c006b00ad001ac241c006b05d1001ac1a14006b0255001ac0914006b0b55001ac250c006b024d001ac092c006b0611001ac096c006b0405049440076091e001d824580076090a001d82408007619a2001d8305800760f66001d859180076192a) (ReplayFast.packedGroup 1 0x1ac310c006b0481001ac11f4006b07d7001ac0024006b0161001ac018c006b005d001ac10a4006b))))
def a18 : List (Nat × Nat) := [(8,0x1abc1fc0f80670304100070030010407c011), (9,0x7f03e01c80800380184082011), (11,0x7f03e01c80cf04001c0082011), (14,0x1ab8aa8110060813c082011), (18,0x70232e955038a17f03701780a004f01f008003e00e), (23,0x1d00e046b0357997438a17e07f033810007f03c810407c030), (26,0x6340a083901c20d405d82100fe050027810407c011)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2b83b9800ae0ef2002b8002800ae08fa002b8015801060922004183c2801060f3a0041836080106095a0041835880106007a0041813f8010613ea0041842e801060042004180208014604e600518051801460d9e005184e9801461bc2005180e480146039600518527801460a620051805482352008300390020c1ac40083008f0020c2c8c0083065b0020c2e74008305b30020c37840083009b0333400860c16002185638008615620021842880086090e002182418008608fe00218621800860e2a0021805480082007b039d001ec2144007b0487001ec120c007b08cf001ec2da414ad002b8305800ae051a002b83bc800ae10a2002b8243800ae0906002b8719800ae1646002b8551800ae13e6002b86e38295a0043060b0010c310c00430b230010c1244004306c10010c2b2c0959001b83438006e0ebe001b836783ada000b008f0002c310c000b0b230002c1f5c000b07d90002c02a4000b0b9d0002c16cc000b02710002c09b4000b00990002c1fa4000b086d0002c1f74000b03f50002c11d4000b03ef0500400060022000180478000604ea00018004800060c160001814780006051a000181488000615620001826f800060d4a000184c180006007200018621800061726000185918000609360001845280006073a00018002800061a2e000186908000608f20001813080006071a000181cf8000607420001800b80006090a0001831b8000609020001823e800060c7e00018528800060fae000183ec800061416000184a48000619d600018060800060002001b82928006e11d6001b864e8006e10da001b83ee8006e0056001b820d8006e17aa001b85e78006e1a92001b82d78006e12ae076a8000c0a34000302410000c205c00030001000dc0ddc00370957000dc0d240037000f04124005e0d0e001783458005e0a02001783478005e011e001780048005e0c16001781478005e051a001781488005e158e001785588005e0072001784288005e090e001782418005e0d82001780098005e08fa001782648005e14ae001782408005e098a001780608005e0012001783058005e0f46001783d48005e0f3a001783c28005e073a001781478005e051a001781488005e15620017801c8005e10a2001782438005e09060017823f8005e12ae001782658005e13ea001784fe8005e17f2001785338005e1c2204cc8009c182c002706870009c1404002707a30009c1e3c002707850009c09d400270c430009c2c8c002707d70009c1f6400270a0b0009c1c74002705250009c320400270c610009c00840027086d0009c1f74002703f5063740016093600058343800160a020005826f800160d4a00058452800160022000580478001604ea00058004800160c160005814780016051a000581488001615620005801c8001616460005802e80016017a00058627800160ee6000580028004e090a001382408004e08fa001383ec8004e14160013864c8004e18ce001385288004e0a4a001381bb83712000b00110002c023c000b00090002c182c000b028d0002c00e4000b00f30002c1de4000b049b0002c1a1c000b05010002c137c000b06a50002c2294000b02750002c02f4000b0c4f0002c019c000b03750002c29f4000b068f0002c0a3c000b02910002c2b1c000b0ab10002c2144000b04870002c2c8c000b079d0002c1e8c000b06c10002c004c000b047d0002c1204000b00190002c132c000b00170002c265c000b0ab50002c1314000b001b0002c033c000b0005001ec34ac007b0b0905d14006e08fa001b84288006e090e001b82658006e011e001b83058006e051a001b801c8006e01e6001b83bc8006e020e001b80328006e0906001b85048006e14ae001b86b28006e119e001b845d8006e099a001b81e38006e111204ee800cc1a1c0033068b000cc1a3c00330039000cc214400330487000cc120c0033047f000cc1d7400330bf9061c4005e0012001783058005e0a260017823e8005e0902001781478005e051a001781488005e10a2001782438005e0996001784cb8005e10ba0017855a8005e033a001786148005e13a2001785308005e140e0d3c8009c1a1c002705010009c1e8c002707d90009c282c00270525062a40046001200118305800461c6600118621800460de20011800b8004600260011800880066151a0019838d8006615d20019824d8006605ee001981b48006606de001981b680066092a0019849b8006619960019832a80066003a0019800d8006602060019801e8006600320041868482cfa007b060b001ec38cc007b06f1001ec2a34007b071b001ec1254007b0ccb001ec1214007b0481001ec11f4007b049b001ec24dc007b0655001ec1ec4007b048f001ec310c007b02f7001ec0584007b0429001ec098c007b028d001ec2e4c007b0b23001ec144c007b0d87001ec093c007b0051001ec1f94007b07e7001ec2a5c007b0415001ec3524007b0403001ec0964007b02c3001ec2d04007b085b001ec05ac007b0b0f001ec34c4007b0283001ec264c007b09bf001ec26f4007b0a8b001ec0544007b050f03184004600260011800b8004614d200118004800460c1600118146800461c660011862180046164600118008800f6091e003d8329800f60f0e003d832a800f60c76003d8245800f60c9a003d83d9800f6090a003d8240800f608fa003d8668800f6007a00418685801061a76004181ce80106072e00418160801061942004181b78010606d60041844e80106114600418254801060c6a004185138010619f6004183b780106015a0041856a83082007b0009001ec310c007b048f001ec122c007b0485001ec1204007b047d001ec1f5c007b0429001ec182c007b07b3001ec1954007b07b1001ec0a3c007b0e33001ec0174007b006d001ec0074007b0895001ec2ba4007b0161001ec00d4007b0637001ec2b9c007b0287001ec2ef4007b023f001ec2a14007b01f7001ec2ebc007b0551001ec373c007b0411001ec1444007b09fb001ec27fc007b057f001ec0fbc09ad) (ReplayFast.packedGroup 3 0xa51002ac030400ab0cf5002ac259400ab0c9d002ac16bc00ab04d1002ac003c00ab05fd02f440146011e00518004801460c1600518146801460072005181478014605220051855880146000a0051807a801460ef20051805c80146016e00518097801460fb200518621801460fae005181ce8014610a20051824380146090600518240801460082005184cb8014618520051865380146030a005180da80146036e005183158014614b60051806080146148e05ac8020c132c008309f50020c2bcc0083000f0020c38440999002b81ce800ae011e002b813a800ae0012002b8305800ae051e002b8146800ae0522002b8563800ae1562002b801c800ae1646002b805e800ae01e6002b8083800ae0256))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5183bc801460212005181ce801460722005183ec80146015200518097801460f260051832d80146016e00518058801460742005181cf80146071a005181308014604ea005185638014610a200518248801460f0a0051836080146095a005183588014600aa005182408014600a204c4802ac0e8400ab038d002ac0e7400ab0039002ac182c00ab) (ReplayFast.packedGroup 1 0x5180478014600120051830580146051a0051801c80146051e00518148801461562005180028014601ea))))
def a19 : List (Nat × Nat) := [(0,0x1abc1fc0f8072033c10007e030810407c011), (2,0x17402c00c104f02000fe0790388184082011), (8,0x3f81f00e404001c0082011), (9,0x1da8d5e65d2e8030417809e04001840a004d02080f8060011), (11,0x76a35799741fc0e406782f0100079038818408203e01d00b0048011), (12,0x3b51abcba217007f03e018209e04001c40c804d02080bc022004), (13,0x3b51abc28208003f81c40c806102a014007c020), (16,0xd6065d060827010007f038818409c041), (21,0xd5e65d0a083f81c80cf04001fc0f2071030810407c011), (30,0x2e885c018208003c81c40dc061028013408203e), (32,0x18d8bf217e09703f81a80c105d82b810007f03c81c40c806101f00c003e011), (40,0x3581974ba00fe07e839019e08003f81e40e206102080f807a011)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x41805f81a720043039d0010c00240043060b0010c0a3c0043028d0010c0a4400430ac70010c2aa40043008d0010c0584004306c10010c2fec00430bef0010c140400430a870010c1a1c004304990010c0e8c004303d50010c345c004301070010c0464004307350010c284c004305a90010c1ed4004300f7047c40016000200058004800160c160005814780016051a000581488001609be00058352800161306000580088001618860005824d80016114a000581ba800160d0e00058347800161232000581ce8001614fa000582808001609860005800280086090a002182408008608fa002183eb800861416002182148008602c2002180108010600560041868b8010608f2004184098010603ee004187178010616320a868015c182c00570ab10015c11f4005707d90015c00e40057028d0015c2c8c005700f30015c3264005707790015c2944005700c10015c233c005704590015c145c005703c70015c13bc005703c10015c0f0c158900218004800861886002182408008608fa002183eb8008602c20021830580086051e0021814680086052200218558800860fb20021824d800860d0e0021828080086073a002185638008609be002183528008613060021801c8008616460021804680086184a002185fb8008617ea0021831980086150e002180078008608f2002181ea800861a2e0021803480086020e0021808c8008618760021835980086115e0021845680086074a0021830f800860b960c628002c126c000b06870002c1404000b04910002c0004000b04df0002c130c000b068b0002c1a94000b08a50002c0e74000b068f0002c0024000b060b0002c0a3c000b028d0002c0a44000b0ac70002c2ac4000b09830002c0044000b00390002c2144000b04870002c120c000b047f0002c38cc000b0b230002c309c000b07850002c1ea4000b07a30002c1b04000b04ad0002c00140043047d0010c005c004304cb0010c27d400430bf90010c006400430db10010c397c004300eb0010c295c00430d170010c3164004307910010c11e400430bb303ed4005e0f3a001784cb8005e10ba0c1e8002c126c000b06870002c1404000b060b0002c1e14000b09ab0002c0a3c000b028d0002c0a44000b0ac70002c1b04000b07a30002c38cc000b0c270002c0e74000b0ab10002c137c000b06a50002c260c000b00390002c310c000b0b230002c1f5c000b07d90002c282c000b04290002c0504000b05250002c11e4000b03a30002c0f54000b0d170002c0174000b01190002c19b40b2500018004800060c160001814780006051a0001814880006156200018008800060072000186218000616460001813a80006011e0001800080016002e000582428001609020005823e800160fae000583ec8001608520005805480016000a0021825480086141600218010800ae00560041831b80106073e004186b78010619820041869d80106197e0041812f801060c7a004185288010610da004183ee801060c6a004185ea801061292004181fa80106154a0041866e801060c66004183c68010601be0041847880106001e0c6e8015c2c8c005700090015c182c0057028d0015c00e40057008f0015c0a3c005702910015c2ac4005704810015c11f4005707d90015c02a4005704a90015c008400570c430015c1f5c00570ac70015c137c005706a50015c260c005705130015c00ac008303a30020c0e84008304ab0020c18fc00830a510020c33ac008300410028c09fc00a300df0028c298c0c6500418254801060d0e0041805480106011e004180208014602620051807a801460b4e0051847f81692008304a90020c1a1c008305010020c2464008304df0020c16740083059b0020c1d240083083b0020c2fd4008303c90020c1c2c008309570020c1694008303470020c04a40083000f030b400ae1886002b8240800ae08fa002b83eb800ae0c16002b85c9800ae1982002b869d800ae197e002b831e800ae10da002b83ee800ae0c6a002b84a4800ae0fda0d7a8010c1a1c004300f30010c3adc0043077903af4001600120005830580016051e000581468001605220005855880016090a000582408001608fa000583ec80016015200058621800160fae0005813a8001600720005859180016000a0021805e80086016a002180588008618fe00218690800860a0e00218436800860fba002181d0800860c6e0021820d80086120e0021831f8008617aa002180078008612ae0632800bc0004002f0011000bc023c002f0009000bc182c002f028f000bc0a34002f0291000bc2b1c002f0039000bc2c8c002f00170010c12a4004306870010c14040043078f0010c1ea4004306c10010c1b3c0043075f0010c1df4004305a70010c1694004308ff0010c03d40043059d0010c1ac4004303bd034e4005e011e0017801c8005e0012001784288005e090e001782418005e0c16001781478005e073a001780158005e1a2e001786908005e04c2001781c68005e0722001781cf8005e07420017800b800860932002180288008608fa002182648008614ae0021824080086098a002180108010600820055813f8015601be0a608020c03040083039d0020c2144008304870020c233c0083081f0020c29e400830dcb0020c094c008302830020c2c3c099900218060800860012002184a48008608fa002181ce80086011e0021830580086051e00218146800860522002185638008615620021801c8008610a200218243800860906002183c2800860f3a002183d4800860f4600218360800860042004184ab801060996004184fa801061bf2004184678010611ea004184fe801061a92004180988010601d60041804c8010600820055838c8316200a303910028c0e7400a3008f0028c002400a3060b0028c0a3c00a3028d0028c0a4400a30ab10028c00e400a307d90028c001400a300a90028c04bc00a300f50028c042400a3065b0028c1e4c00a307790028c269400a30051002ac140400ab09f3002ac1bbc00ab0dbf002ac0f240b49) (ReplayFast.packedGroup 3 0x21002cc000400b30009002cc182c00b3028f002cc0a3400b30291002cc2b1c00b30039002cc214400b30487002cc2c8c00b3005d002cc01a400b300f3002cc1de400b30041002cc140400b306eb002cc284400b306d5002cc27cc00b30aa7002cc37fc00b307a5002cc132c00b30bfb002cc2fbc00ab0a1b0611401060012004183058010600720041814780106051a0041814880106158e00418010801060082005583bc801560f0a005583ce801560d82005583588015600a2005580b080156150e0055803c80156093200558123801560d720055813f8307a00a304df0028c130c00a3089306f040106051a004183bc801060d0e004183af801060a0200418581801060b3a0041836080106018e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6d8148801b61562006d83ec801b6158e006d801c801b61646006d83c2801b60f3a006d83c7801b60f46006d8360801b60082006d8076801b601d6006d802f801b60932006d8035801b602c20a868035c2b4400d7052506404017e0d0e005f85058017e0da2005f82928017e12d2005f848381f7200b30011002cc001400b30c43002cc1f5c00b3) (ReplayFast.packedGroup 0 0x1b61886006d83eb801b60042006d8004801b60c16006d8147801b6051a))))
def a20 : List (Nat × Nat) := [(0,0xd5e0fe07c039019e080030810407c011), (2,0xd5e0fe07c039019e08003f010407c011), (11,0x358197438a0e4070833c15e04e), (16,0x32e839019e09d04001fc0f2071028810407c011), (21,0x74037697e0aa814106082000fc07903901c40a004e02080f8044011), (32,0x3581abccba17007c039019e09d04001fc0f2071030010407c011), (40,0x1abc2e00e003f81e40e206a03201800a0030), (42,0x55407203841a80cf06282bc10804e), (44,0x6af32e97402820fe07c039019e08003c810407c011), (47,0x76a357974023c11006082740fe07102a013407c030010007c022004), (53,0xd5e5d008803801a80c1030014009a041018007c022004), (54,0x3581abccba5d007c039019e08003f81f00f2071030010407c011)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa510039c17d4136d006380b08018e0c16006381478018e1886006385c98018e152a006387178018e0fda006380db8018e036609ee8020c2b1c0083028f0020c2fdc00830bf50020c286c0081005980798016608fa0059801c801660c1600598146801661646005985688016600a20059864c8016601a200598467829420067039d0019c00240067060b0019c0a3c0067028d0019c0a4400670ab10019c000c006704850019c12040067047d0019c1f6400670c430019c1f5c006700050019c2b1c006700110019c00e400670b930019c023400670bf70019c2fd4006700190019c141c00670d0b0019c18dc0067038d0019c0e840067063f0019c2944006709490019c255c006700c10019c18cc006700df0019c003c006708ef0019c18d4006704150019c066c00670d490019c100c00670af10019c2cbc0067003302d6400660022001980468006604ce001980048006618860019800180066090a001982408006608fa001983eb8006608520019830580066051e0019814680066052200198558800660fb20019800280066158e0019801c800661c66001985918006600c6001980348006602560019800c80166150a005980208016600de00598273801660c66005984d280166155a005985078016600b2007383e9801ce003e0073823d8217a00df09ab0037c265c00df0abd0037c217400df09d30218401660d160059801c801660c16005981468016601e6005983bb80166020e005980348016600ba0059804680166073a0059823e801661c660059859180166155a00598007801660fa6005985258016608f60059842f801661bda0059836880166074a0059854d801660182005980748016614a2005986d282aea008309ab0020c09fc008300df0020c18cc00830abd0020c2174008309d30218400660256001980798006604ce001980048006618860019800180066090a001982408006608fa001983eb8006608520019830580066051e0019814680066052200198558800660fb2001980028006600020019826f8006600220019801c800660986001984498006615a2001984d2800660032004183bb80106003e004184ef8010604e60041858d801060b4e004182d28010614a60041807b8010602260836800fc00e4003f060b000fc0a34003f00f3000fc1ddc003f0069000fc0174003f0485000fc2c8c003f0633000fc003c003f0c1d000fc292c003f088d031b4006600020019844980066134a0019826f80066098600198343800660006001982428006609020019823e8006615a2001980838006600c60019813380066073a00198004800661886001983eb8006608520019830580066051e0019814680066052200198558800660fb200198002800660022001985918006604fe0019806f800660d9a001980738006618ca00198319800660b9e001981eb80066190e00198039800661716001984ef8006602460019845a800660a4a0019852980066003e05a08001c0014000700010001c00240007060b0001c0a3c0007028d0001c0a4400070ac70001c2ac4000704df0001c0044000700390001c2144000704870001c120c0007047f0001c38cc00070c430001c2c8c00070003000cc3584003304a9000cc1a1c0033068f000cc14040033068b000cc130c0033079d000cc1e3c003307a9000cc1e8c003306c1000cc309c00330017000cc286c0033075f000cc01040033047d000cc1204003304cb000cc006400b30bf9002cc03ac00b300f1002cc360c00b30c59002cc165c00b305b7002cc295c00b30bb5002cc009c00b30c050487401060952004183af801061232004183438010609be00418352801061306004183eb801060fb20041821480106150a004183688010609560041835c80106026207628001c0014000700010001c0044000700390001c0024000708510001c121c000704830001c0e74000700590001c11f4000704810001c0104000705010001c1bac000706d50001c000c00df00210037c03cc00df00ef0037c042c00df0d0b0037c0e3400df03910037c0e7c00df03a10037c131400df0a570037c030400df09650037c16bc00df05a90037c133400df02530037c0a0c161d0021842880086090e00218241800860c1600218146800860ef2002184f9800861b8e002184678295a000706870001c11f4000704810001c0e74000700090001c182c0007028f0001c0a34000702910001c2b1c00070ab10001c00e4000708510001c121c000704830001c11fc00070e330001c310c00070c2b0001c0234000700210001c132c00070bef0001c1c5400070aaf0001c037c0007000f0001c01b400070d170001c342c000705070001c12640007038d0001c0e84000704c50001c2ec400070a570001c1c4c000700c10001c3014000700030037c00cc0b59006d801c801b60c16006d8146801b601e6006d83bb8323a008300590020c11f4008304810020c0e74008300050020c00240083060b0020c0a3c0083028d0020c0a4400830ac70020c0044008300390020c2144008304870020c120c0083079d0020c1ea4008306c10020c0234008300410036c342c00db038d0036c0e4400db039f0036c0e8400db04c50036c132400db0a570036c252400db09570036c030400db0df90036c27d400db081f0036c29e400db04150036c100c00db019b0036c094c00db0283042640106002200418004801060c160041814780106051a0041814880106158e0041836080106011a004183d48010600b20041823e80106000a004180008010615620041801c8010610a2004182438010609060041823f801061886004185918010601e600418020801b60d62006d838a801b600a2006d800b801b60996006d84fa801b6001e0e5e802cc0e7400b30005002cc000400b30009002cc182c00b3028f002cc0a3400b30291002cc2ac400b30011002cc310c00b307d7002cc016400db0d170036c01b400df05010037c1b5400df06870037c058400df04990037c08fc00df01f70037c230400df0e670037c26ac0a31) (ReplayFast.packedGroup 3 0x781488001e1562000780018001e090a000782408001e08fa000783ec8001e1886000783eb8001e000a000780008001e158e000780088001e0072000785c98001e00ce000780798001e0ef20007802c8001e02c2000780038002e119e000b82ce8002e1606000b85288002e017e000b812c8002e1b62000b84558002e0fda000b85fa82a1a000f00090003c310c000f04810003c11f4000f07d70003c10a4000f060b0003c0a3c000f028d0003c0a44000f0ab10003c1f64000f00390003c037c000f00d70003c0344000f075f0003c18cc000f00410003c205c000f00630003c26ac000f01410003c01e4000f04990003c001c0017000b0039c149400e703a30039c032c00e70d6d0039c2e0c00e7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x783ec8001e000a000780088001e0072000780198001e000e000b82838002e1a16000b831b8002e071a000b81c88002e0742000b831f8002e14a2000b80608002e00160059840f8016614f2005981298016605060059807d80166161e06348005c09fc001700df0005c298c0c65000780198001e073a000780048001e0c16000781478001e051a) (ReplayFast.packedGroup 1 0x1e073a000780048001e0c16000781478001e051a000781488001e1562000780018001e090a000782408001e08fa))))
def a21 : List (Nat × Nat) := [(1,0xd5e65d07f03e01c80cf040010407c011), (3,0x1ac0d5e0fe07c039019e08003c810407c011), (12,0xd5e14107f03e01c80d40678210100079028810407c011), (15,0x1d58e0665c2aa05041820ae04001fc0e206e02080f803e011), (16,0x1ac4ba217007f03041000790388140082030), (32,0x1ac0c681c5072038419e07f03881bc09c04c), (49,0xd600fe07203841aa0cf06082bc13a041), (54,0xeac7032e895502820c104001c40dc04101f00bc02200e), (55,0xe407083501a00cf06282bc10804e)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x27801c8009e10a2002782438009e09060027823f8009e1646002781348009e037e002780de8009e17ee002780318009e0da20027851b8009e0682002786c28009e1bea002785fc825a2003f0687000fc1404003f075f000fc1424008100198254800660d0e001982808006600120019862180066090a001982408006608fa001983eb8006608520019830580066051e00198146800660522001985638006600720019813380066011a001985fb8006617ea001985428006600de00198255800660c66001981d1800661a2e00198676800661a760019865f800660712001981c58006614a2001983ee800660c6a001986b5800661a9206368007c310c001f04810007c11f4001f07d70007c0024001f01610007c12a4001f06870007c1404001f0a0b0007c182c001f028f0007c0a34001f02910007c2ac4001f07d90007c2b1c001f04df0007c1a94001f09830007c00e4001f0b230007c03cc001f000f000cc326400330779000cc29440033075f000cc1dc400330749000cc12ac00330bf7000cc2fd4150d000f808c8003e01e6000f80348003e00ba000f82548003e0d0e000f82808003e0902000f823e8003e1416000f848c8003e0012000f86218003e0fae000f82148003e0c16000f81478003e051a000f81488003e1562000f83ec8003e158e000f826f8003e0d4a000f84c18003e0072000f85918003e04ce000f80468003e17ee000f85fa8003e0082000f85428003e00de000f83bb8003e0956000f83198003e0746000f8007800661a6e00198525800661bda0019855d800660da20019852880066074e001981d280066004e0019839a81b7a000f00090003c310c000f00030003c1214000f04810003c11f4000f07d70003c10a4000f00010003c182c000f028f0003c0a34000f02910003c2ac4000f00110003c0e74000f0007000cc1404003306d5000cc1a1c00330161000cc0064003f0d17000fc1264003f023f000fc07dc003f08c1000fc2c64150d00198003800660006001982428006609020019800880066007200198004800660c16001981468006601e60019800c8007e0ef2001f84f9837fa00330119000cc310c00330003000cc121400330481000cc11f4003307d7000cc002400330001000cc001c003306d5000cc058400330501000cc1a1c00330a11000cc1bac00330429000cc182c0033028f000cc0a3400330291000cc2ac4003307d9000cc001400330011000cc099c0033000b000cc007c00330033000cc006400b30a85002cc0f9400b303e1002cc348c00b30b19002cc126400b30a8f002cc09c416d9003380b0800ce085200338305800ce051e00338146800ce052200338558800ce172600338219800ce152a003383f6800ce10fe003382fc800ce185a0033809d8135a001702670005c041c001701610005c1404001706870005c182c0017028f0005c0a34001709f30005c0394001700e70005c321c001700710005c21540017026d0005c12640017023f0005c07dc0a99) (ReplayFast.packedGroup 4 0xb230007c122c001f087d0007c1e14001f078f0007c12fc001f09530007c233c001f0b030007c2d9c001f0b750007c2d94001f06c10007c09f4001f023f0007c1b74001f0db10007c36a4001f0a570007c0a1c001f07d70007c07dc0a5d0007801c8001e14d2000781ce8001e1a16000780798001e0c16000781468001e000a000783bc8001e09be000787198001e0936000781ba8001e0d1e0007848c8001e14fa000780018001e090a000782408001e08fa000785058001e00560007857c8001e0d76000785f58001e106a0007846782942000b00890002c023419cd0003824d8000e06ea0003853e8000e051a000382458000e10fa000383d48000e097e000384a98000e01120003857c8000e0d82000385f58000e018e06768000c137c000306a50000c260c000300110000c00e4000300090000c182c0003028f0000c0a3400030c430000c0a4400030ac70000c0004000700050001c000c000f04850003c1204000f047d0003c1f5c000f04290003c001c001f04a90007c1a1c001f04c30007c003c00330019000fc007c004f00270019c26ac006701410019c12ac006703a30019c345c00670ced0019c34ec00670cbf0019c0e2400670a510019c1f74006706350019c3704006700cd0019c1d3400670d930019c2afc06b5002782548009e0d0e002783458009e0a02002785058009e0d1e002780048009e0c16002781478009e051a002781488009e1562002783ec8009e1886002783eb8009e158e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1f81ce8007e1a16001f80798007e0c16001f81468007e000a001f83bc8007e00ca001f802e8007e1646001f806e8007e01ae001f80688007e1562001f86738007e0fb2001f840b8007e003e002784e08009e0d6e0027864c8009e00320a50800fc182c003f0817000fc11f4003f0039000fc0e74003f0d0b000fc03cc003f028d000fc1de4003f0067000fc0194003f005d000fc2c8c003f068b000fc1a24003f0019000fc2944003f0c99000fc033c003f0971000fc2e54003f05f504db4006601820019867a8006608b2001983e98006600fe0019823d800660b260019842f81492001f0a690007c0e74001f0d0b0007c04ac001f00f30007c2144001f04870007c120c001f060b0007c310c001f) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x2b856c800ae1216002b8297800ae119a002b8463800ae03aa002b8208800ae0886002b83a58135a004f00bd0013c1dcc004f0669075b4007e08fa001f801c8007e14d2) (ReplayFast.packedGroup 0 0xae0986002b801a800ae02c2002b811f800ae03ee002b8542800ae16d6))))))
def a22 : List (Nat × Nat) := [(0,0x6af07f03e01c80cf040010407c011), (1,0xd606af32e87142e00fe078033810007e03c81c4060011), (2,0xd601c506701c40a2011), (3,0x3581abc1fc0ce06082000fc079038810407c011), (5,0x35885041fc0e1060827410007903881bc0a2041), (7,0x1ac0cba0fe07c039019c0c104001fc0f2071028010407c030), (12,0x5d00b804a022008003c81c40a004d02280c005202000f8048022004), (15,0x6b035797e019c0c104001fc0f2071037810407c011), (19,0x3811abc28208003f81b80c2050027811407c020), (21,0x7023769970c685d00a084e825c0fd07603901a80c506082f01580a904e824010808003f81b80c0050027811408203e01c00c0038011)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1919 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1919 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1919 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1919 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1919 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1919 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1919 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1919 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1919 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1919 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1919 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1919 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1919 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1919 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1919 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1919 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1919 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1919 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1919 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1919 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1919 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1919 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1919 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1919 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1919 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1919 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1919 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1919 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1919 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1919 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1919 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1919 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1919 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1919 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1919 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1919 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1919 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1919 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1919 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1919 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1919 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1919 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1919 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1919 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1919 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1919 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1919 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1919 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1919 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1919 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1919 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1919 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1919 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1919 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1919 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1919 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1919 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1919 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1919 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1919 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1919 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1919 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1919 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1919 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1919 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1919 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1919 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1919 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1919 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1919 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1919 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1919 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1919 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1919 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1919 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1919 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1919 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1919 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1919 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1919 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1919 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1919 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1919 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1919 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1919 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1919 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1919 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1919 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1919 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1919 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1919 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1919 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1919 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1919 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1919 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1919 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1919 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1919 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1919 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1919 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1919 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1919 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1919 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1919 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1919 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1919 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1919 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1919 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1919 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1919 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1919 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1919 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1919 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1919 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1919 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1919 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1919 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1919 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1919 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1919 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1919 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1919 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1919 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1919 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1919 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1919 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1919 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1919 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1919 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1919 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1919 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1919 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1919 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1919 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1919 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1919 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1919 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<1919 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<1919 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<1919 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<1919 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<1919 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 64, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<1919 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg143 : ∀ i : Fin 64, outRef (9152+i.val)%2≠0 → outRef (9152+i.val)/2<1919 ∧ newAt (outRef (9152+i.val)/2)=(9152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg144 : ∀ i : Fin 64, outRef (9216+i.val)%2≠0 → outRef (9216+i.val)/2<1919 ∧ newAt (outRef (9216+i.val)/2)=(9216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg145 : ∀ i : Fin 64, outRef (9280+i.val)%2≠0 → outRef (9280+i.val)/2<1919 ∧ newAt (outRef (9280+i.val)/2)=(9280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg146 : ∀ i : Fin 64, outRef (9344+i.val)%2≠0 → outRef (9344+i.val)/2<1919 ∧ newAt (outRef (9344+i.val)/2)=(9344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg147 : ∀ i : Fin 64, outRef (9408+i.val)%2≠0 → outRef (9408+i.val)/2<1919 ∧ newAt (outRef (9408+i.val)/2)=(9408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg148 : ∀ i : Fin 64, outRef (9472+i.val)%2≠0 → outRef (9472+i.val)/2<1919 ∧ newAt (outRef (9472+i.val)/2)=(9472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg149 : ∀ i : Fin 64, outRef (9536+i.val)%2≠0 → outRef (9536+i.val)/2<1919 ∧ newAt (outRef (9536+i.val)/2)=(9536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg150 : ∀ i : Fin 64, outRef (9600+i.val)%2≠0 → outRef (9600+i.val)/2<1919 ∧ newAt (outRef (9600+i.val)/2)=(9600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg151 : ∀ i : Fin 64, outRef (9664+i.val)%2≠0 → outRef (9664+i.val)/2<1919 ∧ newAt (outRef (9664+i.val)/2)=(9664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg152 : ∀ i : Fin 64, outRef (9728+i.val)%2≠0 → outRef (9728+i.val)/2<1919 ∧ newAt (outRef (9728+i.val)/2)=(9728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg153 : ∀ i : Fin 64, outRef (9792+i.val)%2≠0 → outRef (9792+i.val)/2<1919 ∧ newAt (outRef (9792+i.val)/2)=(9792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg154 : ∀ i : Fin 64, outRef (9856+i.val)%2≠0 → outRef (9856+i.val)/2<1919 ∧ newAt (outRef (9856+i.val)/2)=(9856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg155 : ∀ i : Fin 64, outRef (9920+i.val)%2≠0 → outRef (9920+i.val)/2<1919 ∧ newAt (outRef (9920+i.val)/2)=(9920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg156 : ∀ i : Fin 64, outRef (9984+i.val)%2≠0 → outRef (9984+i.val)/2<1919 ∧ newAt (outRef (9984+i.val)/2)=(9984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg157 : ∀ i : Fin 64, outRef (10048+i.val)%2≠0 → outRef (10048+i.val)/2<1919 ∧ newAt (outRef (10048+i.val)/2)=(10048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg158 : ∀ i : Fin 64, outRef (10112+i.val)%2≠0 → outRef (10112+i.val)/2<1919 ∧ newAt (outRef (10112+i.val)/2)=(10112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg159 : ∀ i : Fin 64, outRef (10176+i.val)%2≠0 → outRef (10176+i.val)/2<1919 ∧ newAt (outRef (10176+i.val)/2)=(10176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg160 : ∀ i : Fin 64, outRef (10240+i.val)%2≠0 → outRef (10240+i.val)/2<1919 ∧ newAt (outRef (10240+i.val)/2)=(10240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg161 : ∀ i : Fin 64, outRef (10304+i.val)%2≠0 → outRef (10304+i.val)/2<1919 ∧ newAt (outRef (10304+i.val)/2)=(10304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg162 : ∀ i : Fin 64, outRef (10368+i.val)%2≠0 → outRef (10368+i.val)/2<1919 ∧ newAt (outRef (10368+i.val)/2)=(10368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg163 : ∀ i : Fin 45, outRef (10432+i.val)%2≠0 → outRef (10432+i.val)/2<1919 ∧ newAt (outRef (10432+i.val)/2)=(10432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<10477) : outRef i%2≠0 → outRef i/2<1919 ∧ newAt (outRef i/2)=i := by
  by_cases he0_82 : i<5248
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
    · by_cases he41_61 : i<3904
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
      · by_cases he61_71 : i<4544
        · by_cases he61_66 : i<4224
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
        · by_cases he71_76 : i<4864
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
              · by_cases he74_75 : i<4800
                · have h := routePg74 ⟨i-4736,by omega⟩
                  rw [show 4736+(i-4736)=i by omega] at h
                  exact h
                · have h := routePg75 ⟨i-4800,by omega⟩
                  rw [show 4800+(i-4800)=i by omega] at h
                  exact h
          · by_cases he76_79 : i<5056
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
  · by_cases he82_123 : i<7872
    · by_cases he82_102 : i<6528
      · by_cases he82_92 : i<5888
        · by_cases he82_87 : i<5568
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
              · by_cases he90_91 : i<5824
                · have h := routePg90 ⟨i-5760,by omega⟩
                  rw [show 5760+(i-5760)=i by omega] at h
                  exact h
                · have h := routePg91 ⟨i-5824,by omega⟩
                  rw [show 5824+(i-5824)=i by omega] at h
                  exact h
        · by_cases he92_97 : i<6208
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
      · by_cases he102_112 : i<7168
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
        · by_cases he112_117 : i<7488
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
              · by_cases he115_116 : i<7424
                · have h := routePg115 ⟨i-7360,by omega⟩
                  rw [show 7360+(i-7360)=i by omega] at h
                  exact h
                · have h := routePg116 ⟨i-7424,by omega⟩
                  rw [show 7424+(i-7424)=i by omega] at h
                  exact h
          · by_cases he117_120 : i<7680
            · by_cases he117_118 : i<7552
              · have h := routePg117 ⟨i-7488,by omega⟩
                rw [show 7488+(i-7488)=i by omega] at h
                exact h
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
    · by_cases he123_143 : i<9152
      · by_cases he123_133 : i<8512
        · by_cases he123_128 : i<8192
          · by_cases he123_125 : i<8000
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
        · by_cases he133_138 : i<8832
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
      · by_cases he143_153 : i<9792
        · by_cases he143_148 : i<9472
          · by_cases he143_145 : i<9280
            · by_cases he143_144 : i<9216
              · have h := routePg143 ⟨i-9152,by omega⟩
                rw [show 9152+(i-9152)=i by omega] at h
                exact h
              · have h := routePg144 ⟨i-9216,by omega⟩
                rw [show 9216+(i-9216)=i by omega] at h
                exact h
            · by_cases he145_146 : i<9344
              · have h := routePg145 ⟨i-9280,by omega⟩
                rw [show 9280+(i-9280)=i by omega] at h
                exact h
              · by_cases he146_147 : i<9408
                · have h := routePg146 ⟨i-9344,by omega⟩
                  rw [show 9344+(i-9344)=i by omega] at h
                  exact h
                · have h := routePg147 ⟨i-9408,by omega⟩
                  rw [show 9408+(i-9408)=i by omega] at h
                  exact h
          · by_cases he148_150 : i<9600
            · by_cases he148_149 : i<9536
              · have h := routePg148 ⟨i-9472,by omega⟩
                rw [show 9472+(i-9472)=i by omega] at h
                exact h
              · have h := routePg149 ⟨i-9536,by omega⟩
                rw [show 9536+(i-9536)=i by omega] at h
                exact h
            · by_cases he150_151 : i<9664
              · have h := routePg150 ⟨i-9600,by omega⟩
                rw [show 9600+(i-9600)=i by omega] at h
                exact h
              · by_cases he151_152 : i<9728
                · have h := routePg151 ⟨i-9664,by omega⟩
                  rw [show 9664+(i-9664)=i by omega] at h
                  exact h
                · have h := routePg152 ⟨i-9728,by omega⟩
                  rw [show 9728+(i-9728)=i by omega] at h
                  exact h
        · by_cases he153_158 : i<10112
          · by_cases he153_155 : i<9920
            · by_cases he153_154 : i<9856
              · have h := routePg153 ⟨i-9792,by omega⟩
                rw [show 9792+(i-9792)=i by omega] at h
                exact h
              · have h := routePg154 ⟨i-9856,by omega⟩
                rw [show 9856+(i-9856)=i by omega] at h
                exact h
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
          · by_cases he158_161 : i<10304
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
            · by_cases he161_162 : i<10368
              · have h := routePg161 ⟨i-10304,by omega⟩
                rw [show 10304+(i-10304)=i by omega] at h
                exact h
              · by_cases he162_163 : i<10432
                · have h := routePg162 ⟨i-10368,by omega⟩
                  rw [show 10368+(i-10368)=i by omega] at h
                  exact h
                · have h := routePg163 ⟨i-10432,by omega⟩
                  rw [show 10432+(i-10432)=i by omega] at h
                  exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<10477 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<10477 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<10477 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<10477 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<10477 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<10477 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<10477 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<10477 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<10477 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<10477 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<10477 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<10477 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<10477 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<10477 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<10477 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<10477 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<10477 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<10477 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<10477 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<10477 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<10477 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<10477 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<10477 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<10477 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<10477 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<10477 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<10477 → wantedMask (newAt (1664+i.val))=get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val)<10477 → wantedMask (newAt (1728+i.val))=get4 s23 (1728+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val)<10477 → wantedMask (newAt (1792+i.val))=get4 s23 (1792+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 63, newAt (1856+i.val)<10477 → wantedMask (newAt (1856+i.val))=get4 s23 (1856+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1919) : newAt i<10477 → wantedMask (newAt i)=get4 s23 i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
