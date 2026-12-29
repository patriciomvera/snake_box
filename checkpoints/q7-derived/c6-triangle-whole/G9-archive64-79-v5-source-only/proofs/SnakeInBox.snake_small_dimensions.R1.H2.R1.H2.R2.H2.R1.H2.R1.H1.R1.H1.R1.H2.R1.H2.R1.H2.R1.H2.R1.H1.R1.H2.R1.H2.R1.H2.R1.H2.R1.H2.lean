import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
  let v : Nat := (if page < 7 then (if page < 3 then (if page < 1 then 0x54cc0a03b810d0dd83720fec0d903603f7035c0d60fd4c0901b80910db43670e880520e8c0500e7439b30f0c2e3020bf42f8812e04bc21304c4c0703a80cf09c826f0330c06019c22a08ac04508902212f8005c01740e8041410102e40b602d40b402c40880224085009c026009401f else (if page < 2 then 0x187865a1964ce43368c8c312cc1105bc17005d0c8b30405d103c00f3038c0e1037c63418ccc49303c073025c058015805417b85ed17642ed0b9446d0a684350a54c88311c26809643e00950c87311821708cc3a608b84b30e944b012b01f807f442c31ecc693114c0b2fdc1510548155 else 0x1a5c47a1a4c74111f06951d74438199443d198c75b33bc3ee0f8c3e918a43e20f9c6271cf8cee32403953404ce6336cc4e30c4c140c583190c603170cd06e11bf029e198065e33b026a097862509846ce188cceb3130219083c2090820621083020b1970206187020e0834689081c61f)) else (if page < 5 then (if page < 4 then 0x23e48f6231c8c602c08a7228c86a21a486800707231c987a01c9c7a13454cf33254c5315a856915a0d1415405621f186f2152454b34a0d13143c5251f1050314145071418508347cd1233c0c9231c4c161214488121c48612644a41ac8752127049f1d344a31ac477a1da047b11f447e else 0x2b6453c269ca602a889a6297ca5e2a80513145c988123c94d254ca42252c94e1170465117446111804242410a1c2408a182404a5b0fc48e229708e1295c8de29588b3284ca12283c8b128383982230a2822208420b302d30b402cd0a34997091c96321fc1cf07401d107541d322780fb) else (if page < 6 then 0x2df86ea264c98f2cbc9912da8b2d1b2c69d1a7895f25649582cac95c256cb472c98b25257895d2d489572ca0b272568b452d1067e1a0468019fcb182d20b461938650193c90a24208e923a0b3d2394b362cb0b291864610184461518508ba22e08922c7088f2c54b0a15c09d32a00a6d else 0x4640e5027005a2048bbb2e50b962ef0b972ef480c202c808201c8062bc47f52e24add2b7cb822b78ae02ec87df2de4b702dc4ba72a247991e547961e9c7ac1e987ab1ec87ae1ec07752a0ca881d88a7129dcb5029d4bae1d60baa1d1ca4f2cccb311c8071d1c7071b1c689e72708b4c))) else (if page < 10 then (if page < 8 then 0x36800af34e0d9f006cd371664597164c58c161c58315f857d149c4da111c40b0ec859d34c8d302ef87c32ee879d2be8a9712a8a0c0d9881620387ed1f4077e1db47611d587451ca070a1c086f51ba06b61a6866718fc62b17f457c14984a512004060eb43390c14287099423a084419e else (if page < 9 then 0xa502920420271094408c088c0d303280b300fc03a00b480d37787f937747e33610dd93760d7f375875935ecdd31cf0d78373c72a37347211bacdc91b30d703714686370c6553704d6516bcd6136ecdba1504db936e04c536d0db210a0db0353434436ac2db36a028f092cda10764d39 else 0x368cb432ec4a642d04baf2eb4a3928f0b2328ecba628e8b212e84ba42d00b3f2cf897c25e4b202db4b1f2c78b692db063118b05e823fc9b226c08fd266498522b4964087898023908d9233488e221887b21b8873101063d1d7875a17ec7420a182851bc063a1bb86ec08e06d21b346d0)) else (if page < 12 then (if page < 11 then 0xc106f82e3083b2a947bd34cc35e27d4185060483e00407392f1483617fc2b5246477927f49f21a6448227d89f81e3050a0004a0227fc9f734d002f2144915075801e277cd4c04d44fc0c807b428049f92ab087e04c08613628d89361cd8520603152ac8d31183877820b8ba0282cdbf else 0x1acc23e0080034142c04a2b1473805002fd2254127371c16020e07890e441ef11fc84f21209fe20c88651fcc7701ecc84b0648692352cdd034d415420c49d81c1c691351484c2bb466a2d50d5027582d435d8d4421009dd3598d6e35b0d6935c86c935d06b81b6c6fb2da0d4034f4b55) else (if page < 13 then 0x1ad058f052458005ac81e23b031208149f108402f7080c67c162043a04b4674064414b11d4138160442e07a017707fc6980184204054030307ccad72a9824902fc80a210c57b26fc81904c8147052060b0b602e32e7c2f624480d40bc49170c447a223ac2f8205c81b0f440e907003d3 else 0x377c214168059f159406804f831b0c4c1211e20800162c9f0200859009ec31a0530564050c58216782dd05a0b5a051816e1e1c1fe05941451e1816205b4658050416c04ac166048812913f416905085ae16b417620681b720a857f070c3142a901ee100467319b882b208c678))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 7 then (if page < 3 then (if page < 1 then 0x37703203770ddc37707e43770ddc1d5c41d0bf8ddc3770ddc37709f53770ddc3770ddc3770ddc1990ddc1668ddc3770ddc0c0482d3770ddc1994ddc37704603770ddc1fc8ddc377065d07e815f3770668199c467051c3033770ddc11ec1291c1488d15d866e0000570162c1df163058e else (if page < 2 then 0x3770ddc3770ddc2e20ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc37709f607b8ddc3770ddc3770666019cddc3770ddc3770ddc1988ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc377056f else 0x3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc07bcddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc2418ddc37701b03770ddc37701fb20f4ddc06d8a9f3770459)) else (if page < 5 then (if page < 4 then 0x37705f93770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc079cddc3770ddc3770ddc205cddc3770ddc3770ddc else 0x3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc06d02073770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc) else (if page < 6 then 0x3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc else 0x3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc))) else (if page < 10 then (if page < 8 then 0x3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc else (if page < 9 then 0x3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc else 0x3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc)) else (if page < 12 then (if page < 11 then 0x3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc else 0x3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc) else (if page < 13 then 0x3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc else 0x3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc3770ddc))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 7 then (if page < 3 then (if page < 1 then (0x12e05701b807c02f015009801d2d088cb015806c01e00c005a02a0066202d0128037d01880b404b880b4056025d603b01780afb01780ac017ac05a02b005eb01d80b4057d80b405600bbc05a02b005f602f01680ae521119402a00d003801800a404c008c4052025004f203101480971014809c04bf80dc05e027ce037013801f380dc05e027dc05e027003e701b80a404fb80bc0520278f84763e1198f84463e10b8f841e3c09e01f008003e01a00b003a3c09e02f008003e01a00b003a3c09e02f00f804001f00d005a3c09e02f00f803e01a00b003a3a1118e02700b803c010007403400cec03e01b005db01d8074037d807c03a01bf807403600b8c84463009802c00e004001900b0023f01b807c02f5c06e01f00bee01f00b801eb80dc032017dc03e01900bc4420f1004801400400110070030011100480140060011007003001110048014006002000880380193405a011006cd00e804401b3403a00d005cd00880340176804401a00be804401a00b85022809402a00d003801800bc4052011004c9014804401324032011004c9008802400f48044012007c804401200783021808c02600b0038010007,0xd690d050cef0c8b0c5e0c310c040bd60ba90b7b0b4d0b200af30ac60ab00a4c0a1f09f209c50998096a093c090f08e108b4089e08880872085c084607e2077e071a06b606a0063c060f05e105b405880572050e04e104b304860458042b041503b1034d02e902bb028d025f0231020401d801740147011900eb00bd009000640000) else (if page < 2 then (0x30814409e049e205102781370814409e04da785369e149a784be9e11fa784469c0ce02f014009e04a023003a9c0ce037014009e04a023003a9c0ce03701780a004f025003a9a12fa68446980cc03601700a004d0250112980cc036014009a04a0220032980cc03601700a004d02500335813c09600bd604d025802e7813409600bd604f026812ed813c09a04ba4847e92111a403200d0058028012408c008d204902280273813c08e007ce049023801e7812408e007ce04f024811eb813c092047ca04d0248117f80fc06e01ffc06e02f00ffe03b01b80bfe80f407601dfa03d01d80b7d01d80b403b3b097cec23f3a05d01e807c03c01d80a8035e407203700cf901c80dc053c80dc0520199b84be6e11f9b02d80ec03e01c00dc04c016ee037019805fb80dc066027dc06602700bf701f80dc067f80dc066027fc072037019d980dc06a033e20310168047880c405e011e203101780b65e12d9784a65e11f9784465e10b9702b807c03001780a804c00e9702b80dc03001780a804c00e9702b80dc03e01800bc04c00e,0xc520c240bf60bc80bb20b9c0b860b700b5a0af60a920a2e0a180a02099e093a08d608a8087a084c081e07f007da07c407600732070406d606a8067a064c061e05f005c305960568053a050d04f704e1047d044f042103f403de03c803640336030802db02ad02800253022401f601c8019a0184016e01580142012c00c800640000) else (0x7f03881bc09fc40de067017f1037819c09ffc0e206f033f103781ac05fc40de06b027ff03881bc0d7c40da04d016fd03881b409bc40da06b016f103681ac09bf40e206d035dac29f6a07501e80dc06c0358128055c40d2049014f903881a4053e40e2069024e90338124053c40d2067014f1034819c093e40e2069033d9c29f67097d981cc07603701a00ce0460135842af610a6d842936108fd8423361088d801c006102f01700b00500105801c008003081780b80500105801c008003081780b00500105801c008003081700b00500104081840a202181030817c0b30206102f81770817409a01dfa06102e8137081740b604dad853eb40da03d01780b805b025006b08164092019f206102c8127081640ae019f206102c815f081640ae049ab853eae11fab03580ec05e02c015c08c016e2061028804788144092011c20510248047881840a2049e205102680470814409a011e2061028813688134092011c205102681278814409e011c20510278047881840a204fa204f02480478814409e049,0xc130be50bb70b890b5b0b2d0aff0ad10aa30a750a470a1909eb09d509710943091508e708b9088b085d082f08190803079f07890773075d07470731071b06b7065305ef058b055c052d04fe04d004a20474045e03fa03cc039e03700342031402fe02e802840256022801fa01cc019e01700142011400e600b8008a005c002e0000))) else (if page < 5 then (if page < 4 then (0x6682b412208dcd04e824411b9a091046822eb412208d045e502a813408e046022c015920a90488226a4132091044e48244112087a9048822410f32091044821f1814c096047022010e0068103e81c40c30207f03c8186040fe079038c081fc0fa0618103f81f40e37f0b0dfc29f7f097dfc23f7e07f02000fe07a03b017807d7e07f02000fe07a037017807d7e07f02000fe076037017807d7d0b0df01f808003e81e80d805c01e4081f40ea03d8103e81ec0ebfc0f606b02dfd03d816c077f40f606b01dde42e3790b0de01f008003c81d80d005801c4081e40ea0398103c81dc0ebdc0ce05701bff03b815c06ffc0ee06701bf903b819c06ffc0f207701bdc42cf710b0dc429f71097dc425371088dc01e007103701b00d00500185c01e008003881b80d80500185c01e008003881b80d00500185c01e008003881b00d00500187881c40a2031f104081c4063e20810388147c4102071034c081c40d20318103881b40630207103681a7c40e206f018f881c40de051f104081c40dfe207103781b7f81bc0ce02ffe06f03580bff81c40de02f,0xc9b0c6c0c3d0c0e0bdf0b890b5a0b2b0afc0acd0a9e0a480a1909ea09bb098c095d09470931091b090508a1083d07d907c3075f0730070106d306a506770661064b05e705b80589055b052d04ff04d104a3048d04770461044b0435041f03bb035702f3028f02600231020201d301a401750146011700e800b9008a005c002e0000) else (0x7f83ec17e0bbfa05f02f01760aa04d00ebec1760b304dfd82ec1660abfb05f82ec1677e0bb059826efc1760b3055de82ec1660abbf05e82ec167800b905b02d015009801c7c03001720b605a02a0071f20b90548267c01800b105702b0150030f105882a4123e20b10578247c41620af054d882bc152091b105782b41237c0b005782a814c08e0177702f81600af055029805ddc0b005782a814c08e0177702f81600af055023805ddc0be05802bc14c08e0177602f01600ad0550230059da0ad0528237b417a0ad052d882b414a08ded05682ac14b5a0ab0528236fc1760af055f502e81580ab0510228055d60af055822fac1760af055dd82bc15608beb05782b41575e0ad055822eec15e0ad055dc82a414a089e905882a414b720b10548297a41520a7052d4829c14a089b9054829c14bcc0b6054029c1440860137382bc14e087e705782a414f5e0a9053821f901680ac0540294144084de050027c134096047007b7817c0a004f826811c01ede05f028013e096047007b7817c09f04d025811c01edc05e028013a09a0460072ec13e09d04dec02e014009904b0220031ae09f04c825e7c132097043d8028012208e0460220021a00a004882381180880086802c012208e0460220021a00b0050024411c08c0086802c014009104702200214209104682273015809c046822810800c,0xf8f0f600f0a0edb0eac0e7d0e4e0e1f0df00dc10d6b0d150ce60c900c610c320c030bd40ba50b4f0af90aa30a4d09f709a109720943091408e508b608870831080207d307a407750746071706e806b9068a065b062c05fd05a705780549051a04c4046e041803c2036c031602e702910262023301dd0187013100db008500560000)) else (if page < 6 then (0x7e83841ba0dbfa06f03701b60ca04d016be41c20d904cf08364192099f90708364193c20d906b8267e41c20d906bf083641ae0c9f606f03601ae0c604b015b801a20ce0660320120050f006883381980c80480143c41c20d1048f88344192091e10688324123e20e10688327c41a20cd048f0834419a091f1070834419be20d10668327841a20cd064f8834419e091e1068833c123e20e1068833f4419e0c9048f8834419e0c9e1068833c193a20cf0668247c41a20cf066f0834419e0cdee068033c1940c6047013bb81bc0d0067832811c04eee06f034019e0c6047013bb81bc0cf065031811c04ed1067832c18fe20ed0688337841ba0d1066f6034019a0ca0620230099d80dc068033419408c0267603701a00cd0620230099da0cd0628237341960c5046f5833c19608bdb067832c117d60db067832f3c19a0cb045f5833c19a0cbf10748344193c20d90688327a01b00d00648318188048d8068032418c0c40440123a01a00c90630310110048e806c03401920c60440123a01b00d00648310110048e90648314113920c706282275c19e0c7043f3835c19e0c7cf064831c10fce0cf064831f9419a0c9062ff030017e0ba05b027807dfe0bf05d827ffc17e0bb057fe82f41760ad,0xe570e280dd20da30d740d450d160ce70cb80c620c0c0bb60b870b580b290afa0acb0a9c0a6d0a3e0a0f09e009b109820953092408f508c608970868081207bc0766071006e106b20683062d05d705810552052304f404c5049604670438040903da0384032e02d80282022c01fd01ce019f01700141011200e3008d005e002f0000) else (0x8d006c5802e240130e0078083f81f80f807003001010107e83e41e30107f83c41c30107f83e41c30107f83e41e30107f83f41c30107f83f41e30007f83e81ec0ee06f01fa000ff07d03d81dc0be03f4001fe0fa077037817c07e8003fc1ec0ee06f02f80fdfe0fa07b03b81bc0be03f7f83dc1be0bf8003f41f40ec06e02f00f9fa0fb07a8377fc1f60db05dff83ec1d60bbff07d83ac1b7fa0fb07582effc1fa0fb05dff83f41f60eb8003e41ec0e806c02e00f1f20f707a8367fc1ee0e706bff83e41ee0d7ff07c83dc1cf0007883b81d80e806802c2000f107703b01d00b00387883b81d80e806802c00e10007883b01d00d005801c2020f105881c6020f106881c7c41de0b1038f883bc1a20718083c41de071f107783a40e3e20ef07681c7f81e00ef075039819c06ef1077833c15ffe0f107782bfc01da0ea072033015806cf1076833415bfa0f107682b7f41e20ed066f883b41d60adfd07883b41d7f40ee07603ac1940aa0354041f20f1074fc03a41cc0e406402a00d1e20e906482a7e41e20e9064f883a41ce0c98003841bc0dc06c03400c10007083781b80d80500182000e106f03701a00a00304001c20de06c03401400608003841b80d806802800c1c20d90688287f41c20dd04efe83841ba0cd,0xea40e8f0e7a0e650e500df90dc90d990d690d390d090cd90c820c2b0bd40b7d0b270af80aa10a720a430a1409e509b609870958090108d208a30874084507ee0797074106ea06ba068a065b062c05fc05cd059e0548051904ea049404650436040703d803a90353032302cd029e026f024001e90192013b00e4008d005e002f0000)))) else (if page < 10 then (if page < 8 then (0x5542a0c1408a005540295881e9f14ae06043001a950817f818007e0207e03000f8040f806001e0081e00c0038010380180060020600154081980c00260103201800480206002e808003ac005b010006d800ae02000bb001580400166002a0080028c00428103e81b20d2f003641a4fa83d3ea074f883c3e2070e08303660b2d980cb4a0a4d2809202081ff03ffd81efdc0efde06fed036f581afa40d3ce067e1030ef817f740bbb605bd902ce881473c09f9a04dcb025e481271c08f7e03fb901cd880c6bc05f5602ba7013d080867c03f3601b9900ccb805e440231e00f,0x6ef06d706b3068e06760652063a060b05dc05ad057e054f052d04fe04cf04a004710442041303e403c2039f037c03660350033a0324030e02f802e202cc02b602a0028b02760261024c02370222020d01f801e301ce01b901a4018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000) else (if page < 9 then (0x5d0108077d0108076100e8036100e806f90108066100c8026100c805e5806c0172c01e00bf006802e3803c00f7007801e3802400f3f03f80fde48eff3e03f00f9df8ed73c03e00f1da8eaa273eac743ea8741e8472d135f42397cd40ea03572e38c899f961c6666073019b8c1c0c4cbc58e073203900c9c08ddf3003800c12d03680b5b68d8f2b03580adb18d62255d6069d93819c04ed3868993019804cd10675cbc649120c800c002064a31a88ef2518df2418d63a05d00eb1b188f1a18863405a00d30617e6fc17962c05600b2f21746e816ec4471102880456e8b4f0f027803d698b270e02700390c02600315a0aab080240021550a7e20b,0x7cf07ae078e076e074e072e070e06ee06cd06ac068e066d064e062d060905f105cd05b50591056c0554053c051704ff04db04b6049e047a0455043d0419040103dd03b903a1037d03580340031c030402e002c802a3027f025a0242022a020601ee01d601b2019a0182015e0146012100fd00e500c100a900850061004900250000) else (0x15f8ad3f60eb065fd83bc1d7da0eb055f683ac197f60ed075f783b41d7ce0c7053fb839c14fee0e7063f7839c14fee0ef073f4839c14fd20e7063f783a41cfd60e7fb06d832f7c1b60cbdd06d832fdc1ae097d7063825fdc1ae0c7f706f835f7c1ae0c7d906b831f7c1b20d7db06bf5036819c0cc065812b6819c0cc0658228095cc0d6064031c10c046bd04e82377414209dbd05082768413a08da104e826f64142099a104c822684132097d605b027812e08600b4e82672c15608bab04d822f2c11a08bc7053821f1c12e087a7047821e9c1120878b043ef03580af781ac097ec0de06bde06d035ef033811fb81bc0cfec0b601bbe05b00dfb02f816ef816c097ec0ba05bbe05d02ddf02b805fb817c0af7c0b2057b6057,0x8c108a9088708650843082107ff07dd07bb0799077707550733071106ef06cd06b80696067406520630060e05ec05ca05a805860564054f050604bd047404520430040e03ec03ca03a803860364031b030602e402c202a0027e025c023a0218020301e201c101a0017f015e013d011c00fb00da00b9009800770056003500140000))) else (if page < 12 then (if page < 11 then (0x6c703f817c03ff80dd06d033013805cff070837ed01380980427e03e01ea0e405a7000e71a069780023ff05f82d01660af051554017804401f55003e011007f082d014209f042554005001ba11c640d4066fa83f41f3c20b40508244109e20d10488130091dc0de068033c17c09f04d023810e04e00f77034019e0ca063023a6a13301fc0e206ff107503a41920a2f1076839815a0a29a84cc07f037813e6a13305c01e008003f81c40a004d02480c3bc1c80cf057828bfc1de0e4057828a000f107703401600ad04681c2f008003c81d80d006102480e34a0ad054ff83c41de0e40517883bc1c80cf0517883bc1c80af0517d03801b29e02f014009203e01b808003e011007003000f020213c41ce0b005782a815208ed005802bc1440a004882300215c06e02300f806002f013005801c008003c001ee0e106b8340141888afe2239703e81780bb05a02b814409a03700f806e030017805c01db301d80df801800a104f02400413901cba81cc0e40515d02d81680b30516cc1760b5d006782c01520a0048821e3c05e010007c0340160076b02d813009704379313ff7f13ef6b13cf57139d1022810c084b002000c205b02c0140041a505afc0349d00d006783241880910438123a11c5c1d40e603f81c40df5e0a2048823c109c00d90397800a3ce865f,0xf270ef50eac0e8a0e5b0e1f0e090df20ddc0d930d610d2f0cf30cce0c9c0c790c3d0c010b770b2e0af00ab40a780a3a09ae0972093608d2086e084b080f07d30797077406dd06c60670060d0583053905140455043203e903d203a30367034402ee0297025b0243022b021301fb01cc0175015f014900e6008d0051002e00180000) else (0x9304900ee06f033c14408e04201c40a3698038018ce04301b80bc04f026812404c016007002000fd08e062100d904181cc0e1068833c144086024811806e016007001fa11c0c2f008003c81d80de06a03081240714808f02780d005e02c014009203e010007c00f0007c83d81d00d805c74238b83940d4066aa825a12b04bc0dc04f01f008003e00e9684ac05f027807fe00f106782c012208c0445a62aa04400e2050014808002200eddc6b1b4c5680a60440198090036014009e04d02480c005a00ef107202d01620a505102441090007e83c41dc0e406802c014408403855407502b80f406c035813c09a03e01780a804d55015c0a803701a009203e01c00c005e0290130047a11c640e206f017f2033018a084cf065832418e0a20427883b41cc0cd0516782bc14408f0427b832018e086d986941fa0fa07603701780b403e7f03bc1ca0ce05701bb4a0f1038f083741b20cd05a0212aa013c03e00fd8e07f02f813f1108b4447d00e073207003652e035813c06002f016809801d9e0a204f823c109fe0df04fec703f81840bfb1c0c205f027e22111887ff41c20dd06c82d01090007f83b81bc0cb06382fa000ee07083781a00cf05002380c004ee106f833f10088f7c19e09f8003fc1dc0be050027c11c01edde261b4c21d8003841bc0db06803241680a00424001c20de066832414192c483a7449fa2449b9d4493b1c4afb1c0b4056db625b9500a9f00d906b0320130058fc07003741b40cc02e6d035ac90866b40847fc1be0cf,0x115c10dd10b810210f460eb90e210dd70d980d180cda0c830c100bf80b440ae10a6309c9092208e308b4086b082f07f307c40753070a06e7069e066c063a061505fd05d905750539051704e504b3048e044503ee0370034e0336031402b002980280020f01c501ad0195017d0165014d0128011000f900b000670052003a00220000)) else (if page < 13 then (0x49824807f839019e0a204702100e2051e106f03401800b405002040fe0710206c72d3155043c11e04f017807c0200076002c01520a504e824411c061028813c081b1c25e0fe04001fc0dc05e028013c07c00ed005802a414a0a2050027412208e0426802a414a0a004882381191a85801fc0e006001c40a004d0200083c41c20de067830013a08e0388144080011cb05d02b01560a2980498248077033c14408e04201c40a2011d8e5540a701b80a004f024807fb81bc0c004701840a204e0200047fc1e20e106782f811c04efa83001020710308102e00f004001c40dc06802800b7a11c642e012e07802000e206e03080c005e02d008803bb81bc0d0067828813608e042013aaa00bc03e00f8f83f819c0c005a02a40dc06102f01400800200076001bc09e040017ff83c41c00c005a027812206e028813c08002f014806401dfe0f106002d0122071028813c0817007803781800a004881b80d0060028010006002db4c02100f8047a11c64d8e5540a703380dc05e028013c01de00c002000c4023d08e32071037813ed3155022009002800c005201d0088038011fe0c005a027c0a204f0200047a11c642e012e07802b810007102800c005e029012803b6381840be01fa403841b20c004c817c0a00400148047fc1fa0ee070837817c0bbc9460d0e002d3841920b8054828013209600c42809e04d015006802200e005ff83d81e20ee07082f80fde20e405a02c415e0a505102130016c0ae03f80fe000e106f03601a009dd806803301920c604402123c05e01f007c0340160076702000fe06e030815c0a004f01f008001d9c08003f81b80c205b028013c07c0200077703b41d00d0067832418c08e0420123dc1ae0be050027c13401eb4c061010807f11088c34a0e5d8e1a5060027411a08b03881b80bc04f020007f4a0de06d82f814009f0474ac20608f033c18e05e01f00dc04001f005e002d807e03b00ffc01dc0e405f02c015e08e8d4446160070030010007f030814009a0400107f0380180081038f883241600990488238119b1caa814e037014009e04d00fe402a01300890430213b01c20d006683241680b00510244118084c440a80147b03701b00bc05b028013c09a00e0066682d01440a0048823411208400869405a029,0x19d7195818db185b17d1174416c7167115f21568152c14a0143a13ca1374132a12c6121211a2117010cb108f0fd10f610ebc0e8a0dfd0dc10d820cf50c920bde0bac0b2e0ad80aa60a4309df0989092608ea08a0084a07f3076906df0662060c05da05a8050e04b7042b03ef039802ff02c3026d020701be0134010f009300230000) else (0x9e04ac2480d2858029810007f83c41dc0ed07403901c00cc062030017c0bb05802bc1520a5051023c10808103f01bc0c205e028012008002e01069422010007703b41d00cc06002f815e0a004781f80a004802000e803e0168083b818009e0478103b81a00c004f023c081dc0c004f023c08003e9a84cc14809d04d81e20e907203201800bd05d02d015006f028013c08003e01c009803e008d8e278133058029c13607883a41c00ce05b02a410207503781840a004f01f00dc04001f0076c72d309f02c010107f83c41c006102f01400416007f83c41dc0e0068030016007002f0140080020aa810a04f01780a004f026812407c03b01b80c405a025010007c02200e8003fc1ea0f107703901a00b005102100e1fe0f107703901c20bb05782880fddc0c004f023c0dc040f107703a41c80be05d82c015e0a9052828bfc1e20ee072038417c0bb05101fbb818009e04781c40816982c00e006002000bc0500200080037b1cb4c16007002000fa06102f01400413204401e20ed07203341920c005802bc120071028010004000ebf04041e20e106001b80bc04001f780338180090028010003e00ec004f023c0a2040c0057027811e040b4c2560ab04001c20d003f81780ba04f02480dc04201ff0067030015c06e02f014008003e0076220e003fc1de0cfd2844018009002801000600200076941800ae04f02400fe0400074001e20ee072034019a0b005102100e18884580310178047a11c64c44554116069425c0ae03700f806002f00774238c9b1cc445a62aa08b043c1a505702780dc05e01f00c005e0200074001e20ee06803241600a204201c2aa04b815c06e02580f806e030017803bfc1e20ce06002b813c091038810001d0505301a00cc058028012208703601700a004f026d540a782b80dc05e01b80cc06002f00f803bc41c00c005702780e2050027810001d698aa81100480140092030010004401de20e00600278120071037810005e00eaa852b097047815c09e03700dc066030017808003e01100755408f82b812006e02800f806002f010004401dd08e326c70bf03f810007f037017807c0379703c01800ae02000f801dfe0f006002c015c091028813c08001f0074c81a506001030016e040e84717363955029c0e506701b80bc050027803b241680a204882341120849804980d005a02c015e0a20488238108071028813c021a507883b81c80be05a02bc14408e0427703781a00c004701840a204e0206802d01600ad051028012208e04200436396982c00e004001840bc0500248082020ff07a83c41c80b4b4c06101080478c85f81fc0f107703401920c005802b4100070037017808003e015e2212707001e20e105a02a012208e042013bc41c20cf05a028812208e04201c409ddc0de06783341960a20470213401680af05682881400910470213b81c20cf063024411c04e,0x20981ec71dd41d8a1d411cf81bd01aa71a0d1968188017f51785173c16b2164215f9157914f9142c13bb1358131c12e0122c11af117010ff109b101d0fde0f370e4f0dde0d5e0ce10c3b0bae0b310ab10a34097308d9084c07f5076b073a0718067e0628057504f70487040a038a0340030e023301a6012900c600560000)))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<894 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<3551 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank) i else 0x100000000400100000000000000000000000000000000000000002000000000000000010000100000000000000000018002611100001011480182240000801240008002400101010000400100000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<3552 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<3552 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<3552 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<3552 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<3552 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<3552 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<3552 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<3552 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<3552 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<3552 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<3552 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<3552 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<3552 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 62, refAt (832+i.val)<3552 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<894) : refAt i<3552 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_7 : i<448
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
  · by_cases he7_10 : i<640
    · by_cases he7_8 : i<512
      · have h := seedPg7 ⟨i-448,by omega⟩
        rw [show 448+(i-448)=i by omega] at h
        exact h
      · by_cases he8_9 : i<576
        · have h := seedPg8 ⟨i-512,by omega⟩
          rw [show 512+(i-512)=i by omega] at h
          exact h
        · have h := seedPg9 ⟨i-576,by omega⟩
          rw [show 576+(i-576)=i by omega] at h
          exact h
    · by_cases he10_12 : i<768
      · by_cases he10_11 : i<704
        · have h := seedPg10 ⟨i-640,by omega⟩
          rw [show 640+(i-640)=i by omega] at h
          exact h
        · have h := seedPg11 ⟨i-704,by omega⟩
          rw [show 704+(i-704)=i by omega] at h
          exact h
      · by_cases he12_13 : i<832
        · have h := seedPg12 ⟨i-768,by omega⟩
          rw [show 768+(i-768)=i by omega] at h
          exact h
        · have h := seedPg13 ⟨i-832,by omega⟩
          rw [show 832+(i-832)=i by omega] at h
          exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<3552, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<894) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<3552, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<894
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x13b81e7804ee0a1a013b8350804ee0892013b8226804ee08aa013b8229804ee089e013b8105804ee07e6013b82ac804ee0b36013b8213804ee0842013b82d9804ee081a013b834f804ee07c2013b8060804ee07d2013b82c6804ee0872013b82bf804ee0a1e013b831d804ee0836013b820c804ee082a013b8209804ee081e013b81d2804ee0a62013b827f804ee080a013b82cc804ee0b2e013b81ef804ee0cb6013b8352804ee0116013b80ed804ee0cf6013b8353804ee071a013b809d808c6078202318308808c603ca023180f0808c60cfa023181f7808c607e2023182d5808c6086a0231807e808c6020202318218808c607ca02318180808c605ee03068105c10ac0417059b0105c109c041704210105c0f2c041705030105c15c4041704110105c0f3c0417050d0105c187c0417050f0105c0f14041703ed0105c0e94041702170105c16a40417041f0105c10940417042d0105c14040417042f0105c10cc041704370105c179c041705a30105c14c4041704ff0105c160c041705990105c165c041705950105c0f640417067f0105c10d4041701090105c0414041704030105c1104041705610105c082c046306990118c1a0c0463025f01104082e0796020b82ba8082e0a52020b82818082e0ae2020b82088082e0b52020b820f8082e084a020b82158082e085a020b82808082e085e020b82198082e086e020b82f38082e0886020b82e08082e08ae020b822d8082e0a2e020b82d18082e07da020b82cc8082e07b2020b82ca8082e0b2e020b810b8082e0b36020b82138082e0842020b81e78082e0a1a020b830f8082e0cfe020b821a8082e020a020b82208082e0202020b81f28082e01fa020b82188082e0a1e020b82988082e09fe020b82c18082e0212020b82018082e0ac2020b82bd8082e0b3a020b81b88082e08ba020b82d98082e081a020b82028082e0b8e020b81e28082e074a020b834f8082e07c2020b81ef8082e0d46020b805f8082e072a020b83528082e011a020b80fe8082e07b6020b81338082e00a2020b80b08082e015a020b81258082e00c6020b81bd8082a03fb050f00fec158403fb03c500fec07d403fb067300fec08cc03fb023100fec07f4049b01fb0126c15e4049b05130126c0e1c049b02f90126c18e4049b04a7014c4085e0796021782818085e0ae2021782088085e0856021782cd8085e084e021782108085e0b66021782068085e0d3e021781f08085e07d2021782c68085e0b520217820f8085e084a021782168085e0a02021782178085e08660217821b8085e08720217821e8085e0b1e021782f38085e0886021782238085e0b26021782988085e09fe021782c18085e080a021782cc8085e07b2021782ba8085e0a520217828a8085e08b2021781c08085e0d9e021782e98085e0a0e0217821a8085e0806021782f68085e0da2021783698085e042e024d81dc809360a82024d8194809360a0a024d834e8093607e6024d82968093601e6024d80608093607c6024d8291809360c76024d820d809360832024d820a809360826024d8207809360c9e067a810bc0f2c042f0503010bc15c4042f0411010bc10ac042f059b010bc109c042f0421010bc16cc042f040d010bc0e04042f03d9010bc1b3c042f05d3010bc141c042f06d1010bc1b4c042f05a9010bc107c042f0425010bc10b4042f0501010bc10bc042f0433010bc1664042f0435010bc0e4c042f069f010bc15d4042f0529010bc10dc042f05e7010bc110c042f05c1010bc115c042f045b010bc117c042f0463010bc146c042f0515010bc1164042f0453010bc1b74042f03cd010bc1434042f03c5010bc143c042f061f010bc1a84042f0633010bc1124042f044d010bc113c042f0455010bc1b8c042f0553010bc1194042f06f3010bc0e64042f0617010bc0f8c042f06df010bc1bd4042f06f7010bc085c049b02ed0126c0aec049b03410126c1b84049b02210126c08dc049b02590126c0e3c049b04a50126c139c04510217837b8085e0dea021781e58085e0a06021782b88085e0822021782158085e0b36021782138085e0842021782988085e09fe021782c18085e07b2021783678085e0a0e021782018085e0b66021782068085e0dba021781e68085e0a1a021782878085e0c760217820d8085e08320217820a8085e0826021782078085e0c9e021781c08085e0ba6021783688085e0da60217830f8085e0de6021781cc8085e0aea021782948085e0a2a0217822c8085e08a6021782d48085e083e021782128085e085a021782808085e085e021782198085e086e021782f38085e0886021783508085e0892021782278085e089a0217822a8085e0b320217821a8085e0dc6021782a98085e0b820217822b8085e08b60217822f8085e08c60217828d8085e08ca0217834f8085e0c2e021781f18085e0dbe021782958085e07d6021781f08085e005a021782d08085e078a021783198085e07d2021782c68085e08720217821e8085e0b1e021782c98085e0bda0217828c8085e073a0217816d8085e0546021781f38085e0682021781db8085e0df2021780a28085e01ce021780258085e0086021781c48085e0db60217837d8085e04420217811b8085e0646021781278085e063e021781268085e08c2021782288085e04fa021780998085e093a021781ac8085e01c2021782c48085e00320217810b810220df703d9037dc10ac0df7059b037dc109c0df70421037dc0f2c0df70503037dc15c40df70411037dc187c0df705d9037dc15d40df70529037dc14540df70459037dc114c0df705a9037dc107c0df70425037dc10b40df70501037dc10bc0df70433037dc10dc0df705e7037dc110c0df706a1037dc11240df7044f037dc11340df70455037dc16640df705d3037dc10d40df70553037dc17040df70457037dc116c0df7045f037dc118c0df7051b037dc11940df706df037dc0fac0df7050f037dc0f140df70633037dc0e4c0df70517037dc0fa40df7058d037dc10e40df70593037dc16540df5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x20b81e58082e0a06020b82b88082e0822020b82158082e0b36020b82138082e0842020b82d98082e081a020b834f8082e07c2020b81058093607e6024d806080936079e024d8286809360c3e024d828780936078a024d81f680936074a024d810b809360b52024d820f80936084a024d8216809360a02024d8217809360866024d821b809360bce024d82d1809360a62024d827f809360b06024d82cc809360b2e024d82ca8093607b2024d8118809360806024d8119809360ac2024d81f580936020a024d808780936022a024d821a809360862024d81f2809360496024d81108093603fe024d812e809360412024d830a80936096e024d80f880936050e024d8122809360af2024d8289809360976024d81be80936054e01f68125c0f2c049705030125c15c4049704110125c10ac0497059b0125c109c049704210125c14c4049704ff0125c160c049704030125c0e4c049705b30125c10340497069f0125c0f84049703f30125c03040497050d0125c187c049702170125c0f640497025f0125c07d4049706150125c0824049702870125c0914049701fb0125c095c049702230289408ce0d0602338110808ce04be0233833a808ce040a023380f9815e20463066b0118c04240869013b81f6804ee0796013b82ba804ee0a52013b828a804ee08b2013b8281804ee0ae2013b8208804ee0b52013b820f804ee084a013b8215804ee085a013b8280804ee085e013b8219804ee086e013b82f3804ee0886) (ReplayFast.packedGroup 0 0x82e0276))))
def a0 : List (Nat × Nat) := [(157,0x1e00c005702780a2040), (254,0xd283841a00cd06482c41520a20488238108048), (261,0x1e00ee06002780a2040), (267,0x60027811e040), (280,0x98049c24c12403b814408e04201c40a2011), (281,0x3901a00b405782941440a00488238108010), (293,0xf803f81dc0d006683241800af0548278080010)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7f80c2801fe0bda007f832b801fe0316007f81c6801fe0ac2007f82f7801fe0cf6007f81f5801fe03b2007f807f801fe01f6007f81f2801fe0862007f835d801fe0782007f80cb801fe07b6007f8110801fe00a2007f80ff801fe00fe019b83078066e0d16019b832a8101a032f03cb00cbc140c032f057100cbc1044032f05a900cbc107c032f042500cbc10ac032f042d00cbc1404032f042f00cbc165c032f03d900cbc0f34032f050d00cbc143c032f03a500cbc0f14032f059b00cbc109c032f042100cbc187c032f05e300cbc062c032f056100cbc0fac032f00fb00cbc10c4032f00ff00cbc0f94032f038300cbc19e4032f031500cbc07d4032f057900cbc0cfc032f020900cbc12e4032f02b1014b4062e0706018b83498062e040a018b81108062e03e6018b833a815e2030b03cb00c2c140c030b057100c2c1044030b042b00c2c166c030b008100c2c0f34030b050d00c2c143c030b063b00c2c106c030b041900c2c1054030b041300c2c103c030b05a900c2c107c030b042500c2c10b4030b050100c2c10bc030b043300c2c10dc030b05e700c2c110c030b06a100c2c1124030b011900c2c04ec030b042700c2c1084030b061f00c2c0f64030b03c500c2c178c030b053100c2c13fc030b040500c2c16cc030b040d00c2c0f7c030b065b00c2c1a7c030b03e100c2c02fc030b03a500c2c085c030b03e900c2c1634030b043900c2c1664030b057500c2c14a4030b051500c2c1164030b043500c2c0284030b03eb00c2c1884030b064100c2c1a54030b067b00c2c1604030b01d900c2c0fcc030b018300c2c1a9c030b03c100c2c078c030b05e101f84060e030a018380c181592014304350050c0e0c014305030050c1584014306890050c16ac014305210050c081c014302c30050c12ac0a250081808c80206079600818281802060ae200818208802060856008182cd80206084e00818210802060a620081827f80206080a008182d980206081a008181ef802060cb60081834f8020607c20081805f802060276008181d280206042e008181f4802060b1a008182d480206083e0081821280206085a0081828080206085e0081821980206086e0081821c80206087a008182c7802060b26008182f3802060b46008181ec802060b96008180cb802060336008180c58020607aa008181e3802060a5a008181f1802060a4600818050802060bda0081808280206020200818329802060882008181f28020607e6008182b0802060236008181ed8020600a2008180408082e0116020b80ed8082e03aa020b80e98082e036e020b80518082e0b22020b8249818aa02370383008dc0994023701f5010240286079600a18281802860ae200a1820880286085600a182cd80286027600a182e58028607aa00a1834f8028607c200a182968028607c600a18291802860c7600a1820d80286083200a1820a80286082600a1820780286078e00a180c580286033600a180cb80286023200a1821380286084200a182988028609fe00a18202802860b6600a182068028607be00a1832d80286017e00a1810b8028607d200a182c6802860b5200a1820f80286084a00a18216802860a0200a1821780286086600a1821b80286087200a182cc802860b2e00a182ca8028607b200a1821a802860d0e00a182ff8028607d600a181d6802860b0200a18310802860cf600a181f980286011600a180ec80286010200a180508074a023303cb008cc140c02330571008cc10440233042b008cc166c02330427008cc108402330531008cc13fc02330405008cc16cc0233040d008cc0f7c0233065b008cc04ec02330217008cc15d402330529008cc16a40233041f008cc10940233042d008cc14040233042f008cc10cc02330437008cc179c02330443008cc170402330457008cc116c0233045f008cc118c0233051b008cc160c02330599008cc170c02330403008cc1b0402330113008cc0f340233050d008cc143c0233061f008cc1b140233063b008cc11940233041b008cc151402330419008cc105402330413008cc103c0233064f008cc046402370435008dc16040219011981e5804660a06011982b880466082201198215804660b3601198287804660c760119820d8046608320119820a80466082601198207804660b520119820f80466084a01198216804660a02011982178046608660119821b804660bce01198221804660d420119822480466084e01198210804660a620119827f80466080a011982d980466081a011981ef804660cb60119834f8046607c20119805f8046607d2011982c68046608720119821e804660b1e011982c9804660b86011982ba804660a520119828a8046608b2011982f6804660cae06bc8086c0e94021b03cb0086c140c021b05710086c1044021b05a90086c107c021b04250086c10ac021b042d0086c1404021b042f0086c10cc021b05990086c0f64021b04350086c0b04021b02c30086c1a14021b05d70086c0f9c021b010d01f24044e074a0113834f8044e07c2011381e58044e0a06011382b88044e0822011382d48044e083e011382128044e0856011382168044e0a02011382178044e08660113821b8044e0bce011382d18044e0b32011382cb8044e0b2a011381ec8044e0b960113808d8044e0232011380898082e0212020b81188082e07aa020b82208082e07ca020b82188082e086a020b81998082e0662020b82968082e0b56020b82a18082e07c6020b82ce8082e0cde020b81448082e0a46020b82bc8082e05f2020b825b80a5a027703a5009dc085c027703cb009dc140c02770571009dc1044027705a9009dc107c02770425009dc10ac0277042d009dc14040277042f009dc10cc02770437009dc179c027705a3009dc166c02770427009dc108402770531009dc13fc02770583009dc1664027703d9009dc0f3c027703ed009dc1434027703c5009dc143c0277061f009dc04ec0417020b0126c153c049b04350126c0424049b01050126c100c049b04410126c15840465) (ReplayFast.packedGroup 3 0x4310040c0f94010302890040c142c010305130040c07ec010302a7015b401fe0232007f81e5801fe0a06007f82b8801fe0822007f8215801fe0b36007f8213801fe0842007f8298801fe09fe007f8202801fe0b66007f8206801fe07be007f832d801fe0d3e007f81f0801fe017e007f809d801fe074a007f810b801fe07d2007f82c6801fe0b52007f820f801fe084a007f8216801fe0a02007f8217801fe0866007f821b801fe0872007f821e801fe0b1e007f82c9801fe0bce007f8221801fe0b2e007f81ec801fe0102007f81e6801fe0a1a007f81e2801fe0a1e007f830f801fe0d42007f82f1801fe0c76007f8224801fe0836007f820c801fe082a007f8209801fe081e007f8205801fe0b0a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5030040c15c4010304110040c16a40103041f0040c10940103042b0040c10b4010305010040c10bc010304330040c1664010305970040c166c010304270040c1084010303d90040c10d4010305430040c14140103061f0040c14b40103050d0040c0f8c010303cd0040c148c0103032f0040c0cc4010306870040c0fac0103010f0040c04540103) (ReplayFast.packedGroup 0 0x10303a50040c1a7c010303e10040c0f2c0103))))
def a1 : List (Nat × Nat) := [(63,0x1dc0c005702780a2040), (64,0x7883bc180091047014409c040), (80,0x62212707001e20ee07083401680b0048823810804e), (134,0x77037818008e0288138080011), (137,0x3c418008e0388144080011), (140,0x1800ae04f02400a2040), (141,0x3c41a00c9054828012208e), (157,0xf006002780a2040), (193,0x74238c81fc0de02f), (197,0x1c80d005a02c014a0a2050024411c084), (203,0x1e20ee06002a412208e038014409e040)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x119810b804660276011981e5804660a06011982b880466082201198215804660b3601198213804660842011982988046609fe011982c1804660202011982018046604c6011981ec80466021e011981e6804660a1a0119830f804660a1e0119834b8046607320119834f804660b520119820f80466084a01198216804660a0201198217804660866011982cc80466086a011980818046607d6011981d2804660d2a011982c080466050e011981228046604ae011981e2804660316011981ce80466022e01198125804660222011981ed8046604420119825b8046604060119830080466064a011982bc80466097e0250808bc0e74022f038f008bc0f2c022f0503008bc0f64022f0571008bc1044022f042b008bc166c022f0427008bc1084022f0531008bc13fc022f0583008bc100c022f050f008bc187c022f03c5008bc062c022f069f008bc1764022f0113008bc0f6c022f0221008bc1804022f0115008bc12dc022f0203008bc07c4022f0579008bc08a4022f04bf008bc139c022f028b008bc189404a1011581048045603f20115825e804560a26011582bc80456051a0115825c818b20227039d0089c0c54022701f50089c0a5c022702090089c12e4022704bd02bc4043e0206010f81f58043e0796010f82818043e0ae2010f82088043e0856010f82cd8043e084e010f82108043e0a62010f827f8043e0b06010f82018043e04c6010f81d28043e0d3e010f81f08043e0b52010f820f8043e084a010f82168043e0a02010f82178043e0866010f82cc8043e0b2e010f81ec8043e0b96010f80828043e021e0113808a8044e07aa0113821a8044e0862011381f28044e0a5a011381f18044e0a46011380838044e02220113825b8044e0406011380f88044e0af2011382898044e0976011381be8044e047a01138153807da022301070088c0824022304bd0088c07ec022305790088c144c022304b90088c0a34022302c50088c0abc0539010781038041e0d3602048081c0f2c020705030081c15c4020704110081c10ac0207059b0081c109c020704210081c14c4020704ff0081c160c020704030081c098c020703a50081c0f64020701030083c0f34020f050d0083c0f14020f050f0083c187c020f056100c54040e0796010382818040e0ae2010382088040e0856010382cd8040e084e010382108040e0a620103827f8040e0b06010382018040e04c6010381d28040e0d3e010381f08040e0b520103820f8040e084a010382168040e0a02010382178040e08660103821b8040e0bce010382d18040e0b32010382cb8040e07b2010382e58040e07aa010382968040e07c6010382918040e0d3200a08080c01fc0203013b0080c0e94020302170080c1a7c020303cb0080c140c020305710080c1044020305a90080c107c020304250080c10ac0203042d0080c14040203042f0080c10cc020305990080c165c0203059b0080c109c020304210080c0f64020301130080c0f340203050d0080c0f140203050f0080c187c020306330080c1504020306150080c0e64020301010081c0fac020701070081c199c020701170081c0444020704350081c1604020703e50081c10c4020702870081c1aec020702450081c0f0402070103008cc088402330325008cc0cfc02330319008cc155c02330377008cc0ed4023302a5008cc0d4c06350103818a8040e0a72010382ea80cfa020303cb0080c140c020305710080c10440203042b0080c166c020304270080c1084020305b30080c1034020302170080c04ec020301130080c0f340203050d0080c143c0203063b0080c106c020304190080c1054020304130080c103c0203064f0080c15d4020305290080c1454020304590080c16a40203041f0080c10940203042d0080c14040203042f0080c10cc020304370080c179c020304430080c1a84020304490080c1134020304550080c187c0203007f0080c1504020303d90080c0f14020306330080c1854020303990080c114c0203044f0080c14c4020304ff0080c10140203056b0080c0e94020303e90080c1634020304390080c10f40203058f0080c164c020301010081c17b402070103008cc19ec023303e5008cc0764023306bb008cc0dcc023306d5008cc154c07e5010181e5804060a06010182b8804060822010182d480406083e0101821280406085601018216804060a0201018217804060866010182cc80406086a010182d58043200ff013b003fc0e9400ff0217003fc0f2c00ff0503003fc15c400ff0411003fc10ac00ff059b003fc109c00ff0421003fc16cc00ff040d003fc1a7c00ff03e1003fc0fa400ff058d003fc16a400ff041f003fc109400ff042d003fc140400ff042f003fc10cc00ff0437003fc10e400ff043d003fc163c00ff0593003fc179c00ff0443003fc14c400ff04ff003fc101400ff0597003fc0f6400ff0575003fc14a400ff0515003fc116400ff03df003fc02fc00ff065b003fc046400ff007f0080c0ee4020300810080c17b4020300fd0080c0fac020301050080c03fc020300fb0080c0f34020303e50080c10c40203050d0080c0f140203050f0080c187c020306a10080c178c0203018b0080c18ec020305450080c11240203038d0080c106c020303f30080c1064020304150080c104c0203040f0080c19ec020301d90080c1a9c020303c10080c079c020301e30080c0fbc020303f10080c0c4c02030321019e403f6074a00fd8215803f60b3600fd8213803f6084200fd81ec803f6079600fd8281803f60ae200fd8208803f601fa010181e6804060a1a010181e2804060a1e0101830f804060bc6010182b08062a01fb0081007ec0e0c01fb03a5007ec1a7c01fb03e1007ec0f2c01fb0503007ec15c401fb0411007ec16a401fb041f007ec109401fb042b007ec10b401fb0501007ec10bc01fb0597007ec0f6401fb05cb007ec0cbc01fb0337007ec03f40203010100c2c0f54030b043100c2c0f94030b052d00c2c0f8c030b052300c2c1584030b060900c2c1a6c0409) (ReplayFast.packedGroup 3 0x10b809d8042e0856010b82cd8042e084e010b82108042e0ae2010b82088042e0202010b80878042e079a010b82868042e0c3e010b82878042e0d2e010b81cc8042e078a010b80818042e07d6010b82988042e09fe010b82c18042e0806010b81318042e0726010b81d28042e0d3e010b82d48042e083e010b82128042e085a010b82808042e085e010b82198042e0b32010b82cb8042e086a010b834a8042e0b02010b81438042e048a010b812b8042e0232010b81f28042e0216019b82188066e0d86019b80c28066e0442019b81928066e067e019b81d98066e0632019b827380c5a030b039300c2c095c030b03cd00c2c1434030b03c500c2c08bc030b053900c2c1754067d0119803f804660726))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x42f007dc165c01f703d9007dc040c01f703eb007dc043c01f703cd007dc143401f703c5007dc143c01f7061f007dc062c01f7010b007dc065c01f700ff007dc03ec02330221008cc0f9402330431008cc07fc02330325008cc08240233060f008cc0cfc02330579008cc0a54023304c101594042e0796010b82818042e07b2010b803f8042e042e) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x59b007dc109c01f70421007dc14c401f704ff007dc160c01f70101007dc100c01f70263007dc0e9401f70217007dc16a401f7041f007dc109401f7042d007dc140401f7) (ReplayFast.packedGroup 0 0x7dc01fc01f7013b007dc0f2c01f70503007dc15c401f70411007dc10ac01f7))))))
def a2 : List (Nat × Nat) := [(63,0xc005702780a2040), (125,0xee06002780a2040), (126,0x7883bc1c20c004882380a2040), (128,0xc004f0144080011), (131,0x1a00c905a02c01440a00488238108010), (136,0x3b81a00cf06683241680b0051024411c0880420138090010), (137,0x7883401920c405a02c01520a10488238108010), (138,0x1a00cf06603241680b005682881420910470220108010), (139,0x34a0f1077034019e0cc06483001600aa0538238080010), (194,0x3c41dc0d006682c015e0aa054828811c070)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1198286804660c960119803f804660a1e0119831d8046608360119820c80466082a0119820980466081e01198327804660d8e011980d28046600960119807f804660c3e01198369804660a9e011981d18046607da0119810b804660d3e011981f0804660aea01198294804660b520119820f80466084a01198216804660a02011982178046608660119821b804660bce01198221804660b820119822b8046608b60119822f8046608c60119828d804660b46011981f4804660b1a0119821c8046607b201198220804660b560119816080466058601198342804660bae011981f38046607ca0119808c8065e0cf6019781cc8065e0182019782328065e021e05ae808cc0f2c02330503008cc0f6402330571008cc10440233042b008cc166c02330427008cc1084023305b3008cc10340233007f008cc14c4023304ff008cc101402330583008cc100c0233056b008cc1b4c02330217008cc0e8c023300ff008cc0f3c0233050d008cc187c0233054f008cc16a40233041f008cc10940233042d008cc14040233042f008cc10cc02330437008cc179c023305a3008cc1104023305ab008cc0b04023302c3008cc175c023303e5008cc1a14023303e7008cc0e7c0233039b008cc192c0233050f008cc18ec0233041b008cc106402330415008cc104c0233040f008cc193c023306c7008cc0694023300d3008cc039c023303ed008cc15d402330529008cc110c023305c1008cc115c0233045b008cc117c02330463008cc146c023303e9008cc163402330439008cc10f40233058f008cc164c023305c3008cc15fc02330465008cc043c023305ad008cc16bc0233056f008cc0f240233053f008cc0f4c0233011900cbc04ec032f041700cbc151c032f03db00cbc002c032f016300cbc0344032f03a700cbc120c032f062f00cbc0c3c032f043b00cbc136c032f04d500cbc15f4032f035b01b4404ee0036013b80b880382023303ab008cc12240233030f008cc10fc023303a7008cc12e4023304cf008cc137c0233058b008cc0d2c06d1010f822f8043e0a32010f828b8043e0782010f81b88043e06da010f822e8043e08c2010f80af8043e02de019c8085c12a4021704f10085c144c021702ad02934041606e2010581b6815da01ff03cb007fc140c01ff0571007fc104401ff042b007fc166c01ff03cf007fc143401ff050f007fc18ec01ff041b007fc106401ff0415007fc104c01ff040f007fc16a401ff041f007fc109401ff042d007fc140401ff042f007fc10cc01ff0437007fc179c01ff0443007fc1a8401ff0449007fc0fb401ff007f007fc109c01ff0421007fc16cc01ff040d007fc1a7c01ff03e1007fc0fa401ff058d007fc10e401ff0531007fc13fc01ff0405007fc166401ff0575007fc14a401ff0515007fc116401ff03df007fc02fc01ff065b007fc176c01ff06a5007fc022c01ff0089007fc03d401ff00fb007fc040c01ff0435007fc03fc020b02d50082c0fac020b06410082c18840cf500ff81e5803fe0a0600ff82b8803fe082200ff82d4803fe083e00ff8212803fe085600ff8216803fe0a0200ff8217803fe086600ff82cc803fe0aea00ff8294803fe0a2a00ff822c803fe0b3600ff8213803fe084200ff8298803fe09fe00ff8202803fe07d200ff82c6803fe086e00ff821c803fe0b6600ff8206803fe00fe00ff82f3803fe088600ff81e7803fe0a1a00ff8350803fe089200ff81ef803fe0cb600ff81f6803fe0bb600ff834f803fe07c200ff805f803fe0d4a00ff807a803fe020600ff821a803fe0a1e00ff8045803fe011200ff807d803fe01fa00ff80ed803fe0c7600ff820d803fe083200ff820a803fe082600ff8207803fe0c3e00ff81e2803fe042e00ff82d1803fe0b8600ff81ec803fe031600ff81ca803fe020200ff8220803fe01fe010582d5804160d92010581f9804160afe0105833e81a9a0207043d0081c163c020705930081c0e8c020705ed0326403fe079600ff8281803fe0ae200ff8208803fe0b5200ff820f803fe084a00ff8215803fe085a00ff8280803fe085e00ff8219803fe086e00ff82f3803fe0b4600ff82ba803fe0a5200ff828a803fe08b200ff82cd803fe084e00ff8210803fe0b6600ff82e1803fe0a6200ff827f803fe080a00ff81f4803fe0b1a00ff821c803fe079e00ff8286803fe088600ff8350803fe089200ff8287803fe0c7600ff820d803fe083200ff820a803fe082600ff8207803fe07be00ff834f803fe07c200ff8206803fe017e00ff81f6803fe0bb600ff81ec803fe042e00ff832d803fe0d4a00ff8044803fe01f600ff81e2803fe0c3e00ff8045803fe01fa00ff80c5803fe072a00ff8080803fe088200ff80d4803fe00fe00ff82cc803fe086a00ff82d5803fe01fe010381618040e0b5a010381f28040e0d0a010381e08040e07ce010380d08040e033e010380b58040e02b205648080c10340203065b0080c190402030621035e403fe0b5600ff8340803fe0bae02c2807ec0f2c01fb0503007ec15c401fb0411007ec10ac01fb059b007ec18ec01fb041b007ec106401fb0415007ec104c01fb040f007ec109c01fb0421007ec16cc01fb040d007ec0fa401fb058d007ec16a401fb041f007ec109401fb042d007ec140401fb042f007ec10cc01fb0437007ec10e401fb0531007ec13fc01fb0405007ec0f6401fb038d007ec158401fb067b007ec190407d500fb81e5803ee0a0600fb82b8803ee082200fb8215803ee0b3600fb8213803ee084200fb8298803ee09fe00fb8202803ee0b6600fb8206803ee0cb600fb8287803ee0c7600fb820d803ee083200fb820a803ee082600fb8207803ee00fe00fb82c1803ee0b8600fb8201803ee0d8200fb832781b1a00ff0217003fc0f2c00ff0503003fc15c400ff0411003fc10ac00ff059b003fc109c00ff0421003fc14c400ff04ff003fc160c00ff013b003fc01fc01f70101007dc100c01f700fb007ec150401fb0081007ec03f401ff061f007fc0fac01ff050d007fc04140799) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x64f008cc1b1c0233004b008cc0514023300ff008cc187c023306d3008cc153c023303a3008cc085c0233069f008cc0f8402330575008cc14a4023305a9008cc107c02330425008cc10b402330501008cc10bc02330433008cc10dc023305e7008cc110c023305c1008cc115c0233045b008cc117c02330463008cc146c023303e9008cc163402330439008cc0464032f03af00cbc1904032f067b00cbc0e64032f00c100cbc00b4032f046500cbc147c032f058100cbc1b6c032f02c100cbc0b0c032f03c102d740466079601198281804660ae201198208804660856011982cd80466084e01198210804660a620119827f80466080a011982d980466081a011982c1804660806011982b580466079e) (ReplayFast.packedGroup 2 0x8cc0f2c02330503008cc15c402330411008cc10ac0233059b008cc109c02330421008cc14c4023304ff008cc1014023305b3008cc103402330583008cc100c0233056b008cc0f3c0233050d008cc192c0233007f008cc143c0233063b008cc106c02330419008cc105402330413008cc103c0233))))
def a3 : List (Nat × Nat) := [(63,0x6002780a2040), (125,0x6942200c004f024008002f), (126,0x11e06002d014209e048810007c00e), (127,0xf006002b813c040), (128,0x3a11c64d8e6222d3155045821e0d282b813c06e03080f806002f), (129,0xe84719363955029c06e028013c03e00e), (130,0x2020ff07a83901c20b4), (133,0x39019e0cb063829c144084), (135,0x1dac2e010107f83c01c20710280134092030), (140,0x1e00d00600278120040), (157,0x14c06601c40b8050026812805a011)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5b30011c1034004705830011c100c0047056b0011c0f3c0047050d0011c192c0047007f0011c143c0047063b0011c106c004704190011c1054004704130011c103c0047064f0011c1b1c004701a50011c03fc0047061f0011c1b4c0047054f0011c0fb40047069f0011c0f84004705750011c14a4004705a90011c107c004704250011c10b4004705010011c10bc004704330011c10dc004705e70011c110c004705c10011c115c0047045b0011c117c004704630011c146c004702cd0011c16ac004702c70011c0f94004703e70011c008c008b03990022c0304008b06170022c1194008b03e30022c043c008b03630022c0d94008b03590022c0d5c008b05870022c0d240a4d002381e58008e0a06002382b88008e0822002382158008e0b36002382138008e0842002382d98008e081a0023803f8008e0a620023827f8008e080a002382c18008e0806002382b58008e0da60023808c8008e058e002381f38008e059a002381f28008e0b56002381e78008e0a1a002383258008e0a1e0023831d8008e08360023820c8008e082a002382098008e081e002383278008e0d8e002380d28008e0062002380118011600960045807f801160c3e004582a7801160746004581f680116042e0045834f8011607c2004582ba801160a52004582d480116083e0045821280116085a0045828080116085e0045821980116086e004582f3801160886004582e08011608ae0045822d8011608be00458231801160a36004581ec801160a76004581fa8011607fe004581fd8011607d2004582c680116087200458214801160a2a0045822c801160cf6004582bf8011608ca004580878011603360045815f801160736004580ed801160a4a004582118011607920045803e8011600560045824180116008a006b801c801ae006a006b82b3801ae0bfa006b81bc801ae000e006b81c3801ae005e006b82e8801ae0bf2006b81cb801ae0156006b8057801ae09ca006b8303801ae07de006b81a6801ae0a8e006b8182801aa00fb0593003ec164400fb043b003ec124400fb0291003ec011400fb002901fb401ae0796006b834f801ae079e006b8286801ae0a1e006b8281801ae0856006b82cd801ae084e006b8210801ae0ae2006b8208801ae0c3e006b807f801ae0b66006b8206801ae00fe006b8298801ae09fe006b8202801ae0b06006b8201801ae0ad6006b8369801ae0a9e006b82d5801ae07d2006b82c6801ae0b52006b820f801ae084a006b8216801ae0a02006b8217801ae0866006b821b801ae0872006b831d801ae0836006b820c801ae082a006b8209801ae081e006b8327801ae0c96006b8363801ae0096006b833d801ae0afe006b82ba801ae0a52006b82f3801ae0886006b82e0801ae08ae006b822d801ae08be006b8231801ae0a36006b8232801ae07da006b80d2801ae0232006b8163801ae07ce006b8166801ae07ca006b8087801ae042e006b81d1801ae0336006b815f801ae03b6006b8292801ae0792006b829f801ae0852006b8211801ae0736006b803e801ae0046006b8069801ae0d42006b8224801ae07c2006b828a801ae08b2006b81ee801ae0036006b80b8801ae016e006b803d801ae00d601e780368079e0ace01e782b28079e06f201e780148079e000e01e7802c8000203b7028300edc0d8c03b7036500edc13b403b7035702934066e0796019b82ba8066e0a52019b82818066e0ae2019b82088066e0b52019b820f8066e084a019b82158066e085a019b82808066e085e019b82198066e086e019b82f38066e0886019b82e08066e08ae019b822d8066e00fe019b81f68066e0b36019b82138066e0842019b82988066e09fe019b82c18066e0806019b83258066e080a019b82d98066e081a019b82b58066e079e019b82868066e0a1e019b831d8066e0836019b820c8066e082a019b82098066e081e019b83278066e0d8e019b80d28066e0da6019b808c8066e058e019b81f38066e059a019b81f28066e08be019b82318066e0a36019b81f48066e0b1a019b821c8066e0096019b833d8066e0afe019b82328066e021e019b82d58066e00ca019b80738066e01fe019b830f8066e0a9e019b82058066e0b0a019b828a8066e08b2019b82298066e0d42019b82248066e089e019b834f8066e07c2019b828b8066e0b26019b81ec8066e0a76019b81fa8066e07f2019b82008066e0b86019b82148066e073e019b815e8066e033601db82408076e092201db82448076e087601db80228076e027601db81c28076e004a01db820b8076e080e01db82a38076e05ea01db81ed8076e05de01db80058076e02c601db81a48076e068e01db82258076e08ba01db80298076e015a006280cdc10f40337058f00cdc10fc0337059100cdc137c033702ab00cdc00ac0337036500cdc0ff40337004500cdc0a0c033700390211402de07ca00b781d7802de079600b78281802de0ae200b78208802de085600b782cd802de079e00b78286802de0a1e00b7831d802de083600b7820c802de082a00b78209802de081e00b782d0802de07da00b782ba802de0a5200b782d4802de083e00b78212802de085a00b78280802de085e00b78219802de086e00b782f3802de088600b782e0802de08ae00b7822d802de0a2e00b7805b8066e0172019b82fe8066e0812019b81f88066e0012019b81818066e0ac6019b81868066e08ba019b81d38066e02be00d080cbc0f9c032f03af00cbc0f2c032f050300cbc15c4032f041100cbc10ac032f059b00cbc0f3c032f050d00cbc143c032f063b00cbc106c032f041900cbc1054032f041300cbc103c032f040b00cbc1614032f03ed00cbc1a7c032f03e100cbc15d4032f052900cbc16a4032f041f00cbc1094032f042d00cbc1404032f042f00cbc10cc032f043700cbc179c032f044300cbc1704032f045700cbc116c032f045f00cbc1464032f00ab00cbc02b4032f040700cbc17f4032f03ef00cbc18fc032f001900cbc158c032f030d00cbc1184032f03ab00cbc05bc01c1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2382ba8008e0a52002382d48008e083e002382128008e085a002382808008e085e002382198008e086e002382f38008e0886002382e08008e08ae0023822d8008e08be002382318008e0a36002381f48008e0b1a0023821c8008e0a620023827f8008e0b06002382028008e0806002382b58008e0c96002383278008e0da6002383638008e0a9e002380a28008e0096002380118011607d600458320801160cf6004581cc8011601820045830b80116005a004582328011607c60045828f801160b020045836d801160782004580f48011606ca004581a880fc2004701190011c0f2c004705030011c15c4004704110011c10ac0047059b0011c109c004704210011c14c4004704ff0011c10140047) (ReplayFast.packedGroup 2 0x8e01fe002381e58008e0a06002382b88008e0822002382158008e0b36002381e78008e0a1a002382878008e0c760023820d8008e08320023820a8008e0826002382078008e084e002382108008e0c3e002381f68008e00fe002382d98008e081a0023834f8008e07c2))))
def a4 : List (Nat × Nat) := [(17,0xf00600278120040), (91,0xfa85202000f007083781900c0050014008c04001e80ec05a011), (203,0x1f50a605202000f007083781980c0050017c0a004a02000e4052011)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf9003ac0b7c00eb03e7003ac0b9400eb03e5003ac113400eb0455003ac114c00eb044f003ac0f0c00eb069f003ac0f8400eb0547003ac0f7400eb0171003ac01e400eb0075008cc04640337044b00cdc0564033700c700cdc066c037300e100dcc036c037300d700dcc159c0373059100dcc0164037301b900a84066e075e019b81d58066e08fe019b81868066e0bfa019b81d38066e08ea00d0808cc0e4c023304e1008cc089402330451008cc095c023300d9008cc059402330243008cc0384023303bd008cc1814023304ad008cc0eac023302fd021f401f60796007d8281801f60ae2007d8208801f60b52007d820f801f60856007d82cd801f60852007d8211801f6079e007d807f801f6042e007d8213801f60842007d8286801f60c3e007d81ec801f6078a007d8287801f60046007d8022801f60c2a007d81cc801f60aea007d8294801f60a2a007d822c801f60a62007d827f801f6080a007d81f4801f60b1a007d8212801f6085a007d8280801f6085e007d8219801f6086e007d821c801f60b66007d8206801f600fe007d82f3801f60886007d8350801f60892007d82cc801f60706007d82b0801f60466007d816a801f6086a007d82e3801f607da007d8324801f60206007d8079801f6087a007d82c7801f60b26007d82f6801f605be007d81f3801f605ca007d81f2801f60786007d834f801f607c2007d829d801f607ea007d81fc801f60802007d81cf801f600fa011981ed8046600c20119802e804660156011981fe80466098e0119801c8046607520119801f80466005605908055c171c0157037d0055c1284015705670055c00a40bf5007d81cf801f60796007d8281801f60ae2007d8208801f60856007d82cd801f6084e007d8210801f60b66007d8298801f609fe007d8202801f607d2007d82c6801f60b52007d820f801f6084a007d8216801f60a02007d8217801f60866007d821b801f60872007d82ba801f60a52007d828a801f608b2007d8206801f600fe007d82f3801f60886007d81e7801f60a1a007d8350801f60892007d82cc801f60046007d81ec801f6042e007d81e2801f60c3e007d8287801f601fe007d81c1801f60ac2007d8119801f605aa007d821a801f60b8e007d81f6801f60c92007d8081801f601e6007d831d801f60836007d820c801f6082a007d8209801f6081e007d821e801f60b1e007d82c9801f60bda007d8022801f60c2a007d81cc801f60cf6007d807c801f605be007d81f3801f60726007d82d0801f60786007d82a3801f607ba007d8336801f602e2007d803c801f604ae007d8070801f6045a007d8111801f608fe007d8106801f60a26007d830e8102200d703cf0035c143400d7050f0035c10ac00d7059b0035c109c00d704210035c0f2c00d705030035c15c400d704110035c187c00d700ff0035c085c00d703d90035c0f1400d700230035c011400d706150035c15bc00d703c90035c14fc00d703d30035c041400d705a90035c107c00d704290035c0a0c00d704230035c15d400d705290035c145400d704590035c14c400d704ff0035c101400d703e90035c163400d704250035c10b400d705010035c10bc00d704330035c10dc00d704390035c16cc00d7040d0035c01fc00d705e70035c110c00d706a10035c112400d705990035c0e0c00d705610035c08cc00d702d50035c10d400d705c70035c0fb400d706490035c040c00d701670035c06ac00d702df0035c0f9c00d702e50035c0f9400d703af0035c113400d704550035c170c00d7006b003ec01b400fb0417003ec151c00fb03db003ec058c00fb01a3003ec0edc00fb016b003ec05bc00fb0451003ec0fc400fb023b003ec0d3c0635006d81df801b60796006d82ba801b60a52006d828a801b608b2006d8281801b60ae2006d8208801b60b52006d820f801b6084a006d8215801b6085a006d8280801b6085e006d8219801b6086e006d82f3801b60886006d81e7801b60a1a006d8350801b60892006d81f6801b60c92006d8229801b6089e006d80b8801b60ca2006d80ac801b602be006d82b2801b60896006d81f7801b6076a006d806c801b600da007d81a2801f602ca007d81de80da200d703cf0035c143400d7050f0035c10ac00d7059b0035c109c00d704210035c0f2c00d705030035c15c400d704110035c187c00d700ff0035c085c00d703d90035c0f1400d700230035c011400d706150035c15bc00d703c90035c14fc00d703d30035c041400d702830035c0efc00d705750035c14a400d705150035c116400d705310035c13fc00d704050035c0fa400d7058d0035c16a400d7041f0035c109400d7042d0035c140400d7042f0035c10cc00d704370035c10e400d705b30035c103400d7007f0035c179c00d704430035c1a8400d704490035c166400d703830035c158400d702330035c0b5400d704350035c171c00d703ed0035c192400d701030035c055400d701ab0035c0b7c00d703e70035c0b9400d703e50035c113400d704550035c1a7c00d703e10035c01ac00fb03db003ec058c00fb01a3003ec05ac00fb0565003ec114400fb03b1003ec031c00fb0053003ec13f400fb0151003ec0eec06d1006b81e5801ae0aea006b8294801ae0a2a006b822c801ae0a06006b82b8801ae0822006b8215801ae0b36006b8213801ae0842006b8298801ae09fe006b8202801ae07d2006b82c6801ae0b52006b820f801ae084a006b8216801ae0a02006b8217801ae0866006b821b801ae0872006b82d9801ae081a006b803f801ae0bce006b8221801ae079e006b8286801ae0d42006b8224801ae0b32006b8011801ae07b2006b810b801ae078a006b830f801ae0a1e006b807f801ae0706006b82b0801ae0466006b816a801ae086a006b82e3801ae07da006b8324801ae0206006b80d5801ae05ca006b81f2801ae075e006b8022801ae0726006b8229801ae089e006b82a3801ae07ba006b8336801ae0ca2006b812b801ae02b2006b81128112a008b025f0022c09740441) (ReplayFast.packedGroup 4 0x6b807c801ae05be006b81f3801ae05ca006b81f2801ae0816006b82c2801ae089a006b822a801ae0786006b834f801ae07c2006b829d801ae07ea006b81fc801ae0802006b8214801ae0506006b8211801ae00d60075803e801d600ea00f781ed803de044200f78030803de00ba00f78055803de0a2600f781fe803de01b600f7801c803de007e00f78012803de005600f78203803de0bfa00f782c8803de03da00f7823f803de08f600f781d4803de041a00f78070803de025a00f78123803de049e00f780b5803de077a00f7818d8114200eb00ff003ac0f3c00eb0217003ac10ac00eb059b003ac109c00eb0421003ac0f2c00eb0503003ac15c400eb0411003ac143400eb061f003ac0f6400eb03c5003ac143c00eb0023003ac011400eb0615003ac0a0c00eb006b003ac01f400eb056f003ac0f2400eb053f003ac0f4c00eb0105003ac16cc00eb0531003ac13fc00eb0405003ac0fa400eb058d003ac16a400eb041f003ac109400eb042d003ac140400eb042f003ac10cc00eb0437003ac10e400eb0575003ac14a400eb0515003ac116400eb040d003ac01fc00eb05e7003ac110c00eb06a1003ac112400eb0599003ac0e0c00eb0561003ac08cc00eb02d5003ac10d400eb05c7003ac0fb400eb0649003ac040c00eb00f3003ac18ec00eb041b003ac106400eb0415003ac104c00eb040f003ac10f400eb058f003ac164c00eb05ed003ac0e6400eb067b003ac059c00eb0155003ac03dc00eb))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x6b8215801ae0b36006b8213801ae0842006b82d9801ae0a62006b827f801ae080a006b81f4801ae0b1a006b82d4801ae083e006b8212801ae085a006b8280801ae085e006b8219801ae086e006b821c801ae0aea006b8294801ae0a2a006b822c801ae081a006b803f801ae0bce006b8221801ae079e006b8286801ae0d42006b8224801ae0b32006b8011801ae07b2006b810b801ae078a006b830f801ae0a1e006b807f801ae0706006b82b0801ae0466006b816a801ae086a006b82e3801ae07da006b8324801ae0206006b8079801ae0c76006b820d801ae0832006b820a801ae0826006b8207801ae087a006b82c7801ae0b26006b82f6801ae008a006b830a801ae0732006b833d801ae025e) (ReplayFast.packedGroup 0 0x6b81e5801ae0a06006b82b8801ae0822))))
def a5 : List (Nat × Nat) := [(34,0x7202d01620af0528288122084), (53,0x7f83c01dc0e106f030013c040), (54,0x5c02d410007f83c01dc0de0600280122060028013c09a04902000ec06002d), (85,0x2aa033811606e02f013c09a04901b809803e008)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x69f0035c0f8400d703e90035c163400d705030035c15c400d704110035c16a400d7041f0035c109400d7042b0035c10b400d705010035c10bc00d704330035c10dc00d704390035c0fcc00d706110035c19c400d705590035c077c0d4d005381608014e0bae02c2801fc0f2c007f0503001fc0f64007f03cf001fc1434007f03c5001fc143c007f042b001fc166c007f0427001fc1084007f0571001fc1044007f061f001fc03fc007f0023001fc0114007f0383001fc0e4c007f063b001fc106c007f0419001fc1054007f0413001fc103c007f040b001fc1614007f05a1001fc15d4007f0529001fc1454007f0459001fc114c007f05a9001fc107c007f0425001fc10b4007f0501001fc10bc007f0433001fc10dc007f05e7001fc110c007f06a1001fc1124007f044f001fc0f0c007f03ed001fc01fc007f0217001fc16cc007f040d001fc1a7c007f03e1001fc0fa4007f058d001fc10e4007f043d001fc163c007f053b001fc0fd4007f0531001fc13fc007f0405001fc0ffc007f03fb001fc164c007f0599001fc1584007f0233001fc0b54007f02e5001fc0b7c007f0435001fc0f94007f03e7001fc171c007f05ed001fc1924007f0103001fc03e4007f00f3001fc06ac007f01dd001fc0484007f0155001fc01ac007f054d001fc0fcc007f00c1001fc19ec007f06a7001fc0f04007f01e5001fc0784007f03ef001fc0fc4007f0563001fc0f5c007f03c7001fc0f24007f0525001fc0464007f003f0029c014c013f0191004fc064c013f009f007bc0f6c01ef0221007bc018401ef005f007bc017401ef0237007bc0a0401ef00ab007bc144c01ef00f70096c01d4025b035d0096c096c025b04fb0096c13ac065900f781c1803de079e00f78286803de0a1e00f781e2803de09e600f78127803de065a00f78106803de09c600f78274803de03da00f78136817ca013f03c9004fc0e4c013f03cf004fc1434013f050f004fc151c013f00f7004fc01bc013f0075004fc096c013f0279004fc09c40b9d00758137801d604ee035c8037c13cc064d005381e58014e0a060053807f8014e0856005382cd8014e084e005382108014e0ae2005382088014e079e005382868014e0c3e005380358014e0a9a005381f98014e0aea005382948014e0a2a0053822c8014e0a620053827f8014e080a005381f48014e0b1a005382d48014e083e005382128014e085a005382808014e085e005382198014e086e0053821c8014e0b66005382068014e00fe005382f38014e0886005383508014e0892005382cc8014e0046005381ec8014e042e005381e28014e0a1e005381c18014e0ac2005381198014e05aa0053821a8014e0b8e005381f68014e0c92005380818014e02aa005380d58014e05be005381f38014e05ca005381f28014e0d3e005381f08014e00de005381ed8014e02c60053803a8014e0346005380298027e02d605648037c0f2c00df05750037c14a400df05150037c116400df03e90037c163400df05030037c15c400df04110037c16a400df041f0037c109400df042b0037c10b400df05010037c10bc00df04330037c10dc00df04390037c10f400df058f0037c1a7c00df03e10037c166c00df04270037c108400df05b30037c103400df007f0037c0fb400df05e70037c110c00df03cf0037c143400df06a10037c112400df050f0037c18ec00df041b0037c106400df04150037c104c00df040f0037c168400df00230037c0f6400df02170037c0f1400df061f0037c03fc00df03830037c158400df02330037c0b7c00df05990037c0b5400df04350037c0b9400df03e50037c0f9c00df05310037c13fc00df04050037c171c00df05930037c17b400df06490037c040c00df00f90037c03cc00df01ab0037c055400df006b0037c153400df03f30037c030400df067b0037c077400df06a70037c078400df03f10037c079400df03ef0037c158c00df03d70037c0f1c00df003f0037c102c00df05850037c048400df01190037c0f0400df01670037c011400df04530037c113c00df053b0037c0fd400df03f90037c100400df05470037c0f7400df01710037c068c00df03b30037c056400df05650037c112c00df03b50037c036400df04e90037c0c9c00df05f30037c08d400df02690037c083400df05790037c187400df04c30037c0ff400df035d0037c01bc013f03bd00b2400fe0182003f817f800fe0606003f821f800fe0812003f806b800fe08f2003f803e800fe007e009f80c88027e031e009f804f801d2023303a7008cc0bec023302f3008cc101c0233043b008cc0094023301b7008cc03140239007d81d5801f60606007d8070801f608f604088035c01f400d7057b0035401f6079e007d807f801f6042e007d8215801f60b36007d8213801f60842007d81e5801f60a06007d82b8801f60822007d8286801f60c3e007d81ec801f6078a007d8287801f60046007d8022801f60c2a007d81cc801f60aea007d8294801f60a2a007d822c801f60a62007d827f801f6080a007d81f4801f60b1a007d82d4801f6083e007d8212801f6085a007d8280801f6085e007d8219801f6086e007d821c801f60b66007d8206801f600fe007d82f3801f60886007d8350801f60892007d82cc801f60706007d82b0801f60466007d816a801f6086a007d82e3801f607da007d8324801f60206007d80aa801f60356007d821e801f60b1e007d82c9801f60bda007d816f801f607ce007d8172801f607ca007d81c9801f608a6007d8227801f60786007d834f801f607c2007d829d801f607ea007d81ff801f607f6007d81f9801f6050e007d8122801f604ae007d81c7801f600fa0119803a8046601ee011981ed8046600c201198055804660a2601198113804660896011980da80466018e0150807bc0e3c01ef0223007bc089401ef03f7007bc112c01ef00c9007bc06d402a1007d80b1801f602b2007d8303801f6044a044a803ac192400eb01a3003ac05ac00eb0565003ac0ec400eb01b5003ac031c02a1) (ReplayFast.packedGroup 3 0xad80cf802b6033a00ad824c802b602de00ad82b2802b607e200ad824a802b60ac600ad822e802b6015a05f6805cc0fb401730663005cc0f2c01730503005cc15c401730411005cc16a40173041f005cc10940173042b005cc10b401730501005cc10bc01730433005cc10dc017305e7005cc110c017303cf005cc1434017306a1005cc112401730575005cc14a4017305c1005cc115c0173045b005cc117c01730519005cc145401730459005cc05c4017301a1005cc067401730159005cc057c01730565005cc0fbc0173049b005cc158c01730461005cc04cc017300b900e74027e05a200528035c0f2c00d705750035c14a400d705150035c116400d7044d0035c115400d704530035c113c00d7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xad8212802b6085600ad8216802b60a0200ad8217802b6086600ad821b802b60bce00ad8221802b6079e00ad8286802b60d4200ad8224802b60d3e00ad81f0802b60aea00ad8294802b60b8200ad822b802b608b600ad828b802b60b3600ad8213802b6084200ad82e1802b60a2a00ad822c802b6017200ad820b802b60a8e00ad81ed802b602c6) (ReplayFast.packedGroup 0 0xad81f6802b60cc600ad81e5802b60a0600ad82b8802b6082200ad82d4802b6083e))))
def a6 : List (Nat × Nat) := [(31,0xf0070830013c040), (41,0xee06f034019e0c9051023810804e), (53,0x38c88d41fc0e006001c40bc050026810007c020), (55,0x3c01de0ed072033015806c), (58,0x8003f41d80dc05f82ec16607c), (62,0x8702980fd070837419806c0280134094021), (79,0xee06f033c1920a2048823810804e), (86,0x1f50be05e02e00f006001840a004d0248100076030)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x42b0011c166c004704270011c1084004705b30011c10340047069f0011c0f84004705a90011c107c004704250011c10b4004705010011c10bc004704330011c10dc004705e70011c110c004703e90011c1634004704390011c14c4004704ff0011c1014004705990011c15d4004705290011c1454004704590011c0f3c004703ed0011c14340047061f0011c1a84004704490011c03fc0047003f0011c0fac004706410011c008c006b03b9001ac1534006b054f001ac0fcc006b0611001ac10d4006b00c1001ac1a9c006b05c7001ac07740205002381e58008e0a06002382b88008e0822002382158008e0b36002381e78008e0a1a002382878008e0c760023820d8008e08320023820a8008e0826002382078008e084e002382108008e0b66002382068008e007e002381f58008e0c42002381f48008e0b1a002382d48008e083e002382128008e085a002382808008e085e002382198008e086e0023821c8008e0c82002381ec8008e078a0023830f8008e01fe00238011800d6008a003582f3800d6088600358350800d60892003581f6800d600fe0035810b800d60a620035827f800d6080a003582ba800d60a520035828a800d608b20035830a800d607320035801a801860b8e0061832480186020600618079819ea006b03cf001ac0f2c006b0503001ac0f64006b050d001ac0f14006b050f001ac10ac006b059b001ac109c006b0421001ac15c4006b0411001ac187c006b00ff001ac008c006b0045001ac085c006b0615001ac0e64006b063b001ac106c006b0419001ac1054006b0413001ac103c006b05b3001ac1034006b003f001ac0fac006b0621001ac0fa4006b058d001ac16a4006b041f001ac1094006b042d001ac1404006b042f001ac10cc006b0437001ac10e4006b0641001ac15d4006b0529001ac1454006b0459001ac179c006b0443001ac1a84006b0449001ac1134006b0455001ac114c006b044f001ac0fb4006b007f001ac1a7c006b03e1001ac1664006b0597001ac10d4006b00350030c10c400c302cb0030c0184017300ad005cc1604017303f3005cc184401730559005cc1a9c017301df0348402b60d0a02c28030c0f2c00c305030030c0f6400c302170030c0f3c00c3050d0030c0f1400c3042b0030c166c00c304270030c108400c305710030c104400c3061f0030c143c00c300230030c03fc00c303830030c16a400c3041f0030c109400c3042d0030c140400c3042f0030c10cc00c305990030c10d400c305970030c00d400c304310030c0b2c00c302330030c011400c306150030c0e6400c3069f0030c0f9400c301110030c014c00c304b70030c080c00c301f10030c160400c305790030c144c00c302870030c12ec00c3037d0030c08f400c302a700fb400d6079600358281800d60ae200358208800d60b520035820f800d6084a00358215800d6085a00358280800d6085e00358219800d60b320035821a800d6079e003581ec800d60a1a003581e2800d60a1e003582cd800d6084e00358210800d60c3e0035807f800d6004600358022800d6042e0035830a800d607320035831d800d608360035820c800d6082a00358209800d6081e003582d9800d6081a0035801f800d607d600358310800d607d2003582c6800d6086e0035821c800d60c82003582f3800d6088600358350800d60892003582b9800d60786003581f6800d600fe0035834f800d607c200358298800d609fe00358202800d60852003581d0800d600d6003582c0800d60ade00358141800d6079200358211800d60a7e00358331800d6013e003581f2800d60d22003580e0800d6028e003580a4800d6029a003580d6800d603a20035833d800d6015a0035805c800d607b6003580b1800d600c20035802f800d601ee00358012800d60bfa0035809a800d6006a011980208046608d2011982b38046608da0119823780382004b03870012c00940233012b0017403de0cc600f7834f803de07c200f781e5803de0aea00f78294803de0a0600f782b8803de082200f782d4803de083e00f78212803de085600f78216803de0a0200f78217803de086600f7821b803de0bce00f78221803de0b8200f7822b803de08b600f7828b803de0a2a00f7822c803de02d600f780b7803de0aca00f781f8803de0ac600f7822e803de03660548805cc01fc0173003f005cc0fac017303e9005cc1634017303cb005cc140c01730571005cc1044017305a9005cc107c01730425005cc10ac0173042d005cc14040173042f005cc10cc01730437005cc10e40173059b005cc0f3c0173050d005cc143c0173063b005cc106c01730419005cc105401730413005cc103c01730427005cc1084017305b3005cc103401730621005cc0fb401730663005cc190401730691005cc0704017301ad005cc0744017300ad005cc053c0173014b005cc052401730023005cc03fc017305e7005cc110c017306a1005cc1124017303c3005cc085c0173069f005cc0f8401730575005cc14a4017305c1005cc115c0173045b005cc117c01730519005cc145c017303d9005cc14ec017303f5005cc14c4017304ff005cc1014017303ff005cc0fec01730593005cc145401730459005cc151c017303dd005cc05c401730077005cc02e401ef0661007bc03dc02330563008cc117402330129008cc17d4023303f7008cc159c023301ef008cc088c02330619008cc00e4023301eb008cc0e14008100f78320803de087a00f782c7803de08c200f78099803de039e00f7824d803de038e00f782b2803de087e00f782c8803de092e00f7824a803de099600f78091803de0056011c805cc198c017303cb005cc15d401730529005cc140c01730571005cc1044017305a9005cc107c01730425005cc10ac0173042d005cc14040173042f005cc10cc01730437005cc179c01730443005cc170401730457005cc116c0173045f005cc146401730515005cc116401730159005cc057c01730565005cc0fbc01730563005cc118401730133005cc0714039d) (ReplayFast.packedGroup 4 0x443001ac111c006b03e9001ac1634006b0439001ac170c006b03d9001ac15d4006b0529001ac1454006b0459001ac0b4c006b05ab001ac014c006b02c1001ac0b0c006b03e5001ac00d4007f03f3001fc15fc007f00c1001fc19ec007f004b001fc0764007f06af001fc0e54007f0093001fc0634007f0095001fc0664007f03df001fc0754007f01d3001fc105c007f01b7001fc06d4007f0237001fc1644007f0257001fc0724007f05f10085400d6079600358281800d607b20035810b800d60ae200358208800d60b520035820f800d6084a00358215800d6085a00358280800d6085e00358219800d60b320035821a800d60b5600358011800d605a600358029800d607ca00358161800d60582003582cd800d6084e00358210800d60a620035827f800d60b0600358201800d60b6600358206800d60b96003581ea800d60d3e003581f0800d60a5a003581f1800d60a460035831d800d608360035820c800d6082a00358209800d6081e00358327800d60792003581e3800d6080a003582b5800d600fe0035821b800d60bce00358221800d6088e003582e1800d60a76003581fa800d60aea00358294800d60a2a0035822c800d6077e003581b9800d60cca0035813f800d606d2003582b7800d609da0035826a800d607be003582c3800d60d8200358154800d60d5e00358293800d6009600358044800d60d56003580be800d602ee05f08011c01fc004703cb0011c140c004705710011c10440047))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5b3001ac1034006b0023001ac172c006b03d5001ac1a7c006b03e1001ac14b4006b03e3001ac148c006b063b001ac106c006b0419001ac1054006b0413001ac103c006b064f001ac1014006b056b001ac16a4006b041f001ac1094006b042d001ac1404006b042f001ac10cc006b0599001ac10d4006b007f001ac085c006b0437001ac179c006b) (ReplayFast.packedGroup 1 0x6b03cb001ac140c006b0571001ac1044006b042b001ac166c006b0427001ac1084006b0531001ac13fc006b0583001ac100c006b))))
def a7 : List (Nat × Nat) := [(17,0x78030013c040), (18,0x1180308124070037010007c032008), (26,0x77038418009e04801c409c040), (86,0xee06f034019e0cd051023810804e)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x59b003bc109c00ef0421003bc16cc00ef040d003bc0fac00ef0641003bc03ec00ef0217003bc0f7c00ef03d9003bc008c00ef050f003bc187c00ef03c5003bc18cc00ef0257003bc14c400ef04ff003bc101400ef0583003bc100c00ef056b003bc18ec00ef041b003bc106400ef0415003bc104c00ef040f003bc193c00ef007f003bc1a5c00ef0399003bc19ec00ef004b003bc1b1c00ef004d003bc052400ef03c3003bc1a7c00ef03e1003bc1a4400ef03c1003bc078c00ef03f1003bc178400ef02c9003bc0f9c00ef0119003bc181c00ef0539003bc08bc00ef0527003bc0c740681004f81e58013e0a06004f82b88013e0822004f82158013e0b36004f82138013e0842004f82d98013e0a62004f827f8013e080a004f81f48013e0b1a004f82d48013e083e004f82128013e085a004f82808013e085e004f82198013e086e004f821c8013e0b06004f82018013e081a004f801a8013e079a004f82868013e0a1e004f831d8013e0836004f820c8013e082a004f82098013e081e004f83278013e0ad6004f807f8013e07d6004f83208013e07b2004f810b8013e0046004f830f8013e01f6004f81ef8013e0d2e004f81cc8013e0cf6004f8027801de009a00778025801de0292007781e2801de0c6600778205801de0b0a007781e1801de0b320077821a801de00fe0077834f801de07c200778214801de0b020077801f801de07ca00778141801de084600778375801de0d5e00778164801de07ce0077808c801de0c0e007782a3801de07ba0077800d801de00ee01258010804960a7a01258004804960ace01258203804960bfa0125801c8049609620125809a800ea0233064f008cc002c0233005f008cc008402330025008cc00640bf900fb81e5803ee0a0600fb82b8803ee082200fb8215803ee0b3600fb8213803ee084200fb8298803ee09fe00fb82c1803ee080600fb82d9803ee081a00fb8287803ee0c7600fb820d803ee083200fb820a803ee082600fb8207803ee0c9e00fb8202803ee0ad600fb834f803ee07c200fb81f4803ee0b1a00fb82d4803ee083e00fb8212803ee085a00fb8280803ee085e00fb8219803ee086e00fb821c803ee017e00fb807d804660096067a807fc10ac01ff059b007fc109c01ff0421007fc0f2c01ff0503007fc15c401ff0411007fc00d401ff03cd007fc143401ff061f007fc143c01ff03c5007fc14c401ff04ff007fc101401ff05b3007fc103401ff0583007fc100c01ff056b007fc16a401ff041f007fc109401ff042d007fc140401ff042f007fc10cc01ff0599007fc10d401ff0023007fc085c01ff069f007fc0f8401ff03d9007fc0b4c01ff05ab007fc0b0401ff02c3007fc042c01ff0061007fc02e401ff00f7007fc0fcc01ff00c1007fc1b1401ff0393007fc1a5c01ff0633007fc095c01ff02450143403de077e00f781b980da2017304fd005cc137c01730527005cc0a3c0b0d006182768018609aa006182938018605520586801ac0f2c006b0503001ac15c4006b0411001ac10ac006b059b001ac109c006b0421001ac14c4006b04ff001ac1014006b05b3001ac1034006b0583001ac100c006b056b001ac16a4006b041f001ac1094006b042d001ac1404006b042f001ac10cc006b0599001ac10d4006b0023001ac01fc006b069f001ac0f84006b0575001ac14a4006b0437001ac179c006b0443001ac1704006b0457001ac116c006b0517001ac0fa4006b058d001ac10e4006b0597001ac172c006b03d5001ac0f1c006b03c9001ac14b4006b0097001ac0f8c006b0523001ac18ec006b041d001ac106c006b0419001ac1054006b0413001ac103c006b064f001ac00d400c303eb0030c190400c30061005cc02e401ef03f3007bc184401ef00c1007bc19ec01ef0149007bc012c01ef01d9007bc19c401ef0691007bc1b6401ef013f007bc050401ef05e9007bc10c401ef03e5007bc0fc401ef0607007bc0b2401ef0321007bc098401ef0315007bc0d0c01ef0375007bc117401ef01b1007bc049401ef01d7007bc122c0b2100b9801a802e600c200b981c9802e6079600b98281802e60ae200b98208802e6085600b982cd802e6084e00b98210802e60a6200b9827f802e60b0600b98201802e60b6600b98206802e6004600b982e5802e607aa00b9834f802e607c200b98296802e607c600b98291802e60c7600b9820d802e6083200b9820a802e6082600b98207802e60c9e00b981e4802e6080a00b982b5802e60b5200b9820f802e6084a00b98216802e60a0200b98217802e6086600b982cc802e6086a00b9803f802e6042e00b982e1802e607b200b982c0802e6007e00b981f2802e60ade00b98049802e6028a00b98357802e6072a00b9804a802e604aa00b9811b8105a012703bf0049c0fa40127058d0049c0f2c012705030049c15c4012704110049c16a40127041f0049c10940127042b0049c10b4012705010049c10bc012704330049c10dc012704390049c166c012704270049c1084012705b30049c1034012703eb0049c1904012700230049c172c012703d50049c1a7c012703e10049c14b4012703e30049c148c0127063b0049c106c012704190049c1054012704130049c103c0127007f0049c15d4012705290049c179c012704430049c1704012704570049c116c0127045f0049c1464012706910049c1bb4012701e90049c0d940127035101f84018607d2006182c680186079600618281801860ae200618208801860b520061820f80186084a0061821580186085a0061828080186085e0061821980186086e0061821c801860b3600618213801860842006182d980186081a006181f5801860c82006182988018609fe006182c180186080600618011801860b96006181ea801860d3e006181f0801860a5a006181f1801860a460061831d8018608360061820c80186082a0061820980186081e0061832780186080a006182b58018600fe006182e18018607be0061805f801860d8200618356801860d52067a801fc0b3c00a5) (ReplayFast.packedGroup 3 0x358201800d60ad60035801a8013e079a004f82868013e078a004f82878013e0ae6004f830f8013e0c76004f820d8013e0832004f820a8013e0826004f82078013e0c9e004f807f8013e07d6004f83208013e01f6004f81ef8013e0d2e004f83198013e0732004f833d8013e0292004f8027801de050e007781f9801de048a0077803b8046607ca01198167804660d76011981e0804660c260119836c804660862011981f88046606420119819f804660aae011981da80466054a011981a980c6a00ef03cd003bc143400ef03e9003bc163400ef03cb003bc140c00ef0571003bc104400ef05a9003bc107c00ef0425003bc10ac00ef042d003bc140400ef042f003bc10cc00ef0437003bc10e400ef))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x358281800d60ae200358208800d60b520035820f800d6084a00358215800d6085a00358280800d6085e00358219800d60b320035821a800d600460035803f800d6042e003582cd800d6084e00358210800d60b6600358206800d60d3e003581f4800d60b1a0035821b800d6087200358298800d609fe003582c1800d6080a003582cb800d607b2) (ReplayFast.packedGroup 0 0xd60796))))
def a8 : List (Nat × Nat) := [(26,0x1dc0c004f024009c040), (31,0xf1077037819e0c9051023810804e), (48,0x1ee0e4067832c18e0a2), (73,0xb003fc1dc0e006f030017c09e0388124080020), (92,0x1f60e4067832c18e0a2), (123,0x3fc1f40f607883b81c20de)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x418051801060b2200418249801020227038f0089c0b5c022703830089c041c022700ff0089c156c0227028b0089c0a34022706190089c08a4022705130089c07dc02270113008cc07ec0bb100ff816b803fe070600ff82eb803fe09ba00ff82c3803fe099a00ff807f804660222011981538046603e20512807fc0e3c01ff0383007fc041c01ff05d9007fc18b401ff0113007fc0a7c01ff01f1007fc0c440451009781e58025e0a06009781ec8025e042e009782b88025e0822009782d48025e083e009782128025e0856009782168025e0a02009782178025e0866009782cc8025e086a009780118025e006a0097816b8025e0706009782cd8025e084e009782108025e0b66009782988025e09fe009782028025e07d2009782c68025e086e0097821c8025e0d3e009781f08025e009e0097831d8025e08360097820c8025e082a009782098025e081e0097803f8025e00ee009781f58025e0116009781f98025e0c220097807d8025e07be009781318025e07ca009780838025e0b96009781ea8025e078e009781e48025e012e00ff820e803fe081a00ff8310803fe0c8200ff82cb803fe0ce200ff836c803fe028200ff8218803fe07e200ff81d5803fe064200ff8088803fe040600ff80f8803fe056a00ff81538144a01f7040d007dc030401f70621007dc190401f7065b007dc060401f7067b007dc052401f701d9007dc050401f701d5007dc074c01f7048b007dc06dc0b21009381e58024e0a06009382b88024e0822009382158024e0b36009382138024e0842009382d98024e081a0093834f8024e07c2009380458024e07e6009380608024e009e0093831d8024e08360093820c8024e082a009382098024e081e009381ec8024e0b520093820f8024e084a009382168024e0a02009382178024e0866009382cc8024e042e009380118024e006a0093803b8024e07d6009383108024e07d2009382c68024e086e0093821c8024e0c820093821a8024e05ae0093803f8024e0a76009381fa8024e0a620093827f8024e080a009381ff8024e07f6009382c98024e07f2009382008024e013e009381608024e0586009381f28024e012600fb81e6803ee0a1a00fb81e2803ee0c3e00fb82f1803ee021600fb8050803ee0d2200fb80a4803ee0cf600fb830c803ee0cb600fb81fe803ee07be00fb82578095a0143042b0050c166c014304270050c1084014303cb0050c140c014305710050c1044014303cd0050c14340143061f0050c0f64014303c10050c078c014305e101f84024e0796009382818024e07b20093810b8024e006a009382b88024e0822009382d48024e083e009382128024e0856009382168024e0a02009382178024e0866009382cc8024e086a0093804f8024e07ca009380118024e05ae009381618024e0582009382cd8024e084e009382108024e0b66009382068024e0d3e009381f08024e0116009381f98024e0182009380278024e0c760093820d8024e08320093820a8024e0826009382078024e00ee009381f58024e0c42009381f48024e0b1a0093821b8024e0872009383208024e00fe0093821e8024e0b1e009382f38024e0886009382238024e0a76009381fa8024e0a620093827f8024e080a009381ff8024e07f6009382c98024e07f2009382008024e0aea009382948024e0a2a0093822c8024e0c22009383488024e0292009380ef8024e0cf60093830c8024e0cb6009382b38024e07fa009381ef8024e0052009382578024e055a009381558024e04c6009380208024e04ae0093821f8024e09e2009382498024e0a1201d48045c0f2c011705030045c15c4011704110045c10ac0117059b0045c013c0117063b0045c106c011704190045c1054011704130045c103c011704270045c1084011705b30045c1034011703d90045c16a40117041f0045c10940117042d0045c14040117042f0045c10cc011705990045c085c011700230045c00d4011700770045c0fac011706210045c0fa40117058d0045c10dc011704390045c1904011704350045c0b5c0117007f0045c1a7c011703e10045c14ec011703f50045c14c4011704ff0045c1014011703ff0045c0fec011705930045c0fe4011704010045c0efc011705810045c0b04011702c30045c022c012703cd0049c1434012703c50049c187c012705e30049c062c012700610049c02e40127010b0049c1bac012703610049c0524012703990049c03f4012706190049c196c012703fd0049c0f7c012704af012b4022e0796008b82818022e07b2008b810b8022e006a008b82b88022e0822008b82d48022e083e008b82128022e0856008b82168022e0a02008b82178022e0866008b82cc8022e086a008b82c08022e013e008b81f28022e0046008b816b8022e0cba008b81608022e0b36008b82138022e0842008b80278022e00ee008b834f8022e0b96008b81ea8022e0792008b82928022e0116009381c98024e0ade009381318024e04aa009381298024e047a009382548144a0117069f0045c013c011703cb0045c140c011700230045c172c011703d50045c0f24011705250045c0e6c011703bf0045c15c4011704110045c10ac0117059b0045c18ec0117041b0045c1064011704150045c104c0117040f0045c109c011704210045c16cc0117040d0045c0fac011706210045c0fa40117058d0045c16a40117041f0045c10940117042d0045c14040117042f0045c10cc011704370045c10e4011706410045c01fc011703e10045c15d4011705290045c179c011704430045c1704011704570045c116c0117045f0045c1464011705930045c14c4011704ff0045c1014011703df0045c02fc0117065b0045c19ec011701490045c022c0127011f0049c1bb4012700930050c1a440143026f0050c09dc014301890050c06640143052f0050c0da4014303bb0050c13540143043b0050c048c02390077821a801de05ae00778344801de04ca00a08027c1a7c009f03e10027c0f2c009f050f0027c0f54009f052d0027c148c07c5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x9782098025e081e0097803f8025e07b2009782cc8025e042e0097803b8025e07d6009780458025e07e6009783088025e01f6009781ef8025e04c6009782e58025e07aa009781e48025e0a4a009781e38025e0126009782068025e0182009783108025e0c820097821a8025e05ae009782f38025e0886009782238025e0a76009781fa8025e07fe009781fd8025e0b26009782ba8025e0a520097828a8025e08b2009781f28025e012e00a380a48028e008200a380bc8028e02e600a382f88028e01460113812a8044e04a60113811e8044e01fe011382898044e051a055a8051c098c014705250051c09cc014702750051c044c04ad004180ef801060292004180608010603aa004180e980106036e) (ReplayFast.packedGroup 2 0x97801a8025e0046009781e58025e0a06009782b88025e0822009782158025e0b36009782138025e0842009782d98025e0a620097827f8025e080a009781f48025e0b1a009782d48025e083e009782128025e085a009782808025e085e009782198025e086e0097821c8025e0d3e009781f08025e009e0097831d8025e08360097820c8025e082a))))
def a9 : List (Nat × Nat) := [(32,0x36385841fc09e04001fc0dc05e01b80cc04001f), (39,0x30016a040), (59,0x188849c1c007883b81c20b4048823810804e), (69,0x1fe0ee060027809c040), (73,0x1dc0de060027809c040), (75,0x3b818009e0388138090040), (80,0x1e20ee068030016008103f81c00c2040), (125,0xd8e5a62aa08781fc0e004f02000fe071030814006e02f), (127,0xf107703901be0cf065832416c0b4058029c144091047021009c048)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2170009c179c002704430009c111c002703d90009c14ec002703f50009c0fe4002704010009c15d4002705290009c1454002704590009c0954002702530009c08dc0027023d0009c08fc002703dd0009c144c002703fd0009c025400270013000ec089c003b001d0045c149c011700f10045c1a74011701750045c05ec0be1007781e5801de0a06007782b8801de082200778215801de0b3600778027801de0c760077820d801de08320077820a801de082600778207801de084e00778210801de0b6600778206801de0a620077827f801de0b0600778201801de0c9e007781f4801de0b1a007782d4801de083e00778212801de085a00778280801de085e00778219801de086e0077821c801de087a007782c7801de0b26007782f6801de080a007782e3801de00fe0077834f801de07c2007782e1801de07be0077805f801de0d820077832b801de0d52067a801ac008c006b007f001ac085c006b03cb001ac140c006b0571001ac1044006b042b001ac166c006b0427001ac1084006b05b3001ac1034006b004f001ac18ec006b041b001ac1064006b0415001ac104c006b040f001ac1a7c006b03e1001ac0f64006b053b001ac0fd4006b0531001ac13fc006b0405001ac0ffc006b03fb001ac16a4006b041f001ac1094006b042d001ac1404006b042f001ac10cc006b0437001ac179c006b0443001ac0fa4006b058d001ac10e4006b0599001ac15d4006b0529001ac1454006b0459001ac10d4006b0035003bc0b5c00ef00770045c0fac011706410045c18840117008b0049c0fcc012700c10049c024c012f00970050c0f340143050d0050c0f140143061f0050c1a84014305e30050c062c014304490050c0284014700a30061c0f7c018706970061c0a1c018702450061c095c018700c30072c0e7401cb06910072c052401cb067b0072c03fc01cb03f70072c03940223046b0088c156c022304d10088c13c4098900ff8061803fe073a00ff81e5803fe0aea00ff8294803fe0a2a00ff822c803fe0a0600ff82b8803fe082200ff8215803fe0b3600ff8213803fe084200ff82d9803fe0a6200ff827f803fe080a00ff81f4803fe0b1a00ff82d4803fe083e00ff8212803fe085a00ff8280803fe085e00ff8219803fe086e00ff821c803fe0d3e00ff81f0803fe009e00ff831d803fe083600ff820c803fe082a00ff8209803fe081e00ff8206803fe07b200ff82cc803fe042e00ff8011803fe006a00ff803b803fe07d600ff8320803fe0c4200ff8045803fe07e600ff82f3803fe088600ff804b803fe079a00ff8286803fe0d4200ff8224803fe086a00ff816b803fe0c3e00ff81e2803fe0bc600ff8050803fe014600ff81ef803fe018200ff834b803fe050e00ff8122803fe04ae00ff8229803fe089e00ff81c1803fe044600ff8113803fe094600ff81ed803fe044200ff8225803fe041200ff82a5803fe0aaa00ff80ae803fe067e00ff818c80c5a01cb050d0072c0f1401cb05130072c12ac01cb05eb0072c12dc01cb022d03054030e079600c382ba8030e0a5200c3828a8030e08b200c382818030e0ae200c382088030e085600c382cd8030e084e00c382108030e0b6600c382988030e09fe00c382028030e07d200c382c68030e0b5200c3820f8030e084a00c382168030e0a0200c382178030e086600c3821b8030e087200c3834f8030e07c200c380278030e0c7600c3820d8030e083200c3820a8030e082600c382078030e081a00c381ec8030e0b3200c3810b8030e004600c3801a8030e00ee00c381f58030e0c8200c383108030e011600c381f98030e0bce00c382218030e012e00c381e68030e0a1a00c383508030e089200c3821a8030e05ae00c3830f8030e078a00c382f18030e014200c380518030e07be00c380608030e0d2e00c381438030e048a00c3812b8030e031600c380498030e070600c381f28030e022e00c3807f8030e074200c380c28030e022200c382ad8030e044200c381018030e052600c3819280ada0147040d0051c03040147065b0051c060c0147067b0051c07640d4d009780458025e07e6009781e58025e07b2009782158025e0b36009782138025e0842009782818025e0ae2009782088025e0b520097820f8025e084a009782168025e0a02009782178025e0866009782cc8025e009e0097810b8025e00460097801a8025e00ee009781f58025e00fe0097831d8025e08360097820c8025e082a009782098025e081e0097834f8025e07c2009781f48025e0b1a0097821b8025e0872009782988025e09fe009782028025e0b66009782e58025e0c22009781ea8025e0792009782928025e01f6009781ef8025e04c60097804b8028e04a600a381398095a012f03cb004bc15d4012f0529004bc1454012f0459004bc140c012f0571004bc1044012f05a9004bc107c012f0425004bc10ac012f042d004bc1404012f042f004bc10cc012f0437004bc179c012f0443004bc111c012f008b004bc0fcc012f03e9004bc1634012f0439004bc1a7c012f03e1004bc166c012f0427004bc1084012f05b3004bc1034012f03d9004bc1664012f004f004bc085c012f0023004bc00d4012f0077004bc0fac012f0641004bc18ec012f041b004bc1064012f0415004bc104c012f040f004bc1884012f0611004bc172c012f03d5004bc0f1c012f007f004bc025c014706910051c0104014701790051c05cc014705f10051c1594014704490051c1114014701870051c05340147039d0051c14c4014704ff0051c1014014700fb0051c0f7c014700930051c10d4014702d70051c028c0187055b0061c0e6c018704d10061c12a4018704f102624028e07d200a382c68028e079600a382818028e0ae200a382088028e0b5200a3820f8028e084a00a382158028e085a00a382808028e085e00a382198028e086e00a3821c8028e087a00a382c78028e07b200a381cf8028e09ba00a3821f8028e014600c381538030e054a00c382898030e044e05268051c0f9c014701310051c030c01c9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x350009c01dc002705710009c10440027042b0009c166c0027063b0009c106c002704190009c1054002704130009c103c002704270009c1084002705b30009c1034002705310009c13fc002705830009c100c0027064f0009c0fa40027058d0009c16a40027041f0009c10940027042d0009c14040027042f0009c10cc002704370009c10e40027043d0009c163c002705930009c17b4002704050009c171c002703a30009c01fc002703e10009c179c002704430009c111c002705750009c14a4002705150009c1164002703bf0009c15bc00270013000ec0e54003b0261000ec0f6c003b05e9000ec0514003b004b000ec0194003b00f1000ec19ec003b002d000ec026c003b0099000ec010c003b001d0045c1b6c011706e50045c1a74011701750045c05ec0be1001d81d180076032a001d80c48007600c6001d807580076000a001d82388159a0027069f0009c013c002703cb0009c140c002700230009c172c002703d50009c0f24002705250009c00d4002700770009c0e4c002705710009c10440027042b0009c166c0027063b0009c106c002704190009c1054002704130009c103c002704270009c1084002705b30009c1034002705310009c13fc002705830009c100c0027064f0009c0fa40027058d0009c16a40027041f0009c10940027042d0009c14040027042f0009c10cc002704370009c10e40027043d0009c163c002705930009c17b4002704050009c171c002703a30009c01fc0027) (ReplayFast.packedGroup 1 0x27069f0009c013c002703cb0009c140c002700230009c172c002703d50009c0f24002705250009c0f1c0027))))
def a10 : List (Nat × Nat) := [(9,0x3fc1dc0c004f02400e2040), (26,0xee060027809c040), (59,0x1800ae04f024009e040)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x382098000e081e000382c18000e0806000383278000e087a000382c78000e0b26000382f68000e0cf6000380798000e0206000382a98000e08ca000381418000e0846000381e28000e0c66000382b78000e07920003829f8000e07a6000383478000e0dce000380008000e07d6000381e88000e0096000383638000e0166000380a48000e0786000381c98000e07460003828c8000e05460003816d8000e0682000381f38000e003a000380218000e04ae000380018011e06be004780238019600ca007981ed801e6044200798006801e60aaa00798191801e6063e00798127801e6004200798113801e608c200798228801e6002a00798289801e60396007980e6801e6093e007980fb801e6071200b08032c08ac00cb05390032c149c00cb031d0032c118400cb05770032c04cc00cb05f30032c0e9c0285004781cf8011e09ba0047827b81322000700350001c01dc000703930001c085c000703cb0001c140c000703d90001c008c0007004f0001c10ac0007059b0001c109c000704210001c15c4000704110001c004c000703cd0001c14340007061f0001c0f14000706330001c01fc000705b30001c1034000705310001c13fc000704050001c171c000703e90001c1634000705a90001c107c000704250001c10b4000705010001c10bc000704330001c10dc000704390001c10f40007058f0001c164c000705ed0001c18ec0007041b0001c1064000704150001c104c0007040f0001c160c000704030001c193c000703c30001c15d4000705290001c1454000704590001c179c000704430001c1a84000704490001c1134000704550001c1a5c000703990001c19ec0007004b0001c03cc000706c70001c1704000704570001c116c0007045f0001c118c0007051b0001c114c0007044f0001c040c000705530001c1194000702830001c15bc000703c90001c14fc000703d30001c1a3c000706e70001c0a8c000703410001c0b6c000703e70001c010c000702570001c0524000704290001c108c000700010001c0fac0007001d0001c0f44000700b30001c0e8c000705190001c011c000700030032c0f6c00cb02210032c003400cb05550032c0c8c00cb031f0032c093c00cb00210032c089c00cb04610032c114400cb00150032c144c00cb01cb0032c073400cb049f0032c07dc00cb038900584000e006a0003803b8000e07260003810b8000e0796000382818000e07b2000380118000e009e000382158000e0b36000382138000e0842000382b88000e0822000380098000e079a000382868000e0c3e000381e28000e0c660003803f8000e0b66000382068000e0a620003827f8000e080a000382e38000e07d2000382c68000e0b520003820f8000e084a000382168000e0a02000382178000e08660003821b8000e08720003821e8000e0b1e000382c98000e0bda0003831d8000e08360003820c8000e082a000382098000e081e000382c18000e0806000383278000e0786000382ba8000e0a520003828a8000e08b2000382f38000e0886000383508000e0892000382268000e08aa0003834b8000e07320003833d8000e0096000380798000e0d8e000382e08000e08ae0003822d8000e08be000382318000e0a36000382298000e089e000380818000e0aa6000382328000e0506000382b78000e07920003829f8000e07a6000383478000e0dce000381518000e06820003816d8000e07ce000380218000e04ae000382148000e0846000380008000e0a56000382058000e0b0a0003834f8000e07c20003829d8000e07ea000381ff8000e07f6000382a38000e045a000381158000e0a72000381118000e07ba000382938000e07ee0003803c8000e063a0003827a8000e0052000380108000e0aee000381b48000e0006006581a38019606960065820380196096602128023c0e7c008f04f70023c1324008f05270023c137c008f04ef01b44010e0796004382818010e0ae2004382088010e0856004382cd8010e084e004382108010e0a620043827f8010e0b06004382018010e0746004382028010e0722004381248010e09f2004381ee8010e0486004382288010e00f2004381be8010e01b2004380108010e0ace00438233803ba003b0141000ec04fc003b0135000ec04c4003b05fd000ec049c0b21000181e5800060a06000182b880006082200018215800060b3600018213800060842000182d980006081a000182988000609fe00018202800060b8e00018027800060c760001820d8000608320001820a80006082600018207800060b0600018201800060c9e0001803f8000607d2000182c6800060b520001820f80006084a00018216800060a02000182178000608660001821b8000608720001821e800060b1e000182c9800060bda0001833d800060096000183638000600920001802380006078600018011800060d3e000181f0800060b86000181718000605ba000181f28000607ce0001837480006082e000182a38000607b6000180068000600ba0001801080006002a000182b38000606f20001801480006019200008009c00d4002700770009c0f2c002705030009c15c4002704110009c10ac0027059b0009c013c0027063b0009c106c002704190009c1054002704130009c103c002704270009c1084002705b30009c1034002705310009c13fc002705830009c100c0027064f0009c0fa40027058d0009c16a40027041f0009c10940027042d0009c14040027042f0009c10cc002704370009c10e40027043d0009c163c002705930009c17b4002704050009c171c002703a30009c008c0027007f0009c1a7c002703e10009c179c002704430009c111c002705a30009c165c002705750009c14a4002705150009c116400270013000ec0fcc003b00c1000ec05fc003b067b000ec012c003b00f3000ec0764003b05e9000ec1a74003b0103000ec19a4003b060d000ec181c003b0449000ec0f94003b0431000ec0984003b0659000ec0c54003b02db000ec1b5c003b0441000ec1b540685) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x4010000c160c000304290000c1454000304590000c114c000304030000c193c000300770000c004c000303cd0000c1434000303c30000c0f140003061f0000c1a84000306970000c18cc000304490000c0e640003044d0000c113c0003067b0000c1154000301490000c03540003004b0000c0134000300a70000c02cc000300f30000c1b1c000301030000c154c000304650000c15bc000302830000c0f24000304230000c14fc000303d30000c0f440003068f0000c1b9c000300010001c0fac000700030006c0f94001b02ed0006c1a44001b02bb0006c0d04001b06ef0006c0f6c001b02210006c1804001b000d0008c01740023005f0008c0084002306f10008c00940023037f0008c17f4002302510008c00440087023901fe4000e006a000380098000e079a000382868000e0796000382818000e07b20003810b8000e0046000380278000e0856000382cd8000e084e000382108000e0ae2000382088000e0c3e0003803b8000e0d2e000381cc8000e0b520003820f8000e0852000382ba8000e0a52000382128000e085a000382808000e085e000382198000e086e000382f38000e0886000382e08000e08ae0003822d8000e08be000382318000e0a360003828a8000e08b2000382298000e0d42000382248000e089e000382268000e08aa000382988000e09fe000382028000e07d2000382c68000e0872000382d98000e081a0003803f8000e0b8e0003831d8000e08360003820c8000e082a) (ReplayFast.packedGroup 3 0x303e90000c1634000303cb0000c140c000305710000c1044000305a90000c107c000304250000c10ac0003042d0000c14040003042f0000c10cc000304370000c10e40003043d0000c163c000305930000c166c000304270000c1084000305b30000c1034000300350000c17b4000305310000c13fc000304050000c171c000303a30000c008c0003007f0000c085c0003004f0000c18ec0003041b0000c1064000304150000c104c0003040f0000c1a7c000303e10000c15d4000305290000c179c000304430000c1704000304570000c116c0003045f0000c118c0003051b0000c145c000303d90000c14ec000303f50000c0fe40003))))
def a11 : List (Nat × Nat) := [(0,0xee0600278120040), (14,0xd8e5a60b0038010006102f014009a020)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5a90009c107c002704250009c10ac0027042d0009c14040027042f0009c10cc002704370009c10e40027043d0009c163c002705930009c166c002704270009c1084002705b30009c1034002700350009c17b4002700230009c01fc0027004f0009c18ec0027041b0009c1064002704150009c104c0027040f0009c1a7c002703e10009c172c002703d50009c0f1c002700210009c0fcc0027017f0009c004c005702e90015c0b9c005703eb0015c1844005703e50015c18840057004103484004e00fe0013801a8004e0796001382818004e0ae2001382088004e0856001382cd8004e084e001382108004e0b66001382068004e0a620013827f8004e080a001382e38004e0002001380108004e0d3e001381f08004e07e6001380608004e004a001380bf8004e009e001380118004e0b96001381ea8004e0792001382928004e0006001381318004e0726001381c18004e07d2001382c68004e0b520013820f8004e084a001382168004e0a02001382178004e08660013821b8004e08720013821e8004e0b1e001382c98004e0bda001381d18004e042e001381ec8004e0026002b8139800ae04ae002b81c7800ae040a002b8083800ae0a6e002b81bd800ae0946002b81f2800ae0c06002b8289800ae015603e68012c0fcc004b017f0012c0e8c004b004f0012c0fa4004b058d0012c0f2c004b05030012c15c4004b04110012c16a4004b041f0012c1094004b042b0012c10b4004b05010012c10bc004b04330012c10dc004b04390012c0f64004b038d0012c1584004b03eb0012c1844004b06290012c189c0b210021834f80086009e002181e5800860a0600218011800860b96002181ea80086079200218292800860002002180018008604c6002181c98008607d2002182c6800860ae200218208800860b520021820f80086084a0021821580086085a0021828080086085e0021821980086086e0021821c80086087a002182c7800860b26002182cd80086084e00218210800860b660021820680086006a002182f6800860a620021827f80086080a002182e38008607460021803f80086042e002181f08008607b20021829d8008607ea002181fc800860802002181df800860ade0021812a80086047a0021813c8008607fa00218009800860672002181748008605ce002181708008606ca002181b38008607d6002181f28008607ce002181dd8008609a60021806d8008608760021809180086018a0021801580086023a00218090803ba002703cb0009c140c002705710009c1044002705a90009c107c002704250009c10ac0027042d0009c14040027042f0009c10cc002704370009c179c002705a30009c166c0027004f0009c18ec0027041b0009c1064002704150009c104c0027040f0009c109c002704210009c16cc0027040d0009c085c002700230009c0004002700030009c098c002703930009c094c002703d90009c1a7c002705cb0009c0f54002703c90009c1494002702550009c08f4002705130009c128c0027000d0009c08fc002702270009c149c002704a90009c14ec002703f50009c0fe4002705310009c13fc002704050009c1004002703fd0009c08dc002703830009c0fa40027058d0009c10e40027043d0009c163c002705930009c00d4002705ed0009c171c0027007f0009c1684002703e10009c110c002704470009c15d4002705290009c1454002704590009c0814002702090009c15840027037f0009c12f4002703eb0009c1024002702010009c00cc002700110009c0f94002700130010c19ec0043002d028f4004e0746001380a48004e01e6001383488004e0312069c8008c0e74002305570008c0a240535000d81c180036071a000d831080036040a000d817481102000700010001c0fa40007058d0001c0f2c000705030001c15c4000704110001c16a40007041f0001c10940007042b0001c10b4000705010001c10bc000704330001c10dc000704390001c10f40007058f0001c164c0007059b0001c109c000704210001c16cc0007040d0001c00d4000705ed0001c14c4000704ff0001c1014000705c70001c0e8c000700230001c01fc0007004f0001c1a7c000703e10001c165c000703d90001c0f7c000700bf0001c195c000700030006c1434001b03d50006c0f34001b03c70006c1adc001b06b10006c0fcc001b03af0006c0ba4001b05610006c0034002303950008c0cec002306b30008c19a40023060d0008c03ac002303e50008c10c4002306b90008c19dc002301e50008c0784002303ef0008c0fc4002302f70008c0c04060d000d80008003607b2000d802780036006a000d80118003600fe000d81e5800360a06000d82b8800360822000d8215800360b36000d8213800360842000d82d980036081a000d82988003609fe000d8202800360b8e000d81ef800360006000d828680036079a000d8358800360ac2000d81748003607aa000d81e3800360cae000d81c18003607d2000d82c6800360b52000d820f80036084a000d8216800360a02000d8217800360866000d821b800360872000d821e800360b1e000d82c9800360bda000d810b800360d3e000d81f0800360d26000d80838003607ba000d81f2800360122000d8359819a2000700350001c195c0007069f0001c0f84000703cb0001c140c000705710001c10440007042b0001c166c000704270001c1084000705b30001c1034000700bf0001c0004000703e90001c1634000705a90001c107c000704250001c10b4000705010001c10bc000704330001c10dc000704390001c10f40007058f0001c164c000705ed0001c14c4000704ff0001c1014000705c70001c0e8c000700230001c01fc000702170001c013c0007063b0001c106c000704190001c1054000704130001c103c000705e70001c168c000704430001c0f64000705750001c14a4000705150001c1164000703c50001c187c000706a10001c178c000704490001c1934000700f30001c19ec000700fd0001c18840007018b0001c0ba40881) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x21821280086085600218216800860a02002182178008608660021821b800860bce00218221800860026002181e6800860a1a00218350800860892002182268008608aa0021822980086089e002181ec80086042e0021801180086009e002182cd80086084e00218210800860c3e00218001800860d2e002181cc80086078a002180008008604c6002181f4800860b1a0021821c80086087a002182c7800860b26002182d980086081a0021801a800860bda002182988008609fe00218202800860b8e0021803f800860316002181c6800860ac20021807e80086029200218079800860dd600218081800860aa603f28009c0004002703e90009c1634002703cb0009c140c002705710009c10440027) (ReplayFast.packedGroup 2 0x7c1884001f043d0007c163c001f05930007c17b4001f03a30007c0ff4001f00390007c036c001f000f000bc03bc002f00170015c0314005705fd0015c16440057012b0015c04c40285002181e5800860aea00218294800860a2a0021822c800860a06002182b8800860822002182d480086083e))))
def a12 : List (Nat × Nat) := [(1,0xee06002b813c040), (6,0x5a613003c4160091047022004201f), (7,0x6c72d308282c014e0850380114061028013c09a04901d80a803e00e), (8,0xf107503941a00cd0648318144088), (9,0xee06002780e2040), (16,0xee068030013c040), (18,0x1fc0c005082440e2050027810007c00e)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x30006c0e0c001b000f0006c0e8c001b05c70006c17b4001b00130006c1504001b02630006c0ca4001b061f0006c1a74001b03f30006c1434001b00f90006c03cc001b01210006c0304001b03cd0006c19ec001b00fd0006c0cd4001b03330006c1884001b000d000bc14dc002f0683000bc041c002f0441000bc0dec002f037f000bc180c002f03dd000bc0f94002f06cd000bc0f9c002f0171000bc1ad4002f00e1000bc144c002f03f7000bc0364002f00ab000bc01640be1001381f48004e0b1a001381e58004e0a06001382b88004e0822001382d48004e083e001382128004e0856001382168004e0a02001382178004e08660013821b8004e08720013821e8004e0b1e001382c98004e0b36001382138004e0842001382d98004e081a001380078004e0bda001382988004e09fe001382028004e0b8e001381d18004e0006001381c18004e0002001381dc8004e00460013803f8004e042e001380278004e0c760013820d8004e08320013820a8004e0826001382078004e0d3e001381f08004e0bce001382218004e07b2001382ba8004e0a520013828a8004e08b2001381ef8004e017e001380098005e0b9a001780108005e002e0025833d8009601e600258081800960cd200258306800960892002581f2800960abe0025835080096020e0025828680096004a03cc8010c0cdc004305e30010c0f34004303c502864005e0046001780018005e0796001782818005e0ae2001782088005e0b520017820f8005e084a001782158005e085a001782808005e085e001782198005e086e001782f38005e0b46001782cd8005e009e0017831d8005e08360017820c8005e082a001782098005e081e001782138005e0842001782d98005e081a001783108005e0882001781748005e071a001780008005e001e001781d18005e0772001780098005e0b9a001781ef8005e07d2001782c68005e08720017821e8005e0b1e001782c98005e0bda001782988005e09fe001782028005e0b8e001781c18005e00fe0017810b8005e0d3e001781f08005e07b2001780c58005e020e001783498005e078a001781f28005e07ba001782868005e07aa001783348005e079a001781e38005e012206b28009c0f2c002705030009c15c4002704110009c10ac0027059b0009c109c002704210009c16cc0027040d0009c14c4002704ff0009c10140027000f0009c171c002703a30009c000c002700010009c008c002705450009c1adc0027061f0009c0f340a19000f80018003e0002000f80118003e00fe000f810b8003e0796000f82818003e0ae2000f82088003e0856000f82cd8003e009e000f831d8003e0836000f820c8003e082a000f82098003e081e000f834f8003e07c2000f81f48003e0b1a000f82d48003e083e000f82128003e085a000f82808003e085e000f82198003e086e000f821c8003e084e000f82108003e0a62000f827f8003e080a000f82cc8003e0b66000f81ec8003e086a000f81958003e0a86000f83648003e07be000f830f8003e07e6000f82868003e079a000f83438003e0c22000f807d80faa000700010001c0ee4000700230001c01fc000703cb0001c140c000705710001c10440007042b0001c166c000704270001c1084000705b30001c10340007004f0001c18ec0007041b0001c1064000704150001c104c0007040f0001c1a7c000703e10001c0fa40007058d0001c16a40007041f0001c10940007042d0001c14040007042f0001c10cc000704370001c10e40007043d0001c163c000705e70001c110c000704470001c164c000705310001c13fc000705830001c1014000705990001c15d4000705290001c1454000704590001c100c0007056b0001c193c000700030007c10d4001f05ed0007c01dc001f05410007c0ca4001f069d0007c0fcc001f00f30007c03040cf5000381e58000e0a06000382b88000e0822000382158000e0b36000380278000e0c760003820d8000e08320003820a8000e0826000382078000e084e000382108000e0b66000382068000e0a620003827f8000e0b06000382018000e0c9e000382028000e0ad6000380008000e0772000380118000e00fe0003834f8000e07c2000381f48000e0b1a000382d48000e083e000382128000e085a000382808000e085e000382198000e086e0003821c8000e0b86000381958000e0d92000381ef8000e07e60003805f8000e0d82000382bf8000e0d52067a8000c008c0003007f0000c085c000303cb0000c140c000305710000c10440003042b0000c166c000304270000c1084000305b30000c10340003004f0000c18ec0003041b0000c1064000304150000c104c0003040f0000c1a7c000303e10000c15d4000305290000c16a40003041f0000c10940003042d0000c14040003042f0000c10cc000304370000c179c000304430000c1704000304570000c116c0003045f0000c118c0003051b0000c0fa40003058d0000c10e40003043d0000c163c000305930000c0f640003053b0000c0fd4000303f90000c14c4000304ff0000c1014000304010000c10a4000305150000c1164000304530000c00d4000303a30000c171c000305ed0000c0004000700030007c0e4c001f02630007c004c001f03cd0007c1434001f061f0007c1a84001f06970007c1124001f03990007c1134001f044f0007c1154001f00210007c0ba4001f02e70007c0b84001f03eb0007c0f94001f03e70007c1884001f067b0007c0524001f00490007c03cc001f011f0007c040c001f05530007c1194001f02830007c108c001f000f000bc095c002f00170014c0df4005305670014c00a4005700c90015c03bc005700d90015c035c005705650015c10fc005705910015c1254005704cb0015c048c0239001781d18005e0a26001781fe8005e044e0017806d8005e089600178063803ba001f043d0007c163c001f05930007c17b4001f05c70007c0e8c001f03910007c003c002f037d000bc0904002f0567000bc1144002f00c9000bc036401dd) (ReplayFast.packedGroup 3 0x382d68000e07ca0003810e8000e07ce000381cc8000e021e000380d481a92000303cb0000c140c000305710000c10440003042b0000c166c0003004f0000c18ec0003041b0000c1064000304150000c104c0003040f0000c1a7c000303e10000c0fa40003058d0000c16a40003041f0000c10940003042d0000c14040003042f0000c10cc000304370000c10e40003043d0000c163c000305e70000c110c000304470000c0f640003053b0000c0fd4000304270000c1084000305310000c13fc000304050000c0ffc000303fb0000c164c000305a30000c0fe4000304010000c16cc000305750000c14a4000305150000c11640003040d0000c085c0003007f0000c008c000300010001c0ee40007))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x382818000e0ae2000382088000e0b520003820f8000e084a000382158000e085a000382808000e085e000382198000e086e000382f38000e0b46000382208000e0002000382cc8000e086a000382d38000e07b2000382dd8000e07da000381c58000e0aea000382948000e0886000382e08000e08ae0003822d8000e00a60003832e8000e015a) (ReplayFast.packedGroup 0 0xe0796))))
def a13 : List (Nat × Nat) := [(0,0x30013c040), (1,0xff07803b81a00c005702800c0050027010006000e)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x58000800160816000582c2800160d3e000581f0800160b820005822b8001608b60005822f800160a320005828b8001607b20005829d8001607ea000581ff8001607f6000581e08001606e2000581b680016020a0005822e8001608c2000581e98001607ae0005800b80016078e000580e1800160352000580d380016035e000583528001600b60005804e8001601320005804180016003e0005820b800160a8e000581ed8001604d6000580b08001600c6000580df8001606f60005823a80016000a002181d380086080e002181fb80086041e0212800fc176c003f05bd000fc01a4003f0565000fc159c003f03b1000fc055c003f00cd00a84005e0342001780cf8005e02d2001780ab81592002703090009c167c002702f102c34000e0796000382ba8000e0a520003828a8000e08b2000381f68000e07be000382818000e0ae2000382088000e0b520003820f8000e084a000382158000e085a000382808000e085e000382198000e086e000382f38000e0886000381e78000e0a1a000383508000e0892000382ed8000e0b36000382138000e0842000382e18000e0a620003827f8000e0b06000382018000e0d82000382028000e0ada000380008000e009e0003831d8000e08360003820c8000e082a000382098000e081e0003834f8000e07c2000382d18000e0b32000382cb8000e0b2a000381ec8000e086a000382dd8000e0cd6000380018004e07e6001383188004e0d4a001380748004e0112001380d48004e0d8e001381c68004e0d1a001382208004e0026001781668005e058e001781f28005e07ce0017800a8005e082e001782a38005e07b6001780288005e02c6001780058005e0c8e001782ee8005e08ee05fc800ac05c4002b001b000ac068c002b001f000ac0564002b0007000ac033c002b0565000ac159c002b00dd00714004e0002001381e58004e0a06001382b88004e0822001382d48004e083e001382128004e0856001382168004e0a02001382178004e0866001382cc8004e086a001382d38004e07b2001382dd8004e0aea001382948004e0a2a0013822c8004e086e001382f38004e0886001381e78004e0a1a001383508004e0892001382268004e08aa001382298004e089e001381f68004e009e001380298004e015a0013833e8004e07ca001382a880f9a000700010001c0f2c000705030001c15c4000704110001c16a40007041f0001c10940007042b0001c10b4000705010001c10bc000704330001c1664000704350001c169c000703d90001c1654000705970001c10dc000705e70001c168c000705bb0001c0fb40007059b0001c109c000704210001c14c4000704ff0001c160c000704030001c19ac000703cf0001c14340007061f0001c170c000703df0001c1b04000704050001c15b40007038b0001c013c000705750001c14a4000704430001c1704000704570001c116c000700030009c1b1c002700890009c0694002706a50009c0e640027000d0009c004c002b0441000ac15a4002b02cd000ac0b1c002b05a5000ac0f94002b010f01f34004e0d3e001381f08004e07be001381e58004e0a06001382b88004e0822001382158004e0b36001382138004e0842001382988004e09fe001382028004e0ada001383528004e017a001381f18004e0732001380008004e0b4e001381ec8004e0b520013820f8004e084a001382168004e0a02001382ca8004e085e001382cb8004e08660013821b8004e0bce001382d18004e0b76001381f68004e0cd6001382ba8004e0a520013828a8004e08b2001382218004e079e001382868004e0d42001382248004e0bb6001381e18004e0b86001383608004e001e001383218004e0cbe001383038004e0a8e04168007c0efc001f03c10007c07a4001f03650007c0d4407e1000d81df800360582000d81618003600c2000d805c80d82000700010001c0f2c000705030001c15c4000704110001c16a40007041f0001c10940007042b0001c10b4000705010001c10bc000704330001c1664000704350001c169c000703d90001c1654000705970001c10dc000705e70001c168c000705bb0001c0fb40007059b0001c109c000704210001c14c4000704ff0001c160c000704030001c19ac000703cf0001c1434000705c30001c0f7c000706c10001c10140007056d0001c0e2c0007004f0001c18ec0007041b0001c1064000704150001c104c0007040f0001c1a7c000703e10001c0e340007068d0001c1104000700030006c0b34001b02c70006c0f94001b03e70006c0034001f06a50007c0e64001f00bd0007c0874001f021b0007c186c001f03e30007c0854001f05870007c08440af1000d81e5800360a06000d82b8800360822000d82d480036083e000d8212800360856000d8216800360a02000d8217800360866000d821b800360bce000d82d1800360b36000d8027800360c76000d820d800360832000d820a800360826000d820780036084e000d8210800360a62000d827f800360b06000d8201800360d1a000d822080036071a000d81ec800360b2a000d82cb800360002000d82dd8003607da000d833580036079e000d8286800360b86000d836080036080a000d82b6800360716000d834f8003607c2000d82ba800360a52000d8221800360b82000d822b8003608b6000d8214800360112000d804680036011e000d80d480036021e000d82d280036050a000d821180036001a000f82b38003e00aa000f80038003e003e000f823d8003e0036000f82fe8003e082e000f823b8003e0a8e000f81ed8003e02c600628006c0f3c001b050d0006c0fb4001b042b0006c166c001b04270006c1084001b03cb0006c140c001b05710006c1044001b05c30006c14c4001b04ff0006c160c001b04030006c1b04001b04050006c15b4001b004f0006c18ec001b041b0006c1064001b04150006c104c001b040f0006c0054001b00710006c007c001b000b0006c11d4001b06070006c17f4001b05470006c11f4001b03dd0006c05c400f5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x23820f8008e084a002382158008e085a002382808008e085e002382198008e086e002382f38008e0886002381e78008e0a1a002383508008e0892002382ed8008e0b36002382138008e0842002382988008e09fe002382c18008e0806002382028008e0ada002380278008e0c760023820d8008e08320023820a8008e0826002382078008e0d3e002381f08008e0b820023822b8008e08b60023822f8008e0a32002382d18008e0b86002381ec8008e071a002383468008e0882002380028008e0616002381848008e0026002382e48008e0b62002381f28008e07ce002382308008e02de002380108008e0d4a002381cc8008e017a002381b18008e06ca002381f18008e0a66002381ac8161a004305830010c100c004301090010c0f3c0043050d0010c1b04004304050010c15b4004300e90010c0224004301a90010c1794004301a30010c105c004301630010c151c0c0d000581e5800160a06000582b8800160822000582d480016083e0005821280016085600058216800160a02000582178001608660005821b800160bce000582d1800160b3600058027800160c760005820d8001608320005820a80016082600058207800160d1a0005822080016071a000581f6800160212000582ba800160a520005828a8001608b2000581ef800160886000581e7800160a1a00058350800160892000582ed80016084e00058210800160c3e000582e1800160d82000582988001609fe00058202800160ada) (ReplayFast.packedGroup 1 0x8e0002002382dc8008e077e002380018008e0796002382ba8008e0a520023828a8008e08b2002381f68008e07be002382818008e0ae2002382088008e0b52))))
def a14 : List (Nat × Nat) := [(1,0x3c01dc0c0057024009c040), (2,0x10107f83c01800ae0278100042011), (6,0x1fe0ee07203781a00cf05f028811c04e), (7,0x1fe0ee06f030017c0bb04081c40c2040), (9,0x10007083781a00c905a0280108060), (10,0xe847192aa05c02981100780330120071037014009a04901800b402200e), (11,0x1d08e3217007802000fa07903881b80a0030), (15,0x1d08e325540b304b80f2076038813c06002f01680ac04c00e), (16,0x1888b4c56811604bc1e00cc04801c40dc06c027813409202f), (17,0xff07803b81a00c00570240080021)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2382318008e0a36002382cd8008e084e002382108008e0a620023827f8008e0b06002382018008e080a002381ef8008e0ada002380018008e07da002380848008e0052002382328008e0b720023828a8008e08b2002381e78008e0a1a002383508008e0892002382ed8008e0c3e002382e18008e0d820023834f8008e07c20023828c8008e0a2e002380118009607320025805e8009607c60025831e8009600660025823080096000a00258012800b6034a06c68011c0f640047004f0011c0004004705690011c0ebc004703cb0011c15d4004705290011c140c004705710011c1044004705a90011c107c004704250011c10ac0047042d0011c14040047042f0011c10cc004704370011c179c004704430011c1704004704570011c116c0047045f0011c118c0047051b0011c166c004704270011c1084004705310011c13fc004705830011c100c004704050011c0f7c0047056d0011c000c004703ed0011c0424004700290011c1194004700230016c16e4005b03a30016c1454005b04590016c0f3c005b050d0016c1a84005b04490016c1134005b04550016c176c005b061f0016c170c005b06c10016c18ec005b041b0016c1064005b04150016c104c005b040f0016c102c005b05850016c1a7c005b03e10016c145c005b03e90016c1634005b04390016c164c005b06a50016c1b2c005b00890016c02a4005b00f50016c054c005b01a90016c1b1c005b00050016c00cc005b05250016c0f24005b053f0016c0f4c005b03d10016c00b4008303e50020c0bac008302b90020c0c34008300350020c11740083015f0020c067c008301a30020c06f4008301bb0020c00e4008305650020c05b4008304170020c151c008303db0020c01440bb9003981d8800e6018e0039802b80542006b03a3001ac0d2c006b02fb001ac0bcc006b0369001ac101c006b0587001ac10ec006b0477001ac11cc006b0355001ac1214006b00c5001ac0294006b0451001ac03b4006b0055001ac037c0acd002d81e5800b60a06002d8000800b60856002d82cd800b6084e002d8210800b60ae2002d8208800b6079e002d8286800b60c3e002d8298800b609fe002d8202800b607be002d82b6800b607da002d8084800b60052002d82ba800b60a52002d82d4800b6083e002d8212800b6085a002d8280800b6085e002d8219800b6086e002d82f3800b60886002d82e0800b608ae002d822d800b608be002d8231800b60a36002d8232800b6000a002d8019800b607b2002d8027800b60ad2002d81d7800b60b72002d816c800b60542002d81f3800b6005a030c8019c16e4006702850019c0d8c006703650019c0d64006703570019c161c006703490293400b60796002d82ba800b60a52002d8281800b60ae2002d8208800b60b52002d820f800b6084a002d8215800b6085a002d8280800b6085e002d8219800b6086e002d82f3800b60886002d82e0800b608ae002d822d800b608be002d8231800b60a36002d82cd800b6084e002d8210800b60a62002d827f800b6080a002d81ef800b60ada002d81f6800b60212002d8014800b608ca002d8002800b60d4a002d807a800b6016a002d828a800b608b2002d81e7800b60a1a002d8350800b60892002d82ed800b60746002d8365800b60002002d82dc800b608a6002d8227800b6009e002d831d800b60836002d820c800b6082a002d8209800b6081e002d82d0800b60d3e002d81f4800b60b1a002d821c800b6087a002d82c7800b60852002d8292800b60846002d81e4800b60a7e002d81e9800b60056002d81f8800b60606002d81ad800b605fe002d8204800b606d2002d82c3800b6087e002d823e800b608f2002d81a4800b6091a002d8247800b60162002d8225800b601da002d8038800b6019a05668015c0f2c0057069f0015c013c005705030015c1494005703c90015c14fc005703d10015c15c4005704110015c16a40057041f0015c10ac0057059b0015c10a4005704230015c109c005704210015c14c4005704ff0015c1014005703df0015c15b4005706a50015c06a40057008f0015c0fb4005701090015c15d4005705290015c1454005704590015c10940057042d0015c14040057042f0015c10cc005704370015c179c005704430015c0f3c0057050d0015c1a84005704490015c176c005705c30015c1b04005703e10015c05bc005701a10015c068c005701cb0015c07340057002b0016c151c005b03db0016c0144005b015b0016c1594005b03b50016c01cc0bbd002b8215800ae0b36002b8213800ae0842002b81e5800ae0a06002b82b8800ae0822002b82e1800ae0d82002b81ee800ae0036002b8033801ea005303a30014c0f2c005305750014c14a4005305150014c1164005303ed0014c0f7c005305030014c15c4005304110014c16a40053041f0014c10940053042b0014c10b4005305010014c10bc005304330014c10dc005305e70014c110c005303cf0014c1434005306a10014c1124005305db0014c1a7c005303e90014c1634005304390014c18c4005305c503654008e07da002381e58008e0a06002382b88008e0822002382158008e0b36002382138008e0842002382988008e09fe002382c18008e0806002380018008e0212002381d18008e0aea002382948008e0a2a0023822c8008e07be002382d48008e083e002382128008e085a002382808008e085e002382198008e086e002382f38008e0886002381e78008e0a1a002383508008e0892002382ed8008e0b86002383608008e080a002382b68008e0002002380278008e0d3e002381f08008e0b820023822b8008e08b60023822f8008e0a320023828b8008e0b46002381f48008e0b1a0023821c8008e07b2002381df8008e0b7200238011800a60d8e00298044800a601e2002980d2800a60d4a00298326800a607320029805e800a60b6a002981f1800a608820029831e800a60ad200298230800a6004a002981b1800a606ca00298299800a606b205868012c0f04004b03710012c005c08b9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x6c10001c10140007056d0001c013c0007063b0001c106c000704190001c1054000704130001c103c000705a90001c107c000704250001c10b4000705010001c10bc000704330001c10dc000705e70001c110c000703e90001c1634000704390001c15d4000705290001c1454000704590001c0f3c000703ed0001c1434000706a10001c1124000705db0001c000c004703a30011c0424004700230012c0fac004b068d0012c16d4004b06c70012c03c40c99002380008008e0796002382ba8008e0a52002382818008e0ae2002382088008e0b520023820f8008e084a002382158008e085a002382808008e085e002382198008e086e002382f38008e0886002382e08008e08ae0023822d8008e08be) (ReplayFast.packedGroup 2 0x2382d38008e0b76002381c58008e05a6002382b48008e0582002381618008e0cba0023810f8008e09ae002382538008e0b0e002381558144a0007042b0001c166c000704270001c1084000703cb0001c140c000705710001c1044000705c30001c14c4000704ff0001c160c000704030001c0f7c0007))))
def a15 : List (Nat × Nat) := [(1,0x1e00ee06002b8120040), (17,0xf1077038419e0b4051027c10804e), (20,0x78030015c07f028013c08000e), (21,0x1e00c005d02b80fa04f026810007c011), (25,0x8003fc1dc0e405d828813e07e), (26,0xaa826a12b086029c13608003fc1f20f507703841bc0d905b01f80dc05f028013c09203e01b80bc04200e), (28,0x16603b01b80d0067027812406e02f)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x33000cc18d400330365000cc141400330359000cc0f2400330587000cc09ec0c45000b81b98002e07b2000b80278002e0002000b82b48002e075e000b82dc8002e077e000b81ef8002e0cae000b81d18002e0796000b82818002e0ae2000b82088002e0856000b82cd8002e0c76000b820d8002e0832000b820a8002e0826000b82078002e0816000b82c28002e0d3e000b81f08002e07d2000b82c68002e0b52000b820f8002e084a000b82168002e0a02000b82178002e0866000b821b8002e0872000b82c98002e0bce000b82218002e084e000b82108002e0a62000b827f8002e080a000b82e18002e0852000b82ba8002e0a52000b828a8002e08b2000b81858002e0612000b80098002e0b62000b81f28002e001600198292800660846001981e480066017a001981ea800660a7e001982df800660a0a001981e9800660892001982bb80066089a0019835f8006608aa001980548006601ea0019801a81932001703730005c16e4001703bf0005c0a14001706350005c0d94001705330005c0d640b0d00098001800260856000982cd80026084e0009821080026079600098281800260ae200098208800260b86000982988002609fe000982c1800260806000981ef800260d8200098202800260ada0009800080026009e0009831d8002608360009820c80026082a0009820980026081e0009834f800260b520009820f80026084a00098216800260a02000982178002608660009821b800260bce00098221800260b32000981ec800260aea00098294800260a2a0009822c80026086a000982dd800260b4e0009808680026007e000981f2800260046000981f5800260d1a0009835780026028a000980738002601a60009801880026007a00098044800260082000981e6800260a1a00098350800260892000980048002e07e6000b83188002e030606be8004c10ac0013059b0004c109c001304210004c0f2c001305030004c15c4001304110004c0f64001300010004c16a40013041f0004c10940013042d0004c14040013042f0004c10cc001305990004c10d4001305bb0004c169c0013010d0004c013c0013063b0004c106c001304190004c1054001304130004c103c001300230004c0fac0013068d0004c0104001303cd0004c14340013061f0004c00fc001303e50004c0f7c0013069f0004c0f84001305750004c14a4001304370004c179c001304430004c1704001304570004c116c001304290004c0efc001300430004c0b24001303e70004c011c001300330004c1494001304230004c0f240013053f0004c009c001300090005c04dc001701390005c02f4001703e70005c0f2c001705030005c15c4001704110005c16a40017041f0005c10940017042b0005c10b4001705010005c10bc001704330005c10dc001705e70005c110c001706a10005c1124001703e50005c166c001704270005c1084001705c30005c0f7c001706c10005c14c4001704ff0005c10140017056d0005c1a7c001703e10005c15d4001705290005c1454001704590005c1afc0017000b000cc181c00330547000cc0f740033001b000cc019c00330085000cc015400330057000cc159c00330565000cc03740033049900704002e0ada000b80288002e0016001980428006600e200198039800660ace001982b2800660196001980ae80342001300270004c0f2c001305030004c15c4001304110004c10ac0013059b0004c013c0013063b0004c106c001304190004c1054001304130004c103c001303eb0004c1a340013069f0004c0f84001305750004c14a4001305a90004c107c001304250004c10b4001305010004c10bc001304330004c10dc001305e70004c110c001305c10004c115c0013045b0004c145c001303e90004c1634001304390004c0064001303f10004c158c0013045d0004c04a40013013d0004c1444001301350004c1644001305fd0004c121c001303870004c0024005f00af0017400660d1a00198205800660b0a0019809980066027a00198241800660256001982c880066080e001982fe800660922001982588006600320037805d800ea004f03d10013c0f2c004f05030013c15c4004f04110013c10ac004f059b0013c013c004f063b0013c106c004f04190013c1054004f04130013c103c004f03eb0013c1a34004f069f0013c0f84004f05750013c14a4004f05a90013c107c004f04250013c10b4004f05010013c10bc004f04330013c10dc004f05e70013c110c004f05c10013c115c004f045b0013c145c004f03e90013c1634004f04390013c0074004f00370013c0fc4004f05630013c1174004f01290013c06f4004f01430013c04d4004f01310013c17f4004f05910013c0e1c004f00090013c009c005d00378346800de003a00378205800de0b0a00378099800de039a003780a1800de025600378091800de080e003782fe800de0b2200378258800de00320037801b800ea008f045f0023c1464008f05170023c0f04008f036b0023c0dbc008f04610023c1174008f01330023c04a40279004381df8010e0b4e004382818010e0582004381618010e001a004380308010e0172004381428010e06d2004382928010e0d1e004381e48010e07a6053e8020c0f2c008305030020c0f640083004f0020c0004008305710020c1044008305a90020c107c008304250020c10ac0083042d0020c14040083042f0020c10cc008305990020c10d4008300230020c0fac008305bb0020c169c0083003f0020c0f940083059b0020c18ec0083041b0020c1064008304150020c104c0083040f0020c1a7c008303e90020c1634008304370020c10e4008305cb0020c0f54008303c90020c14940083002d0020c0fcc008306110020c16dc0d21002d82d3800b60b76002d81c5800b6077e002d8142800b6004a002d819c800b606c6002d81b2800b606b2002d813d800b60b0e002d826c80862004b05a70012c16ec004b038b0012c0b04004b065d0012c0874004b02190012c1574004b04b50012c135c0a39) (ReplayFast.packedGroup 4 0x1e009e000781e58001e0a06000782b88001e0822000782158001e0b36000782138001e0842000782988001e09fe000782c18001e0806000780048001e0002000783228001e07be0007832b8001e0006000782e18001e0d82000782028001e0ada0007834f8001e07c2000782d48001e083e000782128001e085a000782808001e085e000782198001e086e000782f38001e0886000782148001e07b2000782ba8001e0a520007828a8001e08b2000782b48001e0032000782928001e0846000781e48001e017a000781ea8001e0b7e000782248001e0d7e000780448001e010e0007807a8001e000e000b800581b1a000f03cb0003c15d4000f05290003c1454000f04590003c140c000f05710003c1044000f042b0003c166c000f04270003c1084000f05310003c13fc000f04050003c0fa4000f058d0003c16a4000f041f0003c1094000f042d0003c1404000f042f0003c10cc000f04370003c10e4000f03df0003c195c000f056d0003c0e8c000f064d0003c1a7c000f03e10003c02f4000f05c30003c1b04000f02e30003c0b74000f03e50003c0f9c000f001b0003c1644000f00c50003c121c000f00ed0003c0364000f00db0003c1594000f05670003c015c000f0007029a4006e0746001b82b68006e0922001b82468006e01da001b80648006e0ace001b8038818da00330373000cc16e4003303bf000cc0e2c00330503000cc0a140033))
def a16 : List (Nat × Nat) := [(3,0x3fc1dc0e106002b8120040), (4,0x1dc0c0057024009c040), (18,0xee068033c17c0b6051027c10804e), (22,0x7f83c41dc0cf05d82d81660a204f82100e204e), (35,0x1dac2c010107f83c41c00610280134092020)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := ReplayFast.packedGroup 0 0x5c14a4001705150005c1164001706a10005c1b1c001704490005c03c40c99
def a17 : List (Nat × Nat) := [(5,0x3819b1caa81a5067030012007203701780a004f02000c004000e)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

theorem allReplay {f : Nat → Bool} (h : Good4 f s0) : Good4 f s18 := by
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
  exact h18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<894 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<894 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<894 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<894 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<894 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<894 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<894 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<894 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<894 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<894 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<894 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<894 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<894 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<894 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<894 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<894 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<894 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<894 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<894 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<894 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<894 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<894 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<894 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<894 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<894 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<894 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<894 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<894 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<894 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<894 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<894 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<894 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<894 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<894 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<894 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<894 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<894 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<894 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<894 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<894 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<894 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<894 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<894 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<894 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<894 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<894 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<894 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<894 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<894 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<894 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<894 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<894 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<894 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<894 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<894 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 28, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<894 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<3548) : outRef i%2≠0 → outRef i/2<894 ∧ newAt (outRef i/2)=i := by
  by_cases he0_28 : i<1792
  · by_cases he0_14 : i<896
    · by_cases he0_7 : i<448
      · by_cases he0_3 : i<192
        · by_cases he0_1 : i<64
          · have h := routePg0 ⟨i-0,by omega⟩
            rw [show 0+(i-0)=i by omega] at h
            exact h
          · by_cases he1_2 : i<128
            · have h := routePg1 ⟨i-64,by omega⟩
              rw [show 64+(i-64)=i by omega] at h
              exact h
            · have h := routePg2 ⟨i-128,by omega⟩
              rw [show 128+(i-128)=i by omega] at h
              exact h
        · by_cases he3_5 : i<320
          · by_cases he3_4 : i<256
            · have h := routePg3 ⟨i-192,by omega⟩
              rw [show 192+(i-192)=i by omega] at h
              exact h
            · have h := routePg4 ⟨i-256,by omega⟩
              rw [show 256+(i-256)=i by omega] at h
              exact h
          · by_cases he5_6 : i<384
            · have h := routePg5 ⟨i-320,by omega⟩
              rw [show 320+(i-320)=i by omega] at h
              exact h
            · have h := routePg6 ⟨i-384,by omega⟩
              rw [show 384+(i-384)=i by omega] at h
              exact h
      · by_cases he7_10 : i<640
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
            · have h := routePg13 ⟨i-832,by omega⟩
              rw [show 832+(i-832)=i by omega] at h
              exact h
    · by_cases he14_21 : i<1344
      · by_cases he14_17 : i<1088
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
      · by_cases he21_24 : i<1536
        · by_cases he21_22 : i<1408
          · have h := routePg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
          · by_cases he22_23 : i<1472
            · have h := routePg22 ⟨i-1408,by omega⟩
              rw [show 1408+(i-1408)=i by omega] at h
              exact h
            · have h := routePg23 ⟨i-1472,by omega⟩
              rw [show 1472+(i-1472)=i by omega] at h
              exact h
        · by_cases he24_26 : i<1664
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
            · have h := routePg27 ⟨i-1728,by omega⟩
              rw [show 1728+(i-1728)=i by omega] at h
              exact h
  · by_cases he28_42 : i<2688
    · by_cases he28_35 : i<2240
      · by_cases he28_31 : i<1984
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
    · by_cases he42_49 : i<3136
      · by_cases he42_45 : i<2880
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
      · by_cases he49_52 : i<3328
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
            · have h := routePg55 ⟨i-3520,by omega⟩
              rw [show 3520+(i-3520)=i by omega] at h
              exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<3548 → wantedMask (newAt (0+i.val))=get4 s18 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<3548 → wantedMask (newAt (64+i.val))=get4 s18 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<3548 → wantedMask (newAt (128+i.val))=get4 s18 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<3548 → wantedMask (newAt (192+i.val))=get4 s18 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<3548 → wantedMask (newAt (256+i.val))=get4 s18 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<3548 → wantedMask (newAt (320+i.val))=get4 s18 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<3548 → wantedMask (newAt (384+i.val))=get4 s18 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<3548 → wantedMask (newAt (448+i.val))=get4 s18 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<3548 → wantedMask (newAt (512+i.val))=get4 s18 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<3548 → wantedMask (newAt (576+i.val))=get4 s18 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<3548 → wantedMask (newAt (640+i.val))=get4 s18 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<3548 → wantedMask (newAt (704+i.val))=get4 s18 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<3548 → wantedMask (newAt (768+i.val))=get4 s18 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 62, newAt (832+i.val)<3548 → wantedMask (newAt (832+i.val))=get4 s18 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<894) : newAt i<3548 → wantedMask (newAt i)=get4 s18 i := by
  by_cases he0_7 : i<448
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
  · by_cases he7_10 : i<640
    · by_cases he7_8 : i<512
      · have h := newPg7 ⟨i-448,by omega⟩
        rw [show 448+(i-448)=i by omega] at h
        exact h
      · by_cases he8_9 : i<576
        · have h := newPg8 ⟨i-512,by omega⟩
          rw [show 512+(i-512)=i by omega] at h
          exact h
        · have h := newPg9 ⟨i-576,by omega⟩
          rw [show 576+(i-576)=i by omega] at h
          exact h
    · by_cases he10_12 : i<768
      · by_cases he10_11 : i<704
        · have h := newPg10 ⟨i-640,by omega⟩
          rw [show 640+(i-640)=i by omega] at h
          exact h
        · have h := newPg11 ⟨i-704,by omega⟩
          rw [show 704+(i-704)=i by omega] at h
          exact h
      · by_cases he12_13 : i<832
        · have h := newPg12 ⟨i-768,by omega⟩
          rw [show 768+(i-768)=i by omega] at h
          exact h
        · have h := newPg13 ⟨i-832,by omega⟩
          rw [show 832+(i-832)=i by omega] at h
          exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
