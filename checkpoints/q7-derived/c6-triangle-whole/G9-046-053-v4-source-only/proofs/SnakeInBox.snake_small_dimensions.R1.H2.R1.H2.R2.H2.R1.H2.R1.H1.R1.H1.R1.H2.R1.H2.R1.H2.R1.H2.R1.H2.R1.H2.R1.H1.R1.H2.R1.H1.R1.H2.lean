import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
  let v : Nat := (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0xe9037c1bf4378171033c15b46b615a0f463d04f400c2c5c10c08626197861f3d60f323c7cf1e189c14b14dc14a052453414cc53214c45eb17a810617a40be14bcf3f159c06e01b453814c052b3c701000e600fd018c0620cbc32e0c38271015c0f903d814004e80e703980b402b8044 else 0x251493b17205cf20385cd203092d3e80f9a3e3cf3911408611148863114c8cd23943c90f343c820e083720d83810e0037f0e0c87b0c64313201031620cc8000c6085420088313da4f383e34f683c908341f2c11420588133c8c80503087c63d98f5b3cd4f220f0062c0efc7400f0c62b) else (if page < 3 then 0x2994a641e9c90c1ea090d1ea490e25f097d3edcfb63eccfaf3ea4f9d3e4cf893db8f3d3ca8fb23eb875923c08f11d248e81d2074a2528fb13eb493e1c3070e234070f2348f453eb0fa63e84f903dacf603ce8f271a4468b1a3868d1a3069c21f493919ec86b24c094718c063820f0637 else 0x398ce6236a8df93294ca632b4d9532a0cae3658cb03660de53228d7d3828dc431acc3f3114d4f36ecdbd2f88d8e357cd0f2d30b4b2c40adb3418ad93410d002b60cfe3488a8c1524547318cb0b3174b083064a85303ca823034a812eb0b412cfcaf92bd8af42b54ace2b2caca29aca66)) else (if page < 6 then (if page < 5 then 0x17dc5d315c845a0f383af0d2431d0a3015404580c601e0e433910ee838a0f113850ecb3b00d523540ed73248c8d3a74c903b3ce9b3b1cc493120e7f311cc4a3aece7d2fe0bfb2fd8e752ff4bf739dcbfa3a54e742d48e563a14b1c3a30e892c64e873a18ae43984a972a58a952a50a93 else 0x190c64118185f8168459a1660594164c591160057710104030ff83fb0fe03f50fd03e80f782b70ad82b50ac82af0ab42ac0aac2a60a942a20a7c29336d06ad33f452227989cb26c095f254c94b250493424488fa23cc8eb237c89521b883e20788101f987791d7c74b1c406a91a0863b) else (if page < 7 then 0x15105430eac8e620648e4238834723387e123248bc13f43c6051c37e04080fa03e00f50390064016005601300413f44fd03f30fcb27309bc241490424088bf22e4847211484220fc8262088820207c7f51fbc7ed1fb07ea1ce07321cb46f71bbc6e71b986521944650193064a191c644 else 0x2e3ccde3508d831f00cc50d808c41b00cee04c46dc279c4ae2bacde7375c5922820d6b3bfcd3639c0e6f3458d1a3464d183bd8eef3bb0c7031c4ed03094e6c33c4b4a2d24c822d1cc612d10c3a3038c352bf4afa2bdca882910a6e17d481c25205f4251894415c457015bc92e24b0545))) else (if page < 12 then (if page < 10 then (if page < 9 then 0xa132844a2a2884b862c806332cd42732f30c2a23d826134e4657230c73b2a98dc73264ca0260082c10c059516a436137d09253f344050a10956102ca0928346592974a0728e42761ba8fd2282c82d3a98cb632d4cc43ae0a222890a2e2868dcb097825a1bc0a25009cb8e2248a1b else 0x244c92b27349e0245c3d90f6c4fb13e83b90db036d3f4c8c822c48e13f387fd20b8fc920bcfca1be873d3f2073c3f1c63d1b2463e1b20fc416a0fc33efcfc03c2890a242c8ad213c8501ff06fb1b282c70b208b43ef4031035c9a63c38d3836d47fb2138e52396014218b84800d94687) else (if page < 11 then 0x4cc6ae2984b812ae0b332a6ca9c33645e335ccd7004d8e3c347caaf2a94cc73320ccc3324ccb2c9cc503880c97325879630c0d3f38f80a30a44de132b0eb930c8e602948a5c3824d9113d84f413c44e813988a6002802400685e017745d9154832c0480121037499626549972450943 else 0x2874c0028e0a711fe029c02504931b10498127875008c054c04a0829084002c1dac2500e2c19d063c079025c09b065031e1d9876912cc4b204b812b046407c12c06042084b6a2dacab22a647943024b8d2e40e5f2bc8e4d35600d02d8cd8d3014a9d3260d8731d4c592cd0e4e1498ab6)) else (if page < 14 then (if page < 13 then 0x8e8ab128ac9a008cca2c2f74483084c49707b09d1231418627509c50df41ed08d0576058448e121c17a1e081581dfc2aa03c09fe060022f01a02bb0820a0028182ba1fa097e05709f2013c4070cd8197210437a27e43031658a0228a4a4f371863517547070c100fb285cdc327d0dbe else 0x223892925dc189187061d08d445407241d22f68bf02980cc32a789552af41692a801290b04b6e21948f71078abb16d457a15d488f0850bdb15ec29d076058e0758893260c9150c681a824905b618e867d060c92818909b907a87631884f15061048d055c57406041ef26a01cd19e823c) else (if page < 15 then 0x222888d270827d09c826912101c125782d62d083d30f5085f119c6230f48275071c1c52f645d4115c62a08182321ad0bf506d827706ec1ad39041c326d041609e027425e4c58109464b1a6423b070841c06fc1ee09ec27a086058c116442010541ac09f087410741d108642dc160c597 else (if page < 16 then 0x175c3b521f04a609f86dd075c1cb07e8266186c8c606a8b6011f01b906e011b073848215f864806541f606a41602424441099c45b06dc4a508684b71aa03d605f817d22502b426d43d516f83000c242d706d41b306b894f1090b7f2d7c6392a9c40c1db040d1088768161842107d4156 else 0xfd611744601538608329045c11842ea12742e60ba049c0ac04b412e04a4117880921b02fb103862211003fc22bc91611dc4a122b04a316d047607408ae21c41ab20d457312b48b322c8296120445f2ed88aa2af09b7)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x90ca963f70fdc3f70fdc1840587184c54a2430b9610d0fdc2f44fdc0bd0bd515fcbd018dcc3c3f7046b15805682bd4242127c46919045712f60bf332e8fdc123028e06781cf3f70bdc00004a10ba02c72dc8409158c5d1128849d128c27208a427b0a5cd1a0b1448d2d9c2ea09ac444 else 0x3f70fdc3f70fdc3f70fdc3f70fdc23a87713f704943f70fdc3f70fdc3f70fdc3f70fdc1018fdc3f70fdc3f701a8120c2413f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f701bd190c26f3f70fdc0700fdc3f7023630f4fdc070cb563f70a953f705c42f485643f7046226d8c3e) else (if page < 3 then 0x3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f706113f70fdc3f7046f3f706143f70fdc0b68fdc15ac75c3f70fdc3f70fdc3f706203f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc else 0x3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f706f53f70fdc3f70fdc3f70fdc1858fdc3f70fdc3f70fdc3f70fdc3f70fdc2f3cfdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc)) else (if page < 6 then (if page < 5 then 0x3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc15c8fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc else 0x3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc) else (if page < 7 then 0x3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc else 0x3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc else 0x3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc) else (if page < 11 then 0x3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc else 0x3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc)) else (if page < 14 then (if page < 13 then 0x3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc else 0x3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc) else (if page < 15 then 0x3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc else (if page < 16 then 0x3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc else 0xfdc3f7046c3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc3f70fdc)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then (0x3b01980ac037e408203900cf902080e406f0407203700cc101c80dc053b80cc04e017ee03901b809fb80e406e033e406e033013ccc24f33092cc424bc4082031008f102080c4053c406202d008f102080c405bc4082031017f101880bc05b2f096cbc23f2f088cb4223c40da031016ed016809401bb407a02d012fa02d01280371016809401be80c405a025da02d0158097d01680ac04b880b4056025d603b01680af580bc05a02bbc05a02b005f602f01680af480a404a009d203901480964e125ce037017809f7017809c00fb80a404e007a503280b404b4a06501480969405a029012c7c223d807c03600bec03e01d00dfc03a01b005d700f805c00fb807c02e007ae01f00c805f700f806402fc40a2031008cf017807c01f3c05e00f003cf017803c0177807c01e00b9a02d0088036d00e804401b3402200d005da011006802e480a402200992019008802648044012007,0xa960a690a3b0a0d09df09b109840956092808fb08e508cf08b9088b085d082f080107d307a5078f07790763074d071f06f106c306960669063c060e05e105b405860558052b04fe04d004a2048c045e0431040403d503a6037703610334030702db02ad02800252022501f701c9019b016d0140011200e500b7008a005c002e0000) else (0x1f40e206d035c081e40e2069e206902480a7c81c40d2029f20710348127881a40ce029e20690338127c81c40d2067b08536c2149b08506c211ffe05f02b807ff817c0ae04ffe05f02d807ff817c0b604ffe06102f807ff81840be057fe06102f816fe817409a01dfa06102e80770817409a01dfa06102e8137e81740b604dc205d02d8137c8164092019c20590248066c815c092019c205902b8066040e2061028f10308144023c40a2049008f10308144093c40a204d008f1030814409bc40a204d024f1028813c023c40c2051027f1028813c093c40a204f026d3c25f4f08fd342834d097d34223c40da051026dd026812c08bac09e04b005eb02d813c097ac09e04d025d24223c40d2051024e90248114013a4092047022d0425f41096d0423f41088c101e80b403bf407a03b016fa03b0168077e810407a03b8203d01d8076080f407602d,0xa310a0309d409a60978094a091c08ee08c008aa0894087e0868083a080c07de07b007820754072606f806ca069c066e0640061205e405b60588055a052b04fd04cf04a104730445041703e903bb038d035f03490333031d030702f102c3029502670239020b01f501c70199016b0155013f0129011300e500b7008a005c002e0000)) else (if page < 3 then (0x2a4122089043cc82441120878103c81c4083020790388186040fa071020c081f40e20618103f81c40830207f0388186040fe079038c081fc0fa071bf85f6fe179bf85c6fe161bf853efe149bf8506fe13bbf84befe11fbf8446fa171be8587e81d40ba03dfa0750368177e81ec0ea05dfe07b03580eff81ec0d605bfa07b03580eff81f40f603bfe07d03d81aef2171bc8587c81dc0ea069fe07702b80dff81dc0ce037fe077033815ff81e40ee037fe07903b815eea125b88586e214fb88536e2141b884bee212db8847ee2111b803c010007103701b00d0030b803c00e206e03601a00a0030b803c010007103701b00a0030b803c010007103701a00a0030b803c010007103601a00a0030810388144063c40da069028c081c40de069fe07103780bff81c40de04ffe071037819ff81c40de06be206d02680b7e81c40da02dfa0710368137881b40d602d,0xa5a0a2b09fc09cd099e096f0940091108e208b30884086e08580842082c0816080007ea07d407be07a80792077c07660738070a06dc06ae06800652062405f605e005ca059c056e0540051204e404b604a0048a0474045e04480432041c040603f0038c032802c4026001fc01cd019f01700142011400e600b8008a005c002e0000) else (0x39c19e0c9063eb833c1920c780830417e0b180830417e0b9bf05b82bc13f7e0bb057827efc1760b704fdf82ec16e0afc105f82bc13f820bf05b827f0417e0b7057e082fc17609fc105f82ec15f820bf05d82dff41820bd04efe830417a0adc105f82f4177f60bf05d82cefc1760b304dfc82e4152099f906082e4133f20c105c82a6fc1720b7059df82ec16e0b3c105882a4123820bf05882befc1620af055f682c415a0a5b1056829411b5a0ab0528236bc15a0ab045f482a414a089e905882a414b620a90528226e41620a9052f482a414e0a5a90538294113620a905382979c15e0a9053d782a414e087e5054829404b5a0a90528096fc17609f04ded827c13608bdb04f82741373e09d04d822efc16e09f04beb827c12e087d705b826412f6e09904b821f5c13e09904bcf826412e087bf057827c11f9a0ad04882373413a091046e6827411a08bcd04882341173a091046822f24152099044e482a4122089c904c824411352099048822724152089043e48244112087,0xbc20b930b640b340b040ad50aa60a770a480a1909ea09bb098c095d092e08ff08d008a108720843081407e507b607870758072906fa06cb069c066d063e060f05e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000))) else (if page < 6 then (if page < 5 then (0x2ac05752029a7013cf807e7403b3601b9700bc880463c01f1a00d8b005c480261c00f0107c83841830107e83841830107e83e41c30107e83d417b0107e83ec1ebfa0fb06d82ee020f907a8367e41ee0e706bfc83a41920a9e907383241530107e83841bbfa0e106e8277841ba0cd04efe83841ba0cde106e836c13bfa0e106e836f841ba0db066c041f20e106cfc8364192099e106c8324133f20e106c8327641ae0c904cf083641ae099f907083641afc20d906b8327841a20c9048f0834419a091d10668324123c20d10668327841a20cf048e8833c192091e1068833c193a20cf0668247841a20cf066e8833c19a0c9cd065831411bba0cd06583174419e0cd065ed833c19608beb06d833c197d60db066832f3c19a0cb045f5833c19a0cbdb0678334197b20d106482274419e0c9063f3833c18e087d7067831c10fce0c9063821f5c1920c7043e7832418e087,0xa760a610a4c0a370a220a0d09f809e309ce09b909a4098f097a09650935090508d508a508750846081607e707b807890759072a06fb06cc069d066e063f060f05e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x32015c0480175d02b807402ece05601380595c0ac01700b3f815007e0147002a00c0028a802a80a33815004e0146602a0098028c805401200515c0a801700a2b015002c0147f02780fc01efc04f01f003dc009e030007a780aa01ece04f013803d9809e026007b2013c04800f57027805c01ea804f00a003dfc09003f0043f012007c0087c02400f0010e004801800212005500867024009c010cc0480130021900900240042e812003a0085b024006c010ae04800b80215009001400427812001e0086cc165b3019694149a5012404103f607bf703bf781bfb40dbd606be9034f3819f840c3be05fdd02eed816f640b3a2051cf027e681372c09792049c7023df80fef407b7603bb701bd880c6bc05f5a02d,0x89208630834080507d607a707780756072706f806c9069a066b063c060d05de05bc058d055e052f050004d104a204730444041503f303c4039503660337030802d902aa027b0265024f02390223020d01f801e301ce01b901a4018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000)) else (if page < 7 then (0x6d03280974819404b6c09601bf605f02ddf02d812fd81740b77c0ba05bbe05700bf702f815ef815c08f7c0b2057ea055940477407a01dba01d006d901c8066b00d802e5803c0175803c017b007802fc01a00b9c02e0078e00f003ce00f003c7004801fc012007e2c703e046efd886b1d6069dfe07e01f80f9fc0f803f01e3f81c007e0307e03800f8060f807001e00c1fc07e02af001800abfc0ce03f013be019c0780277003380c004ece02a813bf819807e0267003300c004ccc02a81333819804e0267f03200fc048e006401800919005502467032009c048cc0640130091fc0ba03f00eb8017406001d6702e809c03afe05b01f806dc00b603000db3816c04e01b6602d8098036fe05701f805df80ae03e00bbe015c0780177002b80c002eae02a80bb3815c04e0176602b809802e,0x98309620941092008ff08de08bd089c087b085a08390818080407f107d007af078e076e074d072d070e06f006d006af068f066e065006380620060805f005c1059205630534050504e304c1049204630434041203e303b4039203630334030502e302b402850256022701f801c9019a016b013c010d00de00af0080005e002f0000) else (0x1dc0d0067832818c08eef072033c15e0a2d282b4153a507282b74a0c1020c001c20dc06b83401416a0afe01c00c57f02aff030017e0b30570278067d40e6072028a980cc03601540a000cd280d68811408604258010006102d81600a0020da05d027013608ad982ec16fa505af603841b60d0067831015004c01457828812208f0427783ac157de0ed075fb839c14fee0e7063f7839c18fca0c5052fa839414bda0e5052f4839414bd60e7eb072f383976c19609bdd06d826fec1ba0dbd7063825f7c1ae0c7a5051ee827411b7a09d046ee828413b4209d046ee82741373a09b046ec82841334209904bce82672c11a08bab046822e6c11a08bc704b821e9410b16087de06b015ef035812fd81bc0d7b40d602bf606d035ef03681afb819c04fbc0ce027d2067013f7034819f781a40cfd40ca025,0x9a10958091c08f908d608b308690837081f07c9079a0750073a070b06b406780655063f05cf05930571054f052d050b04e904c704a504830461044c04370422040003de03bc039a037803630341031f02fd02db02b9029702750253023e021c01fa01d801b601a1018c016b014a0129010800e700c600a500840063004200210000)))) else (if page < 12 then (if page < 10 then (if page < 9 then (0x600103401680b0054828813e0910425a028413e0910424001ea0e407083781a00b40500213841ba0cd05a027c12e084ee05b82c015e0aa0476802a414a0a004882381197007802000e206e034014005bd80dc066832818808caa802f00f803f6016e0a9050026412c091d282701319c07f030817eaa013c02200fba21a505602a34a0ae05602a005da505602a00ab5fc17403af907082e014009904b0222020f507203841820b4fe06002fc1740b604f69419e0c1057828813ffc0e006002040e3a507283300995501a00a8050027412208c038813c05802800ff6034015a0a804882300e205102780a31102a00516980380188003e41ec0e806c02e3a11c5c1ca06a0336ee358cf020403d55009e02f007ff03e81e00ec07583381940ae05501bb4a0e504f007b3c14409104782133c15e0a20478212bf82b805dee0c8063821a8813e0910478213841ba0d906682d010955009e01f007db01680ac036e80703cf051027c11e084afe0cc02670837c19fc20df04fef833c13f00070837819a0c90506d035ad01380980426082d014209f0427083041680a10426082d01420910427e03e01ea0e405a554017804401f55003e011007e9416c06a03300db841680a104f8212aa002800dc20d0067832818c08ee006703300e2051e105a0284122084,0xf0b0ef60e930e570de60d900d470cf10c8d0c440c120bbc0b990b6a0b380b060ac90a990a740a1e09d4098b0941090508d5083b07be07990774072a06eb06d306b1067f060205d20596055a0535050604ca0481044f0420040803cc03a703850363034102f702e202b30277023b01ff01c30191015f012200e600c10078003c0000) else (0x3a11c0c1cc0e40330193a01c5c1cc066ed20fe07e01f80f9dac1fc07ee2c6ed0720192e9169c14409e011007ae8028813c02200f5d22d48288045740b4e0a20115a604e0072d415fc130018b4c09800c73e38beee36283580adac41b405a02a6ee36283680b5bb0d8ba70ce60c802465f06601334e197f4e19cc19804cd34673cbc62105b00db1182e8075978c47978c420ba01d672310df905a02b806802ebf60b401a62205a02b806802ec445f905a00d2fd174efc02a00517e0ba36a0ad7698affa407870237683800c1bbc1c0060d620d602b0153581a6c19c04ed3a0ce02765f06401231182d806d880168034ad45550480042bf0240021b10d36054afc555aa8086042001aaa022810800ad906940e9b20d283d2bf86941580a8ba05b02d01675fc190048afe0ce02772032018bc80cc062ff033015807e00880374a0d006502a014408c042013005b6982800c004000f806e0300168082d415fc1800ac01e8062e00f0072032418c08804202000e206e0288134090030,0xbce0b820b500b110aec0aba0a6e0a2f09fd09cb09a60974094f0937090508d308a1088908570832081a07e807d0079e07790761072f071706d806b306740642062a060505ed05d505bd05a705750550051e04ec04c704a2047d04580426040103dc03c403920360033d031a02e802b90294026f024d022b01e2017100fe00b20000)) else (if page < 11 then (0xac04e024011a08a0064c80e403a01b00d00678c0a604b0238110087ee05802bc1540a60477403601a00c90620223701a00cd0650310119a00a00488238118088d0058024411c08c0447202d01580a8052828ba815c0ac0558228055f80f007683901980acf007683a81c80cc0566602b013808d0450032020fe07e03c01c00c0f607703a01ce0c60537402e01600a90530223601700a004c8258111c20de06e03601a00a08003841b80d80680282000e106f03701b00a08003841bc0d80680282000e106f03701a00a0dc05e028013a09a0467d02f01760b2055026a000fd07d03d01d80bcfe06002fc16c0ae04f7f02fc1740b6057027a000bc05c02c0140040f806002e416c0b404c7c03c01d20e607202a2020fe07e03e01e00c0b90538240112008e0047818003c010fe07c03dc1de0b6c105f82d016609ffe07c03dc1cc0d6f806c8358190098e606b03381900c7b604f026012e086e606b032018e086fe07e03ec1d40bac105f82d01660afba81c80d4066032008ada07203501980c8022ae81c80d4066032008a4e07203501980c80228d81c80d4066032008aea07202d01580a95006802200e0060014006ba8088014006998088014006bf83a80f406e03601ac09402ab883a80f406e03601ac09402a9783a80f406e03601ac09402a9783980ec06e034019c08c026bf83580ec05e02c015c08c016a082700b803c010007403400cb082700b803c010007403400c97822809402a00d003801800bed474103976839f81cba181cba11c0c1d40e40350193a01c5c1d406a,0x11d8118f114510fc10b3106a10210fd80f8f0f460efd0eb40e6b0e220dd80d8f0d460cfd0cb40c6a0c200bd60b8c0b430afa0ab00a670a1e09d4098b094208f808bc08800844080807cc07900754071806dc06a00664061a05d00586053c04f204b5046004300400039c033802d40270020c01a8014400e000bb0096007e00320000) else (0x7202d01620af0528244109c20c905c02a414009904b7c83841bc0d006082d01099e0c9053025812208e043f4033c1920c4048821c0913002000c405c02c01400425006801c00c005202600450018008001f00e0060020ba01f00f0075039019006940060020007c03c0180082800c004000f80780380105f010007d03d01b00b803c9701b807c03001780a801d2e03700f806002f015009a5806c01e00c005a02a00676038419a0c404e82440992e03700f806002f013003a4c06601b00a004e0220035f810007f03d01d80dc03ea701b80bc050027812801d3a03d00f807803b015006a3c05e01f008003e01a00747807c02000f806802c00e8800c004001100700300114802c014009204602200229006802c01400920460044780bc03e010007c02c00e8f017807c02000f806802d7e04001fc0ec06e02f00fafc08003f81e80dc05e01f58010006102f01700a0020b002000c205e02c01400414c03601700a004d02500329806c02801340940440064400a0030010004401c00c88014006002000880300116004001840b80580280082d807c03681a80c804c0165701b807c03001740b404cde06c827c1340990476f02dc14009f04d023bbc1ce0b805802a4111a00b005002441160888002f016e0b00500103d81bc0d806b831812dbc0d0067832818c08eee06f033c1940c60477703781a00cf065031b2815409a0470230117d00d8068032418c0c4fa07703b01d60ca0554680b403a00f006c015bc0a004f826812c08efe07803bc1d40e60577b02e016e0b2053025b401600a00488230111fc0c005f82e815c09efe06002fc1740b60576002f41740b40560273e81bc0dc06d8328135d80d0066832818808cec06e034019a0ca0624900c803401600a004bd00d00648318188088,0x145f140913b3135d130712b1125a120311ac115510fe10a710500ff90fa20f4b0ef50e9e0e470df00d990d420ceb0c940c3d0be60b8f0b380ae10a8a0a3309dc0985092e08d70880082907d2077b072406db06920649060005b6056d052404db04920449040003b7036d032402db02920249020001b7016e012500dc009300490000))) else (if page < 14 then (if page < 13 then (0xe065540d284b810807103700f806002f016803b4a10007e83e41ec0e805f82dc1600a90444001f20e106f03401680a00426940e75502580ce03701b00d6050027813409203e01e00c005e02d0074001fa0e106f03401680a00424001fa0e106f0334140091f006002000fa071037014007c0300168082820f004001c80e206e02800f806002f01600a001d6982800c004001e407c03b0180083c018008003881b80a003e01800bc05a0200076941f80ac05401f2d301574a11005601c4092030010004401dd041f807ce820f803c5b02a008203900cf8030010007103701a007c03001780b404000ef004001c40dc06801f00f406002f016803b4a07203501980c802c0145a608f04400a003e01b80c004001f008803ad3050018008003e80f806e0300106942800fc06002d810003e01800b4041698aa811002800c005a020008803a000fd07c83901b80bc05a02c014a0a2050027410807c02055405702400dc05e01f00c005e02d012807c0320110074001fa0f906c02f41680ac054828814008403e01e00810007083341920c105a02c012208704201200212006e02800f806002f016808002200e005f2034019e0c905d02bc1580ab051023810955023e090037014007c030017808002200ece037014009e04a02300f806002f015003a9011e03401780b005002480f804001f003f403341920c105a02c01520a204882100214e06701c80dc05e02a013c09a049011003bb81c80de068033c1600af0510238109c20d006482c015a0a204c824411e084e406802d015e0a5050024411c0840084001c20de06802d01400840260123841bc0d006002d014008103f81c6d3155022005001800800360110077203401680b0052828012208e04247816c05e01f00ec04001f007001f3c16e0a9051027c13a091042007aaa05380dc05e02b813c03e01b00bd5408f01780b603e010007c03200e8003b81c20d0067828011c0600275e010007903b01a00c203700cf7034019e0a2050027c11c084a603300e205c026812805a011ec06202d0150071028813c051dc0de068033c1920a20470212000e106f03401920b40500213781ac0a004f826813008e0436cc34a0fd07d03b01b80bc05a74238182d014a084035019805b2e038819c07c03701800bc0557804001e40ec06802c010406f7007802000e206e02680b40234c03601700a004d007802fb81c20cf051027c1220848003f41d80dc05f82ec167c20b705a027c13408e0424001f20f407402fc16e0b3,0x1c701bd61b4b1ae71ad11a03199f194818be181917a6170f16d216ba1649162415ff15c3152c14a2144b13be134b12cd125a119b10e710350f9d0f130e890dfc0d720ce70c5d0bd20b550ad80a5b09ea097a09070897082607b6074306d0065f05fb0598053404d1046e040a03a7034302dd0279021501b1015a010400ad00570000) else (0x33819809003881478186941fa0fa07783981c80dc05e019bc00e188834a11002800c0040011007740376869425c0e402780f806002f016f4038b955025c04f01f00c005e02de807172aa04b809e03e01800bc05a00eddc6c5030817c03fbb8d8a5a608f013c07c02000f803b771b14b4c11e02f00f804001f0076941c80e106782c0140091d283901820b1048f703901b00d006783341920a204b0238110087d283d41c80e106f03401820a0d283bc1d00e4070834019e0a004f826813208e0468223c01c80e106782dc15a09f04e824411c06ee406f83701a00cf05782b41560a50488230113698280110060020007c03001680940400110077403901c20cf054829414009f04e826012e0910470223b81c80d006782e81600af05602ac14a09c048823811002a0066941dc0e807303901a00cf05802bc132091047022010c010fe077030016c0b0057829813c08eddc6c503f817c09fbb8d8a07f030817f771b14aa808003f81b80c205002780f804001fe807203601920c60445c01ea0f0072032010007503881b80a0030014dd10d280b0051a502a80b0051c0834a0e004801c40a355034a14e03701900bc054028013c0580280076942000e106f0324140091c441a501600a34a09001600a0021a7434a14e06701b80d406902a014005a01f00769c0d283a0182091026012005188caa81b30d284b80e206e01800bc05a01f00769d07003380e2051f006002b811e071e8470307201fc0e206f0324001fc0fd07c83841bc07e0388144023a50a003f81800bf057027810007f03700f806002c014008003e00ed2839415006a0337030b803d41e00e404001d40e206e02800c0053c0c34a07f03881bc05ba507f039015807103780bed303c018008003881b00d005001f00c004001100774038b81a80cdc0c2e00f004001fc0fa07b03b81c40dc030016f4108083840f8078d283f819c09e04001c40dc04e01f00c005e02d010003b5885f813c08003f81d80dc04f01f7030b803c010007903881b80a0030016ec834a0fd07cda60a0044018008002800f8060020008803ad3069428013206002000fa03e01980c0041ac41e009004001fc0e206e028013c07c03001780b402000ed281d40da06901e80e4058028aa8171037014007c030017808002200ef0072037819c0c005f828013e09004001c40dc03001780b404000ee820f503e01e00ebac42fc11e04001fc0dc05401f008003e00ee2e0fe03901c40de02fe807172aa04b80dc03e01800bc05a00e,0x1c721c361bb61ba11b3b1abb1a4819c81989191618a3184c180f17781714166215d8154114a713f6132b126c11fc11bd117e10e4109b10030fd10fa10f550ebb0e640e320df50d5b0cf50c5b0c1c0be00b870b090a3009f30959090d08b6080f07dd07430704065205df055f052f04a20415035402f002700198015900cc00800000)) else (if page < 15 then (0x10007e838419c0a004c82400e2051ce06402400e2051e821a507e83841820bd05481e33815c01f007e700bc03e00fd983f81e00e106883381800a904881fc0dc050018008003e00fa003c018007f03c81b80bc03e01800b4041fc0f0070834419c0c005482440dc03e018008003e00ef007203380fe06ff007203841bc0c104f01fc0dc06002700f806002f0100078023a507603901c20dc06d833c19a091046e942800c004f020007c030016808003de00c004f024010006e01f00c005e02000f6b103f817c0a804fa003c01c00c004001b80c005001f00c0052020b803c01c00d104882000dc06001800b74a14007e830013c08001f00c005a02000f67033009801f007eee0d282000fe06e03201780a805002780f804001f0075540d282000fe07d03701780a804f01f00ec04001f0076941c80d005802bc140091ddc6c509783f81f80ea070833417408003f01b80d806b02f80f805a02addc1a503f817c03fc0c2fc0f807802000fe07d03701a407c037016cb80dc05a02b00f806e03001780b404400ef407802000fe07d03701680ac03e01d80c005e02d00769417405a02b00e806c033d283901c20cf0608247a01b1434a0e4037017807c03001780b404001f0076941c80cf06082b80c001f007e941740ae04001fc0fa06e02f00f805c02000f803b660fc07c02b815008003f81b80bc03e01800a004001f0076941fa0e106f0340183f80f807803901c20b805b02b81520a004001fc0dc05e018008003e00ed284001fa0f9070830417a0a903e01e3f81e00e406702c015e07e03701800bc03e018008003fa507003380c001f007e702e807401f007f4107a82040fe075038fd03841bc0db0668328135fc0f007783901bc0cf06001fc0c005f010007f4a0ae02d015805de00ae02080c7a01bb434a12e07201b807c03001780b401dfc0f0072037819e0c005701fc0dc06002f00c004001f00778039019e0c005702400fe06e02f00c004001fd2850415c08003f81b80bc03e018008003e00ea083c018009004001b807c03001780b404000ead40ae048007c01f55015c09000f803f819888aa812e07802b80dc03e01800a001d97834a0ba02080f4051a507f03380be01fd283f81c80ce058024411c07e03701800bc03e010007fc01c80ce06002bc15209104001800bc05101f00c004001ff006703301900a804001fc0dc05e02800f8060028010007c01d5a819c09000f803f3812007102a8147f81e00e40670300152090037017806002000feb10b882000fe06e02a00f804001f0076b007803381980c804001b80bc05001800a001dfc0f0067030015807f037014407c030010007c023c0c2e00f004001ec0ee06e02800c00519c0a804801c40a2028,0x1ef11e801e441dde1daf1d801cb41c291b781b3c1a7119f3197518eb18ac18141796170b16cf161b15671510142813e9134f12c4121311bc117210cb10670fc20f030eb90dd40d560ca50c5b0c1f0bd30b7d0ae60aa90a7a09ed092f089808000768072906ea065d061105d4052204640399035a031e02870207016d00c900490000) else (if page < 16 then (0x9d01fc0ba05b01f00f007602ad281f00ea06403081680b205400e6702400e2061028da60b002000c205e0280134092020d601a5067007c01fa502a80e806da7434a14e06701ec0dc06902f01500a002d00f803b4a17f04001840bc05001f008003e00ed6208003f81b80c2054028013c07c02000778039019e0ae05602440fe06e030814406002d014008003e00fd9869415c07f03d81dc0ae02e016eee36281680ade00c005702000fe06e02f00c005a028010007c01da507203401820910476942800c005702000f003e01800b805a020f005702400fe06e030815007c030016808003e00eb803c015c09004001fc0dc05e02a014007c030016808003e00ec441a505702400dc05001f00c005402000700335884bc10007f037015007c02000f803b8185c01e00c004001fc0dc05e02800f806002d0107170b804041e00c104882000dc05001800b4051e00e406702c0140091030814405d4e03901b80bc05a02a014009e02200d805c01dfc0f007203381600ac050027812208003701840a203e018008001d6982e00f006002000fe06e02f014006002d014008003e00ef006702a412008003f81b80bc05001f00c005a02000f804401da507002b0150060bf02000fe07d037016c07c01ffe07803941c20c004001fc060028010007c01f69836614006002a010003e01800b4050020b4c57e04801b80bc05002780f806002d010007c01de00e4070033815c0a0048823810007f03000f8041e00e006882b8122080037018007c0280077803901c00ce05702400fe0600107802b8120031f0072033815c09e04802000fe030010007b81997cb4c0f007083781a20c105482000fe07d037014009e03e01800bc04001100770332f96981e00e106882a410007f03c81b80a004f01f00c005e020008803b5803c019c090028e942000e106082f415209003e01e0021d0434a0e106082f415207c03c78030015c09e04802000dc03e018008003d7007803901c00d106782000fe06001800a6e00f0070034419e080037018006002d008dc01e008003f81b80a004d02480c0023e00e4070833815e09e03f808003c011e060f006402000fe06e02400f806002f016808003e00ed983f01f00f007202b815209004001fc0dc03e01780b004001f0076ee0d986941f80f807202b815808003f81b8060028010007c01d980ac03e81c40dbfc0f0072037819e0c005702a412007f030014004001fee07203781a00cf052823bb81c80e1067829412208ee060f007503900da02dd284001fa0f907403841ba0b80500223c01c80c005602400fe06f02800c005002000fe942fc10007e83e41d80e806e03601800b805602ac14208003f81b807dbb834a0c004802000fe030014008003ffc0fc07c03c01c80e1067030415c0a904001fc07c02000fecc34a17e04001fc0fa079037017807d8881e00ae01880a3f81f80f006702b815209003f81b807c02000fff03c019c0ae056027810006e02700f806002000770307802b812007f03e81b80bc03e01800a002000e,0x226021fc218b214f20dc209d206d1fc61f481ebb1df01d7f1d4d1ca91c5f1bd41b301a6419ca194a18a318091799170116291568149d146013fc136512d81231118d1103109310640fda0ecb0dd60d970d190cb30c290b9e0b130a950a180964088b07bd078106d0067a062405d8055a04c303dd035d029f022101e2014b00a70000) else (0x3c01800bf04001fc0dc06102800b4050020cbc5a60d285001800bf04f82000fe03001680a0041fc0f007203000de06102800a0041a5077039019e0cd05802bc150091017009b5883b81c80d006782fc16e0b005782b014a08e03081640a802cbf05a02cc15e09fd285001fc0c005f82bc10007e01800b4050020fe078039012006102800a0041fc0f0060827c10007e037014005a020008c001fc0f207503701a40c205e02800f806e020b4c0f005b02000dc05001f00c005e02d0100046aa03c0180080037014005e02d010004711969834a0c005f82bc13e08003f81b80bc03001069412007f030817c021a50b003f81a20cf04001f80ea06403081780a0020fe07802f8041ac42e208003f81b80c205001f0083660f006002a00fe06102f014005a0280106ee36296980c205d02c8127a01c5c0e206f027d201fc0ee06f034419e0cd04701f80e205802800a4023c5c1fc0f0068830416009104702000fc06e030813c05002000ff170b803f81e00d104882000fc06e02800c005bc0cc461a50bf039010007f03d81dc0dc06402d80f803fc0c34a0e404f01fc0f6077032016c03d97cb4c0d104881840ba05902a78039015c07f0378192fe0f006002000dc05001f00a4041ac034a14e08f033813c08003f81b80c205001f0083a11c0cd620ee072037c1a00cf06682380fe07b03201580a9ac42fc16004001fc0dc06102800f8041a702e00f0068833c10007f03701680ac05001800a6c20f006002000dc05001f00a4041ac42c208003f81b80a803e010007c01dac4b4c07903081740b2054b803c010006e03281438185c01e007f03701840bc05001f00c005002000f803b5896980c205d02c815009b7007803901a20cf05602000fe07902800c0058028d625a82bf858010007d03081780a805001074235883bc1c80de068033c19a0c904701fc0f607703201535881fc0c205f02a5001f20f00700300158090040014407c03001680800216982800c004001fc06e03001680832f06942800c005d02000fe0300140083c019e0c0047eb102d01580a9d00e406c034419e0c904474108083040f8078,0x183217a8170116911606153814fc14641401137712e0124611c6111f10d5103010010f8e0f030eaa0e6b0db90ceb0c510b9d0b1d0ab70a6e09fd095608950815076e06fd067d062405da052604cd0428039b02da029b01e9017600f600c70095003f0000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1073 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<4054 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank) i else 0x1000000000001800000000000000180004002000100000000210100000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<4055 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<4055 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<4055 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<4055 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<4055 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<4055 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<4055 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<4055 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<4055 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<4055 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<4055 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<4055 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<4055 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<4055 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<4055 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<4055 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 49, refAt (1024+i.val)<4055 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1073) : refAt i<4055 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_8 : i<512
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<4055, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1073) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<4055, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1073
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4b8025806a6009201a9813b806a6004601a9806a81432026301450098c0224026300d302f44017e10a6005f81518017e1086005f81468017e0df6005f825b8017e056e005f81db8017e0736005f815a8017e06ce005f833c8017e07d2005f823f8017e08a6005f842e8017e0352005f83648017e0d8e005f835f8017e09de005f82678017e0972005f826c8017e093e005f81a28017e0886005f81a48017e0852005f82848017e09f2005f84208017e101e005f840d8017e0b06005f80988017e04ce005f81428017e0e56005f802f806de06c601b781ed806de09e601b781b2806de02ca01b783f8806de0b8601b782e0806de085a01b7814f806de102e01b78417806de095a01b7826d806de07fa01b780e2806de0daa01b7813d806de10b601b780d8806de036e046b81f3811ae031e057080e2c0edc038b039b00e2c0f6c038b03fd00e2c1e64038b047500e2c2164038b01c50235c1b7c0ae10365835f80d96099e0365826c80d96068a0365822180d9606920365836380d96051a0365833c80d960b8a036582e380d9610660365840280d96026e0365809d80d960cb20365825480d960296036580f88134206c704cf01b1c136406c7034501b1c203c06c7028d01b1c0adc06c7039b01b1c0f7c06c7047b01b1c1d5c06c7085701b1c07dc06c701f501b1c0aec06c704a901b1c134406c7049901b1c0d8406c7016501b1c170c06c7082f02e040d860cf2036181f480d860b8a036182e380d86028a0361809a817ba04cf025b0133c059404cf015f0133c170c04cf05c10133c17b404cf05f10133c0d9404cf036102244096e0b8a025b83818171a0353085d00d4c0a8c035306fb00d4c114c0353047f00d4c214c0353084300d4c0a34035304b700d4c0f7c035303e900d4c129c035304cb00d4c1354035302b700d4c0edc035302b500d4c0d9c0353067900d4c01840353086100d4c13e40353033900d4c1424035304a100d4c10a40353034900d4c110c0353034500d4c1364035304cf00d4c130c035304bd00d4c13bc035304b900d4c127c0353086500d4c06a404b702e7012dc1bc404b705c3012dc170404b7029b012dc20f404b70325012dc096c04cf030d0133c11b40cd5025b825b8096e07be025b815b8096e076e025b81408096e0ade025b80c48096e056a025b81b38096e07d2025b833c8096e09f2025b82848096e0852025b81a48096e0886025b81a28096e09b2025b82678096e0986025b825e8096e09de025b80168096e094e025b82658096e09aa025b819c8096e0942025b826f8096e09ee025b823f8096e0df6025b80308096e04e2025b84218096e051a025b81cd8096e0bfe025b81ed8096e10aa025b80478096e0252025b83768096e106a025b82388096e0fee025b83ab8096e0ae2025b81538096e07fa025b81d78096e0d9a025b82348096e03fe025b810081b5a0353084300d4c0a34035302a300d4c1bec0353045300d4c21740353086500d4c12dc035302b700d4c0edc035302b500d4c0d9c035303df00d4c0fa40353067900d4c2184035304f900d4c14240353042900d4c0d240353044300d4c0d14035304d900d4c133c035304c300d4c12f4035304ef00d4c12e40353049f00d4c00b4035304a700d4c132c035304d500d4c0ce4035304a100d4c137c035304f700d4c0a040353056f00d4c11fc0353006100d4c214c0353039b00d4c10c40353047b00d4c218c0353030d00d4c19ac0353043f00d4c0cd40353041f00d4c219c035301a9012dc16dc04b7029b012dc0dac04b704e5012dc068c04b70315012dc163404b70485012dc06ac04b70129012dc165c04b70835012dc068404b703bb012dc11cc04b703e7012dc0e8c0b4901a381ef8068e056e01a381cd8068e08f601a3813c8068e076e01a380d18096e0c52025b8235811a20353030d00d4c12dc035302b700d4c0edc035302b500d4c0d9c035303df00d4c0fa40353067900d4c13e40353050900d4c10a40353034900d4c110c0353034500d4c1364035304cf00d4c130c035304bd00d4c13bc035304b900d4c127c035306fb00d4c11fc0353006100d4c210c0353028d00d4c19ac0353043f00d4c0cd40353041f00d4c129c035304cb00d4c13540353033900d4c12840353067100d4c0d0c0353029f00d4c0dcc035304e100d4c06a404b70315012dc163404b70485012dc06ac04b7025b0133c04a404cf05890133c046c04cf020f0133c041c065901a9825b806a6056e01a981db806a6056a01a981b3806a607be01a981f4806a60cf201a9827c806a60a1201a98214806a6069201a98221806a6068a01a9826c806a6099e01a98261806a6097a01a98277806a6097201a9824f806a60df601a9823f806a600c201a98421806a6051a01a98335806a6087e01a9819a806a6083e01a981cd806a608f601a98218806a604f201a98016806a6050e01a980f9806a60c5201a982d7806a6063601a9838c806a609da01a980d48099e0076026782f68099e06c6026781f38099e0126026780488099e0252026782f18099e04ce086982f2821a608e208698080821a6070e086982928177210cf03df0433c0adc10cf039b0433c11ec10cf03b70433c10c410cf02b50433c0d9c10cf03e90433c19e410cf04f90433c142410cf04290433c0d2410cf04430433c0d1410cf04d90433c133c10cf04c30433c12f410cf04ef0433c129c10cf04cb0433c135410cf03390433c128410cf05c30433c170410cf029b0433c20f410cf03250433c062410cf02290433c15cc10cf047d0433c06fc10cf06cd0433c15dc10cf02010433c122c10cf018f01f34219608fe0865837d8219600c20865825b82196056a0865807582196025e086582f682196009e011a8431c12dc10c703df0431c0adc10c7039b0431c11ec10c703b70431c10c410c702b50431c00b410c703e90431c129c10c704cb0431c135410c703390431c128410c704df0431c13dc10c7047f0431c1bec10c700610431c09c410c708430431c215410c706350431c04a41069) (ReplayFast.packedGroup 3 0x1e3009fc124c027f0469009fc06140cf9004b837d8012e02e2004b825b8012e056e004b815a8012e005a004b81cd8012e07be004b82098012e0dd2004b81f48012e094e004b82658012e09aa004b81db8012e06ce004b833c8012e0212004b80858012e0ede004b83538012e105a004b82958012e08aa004b81a48012e0a5a004b80f38012e03d6004b83ab8012e0886004b815d8012e0816004b81148012e044a004b81a28012e0932004b826e8012e09ae004b826c8012e06d2004b80838012e099e004b82668012e0942004b82618012e0da2004b825e8012e09de004b82798012e0ff2004b809f8012e025e004b80a98012e0262004b82f78012e026a004b807b8012e0c42004b808b8012e0892))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x39b009fc0f7c027f0413009fc0fdc027f028d009fc1bec027f012f009fc0594027f0471009fc1f5c027f011b009fc171c027f025b009fc0a9c027f0107009fc0404027f0105009fc0abc027f0385009fc0d24027f06a1009fc110c027f0663009fc0d14027f06b9009fc03dc027f0661009fc0754027f0695009fc1524027f02bb009fc077c027f) (ReplayFast.packedGroup 0 0x27f04b7009fc0adc027f))))
def a0 : List (Nat × Nat) := [(37,0x3c01c80c105f82440fe06f030814005a020), (47,0x7f03c01c80c00308140050020), (152,0x17c04001fc0fa06c030813407602d), (159,0x38b85841e00c105f82c015209104001fc0dc05e02800c005a028), (209,0xd2836019e0bf05b82a413e091), (301,0x38185f82e00f004001fc0dc05e02800f8060028), (432,0xd285f82e808003f81d40dc06402f00f8076037), (434,0x1a50bf039017e0af04001fc0dc06402f00b005001f), (1074,0x161078030010006e02800f805a020)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x67900a1c1414028703b700a1c0e6c0287036700a1c1364028704d700a1c133c0287010700a1c130c0287011b00a1c12f40287012700a1c05540287016700a1c13bc028704f300a1c199c028701ef00a1c07a4028701ed00a1c14ec028704a100a1c1484028704c500a1c1334028704d300a1c0aec028706d100a1c00ec0287013100a1c183c0287049900a1c0d240287061100a1c17bc0287014b00a1c04d40bb500d784218035e10a600d7802f8035e009600d7837d8035e02e200d7825b8035e07be00d7815b8035e076e00d781408035e0ade00d7815a8035e005a00d781cd8035e082600d783748035e051a00d781b38035e07d200d782638035e098200d782788035e01ae014382778050e097a014382618050e099e0143826c8050e068a014381a38050e0886014384208050e09be014381a48050e08e20143827b8050e0852014380a18052600ba01498029805260992014982968052603de014980f38052603d6014983ab8052605760149827a8052609a20149825480526092e0149824c80526038a014984278052606d2014983438052602ca014980b5805260fe2014984098052602620149824f8052609b60149821680526044a04ac80a1c10a4028706fb00a1c05c40287028100a1c12dc028702b700a1c0e6c028703df00a1c104c028703f700a1c0edc0287013f00a1c1f5c0287011b00a1c1a5c028705c100a1c04140287066100a1c0a6c0287066300a1c07540287064b02a44035e108600d784298035e00be00d780258035e0df600d780b88035e096e00d7815b8035e056a00d780168035e051a00d7833c8035e0a0a00d781cd8035e07be00d783338035e035200d7802e8035e01ae014382e18050e025e014380b28050e08e2014382e28050e0b8e014381c28050e029a014382218050e0692014382148050e0c22014380a1805260292022f8331808be100a022f8099808be0cc2022f834a808be0576022f829681faa029b02b700a6c0e6c029b03df00a6c104c029b06e900a6c0a34029b03e900a6c0d14029b04d900a6c133c029b04c500a6c14b4029b01ef00a6c079c029b01eb00a6c1d5c029b02bb00a6c08bc093100d7825b8035e056a00d780248035e008600d7837d8035e00ba00d783338035e009600d780b88035e07be00d7815b8035e076e00d781408035e0ade00d783748035e051a00d781cd8035e01ae014d83c380536099e014d826c80536068a014d84208053608e2014d80a68099e02ca026782e08099e105e026783f28099e08fa026781378099e0fe202d880a6c110c029b034900a6c10a4029b067900a6c1414029b02b700a6c0e6c029b03df00a6c1714029b05c700a6c0dd4029b038500a6c2014029b061100a6c1fac029b013300a6c050c029b049700a6c1a1c093100d783338035e009600d7837d8035e02e200d7825b8035e056e00d7815a8035e005a00d781cd8035e07be00d782098035e0dd200d781468035e07d200d782538035e0a5a00d780f78035e03ce00d780f58035e0eae00d7815d8035e092e00d7824c8035e045e00d782218035e108200d781a48035e08e200d782148035e027a00d780b28035e02ba00d782e08035e105e00d7840e8035e099a00d783438035e0ffe00d7806b80536100a014d806381122027b05c5009ec171c027b014d009ec04f40d0d022f81ef808be07d2022f8253808be0996022f81a2808be09b2022f8266808be09a6022f80e2808be02ca022f80ac808be02c6022f8414808be044a022f8114808be09ae022f83fc81372035304b700d4c0adc035302b500d4c00b4035303df00d4c0fa4035304a700d4c132c035304d500d4c199c035304a100d4c137c035304f700d4c12e40353049f00d4c210c0353085300d4c017c0353004b00d4c1bec0353017100d4c0edc0353028100d4c15bc035306e900d4c0a340353039b00d4c04fc035305c300d4c17040353026700d4c06a4045f03490117c08bc04ef04d9013bc20bc04ef0345013bc1f9404ef026f013bc10e404ef07ef0256408be0df6022f80b8808be051a022f825b808be056e022f81db808be056a022f81b3808be07d2022f81ef808be099e022f8261808be098a022f825e808be045e02778279809de08da0277840c809de024e071a8117c12dc045f02b70117c0ad4045f002d0117c0a34045f03df0117c0fa4045f04a70117c07a4045f01ed0117c14ec045f04cd0117c134c045f02bb0117c1264045f01b70117c059c038901a98421806a604ce01a9825b806a607be01a981f4806a6094e01a98265806a609aa01a98333806a6094201a9825c806a6093e01a98025806a60df601a980b8806a6056e01a981db806a6050201a982b7806a60dd201a98146806a6073601a9815a806a606ce01a98221806a6107a01a981a2806a609ba01a9826c806a6099e01a98261806a6098a01a9825e806a6045e01a98279806a60d9e01a980d4809de08da0277834d809de087207e48117c1364045f04b70117c0adc045f02b50117c00b4045f028d0117c1bec045f03df0117c0fa4045f04a70117c132c045f03b70117c0e6c045f01e90117c07b4045f053b0117c11f4045f04cd0117c134c045f02bb0117c08bc04ef0499013bc135c04ef01c5013bc041c04ef0167008d4099e0cce026780258099e0df6026780b88099e096e0267815b8099e056a026780168099e0736026781ef8099e0826026783748099e051a026781f48099e094e026782658099e076e026781b38099e0a5a026780f78099e03ce026780f58099e0eae0267815d8099e105e0267824c8099e099e026782668099e09a6026782618099e097a026782798099e038a026780b38099e036e026781a48099e088601a880e2c0ad4038b036700e2c19e4038b05c500e2c171c038b036100e2c052c038b01390295406de085201b7825b806de093201b7824b806de0df601b7808d806de0d2e01b7808281a1a0353034500d4c13540353066700d4c1284035304b900d4c127c0353083d00d4c1b3c035304dd00d4c08a4095d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x8982658022609aa0089819c8022609420089833c8022609f200898284802260852008981a4802260de20089824c8022610760089819a80226056e008981db80226056a008981b3802260886008981a28022609b2008982678022609860089825e8022609de0089825c80226093e008980168022610860089814680226108a008980748022601da008980778022602a60089837680226011200cb806b8032e0c1200cb82038032e003a00cb831f8032e0b9200cb80658050e00460448806bc1bc401af04b9006bc127c01af00d5006bc20f401af0449006bc18fc01af0019006bc101c01af002502e4402260df60089808380226096e0089833c8022609f2008982848022607060089807b802260d42008981a08022607260089834a802260686008980448035e01a605e88025c017c009708530025c210c009706fb0025c12dc009702b70025c0edc0097039b0025c0ad4009703670025c0fa4009703df0025c012c01af00d700a1c037c0287046700a1c0374028700db00a1c10e4028707e500a1c08940287014300a4c01740293072d00a4c07bc029304f300a4c0b84029304bd00a4c203c029304c300a4c0d14029304d902674050e0df6014380b88050e051a014380a180526068a0149842080526101e0149808d80526020e032880a1c036c028700dd00a1c037c028706fb00a1c05c4028704b700a1c0adc028702b500a1c00b40287028d00a1c0f7c028703e900a1c129c028704cb00a1c13540287) (ReplayFast.packedGroup 0 0x89837d80226020e0089825b8022607be008981f480226094e))))
def a1 : List (Nat × Nat) := [(37,0xfe07803900fe06102800b4050020), (68,0x7170d903f81e00d104001f80de061028013409203b01b80b404001f), (107,0x3771b14b4c14808f01a00c205d028013409203e01d80dc04001f), (158,0x1d042fc0f504001fc0ea06e03481780ba03e), (166,0x358169834a0e406082fc12208003f81b80c806102f014005c020), (219,0x7030d905c01e0080037014006002d), (226,0x6942fc08003f81d40dc06402f00f8076037)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5f825b8017e056e005f815a8017e005a005f81408017e07be005f81f48017e094e005f82658017e09aa005f81db8017e06ce005f81568017e0ede005f83538017e105a005f84038017e0692005f82218017e068a005f826c8017e099e005f82618017e097a005f82778017e0972005f83338017e093e005f82508017e09be005f825a8017e0f2e005f82118017e0946005f83c88017e0f32005f82798017e0446005f81138017e03ea005f842f8017e09ae005f826e8017e0e32005f80468017e0122005f80838017e001a005f83328017e0b72005f82f18017e069a005f81ad8101a009708430025c0a34009706fb0025c12dc009703df0025c0adc009702b50025c012c00bf03f9002fc06bc00bf03cd002fc117c00bf0495002fc0bdc00bf044b002fc0ba400bf0497002fc127c00bf0171002fc133c00bf02bb002fc136400bf0345002fc110c00bf080f002fc0d2400bf083f002fc1a9c00bf053b002fc14b400bf0841002fc10ec00bf0461002fc11b400bf005d040c4012e1086004b81468012e0df6004b825b8012e056e004b81db8012e056a004b81b38012e0cf2004b81f48012e10a6004b81388012e00be004b81fb8012e009600698364801a60d8e0069835f801a609de00698267801a609720069826c801a6093e006981a2801a60886006981a4801a6085200698284801a609f2006980b8801a6101e00698044801a610820069840d801a60b0600698034804be0196012f83f2804be01d2012f80b2804be04b6012f82fa804be01de012f8279804be08da081e8077c0a3401df03df0077c07a401df01ed0077c14ec01df04d10077c12a401df02bb0077c0714093100ed8267803b609b200ed81a2803b6088600ed81a4803b6085200ed81ba803b601aa00ed8069803b6100a00ed8276803b60cc600ed809d803b6026600ed80f1803b6095200ed8400816a201d305c30074c20bc0b8100cb81a28032e076e00cb81cd8032e04de00cb821c8032e0fde04ac8044c12dc011306bf0044c133c011304d90044c0d14011304430044c0d24011306fb0044c19e4011305050044c0f7c011302b50044c043c011306b10044c0e04011304990044c0aec0113052d0044c0be4011303fb01754012e00be004b84298012e1086004b81468012e0df6004b825b8012e07be004b81f48012e094e004b82658012e09aa004b815b8012e076e004b815a8012e06ce004b833c8012e005a004b80258022609f20089819c802260a12008982508022608520089826f8022606920089827b8022608860089827380226068a008982838022609b2008982678022609860089825e8022609de0089825c80226093e008980448032e019600e980ba803a602f200e9827d803a6068200e9834a803a6057600e9829d803a60a5a00e98173803a6061a00e983c3803a60de200e9823681d1a019708530065c017c0197004b0065c0224019704b70065c0adc019703b70065c0ad4019703670065c0f7c019703e90065c19e4019704f90065c1424019704290065c0d24019704430065c0d14019704d90065c133c019704c30065c12f4019704ef0065c12e40197049f0065c00b4019704a70065c132c019704d50065c0ce4019704a10065c137c019704f70065c139c019705070065c0a040197056f0065c1ba4019708430065c0a34019706fb0065c0e6c019700cb0074c1bc401d302e70074c07bc01d301e90074c07b401d3053b0074c11f401d3030d0074c1e1c01d3031b0074c0c5401d302bb0074c20d401d3003b0074c050401d3012b0074c049c01d305e70074c179401d306f50074c183c01d303510074c0cd401d306a10074c101c01d302250074c08a401d301010074c0d7401d303570074c0cb401d303250074c16fc01d300d30074c035401d300cf0074c13ec01d304490074c1fa401d306950074c0dbc01d303410074c03dc0c4100cb84298032e00be00cb80258032e011200cb825b8032e0cf200cb827c8032e0a1200cb82148032e069200cb82218032e068a00cb826c8032e099e00cb815b8032e056a00cb80168032e07be00cb81f48032e094e00cb82658032e09aa00cb819c8032e094200cb826f8032e09ee00cb81db8032e050200cb82b78032e0dd200cb84218032e051a00cb81cd8032e019600e98186803a60f0e00e98074803b60fca00ed823e803b604de00ed83a380b9a01d304b70074c0adc01d303b70074c0ad401d303670074c0f7c01d303e90074c19e401d304f90074c142401d304290074c0d2401d304430074c0d1401d304d90074c133c01d304c30074c12f401d304ef0074c12e401d3049f0074c129c01d304cb0074c135401d303390074c128401d308430074c0a3401d308350074c04bc01d301270074c170c01d305c10074c1bd401d3083d0074c0cd401d3022901924032e10a600cb802f8032e009600cb80448032e096e00cb815b8032e056a00cb80168032e07be00cb81f48032e094e00cb82658032e09aa00cb819c8032e094200cb826f8032e09ee00cb833c8032e09f200cb82848032e073600cb82098032e0dd200cb84218032e0df600cb81db8032e0a5a00cb81ed8032e03de00cb80f38032e0eae00cb815d8032e05ce00cb818d8032e093200cb841b8032e066a00cb84228032e044a00cb81148032e025e00cb80a98032e065a00cb81928032e106a00cb82388032e020e00cb80248032e01e600cb807b8032e0d4200cb81a08032e0d2a00cb81a18032e01a600cb80a3817a2011304b70044c19e4011302b70044c0ad40113002d0044c0f7c011303e90044c129c011304cb0044c1354011303390044c1284011304df0044c13dc011304e70044c141c011304f90044c1424011302810044c0e6c011304130044c1ba4011308430044c1bec011306a50044c20ec0113030d0044c0cd40113052d0044c07bc011301e70044c07ac011307570044c0aec011302e70044c0c6c011303150044c0894011302290044c0cb4011303250044c0224019701750065c05e4019704fb0065c1a540681) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1730097c0184025f06710097c12dc025f03df0097c04bc028304d900a0c0d140283044300a0c0d240283042900a0c1f640283066300a0c04840283012900a0c19440283077300a0c10340283066100a0c1d7c0283069500a0c215c0575012f825c804be093e012f837d804be08fe012f80b9804be00c2012f825b804be056e012f81db804be056a012f81b3804be07d2012f81ef804be099e012f8261804be097a012f8034804be09e6012f8206804be0df2012f809081f3a00d302b70034c0ad400d3002d0034c0a3400d303df0034c0fa400d304a70034c215c00d301f70034c07d400d3085f0034c0aec00d304d30034c133400d3015f0034c07140931005f837d8017e08fe005f80b98017e00c2) (ReplayFast.packedGroup 2 0x12f837d804be08fe012f80b9804be00c2012f8146804be096e012f81f4804be07be012f825c804be093e012f8251804be1096012f809780506098a014182678050609b2014181a2805060886014181a4805060fb201418094805060ee607e28097c12e4025f049f0097c0a34025f06fb0097c11fc025f))))
def a2 : List (Nat × Nat) := [(37,0x1fc0f00308140050020), (47,0x3c01c80c005f81fc0de06002800b4050020), (52,0x1978b4c1a506002fc15e09f04001fc0dc05e01800b4050020), (68,0x7803901820bf03f81bc058028), (101,0x34e829412208f04001fc0dc06102a014007c020), (116,0x197cb4c160068824410006102f01500a0020), (118,0x6232d303041600a003f81ec0ee06102e815009a040), (119,0x188c34a17e06082fc13e08003f81b80c805e), (151,0x2d303c01800bf04801fc0dc05e02800b4050020)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3b70038c0d9c00e303450038c136400e304cf0038c130c00e304bd0038c13bc00e306670038c128400e304df0038c13dc00e304b90038c127c00e3028d0038c1bec00e3047f0038c05cc00e300610038c017c00e306710038c0e6c00e306790038c01c4028304c500a0c19ac0283046d00a0c10fc028304f300a0c12bc0283047b00a0c217c0283041f00a0c024c0283012900a0c057c0283047100a0c1f640283011b00a0c171c028304b500a0c011c0283010100a0c0e140283022b00a0c17940283052500a0c1a840283035100a0c17740283066300a0c04d40283069d033a401c6096e0071815b801c6076e0071815a801c606ce007181ef801c607d2007181a2801c609b200718267801c609860071825e801c609de0071802f801c60df60071823f801c602e600718030801c6051a00718253801c6073600718034801c60bfe00718279801c600e201418094805061016014184048050603e204d28038c12dc00e303df0038c0fa400e304a70038c132c00e304d50038c0adc00e303b70038c0ad400e303670038c0d1400e304d90038c133c00e304c30038c12f400e304ef0038c199c00e304a10038c137c00e306fb0038c11fc00e301730038c018400e3039b0038c1f6400e307cf0038c12d400e307f70038c10040dd5006f8421801be051a006f837d801be08fe006f80b9801be00c2006f8025801be00be006f8338801be096e006f815b801be076e006f815a801be06ce006f81ef801be07d2006f8263801be0982006f8278801be0976006f81cd801be00e2006f8150801be0282006f8277801be097a006f8261801be099e006f826c801be068a006f8221801be0692006f8259801be0852006f8331801be028e006f8264801be0cd6006f838f801be0f5a006f8204801be0292006f8093801be0252006f82f6801be0be2006f8022801be0102006f82f2801be09a2006f80f9801be0952006f803d801be00de015383308054e0572069480a4c13640293034500a4c110c0293034900a4c10a4029306fb00a4c12dc0293067900a4c1414029302b700a4c0e6c029303df00a4c11c40293011b00a4c1a5c0293010700a4c04040293069d00a4c136c0293061100a4c1074029300f302554051e096e014781ef8051e07d20147815b8051e076e0147815a8051e06ce014782778051e097a014782618051e099e0147826c8051e068a014781508051e0df60147823f8051e02e6014780308051e1086014781468051e098e014782608051e028e01498095805260252014982f680526009a0149804080526009e014982688052603ea0149827a805260e2e014980718052601ce014984038052607fa01498402805260f320149811180faa028f084300a3c0a34028f06fb00a3c11fc028f017300a3c0184028f067100a3c12dc028f03df00a3c0fa4028f02b700a3c0edc028f02b500a3c0d9c028f04ef00a3c12f4028f04c300a3c133c028f04d900a3c0d14028f044300a3c0d24028f042900a3c198c028f02a100a3c0a04028f04c700a3c1304028f067900a3c1414028f039b00a3c11c4028f011b00a3c06dc028f069700a3c0a9c028f02ab00a3c041c028f010100a3c013c028f079500a3c0aec028f066100a3c1a74028f04db00a3c1844028f05ed00a3c215c028f024b00a3c0e14028f00f300a3c057c028f04f500a3c1814028f05db00a3c12ac028f071700a3c115c028f02b100a3c1074028f023d00a3c0ff4028f021100a3c074c028f078f02cd405061086014180258050600be0141803880506054201418146805060df60141823f8050602e601418030805060ce20141825b8050607be0141814080506056e014181db805060ade014181cd8050607d20141825c805060cce0141824f80506094601418425805060282014782218051e0eca014781a48051e0966014780a380526098a0149818180526099e014983cd805260f5a01498204805260292015380948054e0bda015382f88054e0fc6015380458054e00fa044880a4c10a4029306fb00a4c12dc029302b700a4c0e6c029303df00a4c182c0293069700a4c136c0293066100a4c1a7402930223033d4051e0df60147823f8051e02e6014780308051e051a0147825b8051e056e014781db8051e028e0149826c80526095a014984038052607fa014983cc805260446014981138052609b60149825580526001a0149830580526024201498094805260b72014982f68052600060149804581122028f06fb00a3c11fc028f017300a3c0184028f04b700a3c0f7c028f03e900a3c129c028f04cf00a3c130c028f04bd00a3c050c028f012900a3c202c028f080900a3c07c409a50143825c8050e093e0143823f8050e0df6014380308050e051a0143825b8050e056e014381db8050e056a014381b38050e07be0143808d8050e036e014380278050e0576014382f68050e10ae014380468050e09e60143820681942028306fb00a0c11fc0283017300a0c017c028304b900a0c127c0283084b00a0c01840283028d00a0c12dc028303df00a0c0fa4028304a700a0c0d14028304d900a0c133c028304c500a0c04bc0283012900a0c202c0283080900a0c07c409a5012f825b804be07be012f825c804be093e012f8425804be07d2012f81a2804be09b2012f8267804be098a012f823f804be0df6012f8030804be094e012f8265804be09aa012f815b804be076e012f815a804be0c16012f808d804be09ae012f8027804be0bda012f8046804be0ca2012f8137804be08ca012f8257804be07fa012f83cc804be044607a88038c0a3400e306fb0038c11fc00e301730038c018400e306710038c12dc00e302b70038c0edc00e302b50038c0d9c00e303e90038c0f7c00e3012f0038c13bc00e304bd0038c130c00e304cf0038c136400e303450038c110c00e303490038c10a400e307d90038c198c00e301290038c059c00e307730038c17b400e305f10038c171c00e306610038c020400e306950038c134400e302b90038c0aec00e301d10038c01c40951) (ReplayFast.packedGroup 4 0x1c6051a0071837d801c608fe007180b9801c600c20071802f801c60ce20071825b801c607be00718140801c6056e007181db801c60ade0071815a801c6005a007181f4801c6094e00718265801c60736007181b3801c60cf2007181a2801c609b200718267801c609860071825e801c609de0071825c801c6093e007180388054e02a60165835980596098a016583358059608da016582798059608f60165842f805960126016580948059608e20165808d8059602aa016580838059600a201658023805960202016580278059608e60165826b805960bca016580c7805960326016581c380596093601658276805960a4e016581ac805960a1e0165814f8059606e605b280a9c01c402a704b700a9c0adc02a703b700a9c0ad402a7036700a9c0f7c02a703e900a9c0d1402a704d900a9c133c02a704c300a9c12f402a704ef00a9c017c02a7028100a9c15bc02a706fb00a9c11fc02a7017300a9c018402a704a700a9c054c02cb015500b2c04a402cb080b00b2c202402cb01f10269405560df60155825b8055607be015581f480556094e01558265805560236015580a080556020e04d680a9c0adc02a7039b00a9c0f7c02a705ff00a9c0edc02a702b500a9c0d9c02a7075700a9c11f402a7040100a9c13cc02a704b303a940506046207608038c12dc00e302b70038c0ad400e3002d0038c0f7c00e303e90038c129c00e304cb0038c135400e3))
def a3 : List (Nat × Nat) := [(55,0x1fc0f0072030012007f02800b4050020), (56,0x35803c01c80c005f82440fe06002800b4050020), (151,0x1ac0b4c17007803901bc0c004001b80c005001f00b4040011), (160,0x2e00f00688334122080037018006002d), (161,0xe065d02d305c01e00c005f82bc10006e02800b4040011), (163,0x5a707f03c01c80e106002bc0fe06e02f814005a020), (164,0x32f85c01e00e106f028010007c037014006002d), (170,0x1a702e00f0068824410006e030014006002d)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4f81468013e0736004f83388013e09f6004f8027801b605aa006d8200801b600da00718186801c60cd60071821f801c6066a00718211801c604560071833a801c604c2007181a0801c600de00718094801c60bda007182f8801c601160071803e8112200df06fb0037c11c400df011b0037c03c400df01010350401b6096e006d815b801b60736006d81ef801b60096006d8007801b6067e006d8027801b605aa006d8200801b60042006d815a801b605ee006d80d7801b6005a006d81f4801b6094e006d8265801b609aa006d819c801b60942006d826f801b609ee006d823f801b60df6006d8030801b61086006d842a801b60bfe006d83ab801b6025208348027c0084009f04b70027c0adc009f03b70027c0ad4009f03670027c0f7c009f03e90027c19e4009f000f0027c13e4009f05090027c10a4009f03490027c110c009f03450027c1364009f04cf0027c130c009f04bd0027c13bc009f04b90027c127c009f02f70027c06bc009f004b0027c0cfc009f047f0027c1bec009f00610027c210c009f028d0027c212c009f030d0027c2154009f008d0027c04a4009f06510027c04bc009f040d0027c108405cd0021825b80086056e002181db80086056a002181b38008607be002181f4800860cf2002180078008609f200218284800860852002181a4800860886002181a28008609b2002182678008609860021825e8008609de0021825c80086093e0021817b80086035e0021801680086094e002182658008609aa0021819c8008609420021826f8008609ee00218273800860a0e0021802580086067e0021823f800860df6002180308008610860021814680086055a002183418008610760021818680086066a00218403800860846002183cb800860f320021825180086044e0021811180086064a0021819680086009e002180888008602f6002180bb8008606820021827d800860d2a0021815d8008610ae0021817380086081a0021837c80086014e0021804d80086004e002183768008600be002183f48008606da002181b88008606d6002182e9800860b9a00218000800860006002182038008600420448802fc0ddc00bf0373030e4013e0df6004f80078013e0096004f819f8013e096e004f833c8013e09f2004f82848013e056e004f815a8013e05ee004f80d78013e005a004f81ef8013e07d2004f82538013e0996004f826a8013e0672004f82508013e09be004f827b8013e1076004f819a8013e0846004f81568013e100e004f83cc8013e0446004f81968013e020e004f81db8013e06ce004f82148013e0692004f82218013e068a004f826c8013e099e004f82618013e097a004f82778013e0972004f83cb8013e0946004f81408013e0912004f81138013e064a004f83418013e061a004f824f8013e08fe004f80308013e1086004f842a8013e0156004f80468013e0252004f83288013e0b72004f808b8013e069a004f804b8013e080e004f81ae816f2001f047f0007c1bec001f00610007c0a04001f004b0007c210c001f028d0007c12dc001f02b70007c0edc001f02b50007c0d9c001f01730007c003c009f01af0027c0f34009f04950027c118c009f07cb0027c112c009f04970027c127c009f04ef0027c133c009f07c50027c1364009f01290027c0d14009f04430027c0d24009f06a70027c054c009f02bf0027c212c009f014301754003e0df6000f823f8003e02e6000f80308003e0096000f84218003e051a000f825b8003e056e000f81db8003e0736000f815a8003e06ce000f81f48003e07be000f802f8003e0ce2000f80378003e00e2000f82218003e0692000f82598003e0852000f82008003e0cc6000f80a38003e02a6000f80958003e024e000f80948003e02ce000f82f68003e0be2000f80228003e0116000f80268003e0102000f80278003e00da000f81508003e00e6000f82778003e097a000f82618003e0992000f82678003e09a2000f83358003e0bca000f826c8003e06a2000f80b28003e0cea000f834e8003e00f6000f803e8003e0fea000f82548003e0a3e000f80f98003e001e076880b2c08ac02cb023100b2c12b402cb03eb03b2401ce05420073823f801ce051a007382f6801ce010200738045801ce0be200738221801ce069200738214801ce0cc60073815b801ce0736007381ef801ce080200738333801ce101600738224801ce09da007383b2801ce00fa00738127801ce0cc20073834e801ce0aaa0073834a801ce04560073815c801ce05760073818b801ce0622007380f980fba00db047f0036c1bec00db00610036c05cc00db05ed0036c020400db04b70036c0ad400db00450036c17c400db06710036c198c00db03670036c19e400db03e90036c171c00db07730036c198400db07e30036c1a5400db066b0036c179400db02b90036c0d4400db00730036c0e2c00db057d0036c01b40bb90153837d8054e08fe015380b98054e00c2015383388054e0852015383318054e096e0153815b8054e0736015381ef8054e08020153833c8054e0a0a015382388054e0fb20153808d8054e0d2e015381508054e020e015380808054e0d3a015383088054e0ce6015383608054e01e6031c80a3c12dc028f02b700a3c0e6c028f03df00a3c110c028f04b300a3c1004028f034900a3c10a4028f084300a3c0a34028f06fb00a3c11fc028f017300a3c0184028f067100a3c0a04028f03b700a3c15bc028f05ff00a3c1d5c028f06eb00a3c054c028f012900a3c17b4028f05f100a3c022c028f016500a3c125c028f049900a3c1a1c028f077300a3c01f4028f01470224405960df60165823f8059602e6016580308059610860165814680596096e016581ef8059605760165842b805960ed2016583ba81dc202a704b700a9c110c02a704b300a9c0adc02a7039b00a9c0f7c02a7040100a9c17fc02a706eb00a9c1d5c02a7034900a9c1bec02a7047f00a9c05cc02a7006100a9c210c02a7028d00a9c1f6402a7015500a9c051c02a704ad00a9c199c0ec9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xf0036c19e400db02b70036c0ad400db02f70036c06bc00db002d0036c0f7c00db03e90036c129c00db04cb0036c135400db03390036c128400db04df0036c13dc00db04e70036c141c00db06fb0036c11fc00db004f0036c05dc00db04fb0036c05ec00db03410036c1a5400db02bb0036c0ae400db02b30036c008400db03b70036c0d9c00db04f90036c142400db04290036c0d2400db04430036c0d1400db04d90036c133c00db04c30036c12f400db04ef0036c12e400db049f0036c012c00db033f0036c018400db02810036c210c00db028d0036c215c00db02e70036c103400db06f90036c029c00db00270036c015400db01210036c1bbc00db06ed0036c0cd400db02a10036c201c00db03fd0036c1e6400db02270036c088c00db03250036c0cb400db04890036c041c00db005f0036c047400db07e90036c138400db00f30036c0dc400db02470036c1a8400db05d30036c0aa400db05690036c181400db031b0036c1c6400db007f02f14013e0042004f825b8013e056e004f81db8013e056a004f81b38013e07be004f81f48013e0cf2004f80078013e09f2004f82848013e0852004f81a48013e0886004f81a28013e09b2004f82678013e0986004f825e8013e09de004f825c8013e093e004f817b8013e035e004f80168013e094e004f82658013e09aa004f819c8013e0942004f826f8013e09ee004f82738013e0a0e004f80258013e067e004f823f8013e0df6004f80308013e1086) (ReplayFast.packedGroup 0 0x36c12dc00db))))
def a4 : List (Nat × Nat) := [(7,0x7f03c018007f02800b4050020), (16,0x7f03c018006f02800b4050020), (39,0x7f03c018008002800b4050020), (47,0xa603300e205f02d813405a011), (54,0xfe078030015e05001680a0040011), (55,0xe807170b803c0100079037014006002d)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x47f0035c195400d700850035c12a400d701f30268400d6096e00358007800d600e200358027800d60df600358359800d6056e003581cd800d607be00358025800d60d7e00358267800d609b2003581a2800d6088600358259800d610860035833c800d6069200358214800d60a120035827c800d6009a0035835e800d6080200358010800d608fe003580b9800d60d8e00358146800d6056a003581b3800d607d20035840d800d602360035808c800d60b0600358035800d6006a00738337801ce0bda007382f8801ce0d1a0073824c801ce05720073815d801ce07de00738210801ce00e6007f8115801fe0462007f8119801fe095a007f826d801fe0956007f83b2801fe0c76007f80b18096a006b04b7001ac0ad4006b03e9001ac160c006b006b001ac00d400ff02b7003fc0e6c00ff03df003fc100400ff06fb003fc11fc00ff0173003fc0edc00ff0367003fc1b2400ff04ef003fc12e400ff049f003fc1afc00ff04cf003fc136400ff028d003fc19e400ff043f003fc12b400ff0423003fc08ac00ff0073003fc024c00ff015f003fc01fc011b00f10046c1964011b038f0046c0e44011b05db0046c1794011b01350046c0d440bb9007f8211801fe096e007f835f801fe099e007f826c801fe068a007f8221801fe0692007f8214801fe0df6007f833c801fe0a0a007f815b801fe0736007f81ef801fe0cc2007f833d801fe0d3a007f8121801fe0206007f807f801fe0aba007f826d801fe0a06007f832c801fe048a007f8108801fe01e6007f820d801fe0b4a007f80fe812aa00e702ab0039c1afc00e704cf0039c136400e703450039c110c00e703490039c10a400e702b70039c0edc00e702b50039c0d9c00e706c90039c13bc00e7028d0039c0e6c00e703df0039c17b400e705f10039c0a2c00e7068d0039c126400e702b90039c0aec00e706910039c198c00e706750039c094400e7069d0039c184c00e7066d0039c077409a10071825b801c6056e007181cd801c607be00718025801c6001e0071835f801c6099e0071826c801c6068a00718221801c6096600718421801c60cf2007181a4801c6085200718284801c609f200718026801c60d7a00718200801c600420071837d801c608fe007180b9801c6076e0071815a801c606ce00718364801c609de0071825c801c6093e00718363801c6051a007182ff801c60eae00718375801c6046200718119801c6095a007183b2801c6109200718279801c6085a007183b881c42009b00210026c1bec009b047f0026c05cc009b04b70026c0adc009b03b70026c0ad4009b03670026c1b24009b04ef0026c12e4009b049f0026c1afc009b06c70026c0a34009b06790026c013400e3004f0038c103c00e3066f0038c1a4c00e300570038c179c00e305df0038c1a2c00db06fb0036c12dc00db06790036c206c00db011b0036c046400db03910036c0e1c0cb1004f817c8013e07f602ea8026c1bec009b047f0026c05cc009b04cf0026c1364009b03450026c110c009b03490026c10a4009b04b70026c0adc009b03b70026c0ad4009b03670026c13bc009b04b90026c127c009b028d0026c0f7c009b004d0027c0484009f01290027c1a4c009f05f10027c1034009f04f30027c215c009f01f70027c0aec009f04a90027c125c009f04990027c1954009f007b0343401360df6004d823f8013602e6004d82678013609b2004d81a280136096e004d815b80136076e004d80268013e0542004f83b28013e095a004f84038013e07fa004f83cc8013e044e004f81118013e0956004f83d38136a009b06fb0026c11fc009b01730026c133c009b04d90026c0d14009b04430026c0d24009b04b70026c0adc009b03b70026c0ad4009b03670026c13bc009b04b90026c127c009b028d0026c096c009b08490026c055c009b015f0026c13cc009b040d0349400860df60021823f8008602e60021825b800860d7e002182678008609b2002181a2800860886002181a48008606960021815b80086076e0021815a8008606ce002183648008609de0021825c80086093e00218146800860cf2002182828008607be0021815680086021e002180868008602120021808580086095a00218222800860cb200218403800860f2e002181c08008606fa002181bf8008609460021824c8008600ce0021815d800860d46002182068008609e60021842b8008605f2002181fd80baa001f047f0007c012c001f08430007c0a34001f06fb0007c12dc001f03df0007c0fa4001f04a70007c132c001f04d50007c0adc001f03b70007c0e6c001f02b50007c0d9c001f06790007c00b4001f00610007c003c004304f90010c0ce40043033f0010c0bdc004305090010c1284004301af0010c10a4004304df0010c0d24004304f70010c110c004304e70010c0d14004305070010c1364004304cf0010c130c004304bd0010c13bc004304b90010c127c004300210026c013c009b02b30026c05ec009b01770026c0d04009b04fb0026c1a54009b02b90026c0aec009b006d0026c0b54009b04010026c01c4009b030d0026c0fbc009b04210026c19cc009b06750026c1b04009b032d0026c08ac009b03250026c041c009b03350026c10fc009b06f30026c02a4009b005b0026c049c009b011d0026c03cc009b06a10026c00fc009b06770026c0274009b004d0039c190400e7009502de401c6096e0071815b801c60736007181ef801c6067e00718200801c6108600718146801c60bfe0071842b801c60dd600718173801c60e2e07388036c008400db04b70036c0adc00db03b70036c0ad400db03670036c0f7c00db03e90036c19e400db000f0036c13e400db05090036c10a400db03490036c110c00db03450036c136400db04cf0036c130c00db04bd0036c13bc00db04b90036c127c00db04a70036c132c00db04d50036c0ce400db04a10036c137c00db02f70036c06bc00db047f0036c1bec00db00610036c210c00db028d0036c01b400e3030d0038c103c00e306f90038c015c0e51) (ReplayFast.packedGroup 3 0x6b8096801ae0be2006b8039801ae0e12006b8279801ae0842006b8035802360cc6008d803f802360cea008d834e802360cda008d803d8023609a2008d80f9812a200ff04d9003fc0d1400ff02b5003fc0d9c00ff0679003fc08ac00ff0231003fc08cc00ff04ad003fc136c00ff04ab003fc1d940c7500738146801ce0be20073815b801ce0736007381ef801ce080200738267801ce09b2007381a2801ce0886007381a4801ce0852007381db801ce056a007381b3801ce09de0073825c801ce093e0073823f801ce087e00738236801ce095a00738279801ce084600738115801ce00d600738331801ce0cea0073834e801ce0cda0073803d801ce09a2007380f9812a200d7028d0035c17b400d7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x35835f800d6099e0035826c800d6068a00358221800d609660035833c800d6069200358214800d60a120035827c800d600420035837d800d608fe003580b9800d6056e003581db800d6056a003581b3800d60d9200358277800d60d8e00358146800d60736003581ef800d6009a0035835e800d6080200358038800d6009e0035801a801ae0252) (ReplayFast.packedGroup 0 0x358421800d6001e00358025800d6096e))))
def a5 : List (Nat × Nat) := [(7,0x3f81e00c002800b4050020), (16,0x1e00e106002fc0fe06f02800b0050020), (26,0x7f03c01c80c002800c0050020), (39,0x1a505700b8058028), (54,0x2e00f004001b80a003001600ac050027), (63,0xcbe1a50a703841a209103f81b80a800e)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4a30001c0034000705b90001c0d34000700030033c101c00cf04490033c0d6c00cf008702f140146056e005181db80146056a005181b38014609de005182798014609720051824f8014609460051820681942008f04b70023c0f7c008f02b70023c0e6c008f04150023c0a04008f028d0023c1bec008f03e90023c0ad4008f011b0023c0414008f00670023c01cc008f00470028c12f400a304c30028c132400a304cf0028c136400a301490028c0d1400a302a10028c108c00a304ad0028c014400f701af02314014605020051837d80146096e0051815b80146076e005181ef801460ade005183dc801460eee005183e681a3a008f06fb0023c046c008f01050023c12dc008f02b50023c011c00a30051003dc0adc00f703b7003dc0d9c00f703df003dc0fa400f704c7003dc130400f704f1003dc12ec00f704ef003dc13cc00f70667003dc1c7c00f707df003dc1f7400f702a1003dc0524099d0073837d801ce023600738082801ce096e007381ef801ce056e007381cd801ce082a00738146801ce076e0073815a801ce06ce007381f4801ce03da00738210801ce029200738267801ce098600738262801ce097a00738277801ce0972007384268128a00cf04b70033c0adc00cf02b50033c00b400cf028d0033c0f7c00cf03e90033c129c00cf04cb0033c135400cf03b70033c0d9c00cf052d0033c07bc00cf02bb0033c126400cf01b70033c0da400cf03490033c128400cf04430033c01ac00cf03450033c056400cf04d90033c133c00cf04c30033c12f400cf04ef0033c13cc00cf04b90033c1d4c00cf06ed0033c127c00cf040d0251400d6108600358025800d6001e00358010800d6096e0035815b800d6056a00358016800d6051a0035837d800d607be003581f4800d6094e00358265800d609aa0035833c800d60a0a003581db800d60736003581b3800d6066e00358259800d605ea00358250800d60886003580d7800d609be003581a2800d6096a0035826c800d6099e00358261800d6097a00358277800d609720035824f800d6006a006782098019e00ce007383b0801ce024e007380b3801ce00d600738262801ce0f7e00738137801ce08da007383e0801ce09e600738112801ce03d2007380f6801ce065600738266801ce09a600738083801ce007600738307801ce0bca00738308801ce06a200738154801ce029600738203801ce06ba05168035c0f7c00d703e90035c110c00d703450035c136400d704cf0035c130c00d704bd0035c0a3400d704a70035c0adc00d703b70035c0ad400d703670035c14b400d701ef0035c079c00d701eb0035c0aec00d704f30035c133400d704d30035c126400d7075300e24019e096e0067815b8019e0736006781ef8019e10860067815a8019e035e0067801a8019e0826006783748019e04e2006782598019e0886006781a28019e09b2006782678019e066e006780168019e051a0067837d8019e076e006781f48019e0fca006783ab8019e08fa006781378019e08720067829f8019e098a0067834d8019e0ea6075a801ac12dc006b02b7001ac0edc006b02b5001ac0d9c006b03df001ac0fa4006b04b3001ac110c006b0345001ac1364006b04cf001ac130c006b04bd001ac13bc006b04b9001ac127c006b04a3001ac00d400cf01210033c194400cf040d0033c103c00cf04f30033c07bc060d0035825b800d607be003581f4800d6096600358221800d6068a0035826c800d6099e00358261800d6097a00358253800d609960035826a800d6066e00358250800d609be0035825a800d6051a0035837d800d6056e003581db800d6056a003581b3800d6036e0035808d800d6057600358028800d6008e0035829d800d60a5a003583ee800d609e6003583a281ef20043028d0010c1bec004304b70010c0f7c004303e90010c129c004304cb0010c1354004302b70010c0edc004302b50010c0d9c0043010f0010c0434004306a70010c0d24004304430010c0d14004304af0010c1364004304cf0010c130c0043044b0010c1314004304bd0010c06bc004301ef0010c13bc004304f30010c12e4004306670010c1d4c0043049f0010c1284004304df0010c12d4004307490010c128c0043040d0010c1be40043002703764003e0096000f84218003e0df6000f825b8003e056e000f81db8003e0736000f815a8003e06ce000f833c8003e07be000f823f8003e001e00218364800860d8e0021835f8008609de002182678008609720021826c80086093e002181a2800860886002181a480086096600218214800860a120021827c8008602e600218010800d6009a0035801a8019e050a00678033801ae0e56006b835e801ae07b6006b8200801ae0dd6006b8316801ae095a006b8035801ce07020073840d801ce093200738096801ce05760073803f801ce10ae00738216813ca00d704b70035c1afc00d704cf0035c08cc00d704ab0035c08c400d704db0035c1b1c00d704d90035c0d1400d707650035c1bec00d7047f0035c05cc00d702b70035c0edc00d702b50035c0d9c00d706c90035c13bc00d7028d0035c0f7c00d700710035c13cc00d708570035c07dc00d701f50035c01ac00e702bb0039c12a400e704d10039c057c00e701c5024c401c60d8e0071835f801c6099e0071826c801c6068a007183b2801c6009a0071815b801c6076e0071815a801c606ce00718364801c609de0071825c801c6093e00718216801c606ca007180b1801fa00d706fb0035c11fc00d701730035c133c00d704d90035c0d1400d704430035c0d2400d704290035c0a3400d704b70035c0f7c00d708570035c07dc00d701f50035c0aec00d704a90035c134400d704970035c126400d701c50035c05a400d7016b0035c01ac00e306870038c01ec00e301350038c03dc00e305eb0038c183400e300830038c03340891006b823f801ae02e6006b8042801ae028a006b8081801ae0bd6006b82f4801ae00f2006b806c81122009b02b70026c0ad4009b03f90026c06bc05d1) (ReplayFast.packedGroup 3 0x7b817e801ee099e007b8111801ee044e007b826d801ee0956007b80838000a00e700470039c059c00e701250039c048400e704b70039c0f7c00e702b70039c0e6c00e704150039c0ad400e7002d0039c0a0400e7028d0039c1bec00e703e90039c131c00e704c10039c0edc00e703670039c14b400e701ef0039c079c00e701eb0039c0aec00e704970039c126400e703cd0039c116400e703690039c014400e704bd0039c130c00e704cf0039c134400e704a90039c136400e701c50039c0d1400e702a10039c1d9400e704790039c12b400e702230039c089c00e704db0039c12ac00e701070039c019c00e704f50039c0af400e7000303324019e01c60067807382012000704b90001c127c0007))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3e90041c130c010704c90041c133c010704d10041c12a4010700ef0041c13640107003b0041c183c010703450041c110c010703490041c1844010702a90041c04040107014b0041c145c010705db0041c0ddc0107036f0402401ee0df6007b825b801ee07d2007b81ef801ee0972007b824f801ee0946007b8207801ee08ca007b8262801ee0606) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x53b0041c0aec010704990041c0da4010701ed0041c07a4010701670041c049c010702b70041c0ad40107002d0041c0a34010706fb0041c19e4010705050041c0e6c0107) (ReplayFast.packedGroup 0 0x10704b70041c0f7c0107))))))
def a6 : List (Nat × Nat) := [(1,0x5a6096044012006c028013409203b01800b404000f), (7,0x1fc0f00600140050020), (16,0x3c01820bf03f81bc0c005001800b4050020), (26,0x1fc0f007002000fe05001800b4050020), (35,0x17007803841820bf04802000fe06e02800c005a020), (38,0xd28394058028), (40,0x5d00d2844013c09002800c005a020), (51,0x6b103f817c0a801f), (53,0xddc1a50bf030417e0af04001fc0dc064), (56,0x34a0e106882fc15e09104001fc0dc06402780b005001f), (57,0xf0070830417e0af04802000fe06e02800c005a020), (61,0xb4c12c08803c01c20d105d02b812005001800b404000f), (65,0x2fc85c41e00c105f82b813e08003f81b806002d)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4b90046c0214011b049f0046c128c011b00570046c103c0d01008381468020e0df60083825b8020e07be008381f48020e094e008382658020e09aa0083815b8020e076e0083815a8020e06ce008382968020e03de0083815d8020e08820083824b8020e0932008381b48020e0e66008382508020e0852008381a48020e0886008383a98020e068a0083826c8020e099e008382618020e097a008382778020e00a20083825c8020e004e0083824f8020e09460083820681bb2008f06fb0023c05bc008f016d0023c0a34008f04b70023c0f7c008f03e90023c129c008f04cb0023c1354008f02b70023c0edc008f039b0023c0ad4008f03670023c0cdc008f04b30023c0cf4008f033b0023c1284008f04430023c1a54008f04df0023c0d14008f02bb0023c12d4008f04d90023c14ec008f052d0023c133c008f04410023c0c1c008f04c30023c1d4c008f04bd0023c13bc008f04b90023c127c008f046d0023c19fc008f00590376400d6108600358025800d6001e00358010800d6050200358146800d6096e0035833c800d60a0a0035815b800d60736003581f4800d607be0035815a800d6006a004780238020e011a0083804b8020e024e008380b38020e01520083825e8020e08c6008382618020e09920083804180336035e00cd8267803360e9200cd826c80336095a00cd81a2803360d3200cd822180336069200cd800a803360bce00cd82ef80336007e00cd81c581842002b03df000ac0fa4002b04c7000ac1304002b02b7000ac0edc002b02b5000ac0d9c002b00150066c10fc019b04f50066c12e4093d00a9804b802a6024e00a98046802a6006a00a98421802a6009600a98007802a6004200a9837d802a6096e00a9815b802a6076e00a9815a802a606ce00a98277802a6097200a9824f802a6015200cd80d780336079a00cd822580336097e00cd817580336092e00cd80418033609e600cd823681ada015304b70054c0adc015303b70054c0ad4015303670054c13bc015306670054c04b4015301230054c210c015300470054c0a040153028d0054c19e4015307490054c02a4019b04f30066c1c5c019b07790066c1e0c019b05cb0066c1754019b05d90066c0dec0fa500a9825b802a60dd200a983a4802a607be00a98140802a6056e00a981db802a60ade00a9825c802a6093e00a98333802a602ce00a98096802a6024e00a9815a802a6005a00a98146802a607d200a98253802a6073600a980f4802a603da00a9823e802a6046200a98055802a6015200cd82f38033600fe00cd801d81332015703e90055c0f7c015704c50055c0c0c015700ef0055c0394015700e10396402a6024e00a9837d802a6096e00a981ef802a607d200a98253802a6099600a9826a802a60cf200a98282802a6056e00a981cd802a6087e00a98257802a6062e00a98188802a6064e00a98221802a6007600a98307802a6020e00a981a4802a60bca00a98308802a606a200a98154802a6029600a98203802a606ba0516804bc210c012f000f004bc012c012f0021004bc00d4012f0047004bc09c4012f0281004bc1bec012f04b7004bc19e4012f0505004bc0adc012f03b7004bc0e6c012f03e9004bc0f7c012f0471004bc046c012f02a7004bc0aac012f0107004bc0404012f0105004bc02a4012f056f004bc1ba4012f00970055c12f4015704c30055c133c015704d90055c136c015703450055c18f4015704430055c12ac015703490055c03cc0c2100a9825b802a607be00a9815b802a6073600a9820a802a6050200a9837d802a6056a00a980d7802a6079e00a98228802a6089600a98355802a60cd200a982f0802a6028200a98125802a6099e00a98079802a604c600a98234802a60ab600a9811f812aa012f04b7004bc0adc012f03b7004bc0ad4012f0367004bc210c012f004b004bc003c012f0021004bc00d4012f0047004bc0254012f04f3004bc0f7c012f03e9004bc129c012f04cb004bc1354012f04ef004bc199c012f04a1004bc137c012f06fb004bc046c012f0105004bc0234012f039b004bc1054012f002d004bc0a04012f03f7004bc0a34012f056f004bc1d24012f06e9004bc13dc012f0717004bc1de4012f07d7004bc1e0c012f075b004bc0d24012f0429004bc1a5c012f0661004bc1ebc012f01d502a440256096e009581ef80256056e009581cd80256082a0095829d8025608420095815d80256092e0095803980256079a0095822c811e2011b08430046c003c011b004b0046c0084011b00350046c011c011b04b70046c0f7c011b02b70046c0e6c011b04150046c0ad4011b002d0046c0a34011b03e90046c0734011b052d0046c07bc011b01e70046c07ac011b02bb0046c125c011b04990046c0f34011b03690046c1d24011b07570046c08c4011b02330046c01cc011b01670046c0234012b04bd004ac130c012b04cf004ac1344012b04a9004ac1364012b01c5004ac0d14012b076502564023602ce008d81b4802361086008d814680236096e008d815b80236076e008d815a8023606ce008d82778023609e6008d825c802360e2e008d824f8023600f6008d838481c1a00f7042d003dc1cd400f701c50188401ce02aa007380db801ce068a007381a48110a008f028d0023c1bec008f04b70023c0adc008f03b70023c0ad4008f03670023c0f7c008f03e90023c131c008f04c10023c13c4008f04bb0023c0e6c008f00470039c048400e701270039c01cc00f7007b0046c0144011b04bd0046c130c011b04c90046c133c011b04d90046c0d14011b04430046c0d24011b00850046c13d4011b071f0046c1c24011b067f0046c0fc4093d0085825c80216093e0085825180216081e0650803dc01cc00f70047003dc049400f70121003dc12dc00f703df003dc0adc00f7039b003dc105400f703b7003dc0ad400f70367003dc07a400f7053b003dc108400f702bb003dc125c00f703cd003dc116400f70479003dc020c00f704bd003dc13bc00f704b9003dc01ec010b049f0042c19440945) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x670054c1f0c015305cb0054c12b4015304230054c1184015302730054c1984015306670054c0f7c015302b70054c0e6c015304150054c0fdc0153077b0054c0754015305490054c06f4015301bf0054c1e4c0153045b0054c1564015304e90054c08dc0153001b02584025e07be009781f48025e094e009782658025e09aa009783338025e0942009783a981bb2011b04b70046c0adc011b02b50046c00b4011b06fb0046c0f7c011b03e90046c129c011b04cb0046c1354011b03b70046c0d9c011b04970046c1264011b03cd0046c0da4011b07330046c1284011b04290046c137c011b03490046c13dc011b04430046c0d14011b04d90046c133c011b04c30046c1314011b04bd0046c13bc011b) (ReplayFast.packedGroup 2 0x54c12dc015302b70054c0edc015302b50054c0d9c015303df0054c0fa4015304c70054c1304015304f10054c12ec0153071f0054c0a04015306fb0054c0e6c015304ef0054c0144015304b90054c199c015300270054c015c0153049f0054c025c015303490054c10a40153071b0054c19fc015306630054c133c015304d90054c0d140153))))
def a7 : List (Nat × Nat) := [(10,0x1a504f013c05e00f), (26,0xfe07802000fe05001800b4050020), (35,0x3c01c00c105f82040fe06e03000c005a020), (57,0x6c82e00f0068824410006e030014006002d), (61,0x155034a17e06702e816c08003f81d40dc06402f00f803e00f), (65,0x3c01820bf057824010207f02800c005a020), (66,0x2d3044012005001800bc05a020), (70,0xd903c015c09004081fc0dc05001f00c005a020), (74,0x17007803841820bf04f824410006e030014006002d), (75,0x6ee2d3069423c07f01f008003e00e), (84,0x17402000f0070830415c09e04801fc0f8078037014007c03001680a004001f), (85,0xd285f819c0c105f82b813e08003f81b80c802e)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4ef0023c12e4008f00970023c127c008f07370023c08a4008f02250023c0c8c008f032b0023c03dc008f00f30023c0cec008f06870023c13fc008f06110023c0754008f01450023c17a4008f03c70023c06cc008f05d70023c0364008f00d10023c1464008f05610023c0d64008f04490023c1fa4008f00a30023c09a4008f04070023c0324008f035302e7400d6009600358007800d60df600358006800d600c600358010800d6096e0035815a800d6009200358021800d600a60035815b800d6005a00358421800d6051a003581db800d606ce003581ef800d607d200358263800d6098200358278800d60976003581cd800d6059e003583dd800d6057e00358251800d6094a00358166800d6082a00358296800d603de003580f3800d603d6003580d7800d609720035822e800d605760035815e800d6058600358277800d6092e0035824c800d6097a0035822c800d6098600358267800d609b2003581a2800d600ce003580e2800d602b2003580b3800d608e20035801a8011e0baa004783158011e004a0406801ac0574006b016b001ac12dc006b03df001ac0fa4006b02b7001ac0edc006b02b5001ac0d9c006b04a3001ac12e4006b04ef001ac12f4006b04c3001ac133c006b04d9001ac0d14006b0443001ac0d24006b0429001ac1264006b0497001ac1174006b02cd001ac131c006b04c1001ac13c4006b04bb001ac1294006b02cf001ac00b4006b06fb001ac19e4006b0505001ac0e6c006b026f001ac1c3c006b042d001ac0ff4006b0423001ac188c006b0223001ac089c006b02c9001ac0b1c006b00f7001ac03cc006b02d1001ac1a1c006b04ff001ac1844006b0695001ac0514006b05e9001ac0f1c006b052f001ac175c006b029f001ac0344006b0519001ac09d4006b04e3001ac0a4c0b110021837d80086096e002181ef8008607d2002182538008609960021826a80086056e002181db80086056a002181b380086021a002183538008606920021822180086068a002182578008609b2002182678008609860021822580086097a002180d78008609de0021825c800860cce00218251800860942002183a480086096a04de8006c12dc001b02b70006c0ad4001b002d0006c0a04001b000f0006c012c001b08430006c0a34001b06fb0006c0084001b00350006c0acc001b016d0006c05bc001b00470006c0034011b001b0046c0044011b00130046c1104011b00750046c133c011b04d90046c0d14011b04430046c0d24011b04290046c198c011b06610046c1a54011b02bb0046c020c011b03cb0046c0f24011b03cd0046c1804011b054b0046c077c011b01dd02a74020e0cc2008381ef8020e056e008381cd8020e082a008381fb8020e076e008382b78020e0dd2008383bd8020e03aa0548803ac0f7c00eb02b7003ac0e6c00eb0415003ac0fdc00eb03e9003ac129c00eb04cb003ac135400eb03b7003ac0ad400eb0367003ac130c00eb044b003ac131400eb04bd003ac06bc00eb01cf003ac13bc00eb0749003ac199c00eb0717003ac128400eb0747003ac198c00eb0661003ac1dec00eb01d502a44004e096e001381ef8004e056e001381cd8004e082a001381598004e051a0013837d8004e07d2001382538004e09960013826a8004e056a001381b38004e0cf20013829d8004e08420013815d8004e0d820013824b8004e0932001381e68004e08f2001381b48004e0e66001383a48004e0462001382508004e08520013826f8004e0692001382218004e068a001382578004e09b20013826b8004e09ba001383698004e099e0013831d8004e098a0013805781ca2002304b70008c0f7c002302b70008c0e6c002304150008c0acc0023026f0008c0044002702bb0009c14ec002704410009c1de4002702970009c1d140027022b0009c0f0c002703c50009c16540c450011837d8004602de001180b680046096e001181ef8004607d2001182538004609960011826a80046056a001181b3800460cf20011815b80046092e0011824c80046079a00118399800460bde001183a4800460852001181a4800460886001181a280046095e0011826c80046099e001182628004600260011800881472003704b7000dc0f7c003702b7000dc0e6c00370415000dc210c0037028d000dc1bec003703e9000dc129c003704cb000dc1354003703b7000dc0ad400370367000dc19e4003701cd000dc14b4003701ef000dc0aec00370441000dc125c00370499000dc0f3400370369000dc1ccc00370757000dc1d2400370429000dc08c400370233000dc1c5c00370349000dc110c00370345000dc12bc003707f7000dc1364003704d7000dc1374003704cf000dc18ec003704c3000dc02b4003704bd000dc13bc012d000d825b8003607be000d815b800360736000d820a800360df6000d80b78003602da000d8159800360502000d81fb80036051a000d81db80036056a000d81b38003607d2000d8263800360982000d8278800360976000d833c800360106000d8046800360572000d815d800360a76000d8220800360e3e000d805480036097a000d8231800360986000d826480036099e000d826c80036068a000d8221800360692000d8214800360cc6000d8330800360ef6000d80ea800360a92000d80de80036037e000d83c9800360036000d824f80036094a000d81f8800360c8e000d8006801d600ce00758013801d600ae007582e5801d60bce007582ef801d600760075803a8038606aa00e1828d815f2003704cf000dc136400370345000dc1bec003704b7000dc0adc003703b7000dc0ad400370367000dc0f7c003703e9000dc131c003704c1000dc13c4003706b7000dc016400370057000dc0034003704a3000dc0b3400370067000dc172c00370273000dc116c003704eb000dc18940037001b0402400360502000d837d80036096e000d8332800360b76000d825580036001a00e1811e8038609b600e181168156a019b06fb0066c12dc019b04b90066c0214019b049f0066c015c0d6d) (ReplayFast.packedGroup 3 0x8d80d9802360bae008d806c8023601a2008d828c802360ac2008d81ac802360892008d8402802360146008d813480236080e008d80648023606a605ce8023c12dc008f02b70023c0e6c008f03df0023c104c008f02b50023c00b4008f028d0023c1bec008f03e90023c129c008f04cb0023c1354008f06790023c1414008f03b70023c0d9c008f03370023c12cc008f02f50023c0c1c008f04a10023c110c008f006b0023c06bc008f052d0023c07bc008f01e70023c1d5c008f04df0023c0d14008f01610023c0564008f016b0023c059c008f015d0023c0aec008f02e30023c0c64008f04b50023c1364008f04710023c125c008f04990023c10a4008f04cf0023c0a9c008f04c30023c12f4008f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7b81cd801ee06ce007b8277801ee09e6007b825c801ee0e2e007b83fb801ee0e6a007b83ae801ee093e007b8221801ee00f6008d8216802360692008d80b08023602d6008d80b38023602ba008d818f802360852008d82388023601ee008d807980236054e008d8330802360d0e008d827f802360c22008d80ea80236028a008d82f480236078e) (ReplayFast.packedGroup 1 0x1ee096e007b81ef801ee0502007b815b801ee076e007b81e6801ee0ade007b81b4801ee056a007b8016801ee0df6007b833c801ee0a0a))))
def a8 : List (Nat × Nat) := [(6,0x7f03c00fe05001800b4050020), (8,0x7f03c01c20c105f82b812208103f81900c000f), (9,0xf0070830417e0ae04f824410207f03700c005a00e), (13,0x1fc0f0070830415e09104081fc0dc020), (16,0x7803040fe06f03000b4050010), (26,0xfe078024010007f02800b4050020), (35,0x1e00e006082fc16009104001fc0dc06c030014007802e01680a8050020), (58,0xc441a508003f81c20c105702440f807803700f806002d014008003e00e), (61,0x2e803f81ea0f006703301900c105d02d81600af04f02000fe07503701b00a003e01e00b405400f), (65,0xe821a508003f41c80e106082b0122078), (102,0x6232d306cc1e0090037014006002f016808003e00e)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8430013c0a34004f06fb0013c0734004f01ef0013c079c004f02e70013c0144004f031b0013c1034004f00270020c0154008301210020c1bbc008303350020c0ff4008304370020c188c008302230020c089c0083032d0020c1224008303250020c041c0083011d0020c03f4008300f30020c0d04008306a10020c0754008300410024c15240093028b02f14000605aa0001815980006096e0001815b80006076e0001815a8000606ce000181ef8000607d20001833c8000609f200018284800060852000181a4800060886000181a28000609b2000182678000609860001825e8000609de0001825c80006093e000181cd80006067e0001820a80006094e000182658000609aa0001819c8000609420001842180006051a0001837d80006055a000183418000610760001808880006061a0001819a8000603de000180f380006086e000183118000605ce000180288000606360001811180006044e0001820680006014e0001804d80006004e0001819680006064a000183768000600be000183f48000606da000181b88000606d6000182e6800060ba60001800080126004a0406800fc12dc003f02b7000fc0edc003f02b5000fc0d9c003f03df000fc0fa4003f0679000fc13e4003f0509000fc10a4003f0349000fc110c003f0345000fc1364003f04cf000fc130c003f04bd000fc13bc003f04b9000fc127c003f01af000fc00b4003f04a7000fc132c003f04d5000fc0ce4003f04a1000fc137c003f04f7000fc0cfc003f0843000fc0a34003f06fb000fc007c009301cf0024c1d24009303350024c20ec009300470024c0c340093043f0024c1a04009300590024c049c009306ef0024c025405cd0047819f8011e0e92004781468011e056e004781db8011e0736004780f78011e07b600478173800860e2e0714800fc12dc003f02b7000fc0edc003f02b5000fc0d9c003f03df000fc0fa4003f0679000fc13e4003f0509000fc10a4003f0349000fc110c003f0345000fc1364003f04cf000fc130c003f04bd000fc13bc003f04b9000fc127c003f002d000fc129c003f04cb000fc1354003f0339000fc1284003f04df000fc13dc003f0843000fc0a34003f06fb000fc0e6c003f02d5000fc007c004308510010c0b9c004300510010c1034004300270010c0484004306ed0010c01bc0043060b0010c0a84004307170010c0d040043032d0010c088c0bf5001f816a8007e096e001f81ef8007e07d2001f833c8007e09f2001f82848007e0852001f81a48007e0886001f81a28007e09b2001f82678007e0986001f825e8007e056e001f815a8007e005a001f82538007e0996001f826a8007e0672001f82508007e09be001f827b8007e0502001f84218007e0df6001f81db8007e0736001f81568007e0d06001f841d8007e061a001f819a8007e0a5a001f80f78007e0846001f821b8007e0576001f80288007e0f32001f824c8007e014e001f802a8007e0242001f81118007e044e001f81968007e0912001f81928007e020e001f808b8007e0706001f807b8007e0d42001f81a08007e072a001f81cb8007e0d2a001f830e8007e0bc6001f80a880d0a001b02810006c12dc001b000f0006c0fdc001b004b0006c210c001b06fb0006c0adc001b039b0006c0f7c001b000d000fc0a14003f005d000fc018c003f0021000fc007c008f02b30023c05b4008f016f0023c00d4008f04130023c010c008f001b0023c1184008f030b0023c0c24008f01d50023c1cec0a91004381ef8010e060e0043819e8010e0676004382968010e05760694801ac0fdc006b02b7001ac0e6c006b03df001ac0b3c006b02bf001ac1ec4006b02d1001ac1054006b01d502a44007e0096001f80078007e0df6001f80068007e00c6001f80108007e096e001f815a8007e0092001f80218007e00a6001f802e8007e050a001f815b8007e005a001f81408007e1086001f81468007e07d2001f81ef8007e006a001f80238007e00f6001f83c38007e08c2001f81828007e086a001f82648007e099e001f80d78007e093e001f825e8007e09b2001f83a48007e068a001f82568007e0eca001f80548007e0192001f816c8007e0e12001f82388007e015a001f835d8007e0fe6001f82ec8007e0b8a001f804f8007e0142001f80ac8007e0e5a001f82038007e003e05ca8056c02b401a30163034240326099e00c9826c80326068a00c9815b80326056a00c980d7803260e9200c98256803260eca00c981db80326073600c981ef8032608fa00c980778032602c6007e8054c12dc015307490054c0adc0153039b0054c0f7c015304130054c0a34015303b70054c0ad4015303670054c09bc015307790054c18b4015304f30054c08c4015302330054c07a4015301ed0054c14ec015302bb0054c125c0153008d024c401ee096e007b815b801ee0736007b81ef801ee0826007b815a801ee005a007b8421801ee051a007b81db801ee06ce007b81f4801ee0a5a007b80f7801ee03ce007b80f5801ee0576007b824b801ee0932007b81e6801ee06d2007b83a4801ee0eae007b8118801ee0466007b8046801ee0986007b825e801ee09de007b8279801ee00f600a9825c802a60e2e00a9824f802a6013a00a98051802a600fe00a98056802a602c606848051c0f7c014703e90051c129c014704d30051c1334014701c50051c0564014705d50051c18ac0147002502034027606d2009d81ef8027607d2009d8253802760996009d826a80276056a009d81b3802760cf2009d81a280276095e009d826c8027609ae009d826e8027609a6009d8266802760c76009d80b180712011b03690046c12dc011b02b70046c0f34011b02b50046c00b4011b06fb0046c19e4011b05050046c0e6c011b03df0046c133c011b04a90046c1344011b04d90046c136c011b04ab0046c0d14011b04ad0046c110c011b07650046c0d24011b01c50046c10a4011b01670046c11c4011b00f70046c03cc011b06870046c13fc011b06110046c0514011b03c70046c02740a31) (ReplayFast.packedGroup 4 0x49f0000c06bc0003002d0000c129c000304cb0000c1354000303390000c1284000304df0000c13dc0003039b0000c0cfc000304150000c0fdc000308430000c0a34000306fb0000c007c000302b30000c0004004f01cf0013c1d24004f03350013c20ec004f00470013c0c34004f06f70013c10fc004f00590013c016c004f01270013c1bbc004f02e70013c1084004f047d0013c1b04004f02310013c0c94004f032d0013c041c004f011d0013c03f4004f00f30013c0d04004f06a10013c0754004f06770013c0a2c0a910001800f80006096e0001815b80006076e0001815a8000606ce000181ef8000607d20001833c8000609f200018284800060852000181a4800060886000181a28000609b2000182678000609860001825e8000609de0001825c80006093e000180d780006005a000182538000609960001826a800060672000182508000609be0001827b800061086000181468000605aa000180008009e004e0041818680106010a004182078010600ae06808013c12dc004f02b70013c0ad4004f01af0013c00b4004f03df0013c0fa4004f04a70013c132c004f04d50013c0ce4004f04a10013c137c004f04f70013c007c004f00010013c0b54004f02b30013c0edc004f03670013c19e4004f04f90013c1424004f04290013c0d24004f04430013c0d14004f04d90013c133c004f04c30013c12f4004f04ef0013c12e4004f049f0013c0e6c004f033f0013c1054004f02810013c0fdc004f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x3670000c0f7c000303e90000c19e4000304f90000c1424000304290000c0d24000304430000c0d14000304d90000c133c000304c30000c12f4000304ef0000c12e40003) (ReplayFast.packedGroup 0 0x304b70000c0adc000303b70000c0ad40003))))
def a9 : List (Nat × Nat) := [(0,0x1fc0f006082a40fc06002800c005a020), (6,0x3f81e007f02800b4050020), (16,0x1a507f039019c0b004882380fc06e03000f804001f), (26,0x34a10006082c012007c03c0180050010), (33,0xd283801820bf03e01e00c002e), (35,0xd283f81c80c105f82c015e09103f01b80c0020), (70,0x62307a83c019c0cc06402e816c08003f81d40dc06c02800f805a02a), (78,0x1ac034a0ce06603201740b604001fc0ea06e032017807c00e), (81,0x1978aa81a505d02d810007f03a81b80c805e01f008003e00e), (84,0xc465d007803901c20c105f82c015c09104001fc0dc06c02800b405400f), (86,0xd6214f04001fc0dc05401f008003e00e), (100,0x188c34a0e106082fc1600a904f824410007f03701900a800e)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2c70006c1a9c001b08070006c06bc001b04b90006c13bc001b04bd0006c130c001b04cf0006c1364001b03450006c0034004b015f0012c1714004b05c70012c003c004b08110012c0ff4004b041f0012c1c940f59000f81ef8003e07d2000f815b8003e076e000f815a8003e06ce000f82518003e0972000f82778003e097a000f82618003e099e000f826c8003e068a000f81668003e0cf2000f82828003e0736000f830c8003e083e000f815e8003e1066000f84138003e09c6000f809b8003e041e000f827f8003e03fe03fe8006c12dc001b06fb0006c0a8c001b06c50006c1a9c001b00c30006c211c001b047f0006c05cc001b02810006c2034001b077301684000610860001837d80006096e0001815b80006076e000181cd800060cf2000181ef800060096000180078000607ee00018000800360d7e000d802680036099e000d826c80036068a000d8221800360692000d8259800360852000d820a800360a12000d827c80036001a0025814280096004a005381598014e02da005380b78014e0cc6005383308014e0d2a0053815d8014e0a5a005383dd8014e0106005380f08014e0a92005380eb8014e0832005381278193a004b000d0012c0a14004b04b70012c0134004b00890012c1afc004b04cf0012c1364004b03450012c0adc004b03b70012c0ad4004b03670012c1b24004b04ef0012c12e4004b049f0012c1b1c004b028d0012c009400a707490029c007c00a704ad0029c013c00a707650029c10fc00a700490029c13cc00a707090029c02b400a7081b036140126099e0049826c80126068a004983a480126095a004983b28012607be0049815b8012607360049820a80126051a004981db80126056a004982188012603d2004980f6801260a76004983168012609a2004982548012605760049803f801260932004980b180126070201c48012c12dc004b004d0012c0224004b06bf0012c133c004b04d90012c0d14004b02b70012c0edc004b02b50012c0d9c004b06c90012c13bc004b04b90012c127c004b06c70012c0a34004b03df0012c1af4004b07bb0012c14b4004b01ef0012c079c004b01eb0012c0aec004b04f30012c1344004b04990012c019c004b040d0012c0e04004b03650012c0564004b05d50012c18ac004b0025020340036096e000d81ef80036056e000d81cd80036082a000d835f80036099e000d826c80036068a000d8221800360692000d821480036009a000d81fb800360df6000d81db80036001a00498374801260092005381598014e02da005380b78014e0cc6005383308014e0106005380f08014e0a92005380eb8014e0832005381278193a009304b70024c1b1c009306bf0024c133c009304d90024c0d140093004d0024c0034009307490024c12b4009307650024c0224009304430024c0d24009302b70024c0edc009302b50024c0d9c009306c90024c13bc009304b90024c127c0093028d0024c0e6c0093001f0024c013c0093043f0024c01040093007f0024c1b0c009307e50024c206c009304310024c1c2409e5004180968010602c6025a800fc1afc003f04cf000fc1364003f004d000fc1d24003f04ad000fc1ba4003f03df000fc0adc003f039b000fc1054003f06c9000fc0edc003f02b5000fc0d9c003f052d000fc07bc003f0757000fc0aec003f04f3000fc1264003f0381003840036096e000d8026800360112000d835f80036099e000d826c80036068a000d8221800360692000d821480036056e000d81db80036056a000d81b3800360d92000d8277800360972000d824f800360d8e000d8146800360df6000d81ef800360d7a000d80068007e02da001f80b78007e0cc6001f83308007e0d2a001f815d8007e0a76001f82968007e0882001f80278007e00ce001f82068007e0c86001f82e58007e0baa001f83178007e00ae001f82f38007e0bbe001f81af8007e06aa04068006c12dc001b06bd0006c0134001b00890006c1afc001b04cf0006c1364001b03450006c0adc001b03b70006c0ad4001b03670006c1b24001b04ef0006c12e4001b049f0006c1b1c001b028d0006c0034003f004f000fc103c003f0643000fc007c008304f30020c019c008306850020c17540083015703174007e096e001f80268007e0112001f815b8007e076e001f815a8007e06ce001f83648007e09de001f825c8007e093e001f81468007e0d8e001f835f8007e001a001f80278007e081e001f83458007e1036001f81ef8007e0736001f820a8007e099e001f826c8007e068a001f829d8007e0842001f815d8007e092e001f824c8007e08b2001f823c8007e003e004180138010605e2004183b2801060d86004180b1803ba004f02230013c089c004f02ef0013c1e9c05d9001f825b8007e07be001f815b8007e0736001f820a8007e009a001f822c8007e08f2001f837d8007e076e001f815a8007e06ce001f83648007e09de001f825c8007e093e001f82078007e0d16001f808d8007e0d7e001f82678007e09b2001f81a28007e0886001f81a48007e0852001f80d68007e003e0027817d8009e0f6a002783db81a1a003f04b7000fc1afc003f04cf000fc1364003f0345000fc110c003f0349000fc10a4003f004d000fc1bec003f0223000fc2054003f079d034340036099e000d826c80036068a000d8221800360692000d825b80036056e000d81db80036056a000d81b38003609de000d825c80036093e000d81468003603de000d80f58003609e6000d82548003600ce000d8206800360e12000d812d8003602b2000d80ab8195a0003000f0000c012c000308430000c1bec000304b70000c0f7c000303e90000c129c000304cb0000c1354000306790000c0adc000302b50000c00b40003000d0000c13e4000303390000c0cfc000302f70000c1424000304a10000c06bc000304290000c137c000303490000c13dc000304430000c0d14000304d90000c133c00030001000fc0a14003f0063000fc1e1c003f02d5000fc011c003f0749000fc20ec0669) (ReplayFast.packedGroup 3 0x3a70025c0ea40dcd0025837d80096096e002581ef8009607d2002582538009609960025826a80096056e002581db8009607360025815a80096055a00258087800960d4e002581a4800960886002581a280096095e0025826c8009609ae0025826e80096100e002582678009608960025826280096035e002580c4800960bfe0025831a800960ae2002581d780096031e002582348009607ce002581d380096075206e68006c1bec001b00bf0006c02ec001b00c30006c0a8c001b047f0006c05cc001b04b70006c0adc001b02b50006c00b4001b02990006c19e4001b05050006c0edc001b03670006c0fa4001b03df0006c1b14001b07fb0006c211c001b02bf0006c128c001b02cd0006c0b24001b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x53826e8014e0312005382b88014e075e005380c78014e08d2005381f38014e074e005381d481b9a009702b70025c0e6c009703df0025c0edc009703db0025c17fc0097062d0025c0fa4009704a70025c132c009704d50025c0d14009704af0025c135c009704dd0025c0ff4009701890025c15c4009703af0025c063c009704690025c0f9c0097) (ReplayFast.packedGroup 1 0x53815b8014e076e005381fe8014e0736005381ef8014e07b6005382ff8014e0c5a005381f48014e094e005382658014e09ae))))
def a10 : List (Nat × Nat) := [(0,0xfe0780140050020), (6,0x3c018009003f81840a203e01800b4050020), (7,0x1c0c34a17e07703901a00cf066832412008e04001fc0f6077037019007c010), (15,0x6941c20c105f82bc12208003f81b8058028), (18,0x78034018009103f81bc09c04c02400b4050010), (19,0x17007803841a20cf05402000fe06e02800c0050011), (32,0x1c0c29e0f004001fc0dc05e02800f8060028), (36,0xc461a507203841820bf058027c12208003f81b80a800e), (37,0xd601a5072034015e0a90488138098048), (41,0xd381a5072034019e0af0548244098048)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x41b0038c097400e3025f0038c069c00e305890038c154c00e305970038c185400e3021f0038c0e740b010055821080156056e005581cd8015607be0055820480156047e005582fe8015608ee055c8025c1bec0097047f0025c05cc009704b70025c0adc009703b70025c201c009703fd0025c1e64009704230025c107c009704b30025c1e3405c50025814c800960df60025825b80096056e00258156800960d4e002583b7800960d8a0025840380096084607988006c0004001b02990006c210c001b028d0006c1bec001b04b70006c0adc001b03b70006c0e6c001b02b50006c02d4001b00bb0006c02fc001b000d0012c0094009701af0025c0f24009703cf0025c1144009702f10025c0bb4009705f70025c0f9c0097018f0025c084c090d002580008009605320025837d80096016a002580618009601760025805f8009610860025814680096001a002580128012e0546004b823f8012e02e6004b81408012e096e004b815b8012e076e004b81cd8012e056a004b81b38012e07d2004b81ef8012e0ade004b8025801560d660055803880156012a00558233801560d6a0055820180156065e0055818f8015609b2005580c480156099e005582618015600aa009b825e8026e05be009b82778026e08f6009b823e8026e10be009b82398026e0376009b80af8026e0326009b80c78026e0b8e009b82348026e07ce009b80cc8026e0abe009b81208026e0476009b81998026e026604b0804ac0004012b0299004ac1bec012b00b5004ac02ec012b00bf004ac210c012b028d004ac0034012b00c3004ac0094012b04b7004ac0f7c012b0281004ac0adc012b03b7004ac15bc012b004b004ac01c4012b039b004ac026c012b047d004ac1bec012b06b3004ac12dc012b02b7004ac0f7c012b0281004ac0edc012b056f004ac0e6c012b047b004ac11cc012b041f004ac06f4012b01bf004ac0254013f048b004fc0c74013f05f7004fc15dc013f03e7004fc0634013f039f004fc16c408d10095825b8025607be0095814080256056e009581db802560ade009580da802560df6009583598025607360095823d8025608e60095804a8027e0326009f80c78027e08d2009f81f38027e033205f8804dc000401370299004dc1bec013700b5004dc02ec013700bf004dc210c0137028d004dc0034013700c3004dc0094013704b7004dc0f7c01370281004dc0adc013703b7004dc15bc0137004b004dc01c401370443004dc0d2401370429004dc11fc01370173004dc0ad40137002d004dc15340137058f004dc0a1c01370289004dc0f84013707f5004dc125c01370499004dc203c0137009b004fc1da4013f0129004fc057c013f05c5004fc171c013f0831004fc1a7c013f0805004fc04cc0d0d009b814c8026e0df6009b805a8026e0186009b805d8026e017e009b80128026e08fe009b80b98026e0502009b83f681f9a012b04b7004ac0f7c012b0281004ac0adc012b03b7004ac15bc012b01b5004ac06f4012b0443004ac0d24012b0429004ac1bec012b06b3004ac11fc012b0173004ac0a34012b039b004ac0ad4012b0367004ac0fa4012b02ff004ac12ac012b0491004ac0c84012b04cf004ac127c012b080f004ac130c012b0055004ac12f4012b04f3004ac13bc012b047b004ac217c012b041f004ac187c012b0473004ac024c012b0129004ac057c012b0193004ac063c012b05c5004ac171c012b0469004ac0f9c012b049b004ac0ac4012b069f004ac0664012b003d004ac198c012b0597004ac15ec012b05e5004ac06ac012b03e3004ac0efc012b0209004ac0e2c012b058b037e401c60df600718359801c6096e007181ef801c607d200718253801c609960071826a801c6056e007181db801c607360071815a801c606ce007181a2801c6095e0071826c801c609ae0071826e801c6099e00718261801c6097a0071802a801c609e60071823d801c608e6007180c9801c6031e00718234801c607ce007180cc801c60bf2007180da811f200ab04b7002ac0adc00ab03b7002ac0ad400ab0367002ac0f7c00ab03e9002ac130c00ab04bd002ac13bc00ab04b9002ac127c00ab04c5002ac1bec00ab047f002ac05cc00ab00df002ac11b40fcd004b825b8012e07be004b81408012e056e004b81db8012e0ade004b814c8012e0df6004b805a8012e0186004b805d8012e017e004b81468012e001a004b80128012e0546004b823f8012e02e6004b815a8012e005a004b833c8012e0a0a004b81cd8012e06ce004b81f48012e0bfe004b81ed8012e0c5a004b8025801560886005581a48015600aa00718233801c60d6a00718201801c6065e0071818f801c609b2007180c4801c6099e007182b8801c60986007181d7801c6031e0071825e801c608d2007181f3801c609de007181d3801c6036200718276801c60af600718045801c6040a00718101801c60bda0071827f801c60962007180af801c6026e05c6802ac0adc00ab03b7002ac0e6c00ab03db002ac0f7c00ab05ff002ac0a0400ab056f002ac0ad400ab0367002ac0fa400ab03fd002ac18e400ab0071002ac01ec00ab04ab002ac0c8400ab04cf002ac0154012b04c3004ac12f409dd007b815b801ee076e007b81fe801ee0736007b81ef801ee07b6007b82ff801ee0c5a007b80c4801ee0ae2007b81d7801ee031e007b8234801ee07ce007b81d3801ee075206e68038c0adc00e3039b0038c0f7c00e303b70038c0f6c00e305ff0038c18b400e3056f0038c122c00e3031d0038c062400e305710038c09b400e303af0038c11a400e305670038c0ea400e303a10038c15dc00e301b902bc4015607be005581f480156094e0055802a801c602be00718404801c61016007180f88134a00ab02a1002ac0adc00ab03b7002ac0ff400ab0443002ac0d2400ab02b5002ac00b400ab028d002ac19e400ab0505002ac0f7c00ab03e9002ac129c00ab039b002ac171400ab05c7002ac209c00ab0137002ac04ec00ab0611002ac134c00ab014b002ac07c40999) (ReplayFast.packedGroup 3 0x41b0038c097400e301a70038c162400e302150038c0fb400e302530038c065c00e30071004fc1854013f01b3004fc060c0ac1009b81488026e052a009b815b8026e0736009b81ef8026e0842009b82048026e0c66009b811f8026e00aa009b82ae8026e03b2009b812881042012b07b3004ac1bec012b070d004ac12dc012b03df004ac0adc012b03b7004ac15bc012b0095004dc02dc01370765004dc1c2c05790095842180256051a00958165802560e0a02de8038c0adc00e301bf0038c06ec00e301bd0038c0a4400e302950038c0e6c00e303df0038c215c00e304090038c108400e302bb0038c18cc00e304970038c015400e304190038c093400e3055d0038c08f400e302350038c104400e3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2b70025c0edc0097056f0025c0004009702990025c210c009706fb0025c0e6c0097004b0038c1bfc00e3077d0038c1ecc00e302950038c0a4400e304430038c12cc00e300950038c215c00e301f70038c102400e304210038c0aec00e306330038c125c00e3009b0038c106400e3024d0038c157400e3023d0038c08d400e304110038c151c00e3) (ReplayFast.packedGroup 0 0x9704b70025c0f7c0097))))
def a11 : List (Nat × Nat) := [(6,0xfe07803000fe06101800b4050020), (18,0x78039018009003f81bc0a202d), (37,0xfe07803901800af05602400fe06e03000c0050020), (42,0x1a5070834019a0c905c02a413e099), (61,0x1a5072034019e0cd06482bc152091), (74,0xfe078039019c0c0056027812007f0370144060020), (77,0x34a0f507203841a00cd06482a413e099)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x718000801c6053200718421801c60df6007181f4801c6094e00718265801c6073600718259801c60886007181a2801c600e2007d8183801f60132007d8171801f608f6007d820f801f608fa007d8239801f6037a007d80df801f600fa009f82458027e0656009f805c8027e09ba009f82fb8027e0aee009f81f38027e031a009f81cf8027e0b620468803ec201c00fb04b7003ec0f7c00fb0281003ec0adc00fb03b7003ec15bc00fb0299003ec025400f90099825b80266056e009981db80266056a009981b38026607be009981f4802660886009981a28026609b2009982678026609860099825e8026609de0099825c80266093e0099837d8026608fe009980b9802660ea60099823681f9a012b02b7004ac0edc012b039b004ac0f7c012b047b004ac11f4012b0473004ac06d4012b0193004ac063c012b0469004ac0f9c012b019902fc401f6096e007d815b801f6076e007d815a801f606ce007d81ef801f607d2007d8259801f60886007d81a2801f609b2007d8267801f60986007d825e801f609de007d825c801f6093e007d8253801f60996007d826a801f6066e007d8250801f609be007d825a801f6100e007d8025801f60502007d82b7801f60df6007d823f801f602e6007d814c801f6051a007d81cd801f60646007d8246801f60132007d832e801f608da007d8171801f608f6007d820f801f610be007d8239801f60252007d80c9801f6031e007d808f801f608d2007d81f3801f60556007d83ca801f60332007d8108801f60b2e007d82c2801f60356007d81df80f8a00e308070038c12dc00e303df0038c0a0400e302b70038c0edc00e3056f0038c09c400e302990038c0e6c00e305ff0038c0ff400e306350038c01c400fb0189003ec01ec00fb0571003ec122c00fb026d003ec0ebc00fb0567003ec11a400fb03a1003ec0ea400fb0579003ec06e40aed0071825b801c607be00718140801c6056e007181db801c60ade007181cd801c60532007182ff801c608fa00718171801c6100e00718138801c60c6a00718259801c60886007181a2801c60df60071823f801c602e600718421801c607d200718253801c6099600718191801c6091a0071805c801c609ae00718038801f6075e007d81d8801f60ae2007d82ba801f602fe007d810980f9a00e303df0038c0a0400e302b70038c0edc00e3056f0038c0e6c00e305ff0038c11f400e303fd0038c0ad400e303670038c0fa400e304430038c0d1400e304d90038c133c00e304c30038c12f400e304ef0038c12e400e3049f0038c11fc00e3028d0038c11a400e304ed0038c061400e3008b0038c15c400e305ed0038c09b400e3018f0038c023c00e303e70038c126c00e300970038c06c400e3035b0038c1b5400e305790038c07c40db1004b837d8012e096e004b81ef8012e07d2004b82538012e0996004b826a8012e056e004b81568012e0d4e004b83cb8012e066e004b825a8012e09be04a08012c0034004b02810012c0004004b02990012c1bec004b04b70012c0adc004b02b50012c0094009703cb0025c06bc009703c90025c0f3c009707cb0025c112c009702bf0025c1c04009704cf0025c02f4009700c10025c0f74009704ab0025c106c009702350025c07f40b3900258006800960df60025823f8009602e6002581408009600020025842180096051a0025825b80096056e002581db80096056a002581b38009607be002581f480096098e002582608009609e20025825d800960736002580128012e009600718022801c6099e0071826c801c6068a00718221801c6096600718038801f6095a007d804a801f6016e007d8204801f60842007d8252801f60582007d821f81a2200e308430038c0a3400e306fb0038c11fc00e301730038c009400e300450038c133c00e304d90038c0d1400e304430038c12cc00e306b30038c0a6400e304b70038c0adc00e304230038c1e6400e30071003ec1eb400fb072f0392401c608460071826c801c6068a00718221801c6069200718214801c6096e007181ef801c605020071815b801c6076e007182b7801c608fe0071814c801c6108600718146801c60df60071815a801c606ce007181f4801c6098e00718260801c609e2007181cd801c6081200718038801f60916007d826d801f6017a007d805c801f60946007d8163801f60102007d820c801f609d6007d804f801f6047a007d811a801f60cc2007d820d801f600fa00a180d3802860be200a182cb802860c2a00a1809480286073a00a180c181202013f04b7004fc0adc013f039b004fc0f7c013f0409004fc0204013f0419004fc185c013f055d004fc0944013f0249004fc0eb4013f0543004fc106c013f0597004fc0954013f03bb02ce40206096e0081815b802060736008181ef802060c2e008180c580206047e008182ae802060aee008181288020604aa05428038c12dc00e302b70038c0e6c00e303df0038c102400e304230038c0a0400e303b70038c15bc00e302990038c210c00e300710040c01e4010304190040c09340103055d0040c08d40103041b0040c083c010301a70040c169401030201030a401e6096e0079815b801e60736007981ef801e608120079830b801e6047e0079802a801e60aba007980ec801e604a205428038c136400e303450038c110c00e303490038c11fc00e302810038c0a6400e3028d0038c1bec00e304b70038c0adc00e303b70038c0ad400e303670038c0f7c00e303e90038c131c00e304c10038c13c400e3048d0038c12ac00e300c10038c026400e304a30038c01c400f3011f003cc04a400f305ed003cc17c400f30081003cc120c00f302c5003cc01e4013f01f30161401c608520071837d801c6055600718082801c60f2a00718331801c604220071812581612008b04b70022c0adc008b03b70022c0ad4008b03670022c0fa4008b03df0022c130c008b04c50022c12f4008b04ef0022c12e4008b049f0022c128c008b040f0022c1c84008b06dd0022c17b4008b00570022c01140bcd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x4b81db8012e0ade004b80128012e0002004b814c8012e1086004b81cd8012e100e004b8025802860f2e00a1821180286080200a181fe802860c5a00a1823980286037a00a180da80286037600a180df8028600fa00a1824580286013200a182a6802860b1e00a181f08028603a200a1824b8028608f200a1804f80286031a00a181d580286076600a181da802860aba00a1812c80286082200a1812e802860aa200a1813f8028607b2056c804fc09b4013f0423004fc201c013f04b7004fc11a4013f0567004fc0204013f0399004fc0e8c013f05a5004fc10cc013f03d1004fc164c013f019f02984026607be0099815b80266076e009982b780266073600998200802660c5a009980df80266037a00998239802660846009983cb802660132009f81d28027e0db6009f81d58165a0133026d004cc11a401330567004cc0e7c0dc5007d815b801f6076e007d83cb801f607fa007d81cd801f607be007d8200801f60326007d80c7801f608d2007d81f3801f600e2007d82a6801f60b1e007d80ce801f603a2007d822d801f60abe007d82bd801f60b26007d811c801f6041205388038c0adc00e303b70038c0e6c00e3018f0038c0f9c00e301930038c11a400e303df0038c100400e307970038c1b8c00e301990038c06ac00e303e30038c15ec00e302450038c1dac00e302090038c0f5c07d9004b80068012e004a004b84038012e00960071825b801c607be00718140801c6056e007181db801c60ade) (ReplayFast.packedGroup 0 0x4b825b8012e07be004b81408012e056e))))
def a12 : List (Nat × Nat) := [(18,0xfe078030012007f01800b4050020), (34,0x18881e00c0057024010006e01f00c005a020), (37,0x1fc0f0072033c18007f01800b4050020), (56,0x34a0e807203841a00cf06682fc14c09f048823811a088), (60,0x3f81e00e106f034019a0c906002a413e099), (62,0xd283f81d00e4070834019e0cd06002fc1700a6048823811a088), (64,0x3f81e00e106f03401920c406002a4140099), (74,0x1a5068033c19a0c9054827c12208e), (76,0x34a0e4070834019e0cc056027c12208e), (79,0x1fc0f007783841a00cf06603101800b805b82c81580a9053028013808d)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7826c8001e099e000782618001e097a000782778001e09720007824f8001e081e0007833f8001e000e0031805e8135a000f01270003c016c000f04b90003c127c000f040f0003c00ec000f041f0003c12dc000f06fb0003c1a9c000f03df0003c0a04000f02b70003c0edc000f056f0003c0a64000f039b0003c00c4000f00330003c047c000f02a70003c002c000f04ed0003c012c000f03e70003c126c000f01830003c0804000f0007002bc169400af0581002bc178c00af0293002bc087400af028b002bc142c00af027502a94012e074a004b820f8012e0732004b81098012e034a004b830a8012e03fa05a48005c002c0097008702f1400ce096e0033837d800ce0d4e0033814c800ce0cf200338282800ce056e003381cd800ce07be00338089800ce0202003383ca800ce0c22003381e3800ce04220033809c800ce0066004b82d28012e051e05128018c015c006304b90018c127c0063040f0018c107c006302990018c12dc006302b70018c0edc0063039b0018c09b4006305d10018c00c4009703ab0025c0644009705970025c0f9c009701a10025c0e740097041b0025c083c0b4900318136800c600b60031825c800c6093e0031801d800c6096e0031837d800c60d4e00318140800c605320031833c800c60a0a0031815b800c60736003181ef800c609da003182bf800c6010e00318135800c60426003182f1800c6080e003182d2800c6022600318080800c60062004b81a78012e03fe004b83088012e027205128012c12dc004b06fb0012c1a9c004b02b70012c0ad4004b002d0012c0edc004b03670012c0f7c004b03e90012c131c004b04c10012c13c4004b04bb0012c19e4004b05050012c0e6c004b00c30012c211c004b04a50012c0b04004b02c50012c0b0c004b003b0012c0714004b015b0012c19fc004b060f0012c1794004b04ff0012c1844004b03510012c0f1c004b01010012c052c004b04070012c0d740a31000d8140800360002000d842180036051a000d837d80036096e000d815b80036076e000d815a8003606ce000d81ef8003608fe000d80b980036001a002580128012e00d2004b80258023e0786008f81e28023e0796008f80d78023e079e008f81e68023e08c6008f83e58023e05e6008f82258023e0c36008f824b8023e09de008f82678023e05e2008f815d8023e0f8a008f826c8023e011e009380af8024e068a009382218024e0692009383538024e01160093816b8024e0f8e06848045c12dc011702b70045c0edc0117039b0045c0f7c011706070045c215c0b290069837d801a6096e0069815b801a6076e006981cd801a607b606b28025c12dc009702b70025c0e6c009703df0025c0094009708430025c00040097000d0025c012c00d300690045c1004011702810045c0edc0117056f0045c09c4011702990045c1bec0117062d0045c18d4011704730045c06f4011701b50045c06ec0117008b0049c15340127058f0049c0744012700910049c024c014302df0050c02c405b9009380258024e0ede0093837d8024e08fe009380b98024e096e0093838b8024e0ef207e68048c0adc0123039b0048c0f7c012304010048c0edc012301930048c063c012304690048c0f9c0123019d0048c17f40123055f0048c15ec012305930048c08e4012303d3029a4022e096e008b81ef8022e0502008b815b8022e076e008b82b78022e0002008b814c8022e004a008b81cd8022e1086008b80068022e0096008b80348022e0802008b83168022e037e008b80de8022e08e6008b81388022e0c6a008b83b78022e0df6008b823f8022e02e6008b82108022e0122008b82458022e0116009381d28024e031a009381d58024e076a009381f38024e0b2e009382aa8024e0aba009380d08024e073a009381218024e0b0205368045c122c011704210045c09e40117026d0045c12dc011703df0045c0a04011702b70045c0edc0117056f0045c11fc011702990045c210c0117028d0045c1bec0117039b0045c11a4011705670045c02040117026b0045c0e840117039f0045c0e8c011706030045c165c011705b10045c16340117019b0045c155c0117055d0045c0a240117041b0045c0a7c011702510045c0a74011703bd0045c15ac011706530045c10f4011703ed0045c0a940117008b0049c1364012704ab0049c02cc0959008b80498022e056e008b815a8022e005a008b81ef8022e07d2008b82538022e076e008b81b38022e0cf2008b82678022e09a6008b82618022e098a008b825e8022e09de008b825c8022e09da008b824f8022e011600a1828780286080e00a182cc80286006200a1829180286007e05e48048c210c012300010048c0034012300250048c012c012300690048c1084012302990048c12dc012302b70048c0e6c012303df0048c1004012302810048c0edc0123056f0048c11cc0123026d0048c18b4012301bb0048c06f4012302710048c18d4012306fb0048c11fc012301730048c064c0123018f0048c11a4012303e70048c01e4012301990048c1234012305970048c157c012301ab0048c0f8c012303c10048c10bc012305850048c0aac012300910050c1364014304ab0050c02cc09590091823f8024607be009181f480246094e009182678024610120091838c80246099a0091826280246012200a1801d8178a00d302710034c0a3400d306fb0034c1ad400d304d90034c028400d302e30034c14fc00d100a1825b8028607be00a181f480286094e00a182658028609aa00a1819b80286094200a1825980286066200a1836980286088600a183b780286050200a1815b80286076e00a182b7802860df600a1823f8028602e600a18389802860fee07e68034c12dc00d302b70034c0edc00d302b50034c0d9c00d303df0034c0fa400d304cf0034c130c00d304bd0034c13bc00d304a70034c132c00d304d50034c0cdc00d304a10034c12cc00d303310034c1b4c00d3076f0034c1bec00d3047f0034c05cc00d3028d0034c0e6c00d3047b0034c01a40f81) (ReplayFast.packedGroup 3 0x2c9000ec0b1c003b04b9000ec0714003b0645000ec13bc003b0159000ec15e4003b04bd000ec06cc003b01b1000ec130c003b03ed000ec13fc003b049d000ec133c003b0211000ec04e4003b062b000ec0074004703530011c1364004703ff0011c1724004703450011c0ee4004700230012c12c4004b03f30012c031c0a210007825b8001e0df6000783628001e0d4e000782148001e051a000781ef8001e07d2000782538001e09960007815b8001e076e000781cd8001e056a000781b38001e03de0007820b8001e03d2000780f68001e0a760007815d8001e092e0007824c8001e0e66000780128001e0966000781678001e060e0007818c8001e0626000782218001e0182000781a28001e0646))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x369000ec12dc003b02b7000ec0a64003b03b7000ec0ff4003b0799000ec0a84003b06fb000ec1a9c003b03df000ec0a04003b056f000ec0ad4003b002d000ec0d9c003b03e9000ec131c003b04c1000ec13c4003b04bb000ec19e4003b0505000ec0e6c003b00c3000ec02ec003b00bf000ec128c003b04a5000ec0b14003b02c3000ec0af4003b) (ReplayFast.packedGroup 0 0x3b))))
def a13 : List (Nat × Nat) := [(3,0x1e00e4070033c1820bf04f824011c07f02880c005a020), (5,0x9601b007603001680a803a011), (6,0x7f03c018007f01800b4050020), (14,0x1c0c1e00e406782e816c0b0057827812008e04001fc0ea06102880f805a020), (37,0xd006783341920a004f827411c08b), (52,0x78030012208f), (69,0x1fc0f007503981c20cf05f82cc13e091), (72,0x1a5070833819a0b805b82c81520a6048823811a088)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2380618008e017a002380608008e05760023826c8008e0f96002381ee8008e05da0023829d8008e0a5a002381a28008e082a002382118008e09c60023830b8008e05ae002382308008e0e3a0023839f8008e0bf6002380718008e05660023808781d02000f000d0003c12dc000f02b70003c0ad4000f002d0003c0a04000f00010003c0a64000f08430003c0a34000f06fb0003c0edc000f039b0003c0f7c000f00570003c0a5c000f00070011c09bc004704370011c109c0047082d0011c008c006304150018c108c0063073f0018c17ec006306e50018c125c006300330018c02f40061002380118016e0df6005b825b8016e07be005b81f48016e094e005b82658016e09aa005b815b8016e076e005b81cd8016e056a005b81b38016e0d8a005b82598016e060e005b81718016e066e005b82218016e0ea6005b82508016e068a005b826c8016e099e005b82618016e097a005b82778016e0972005b83768016e093e005b802c819fa00af04b7002bc0f7c00af0281002bc0adc00af03b7002bc15bc00af000d002bc0ad400af002d002bc000400af0299002bc210c00af028d002bc1bec00af0367002bc0fa400af04c7002bc130400af04f1002bc12ec00af039b002bc1dbc00af070d002bc1bfc00af07b3002bc1fec00af0443002bc0d2400af04b3002bc105400af003b002bc006400af0057002dc129400b702c1002dc0af400b702cb002dc1c7400b70717002dc1e1400b7067f002dc098c00b7024b002dc016400b700af002dc0fd400b705cb002dc175400b7062702584015e1086005780008015e096e0057815b8015e056a005780168015e001a0057800c8015e05320057837d8015e0ff6005783d98015e0886005782598015e0076005781ef8015e07360057820a8015e0dfe0057814a8015e0ede005781408015e076e005782b78015e051a005781b38015e07d20057805b8015e091e005781818015e095a005780188015e05be0057824f8015e081e0057826c8015e0542005783c28015e0c9a005782678015e04c6005783bf8015e09d2005782618015e097a04ee800cc12dc00330299000cc1bec003307fb000cc1ecc00330443000cc12cc0033003b000cc0f7c003302b7000cc0e6c00330415000cc0d2400330429000cc1c340033076f000cc0a34003303b7000cc0ad400330367000cc0fa4003304c7000cc1304003304f1000cc12ec0033052d000cc079c003301eb000cc0aec00330497000cc126400330459000cc1b9400330733000cc0a8400330057000cc128c003304a5000cc0af4003302cb000cc0b14003302c3000cc1c3c00330759000cc071400330663000cc05640033077f000cc172c0033001902754015e0df6005783fd8015e0f66005782218015e0966005783b78015e096e0057815b8015e076e0057815a8015e06ce005781ef8015e07d2005782638015e0982005782788015e09760057805b8015e0f4a005782478015e095a005783878015e093e0057826c8028a007703df001dc0adc0077039b001dc10540077053b001dc1084007702bb001dc1b94092d000780068001e0502000780008001e0532000784218001e051a0007837d8001e096e0007815b8001e076e000781cd8001e07be0007814b8001e000e003b820a800ee0846003b839f800ee0bf6003b8372800ee0f32003b824b800ee055a003b81fe800ee0576003b829d800ee0066003b805e800c2006706fb0019c12dc006702b70019c0edc006702b50019c0d9c006703df0019c0fa4006704c70019c1304006704f10019c12ec006704a30019c1294006702cd0019c0b04006702bd0019c0b4c006704b90019c11b40067016d0019c13bc0067079f0019c12f4006703490019c130c006707810019c133c006700670019c0d1409b100318421800c6096e003181ef800c6001a00318000800c605320031815b800c607360031820a800c60dca0031824b800c605760031829d800c60bf60031839f800c60502003181db800c60ade00318146800c60df60031815a800c606ce003181f4800c6098e00318260800c609e20031825d800c6018200318319800c60566003180fc800c6004a0031838f800c60f3e003181a4800c6085200318331800c60cc200318082800c60062003380f2800ce0e7a00338071800ce01ce00338396800ce0856003383a7800ce024e003380ad800ce0ea2011e8018c210c0063028d0018c1bec006304b70018c0adc0063039b0018c152c006302870018c00c400670033001dc056c0077067f001dc179c0077049f001dc00ec08b90033825b800ce092e0033815c800ce0f12003383e4800ce01ce003383a681d2a006303e90018c0f7c006304c50018c0c14006307430018c133c006300670018c0d1409b100258151800960eda02d88003c0a34000f06fb0003c12dc000f02b70003c0edc000f02b50003c0d9c000f03df0003c0fa4000f04c70003c1304000f04f10003c12ec000f04a70003c132c000f04d50003c0e6c000f06c50003c1a9c000f00070012c0074004b00230012c0cdc004b04b30012c0c1c004b02e30012c1284004b04430012c1d4c004b071f0012c0d14004b04d90012c133c004b04c30012c12f4004b04ef0012c12e4004b06ed0012c127c004b0059033f4008e0df60023825b8008e056e002381db8008e056a002381b38008e07be002381f48008e098e002382608008e09e20023825d8008e0186002382528008e059a002381608008e057a0023823681f82003b04b7000ec1bec003b06c5000ec1a9c003b0429000ec0adc003b02b5000ec00b4003b0299000ec0a34003b03df000ec0fa4003b04a7000ec132c003b04d5000ec0edc003b0367000ec0734003b052d000ec079c003b01eb000ec0ff4003b02bb000ec1e64003b0497000ec1264003b02a1000ec0da4003b0733000ec1284003b001d0011c12cc004702cf0011c0b8c004704430011c01ac004703450011c0564004704d90011c133c004704c30011c12f4004704ef0011c12e4004706ed0011c127c0819) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x26d0019c126c0067065b0019c047c0067003d0019c04940bc50031837d800c6096e003181ef800c607d200318253800c609960031826a800c6056e003181db800c6056a003181b3800c60d6a0031826c800c6099e00318261800c6097a00318277800c609e60031825c800c60cce0031824f800c609420031826f800c6066200318259800c6096a00318377800c600b2071a8011c210c0047028d0011c1bec004700c503e84001e001a000781408001e00020007814c8001e1086000781468001e0df60007825b8001e056e000781cd8001e07be0007815a8001e000e002381e58008e035e002381e78008e079a0023824a8008e05e6002382258008e057e002383808008e092e0023824f8008e099e) (ReplayFast.packedGroup 2 0x19c12dc006702b70019c0e6c006703df0019c104c006702710019c0a64006706fb0019c0fa4006704c70019c1304006703b70019c0ad4006703670019c1104006702df0019c13d4006702d90019c0b94006700b10019c02cc006704b90019c0414006702dd0019c0b6c0067049f0019c06240067063d0019c1644006705ab0019c0a9c0067))))
def a14 : List (Nat × Nat) := [(3,0x7f03c012007f01800b4050020), (12,0x3c01c80ce06082fc15e09003f81900a2020), (14,0x1e00e4070033c1820bf057827812008e03f814405a020), (17,0x3f81e00e406702c01580a004f02440dc06102880c004000e), (18,0x3c01c80e106f030415c09e03f81b809c03e018008003c011), (24,0xf0070033815c09e03701800a203e01800a004000e), (25,0x7e03c019c0c105802b815209e04881b80a203e01800b403c00e), (29,0x6941c80e1068030417e09f)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2d83cb800b60c5a002d8239800b60c6a002d80de800b6036a002d80dd800b6037e002d803e800b60916002d8196800b60132002d805c800b60a9a002d82c7800b6064a002d82fb800b603a2002d81f3800b6031a009e8011c0034004704b70011c0adc004703b70011c0e6c004704390011c0ad4004703670011c0f7c004703e90011c19e4004704f90011c1424004704290011c0d24004704430011c0d14004704d90011c133c004704c30011c12f4004704ef0011c12e40047049f0011c06bc0047002d0011c129c004704cb0011c1354004703390011c1284004704df0011c13dc004702990011c210c0047028d0011c1bec004700bb0011c02fc0047032d0011c0c94004700530011c02540047030d0011c0b9c004706830011c11b4004706f103a340036096e000d815b80036076e000d815a8003606ce000d81ef8003607d2000d833c8003609f2000d8284800360852000d81a4800360886000d81a28003609b2000d8267800360986000d825e8003609de000d825c80036093e000d80d780036005a000d8253800360996000d826a800360672000d82508003609be000d827b800360532000d842180036051a000d837d800360736000d816a800360d8a000d83d980036002e000d805e800360182000d821180036065a000d819280036001a0023820a8008e00760023839f8008e0bf6002383728008e0c66002381738008e0686002381a08008e092e002381598008e03f6002380fc8008e081a002380828008e0576002382968008e061a002383418008e0e52002383a38008e024e0023808f8008e01e20023827e8008e0d42002381e38008e03fe0023801f8008e0eaa002380f28008e03b6002380ee8008e003a002382d08008e0e620023829e8008e0b5a0023820d8008e0306002380c58008e046a002382998169a003b0293000ec083c003b0515000ec0de409c1000d825b800360cf2000d827c800360a12000d8214800360692000d8221800360f66000d837d800360d8a000d82118003605aa000d800b80036068a000d826c80036099e000d815b80036056a000d80168003607be000d81f480036094e000d82658003609aa000d819c800360942000d826f8003609ee000d8273800360a0e000d814c800361086000d814680036076e000d823f80036100e000d83cc80036055a000d81fe80036008a000d81598003602f6000d80bb800360682000d8357813ea000f02810003c0004000f08430003c1bec000f04b70003c0f7c000f02b70003c0ad4000f00070006c0a14001b00610006c0174001b01150006c11fc001b000d000ec0074004701af0011c0f34004702eb0011c125c0047052d015d40076096e001d815b800760736001d81ef800760826001d814c800760df6001d81db800760fca001d82b7800760eae001d821c800760862001d81818007605b2001d83ea800760162001d805980076060e001d80498015a001b06fb0006c0184001b047f0006c018c001b02850006c12dc001b02b70006c0ad4001b002d0006c0a64001b03b70006c0e6c001b07bb0006c0afc001b01ef0006c06bc001b00190006c0ff4001b04370006c0074001b0423031c4001e0502000780008001e0532000784218001e051a0007837d8001e096e0007815b8001e076e000781cd8001e07be0007815a8001e001a000780038008e082600238011800f60786003d81e2800f60796003d80d7800f6079e003d81e6800f6092a003d8179800f60896003d830d800f6092e003d824f800f6099e003d8178800f60576003d826c800f60872003d829d800f60a5a003d81a2800f605ae003d8230800f60b2a003d8087800f608da003d835b800f60fb6003d8159800f602e2003d831181f2a004704b70011c0adc0047039b0011c0f7c0047000d0011c001c004704130011c09c4004702b50011c00b4004702810011c0004004702990011c210c0047028d0011c1bec004703b70011c1f940047056f0011c1ba40047026f0011c0f6c004704390011c10c40047082d0011c008c007b0031001ec00cc007b003d003ac02c400eb00b3003ac021c00eb02b3003ac05b400eb016f003ac01d4011f04cf0047c136c011f04ab0047c0624011f06490047c16ac07cd0087837d8021e00020087801e8021e0166008780588021e1086008781468021e001a008780038021e096e008781ef8021e05020087815b8021e076e008782b78021e0dd20087814c8021e0fca008781378021e0736008781ed8021e0872008782188021e056a008780168021e105a008782098021e0046008780188021e0066008780498021e00ae008780478021e010e00a182128127a012708430049c0a34012702630049c09940f15008f837d8023e096e008f81ef8023e07d2008f82538023e0996008f815b8023e0736008f802b8023e010e008f826b8023e0652008f81a28023e0fb6008f82218023e0cfe03488043c12dc010f02b70043c0e6c010f03df0043c104c010f02710043c0edc010f005b0043c0d14010f04430043c0d24010f07a30043c0624010f06490043c16ac07cd005b815b8016e0736005b81ef8016e0826005b81388016e07d2005b82538016e0996005b81db8016e0d72005b826e8016e0382005b83248016e0b5603e6802bc0adc00af039b002bc0f7c00af0413002bc09c400af03b7002bc0c0400af02ff002bc062400af0649002bc16ac07cd003d8421800f6051a003d8000800f6001a003d8003800f6096e003d81ef800f60502003d815b800f6076e003d82b7800f60dd2003d814c800f60fca003d8137800f60736003d81ed800f60872003d8218800f6056a003d8016800f6105a003d8209800f60046003d8018800f60066003d837d800f6095a003d83c1800f609b2003d8159800f602da003d80b7800f6099e00748019c12dc006702b70019c0e6c006703df0019c104c006702710019c0a64006706fb0019c0edc006702df0019c00cc007b00b1001ec02cc007b0263001ec0b74007b02db001ec1924007b0189001ec16ac07cd) (ReplayFast.packedGroup 3 0x2382618008e097a002382778008e09720023824f8008e094e002382658008e09aa0023819c8008e09420023826f8008e035e0023814c8008e1086002381468008e0df6002381cd8008e0046003d819a800f6016a003d8058800f60166003d819f800f6065a003d8192800f60802003d8016800f6061a003d821f800f60dee003d802c800f60dde003d8173800f60862003d8210800f60076003d803c800f608e6003d80c981062005b02710016c0adc005b03b70016c0e6c005b03df0016c0f6c0c69002380068008e04e20023825b8008e056e0023815a8008e035e002381408008e0532002384218008e0df6002381db8008e0736002381ef8008e0872002383f28008e0046002d819f800b60802))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5090006c06bc001b04290006c0d24001b04430006c0d14001b04d90006c133c001b000d0011c008c007b0285001ec0184007b0787001ec11fc007b041303ab4008e001a0023825b8008e056e002381db8008e056a002381b38008e07be002381f48008e0cf20023827c8008e0a12002382148008e0692002382218008e068a0023826c8008e099e) (ReplayFast.packedGroup 1 0xf00010003c0a64000f06fb0003c12dc000f02b70003c0e6c000f06790003c0f7c000f02b50003c001c001b04f90006c0bdc001b))))
def a15 : List (Nat × Nat) := [(3,0xfe07800b4050020), (14,0x3771b1425e0ea067833419606e03601ac0be02a), (22,0x34a0e406802bc140091), (25,0x78038419c0c105802b815209e04881b80a203e01800b403c00e), (43,0xd284001c20d006082c015c0a9048813009002e), (45,0x69c0d284001c20d006683041600a90488130090028), (73,0x10107f03c01c80e1067030415c0a904001fc04001f)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x781db8001e07fa000781cd8001e0396000780e48001e038e000782cf8001e08de000781f38001e0412000781038001e07da0007820d8001e077a059a8000c210c000306fb0000c12dc000302b70000c0edc0003039b0000c0ad4000303670000c0f7c000300010003c0a64000f0007000bc1b24002f06bf000bc0134002f04ef000bc133c002f04b9000bc1364002f049f000bc005c00a700530030c100400c3002d0030c018400eb04ad003ac02c400eb00b3003ac136c00eb04ab003ac01c400eb04f3003ac01d400f306b3003cc1ba400f30079003dc15bc00f70637003dc065400f7044f020c401e6096e00798003801e6009a0079800b801e600020079814c801e6056e007981cd801e607be00798029801e6080200798016801e60df60079803a801e60d6600798374801e6076e00798364801e6056a007981b3801e610860079835f801e6099e0079826c801e600c200798256801e601620079826d801e6016600798255801e600e200798279801e604e20079833c801e6068a00798221801e6069200798214801e60a120079827c801e60c7a007980c4801e604aa007982d5801e60cc2007981f3801e602de007980498192200eb04b7003ac0adc00eb03b7003ac001c00eb06c9003ac0ad400eb0367003ac210c00eb0001003ac013400eb0017003ac014c00eb06bf003ac133c00eb04d9003ac018400eb04ad003ac1bec00eb00b1003ac136c00eb00b3003ac12ac00eb0071003ac13cc00eb0299003ac0e6c00eb03df003ac100400eb002d003ac013c00eb04ef003ac12e400eb049f003ac10fc00eb0679003ac0d1400eb0443003ac0d2400eb0429003ac142400eb04f9003ac1b1c00eb0765003ac043c00eb028d003ac1f9400eb062d003ac11fc00eb0285003ac05cc00eb07230356401c6096e0071815b801c60736007181ef801c608020071814c801c60df6007181db801c608620071801d801c60c5a00718031801c60ade007180e4801c6038e044c8031c108400c704b70031c0adc00c7039b0031c0edc00c704310031c0f7c00c704010031c11cc00c700790031c064c08310061825b801860cf200618003801860d7e006182678018609b2006181a2801860886006181a4801860852006182848018609f20061837d8018600020061814c80186009a0061800b80186056e006181cd8018607be006180298018608020061801680186009e00618087801860546006181db80186056a006181b3801860d92006182778018609720061824f801860d8e00618421801860e9200618211801860dd60061831880186050a006180308018e09e6006382368018e00ce07268030c12dc00c302b70030c0e6c00c303df0030c100400c306eb0030c0a1400c307490030c11fc00c304230030c0edc00c304390030c0a6400c3028d0030c1bec00c300590030c15bc00c301c70030c15cc00c3005d0030c122c00c302ef0030c02e400c300a50030c12ac00c301870030c060400c304190030c13a400c303e70030c1b8400c3065f0030c069400c305f10030c185400c301290030c08d400c301fd0030c047c00c302a702ce40176056e005d81db801760736005d821c8017607be005d8200801760dd6005d802c801760ade005d80e3801760ae6005d80e480176052a005d801180176091a005d82f0801760b0e005d8234801760426005d80be80f9a00b302b7002cc0e6c00b303df002cc100400b306eb002cc0edc00b30439002cc0ad400b301ad002cc11cc00b301bd002cc06d400b301bf002cc01c401310053800b8014e096e0053833c8014e000e0053835f8014e099e0053826c8014e068a005382218014e0692005382148014e0a120053827c8014e056e005381db8014e056a005381b38014e0d92005382778014e09720053824f8014e009a005383638014e00020053814c8014e1086005381468014e0df6005381cd8014e0d6a005382598014e08720053805d8014e017e005380628014e101e005383f28014e09b6005382558014e08fe0053801e8014e0e56005380278014e021e0053801f8014e09e6005382368014e0e4606ac801fc0adc007f03b7001fc0e6c007f0439001fc0f7c007f047b001fc0254007f062d001fc15bc007f01c7001fc15cc007f0187001fc0604007f0419001fc012c07cd003d815b800f6076e003d81cd800f60872003d81ef800f60506003d82ff800f607fa003d803d800f610b6003d82b7800f604f6003d80ca800f60af2003d82b8800f60386003d80c080f9a002f04b7000bc19e4002f0007000bc1afc002f04cf000bc1364002f0345000bc110c002f0349000bc10a4002f0509000bc13e4002f02b7000bc0edc002f02b5000bc0d9c002f06c9000bc13bc002f04b9000bc127c002f004d000bc1b1c002f0001000bc0a64002f0843000bc0a34002f06fb000bc0e6c002f03df000bc1af4002f00c3000bc005c007b00b7001ec02f4007b00c1001ec12cc007b04ad001ec108c007b000d001ec013c007b010f001ec103c007b003d001fc00ec007f0025001fc1054007f073f001fc17ec007f0067001fc18cc007f06e5001fc0acc007f0497001fc1e840e81003d825b800f60cf2003d8003800f60d7e003d8267800f609b2003d81a2800f60886003d81a4800f60852003d8284800f609f2003d837d800f6056e003d8000800f60532003d8026800f60d7a003d805b800f6095a003d8061800f60966003d8211800f6001a003d8027800f6021e003d8060800f60956003d805e800f609b6003d800b800f61086003d8146800f608fe003d8403800f602e6003d83cc800f60046003d83b3800f60e5e07248011c108c004702b70011c0e6c004703df0011c102400470023001ec11a4007b023f001ec1574007b0245001ec11dc007b041b001ec165c007b01fd001ec06ac007b0405001ec084c07c5002382118008e076e002381cd8008e049a002380258008e0aba002381f38008e046a002381008008e08360023810781012001b03b70006c0e6c001b04370006c0ff40f31) (ReplayFast.packedGroup 3 0x8430014c0a34005306790014c1414005304b50014c1eac005306b10014c04a40ec50017837d8005e00020017823f8005e00ca001784218005e051a0017825b8005e07be001781f48005e094e0017800b800a6104200298415800a60d9600298412800a60252002981a2800a60be20029826c800a600ee04d2800bc12dc002f03df000bc0fa4002f04a7000bc132c002f04d5000bc0da4002f04a1000bc1bec002f0001000bc11fc002f0065000bc0adc002f02b5000bc00ac002f0029000bc210c002f028d000bc19e4002f0505000bc0d9c002f0109000bc042c002f06b1000bc14a4002f040b000bc0d24002f0077000bc1b44002f05f1000bc03ac002f0129000bc170c002f0117000bc053c0b69))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1780158005e1086001781468005e07be001781f48005e094e001782658005e0cf2001782828005e052a001781108005e002e0037807d800de006e0053826e8014e0be2005381a28014e0252005382218014e0d960053835880d22005306fb0014c00040053047f0014c0194005304530014c0a64005304b70014c0adc005302b50014c00ac0053) (ReplayFast.packedGroup 0 0x17837d8005e00020017823f8005e00ca0017814c8005e096e0017815b8005e056a))))
def a16 : List (Nat × Nat) := [(0,0x7f03c0050020), (3,0xe406783341940c706202fc1620af056829413408e), (6,0x1c80de068033c15e0a5), (11,0x1fc0f507803901a20cf066830016c08003f81d40c2020), (17,0x1a5070834019e0cd06482fc13e08e), (20,0x1bb41fc0f007203801a20cf06001fc0c0020), (30,0xd283901a00cf066832415e091), (31,0xd283901a00cf066832413e091), (44,0x1a507203841a00cf05f82a413e091), (46,0x1a507203841a00cf06682fc13e091), (49,0x1fc0f0070834019a0c906002a413e091), (56,0x7f03c01c80e1066832417e09f048814409e028)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x981ef8002607d20009833c8002609f200098284800260852000981a4800260886000981a28002609b2000982678002609860009825e8002609de0009825c80026093e00098000800260df6000981cd80026054e0009807a8002600720009807c8002609fa000982dc800260682000982b18002600120053812b8014e09360053810c8106a002f04b7000bc0f7c002f03e9000bc129c002f04cb000bc1354002f0369000bc1284002f04df000bc1bec002f0001000bc11fc002f0065000bc114c002f0299000bc0adc002f02b5000bc00ac002f0843000bc0a34002f0029000bc005c00a700370029c014c00c308210030c20ac00c308250030c0d1400c304d90030c134c00c304cd0030c01dc00c301c50030c17c400c300dd0030c036c00c3012904114014e096e005381ef8014e07d2005382538014e09960053826a8014e06d2005382508014e0df6005380008014e08fe005380328014e056e0053815a8014e0056005384218014e051a0053833c8014e0a0a005380848014e0216005383588014e0816005381a48014e00ee005383688014e0be2005380758014e0b86005382e08014e01aa005380698014e019e07fc801bc1bec006f0001001bc11fc006f0065001bc12dc006f02b7001bc0ad4006f002b001bc210c006f028d001bc0f7c006f03e9001bc129c006f04cb001bc19e4006f0505001bc135c006f030f001bc0d14006f0077001bc110c006f05f1001bc0d24006f0129001bc1ac40d51) (ReplayFast.packedGroup 3 0x530017c13f4005f03410017c1504005f020d0017c0f54005f06950017c1594088d0005825b80016056e000581db80016056a000581b38001607be000581f4800160cf20005827c800160a12000582148001606920005822180016068a0005826c80016099e0005826180016097a000582778001609720005824f8001607360005821380016083e0005814c800160df60005841c800160436000581108001606d6000582d180016064a000582728001601f600058002800be040e002f82f9800be005e049c8029c0a6400a700010029c1bec00a704b70029c0a9c00a700f90029c200c00a703410029c0a6c00a706950029c16dc00a700d301a140026096e0009815b80026076e0009815a8002606ce))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6cc8004c082c001304b70004c19e4001304f90004c14240013033f0004c0b54001302b70004c0ad4001300010004c00ac001303df0004c0fa4001304a70004c132c001304d50004c1264001303690004c1284001304df0004c13dc001306fb0004c11fc001300650004c114c001302990004c0a9c001300f50004c00e4001300f90004c0024005f) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x2b8015800be09be002f827b800be04fa002f81c6800be0d42002f8280800be054a002f81c4800be042e002f82a2800be0be6002f8270800be04d2002f81f2800be0536) (ReplayFast.packedGroup 0 0x2b827d800ae0d2a002b808c800ae0852002b81a4800ae096e002b815b800ae056a))))))
def a17 : List (Nat × Nat) := [(2,0x6c50a404a01fc0f0077034419e0cd04f81f80be03801b80c0052011), (4,0x36416008803f81e00ee07203801a20cf065832418009003f01a409a020), (11,0xfe07a83c01c80e0068833c1800ba05b01fc0ea020), (21,0x1da4e806c50d906942e016009403f81e00e4067832c1920c604001f80f807103681a00c205001c00c0052020), (27,0xfe07a83c01c80cc06002d810007f03a8140098020)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1077 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1077 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1077 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1077 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1077 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1077 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1077 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1077 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1077 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1077 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1077 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1077 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1077 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1077 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1077 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1077 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1077 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1077 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1077 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1077 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1077 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1077 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1077 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1077 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1077 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1077 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1077 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1077 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1077 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1077 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1077 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1077 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1077 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1077 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1077 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1077 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1077 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1077 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1077 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1077 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1077 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1077 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1077 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1077 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1077 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1077 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1077 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1077 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1077 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1077 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1077 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1077 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1077 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1077 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1077 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1077 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1077 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1077 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1077 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1077 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1077 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1077 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1077 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 28, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1077 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<4060) : outRef i%2≠0 → outRef i/2<1077 ∧ newAt (outRef i/2)=i := by
  by_cases he0_32 : i<2048
  · by_cases he0_16 : i<1024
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
            · have h := routePg15 ⟨i-960,by omega⟩
              rw [show 960+(i-960)=i by omega] at h
              exact h
    · by_cases he16_24 : i<1536
      · by_cases he16_20 : i<1280
        · by_cases he16_18 : i<1152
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
            · have h := routePg19 ⟨i-1216,by omega⟩
              rw [show 1216+(i-1216)=i by omega] at h
              exact h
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
            · have h := routePg23 ⟨i-1472,by omega⟩
              rw [show 1472+(i-1472)=i by omega] at h
              exact h
      · by_cases he24_28 : i<1792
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
            · have h := routePg31 ⟨i-1984,by omega⟩
              rw [show 1984+(i-1984)=i by omega] at h
              exact h
  · by_cases he32_48 : i<3072
    · by_cases he32_40 : i<2560
      · by_cases he32_36 : i<2304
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
            · have h := routePg35 ⟨i-2240,by omega⟩
              rw [show 2240+(i-2240)=i by omega] at h
              exact h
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
      · by_cases he40_44 : i<2816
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
            · have h := routePg43 ⟨i-2752,by omega⟩
              rw [show 2752+(i-2752)=i by omega] at h
              exact h
        · by_cases he44_46 : i<2944
          · by_cases he44_45 : i<2880
            · have h := routePg44 ⟨i-2816,by omega⟩
              rw [show 2816+(i-2816)=i by omega] at h
              exact h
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
    · by_cases he48_56 : i<3584
      · by_cases he48_52 : i<3328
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
      · by_cases he56_60 : i<3840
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
            · have h := routePg59 ⟨i-3776,by omega⟩
              rw [show 3776+(i-3776)=i by omega] at h
              exact h
        · by_cases he60_62 : i<3968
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
            · have h := routePg63 ⟨i-4032,by omega⟩
              rw [show 4032+(i-4032)=i by omega] at h
              exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<4060 → wantedMask (newAt (0+i.val))=get4 s18 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<4060 → wantedMask (newAt (64+i.val))=get4 s18 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<4060 → wantedMask (newAt (128+i.val))=get4 s18 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<4060 → wantedMask (newAt (192+i.val))=get4 s18 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<4060 → wantedMask (newAt (256+i.val))=get4 s18 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<4060 → wantedMask (newAt (320+i.val))=get4 s18 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<4060 → wantedMask (newAt (384+i.val))=get4 s18 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<4060 → wantedMask (newAt (448+i.val))=get4 s18 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<4060 → wantedMask (newAt (512+i.val))=get4 s18 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<4060 → wantedMask (newAt (576+i.val))=get4 s18 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<4060 → wantedMask (newAt (640+i.val))=get4 s18 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<4060 → wantedMask (newAt (704+i.val))=get4 s18 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<4060 → wantedMask (newAt (768+i.val))=get4 s18 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<4060 → wantedMask (newAt (832+i.val))=get4 s18 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<4060 → wantedMask (newAt (896+i.val))=get4 s18 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<4060 → wantedMask (newAt (960+i.val))=get4 s18 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 53, newAt (1024+i.val)<4060 → wantedMask (newAt (1024+i.val))=get4 s18 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1077) : newAt i<4060 → wantedMask (newAt i)=get4 s18 i := by
  by_cases he0_8 : i<512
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

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
