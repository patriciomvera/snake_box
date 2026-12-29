import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
  let v : Nat := (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x1842d005cc16e08d81bf05a81fe05b4a60063410e043413004bc12d04b8a5f03701e9031c1e1030ca5e01d4a59069c05c067819d290ca3001c40db01d00730238087049c08a04ac12400cc03404d805202fc129049812501380bc02ec0f403c00ef02d00b302c0090024408d0110040 else 0x64819106401ab06b82dd06a41ad0b703be06b02db2a58a86296c3c006001780c1c17705ec35005e817505fc37d0c141760d381792b8cad0298c2c604541140c981370b5c3222b3ca6203780df03880e10ab83210aa80aa033031e298407701e007a01e40990a942d32a1403a0b642d1) else (if page < 3 then 0x39850104040d6034c4fe2b9cad4299c07b01f007f01f84c20274a8701a04be2b98ad3299824d0e40251094026b098426509a04160988418114c23e09002410e104000e0044008fc3820ff83560d5443d0d501d607bc3290f101ee0ca032a0f0c1ed0c9c30d0c303fb0c2cad129902c7 else 0x9542701650248151824a152024b1524247161854509245a5151c1fa0844527082c5a31494a6b0764b642a281ba13c01cc13bc58313b81932d30b412b7cacb2a68a892970a26062c18513b0188148c18a150c5212d44b452b58aae29a4a4c12d8117046c11a2bcca68292c0e303900e7)) else (if page < 6 then (if page < 5 then 0x110c44716a8614103040b107441f2daca8c0f98404101c408162cb542d24b362bacad90e4456418183ae187c6020ec062c181061d0e2038e153c5f418443580d7452b0d68528183c30f0c504f513c44f317c4b782d9cb4e2b80a8b2dccb6e2d4cb472cccaea2b5cab129b0552095c256 else 0x584165058c7471bc46f01bbc6d31c987231b380eb1d247451d1071e1c647181c5c0af1bd40831be86f71bd86c41b0c6c200fc48b17644921768b9c2e6cb822d80b572d2cb392c9cb192bf8aee2b70a7216e84621184460117c5c52e04a71113044a115c4592db0a9e10a044411185a8) else (if page < 7 then 0x22302f90bf82fa0bf07081c1c8451c0c84421a42cc0b346e11b80862217c6de217829a0a6c2c3212c2c12120847096425a097825d097025b1e4480a1f207c71e247f31fc878c205880b202022b08b022f08b822d1ed87e520247e207f07e31f9072b1f7072806f06d91b607a9057c160 else (if page < 8 then 0x10e07e822587e623787ea22547e9237040f1f387d222087d022008e10fc03f40fc43f30fc886e1ee08db1ef486d1ef086c23608e30f283c90f208d4232079d1e5887b1e6489f1e6c8af21e489d0dc43770dc83750dd073e0d083460d147571d588501d4884f224431a1cd07332234731 else 0x25c096f13804df25546e91ba09561b9c6e61b9494b252882112084871214484120c49a1258497126c498127049f129049920a849d12804a22490468119c4661194464203c81222cc80c20508b5203481022c481522d880e23d881122c8910204c8b423cc44d1fe47fd239c7fb22888e6)))) else (if page < 14 then (if page < 11 then (if page < 10 then 0x17485d1174082e27485bf16f881d2060991207c819264c820206899420709b2264081e271499216b88012014986200c9c326145a0163c7da1f547d826bc96716007a81e889651e94983258095f1e9c98e258898114f453714e053b14e8539146475f1d789771cf073b25e073a1ce4738 else 0x1a0891427209c919f067819d067619d466919a0667199466623e88fd26d88e0197c65e197065d23ac8ea27948c218e463819086461928643191c64d1910648193c64b1914649194064c19388ba230099922f099522f899727e48a822b4988278c8ab1830885222896d221c96a22205ee) else (if page < 12 then 0xa746aa1a886951a2068019b0630188860b17ac5de171c5b916ac59e15ac55114b050b13d84ce11cc45c112042210243b20e3c35e0cbc3150b9027409301f506d418c0508108029092f24cc9342768a0624d49db281ca081a7c69d1a6c69a24606921a4068e1a3068d1a146841a0c681 else (if page < 13 then 0xf843790de03610d8034a0d243390cc43000bfc2f00ba02e70a5083c15ec2930a1c2320868168053c14e00b002b00a86bf00c002900a057a00bc536009802500900220084020007801d007002e0064016123c3c60f142bf0ae82b40accb9f2e74a0e1980a0518f892e12288d30edc842 else 0x30e4c382ee4bb82edcbb609e8c3230c4c3030bcbb12ec0c2d2ebcc2c30ac1fd2eb0bab30a4c2806f4c223084ba43080ba6307c0ae2e88ba3307803e2e840111a8069319f45cb1a4465a15f463c14fc53e147850e13904e3122043a10e44260fb83ed0fb03f80fa03f70f943e40f8c3e2))) else (if page < 16 then (if page < 15 then 0x17bcbe831a05e03198c652f90c6331885a12f88c602f84c5f1604be02f7cc5d2f78c5c15b4c5b3168c593160c573158c553150c53313cc4e3134c4c312cc4a2f2cc492f28c48311c3f92f24c462f20c452f1cc440f40c432f08c423104c400de8c3f30f8c3d30f0bbd30ecbbc30e8bbb else 0x14141b406c44ca06cc1b2161058215d84b215c456f196c5ac163456c161457515c056e02b403c00f42b80ac827609dc28102980a7067c03600dc03815f0027007c20e0818018073c01706f80d2017c055008c01b0054013036806f00b401a00500121944c732fbcc6f1834beb31b0c6b) else (if page < 17 then 0xecc3b40ed483b20e88381ff87511fd87f41d387e01f7c74d1f741db1c087011f2c7c91eb87ad1ab88e91af86bc20087fa1f5c7cf1f187371cbc72d1c9c7251c7c71d1c687161b906dc1b686ca1b206c51b046bb1b2c3c7194832e14202e3133461617e45ec09e45f3179450707c85a4 else (if page < 18 then 0x3148c513140c2530908df282ca0a282489825fc89925f48712574872256c8592170948216c85a20dc84027889df1fc47ee25f07f0271897b1fbc9c425e89c21f147c225689b325647c325609ae26b49ab26a49a726c49ac26a89a813f04f912e04b912a04a921588d721548d62354836 else 0x31e4672230419a17186ec1dd854a101467a18280570ff48071a6059d16ec12c11c810b154081710fc8c304586712830035201879c19cc7611b00bf71aac0041c508ee1d886fd094ca0d1c5416419e4c6915f88f51abc6b10f608ed2e7834c18ac9c11ab4687)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0xba8ce50000443015c3e000b42a4076005e012009100a825401f8036007805f00b006200a42cd00ac059169805c01842120f4803f191470901c003201fc29c00c408e0108a200254636008803b0070463034807c00b804e12042c316d85a5213803e01c844b0080355005c88907ac1ea else 0xd002501a804401a005501bc06b0158051012c04c00d404110e488c01c40640b0803000e808a009c028023cce501b4033014c0383394ce516c0ce505e4c20024c01800dc4750100039022005b17e0478018c01f01940761b24ce500bc07933946b6339407a2808ce501a406e012801d) else (if page < 3 then 0x3394ce533944533394ce53394ce53394ce533940e63394ce53394ce53394ce53394ce533940843394ce50230ce53394ce5339408b3394732006c082015001933940890118021254002301dc01a036829b3394050009008d16bc9570124047013c91f0114ce533940903394ce5014804d else 0x2864ce5339437033942ba3394ce53394ce53394ce53394ce53394ce5287cce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce533940093394ce53394ce53394ce5)) else (if page < 6 then (if page < 5 then 0x798ce53394ce5339473d3394ce53394ce53394ce53394ce53394ce53394ce53394ce5339474833944203394ce533941503394ce53394ce53394ce53394ce5280cce53394ce53394ce533941513394ce50db4ce533941143394ce52244ce53394ce53394ce53394ce53394ce53394ce5 else 0x3394ce5339495f3394ce533948f213dc8a63394ce53394ce533944553394ce53394ce53394ce53394ce53394ce53394ce53394ce517d8ce53394ce53394ce51ab0ce53394ce53394ce50f34ce53394ce53394ce53394ce53394ce517ccce53394ce53394ce53394ce53394ce53394ce5) else (if page < 7 then 0x3394ce53394ce53394ce53394ce53394ce53394ce53394ce533948383394ce53394ce53394ce51094ce53394ce533944263394ce533944273394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce5 else (if page < 8 then 0x3394ce53394ce53394ce53394ce53394ce53394ce50c34ce53394ce533946d53394ce53394ce53394ce53394ce53394ce53394ce533948a83394ce52860ce533943e633948a73394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce5 else 0x3394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce51b58ce51b50ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce5)))) else (if page < 14 then (if page < 11 then (if page < 10 then 0x3394ce53394ce53394ce53394ce533946ca3394ce51be0ce53394ce533946f73394ce51bd8ce51bd0ce53394ce53394ce51bd4ce51b84ce51b80ce533946df3394ce53394ce53394ce51b746de3394ce53394ce5253cce53394ce53394ce533946d73394ce53394ce53394ce53394ce5 else 0x3394ce53394ce53394ce53394ce533948111ba4720142445d3394ce53394a69308447914703ba3394ce53394ce53394ce53394ce53394ce53394ce528d0ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce52658ce53394ce53394ce53394ce53394ce53394ce53394ce5) else (if page < 12 then 0x3394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce5 else (if page < 13 then 0x3394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce5 else 0x3394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce5))) else (if page < 16 then (if page < 15 then 0x3394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce5 else 0x3394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce5) else (if page < 17 then 0x3394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce5 else (if page < 18 then 0x3394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce5 else 0x3394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce53394ce5)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then (0xbc052027003ee02f014809f081040420118202100e80470810404201f8202100f8066100f80640230404201f00ec201f00e80463e1118f02780bc03e010007c0340168f02780bc03e010007c03400e8f02780bc03e010007c02c00ebe01f00b803ff00f805c01ff00d805c01f0807c02e00f8e84463809c02e00f004001d00d0032d80ec03e01bb601f00d802ed807c03a01bf807403600b8c84463009802c00e004001900b00222e10fae03700f805eb807c02e007ae01f00c805f700f806402f11085c4420f100480140040011007003001110048014006002000880380191004801400600200088038011100480140060020008803001188084022009c402200d004e2021008803f1008803c0134409e011007c201f008803e1c08e02700b802000f005001a1c08e02700b803c00f005001a780bc03e00f9e01f007801e7807c01e00b9e02f008803e7807c02200fbc03e011007de011007801e7804401e00bbc02200f005cd016804401b3403a011006da01d00880366804401a00bb402200d005c2811404a015006801c00c005e20290088026480a40220099201900880264804401200783021808c02600b0038010007,0xd980d6b0d3e0d100ce20cb40c860c590c2b0bfe0be80b840b200abc0a8e0a610a350a0809f2098e09600932090408d808c2085e0848081a07ec07be0791077b07650701069d063905d505a8057b054e052104f304c6046203fe03d003a203740346031802eb02be029002630235020701da01ac017f011b00ee00c0009200640000) else (0x13605b01d807c03801b80c802d3605b01d807c03801b809802d3605b01d807c037019009802ddc06e02700bf701b80cc02fdc06e033013ee033013805ff01b80cc02ff80dc066027ee03901b80cf901b80cc02fc80dc06602799846e6611799843ecc076037019f102080c4023c4062029008f102080c405304062029008f101880b4023c4082031016c101880b4023880b4052011e203101780478810406202fe203101780a7101780a4023c406202f016e202f01680465e12d9784a65e1119702b80dc03e01800bc0540269702b80dc03e01800bc05400e9702b80dc03e01800bc04c00ede03f01780aef015809c01ff80c405e027fc06202f015cb42532d088cb015803c01800b40540240064b015806c01800b40540240064b015806c01e00c005a02a0064b015806c01e00c005a0240066d01880b404bb407a02d015e202d0158096540aa03500e805802b011002af01680ac017d80bc05a02b948446500a801c00c00520260120022500a803400c00520260120022500a803400e00600290130022500a803400e0060029012002310148094013c80c4052025d2039014809e4e1179302980cc036014009c044006ce037017809f380bc052027,0xde10d7d0d190cb50c870c590c2b0bfe0bd10ba40b760b490b1c0b060af00ada0aab0a7d0a4f0a2109f309c509970969093c090e08e008b208850857082a081407fe07e80784072006bc068e06610634060705f105db0577051304af044b041d03ef03c2035e0331030402ee028a022601c2015e0131010400d600c0005c002e0000)) else (if page < 3 then (0x14c06601b00b80500268110019b40ba04d025cd025811401b6c09e04b005cf026812c0176c09e04d025d2425b49094d242234806401600a004902301100114806401a00a004902301100114806401a00b005002481180114806401a00b00500248110011a40b2049023c902381140134708bcf024811c00f5c09e049023d0425b41094d0422340040010407c03c01c00c004140060020008203e01e00e006140060020008203e01e00c004140060020008203e01c00c004182081020808704082031010e08104072021c102080f40430204101e80e6080f4072021c102080fc0738204101f80f7f80fc06e01ffe03f01d807ff810407e01ffe04101f80bff810407e0378203f01b80bff810407e03b8203f01d807e080fc07602f8203f01d80dfe810407a02dfa03d01d80b7e810407a03b8203d01d80b6740ba03d00f8076032015006bd80ec06601bf603b01980afd80fc076033fc07603300dfe03b01980afd80f407602bf603d01d80cfd01d80cc037e80ec06602bf204101c80a7c80e406e029f204101c80de080e406e0299b84a66e1119b02d80ec03e01c00dc064026,0xcfd0c990c6b0c3d0c0f0be10bb30b9d0b870b710b0d0aa90a4509e109b30985096f0941091308fd08e708d1086d080907a50741071206e306b406850656062805f905ca059c056e0540051204e404b60488045a042c03fe03d003a20374034602e202b402860258022b01fe01d001a201750148011a00ec00be0090007a00640000) else (0xb0038010006102e01600a0020c205d02c80870817c0ba059fe05f02b807ff817c0ae04ffe05f02d807ff817c0b604ffe06102f807ff81840be04fc205f02b807ff81840be057c205f02b813f0817c0b601ffe06102f816f0817c0b604fae03700f805d02d015009801cfa06102e8077e81840ba04dba05b0268077e81840ba05bc205d02d8136b6111ad03680f405e02e016c09401aac854eb2117ac03600f005902b0150090018f206102c8126c815c092019f205902b8127c81840b2057c205902b8126ac0d603b01780b0057023005aa614ba9851ea612ba9849ea611ba9845ea610fa9840f881840a2011e20510248047881840a2049e20510268047881840a204de20510278047881840a204fe205102781369e14da785269e129a7847e9e111a7842e9c0ce03701780a004f025011a9c0ce02f014009e04a023003a9c0ce03701780a004f025003a9c0ce03701780a004f023003a9a12fa684469a10ba603300b8050026812808800ca603300d8050026812808800ca603300d805c028013409400c,0xc280bc40b960b680b3a0b0c0ade0ab00a820a540a2609f809ca099c096e094008dc08ae08800852082407f607e0077c0766075006ec06be069006620634060605a2058c05760560054a0534051e050804f204c404960468043a040c03de03b00382036c03560340032a031402fe029a023601d2016e01580142012c00c800640000))) else (if page < 6 then (if page < 5 then (0x7d03d816c077fc0fa07b01dff03e81ec0b7fc0fa07b035de01f008003c81d80d005801c5e01f008003c81d00d005801c7903b8164073e40ee06901cddc2a77708bdd81ec07803b81c80cc05601b7f03b815c06ffc0ee06701bff03c81dc06ffc0f207702bdc429b710a4dc428371096dc42537004001c40dc06c0340140061e20710348147c4102071034f881c40da031f104081c40dbe207103681a7c40e206f018f882040e206ff103881bc0d3e207103781b7881bc09e02ffe07103780bff81c40de04ffe071037819ff81c40de06be206d02680b7e81c40da02dfa0710368137881b40ca02de206d0328137e81c40da06be206902480a7c81c40d2029f20710348127881a40ca049e20690338127c81c40d2067b18576c6153b1852ec612bb1845ec215bb0855ec214db08526c2141b084b6c2129b0847ec2111b0038010006102f01700b0050b0038010006102f01700a0020b0038010006102f01600a0020,0xb0b0add0aaf0a810a5309ef098b095d092f09190903089f08710843081507e707d107bb07a5078f0779071506e606b706880659062a05fb05cc059d056e0540051204e404b60488045a042c03fe03d003a203740346031802ea02bc028e0260024a0234021e020801f201dc01c601b0019a0184016e01580142012c00c800640000) else (0x3401600910470230110010d0058028012208e0460043401600a00488238110010d1050824411ba20910468226c412208d044d0824411a089cf057823c10f9e0af047822ebc13e08f045e7824411e087cc056027011a08a04200333415a091046e6827412208dad04e824411b9a0ad046822f3412208d045d6824411a08b9d0488234117940aa04d023811808b005508264122089c80540260112086042002324152091044e48264122089a904c824411392091044821ea4122089043cc8244112087c6053025811c088043801a040e2061020c081f40e20618103f81c40830207f0388186fe17dbf85e6fe161bf853efe14dbf8526fe141bf84eefe137bf84befe12dbf84a6fe111bf03f810007f03d01d80dc05ebf03f810007f03d01d80dc03ebf03f810007f03d01d80bc03ebf03f810007f03d01b80bc03ebf03f810007f03b01b80bc03efe07b03b817efa161be8446f80fc04001f40f407403600f2f80fc04001f40f406c02e00f3e81ec0ba03dfa07b03680f6f6153bd846ef40fa03e01ec0e406a02d00ebf81ec0b603bfe07b03580eff81ec0d605b,0xcca0c740c1e0bc80b990b6a0b3b0b0c0add0aae0a7f0a5009fa09cb099c096d093e090f08e008b1085b082c07d607a707780749071a06eb06bc06660637060805d905aa0594057e05680552053c0526051004fa04e404ce04b804a2048c042803c4036002fc0298026a0254023e01da01760148011a010400ee008a005c002e0000)) else (if page < 7 then (0x1760af05682aee01600a90530290110028e805c02c01520a605200a3a01600a90530290110028e805c02c01520a604400a3a41520a7044dc82a414e089e9054829c14b520a70528226e41520a7052df82dc15e0a7e605b02a014e0a2043009b9816c0ae053828810c026b7057829c10fce0a9053821f9c16e0a9053f382bc1520a7af054829c10f6e0af054829f901680a80528288108024e405a02b014a0a20420093941520a5012f282d41520a5ad054829404bca0ad0548296d415a0a9052e0028413c09c04c0240041c00a104f027013009001070030014209e04e0260041c00c0050827813809001070030014209e04c0240041c00c00508270130090010708304142091e1060828413fc20a104f82670414209f04cd0827c132091e1050827c13b820a104f82768413e09d048ff837c17e09fe106f828413f820bf050827ef814009f04d025811c01ede050027c134096047007b7817c0a004f826811c01ede05f028013e096047007b7817c09f04d025811c01edf05f827c12fbe0bf04f826f7c17e0a104fef828413e09bdc05e028013a09a0460072fc17609f04ded82ec13e09bbb04f826c117b609f04e826e7c13a09b045ec02e014009904b0220031ae09f04b821edc13e097043db827c132097b0050024411c08c0440043401400910470230110010,0xf410f120ebc0e660e100dba0d8b0d5c0d2d0cfe0ccf0ca00c4a0bf40bc50b960b670b380b090ada0a840a2e09ff09d009a10972094308ed0897084107eb0795073f071006e106b206830654062505f605c705980569053a04e4048e043803e2038c035d032e02ff02d0027a024b021c01ed01be018f0139010a00db00ac00560000) else (if page < 8 then (0xfa05f02f01760b205500ebec1760ab04dfd82ec1660abbb05982ac137f60bf05d82cefc1760b304ddf82ec1660abbd05d82cc1377e0bd05d82cf001720b605a02a0130038f905c82a4133f20c105c8267e41820b9054e082e416e099c105c82dc153820b905b82d6f81700b7059029812c036f605f02e016e0b204b00dbd81700b7059029812c036f605f02e016e0a604b00dbd817c0b7059029812c036f705b82cc14f6e0b3053825fdc17e0b7059df82dc166097bf05b82cc14f720b7059825ee416e0b3053df82e416e0b3c105e82e416b760b705980ceec16a0b3019db82d4166033bb05b82d4167010788304163e20c10588247c41620a9048f883041620a9f105882b4123e20c105882b7c41620af048f883041620aff105882bc153e20b105782b6f81600af055029811c02eee05f02c015e0aa05300bbb81600af055029811c02eee05f02c015e0aa04700bbb817c0b0057829811c02eec05e02c015a0aa0520232f01600ad055029011802cec05e02c015a0aa04600b3b01780b0056829011802ced05682ac11b7a0ad0558237b415a0ab052d682ac14a08dbd05682ac14b7e0bb05782afa81740ac055828811402abb05782ac117d60ad055822fac15e0ad055d782b415608b,0xe580e020dd30da40d750d460d170ce80cb90c8a0c340c050bd60ba70b780b490b1a0ac40a6e0a1809c2096c093d090e08df08b008810852082307f407c5079607670738070906d906aa067b064c061d05ee05bf05900561053204dc0486043003da0384032e02d80282022c01fd01ce019f01700141011200bc008d005e002f0000) else (0x75833c19a0cbdb0678334197d00d8068032418c0880247403601a00c90620220091be0d7067831f9c19e0c7043eb833c18e087e706b833c18fce0c9063821f5c1920c7043e7832418e087e7067832418fae0cf064831e000c105f02f01700b00506082f81780b805802800810006082f81780b80580102000c105f02f01600a00204001820be05c02c01400408003041780b80580280081010608284083820b10508107041720a1020e082e4162041c105e8284083820bd05881070417a0b9020c041820bf020e082fc14204180830417e0a1c105f82c4083820bf05c81070417e0bd020c041fe0c105fff030017e0ba05b02b807dfc0c005f82e816c09e01f7f030017e0ba057027807dfc0c005f82d815c09e01f7f02fc1740b6057027807dfe0bf057827ffc17e0b704fff82fc16e0afbf05b82bc13ffe0bf05d827ffc17e0bb057df82ec15e09fbf05d82dc13f7e0bb05b82bffc1820bf04fff830417e0afc105f82bc13ffe0c105f82df0417e0b704fe082fc16e0afff06082fc177820bf05d827f0417e0bb057e082fc1760b7c005e82e81680ac04e00f3f417a0ad04efe830417a09dfd06082f416b820bd05d82770417a0bb056e082f41760b5,0xdeb0dbc0d8d0d370ce10cb20c830c540c250bf60bc70b980b690b3a0ae30a8d0a3609df09880931090108d208a308740845081607e707b707880758072906fa06cb069b064505ef0599054304ed04be048f04600431040203d303a403750346031702e802b9028a025b022c01fd01ce019f0170011a00eb00bc008d005e002f0000))))) else (if page < 14 then (if page < 11 then (if page < 10 then (0x8003841bc0dc06802800c10007083781b00d00500182000e106e03601a00a003070837c1a20a18083fc1c20dffe070037c1b40ce04f017bf81c00df06b033813c05eff06f835c13fbe0d7067827ffc1be0d7067ff837c1b609fdf06d833c13ffe0df06d833ffc1c20df04ff0837c19e09fff070837c19fc20df06b827ffc1c20df06bf0837c1ae0cfe106f836c13ffe0e106f836f841be0db067f003741b40d406602700b9fa0dd0668277f41c20dd04efe83741b60cde106e836c13bfa0e106e836f841ba0db066fd03781b80db06502680b5c00d906b035019009802c7c83841b2099e106c8324133c20d906b8267e41c20d906bf083641ae0c9f606f03601ae0c604b015bc41c20d1048f88344192091f10708344193e20d10668247c41c20d1066f8834419a0c9e10688334193e20d10678247c41c20d1067f8834419e0c9f1068833c19bdc0de068033c1940c60276f034019e0ca063023809ddc0d0067832818c08e0277703781a00cf065023809ddc0de068033c18c08e02777037819e0ca063023809dd80dc068033418808c0266e834419a08ded066832c11bbe0db067832fac19e0cb045ed833c19608beb06d833c197d60cd065822f6c19a0cb045e7833419608b,0xe340ddd0d860d2f0d000cd00c7a0c240bf50bc60b970b680b390b0a0adb0aac0a7d0a4e0a1f09f009c109920963090d08de08af08800851082207f3079d0747071806e906ba068b065c060605d705a80579054a051b04ec04bd048e045f0430040103ab035502ff02a9025301fd01a701780149011a00eb00bc008d005e002f0000) else (0x7f03ec1e40ea06d02e80f5fe0fb06d82effc1f60eb06dff83f41f60db8003e41ec0f407403600f10007c83d81e80e805c01e3e41ec0f407403601700788003e41ec0e806c02e00f10007c83d01d00d805c01e3f81f00f707903981ac076fe07c03dc1e40e605b01dbf81f00f7079035816c076f807b83c81cc0d605b01dbf81ee0f2073035816c076ff07b835c16ffe0f907b82dffc1f20f706bfe03e01ea0f20720350169f80f807a83c81c80d403a7e03e01ea0f206a02d00e9f00f507903901a80b403a7e03d41e40e406a02d00e9fa0f507282d7e41ea0e505afe83e41ea0e58003c41dc0ec07403401610007883b81d80d005801c2000f107703a01a00b00387883441620718083c41620718083c41a2071f107482c40e3e20e906881c6020f107481c7c41da0b1038f883b41a20718083c41da071f107683a40e3e20ef05881c7c41de0d1038c041e20ef038f883bc1d2071f107783b40e3e20ef06782bffc1e20ef057ff83c41de0cff1077839c15fe20ef073833fc41de0eb057f883bc1d60cfff07883bc1d7e20ed06682b7f41e20ed056f883b41ca0cdfd07883b41cbe20ed07582b7e81dc0ec075832815406af10748324153f20f107482a7e41e20e9064f883a41ca0a9f10748394193e20e907382a7d81dc0e8073831814c066,0xeff0ea90e7a0e4b0e1c0dc50d6e0d180cc10c6a0c140bbe0b680b120abc0a8d0a5e0a2f09d90983092d08d708810852082307f4079d074606ef06c0069006600631060205d205a305740544051504e604b704870458042903fa03cb039c036d033e030f02e002b102820253022401f501c601700141011200e300b4008500560000)) else (if page < 12 then (0xd2809202081ff03ffe81f7ec0f7f2079f703bf781bfb40dbd2069e5032f081877c0bfba05ddb02dec8167440a39e04fcd026e5812f240938e047bf01fde80f6ec07772039b701bd880c6bc05f5a02dab015d480a69c04f420219f00fcd806e5c02f220118f007c68036240130107883841830107c83c41830107e83c41830107e83c41c30107e83e41e30107f83c41830107f83c41c30107f83e41e30107f83f41e30007f83e81ec0ee06f01fa000ff07d03d81dc0be03f4001fe0fa077037817c07e8003fc1ec0ee06f02f80fd0007e83e81e80ec06e02f2000fd07d03d01d80dc03e4001fa0fa07a03b017807c8003f41f40ec06e02f00f9fa0fa07a03b01b80bc03e4001fa0f4076037017807cfe07e03ec1e40ea06d01ebf81f80fb07903a817407afe07e03ec1e40da05d01ebf01f60f2075036817407a,0x9cc09b609a0098b09760961094c09370922090d08f808e308ce08b908a4088f087a08650850083b0826081107fc07e707d207bd07a80793077e07690754073f072a0715070006eb06d606c106ac06970682066d063d060d05dd05ad057d054d051d04ed04bd0466040f03b80361030a02b3025c020501af0158010200ac00560000) else (if page < 13 then (0x6002d8080036f305700bb5415c02eba05700e805d6c0ae01b00bbcc15802cd505600b2b00aa02cb605600d8059e60a80146a82a0051500550145d02a0074028b605400d8051e6023d5051d181575404754047aa09e00f5b027806c01ef30480042e812003a0085b024006c010fe03f0017f00f8005f803c0017cc10be6005e6005e00300016140abaa005ce042813b3809c005cc026001720090005c00200016e8074005b601b0016b805c005ac0160016a0050005a3002cf007800b20010002fa83c41820750388107d41e20b303a81c4067e20c105981c4082033f507882940ea071012fa830414a0750208097c41660a503880cc04b820b30528104066025fa06c834bc00d90693ea0f4fa81d3e20f0f881c3820c0e08103660b2d980cb4a0a4,0x90b08dc08ba08980869083a081807f607d407a507830761073f071006e106cc06b706a2068d067906570628060605d705a8058605640542052d0518050404e204cd04b80496047404520430040e03ec03ca03a803860364034f032d030b02c20279023001e7019e0155010c00e900c600b0009a0084006e00580042002c00160000) else (0x2f21746f1173eea16fc447748b7a223ba05bb111dce2dc888e22051008adf16aede16a6dd169edc1696d5165443b6a0b2621db50595b4c59110eda62c9da42c8c3809c00e5942bf8866c915f4433648aff640afb0c02600315a0aab598aa7550a7e20baa8541aa420baa453f82811400aa8052b103d3e103d3e295c0c08600352a102c080840027f03cc0fdf80f303e7c03cc0f1f00e003c0183f01aa07cd5039f98157c01aa070f3067013b5419c04ed50660133300aa04cf3064012354190048d50600103cc17403ad505d00eb3817404e01d7f02d80fc036fc05b01f006df00b603c00dbcc16c036e005b018006daa0b601b5b015406d9c0b602700db3016c04c01b6402d8090036,0x84a0832081a07f507d007ab07860762074a0732071a070206dd06b806a0067b0663064b0627060205dd05c505ad0589057105590534051c050404ec04c804a3048b0473044f0437041303f103cf03ad037e035c03470332031002ee02cc02aa0288026602440222020001de01af018001510122010000d100af008d005e002f0000)))) else (if page < 16 then (if page < 15 then (0x9981cc066e30703132f16381cc80e4032704378f02377ef036d896f781b77771b6e5a06d016b6e1b1c4afb70d93b68d8a257db46c79581ac056d906b312aec63588957631acf621abc4abb10d632a03500a9ac8d3fac0d3bab8d37a78d17a70d13a68d0fa28cefa20ceba18ce7980c9b978c97970c93930c73928c6f920c6b8e0c46237c70625c6c62111be36311e34310c6c0b601b62430788d712184711183446b888c1f880c16235c4060d8d0168034c205fdc1c5f9117e0e2fde0c2fce0a2fbc5c0ae0175fc2f4dfa2f3df82f2df62f1de82e988a6f41756f31744453798ba7790b9e229,0x730070c06e706cf06ab0693067b0656063e0626060205dd05c505a005880564053f051a050204dd04c504a104890471045904410429041103f903e103c903b103990381036903510339031402fc02d702bf02a70283025e02460221020901e401cc01a80190016b0153013b012300ff00e700cf00b7009f007a0062003d00250000) else (0xba05b025f702b805eb811c02fdc0ae047be05700bd902b805fb81640af7c0b2057ea055aa045ba055b2055f3039ed816f5c0af5203901680ac054b6057e6055b6055ae055a503280d405a027012c0154606301980ac048023801a8c0c6033015809c0470037501a8097501980966407201d00d80680330114c816407201b00d0066022cc0471a04d016803c01c00d802a3409a02d00e803801b0054201900bc5812c03600f006002e0068b02580ac01e00c005c00d1604b015806c01800b801b540ab5400ba8016a8077500ef400b540339002f40332c05600b8e017003c7007801e280165002e8016400b1600b87003c280163002d801780167207901cbab1d0fa01cac4d7d00e5b3503a80d5cb0e2e267e58719e54717,0x8bc089b087a08590838081707f607d507b407a0078c07780764074f073a072506e806d406c006ac0698064105ea05930572055204fb04a40491043a03e303c3036c031502be02a902950282026e025b024902350223021101f001cf01ae019a0187017601650150013b01260113010200f200ce00b6009100790055003000180000)) else (if page < 17 then (0x7902d81680b305100cbc81740b40598288065e40ba05b02cc144032b3051d5828e94147ba0bd04eee827411bba0a104ede828413b4209d046ee82741377a09d04dce826c11b4209d04ded02e813809b045006b64132089b904c822764142099b9050826764132097b904c825f5016809c04c02135416baa085b5042ea8276d413baa099b504cce82672c15608bcb04d822eac13608bcb047822eac11e08bcb046822eac11a08b9b046822e3c11a08bc7053821f1c12e087a704b821f1c112087a7044821e5c1120878f044821e9410b16087e6033ea073f606b015ed035812fb819c04fdc0ce047eb035f3819f940cb6203901a80cc0640116b033eb032fb02d812ee816c037ec0ba05b,0x84f080607bd0774075f074a0735071306f106cf06ad068b066906470625060305ba0598057605540532051004ee04b2049d04880473045e04490434041f040a03e803c603a403820360033e031c02fa02d802b6029402720250022e020c01ea01d501c001ac0198017701560135011400ff00ea00d5008b00770063004200210000) else (if page < 18 then (0xcec661ce865fce465dafc569af8567f3059fd83cfdc1e7ea0f3eb06582afec1d60cbed07582afb41d60cbe7063829fdc1ce0c7e9073829fa41ce0c7e50628297d41ca0a5f50728317b41ca0a5e90728297c81d40e6072028bcc147d60e5e7072fd836c137b60cb04dfd836c197be0db04dfd837c1b7be0db065ee836c137f60dd06dee836c197be0dd06dfb835c12fae0c704bfb835c18fee0df06bef835c18fb20d704bec835c18fbe0d906bfa8357741abb20d5f206d03581a9b60d7f306aed83575c1abd40da067033019604aea06d033019608a0257303381900c7043011b981ac0c8063821808dc80d40640314108044e406a033018a0840225c82d414bea0b5059da82cc14b7a0b5059dc82d4167e40ba05b02d01660a2,0x8d008b808a00888087008580843082e0819080407e207c0079e077c075a0738071606f406d206b0068e066c064a060e05f905e405cf05ad058b056905470525050304e104bf049d047b04590437041503f303d103af038d036b03560341032c02fd02e802d302be02a90260021701ce0185013c00f300d100af008d006b00490000) else (0xaa852b07c03cc19c0be05c82c010007f03c81c80e206e02f01600a805002780e002e00ef305f02c00f1e60cf05f02c3cc160016f305f82c00f805fe805c02c01520a404479833c13e08ff303f817c09fe60b003c017806fe60e106481e3cc1c2078034ca01e60a803c80980220078003cc072037f3058027bcc16007ef30580166fc0f303f81d80dc05ef3027804401fe607f01fc780bc02000f806802c00e8003cc0de04f8003841b00d0067830413f0007980f4077e60e00584b81e607f01800bc05400e8003cc152078afe0f3aa852b005001a3410c0277cc160091f306882e00f17c0a004f826812c08ed605b026012e086eae273a2045021810902011002800c004da04f027013608ab5057f05adf02c015e0aa053023b5813c09804b8226c0080030816c0b00500106c7079ed02e813809b0456803341600a004f8244116010f307782e00f1d08e0bbc0db66c702d015b660bb05bea03041680a104f8213841a80c105a0284109e40b305100ec06ba505afc0349fc0fc07c03c81e00ea07300b3a11c5c1d40e603f81c40dffc0fc07c03c81e00ea073036b501820b40508244109d08db60ea06d01fc0fa07b,0xd780c5c0c2d0bfe0bdc0ba00b570b280af90abd0a8e0a5f0a0809d809b609940972092808f908d70880085007f907c907a707500720070806d606b206900661061805dc05c405950558051c04f704ae0472041b040303c703640335031d02de02bb0272022901ed01d701c1015e010500a200590000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1210 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<3193 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank) i else 0x100000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000108000000004000420100000000000182064000411180000100000000804000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<3194 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<3194 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<3194 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<3194 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<3194 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<3194 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<3194 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<3194 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<3194 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<3194 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<3194 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<3194 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<3194 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<3194 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<3194 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<3194 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<3194 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<3194 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 58, refAt (1152+i.val)<3194 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1210) : refAt i<3194 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_9 : i<576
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
        · by_cases he7_8 : i<512
          · have h := seedPg7 ⟨i-448,by omega⟩
            rw [show 448+(i-448)=i by omega] at h
            exact h
          · have h := seedPg8 ⟨i-512,by omega⟩
            rw [show 512+(i-512)=i by omega] at h
            exact h
  · by_cases he9_14 : i<896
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
        · by_cases he12_13 : i<832
          · have h := seedPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
          · have h := seedPg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
    · by_cases he14_16 : i<1024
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<3194, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1210) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<3194, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1210
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f580fa8029a017306d5005cc1b7c017306eb005cc1bd401730701005cc1c3401730717005cc1c9401730727005cc1c640173070f005cc1c14017306f7005cc1bb4017306e1005cc1b8c017306d9005cc24ec017306dd005cc1eac017307b3005cc1b4c01730845038f4029e122e0764804dc17fc01370601004dc185401370603004dc18640c09009180488026e0c26009b82ff8026e0c3a06008048c180c012306210302401fe047a007f811d8202a00f30729003cc1c7400f30711003cc1c2400f306f9003cc1bbc00f306d7003cc24a400f306e1003cc1c7c00f306ed003cc1cac00f306f7003cc1c6400f3070f03824006e0bea001b83f48006e0fde0274800bc1a94002f063d000bc2444002f0457000bc2434002f0607000bc184c002f0603000bc1814002f03bf000bc0f04002f0685000bc03840d29000d84778003611ea000d8323800360c92000d8308800360c0a000d835c800360c2a000d835d800361216000d8309800360c16000d8306800360c0e000d830480036127e000d847c800360da2000d803c800360b92000d81d8800360772000d81d6800360cea000d832a800360cfa000d803f800360252000d811b800360122000d84a7800360482000d800d80036127a000d800b800360136000d80068029e017600a780618029a012308f50048c1814012308ef0048c1844012306150048c184c012306070048c1824012300790048c11140123090b0048c182c0123060d0048c14cc012303bb0048c23cc012308f10048c16640d6d007f847a801fe0c0a007f8477801fe0c22007f830a801fe0c26007f8303801fe0c12007f803c801fe089e007f8485801fe0c16007f8306801fe0a76007f81dd801fe11e6007f82c781ad2003708f5000dc1814003708ef000dc184400370615000dc184c00370609000dc242c0037060d000dc01e4003703ad000dc19f40037060b000dc09040037094f000dc0244003703b9000dc1954003703b5000dc19b4003705c9000dc006c00ff007f005cc2574017300c1005c4024611ea009183028024611de00918308802460c2a00918309802460c0e009183048024600f20091822980246121600918305802460c1a009182a080246077600918478802460aea06b2803cc23d400f30605003cc23bc00f30611003cc185400f30613003cc182400f30607003cc242c00f3060d003cc182c00f30939003cc195400f300df003cc251400f305ad003cc255400f30957003cc256400f30223003cc110c00f3041d003cc106400f3067d003cc1a3400f3095b003cc01e4012309410048c257c012309610048c246c012309370048c258c0123066d0048c1a7c012305e70048c25940123007d0048c06b4012300070048c1a9c01230091012ac259c04ab0171012ac125c04ab05d500b4401e611ea00798302801e611de00798308801e60c2a00798309801e60c1200798485801e60c1a007984a2801e60b5a007984ac801e6044600798209801e60d32007984a3801e6083200798346801e612b6007984ab801e60c160079820e801e60cfa00798120801e6067a007984a7801e60c0e00798160801e60bf6007984aa801e60bd2007982fa801e604ca0079803c809560bce025584b28095612d602558353809560bf20255813e80956094a025581508095609fe0255815d80956057a025582f28095604ee0255812680a4200f30959003cc23d400f30605003cc23bc00f30611003cc185400f30613003cc182400f30223003cc106400f3068d003cc255c00f30265003cc17d400f3090b003cc183400f30945003cc16b400f30413003cc1a6400f30947003cc256c00f3060b003cc107400f3067d003cc090400f3096d003cc16dc00f3033d003cc16ec00f3094f003cc181c00f302c1003cc255400f305e9003cc24e400f30655003cc037c00f30663003cc234400f306f3003cc1aac00f3089d003cc1d5c00f30921003cc1d7c00f30753003cc1d3400f30747003cc23f400f30741003cc1cec00f30731003cc1c9400f30719003cc1c3c00f30703003cc1be400f306ef003cc192400f30647003cc1ae400f306bb003cc1afc00f306c7003cc1b3c00f308f7003cc254c00f302ab003cc0ac400f302b7003cc0aec00f30155003cc09dc00f307c3003cc01e404ab025501eec08a407bb069f01eec12c407bb03dd025fc138c097f0949025fc259c097f0327025fc13fc097f04bf03d3c21a40f4f06d303d3c1b740f4f06e7036c40f7612ae03dd847a80f760c0a03dd847780f760c2203dd830a80f76121603dd830580f7612b203dd830980f760c1203dd811180f76083a03dd833e80f76048203dd84b680f760c0e03dd849c80f760caa03dd806f80f76127e03dd847c80f760da203dd832480f760c8e03dd835c80f760d7603dd835380f7612a203dd80c780f76031a03dd84a180f760f4e03dd83d4824f20447096d0111c16dc044708f50111c23c4044707e70111c088c07bb03dd03464088e11ea022383028088e11de022383088088e0c2a022383098088e0c12022384858088e0c1a022384a28088e0b5a022384ac8088e067a022383f38088e08ca022382e88088e12e2022382fa8088e12de022383538088e12960223849c8088e0caa022383058088e034a022384ab8088e12ca022384a88088e12da022382db8088e0b76022384a78088e0c0e022381608088e12aa0223806f8088e12b6022381328088e12a6022381588088e056e0223815d8088e02aa022380c68088e04ee022383e18088e0baa022383fd8088e0f4e022381148088e0446097383df825ce02c207d483f3c25c40fcf05f503f3c23d40fcf060503f3c23bc0fcf061103f3c18540fcf061303f3c18240fcf090b03f3c18340fcf094503f3c16b40fcf096f03f3c1a9c0fcf094b03f3c24e40fcf065503f3c182c0fcf01a503f3c255c0fcf096503f3c25440fcf096d03f3c181c0fcf02c103f3c25540fcf093f03f3c23e40fcf06d103f3c19240fcf064703f3c1ae40fcf06bb03f3c1aac0fcf07e704b9c173412e5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x34881d8c24340763090b01d8c182c0763060d01d8c150c0763053901d8c22140763088901d8c21440763084901d8c1a440763058901d8c163c076308bd026940d4e0bca035380ee80d4e0b1206908175c178405d701cb0175c15bc0d1d02b7800680ade10f202b7843d80ade0ca202b780708194a055706770155c03840cf1027582ee809d61052027584118126a04ab05b5012ac0b2c04ab02eb017d4088e001a022384868088e1216022383068088e0c16022382968088e0a42022381bd8088e06a608d2803ac0e9400eb039f003ac21dc00eb08390497401c600e20075803a8088e0dba022383698088e0dce06d880fcc180c03f3060500fcc0efc03f303c100fcc199403f300e10333407d603f2) (ReplayFast.packedGroup 2 0x49e001a012784868049e1216012783058049e0c1a012782a18049e0a72012782a38049e0b9e0127843c8049e10f6012780708049e110a012784418049e110e012784248049e108a012780928049e024e02f9833f80be608c202f9833780be608b602f981cb80be60b7a02f9819580be605f2))))
def a0 : List (Nat × Nat) := [(6,0xf3), (11,0x1c20ce06082c414204e), (13,0x2f008003c81a00aa038), (56,0x16a0afa09c04c010404201f), (58,0x7702f81600af053021810802e), (60,0x6242bf88a4446034), (63,0x5880fe07203881bc0c8022), (72,0x1c007a83c40ea071), (77,0xfa06941e2071), (83,0x3781b1c0b4056), (92,0x31115f4452223), (147,0x70034416c0b505981f407a03b), (250,0x6f036381fc0be01f), (252,0xd982d4150028), (273,0x1de0ea06782e016a0b00548298144028), (298,0x34019e0b00548280122087), (314,0x1dc0d00678328112087), (341,0x1740b605982b806602e), (347,0xba05b02cc120010), (373,0x10007a03a01700b60308164092036), (425,0x10007a03b01780b6030817409a036), (472,0xe0068833016c0b505981f00b8036)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4af008dc0cac0691011980068046610f20119844080466121a01198485804660c1601198306804660a860119829f804660a72011980d1804660bd201198428804660d0e011983ab804660e5a0119843d804660f920119837980466109a01198318804660d720119835d804660d7e01198363804660d9e0119847b8046605f201198376804660dee0119837f804660e1a0119838b804660e4201198399804660e76011983a08046611fa011983a3804660e9a011983a9804660ebe0119840e804660f1e01198498804660f1a0119848c804660eee011983b8804660ed2011983b0804660eaa011983a7804660e920119847f804660e860119839e804660e6e01198392804660e3201198387804660e060119837c804660dde011984428046611060119844480466109201198422804660bca011981a9804660d06011982578046609560119815b804660d020119817580466004a011980ef8046603b201198161804660dba01198053804660dce011983f18046603d2011980ae804660db20119826180466040201198369804660422011980028046602d201198114804660ade068e8012c16240d21002380068008e10f2002382e78008e1102002384868008e1216002383058008e058a002383068008e10f60023830f8008e0a860023829f8008e0a72002382988008e0a8e002382f48008e109a002380708008e0c620023835c8008e0d760023835f8008e0f92002383798008e0e5a002384288008e0d0e002383ab8008e103a002383c78008e1262002383c68008e1232002383bb8008e0ee2002383b48008e0ec2002383aa8008e0e9e002383a48008e11fe002383a18008e0e7a0023839b8008e0e4a0023838c8008e0e1e002383818008e0df2002383778008e12520023847c8008e0da2002383668008e0d8e002383678008e11ee0023817c8008e0dda0023837b8008e0dfe002383868008e0e2e002383908008e0e660023839d8008e0e820023847e8008e0e8e002383a68008e0ea6002383af8008e0eca002383b98008e0e36002384428008e1106002384438008e1112002384248008e108a002380ff8008e041e0023810b8008e0032002383488008e0762002382c48008e0b1e002382578008e099a002382488008e0bee0023815b8008e0682002384508008e0eda0023806f8008e03c6002380118009602a20025809180096072e066e8011c174c0047012d0011c04bc004701310011c0464004707130011c195c004706930011c074c004704f10011c1654004701790011c22dc004706c50011c0bb4064500198006800660bd20019843c800660b9e001984408006610f6001983e4800660de600198070800660e5a00198428800660d0e001983ab80066103a001983c7800661262001983c6800661232001983bb800660ee2001983b4800660ec2001983aa800660e9e001983a48006611fe001983a1800660e7a0019839b800660e4a0019838c800660e1e00198381800660df2001983778006612520019847c800660da200198426800660c620019835c800660d760019835f800660d8e001983678006611ee0019817c800660dda0019837b800660dfe00198386800660e2e00198390800660e660019839d800660e820019847e800660e8e001983a6800660ea6001983af80066121a00198485800660c1a001983058006611060019844480066024e0019800c8008e00460025825780096046a06828011c00340047060b0011c0b0c004705f90011c1834004705430011c14fc004705310011c173c004708790011c21ec0047081d0011c1e3c004709310011c1e34004709190011c1ddc004707650011c1dcc004700e10011c07fc004702090011c083c004702970011c0a44004705f70011c047c0047027d0011c046c0047027f0011c1a4c004700a70011c1db4004701e90011c008c004b04eb0012c165c004b04330012c1084004b02ab0012c19fc004b00cd00a84008e0cae002380348008e004600258012824f20033000d000cc17a400330127000cc24340033090b000cc182c003302c3000cc183400330543000cc14fc00330547000cc2144003305cf000cc21e40033087b000cc038400330687000cc1d5c0033072d000cc1f24003306f3000cc213400330631000cc1ae4003306bb000cc1afc003306c7000cc1b3c003308f7000cc0be4003306ed000cc1bdc003306ff000cc1c3400330717000cc1c8400330733000cc1cec00330741000cc23f400330747000cc1d3400330753000cc1d7c0033081d000cc1e3c00330931000cc1e3400330919000cc1ddc00330771000cc1da400330761000cc1d540033074f000cc1d24003308ff000cc1d0c0033073d000cc1cdc00330725000cc1c640033070f000cc1c0c003306f9000cc1bbc00330929000cc23e4003306d1000cc1b3400330885000cc220c00330887000cc222400330849000cc2114003302b7000cc08dc003301ff000cc00640777020f01ddc195c0777034901ddc0b840777061f01ddc04bc077700df00a840b8608b6067e811bc16f4046f007b011bc116c0cfd00198006800660b9e0019815b800660c1600198161800660c1a001982a1800660a7e0019829c800660a62001982a3800660bbe0019843c8006610f60019840e800660f1e00198498800660f1a0019848c800660eee001983b2800660ee6001980708006603fe001981038006607760019812880066046e0019811a800660cde0019834180066072e00198250800660b6200198170800660d0a0019801e80066003206c480ffc17a403ff05df00ffc07fc07bb020301eec0bac07bb07f101eec1a0407bb00a701eec128c07bb01e3034240eee001a03bb82fc80eee0b9e03bb843c80eee10f603bb807080eee041e03bb814b80eee052203bb82fb80eee04fa03bb808d80eee04fe03bb834980eee0eda03bb827580eee0b2e03bb821980eee084203bb815580eee0cfe03bb80678054205f306d5017cc212405f30845017cc1b8405f306e3017cc1b6405f306dd017cc1eac0da5) (ReplayFast.packedGroup 3 0x17b848c805ee0eee077080bcc17fc02f307d100bcc1f3c02f3060f00bcc180c0c29012f8392804be0e32012f8387804be0e06012f837c804be0dde012f8372804be0dae012f836d804be0dc2012f8373804be0dda012f837b804be0dfe012f8386804be0e2e012f8393804be0e3e012f849d804be0f6606dc8093c00e4024f017b00b54046e092e011b841d8127a02330603008cc0f040c09002382ee8008e031e002383d28064a0033000d000cc17a400330879000cc173c00330881000cc24340033090b000cc18340033060b000cc21ec003300e1000cc221400330883000cc212400330845000cc151c00330543000cc0464003300190011c008c023703b1008dc19fc02370461008dc0b840237))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1ff840e807fe0f1e01ff8498807fe0f1a01ff848c807fe0eee01ff83b8807fe0ee601ff83b4807fe0ed601ff83b0807fe03be01ff83ab807fe0fb201ff83ed8029a03bf089900efc226c03bf076300efc1f7c0ed9017b8006805ee0c1e017b8308805ee0fde017b840d805ee114e017b83c7805ee0eae017b8498805ee0ec2017b83c6805ee0ed2) (ReplayFast.packedGroup 0 0x17b8006805ee0eba017b83b2805ee02f601ff830a807fe0c06))))
def a1 : List (Nat × Nat) := [(12,0x34416c0b3030813c076020), (17,0x5380dc05e028013c094007), (18,0x8003d01d80dc05e02d80f8036), (140,0x6cc1760b5), (141,0x3b81bc0d0067831811604e), (147,0x29011006402400d0050026812c0920460180080022008), (151,0x31115fc4460b4), (188,0x34a035), (189,0xd661a5), (239,0x9684ac0d5), (368,0x8002f01700b60580280080036), (380,0x1698afa0b5)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6f3001dc18fc0077084f001dc1ae4007706bb001dc1afc007706c7001dc1b3c007708f7001dc211c007707ab001dc1b4c007706d9001dc1b84007706ed001dc1bdc007706ff001dc1c3400770717001dc1c9c00770731001dc1cec00770741001dc23f400770747001dc1d3400770753001dc1d64007706ad001dc13b400770931001dc1e3400770919001dc1ddc0077089b001dc1eec00770767001dc1dcc0077076d001dc076c00770011001dc242c0077060b001dc09440077024b001dc06040077019f00c6400461136001182ff800460c02001180038004606a20011834d8004601a606728003c211c000f084b0003c1964000f063f0003c213c000f06b90003c1aec000f06bf0003c1b1c000f06cf0003c23dc000f06610003c1974000f06f30003c2144000f01790003c1c7c000f017b0003c1d54000f074f0003c1d24000f08ff0003c1d0c000f073d0003c1cd4000f072b0003c1c64000f070f0003c1c0c000f06f90003c1bbc000f006f0003c1b94000f08a70003c1844000f06150003c1814000f06a30003c1804000f05ff0003c1a94000f001f0003c16d4000f05570003c010c000f000f0003c0014000f00070008c000c002306d30008c19ac002306d90008c1b6c002303510008c1b9c002308f90008c19cc002306dd0008c1b4400230011001dc24f40077003d001dc1e6c00770053001dc05dc007700a3001dc027c0077000b001dc061c00770195001dc060c0077016300c84003e0b6a000f831f8003e109e000f835c8003e0d76000f83308003e10a2000f84258003e0076000f801f8003e0b92000f80098003e002a000f8007801160dba00458339801160dce004581a8801160dae004583358011611f200458064801160da20045833d80116127a004582938011605da004583cc8011608ba0045822f8011600ea0045820180116079203b08021c211c0087084b0021c19640087063f0021c213c008706b90021c1aec008706bf0021c1b1c008706cf0021c23dc0087006f0021c1a8c008706a50021c007c008706d50021c1ab4008704ed0021c24c40087078d0021c2464008707770021c19840087065d0021c1bcc008707bb0021c010c008b006d0022c065c008b018d0022c17c4008b00550022c1b5c008b06d90022c23e4008b06d30022c1b44008b07ab0022c1b2c008b06dd0022c1b0c008b06e30022c1bb4008b06f70022c1bfc008b070d0022c1c5c008b07270022c1cc4008b073b0022c1d04008b08fd0022c1d1c008b074d0022c1d4c008b07590022c1d9c008b07730022c1db4008b01750022c0644008b015f0022c24f4008b06bd0022c1e6c008b00570022c003c008b000b0022c2534008b00690022c170c008b00b70022c011400b705d3002dc19ec00b70689002dc0eb400b7036501d24015603aa005580c48015600ba005584238015610960055831f80156109e0055835c801560d760055835f801560d8e005583678015611ee00558037801560d46005583568015609da00558498801560f1a0055848c801560eee00558330801560cba0055837980156114e00558452801560dc200558373801560dda0055836e801560dee00558009801560dfe00558386801560e2e00558393801560e620055839d801560e820055847e801560e8e005583a6801560ea6005583ac801560ece005583b9801560eda005580ed8015602ea0055802a8016e0302005b80e98016e00b6007382f7801ce0bee007382e8801ce051a007382c981aba00df006f0039c01cc031f06dd00c7c1b4c031f06e7036c405a602ba016980e3805a2031b018d00c7c063c0363015d00d8c057c0363017500d8c05dc036307e100d8c06c41259056d8452815b61146056d82f4815b6067e056d825a813ea076b039f033d40d860b96036182e080d86076a036181f180d8606c2056d8281815b607b2056d849280dda0a3705fb028dc146c0adb057b02cb415ae0ac2056b8285815d20ad305e902b4c214c0ad3091102b4c132c09fd056782ff8159e0c02056782ab8159e0c36061082b2c1ac40acb068b02b2c15840ae9055d83c4815760f06055d83bd815760efa055d83c0815760f0a055d83c5815760f0e055d8403815761012055d83bc81576119a077e82adc1b540ab706df02adc1bac0ab706f502adc1bf40ab7070b02adc1c540ab7072102adc1c8c0ab7071702adc1c340ab706ff02adc1bdc0ab706ed02adc1b840ab706e302adc0be40ab706d902adc1c7c0ab7093b02adc1ecc0db903e782f980f9e111603e7843a80f9e104203e7825c80f9e095203e781f38156e119a035882acc17ec0ab3013502acc08fc0535055782ff8155e0c020557830a8155e0c060557830b81812001b000d048741556001a0908829dc0034120904ed800681e3a09cf000d02c341376001a0584826bc00340b0504d3800681602098f000d02bf4130e001a056c825fc00340ad504b98006815a20957000d02b3412a6001a0564824fc00340ab9049180068156a08a7000d02ac4113e001a055681eec00340aa903c180068234a0777000d045040ec6001a088081a9c003410fd03498006821f20683000d043d40bc60bea02f18285815ba05df045d0177c21b408c102ed800680bb6082202ed820b8220205d7000d0175c171c05d703a30175c0e8405d703650175c1044110102c3837280b0e0f6a02c383d780b0e0dae02c3836d80b0e0dce02c3836980b0e108606dc815bc1294056f05ad02a540a5e0cbe0297832080a5e05de02978178824ba04a3060b0128c09440c19027f8064809fe018a027f8067809fe0cd2027f8338809fe0c16027f8485809fe0bfe027f81a881802049307ed0124c1fac049301850350402ee017e00bb80ab802ee0176024981248053a046f000d011bc139c046f04ed0450408760bb2021d832d808760fba021d83ed808761016021d810e81f5a045307ed0114c1fac0453017f03504085e001a021782548085e0bd20217827e8085e09fe0217825c8085e098e08a080ffc003403ff04dd00ffc135c1141) (ReplayFast.packedGroup 3 0x3183bb800c60ee2003183b2800c60ed6003183b98077a0017060d0005c1aa40017090b0005c035c001705ff0005c18040017035103394002609f200098270800260d4a0009827b800260bce000980048002e0cd6000b80188002e006e000b801a8002e0b92000b82dd8002e0c7e000b84278002e0d72000b835d8002e1132000b82588002e095a000b834e8002e0d46000b80018002e127a000b83cd8002e00a6000b80bb8002e0076000b83b18002e02ba000b80c88002e032a000b80cc8002e0016003d84a6800f600d2003d82e1800f60162003d8025800f60ba6003d833d800f60d12003d8293800f606b603a4801dc1a8c007706a5001dc2144007707b3001dc1c7c00770661001dc19740077))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x50004c1b4c001300310004c1d74001307550004c1d3c001307490004c23fc001307430004c1cf4001307350004c19840013065d0004c1bcc001308510004c1ecc00130009001ac1c7c006b06d1001ac1cac006b08f9001ac1c64006b06db001ac1c3c006b06e5001ac1c0c006b06f90377400c60d5a00318276800c61262003183c6800c61232) (ReplayFast.packedGroup 0 0x4c211c001304b10004c1a740013))))
def a2 : List (Nat × Nat) := [(3,0x12b86942000ff07883681aa0ce066030414009e02f0140092011), (4,0x7f83c41c20df06a83440a003100f8074022009), (5,0xf006a82a4062011), (6,0x598288076035), (7,0xb5011008003fc1e20d506082cc14a0a00280134080025010004401c008), (8,0x12b86942000ff078835419c0cc054828013c05e0280124062011), (24,0xd8e0d5), (42,0xb5059312b88d422210006d035419805e028013c03e011), (55,0x16a0afa09c04c008403e011), (93,0x111078830015c07102080f807003001780a804000e), (180,0x14806401e40d0057028013c092008), (198,0x14e06701c80dc05e02a014009e04d024808801c004), (255,0x7f83841be0d4), (267,0x4001c20de06a03341920a0), (270,0x1a80cc06402a813809600a), (276,0x2980cc03601540a000c), (283,0x7f837c1a80cf), (292,0x2980cc02a814009400c), (296,0x7c40da031), (319,0x2a80c405e011), (331,0x6782bc11e055), (347,0x7883b81d80e10678304160070), (353,0x16a0afe055), (373,0x1dc0c105a02cc1600af055028811c087), (374,0x1820bf05a02cc15e0a2), (375,0x4001820be05c02c013a040), (376,0x4001f20f407883601700a9), (416,0xba05b02cc144032), (420,0xba05a02cc144032), (425,0xb605a02cc144032), (432,0x1ec0f107383581820be05b82a413c098), (472,0xba05b02d01660a2), (474,0x3b81aa0be058029811c02e), (477,0x3681ac0d4), (480,0x7503981c80a2), (494,0x1f80f50720350168074), (499,0x7f03dc1ac0c105c82d814a024), (551,0x1f00f50720350168074), (553,0x1f80f807a8350168074), (584,0x1f80f807a83901a8074), (591,0x1f80f807a83901a80b4), (596,0x1fc0f7073035816c076), (597,0x1f00f7073035816c076), (604,0x1fc0f807b835816c076), (607,0x1fc0f807b839816c076), (609,0x1fc0f807b83981ac076), (611,0x1fc0fb075036817407a), (617,0x1f80fb075036817407a), (619,0x1fc0fc07d836817407a), (622,0x1fc0fc07d83a817407a), (627,0x1fc0fc07d83a81b407a), (630,0x4e4072), (653,0x4001fe0f107583781b60be), (669,0x3f81f80f807803a81cc0da), (682,0x3f81f80f807803a81cc02c), (683,0xfa0694182041), (684,0x17e04001fc0ec07102f013c082037), (685,0x1880afa223), (686,0x1d00e060ea), (690,0x10007f83d01d00e005c01e00c0036), (691,0xd283040ea041), (692,0x2000e106f036c1a80d006082d0130084), (693,0x10007f83e41e80f105c02dc152078), (694,0x2000f10708354182091)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdf0005c16f4001705b90005c16dc001705b50005c1e7c0017079d0005c00e4001701570005c002c002303210008c174c002304490008c10cc0023042d0008c18240023064f0008c18c4002306130008c0b04002306030008c03ac029d000b83138002e001e000b82de8002e0bce000b81968002a001f07a10007c17fc001f063f0007c1e5c001f06070007c18d4001f06130007c244c001f06030007c1814001f01190007c0efc001f06330007c03840c61000b83218002e0b72000b82da8002e0f42000b82ff8002e1216000b83058002e0c8a000b83dc8002e0f62000b83cf8002e0f3a000b83c98002e01be000b81628002e0072000b81038002e0406000b81008002e1006000b83fa8002e0fc2000b80db81f1a000f06270003c16cc000f07a10003c17fc000f063f0003c24d4000f03270003c0014000f063b0003c0084000f062f0003c1074000f042d0003c109c000f06090003c18c4000f06330003c184c000f06030003c03840c09000582748001609de03ba8000c000c000305a10000c17a4000305c90000c16d4000308a70000c1844000306610000c2294000308a30000c21440003084f0000c212c000308470000c1394000300010002c13ec000b05bd0002c0d2c000b00050003c19ac000f00070005c026c001700df0005c033c001700d70005c181c0017067b0005c19cc001706130005c149c0017041f0005c1814001700090005c0d6c0017035d0005c0ec40017092f0005c100c0017037f0005c1184001703a10005c0db40017083101cd400260cf600098335800260cc20009842880026109e000981da8002600ea000981d2800261046000981bf800260762000981f18002606fa000981c681182000f00050003c19ac000f00030003c1724000f06610003c182c000f090b0003c17fc000f06010003c0d54000f03510003c19cc000f00c50003c19ec000f05270003c107c000f05490003c152c000f05030003c0dc4000f03c10003c23a4074900058001800160b92000583308001601a2000580648001601ba00058339800160cf600058305800160a4e0005820f800161216000582a4800160a96000583008001611aa00058288800160722000581e08001611c203a48000c1394000306590000c000c000305df00004000e0d52000380058000e01ba066a8000c13dc000304f90000c0024000305ff0000c1384000305e70000c12c4000304ad0000c1a74000300010001c0234000700030335400060d4600018330800060cba00018379800060062000183ae800060eaa000183a7800060e920001847f800060e860001839e800060e6a0001842880006000a0001838f800060e560001838c800060e1e00018381800060df200018377800060dca000184238000610960001831f80006109e0001835c800060d760001835f800060d8e000183678000611ee00018037800060d4a0001800f800060b92000182dd800060b6a000183568000611360001844c800060f7600018003800060da60001836c800060db6000183738000611f20001836e800060da20001800980006007e000180208000600da000180cb8000600aa000180c6800060ec6000182f88000602ba000180c88000602ee0001849e800060f3200018024800060002000f80338003e0b7e000f80598003e0ba6000f803a819ea000f06a30003c0024000f06010003c17fc000f08470003c212c000f063f0003c213c000f06b90003c1aec000f06bf0003c1b1c000f06cf0003c23dc000f06610003c1974000f06f30003c00c4000f075d0003c1d54000f074f0003c1d24000f08ff0003c1d0c000f073d0003c1cd4000f08510003c0014000f071f0003c1cac000f07190003c1c3c000f07030003c1be4000f06ef0003c01bc000f06a50003c007c000f05c90003c16ec000f05b50003c2264000f00070007c19ac001f00110007c0d44001f07630007c19cc001f01c90007c011c001f00d30007c0054001f00c50007c1a6c001f003f0007c19ec001f00510007c107c001f004f0007c173408b9000783518001e114e000783088001e00120007830a8001e0c0a000783008001e0bfe000784238001e10960007831f8001e109e0007835c8001e0d760007835f8001e0d8e000783678001e11ee000783308001e0cba000783798001e0062000783ae8001e0eaa000783a78001e0e920007847f8001e0e860007839e8001e0e6a000784288001e000a0007838f8001e0e560007838c8001e0e1e000783818001e0df2000783778001e00de000783528001e003e000782dd8001e11360007844c8001e01160007806c8001e0d36000780038003e001e003583b1800d600a2003580e4800d6008e004e8004c1724001306610004c21440013090b0004c182c001300df0004c0374001300cf0004c035c001306070004c1a6c0013066b0004c19ec001306730004c184c0013041f0004c18140013045d0004c117c001303e30004c100c0761000582e4800160cc2000580bc800161216000583058001601be000580678001601ae00058303800160d360005833d800160ce60005830980016083e000583028001608be0005800680016080606968001c1704000704b10001c1a74000704f90001c13dc000705c90001c19840007065d0001c1bcc000700310001c1d74000707550001c1d3c000707490001c23fc000707430001c1cf4000707350001c1ca40007071d0001c1c44000707070001c1bec000706f10001c18fc0007084f0001c1ae4000706bb0001c1afc000706c70001c1b3c000708f70001c21440007084b0001c211c000705af0001c0014000700030004c1b4c001306d90004c0024006b06dd001ac1ba4006b06e7001ac1b6c006b06ef001ac23e4006b06f9001ac1b44006b0703001ac1b2c006b070f001ac1b0c006b0719001ac1af4006b072b001ac1c7c006b0179001ac242c006b060b001ac037c006b053f001ac14c4006b00cf001ac035c006b069b001ac19ec006b0673001ac107c006b035d001ac117c006b03a5001ac0e3406f1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1383028004e0026001580ab800560072001580d7800560c860015819a80056067600158429800560232001581df800560c6600158070818c2002707a10009c17fc002706090009c184c002706030009c174c0027090b0009c182c002700110009c18c4002704310009c10940027064f0009c18cc002702c10009c044402a1001183d0800460bfe00118304800460c2600118302800460c06001182e9800461216001183058004601d60011807080046029e00118319800460582001182158193a001705b70005c16e4001700610005c001c001705b30005c1e84001705ff0005c242c0017060b0005c0694001700210005c18bc001707a10005c17fc0017090b0005c182c001706270005c003c0017) (ReplayFast.packedGroup 2 0xb82db8002e0b6a000b82d98002e0f42000b82ff8002e1216000b83058002e0c7e000b83cf8002e0f3a000b83cb8002e0b72000b80308002e0c4e000b80038002e0b7a000b80078002e01be000b80058004e0c76001380028004e0642001382248004e0c12001383098004e0c06))))
def a3 : List (Nat × Nat) := [(0,0x1fe0e106f8354062011), (1,0x780354062011), (2,0x6f835019e09f), (3,0x28013409600f004401e005), (4,0x8003b81aa0c105f02cc1600ad053010005c028), (5,0x1b00b804401e005), (7,0x50827c080005), (8,0x2800c005f827c082037018008002e005)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x90b0009c18340027060b0009c1e7c0027079d0009c16f40027000f0009c037c002700350009c190c002701af0009c00e4002700150009c055c002702070009c0a9400270013001dc0c640077003b0021c010c009f00210027c18bc009f004f0028c04d400a300f10028c04ac00a3064f0028c180c00a306330028c149c00a306130028c182400a304570028c116400a303a10028c0ff40b2d004f83178013e0c4e004f818c8013e001e004f83d08013e0bfe004f84858013e0c16004f801a8013e0c86004f81628013e0b7a004f83068013e007e004f83278013e0a4e004f80248013e08ae004f822c8013e008e004f81d08013e07fa05968024c18240093014f0024c184c009300eb03014011e10c60047822b8011e08b2004781d08011e0b2e0047841e8011e1196091e801fc190c007f05b7001fc1eb4007f0791001fc07bc007f003f0023c0804008f01b50023c1fd40f7d004383138010e0632004380078010e0f42004382ff8010e1216004383058010e006a004383218010e058a004382de8010e0b6e004382d98010e0c1a004383228010e0c7e004383148010e0f72004383d68010e0f2e004383c98010e0f220043831d8010e0086004783198011e0626004781888011e0776004784978011e0fc6004782398011e0f7e004780268011e036a004780148011e0fc2004780998011e1246004782f08011e096e004782f98011e008a004783278011e0a4a004782af8011e092e004783258011e0946004780e5818da008b05fb0022c0904008b01e5014d4010e0c4e0043818c8010e10c6004380078010e0f42004382ff8010e1216004383058010e006a004383218010e058a004382de8010e0b66004383068010e0b9e004380958010e007a004383278010e00860045822c801160b3e004580a7801160212064a801ec190c007b05b7001ec16cc007b07ad001ec1e4c007b0791001ec00f4008b00290022c0134008b07bf0022c07ac008b07f501004010e0c76004383d08010e0bfe004384858010e0c1a0043831f8010e0c9e004382928010e0b2e004382ca8010e1196004381dd8010e10c2004384598010e107e0494801ec190c007b05b7001ec1eb4007b0791001ec00f4008701b50021c1efc008701eb0021c1fd40401003b8313800ee0b66003b83d0800ee0bfe003b8485800ee0c16003b801a800ee0c86003b80d7800ee002a003b818c800ee001e003b806f800ee0b6a003b83cf800ee0f3a003b82de800ee0072003b8009800ee054a003b8103800ee02ae003b805f800ee058a003b82db800ee0c8a003b8314800ee0f72003b83d6800ee0f2e003b83c8800ee0c62003b83e0800ee036a003b801d8010e0042004383178010e0086004582fd80116047e004580f780116007e0045810180116040200458098801160fea00458319801160fc20045848a80116062200458400801160c2600458497801160546004583048011606ca004582f98011608aa03d88021c18bc008707a10021c17fc0087090b0021c18340087060b0021c18fc008706290021c1e5c0087064f0021c149c008700410021c1514008703a10021c0e7c0087083d0021c0d94125d004182cb801060b2a00418465801060ac603ba801fc190c007f07a1001fc17fc007f090b001fc182c007f0645001fc1ee4007f05fb001fc08fc007f01ef001fc080c007f0201001fc0a74007f0801001fc1fd40fc1003b83d6800ee0b6e003b83c8800ee0f82003b80da800ee01ca003b8026800ee0c62003b8313800ee0632003b8007800ee0f42003b82ff800ee1216003b8305800ee006a003b8321800ee058a003b82de800ee0b66003b831f800ee0f2e003b83c9800ee0c76003b8014800ee0b8e003b801d800fe0c06003f8309800fe0c12003f8489800fe08a2003f822a800fe08b2003f801f80106026e0041812080106006e0041801e801060bee0041831980106077a004181ef8010607fe004182df801060b8600bc801fc1e84007f05ff001fc242c007f060d001fc18fc007f064f001fc1494007f0597001fc1654007f08cb001fc158c0775003d8321800f60c8a003d83dc800f6006e003d8142800f60fc2003d80f5800f60fea0200801dc18c4007707a1001dc17fc0077090b001dc182c007702c5001dc183400770645001dc18fc007707b7001dc1e54007707cb001dc1f340077061f001dc04b400770151001dc044c00770125001dc193400770037001dc193c00770525001dc167400770597001dc165400770579001dc158c0775003783d0800de0bfe00378485800de0c1600378322800de0f72003782fd800de04820037814e800de03d6003780f281f82006b07a1001ac17fc006b063f001ac1e5c006b0335001ac0cec006b033d001ac214c006b0609001ac184c006b0603001ac1814006b0119001ac0efc006b0633001ac03840c61001583d0800560bfe00158485800560c160015831380056001e0015806f800560b7a001582db800560b6a00158322800560c7e001583dc800560f5a001583cf800560f3a001583c8800560072001580cb80056040e0015815280056002600158190800560bce0015819680056000a00158321800560c760015816280056040600158100800560fea001583df8005602c2001580da8005604da001583f0800560fca00158400800560ffe001581dd80056115e001584588005609e20015832780056047e0015814e8005603260015815180056026a001584098005604d6001580e581f52002702a50009c055c002700bf0009c189c0027000f0009c16f4002705b70009c1e84002705ff0009c242c0027060b0009c1914002707ad0009c1e54002707910009c174c002704490009c1824002700110009c184c002706310009c1f04002706030009c18140027042d0009c10c4002704250009c0f34002703d10009c021c0027026d0009c18bc0027064f0009c18cc002702c10009c09040027014f0009c0544002701130009c043c002702a10009c02f4002707fd0009c2054002700850009c043404d5) (ReplayFast.packedGroup 3 0x203001dc0804007707ff001dc200400770193001dc0a8c00770813001dc1f54007701cb0135400560f5a001582db800560f22001583e08005604da0015804380056009a00158318800560c4e001582d9800560f42001582ff80056121600158305800560c8a0015831f800560f2a001583c9800560c760015801480056000a001582e3800560646001582e980056062a0015821880056083200158319800560c9e0015830480056058200158120800560c26001580a78005602a200158301800560c0a0015808980056021e001581e880056079a0015814e8005605420015805e800560fee0015840a8005604d60015808680212002706270009c002c002705b50009c16cc002707a10009c17fc0027))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7000ac189c002b05b3000ac1914002b063f000ac1ee4002b07ad000ac1e44002b0631000ac1f04002b0161000ac06d4002b026d000ac0054007705dd001dc00840077062f001dc10b400770323001dc179c007708c5001dc0eec007707e3001dc137c007708af001dc22c4007704f1001dc1f8400770643001dc193c007702c5001dc08fc0077) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x5b5000ac1e7c002b079d000ac1e84002b05ff000ac242c002b060b000ac037c002b0039000ac0a94002b0207000ac065c002b0157000ac02fc002b05b7000ac004c002b) (ReplayFast.packedGroup 0 0x2b))))))
def a4 : List (Nat × Nat) := [(9,0x14201e00b804401e005), (10,0x5002080d804001e00b804401e005), (26,0x70828413e005), (27,0x17e0a902000fe07a03080f805e005), (30,0x2fc16007002000fe05002700f807602000f005c01e005), (31,0xbf05801c008003f814009e03e010007802e005), (32,0x10007f83b81bc0d405f02dc13607e), (34,0x17e04001fc0ec071030816c07c02f), (35,0xff07703781820be05d02bc14209b04701f808202e), (36,0x348140060020008203e01b80c0040017)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x79d002bc1e5c00af00eb002bc038400af0633002bc0e1c00af037f002bc24bc00af062d002bc0d7400af00d7002bc18ac00af0039002bc025c0129005383d08014e0bfe005384858014e0c16005383218014e035e005382da8014e0f3e005383ce8014e01be005381628014e00720053804b8014e015a005381038014e00a60200802ac0d1400ab084301a14014e0c5e005383148014e0f2e005381d08014e073e005382e18014e0b7e005380148014e00a2005381ae8014e125e005381c38014e070200538026818ca00a307a10028c1e7400a3062b0028c041c0129004d83d0801360f3e004d831680136024600aa8017c1e4c005f07910017c1b1c005f06c90017c1b04005f06c50017c207c0d79002982df800a60fea002982f0800a60b6e002983d0800a60bfe00298485800a60c16002983dc800a60f5a002983ce800a60f2200298318800a60f7a002981ad800a6039e00298315800a6012a00298086800a6012600298116807320027083f0009c2324125500118317800460c52001183cb80046073e001181d08004606ca0011841e824ba001705b70005c16cc001707a10005c17fc0017090b0005c18340017060b0005c18fc001706270005c004c001700070005c002c002300110014c177c005301a90014c06bc0053002f0014c06b4005306390014c190c0053063b0014c18dc005304e30014c085c005300150014c14bc005303bb0014c119c092d000b82db8002e0026000b80038002e0c4e000b82d98002e0f42000b82ff8002e1216000b83068002e0c16000b831f8002e0086000b83188002e001600298010800a60c5e00298014801360646004d8462801360776004d826f801360c86004d803d801360c0e004d831a801360c26004d81d6801360c06004d83028013601c2004d83198013607f2004d81f8801360742004d82978117a005307a10014c17fc005303150014c1074005306330014c1824005306130014c180c005300e103024002e0b6e000b80098002e0086000b83188002e000e000b83138002e0016002982d9800a60f42002982ff800a60c7e0029831d800a6000a00298191800a6062a00298319800a60052004d803d801360c0e004d8309801360c06004d807081812005306270014c16dc005305b30014c18fc0053063b0014c0014005303230014c0c54005305d30014c1e84005305ff0014c242c0053060d0014c1eb4005307930014c1e44005306430014c0054005303bb0014c1f8c005307bf0014c0134005300290028c171c00a3004f0028c168400a305ad021e4013e0c7e004f83d08013e0bfe004f84858013e0c76004f83218013e002a004f81dd8013e0c1a004f82528013e0076004f827e8013e1092004f84558013e10c2004f841f81272008700070021c189c008705b30021c1e84008705ff0021c242c0087060d0021c182c0087063f0021c18a4008707970021c00f4008700210021c18bc0087042d0021c0c8c008708c50021c0eec008704df0021c190c0087007b0021c18d4008703ad0021c00fc0087052f0021c0e7c008703a10021c0d940087083d0497400fe0f42003f82ff800fe0c0e003f8309800fe0c06003f8302800fe077e003f831a800fe0c7e003f83cb800fe08be003f822e800fe10ce003f81f28214a007b0627001ec1e84007b05ff001ec242c007b060d001ec182c007b063f001ec18a4007b0797001ec18ec007b0005001ec0c8c007b0419001ec1824007b0635001ec184c007b007b001ec180c007b0605001ec190c007b03bf001ec1294007b0015001ec0eec007b003b001ec14bc007b0497001ec1264007b0473001ec20fc125d003b8321800ee0c7e003b83cb800ee09fe003b827e800ee10d2003b825e8214a002b060d000ac1294002b060b000ac22fc002b08c9000ac13fc002b052f024c400460b6e0011800980046000e00118313800460b66001183d0800460bfe00118485800460c1a00118305800460c7e00118314800460f2e00118008800560c0e0015831a800560c2600158301800560c0a0015800a800ee01c2003b8319800ee0826003b8188800ee0232003b81fc800ee07e2003b8191800ee125e003b8002800ee0c76003b8010800ee0c5e003b81d6800ee05d6003b82978117a002b07a1000ac17fc002b0011000ac181c002b0613000ac18d4002b05b7000ac004c002b0007000ac189c002b05b5000ac16cc002b090b000ac182c002b0645000ac18fc002b07b9000ac1eb4002b079f000ac1e74002b0791000ac18c4002b07c1000ac1064002b0915000ac0584002b01b5000ac09b4002b0323000ac18cc002b05e7000ac0014002b08c5000ac18ec002b03bb000ac0084002b07e3000ac137c002b08af000ac22c4002b04f1000ac18bc002b07e1000ac193c002b0285000ac005400770039001dc03740077062b001dc0f8c0077035b01ec400560f42001582ff80056121600158305800560c760015832780056047e0015832180056057e00158322800560f22001580cb80056040e0015815280056040600158100800560546001583ff80056032600158409800560faa001580e5809aa002305b70008c004c002300070008c189c0023000b0008c16d4002305b30008c1e84002305ff0008c242c0023060b0008c18fc0023079f0008c1e74002300df0008c00e4002301570008c081c002302a50008c005400230011001dc00840077062f001dc00ec007b064f001ec10cc007b0323001ec2314007b04f101dd400ee0c4e003b82db800ee0f42003b82ff800ee1216003b8305800ee0c7e003b8160800ee026a003b801f800ee0092003b820e800ee0646003b8462800ee09be03ba8008c189c002305b70008c16cc002307a10008c17fc0023090b0008c18340023060b0008c18fc0023063b0008c0014002303230008c174c002303150008c004400770633001dc10840077044b001dc193c007702c1001dc00f4007705e9001dc129400770949001dc13fc00770869001dc22fc007703bb001dc2184007708ab001dc20fc0939) (ReplayFast.packedGroup 3 0x1570030c018400cf06310033c245400cf06330033c048c00cf01510033c093c0149006180798014200bb062f002ec18a400bb0797002ec0e8400bb039f002ec210400bb082f04974016e0c5e005b82da8016e0f42005b82ff8016e1216005b83068016e0c16005b83148016e0f3e005b83ce8016e0f2e005b83218016e035e005b802a8016e075a005b81d08016e073e005b82e18016e0b7e005b80298016e0c0e005b83098016e0c06005b83028016e00ae005b83188016e06b6005b81b28016e0c56005b84978016e01ba005b81c08016e0072005b83168016e012e005b80568016e0126005b8126802a200af05bf002bc16d400af07a1002bc17fc00af090b002bc182c00af0629002bc1e7c00af))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6783ce8019e00b6006782528019e092e0067824c8019e00ba006782e48019e075a006781d58019e0752006780308019e0072006780d48019e035a0067831c8019e0c6e0067823e8019e08ce03ba8030c1e8400c305ff0030c182400c306130030c180c00c3062d0030c18d400c3090b0030c183400c3060b0030c1e7c00c300970030c02b400c3) (ReplayFast.packedGroup 1 0x19e0f42006782ff8019e1216006783068019e0c76006783178019e0a52006782da8019e0c160067831f8019e0f3e))))
def a5 : List (Nat × Nat) := [(5,0x1e00b804401e005), (8,0x7702f816e0b004d823805c005), (9,0x65827813809b), (10,0x3e20e106f036c19e0a004d82380c004e), (20,0x128057829c0b204101b00c002e005), (23,0xaa4005), (29,0x10006f035c1a00b4050026c0c0005), (30,0x16e0a004d825811c04e0108078022005), (31,0x8002f816e0b0050026c080005), (33,0x5b828012c02100f004401e005), (38,0x4b015804101d80c0054005), (39,0x2000de05d028013608e0300138034005), (40,0x4a015004101b80c004c005), (41,0x77038017c0b0047017808202e010005c022005), (42,0x1c00c00508278120020), (43,0x2cc15e0ab053814006e033010005c022005), (45,0x77038017c0a104f02380bc02e010005c022005), (46,0x77032c18e0be058023805c005), (48,0x11106002b015003e018008002e005), (51,0xde05f028413c08e02f013807c02e010005c022005)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5bb002bc019c00af0053002bc1e8400af05ff002bc242c00af060d002bc18ec00af062f002bc14a400af063f002bc104400af0417002bc18cc00af0631002bc012c00af00b1002bc184c00af0607002bc112c00af00570059c17a4016704a50059c022c016704ff0059c1264016704970059c13f4016708bb0059c22ac077500b18301802c601c20604802bc18bc00af041f002bc193c00af07a1002bc17fc00af090b002bc182c00af0643002bc0afc00af01af002bc105c00af0631002bc104400af0633002bc183400af03ad002bc18ec00af0529002bc16d400af079f002bc1e7400af00df002bc110400af0443002bc112c00af0039002bc025c00af0103002bc055c00af016f002bc081c00af02a5002bc080c00af0201002bc179400af05e1002bc015c016300610058c027c016300a30058c0424016302650058c05540163029f0058c0494016301230058c17dc0163064d0058c18b40163051702c64028e0c7600a383d08028e0bfe00a384858028e0c1a00a3831f8028e0f3a00a383258028e014600b1824d802c6091a00b181dd802c6116200b182b8802c60bda00b18285802c60c5600b180838023a0147064b0051c17940147064f0051c1e84014705ff0051c242c0147060b0051c0afc0147060d0051c14fc014705390051c1284014705710051c18e4014705f30051c07740147029f0051c1934014705f702c64027e0c9e009f83d08027e0bfe009f84858027e0c16009f815f8027e0f72009f831f8027e0eae009f83148027e0f2a009f83798027e005e009f83678027e11ee009f82ad8027e0e5e009f839c8027e0e7e009f847d8027e0e8a009f83a58027e0ea2009f83ad8027e0c8a009f83d18027e0f3a009f82ea8027e08ee009f81dd8027e0ec6009f83f28027e0ece009f83f08027e0ede009f80e88027e0eea009f83bd8027e0146009f82eb8027e02d6009f804f802c60bda00b18116802c6105e00b18414802c606ee062a8051c17840147064f0051c18c4014707a10051c17fc0147090b0051c18340147062f0051c14a4014706450051c13b4014709310051c1e340147060b0051c1ee4014707ad0051c18dc014701cd0051c11a4014701090051c0994014701550051c04040147029b0051c048c014705bf0051c241c0147062d0051c0e0c0745009f82ea8027e0bc2009f83d18027e0f3a009f82eb8027e0396009f80b58027e1122009f83258027e0bda009f8471815c200c305e10030c0a9400c301890030c193c00c307a10030c17fc00c3090b0030c182c00c302bf0030c18ec00c3060d0030c1e8c00c3079f0030c0184013f0497004fc1254013f053f004fc128c013f04a1004fc1764013f0637004fc18e4013f01cb004fc060c013f064b004fc0914013f0571004fc17cc0535006182f080186054a006180b7801860c760061831f801860f46006183ce801860baa006180308027e0932009f80468027e0776009f82338027e1166009f831b8027e0396009f80b58027e0c96009f82f6815c2011b05d90046c1754011b01890046c05bc011b07a10046c17fc011b090b0046c1834011b060b0046c18a4011b07a30046c1e7c011b079d0046c1e5c011b04890046c11f4011b092f0046c18e4011b046b0046c060c011b06370046c093402d5006182f0801860c9e006183d0801860bfe00618485801860c160061815f801860c1a006183d1801860f3a0061829f8018609460061831b801860396006180b5801860c9600618123801860ae2006182f980a6a00af00eb002bc03dc00af0155002bc044c053d005383d08014e0bfe005384858014e0c1a0053831d8014e0c5e005382948014e0c160053831f8014e00ae00538029801860bd2006182528018601160061824c80186092e0061802e801860a8a0061827f8018609fa0061845d80186115603ba8029c1e8400a705ff0029c242c00a7060b0029c18d400a700df0029c18bc00a705b50029c183400a7079f0029c1e7400a706430029c014c00c301af0030c0eac00c303a90030c01840071005783d08015e0bfe005784858015e0c1a0057831d8015e0c5e005782948015e0c7e005781d68015e00ae008d8252802360116008d824b8023600ba0498802bc18bc00af07a1002bc17fc00af090b002bc183400af03ad002bc0e8400af05c3002bc0e7c00af05b5002bc182c00af0629002bc1e7c00af079d002bc1e5c00af0643002bc014c00af01af002bc181c00af0613002bc180c00af0605002bc015c011b06310046c0d94011b03c90046c0d6c011b092f0046c118c011b062b0046c0e04011b05d10046c0374011b062d0046c02ac011b00ad001c4019e0f42006782ff8019e1216006783068019e0c76006783178019e0a52006782da8019e0c7e00678033802360116008d802a8023600d2005a8045c136c011704d501dd4019e0f42006782ff8019e1216006783068019e0c76006783178019e0a52006782da8019e0c160067831f8019e0f3e006783ce8019e00ce008b80348022e0c6a008b802a8022e01be008b82528022e092e008b824c8022e010e008b801c8022e0352008b80d68022e0c72008b831b8022e08fa008b823380eea010f07a10043c17fc010f06090043c184c010f06030043c18d4010f062f0043c16dc010f090b0043c1834010f060b0043c1914010f06290043c1eb4010f07950043c1e44010f01570043c0a94010f00730043c18c4010f04230043c10bc010f036b0043c18cc010f064f0043c0b04010f01510043c0494010f01230043c044c010f064d0043c18b4010f029d0043c0a7c010f05a70043c145c010f03a90043c1ff4010f054d0043c0e8c010f07bd0043c237c010f08ed0043c0864010f03c10043c17ac00fd007383d0801ce0bfe00738304801ce0c2600738302801ce0c060073831a801ce121600738305801ce009200738070801ce058200738319801ce0852064e8034c1e8400d305ff0034c104400d304490034c105c00d306330034c181c00d306310034c184c00d306030034c03840c09) (ReplayFast.packedGroup 3 0x63b0043c18bc010f05290043c019c010f00530043c015c010f06350043c037c010f00730043c1294010f008b0043c1264010f04970043c021c016700390059c06a4016701ad0059c18e4016706370059c11f40167046701dd401ce0f42007382ff801ce0c1200738309801ce0c0a00738301801ce121600738305801ce0c6a0073806f801ce0b6e007382da801ce0c8a007383d6801ce0f3e007383ce801ce0f2200738321801ce035e00738162801ce0072007380ab801ce040e00738152801ce00e600b380a7802ce02a200b38100802ce0c6200b383fa802ce084600b38217802ce07a200b383de802ce0c6600b38327802ce04da00b38089802ce053a00b3814f802ce047a00b38139809aa00af))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6383278018e0c62006383d08018e0bfe006384858018e0c1a006381348018e038a006380e18018e0c960063831b8018e0a12006382348018e095205708005c16d4001705b30005c1e84001705ff0005c242c0017060d0005c182c0017063f0005c1e7c0017079d0005c002c00c705bb0031c007c00c7002d0031c019400c7001d0031c018c010f) (ReplayFast.packedGroup 0 0x18e0bc2))))
def a6 : List (Nat × Nat) := [(5,0xb804401e005), (41,0x2f814008e02f013807c02e010005c022005), (43,0x30411c05e02700f805c02000f805c022005), (48,0x22210007f03b81bc0b804701840bc059028013807c005), (49,0x4001fc0d6067831c1700b603081640ae005), (51,0x28413c08e02f013807c02e010005c022005), (52,0xc105f82bc142005), (57,0x1c00c005f82bc0bc03e010005c022005), (69,0x70837c1a80cf), (70,0x4441b60cf065831c0a0005), (79,0x2fc1480a004d82000fe06f833c18e0b805b02c011c06102f01640ac05002080f807603201800b8040005), (81,0x17e09404001fc0ee06f836018c0bc05c02380f006102f017409c04101f00dc060005), (88,0x6cc076037)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7e10043c15dc010f021f0043c153c010f080b0043c09e40c99006d8317801b60c52006d83cb801b60742006d81cf801b6013e006d82df801b6125e006d81b2801b606ba006d8028818c2003f062f000fc189c003f07a1000fc17fc003f090b000fc1834003f063f000fc18a4003f0797000fc18ec003f00c9000fc0014003f0529000fc003c003f03a1000fc0e7c003f0325000fc0c8c003f083d000fc20ac125d001d8005800760b6a001d82d9800760f42001d82ff800761216001d8306800760c16001d831f800760f3e001d83ce80076003e001d800e801b60c76006d8317801b60a52006d8043801b601a6006d831a801b601be006d8062801b60c86006d80d7801b6058a006d801c801b600da00d980ab80366040e00d9815280366019200d982a380366016600d982f380366046e00d9806b8080a016707a10059c17fc0167090b0059c182c016700c50059c190c016701af0059c18ec016704990059c02cc092d00c983d0803260bfe00c98485803260c1a00c9831d803260c5e00c9829480326074200c9806480e7a01af07a1006bc17fc01af0609006bc184c01af0603006bc18d401af05bb006bc242c01af060b006bc191401af07b7006bc1ec401af0795006bc1e4c01af064f006bc04e401af006b006bc053c01af0151006bc16e401af0803006bc044401af07c5006bc039c01af0289006bc1f3401af00ed006bc0a6c01af029f006bc08ec01af05f7006bc0a3c050d00d380438034e0f4200d382ff8034e121600d383068034e0c7600d383178034e0a5200d381d68034e074200d381cf8034e019200d383038034e0c2600d380698035e01ae00d980628036601a20642806bc1e8401af05ff006bc242c01af060b006bc18a401af0797006bc037401af00d7006cc18ac01b3062d006cc0d7401b303810497403460c9e00d180f8803460f4200d182ff80346121600d1830580346035e00d182da803460f3e00d183ce80346007200d1803680346012e00d1805680346054a00d08069c181401a707a10069c17fc01a7090b0069c183401a7063f0069c17ec01a702370069c168c01a705950069c165c01a703d50069c0fec01a706310069c02c40c6500d18301803460f4200d182ff80346121600d18305803460c9e00d1815f8034601a200d3809d8034e027a00d383198034e122a06308068c193c01a305bf0068c16ec01a307a10068c17fc01a3090b0068c183401a3060b0068c18a401a3079d0068c1e5c01a3006b0068c034401a7092f0069c0d9401a7035d0069c18c401a7062b0069c025401a700ed0069c024c01a70247014d403460b8600d183d0803460f3e00d181c380346070200d18319803460c5a00d18088802aa019305bf0064c1e84019305ff0064c242c0193060d0064c18ec019305290064c16d40193060b0064c18a40193079f0064c1e74019307970064c037c019300c50064c190c019301af0064c00e4019300970064c02b40193009f0064c24bc019303650064c0d740193005103184027e0b86009f81c38027e0702009f8026818ca010f07a10043c17fc010f090b0043c1834010f063b0043c18bc010f05290043c182c010f0087004fc1824013f0635004fc184c013f00df004fc02dc013f064f004fc0314013f0643004fc07c4013d00c5831d803160f4200c582ff80316121600c58306803160c1600c5831f80316094a00c5804580316093200c5824b80316016600c580d480316035a00c5831c803160c6e00c5823e8031608ce03ba8059c1754016705d90059c16d4016707a10059c17fc0167090b0059c18340167060b0059c18fc016706290059c1e8c0167079f0059c1e74016707970059c00e40167016f0059c06240167008d0059c0eec016704670059c11cc016706370059c24bc0167016b0059c12040167024d0059c060c0c71009f831a8027e0f42009f82ff8027e1216009f83058027e0c12009f83098027e016e009f83278027e0582009f83018027e01be009f82e98027e0c76009f82da8027e0f3e009f83ce8027e0c86009f80d78027e0072009f80368027e02ae009f81038027e054a009f80a78027e02a2009f82e68027e013e00b2805bc10a4016f042f005bc18cc016f00b10318402ce040e00b38036802ce0c8600b382e9802ce0f4200b382ff802ce121600b38306802ce0c7600b38294802ce0b7600b38305802ce0c8a00b3831f802ce0f7200b383d8802ce0f2600b38035802ce040600b38100802ce0b7200b38088802ce100600b38319802ce0f8a00b38214802ce036e00b38030802ce0fc200b382a1802ce0fc600b3824c802ce092e00b3804680eea013f0643004fc1814013f0603004fc174c013f05bb004fc1e84013f05ff004fc242c013f060b004fc1914013f063f004fc1ec4013f0793004fc179c013f0237004fc01ac013f0203004fc193c013f05b9004fc0444013f0803004fc18cc013f07c5004fc2454013f03f7004fc0a24013f0631004fc03b4013f029b004fc0a7c013f023b004fc0a3c050d008782e98021e0f42008782ff8021e1216008783068021e0c76008783178021e0a520087831f8021e075a008782088021e082e0087820f8021e00d2008783198021e0c62008780588021e0c26008783038021e0882008782218021e0896008780438027e0bd2009f82528027e0116009f827f8027e0932009f824b8027e09fa009f845d8027e115603ba8043c193c010f07a10043c17fc010f090b0043c182c010f06310043c02c4010f06130043c181c010f02c10043c037c010f060d0043c18ec010f062f0043c14a4010f05bb0043c16d4010f079f0043c1e74010f06430043c06bc010f01f10043c00e4010f006d0043c025c010f01030043c055c010f016f0043c081c010f02a50043c01ac010f02030043c0804010f05e10043c0184010f00650043c021c013f00a3004fc0424013f0265007f4021e0f42008782ff8021e0c62008780588021e0c26008783038021e08ee008780318027a00cb01110032c047c00cb01550032c03b4053d) (ReplayFast.packedGroup 3 0x7a1006cc17fc01b3090b006cc182c01b3060d006cc189c01b3062f006cc107401b303ad006cc01b401b3052d006cc14bc01b3079d006cc036401bb05bf006ec0d6c01bb062b006ec025401bb05cd006ec043401bb05710325403660c6200d983d0803660bfe00d98485803660c1a00d9831780366075a00d9831380366083a00d98305803660c5200d983cb80366074e00d9804f80366125e00d981838036607b200d981eb8036608aa00d981f0803660c3e00d981948036607f203488043c2034010f07a10043c17fc010f090b0043c182c010f064f0043c0b04010f06450043c1ee4010f07950043c04d4010f05590043c0a74010f05f30043c09a4010f02650043c099c010f08010043c192c010f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x51f006cc0f0401b3052d006cc14bc01b305f1006cc1e7401b30643006cc07bc01b30203006cc080401b305e1006cc021c01b30631006cc036401c305f30070c0a6c01c301310070c050401c3013f0070c18cc01c300dd0070c249c01c305bf0070c0d6c01c300950315403760f4200dd83cf803760b8600dd81bf803760156062c806cc18c401b3) (ReplayFast.packedGroup 1 0x6cc1e8401b305ff006cc242c01b3060b006cc183401b3062f006cc189c01b3041d006cc0eb401b3006d006cc149c01b3064f006cc0b0401b30629006cc148c01b3))))
def a7 : List (Nat × Nat) := [(14,0x2000f804401e005), (15,0xbe058023809c02e0100078022005), (50,0x2fc14007f02000fe05e02080f807603701980c004001b), (54,0x25812807702f816008e02080c005c005), (67,0x17e08003f81d00e506c01b80bc05d027810406e005), (79,0x4b015e0ab0458104060005), (89,0xee06f034011c04e0180080022005), (91,0x1b307f82fc15e005), (98,0x77038411c04e0180080022005), (100,0xbe058023809c0410170080022005), (104,0xd983f815e0ab053818406002000f8058022005), (105,0xc1047013805c02000f8058022005), (107,0x17e0a004781fc0c004001780ba030010007c02c005), (108,0x5f82c012c094038018208e028013c082030017008003c005), (110,0x4b01760af05580f0060005)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x155008fc0a3c023f058d0326404260c4e01098314804260f2a01098379804260f720109831f804260eae01098321804260f42010982ff80426121601098305804260c9e010981608042604020109814d804260fe6010983228042609da01098498804260f1a0109848c804260eee0109810180426053a0109840080426014e010983af804260ea6010983a6804260e8e0109847e804260e820109839d804260e6201098392804260e3201098387804260e060109837c804260dde0109808e80426064601098192804260bc2010983cb8042601e201098318804260212011f83198047e08ca011f84338047e060a011f82008214a023b002f008ec1b3c023b08f7008ec1ec4023b07ad008ec0ce4023b0333008ec1b4c023b06dd008ec1b9c0db101098327804260f42010982ff804261216010983058042605820109814e804260c4e0109831f804260f2e010980758042604fa01098228804260c9a010981918042608120109820380426060a0852807fc18ec01ff07a1007fc17fc01ff090b007fc182c01ff00cf007fc16d401ff060d007fc1e8c01ff079f007fc1e7401ff00c5007fc02cc01ff0643007fc177c01ff0543007fc128c01ff04a1007fc0b1401ff0039007fc18dc01ff0639007fc05bc01ff0189007fc081c01ff00ff0084c17ec021305970084c1654021301010084c040c021301fb0084c06140213017f0084c17640213024d0084c1254021305d500b54040e0c720103831b8040e0c76010383d08040e0bfe010384858040e0c1a010383058040e0f46010383cf8040e0f3a010380b68040e02ce010382ea8040e049a0103824a8040e0bb201828080c190c0203063f0080c080c020302010080c0774020301cb0080c19340203064b0080c15e40203055f01dd403fe0b6a00ff83cf803fe0f4200ff82ff803fe121600ff8305803fe019e00ff83ce803fe016600ff82ef803fe007200ff8152803fe040e00ff80c4803fe02de00ff80ab803fe018a00ff8321803fe058a00ff8306803fe0c7600ff8250803fe094600ff829c803fe0a8600ff8327803fe026e00ff8120803fe00c200ff82e6803fe089a00ff80aa803fe01ce00ff814e803fe040600ff82fb803fe051e00ff82f2803fe0b1a064c8073c18dc01cf07a10073c17fc01cf090b0073c182c01cf06450073c1ee401cf07a30073c1e7401cf07910073c079401cf01eb0073c1f8401cf01bd0073c06fc01cf00e7007fc07ec01ff016d007fc059c01ff05d5007fc08940fa50083831f8020e0c76008380028020e0f42008382ff8020e1216008383058020e019e008383068020e0c52008382e98020e06560083820c8020e0826008382108020e0882008382218020e0896008383198020e0c9e008381608020e00c2008382988020e0a56008382968020e0a3a008382908020e078200838041803fe035200ff80d7803fe035a00ff831c803fe0c8600ff810b818da010707a10041c17fc0107090b0041c182c0107064f0041c0b04010702410041c18c4010700cf0041c16d40107063f0041c1e7c0107079d0041c1e5c010700390041c0a9401070083007fc17a401ff04fd007fc13fc01ff00fb007fc0a8401ff05f7007fc09f401ff064d007fc133c01ff04c9007fc163c01ff03bb007fc154c01ff04bd0429403ee0c7e00fb83cb803ee0be600fb8132803ee0c9600fb82ba803ee098200fb825d803ee0aa200fb82b480eea01ef064f007bc191401ef07b9007bc1e5401ef029d007bc0a6c01ef0283007bc0a1401ef0269007bc099c01ef07e1007bc087c1015008381528020e040e008380818020e017e008384068020e0f42008382ff8020e1216008383058020e0c9e008381608020e0482008383188020e0b8e008383228020e0f72008383ca8020e0c86008380758020e03ca008380f58020e0fc20083810f8020e01ee0083814c8020e0506008384058020e010600fb805e803ee023a00fa807bc0a9401ef0295007bc203401ef07a1007bc17fc01ef090b007bc182c01ef064f007bc0b0401ef060d007bc191401ef0795007bc0a8401ef05f3007bc099401ef0267007bc192c01ef080b007bc15d401ef0623007bc153c01ef064d007bc049401ef022f0149403ce0bee00f3813e803ce0b1a064c8078c17cc01e302650078c15c40c9500eb8321803ae0c9e00eb814e803ae040600eb82fb803ae04fa00eb82f2803ae0b1a064c8030c193c00c3063b0030c16d400c307a10030c17fc00c3090b0030c183400c3060b0030c191400c307b90030c1e8c00c3079f0030c1e7400c307910030c031400c300b30030c190c00c305df0030c128c00c304a10030c00e400c306370030c05bc00c301890030c018401d701e50075c07ac01d707e10075c06f401d701bf0075c039c01d701fb0075c05b401d701670075c175401d7022503e94039e0c7200e783d18039e0f3e00e783c98039e030a00e780bf8039e0bb200e7840b81f5a00c302070030c190c00c300610100403660c4e00d983d0803660bfe00d98485803660c1a00d98305803660c5200d9831780366083a00d981d68036601b200e783038039e001e00e783098039e0c0a00e780088039e0a5e00e7822f8039e08ba00e784428039e01ca00e781d88039e007e00e781e580ca201cb08850072c189c01cb063f0072c1e5c01cb03f10072c101401cb03290072c215410a500118302800460c5e00118313800460742001181cf8004601ca001183198004601620011831880046002200e781e980ca201cb06270072c18a401cb07970072c0fe401cb03870072c0ca401cb082b0497403660f4200d982ff80366121600d98305803660c4e00d9831780366083a00d9830680366075a00d9800f80366034a00d982da803660c7e00d983cf803660f3a00d9806f80366007200d9804b80366015a00d9810380366054a00d98036803660a6200d982978036601b200e582f480396067a00e580708039609fa00e5827f80396064a00e5819180396115a00e5845f80eea01c304d90070c137c0775) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xa68092c189c024b06290092c1e54024b06f30092c18fc024b07b10092c1e5c024b07250092c1c64024b070f0092c1c0c024b06f90092c1bbc024b011d0092c0c94024b03230092c047c024b06dd0092c0c34024b030f0092c24bc024b030901dd4047e0c52011f83ca8047e0de6011f83928047e0e32011f83878047e0e06011f837c8047e0dde011f80178047e0d9e011f847b8047e0daa011f83db8047e0f5a011f83718047e0dce011f83768047e0db2011f837b8047e0da6011f837f8047e108a011f83868047e0e3e011f839381c5a021306430084c1e84021305ff0084c242c0213060b0084c193c021302c10084c0a74021302030084c17dc021305e50084c0424023f05cd008fc1134023f) (ReplayFast.packedGroup 2 0x92c17a4024b033d0092c13f4024b04ff0092c0c94024b03230092c22b4024b08bf01dd404260f720109831f804260eae01098092804260e620109839d804260e820109847e804260e8e010983a6804260ea6010983af804260c9e010983228042609da01098498804260f1a0109848c804260eee01098321804260212012b80f2804ae03d6))))
def a8 : List (Nat × Nat) := [(8,0x1b307702f81600a004700b803c005), (48,0x10007f03b81bc0b8047020009c03e0180080022005), (65,0x30417e09f047013808202f0100058022005), (108,0x30411c02e0100078022005), (112,0x70837c1a809f), (114,0x1820be05e82ec1720b3050023803c005), (115,0x29814806603200fe06102f814009c005), (117,0x5f82c010007f03b01c00bc04001b80bc05001f00ec040005), (120,0x8003a01b00b803f81dc06e005), (121,0x8003b01b80bc03f81ec076005), (123,0x2fc0fe04001b80c805e01f00ec06e005), (125,0x10007403941c20de06c83401820b803f81dc06e005), (127,0x3b81bc0c105f023809c0410178080022005), (128,0xb003fc1f60f707002000bc0500268124040005), (129,0x5302900ee06f033019008e02c014009c005), (132,0x17e0b005002000fe07603a01c00de06082f816008e037014008203e018008003c005), (142,0x5a8060828413e005), (143,0x188843a005), (146,0x2000e106f03501a00c105f027c11c01e)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2c50073c193c01cf01370073c090401cf00e70077c04ac0405004f831f8013e003a004f83138013e0b66004f80418013e012e004f80108013e0c76004f80028013e0f42004f82ff8013e1216004f83058013e0c6a004f806f8013e0b6a004f83068013e0f3e004f83ce8013e015a004f82978013e009e00ef801c803be035200ef80d7803be035a00ef831c803be0c8600ef831b803be006a02168027c020c009f06350027c1e84009f05ff0027c242c009f060b0027c16cc009f001d0027c025c009f00210027c18ec009f060d0027c189c009f00ad0027c1494009f064f0027c0b04009f052b0027c14bc009f05f10027c174c009f00df0027c055c009f01510027c013c01df01af00774013e0f42004f82ff8013e1216004f83058013e0c1a004f82d98013e003a004f83138013e0106004f804b8013e0042004f80568013e0a5e004f82988013e0c7e004f831d8013e000a004f83048013e0c26004f83cb8013e0c86004f801a8013e09fa004f827f8013e009e0111818a8044602320111819380446115a0111842b804460776011182658214a009f001d0027c189c009f06430027c00d4009f05b30027c020c009f00970027c0084009f063b0027c1e84009f05ff0027c242c009f060d0027c02b4009f05250027c182c009f052f0027c174c009f063f0027c0014009f05c70027c1824009f06130027c1814009f06030027c18cc009f043d0027c0444009f03cf0027c013c000d00ef82e9803be0c6a00ef83d0803be0bfe00ef8485803be0c1600ef8327803be058200ef80ab803be02a200ef80a7803be054a00ef805f803be0b8e00ef8304803be0c2600ef8302803be0c0600ef8322803be0f7200ef83ca803be0f2600ef80778045e0b9e0117848a8045e07ee011781f98045e0c62011780748045e01da0117805e8045e008a0117814d8045e05420117840c8045e03d6011783f08045e0376011781458045e013a0117809480a1a01df05e90077c174c01df06350077c1e8401df05ff0077c242c01df060b0077c193c01df02c10077c055c01df01510077c174401df014f0077c0a9401df02070077c02fc01df05c70077c182401df06130077c181401df06030077c191401df07950077c1e4401df06330077c10f401df00b10077c044c01df00eb0077c043c01df03d10077c0f3401df02a10077c00dc01df01eb0077c02f401df01b90077c09bc01df08150077c021401df010d0135402b60ba600ad831f802b60c7600ad8002802b60f4200ad82ff802b60c1200ad8309802b60c0a00ad8485802b60c1600ad831a802b601be00ad82da802b60c1a00ad8314802b60f3e00ad83ce802b6018a00ad8059802b60c8600ad82ef802b60a8600ad829f802b6094600ad8250802b6058a00ad801c802b60c6e00ad80ab802b602de00ad80c4802b6029e00ad8081802b60b9a00ad82f0802b6039600ad8030802b60c9600ad8218802b6085600ad82b7802b6111203b0804bc1e84012f05ff004bc242c012f060b004bc18d4012f00df004bc1824012f0613004bc189c012f05b5004bc1834012f063f004bc1e7c012f079d004bc18bc012f00cf004bc025c015b05310056c149c015b05290056c14bc015b052b0056c18ec015b01a50056c00e4015b01570056c081c015b02a50056c04b4015b01310056c17a4015b00350056c13f4015b03250056c0c8c015b04ff0056c22b4015b08bf01dd4025e0c4e009783d08025e0bfe009783048025e0c26009783178025e019e009784858025e0c160097831a8025e01be009782da8025e0c1a009783cf8025e0f3a0097800f8025e034a0097801c8025e012e00ad8056803be02ae00ef8036803be075600ef81d4803be0c5600ef8316803be01de011780998045e049e011781298045e014a011780a28023a01df06030077c045c01df06330077c245401df06310077c03bc00a10117808b80132026707a10099c17fc026706090099c184c026706350099c053c026701510099c041c026701230099c18c4026709150319404b60c6a012d83d0804b60bfe012d8485804b60c16012d8321804b6058a012d8327804b603de012d80968080a026306350098c1e84026305ff0098c242c0263060b0098c18fc026305e70098c0384026306430098c0b14026302030098c04b4026304f10098c13ac0775012d83d0804b60bfe012d8304804b60c26012d831a804b61216012d8305804b60c9e012d811f804b60256012d809a804b60262012d8318804b6122a06328095c193c025705e50095c18d4025701510095c0a74025705d10095c0a3c025705f70095c16340c99001f83138007e0f42001f82ff8007e1216001f83068007e0c16001f831f8007e0c76001f800f804ae000a012b82a3802ca019f042d0067c109c019f06310067c02c40c650083800e8020e0c4e008380058020e0b66008383d08020e0bfe008384858020e0c1a008383058020e0c7e008383cb8020e01b2008380678020e00420083831d8020e000a00838041804ae0c0e012b8007804ae0c26012b8302804ae0212012b8192804ae0646012b8095804b60a5e012d8299804b608be012d822e804b610ce012d8442804b610aa08528095c1e84025705ff0095c181c025706130095c18140257063b0095c16d40257090b0095c18340257060b0095c18fc0257079f0095c1e74025707970095c0314025700b30095c190c025705df0095c150c025705470095c128c025704a10095c00e4025706370095c05bc025701890095c040c025701cb0095c192c0257045f0095c1174025708670095c2214025703e9042940426083201098209804260c6201098058818ca0107063f0041c189c0107063b0041c0014010707a10041c17fc0107090b0041c182c010700d90041c033c010705b50041c18340107079f0041c1e74010700830084c03fc021305f10084c14c40213052f0084c14ac0213052d0084c14cc021305250084c193c021301370084c0494021306430084c06bc021300390084c055c021302070084c0a940211) (ReplayFast.packedGroup 3 0xb1001bc044c006f00eb001bc043c006f02a1001bc00dc010b01eb0042c02f4010b05f30042c06e4010b026f0042c16fc010b08150042c021401df010d01354039e0c7600e783d08039e0bfe00e784858039e0c1600e7831a8039e01be00e783048039e0c2600e782da8039e0c1a00e7831f8039e0f3e00e783ce8039e018a00e780598039e0c8600e782ef8039e0a8600e7829c8039e094600e782508039e007200e7831b8039e02ae00e780b78039e031200e781038039e054a00e780818039e039600e783258039e01ce00ef82fd803be0b2e00ef82ca803be0abe00ef82b0803be077600ef8318803be0afa00ef8058818ca01cf06350073c1e8401cf05ff0073c242c01cf060b0073c190c01cf))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x45848a801160c62004580768011601d2004580228021605360085815080216017a008580f5802160bee008582e1802161032008583f08021603760085814580216013a0085809480a1a006f05e9001bc1744006f07a1001bc17fc006f090b001bc182c006f064f001bc0b04006f0137001bc171c006f0603001bc1914006f0795001bc1e44006f) (ReplayFast.packedGroup 1 0xde0f42003782ff800de121600378305800de0c9e00378160800de026e003782e3800de0c0600378322800de0f72003783ca800de0f260037801b801160c66))))
def a9 : List (Nat × Nat) := [(15,0x1dc0be047013806002e0100078022005), (27,0x1b30bf058025c10007f03b00dc061028010407a03901800bc040005), (39,0xbf010004401e005), (65,0xc1010004401e005), (75,0x30011c02e0100078022005), (86,0xee06002fc13e08e0270080022005), (103,0x1b305f82bc13e005), (115,0x1dc0de06002f811c04e0178080022005), (132,0x1b306082fc13e005), (153,0x140060020007c03001680a4040005)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x60b0005c193c001702bf0005c189c001705e70005c1834001706450005c18a4001707b90005c1e5c001707930005c1e440017063b0005c00ac001701b30005c0074001702090005c082c001702150005c0ae40017000b0016c1f8c005b08af0016c1f84005b049b0016c0164005b02850016c20dc005b006b0016c0a74005b029f0016c24bc005b00f90016c092c005b025500284002e0c76000b83278002e0c62000b82f38002e0c8a000b831f8002e0f72000b81dd8002e0016002d83f2800b61182002d83f0800b60936002d8025800b604d2002d82ea80702004307a10010c17fc0043090b0010c182c004306290010c1e5c004301a70010c06ac004306390010c18dc004302df0010c0b34125d001d831d800760f42001d82ff800761216001d8305800760c9e001d815f800760bce001d82f4800760c8a001d83dc800760406001d8100800760bca001d8005800760fc6001d844f80076115e001d83f0800760936001d80eb800761002001d80ec800760c72001d83268007608fe001d824780076098e058c8005c18ec001706450005c18fc001707b90005c0eec001707e50005c2304001707e10005c018c0935000782d98001e0f42000782ff8001e1216000783068001e0c160007831f8001e003a000782de8001e005a000783138001e00160007831a8001e00f6000783218001e01c20007800380086064a00218191800860042008382988020e0a5e00428010c0074004305bd0010c00b4004306270010c18fc0043000b0010c18d40043007b0010c190c004300e10010c16cc004300070010c0c8c004303250010c1e84004305ff0010c242c0043060d0010c182c004300830010c010c004305450010c00dc004300210074c02fc0c75008380038020e003a008380058020e0c6a0083803d8020e0c86008380168020e0b66008383d08020e0bfe008384858020e0c1a008383058020e094a008382a38020e0c7600838010800da008704ff0021c13f4008708bf0021c22b407750007831f8001e003a000780168001e0c4e000780058001e0c6a0007803d8001e0c86000780708001e0f42000782ff8001e0c12000783098001e0c0a000782de8001e0b66000784858001e0c1a000783058001e019e000783178001e00420007831d8001e094a000780218001e0a5e000782928001e09fe0007827e8001e000e008384568020e10ae008381e78020e0776008384998020e11760083841681272008707a10021c17fc0087090b0021c18340087001d0021c002c008706350021c01ec008706430021c00b4008706270021c1824008706130021c033c0087062f0021c00840087063b0021c12940087063f0021c0384008705bd0021c16cc008706290021c1e5c008704970021c12640087004f0021c1684008700070021c22d40087082d0021c0eec0087048904974001e003a000780168001e0c4e000783d08001e0bfe000780058001e0c12000783098001e019e000782e98001e0c0a000782de8001e000e004380218020e07ea043c8027c13fc009f0083027e4002e003a000b80168002e0c4e000b82de8002e0b66000b83d08002e0bfe000b84858002e0c1a000b83058002e0c7e000b80278002e0042000b831d8002e000a000b8005803a6064a00e98191803a6006600e98321803a600f600e9806f803a6017e00e98297803a60a66003e806fc1e8401bf05ff006fc242c01bf060d006fc182c01bf0543006fc151c007d00bf824b802fe093200bf845a802fe119203ba801fc1e84007f05ff001fc181c007f0613001fc1814007f0629001fc117c007f003f005fc2214017f03f101d8402360c76008d831f80236092e008d824c80236116a008d804680eea0067063f0019c189c006700050019c1e84006705ff0019c242c0067060d0019c16b4006704a500924002e0c7e000b800e8002e005a000b83138002e009e000b80108002e0c76000b80028002e0066000b82de8002e001600bf82d9802fe0f4200bf82ff802fe121600bf8306802fe0c1600bf8314802fe0ba600bf820c802fe082600bf8210802fe021200bf8318802fe0c6600bf8327802fe0c2600bf8120802fe0c0e00bf803d802fe029a00bf80a4802fe088200bf8221802fe089600bf8222802fe0c8600bf8252802fe09fe00bf827e802fe010600bf8295802fe0a5a00bf828e802fe0a4200bf81e0802fe01f600bf8042802fe054200bf8154802fe055a00bf807e802fe0b7e00bf805a802fe00fa00bf8026802fe0c5600bf81a780dea010b063f0042c1e5c010b05f70042c09f4010b064d0042c133c010b04c90042c163c010b03bb0042c154c010b04bd04294020e092e0083824c8020e11560083845d80eea009f001d0027c00b4009f06270027c16f4009f05b30027c1e84009f05ff0027c242c009f060d0027c182c009f063f0027c18a4009f062f0027c1074009f03ad0027c00dc009f05310027c14bc009f00390027c190c009f007b0027c181c009f045f0027c1174009f06130027c0f14009f06050027c0394009f03b10027c0f2c00850039807080492006f062f001bc189c006f05bd001bc1e84006f05ff001bc18fc006f0629001bc1e5c006f0011001bc0e84006f039f001bc184c006f0607001bc01ec006f0643001bc0384006f0325001bc0c8c006f083d001bc20ac125d001d82da800760b66001d83d0800760bfe001d8485800760c1a001d8305800760c7e001d83cf800760f3a001d800e800de0c4e00378041800de0c6a0037806f800de012e00378010800de0c7600378002800de009e00378073800de0be200378298800de0a5e00378295800de0a4a00378022800de035e0037801c800de0c6a003783d0800de0bfe00378485800de0c1600378327800de05820037809b800de0c1200378309800de017e003780ab800de040e00378152800de029e0037801b80542008b063f0022c189c008b063b0022c0014008b07a10022c17fc008b090b0022c190c008b00350022c13f4008b03250022c0c8c008b00150022c22b40775) (ReplayFast.packedGroup 3 0x4b84608012e0936004b813a8012e125e004b816d8012e0dba004b808f8012e0e62004b839d8012e0e82004b847e8012e0e8e004b83a68012e0ea6004b83af8012e014e004b81348012e00c6004b814d8012e057202008005c001c001706250005c1e84001705ff0005c242c0017060d0005c0ee4001705e70005c17a4001705d30005c18bc0017041d0005c1044001704170005c107c001700690005c18cc001706310005c02c4001706130005c181c001704410005c110c0017002d0005c1774001704a70005400b609e6002d844f813d2001700070005c1894001705b30005c0bec001702fd0005c0084001707a10005c17fc001706330005c18c4001700b10005c184c001706070005c242c0017))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x4b82f38012e0bd2004b82d98012e0c8a004b82768012e1262004b83c68012e1232004b83bb8012e0f72004b83ab8012e0c52004b83d88012e0f2e004b81dd8012e0fca) (ReplayFast.packedGroup 0 0x4b83188012e0c7e004b831d8012e046e004b83278012e000e004b83128012e0042))))
def a10 : List (Nat × Nat) := [(3,0x4401e005), (5,0x2000ee06f830417e061017008001e005), (14,0x2c015208003f81dc0df06802f01740b805b023811a0610280138040005), (16,0x12208d04481840a2005), (22,0x1fc0e006f833813c05e), (25,0x38419e0c105f023803c005), (27,0xee05f02c011c02e0108078022005), (28,0x10007083501a00c105f027c11c01e), (31,0x80030417c0b0050026c080005), (33,0x10007083781a80d0050026c12e060), (34,0x80034017c08e030013803c005), (37,0x100077037c1ac0d005c02d811a08904001b80c204e01f008001e005), (39,0x4001dc0e106f03501a00cf05002380c004e), (66,0x4001d80e507083741b20bc03f81ec076005), (70,0x11107703781a0097047014009c005), (95,0xee06f03501a00cf04d825c11c04e), (111,0x3441820be050026c080005)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x92f0077c170c01df00070077c189401df07a10077c17fc01df090b0077c183401df04a70077c177401df05b30077c1e4401df049b0077c0b1c01df05d90077c123401df08ed0077c0b5c01df02f30077c0b2c01df08950077c0e2401df03470077c171401df05190077c21b401df054d0077c0e5c01df08d501ac403b60bce00ed82f4803b60c8a00ed831f803b60f7200ed83d1803b60f3a00ed82ea803b608ee00ed8235803b6077600ed831b803b60fca00ed83f0803b6038600ed8100803b60422016c8074c18d401d307a10074c17fc01d3090b0074c182c01d303810074c18b401d300d50074c048c01d3009f0074c056c02a100c780038031e0c4a00c783d08031e0bfe00c784858031e0c1a00c782538031e0bba00c783048031e0c2600c783178031e016e00c781d78031e019e00c783028031e0c0600c782e98031e0b6600c7831f8031e0c5200c783cb8031e05f600c7817e8031e009600c7821d8031e071600c7808c8031e074600c784138031e125e00c7816d8031e106e00c784298031e093600c781688031e0baa00c7823b8031e11ca08908025c16cc009707a10025c17fc0097090b0025c1834009700070025c18940097062f0025c0ebc009704a70025c0bf4009702fb0025c18fc009706290025c1e5c0097036b0025c0efc009703a30025c20d40097092f0025c09d4009702c90025c17640097048d0025c23b4009708530025c0b941129000b82f38002e0bd2000b82e98002e000e000b83128002e0f42000b82ff8002e1216000b83068002e0c16000b831f8002e0016004b80258031e0bbe00c7829f8031e0a7200c782538031e096600c782578031e0c7600c7831b8031e0c7200c780138031e048600c783138031e065e00c7820c8031e082600c780848031e0c9e00c783188031e0c6600c783098031e057e00c783038031e088200c782218031e010600c781dd8031e115200c784588031e01e200c782ac8031e057200c781008031e039600c782b88192a010707a10041c17fc0107090b0041c182c0107064f0041c0afc010705e70041c17a4010708c30041c22e4010700f30041c0a74010702b90041c080c010701dd0041c16340c99004b80058012e0b8e004b82e98012e000e004b83128012e0f42004b82ff8012e0c7e004b83cb8012e0096008383038020e0c26008383018020e0c0a008380848020e0c4e008380138020e0c760083811b8020e00f6008384818020e0232008381df810d200f707a1003dc17fc00f7090b003dc182c00f7064f003dc0afc00f70241003dc181c00f70613003dc042400f70627003dc009c00f7063b003dc181400f70603003dc171c00f70007003dc189400f7060d003dc0ee400f705d3003dc16cc00f7063f003dc18a400f7079f003dc1e5c00f702fb003dc0bf400f70021003dc016400f7007b0041c18cc010704350041c0efc010708530041c0b44010702c90041c0b3c010706370041c24bc0107062b0041c08b4010702dd0041c0b7c010700cb0041c18b4010706390041c0264010702390041c02a40107025b012b401ee0f42007b82ff801ee0c0e007b8309801ee0c0a007b831f801ee0f2e007b81f7801ee0232007b822d801ee10ba0852802cc1e8400b305ff002cc242c00b3060b002cc18a400b307a3002cc1e7c00b30797002cc0b9400b302e3002cc0b6c00b30639002cc18b400b3092f002cc08e400b300c7002cc095400b302cd002cc09d400b3062b002cc18dc00b305d9002cc08b400b30183002cc098404ad004b80058012e0b8e004b80038012e0c4a004b83d08012e0bfe004b84858012e0c1a004b81dc8012e0bce004b82e98012e0b66004b83058012e0c52004b83ce8012e0f2e004b81628012e0892004b82208012e0886004b80668012e05f6004b817e8012e0042004b802580166004e00598121801660c4e0059819780166083200598209801660c9e00598318801660c660059803580166125e005981668016605960059831b801660c560059811680166020e0059803e80166011e005980608016602b20059815380166017a005980aa80166022a029c8025c001c009706250025c1e84009705ff0025c242c0097060d0025c0ee4009705b30025c1124009702fb0025c0bf4009700210025c182c0097000b0025c0334009704430025c1104009702c50025c179c009705d30025c1914009704ed0025c24c40097078d0025c2464009707770025c1ee40097063f0025c1d5c009706290025c1ec40097079d0025c1e5c0097063b0025c0014009702370025c189c0097064f0025c09040097004b002cc172c00b3040f002cc18cc00b3006b002cc24bc00b30255002cc0b3400b30825002cc09d400b30827002cc18ac00b30637002cc123400b3022d002cc0eec00b307e3002cc22c400b303db002cc187c00b30349002cc212400b306dd002cc047c00b30731002cc1cec00b30741002cc23f400b30747002cc1d3400b30753002cc1d7c00b300a7002cc016400f70285003dc0a7400f702a7003dc0abc00f70093003dc02d40241006b83d0801ae0bfe006b8485801ae0c16006b8327801ae0482006b8066801ae058a006b82f4801ae0c1a006b816e801ae05be006b8316801ae0c72006b804c801ae0246006b811c801ae009a006b80ad801ae041a006b812d801ae0552006b80aa801ae0402006b8075801ae04ae006b814d801ae0bc2006b829a801ae04e2006b82f9801ae0ae2064a8025c1e84009705ff0025c242c0097060b0025c18fc0097063b0025c08dc0097064f0025c0904009700070025c1894009705b30025c0bec009702fd0025c0084009700cd0025c0b14009705e70025c17a4009706290025c1e74009707970025c18c40097004b0035c22bc00d7049b0035c20dc00d7092f0035c095400d702cd0035c18ac00d706370035c041c00d7007d0035c08b400d700950035c056400d7020b0035c096400d702a70035c055400d702030035c095c00d7029d0035c179400d705ef0035c0a3400d705f70035c16340c99) (ReplayFast.packedGroup 3 0x49b007cc0b6401f305d5007cc11dc01f308e5007cc21ac01f302f3007cc0b7c01f30891007cc0da401f30853007cc175c01f3050d007cc216c01f30859007cc11e401f30969007cc2374111900ef8005803be0f4200ef82ff803be0c1200ef8309803be0c5e00ef8067803be0bd200ef82f3803be016e00ef8016803be018e00ef83c9803be0b6600ef83c8803be000e00ef82ee803be005600ef80d9803be121600ef8306803be0c4a00ef81d7803be0c0a00ef8301803be0c1600ef831a803be058a00ef82e9803be0c5200ef83cb803be0c6600ef821d803be06d600ef81e7803be077e00ef81d1803be01d200ef8497803be01de00f98235803e601da00f980d5818da01df06290077c1e5c01df))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x10383d18040e0f3e010383cb8040e125e0103807c8040e0bb2010382468040e0902010381dd8040e0c72010383f18040e0fc2010380eb8040e030a010381098080a01f30629007cc1e5c01f3092f007cc16fc01f30007007cc189401f307a1007cc17fc01f3090b007cc183401f304a7007cc177401f305b3007cc18fc01f307a3007cc1e4c01f3) (ReplayFast.packedGroup 0 0x10382f38040e0bd2010383228040e0c7e010383148040e0f72))))
def a11 : List (Nat × Nat) := [(5,0x100077037c1820bf030808001e005), (37,0x3b81be0cf05f82dc1660a001980b801e005), (44,0x1dc0d006782c014009d0488234112080037014005e005), (53,0x8003f81780b8048823411606102f014008203e01d80bc040005), (61,0x8003f81dc0d006082fc14006102000bc01e005), (65,0x2000fe076037c1b60bc03701840a004d01f00ec040005), (99,0xee06f833c1800bf05000b801e005), (116,0xc005782ac11608001f00ec040005), (118,0x2a40df067831c10e0800308140040005), (119,0x2000ee06f82fc174061017008001e005), (124,0x1dc0df067832816c0b405802a814e0a104d021801e005), (129,0x2a40ee06f833c16c0b405802a814e0a104d0218100061028008001e005)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa5827680296126200a583c680296123200a583bb802960f7200a5831f802960eae00a58314802960f6200a583ce802960f2e00a5817d8029605fa00a5809a802960c7600a5811f80296027600a58424802960dba00a5808f802960e6200a5839d802960e8200a5847e802960e8e00a583a6802960ea600a583af80296014a00db84978036e059a00db81658036e0c6e00db80908036e0c5600db81168036e014e00db80838036e01b6013d8047804f6050a013d815380a72014b07a10052c17fc014b00b10052c184c014b06070052c242c014b060b0052c0afc014b062f0052c17a4014b00070052c1894014b05b30052c1e7c014b02df0052c20d4014b02dd0052c18e4014b03a30052c18b4014b05bf0052c0354014b01230052c08e4014b00a5009ec02bc027b020d009ec0aa4027b0051009ec0804027b0559009ec0dd4027b05e10078404ee0b66013b8003804ee0c4a013b817e804ee05f6013b83d0804ee0bfe013b8058804ee0c26013b8303804ee0c5e013b8485804ee0c16013b831f804ee0c52013b83ce804ee0f2e013b8096804ee0c56013b8083804ee01b6013b809c804ee125e013b8166804ee0592013b8413804ee0c6e013b8429804ee0746013b8116804ee05c6013b82e1804ee011e013b805780132027307a1009cc17fc0273090b009cc182c0273062b009cc036c0273062f009cc001c02730625009cc16cc0273079d009cc20d4027302dd009cc0e8c0273062d009cc16fc02730123009cc02540273015900aa404d60c52013583cb804d60bba0135824c804d6092e0135841b804d61052092e8077c17a401df05d30077c001c01df06250077c16cc01df07a10077c17fc01df090b0077c183401df060b0077c18fc01df05e70077c002c01df06090077c18d401df06130077c0b1401df06050077c03bc026b05c7009ac0334026b0111009ac18ec026b0027009ac068c026b0243009ac189c026b031b009ac0c74026b032f009ac0c7c026b064f009ac044c026b0915009ac0fbc026b0119009ac0fdc026b03f3009ac18c4026b0115009ac0edc026b012d009ac14fc026b0539009ac12bc026b0639009ac04d4027302cb009cc0c0c02730139009dc17340277014f009dc083c02770203009dc1794027701dd009dc16340c9901398165804e6103e0139831c804e60f42013982ff804e6121601398306804e6076e013982e0804e60bce013982f4804e60c1601398314804e60f46013983cf804e60f2e013981bb804e612d2013981b1804e6026e01398438804e605c601398316804e606ae0139811c804e611b6013982c9804e60c9a013980ee804e602fe013981098080a026f063f009bc18a4026f07ad009bc1e7c026f0797009bc214c026f02e9009bc0c2c026f034f009bc22a4026f03c1009bc0eec026f0811009bc23040a1d013583d0804d60bfe01358485804d60c1a01358003804d60c4a013581db804d60c6201358305804d603460135831a804d6058a013582d9804d60c7e01358314804d60f2e01358497804d6026a01378181804de02620137816d804de0b9a01378429804de029e013781f5804de056201378325804de04ca0558809ac1e84026b05ff009ac242c026b060d009ac001c026b0625009ac04b4026b04af009ac18e4026b05e9009ac16cc026b063f009ac1ec4026b07a3009ac1e7c026b0797009ac1e4c026b02f7009ac0b3c026b02d9009ac214c026b05d9009ac0c5c026b05e5009ac0614026b02130101404c60c52013183cb804c6125e013183d0804c60bfe01318485804c60c1601318306804c6025a0131829f804c6000e01318312804c6076e013182e0804c60b6601318181804c606ee013184b4804c605ba013182df804c606ce0131846680d5a025b07a10096c17fc025b090b0096c1834025b00070096c1894025b03b70096c16cc025b063f0096c18a4025b07970096c0bec025b02fd0096c0b2c025b02cf0096c24bc025b02db0429404560c560115803e8043a0227064f0089c1e84022705ff0089c242c0227060b0089c18d4022700cd0089c171c022706090089c184c022706050089c180c022702c50089c17a4022705d30089c001c022706250089c1834022706330089c10f4022703c70089c0f44022703bf0089c045c022701150089c14fc022704b30089c18dc0227012b0089c08040227020f0089c0ae4022701510089c044c0539012b82f0804ae0396012b82b88192a024306370090c1e84024305ff0090c242c0243060b0090c068c024305e90090c1e8c0243079d0090c0574024301c30090c08040243021100b64045e0f42011782ff8045e1216011783058045e0c6a011780668045e0c1a011781db8045e0766011783158045e0c5a0117804c8045e0266011780ad80132022b07a1008ac17fc022b090b008ac182c022b0635008ac0334022b02c5008ac001c022b0625008ac16cc022b063f008ac18a4022b0797008ac0bec022b02fd008ac0454022f092f008bc0b34022f02cb008bc0b24022f0637008bc18ac022f0853008bc08b4022f02e5008bc0b8c022f0639008bc18b4022f0239008bc04cc022f025d012b404560c660115831a8045600d60115816e8045605b6011582e881032022305d30088c0014022302370088c10e402230915021b403be0f4200ef82ff803be001600ef8304803be0c2600ef8302803be0c0600ef8485803be0c1600ef831a803be058a00ef82f3803be0bd200ef82e9803be000e00ef8312803be0b6600ef8306803be0c8a00ef8314803be0f6e00ef83cb803be0f2a00ef83c9803be0f2200ef8317803be019e00ef81d7803be016e00ef8016803be0bba00ef8015803be01c600ef80d9803be018e00ef8077804460b9e0111848a8044607160111808c8044607ea011183e6804460746011182df80446021e011181ae80446125e0111807c8044602060111824080446034e06388087c18d4021f07a10087c17fc021f090b0087c182c021f079d0087c18ac021f01070087c036c021f014f0087c05640129) (ReplayFast.packedGroup 3 0xa5815f802960c2600a5830380296088600a582258029601de00a580528047e0bbe011f82538047e0966011f82578047e0c76011f80908047e0c72011f811f8047e01b600a68052c001c014b06250052c16cc014b02fb0052c0bf4014b00210052400be005e011f83678047e11ee011f83148047e0f2a011f83798047e0f6e011f83d88047e0f5a011f808f804ee0dba013b8421804ee1092013b8369804ee0e3e013b836c804ee0e4e013b8370804ee0e2e013b8376804ee0e1a013b837f81bda01b705e9006dc0a1401b701d7006dc0a7401b702b90101402960f4200a582ff80296016200a58309802960c0e00a58485802960c1600a5832780296057e00a58003802960c4a00a582d9802960c8a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa5830680296077200a582e9802960f7200a5831f802960eae00a58017802960e6200a5839d802960e8200a5847e802960e8e00a583a6802960ea600a583af802960c8a00a5827680296126200a583c680296123200a583bb802960c1600a5831780296083a00a5820b80296083e00a58034802960c4e00a58318802960c9e00a580f8802960162) (ReplayFast.packedGroup 0 0x296000e00a58312802960f4200a582ff802961216))))
def a12 : List (Nat × Nat) := [(23,0xc44005), (82,0xee06082fc0c203b017008001e005), (109,0x7f02000fe06e03081780b605002680f8076020), (119,0x8003b81be0bf030808001e005), (135,0x6002a010003e01b8098040005), (136,0x6cc1be0d4067830017e0ae), (137,0x2000fe06002fc1740a003701840bc050017808001e005), (138,0x6002a010003e01b80bc040005), (139,0xc0058824410003e01d80bc040005), (144,0x6402000c205e02b813c040005), (149,0x8003d81d00b80308164092005), (150,0x1a00b4054828001e005), (152,0x1700b605a02b81520a0044021801e005), (154,0x7703781a00cf0470234112005), (155,0x1f40ee07603981be0cc05c02d01540a905282801380960468228110005), (156,0x1dc0b0054023411608002080f8076038017008001e005)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x741009fc23f4027f0747009fc1d34027f0753009fc1d7c027f076b009fc20a4027f02cd009fc0484027f00a7009fc1d8c027f0285009fc12dc027f029d009fc1784027f02b90100404ee0c52013b83cb804ee125e013b82e1804ee0c9e013b8319804ee0bd2013b8003804ee0c4a013b82d9804ee0f72013b831f804ee0eae013b8017804ee0e62013b839d804ee0e82013b847e804ee0e8e013b83a6804ee0ea6013b83af804ee0eca013b83b7804ee0eea013b83bd804ee0c8a013b8276804ee1262013b83c6804ee1232013b83bb804ee0ee2013b83b5804ee0f42013b82ff804ee1216013b8305804ee0c76013b824b804ee0932013b8414804ee08ea013b8239804ee08d6013b8476804ee05fe013b81dd804ee0ec6013b831b804ee0712013b8483804ee1176013b80e1804ee0356013b81c9804ee072a013b8079804ee0402013b815c80a72022707a10089c17fc0227000b0089c1824022706130089c18cc022700b10089c18c40227090b0089c182c022706350089c0b14022700070089c18940227060d0089c04ec022705df0089c129c022704b30089c12bc0227063b0089c18e40227013d0089c18bc022700270089c090c022706270089c10c40227064f0089c07bc0225013d82e9804f60f72013d831f804f60eae013d8017804f60e62013d839d804f60e82013d847e804f60e8e013d83a6804f60ea6013d83af804f60c8a013d8276804f61262013d83c6804f61232013d83bb804f60f42013d82ff804f61216013d8305804f6019e013d805b804f60c4e013d8327804f603e2013d811f804f60242013d806d8029a027707a1009dc17fc0277000b009dc182402770613009dc18cc027700b1009dc18c4027700ef009dc242c0277060b009dc18d4027702c5009dc174c02770007009dc1894027705b3009dc029402770117009dc047c027702fb009dc0bf40277063b009dc008402770027009dc090c02770627009dc10c40277064f009dc07bc022500a583d0802960bfe00a58005802960c1200a58309802960c0a00a58058802960c6200a581e6802960c0600a581df80296121600a58305802960c6a00a58162802960ba600a58003802960c4a00a582d9802960f7200a5831f802960eae00a58017802960e6200a5839d802960e8200a5847e802960e8e00a583a6802960ea600a583af802960c8a00a5827680296126200a583c680296123200a583bb802960c1a00a58314802960f2e00a5831780296019e00a581d780296016e00a5831380296023e00a5817d8029605fa00a581d1802960c9e00a580f8802960c7600a580108029601d200a5811f80296125e00a5816680296059200a580908029610a600a580538029605ca00a5806d818e2001705d30005c001c001706250005c1e84001705ff0005c242c0017060d0005c182c0017079d0005c0ee4001700a50005c104c001704150005c10440017040f0005c189c0017064f0005c18bc001706310005c07c4001700270005c0904001702bf0005c18ec001704a70005c04ec0017011f0005c002c027b05ab009ec112c027b064b009ec181c027b0265009ec184c027b029b009ec0464027b02a7009ec04b4027b062b009ec032c027b022b009ec042c011d013b83d0804ee0bfe013b831f804ee0f2e013b8481804ee0892013b808c804ee0c0e0612808fc001c023f0625008fc1e84023f05ff008fc242c023f060d008fc129c023f05b3008fc0bec023f0135017e40296000e00a58312802960f4200a582ff80296121600a5830680296077200a582d9802960c6600a580528047e023e013b809e804ee0276013f8225804fe088e013f8303804fe05f6013f817e804fe0c26013f809a804fe0212013f831d804fe004e0626809ec174c027b0007009ec1894027b07b9009ec18fc027b0757009ec00bc027b0731009ec1cec027b0741009ec23f4027b0747009ec1d34027b0753009ec1d7c027b0645009ec13b4027b0931009ec1e34027b0919009ec1ddc027b07a1009ec17fc027b090b009ec1834027b060b009ec177c027b04a7009ec12cc027b04af009ec18ec027b0639009ec009c027b0243009ec189c027b0421009ec193c027b02bf009ec07bc027b0121009ec036c014d013b8319804ee023e013b8052804ee000e013b8312804ee0f42013b82ff804ee1216013b8306804ee0772013b82d9804ee0276013d8210804f60836013d8313804f60c62013d8013804f60162013d831d804f60c26013d8303804f60892013d817d804f6026a02fc809dc18cc027700a5009dc171c027705d3009dc001c02770625009dc1e84027705ff009dc18fc02770797009dc04ec027b0903009ec1124027b032b009ec181c027b0435009ec184c027b0603009ec0efc0c09013b83d0804ee0bfe013b8485804ee0c16013b8327804ee057e013b8319804ee023e013b8052804ee000e013b8312804ee0c1a013b81dc804ee0ba6013b82d9804ee0f72013b831f804ee0eae013b8017804ee0e62013b839d804ee0e82013b847e804ee0e8e013b83a6804ee0ea6013b83af804ee0c8a013b8276804ee1262013b83c6804ee1232013b83bb804ee0c52013b83cb804ee05f6013b817e804ee00f6013b8010804ee026a013b8220804ee0886013b831d804ee004e013b80f7804ee0c4e013b8035804ee125e013b8166804ee104a013b8090804ee064e013b8053804ee10ca013b82f18247a023f00a5008fc001c023f0625008fc1e84023f05ff008fc242c023f060d008fc0ee4023f05e9008fc174c023f05b3008fc1ee4023f063f008fc1d5c023f002f008fc1cc4023f073b008fc1d04023f08fd008fc1d1c023f074d008fc1d4c023f075f008fc1914023f04ed008fc24c4023f078d008fc2464023f0777008fc182c023f05e7008fc002c023f05fd008fc150c023f05a9008fc16ac023f043f008fc111c023f02fb008fc0bf4023f064d008fc192c023f064f008fc0084023f027d008fc0904023f029d008fc0ae4023f0203008fc0804023f01d9008fc0714014d) (ReplayFast.packedGroup 4 0x4ee0f42013b82ff804ee0016013b8304804ee0c26013b8302804ee0c66013b8058804ee0c62013b81e7804ee079a013b81e8804ee01de013b8485804ee0c16013b831a804ee058a013b82e9804ee000e013b8312804ee0b66013b8306804ee0c52013b83cb804ee0f22013b8317804ee019e013b81d7804ee016e013b8313804ee0746013b8327804ee03e2013b82e1804ee01d2013b8497804ee0276014f809f8053e05fe014f81638053e0282014f82378053e028a014f83168053e01aa014f80918053e009a014f80ad80542028b07a100a2c17fc028b090b00a2c1834028b062900a2c0e0c028b039500a2c0f04028b050502a6405060f42014182ff8050612160141830580506016e0141832780506047e014180d180506019e014183138050603e201418162805060ba6014183dc805060c7e014183ab80506005e01418398805060e76014183a08050611fa014183a3805060e9a014183a9805060ebe014183228050609da01418498805060f1a0141848c805060eee0141809080506027a01418053805060c72014181428050605ce0141814e805060c5a014181548050601aa004c809fc1e84027f05ff009fc242c027f060b009fc193c027f023f009fc068c027f05e9009fc1914027f04ed009fc24c4027f078d009fc2464027f0777009fc1dc4027f07b9009fc18fc027f0757009fc00bc027f0731009fc1cec027f))
def a13 : List (Nat × Nat) := [(5,0x3b81820bf030808001e005), (82,0x3b81bc0d005f82800c203b017008001e005), (137,0x10007702fc1740a0030808001e005), (143,0x3b81bc0cf058028001e005), (157,0x2000ee06802fc174061017008001e005), (158,0xd9832017e0af04001840a004f02680ec040005), (159,0x3f81ec0de04b024411208704001840bc04f01f00ec040005), (160,0x1b306402fc15e091046818409e04101d80a8040005), (162,0x4001dc0e606803241600af05682ac11a005)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc7831b8031e038600c780d58031e040200c78108805b2005707930015c16cc005707910015c001c0057002b0063c06cc018f00e30063c18bc018f063b0063c1e84018f05ff0063c242c018f060b0063c1834018f06250063c002c018f06350063c0b14018f013b0063c03bc018f05450063c1824018f06130063c1814018f06030063c174c018f06450063c18a4018f07b70063c1e5c018f07950063c031c01db00ed007cc173c01f303c3007cc046401f303f3007cc0fd401f307cd007cc0e8c01f305bf007cc043c01f3035d007cc24bc01f300f90081c040c027b0481009ec069c0c7100ed831d803b6001600ed8063803b60f2600ed82d9803b60f2200ed8003803b6005600ed80d9803b60f4200ed82ff803b60c1200ed8309803b60c5e00ed8067803b6121600ed8306803b60c1600ed8312803b60c6a00ed8162803b6027600ed8077803b60a6e00ed82a2803b60c0a00ed82f4803b60ba600ed8314803b60f2e00ed8319803b6087600ed81e6803b6079e00ed81d1803b601d200ed8497803b6027a00ed80768055608d6015580d5818da027b0629009ec1e5c027b092f009ec170c027b063b009ec001c027b0625009ec16cc027b063f009ec1e8c027b0791009ec126c027b02c7009ec1764027b048d009ec23b4027b02d7009ec0bcc027b02cd009ec2254027b0389009ec0d1c027b05db009ec1714027b086d009ec21bc027b0493009ec0e5c027b08dd0447404ee0f72013b831f804ee0eae013b8017804ee0e62013b839d804ee0e82013b847e804ee0e8e013b83a6804ee0ea6013b83af804ee0c8a013b8276804ee1262013b83c6804ee1232013b83bb804ee0f42013b82ff804ee1216013b8306804ee0bbe013b8253804ee0966013b8257804ee0c76013b8089804ee03d2013b80f18029a022706390089c17a4022707b90089c18fc022707570089c00bc022707310089c1cec022707410089c23f4022707470089c1d34022707530089c1d7c022706450089c13b4022709310089c1e34022709190089c1ddc022707a30089c1e7c022701210089c029c022701750089c075c022702030089c084c030900ef83d0803be0bfe00ef8005803be0c1200ef8309803be0c0a00ef8301803be022600ef81e1803be0c6200ef81fb803be023200ef8077804ee1216013b8305804ee0c6a013b8162804ee0ba6013b8003804ee0c4a013b82d9804ee0c1a013b831f804ee0c52013b83cb804ee0276013d82e3804f6022a013d82e0804f6076e013d8096804f6029e013d8313804f6086e013d8013804f60bf6013d82cd804f60c76013d824b804f60be6013d8471804f60932013d8459804f60776013d8255804f60912013d8243804f60a16013d8497804f60782013d82a6804f6105e013d8414804f611ae0378809dc1e84027705ff009dc002c02770609009dc184c02770605009dc180c02770113009dc0f0c02770631009dc0fd4027703f3009dc0fdc027700ef009dc242c0277060b009dc18d4027702c5009dc17a4027705d3009dc001c02770625009dc16cc02770645009dc13b402770931009dc1e3402770919009dc1ddc027707b9009dc18fc02770757009dc00bc02770731009dc1cec02770741009dc23f402770747009dc1d3402770753009dc1d7c02770765009dc1dcc0277060d009dc18a402770797009dc18bc027700cf009dc0ebc027700b7009dc189c027703a3009dc193c027705bf009dc07c40277010f009dc0d740277035f009dc24bc0277013b009ec068c027b013d00aac20dc02ab02df00aac0b7402ab063900aac18b402ab023900aac055402af00a700abc1db402af04c500abc09a402af05e500abc156402af02b90101405560c72015583d0805560bfe01558485805560c16015580d1805560bd2015583d1805560f3e015580ba8055603ae015580c18055604260202809ec1774027b0007009ec1894027b05b3009ec1ee4027b063f009ec1d5c027b002f009ec1cc4027b073b009ec1d04027b08fd009ec1d1c027b074d009ec1d4c027b075f009ec1914027b04ed009ec24c4027b078d009ec2464027b0777009ec1e84027b05ff009ec242c027b060d009ec18a4027b0793009ec0bfc027b02d9009ec0b4c027b0375009ec1764027b0121009ec1534027b00a7009ec239c027b07e5009ec0f04027b0515044b404ee0c9e013b82f4804ee000e013b8312804ee0b66013b83dc804ee0c7e013b83ab804ee005e013b8398804ee0e76013b83a0804ee11fa013b83a3804ee0e9a013b83a9804ee0ebe013b83b2804ee0ede013b83ba804ee0ef6013b8322804ee09da013b8498804ee0f1a013b848c804ee0eee013b83b9804ee0f42013b82ff804ee1216013b8305804ee0c76013b824b804ee0932013b841b804ee0902013b8245804ee0912013b817f804ee0c72013b8483804ee0776013b83b6804ee06e6013b81ba804ee034e013b8455804ee03ae013b8078804ee0406013b815c80a6a022707a10089c17fc0227000b0089c1824022706130089c1814022706030089c242c0227060b0089c18d4022702c50089c001c022706250089c1834022706330089c02c4022706310089c0efc02270113009dc053c02770627009dc04ec027b05df009ec129c027b04b3009ec12bc027b063b009ec18e4027b0027009ec04f40c5d013b8003804ee0c4a013b83d0804ee0bfe013b8005804ee0c12013b8309804ee0c0a013b8301804ee0c66013b8058804ee0c62013b81df804ee0226013b80a7804ee0c4e013b81e8804ee01de013b8485804ee0c16013b831a804ee058a013b82e9804ee0b66013b8306804ee0c7e013b8314804ee0f3a013b83cb804ee0276015582e380556022e0155821c80556004e015582fd805560b360155831d80556092e015582fb805560932015584638055611d6015581dd8055609a6015582338055608e60155823880556125e015581e080556106e015582898055605fe015582a68055605ae0155828380b52029f063f00a7c1e5c029f033100a7c0cdc10a5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2f0015c1cc40057073b0015c1d04005708fd0015c1d1c0057074d0015c1d4c0057075f0015c1d94005707730015c18a4005707a30015c1e7c005707970015c18bc005700cf0015c189c005701f10015c00ac01c704970071c126401c705d90071c031c01c7092f0071c120401c704890071c18e401c7076d0071c069c01c701d70071c080c01c7021300c24031e0baa00c782f48031e0c8a00c782768031e126200c783c68031e123200c783bb8031e0ee200c783dc8031e0c7e00c783ab8031e005e00c783988031e0e7600c783a08031e11fa00c783a38031e0e9a00c783a98031e0ebe00c783b58031e0f4200c782ff8031e121600c783058031e0f4600c783ce8031e08e600c782358031e0ec6) (ReplayFast.packedGroup 2 0x15c193c0057063b0015c001c005706250015c1e84005705ff0015c242c0057060b0015c002c005706350015c0b140057013b0015c1824005706130015c17a4005705b30015c1914005704ed0015c24c40057078d0015c2464005707770015c1ee40057063f0015c1d5c0057))))
def a14 : List (Nat × Nat) := [(21,0xfe07702fc0c204e017008001e005), (99,0x67831c10e0800308178040005), (119,0x8003b81a00bf030808001e005), (137,0xcc06402000c205e028013c040005), (157,0x1a20910400184040005), (167,0xb4050827c122005)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2fd0015c00ac009706330025c10440097040f0025c04640097062f0025c18c40097012d0025c03540097007b0025c18ac009706370025c16ac0097007d0025c032c0097022d0025c192c009700930025c042c009702650025c041401f9002b8003800ae0c4a002b8005800ae0b7a002b83d0800ae0bfe002b8485800ae0c1a002b81dc800ae0b66002b8253800ae05f6002b817e800ae0042002b808f800ae00ee002b8303800ae0c26002b8302800ae0c06002b8327800ae03e2002b8305800ae057e002b82e9800ae0f46002b83ce800ae0162002b8318800ae077e002b8025800ae025a002b806a800ae0482002b803d800ae0c56002b831b800ae0b52002b82d5800ae045a002b8326800ae0c96002b813e800ae0396002b814e800ae056601668005c1e84001705ff0005c002c005706090015c184c0057002b0052c029401df00b70077c18bc01df00270077c189c01df04310077c10ac01df06310077c02c40c6500a58015802960f4200a582ff80296121600a58305802960c1a00a58003802960c4a00a58005802960c6a00a5816280296027600a58077802960a8a00a58304802960c2600a58302802960c0600a582e9802960c9e00a580f780296014a015180678054602520151808c80546077e043c8094c1e84025305ff0094c242c0253060b0094c068c025300070094c18940253013b0094c16cc0253063f0094c18a4025307970094c053c025302fb0094c0bf4025300d50094c044c0253091d0094c0b940253092f0094c0b2410a500d5831f803560c5200d583cb80356059a00d5816880356125e00d5816d8214a014b07a10052c17fc014b090b0052c182c014b002b0052c193c014b023f0052c07bc014b060d0052c001c014b06250052c002c014b06350052c0b14014b013b0052c03bc014b053d0052c14dc014b05450052c1824014b06130052c1814014b06030052c17a4014b05d30052c16cc014b07b90052c18fc014b07570052c00bc014b07310052c1cec014b07410052c23f4014b07470052c1d34014b07530052c1d7c014b07650052c1914014b04ed0052c24c4014b078d0052c18a4014b07970052c1e4c014b06270052c038c014b00270052c029401ab03c3006ac046401ab03ef006ac0fdc01ab03f3006ac0fd401ab0631006ac0e8c01ab05bf006ac043c01ab012d006ac0d7401ab035f006ac24bc01ab013f006ac176c01ab02df006ac0bfc01ab02d9006ac0b5c01ab036f006ac120c01ab0485006ac0d1c01ab039d006ac0f0401ab086f006ac18b401ab0493006ac0354025308d90094c05540253012900a8c240402a3015100abc0ac40539015582c581932028305d50449404fe0f42013f82ff804fe1216013f8305804fe0346013f8003804fe0c4a013f831a804fe058a013f809d804fe0bd2013f82d9804fe0c7e013f83d1804fe0f2e013f8089804fe0bae013f8169804fe05fe013f8435804fe068e013f842d804fe10b2013f823c804fe12d2013f846e82232014b002b0052c189c014b00270052c1774014b064f0052c07bc014b05e90052c00b4014b000b0052c1e84014b05ff0052c1824014b06130052c180c014b06050052c038c014b090b0052c182c014b023f0052c1834014b00070052c1894014b06350052c0b14014b013b0052c03bc014b053d0052c1514014b05d30052c16cc014b06450052c13b4014b09310052c1e34014b09190052c1ddc014b07710052c1ee4014b063f0052c1d5c014b002f0052c1cc4014b073b0052c1d04014b08fd0052c1d1c014b074d0052c1d4c014b075f0052c1dac014b06290052c1e5c014b07910052c18cc014b043b0052c0294027f03c7009fc0f44027f03cd009fc0f3c027f03a3009fc170c027f00e9009fc24bc027f013f00a0c0bfc028302c700a0c21ac0283014100aac0d1c02ab05d700aac11b402ab085b00aac11e402ab076300aac055402af02e700abc18b402af00d500abc048c02af004d00abc056c02a101558327805560f42015582ff8055612160155830580556058a0155831f805560f46015583cf805560f2e0155817480556111a015581c78055611b2015584b4805560c560155809e805560bea0155813180556038a015580868055604560155814d8055605760276809ec15cc0c95002b8003800ae0c4a002b83d0800ae0bfe002b8485800ae0c16002b8005800ae0c6a002b8162800ae0276002b8077800ae0c12002b8309800ae0b66002b8306800ae0c7e002b831d800ae0056013d811b804f60b3a013d82cf804f6092e013d824c804f60c9a013d8325804f60206013d807c804f60c4e013d8218804f60856013d8318804f6016206328081c1764020706450081c13b4020709310081c1e34020709190081c1ddc020707b90081c18fc020707570081c00bc020707310081c1cec020707410081c23f4020707470081c1d34020707530081c1d7c020707650081c1dcc020707a10081c17fc0207090b0081c182c020706290081c1e8c0207079f0081c1e5c020700c70081c24bc020704810081c1224020706390081c1db4020701a70081c075c020700ed0081c084c030900f983dc803e60c7e00f983ab803e6005e00f98398803e60e7600f983a0803e611fa00f983a3803e60e9a00f983a9803e60ebe00f98322803e609da00f98498803e60f1a00f9848c803e60eee00f980f6803e603ce00a68076c17a401db07b90076c18fc01db07570076c00bc01db07310076c1cec01db07410076c23f401db07470076c1d3401db07530076c1d7c01db06450076c13b401db09310076c1e3401db09190076c1ddc01db02010076c080c01db01c50076c0764014d002b831d800ae0f42002b82ff800ae1216002b8305800ae0c1a002b8003800ae0c4a002b8005800ae0c6a002b8162800ae0276002b8077800ae0a8a002b8304800ae0c26002b8302800ae0c06002b82e9800ae0c7e002b8015803b60b8e00ed8088803b6023e00ed8071803b6029e00ed808c803b6077e043c8071c174c01c704390071c0f0c086d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2dd002fc24bc00bf02cb002fc18ac00bf007d002fc08b400bf0095002fc096400bf02a7002fc095c00bf0231007b4012e0c9e004b83d08012e0bfe004b84858012e0c16004b81208012e0f3e004b83168012e0132004b811c8012e0152004b812d8012e0552004b812b8012e044e00f68015c18fc00570005008f4009e0016002783d08009e0bfe0027803b8009e0c0e002783098009e00560027831d8009e004e004b83178012e0822004b820b8012e0c66004b8058818c2005707a10015c17fc0057000b0015c01dc005706070015c184c0057005f0015c001c005706250015c242c0057060d0015c0ee40057064f0015c16f4005705d30015c16cc0057060b0015c1e74005704a70015c0bec0057) (ReplayFast.packedGroup 2 0x1ee0c4a007b8314801ee0f42007b83cf801ee0f3a007b83cb801ee123a007b8173801ee125e007b8316801ee0596007b804c801ee0c56007b8055801ee00fa007b80578025200bf064f002fc1e8400bf05ff002fc242c00bf060b002fc090400bf0629002fc1e7400bf0797002fc012c00bf))))
def a15 : List (Nat × Nat) := [(5,0x1dc0bf030808001e005), (19,0x7f03b81820bf030807c01e005), (21,0x3b819e0b0050027c01e005), (37,0xfe05602000bc050026812407c03b01b80c005e005), (47,0x7f024411a08904001780a004d02480f807603801b80c005e005), (61,0x34019a0b0050027c11a08901e00ec07003701800bc020005), (106,0x1920b40488234112005), (113,0x3f81800bf05982b813c033), (118,0x16004001f40f206102f0140040005), (124,0x30817c03e005), (129,0x19e0cb06382000fa0790308178040005), (148,0x1680b004f82000c205e027808001e005), (158,0x3d81e80e806c02e00f0005), (159,0xe806603001600a905082780c205e027808001e005), (160,0xe6067032018e086), (170,0x3e81e80ec06e02f00f8005)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6290049c1e8c0127079d0049c1e5c012707910049c177c012705430049c14fc012705390049c151c012704a70049c12cc012704af0049c18ec012706370049c18e4012701ef0049c0274012704250049c0f1c012703bf0049c0f44012703cd0049c0f3c012706330049c04ac012700930060c0bdc018300b50060c24bc018302c70060c17540183016d0060c0674018302110060c097c018301930060c08140183017d0060c095c0183022d0060c0ddc0c5500b5831b802d60f4200b582ff802d6121600b58305802d6019a00b58313802d6000e00b58312802d60b6600b58322802d609da00b58498802d60f1a00b5848c802d60eee00b583b8802d60f7200b5831f802d60eae00b58017802d60e6200b5839d802d60e8200b5847e802d60e8e00b583a6802d60ea600b583af802d60ed600b583d6802d60f4600b583ce802d60f2e00b58419802d605ba00b5816d802d6064e00b58316802d610a600b5804c802d6061600b58026802d6115200b580b9802d60ec600b580ae805b2012706370049c04ac012706330049c193c012701ef0049c18e4012707a10049c17fc0127090b0049c182c012700cd0049c0904012700770049c0afc012705bd0049c17a4012700070049c1894012705b30049c18fc012706290049c1e8c0127079d0049c1e5c012703030049c03040127092f0049c0b24012702cb0049c214c0127062b0049c08b4012701670049c05c4012701730049c0844012702b30049c024c016b008f005ac0814016b029d005ac02d401df01430077c179401df004d0077c032c01df040b007940306000e00c18312803060b6600c18181803060c6e00c18095803060c6600c183278030603de00c1831c803060f4200c182ff80306121600c18305803060f4600c183ce803060f2e00c1840f80306018200ef82e8803be019600ef8077803d60c5600f5816a803d6045a00f5842f803d602ce00f580b8803d6011e00f58086803d60ae2064a8077c17e401df06270077c001c01df06250077c16cc01df063f0077c18a401df07a10077c1e5c01df05c10077c0b3c01df037b0077c214c01df030d0077c21cc01df03270077c102c01df03570077c233c01df08db0077c164401df05f70077c230c098d00cb83d08032e0bfe00cb84858032e0c1600cb83278032e057e00cb83268032e04fa00cb80ee8032e046a00cb814e8032e057a02908060c193c018301ef0060c18e4018306370060c1e84018305ff0060c242c0183060b0060c0afc018305e90060c001c018306250060c16cc0183063f0060c1e8c0183079d0060c1e5c018300af0060c214c018302cf0060c18ac0183022d0060c059c018302110060c0acc018302050060c0a74018305f7004a402be0c7200af8313802be0bd200af8322802be09da00af8498802be0f1a00af848c802be0eee00af83dc802be0c7e00af83ab802be005e00af8398802be0e7600af83a0802be11fa00af83a3802be0e9a00af83a9802be0ebe00af83b2802be0ee600af83d8802be0f4600af83cf802be061a00af818b802be064e00af82f2802be117200af8102802be0eda00af8109802be02ea0184804ec193c013b063b004ec07bc013b0639004ec1e84013b05ff004ec242c013b060b004ec18d4013b062f004ec0334013b0241004ec1824013b0613004ec1814013b0603004ec0afc013b05e9004ec174c013b07b9004ec18fc013b0757004ec00bc013b0731004ec1cec013b0741004ec23f4013b0747004ec1d34013b0753004ec1d7c013b0645004ec13b4013b0931004ec1e34013b0919004ec1ddc013b07a3004ec1e7c013b0795004ec1e4c013b0631004ec10f4013b00b1004ec0fbc013b03f7004ec0fcc013b0095004ec0294013b00a7004ec05d4013b0185004ec062c013b019f004ec084c013b0261004ec0ad4013b0193004ec0814013b0559004ec0a74013b0165004ec204c013b00f5004ec0a04013b0257004ec02f4013b0239004ec08c4013b009d0057c086c101500a580f780296057e00a582f48029604d200a580e1802960ab200a5815c80812012b05e5004ac0774012b058d03264009e0f42002782ff8009e1216002783058009e0c9e0027815f8009e0016002782de8009e0ba6002780038009e0c4a002782d98009e0c1a002783ce8009e077200278013802560c4e0095820c8025608260095820e80256021200958318802560c6600958317802560c2600958120802560c0e009580a580256028e009580a4802560882009582218025600560095831d802560346009580f78025600be0095829f802560a720095825980256095e0095831b802560c720095802580256014a0095817b8025605ba0095817180256015e009583158025600fa0095811680256012a00c1812c80306054e00c1812b80306046200f68057c18a4015f07970057c24bc015f06270057c1704015f09690057c0ddc015f038f0057c0d34015f034f0057c0d8c015f082b0057c0f04015f08110057c02ac015f03270057c247c015f08c90057c232c0a1d00ab83d6802ae0c7e00ab83cb802ae10a600ab8185802ae026e00ab8454802ae118603ba8052c1714014b06310052c001c014b06250052c16cc014b06290052c1e5c014b03030052c0e5c014b03990052c170c014b00a90052c0b2c014b092f0052c20f4014b03850052402a60c5e00a983d0802a60f3a00a98315802a600fa00a9804a802a6018200bc8052c189c014b00070052c1894014b05b30052c18fc014b06290052c1ec4014b07970052c0b3c014b036f0052c0d34014b034f0052c214c014b03c10052c0c5c014b080f0052c0294015303270054c24cc015308b50054c22dc0a0100a5840780296117200a581dd80296115e00a584588140200bf0007002fc189400bf05b3002fc18a400bf07a1002fc1e7c00bf079d002fc1e5c00bf02fb002fc0bf400bf007b002fc18e400bf005f0052c18dc014b02cd0052c0b4c014b092f0052c18ac014b02dd0052c01f4014b062d0052c0254014b00990052c02bc0155) (ReplayFast.packedGroup 4 0xa183d0802860bfe00a18485802860c1600a1832780286057e00a1831a802860c6200a18304802860c2600a182e980286087a00a1808c80286025a00a1831580286020e00a1831780286019a00a1803e8028600a200a180ac8028602a600a181538028604b200a1810580286033600a1812080286015200a182f480286000e00a18312802860b6600a183dc802860c7e00a183ab80286005e00a18398802860e7600a183a08028611fa00a183a3802860e9a00a183a9802860ebe00a183228028609da00a18498802860f1a00a1848c802860eee00a18306802860bba00a180d18028603de00a182ac80286053a00a182f98028604d200a1813280286014e00a183258028604f600a1840080286100a00a1832680286040a00a180c9802860b4a00a182f0802860baa00a1806080286014200ef831b803be01aa00ef8284811ea014307a10050c17fc0143090b0050c182c014306350050c18bc014300cd0050c193c014302410050c0afc0143022d0050c095c014305ef0050c028401df009d0077c0b9c0c5900c18306803060c1600c181808030605fa00c182a0803060ae200c1842e80fb2012707a10049c17fc0127090b0049c182c012706350049c1824012706130049c01dc012706270049c033c0127062f0049c03340127064f0049c0904012706050049c180c012702bf0049c16f4012705e90049c174c012700070049c1894012705b30049c18340127))
def a16 : List (Nat × Nat) := [(19,0x3f81dc0c105f818401e005), (47,0xfe06802c014009f04001780a003e01e00ec07003701800bc01e005), (73,0x7f03441800bf030808401e005), (74,0x8003e81d80bc030817409a005), (78,0x10007f03b019c0cc06002fc16c0ae0308140092005), (80,0x3f81a00c005f82d815c0a0030813c01e005), (82,0xfe07103081700ae0500278124082037), (84,0xae05401b807c03801b80c0054005), (85,0xee07603981be0cc05c02d01540a905282801380960468228110005), (87,0x6602f014009d04b023811808b04001840bc058028013c03c005), (90,0xc805c02d0140096046822c110058028013c08203b017807801e005), (101,0x1fc0fc03701840bc04d01f00f0076005)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x8182a2802060766008183168020601320081809180206009a008180618020602b6008181068020604b60081815480206017a008180a980206053a008180408022601120105808680416050a0105813e8041605060105812b804160c96010582b8804160eda0105832680416047201058119804160bc20105831c8041610160105810280416099a010581108078201fb05bd007ec189401fb07a1007ec17fc01fb090b007ec182c01fb063f007ec18a401fb0797007ec0bd401fb00d5007ec18dc01fb022d007ec03d401fb091d007ec0b9401fb092f007ec0b2410a500f5831b803d60c9e00f580f7803d60f4200f582ff803d6121600f58305803d6034600f582ee803d6057e00f582f4803d60f7200f5831f803d60eae00f58017803d60e6200f5839d803d60e8200f5847e803d60e8e00f583a6803d60ea600f583af803d60c8a00f58276803d6126200f583c6803d6123200f583bb803d60f4600f583ce803d60c7200f58077803d602ce00f580ce803d6042200f5812f803d6056600f58102803d604ae00f5814d803d603ae00f580be803d6014e00f583fc8064a01df06390077c193c01df01ef0077c1e8401df05ff0077c242c01df060b0077c068c01df02bf0077c1ee401df063f0077c1d5c01df002f0077c1cc401df073b0077c1d0401df08fd0077c1d1c01df074d0077c1d4c01df075f0077c191401df04ed0077c24c401df078d0077c246401df07770077c1e8c01df079f0077c07f401df01c30077c029c01df02850077c05d401df029d0077c0ad4030900c183278030603de00c183d0803060bfe00c18485803060c1600c180d180306025a00c18315803060c6a00c1831780306019a00c1812080306057e00c182f480306000e00c18312803060b6600c18306803060c8a00c1831f803060f7200c183d8803060f2e00c183ca80306060200c1817e803060a8200c182a280306076600c1831680306013200c1809180306009a00c180618030602b600c181068030604b600c1815480306017a00c180a980306053a00c1804080306011200c1808680306050a00c1813e80306050600c1812b803060c9600c182b8803060c9a00c1811c80306046600c182f08030610be00c1831c80306101600c181028030610a600c1826880306044201e0803ec002c00fb0027003ec024c00fb07a1003ec17fc00fb090b003ec182c00fb0635003ec182400fb0613003ec01dc00fb0627003ec033c00fb062f003ec033400fb0605003ec193c00fb05bd003ec174c00fb05b3003ec191400fb04ed003ec24c400fb078d003ec246400fb0777003ec1dc400fb07b9003ec18fc00fb0757003ec00bc00fb0731003ec1cec00fb0741003ec23f400fb0747003ec1d3400fb0753003ec1d7c00fb076b003ec18c400fb043d003ec046400fb03f5003ec04b400fb062b003ec041c00fb007d0060c0144018301050060c02840183063b0060c0014018304970060c0c9c018305b70060c22d4018300fd0060c09a40ec5) (ReplayFast.packedGroup 4 0x6330013c18bc004f06130013c18ec004f06070013c052c004f014d0013c051c004f01490013c01ec004f06390013c0684004f005f0013c07dc004f01f300534002e001600278013801de00fa00778318801de083600778218801de0c6a0077803b8189a00fb07a1003ec17fc00fb007d0044c1824011306350044c184c011300770044c02c4011306270044c10ac0c65007d83d0801f60bfe007d8210801f6082a007d8313801f60c66007d803b801f60162007d83038184a004f000b0013c16f4004f05d30013c16cc004f07a10013c17fc004f063f0013c18a4004f07970013c009c00fb0609003ec18d400fb0613003ec01dc00fb0603003ec181400fb0627003ec033c00fb0093003ec01f4011304250044c0f1c011303bf0044c0f44011303cf0044c18cc011300810044c18ec011300050044c125c011304990044c0c9c011308c90044c20fc011303bb0044c11cc125d008182de80206025a00818315802060f42008182ff80206121600818305802060c6a0081831780206019a008183278020604820081803b802060c4e0081815f802060bd200818003802060c4a008182d9802060c8a00818276802061262008183c6802061232008183bb802060f720081831f802060eae00818017802060e620081839d802060e820081847e802060e8e008183a6802060ea6008183af802060eca008183b9802060c1a008183d8802060f2a008180d18020603de008180608020601fa0081817d802060a82))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x7b83a6801ee0ea6007b83af801ee0c8a007b8276801ee1262007b83c6801ee1232007b83bb801ee0f46007b83ce801ee025a007b806a801ee0c56007b831b801ee045a007b8047801ee02e2007b8153801ee02ce007b82ac801ee053a007b83f9801ee050a00a68013c16cc004f00070013c1894004f07a10013c17fc004f090b0013c1834004f000b0013c190c004f04b50013c0cfc004f03b90013c0bf4004f02fb0013c193c004f05d30013c1ee4004f063f0013c1d5c004f002f0013c1cc4004f073b0013c1d04004f08fd0013c1d1c004f074d0013c1d4c004f075f0013c1914004f04ed0013c24c4004f078d0013c2464004f07770013c182c004f04130013c1074004f01090013c00ac004f) (ReplayFast.packedGroup 1 0x7b82ff801ee1216007b8305801ee0c9e007b811f801ee000e007b8312801ee0f72007b831f801ee0eae007b8017801ee0e62007b839d801ee0e82007b847e801ee0e8e))))
def a17 : List (Nat × Nat) := [(5,0xee05f818401e005), (19,0xfe077030417e09f01b808401e005), (59,0xff05f8184042005), (61,0x3f81a00b4050023411208002f014009e04101f00ec070037018009001e005), (64,0x1fc0f606803001700b4057018409e03e01d808401e005), (119,0x3f819806e030816409e04901f00ec042005), (122,0x7f033019006e034018409e03e01d80c0042005), (126,0x7f034016809f04682240dc06102780f80760300148084020005)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1210 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1210 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1210 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1210 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1210 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1210 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1210 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1210 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1210 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1210 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1210 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1210 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1210 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1210 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1210 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1210 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1210 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1210 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1210 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1210 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1210 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1210 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1210 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1210 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1210 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1210 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1210 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1210 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1210 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1210 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1210 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1210 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1210 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1210 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1210 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1210 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1210 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1210 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1210 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1210 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1210 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1210 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1210 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1210 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1210 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1210 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1210 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1210 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1210 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1210 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1210 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 37, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1210 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<3301) : outRef i%2≠0 → outRef i/2<1210 ∧ newAt (outRef i/2)=i := by
  by_cases he0_26 : i<1664
  · by_cases he0_13 : i<832
    · by_cases he0_6 : i<384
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
        · by_cases he3_4 : i<256
          · have h := routePg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
          · by_cases he4_5 : i<320
            · have h := routePg4 ⟨i-256,by omega⟩
              rw [show 256+(i-256)=i by omega] at h
              exact h
            · have h := routePg5 ⟨i-320,by omega⟩
              rw [show 320+(i-320)=i by omega] at h
              exact h
      · by_cases he6_9 : i<576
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
    · by_cases he13_19 : i<1216
      · by_cases he13_16 : i<1024
        · by_cases he13_14 : i<896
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
      · by_cases he19_22 : i<1408
        · by_cases he19_20 : i<1280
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
            · have h := routePg25 ⟨i-1600,by omega⟩
              rw [show 1600+(i-1600)=i by omega] at h
              exact h
  · by_cases he26_39 : i<2496
    · by_cases he26_32 : i<2048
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
      · by_cases he32_35 : i<2240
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
    · by_cases he39_45 : i<2880
      · by_cases he39_42 : i<2688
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
      · by_cases he45_48 : i<3072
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
            · have h := routePg51 ⟨i-3264,by omega⟩
              rw [show 3264+(i-3264)=i by omega] at h
              exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<3301 → wantedMask (newAt (0+i.val))=get4 s18 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<3301 → wantedMask (newAt (64+i.val))=get4 s18 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<3301 → wantedMask (newAt (128+i.val))=get4 s18 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<3301 → wantedMask (newAt (192+i.val))=get4 s18 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<3301 → wantedMask (newAt (256+i.val))=get4 s18 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<3301 → wantedMask (newAt (320+i.val))=get4 s18 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<3301 → wantedMask (newAt (384+i.val))=get4 s18 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<3301 → wantedMask (newAt (448+i.val))=get4 s18 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<3301 → wantedMask (newAt (512+i.val))=get4 s18 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<3301 → wantedMask (newAt (576+i.val))=get4 s18 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<3301 → wantedMask (newAt (640+i.val))=get4 s18 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<3301 → wantedMask (newAt (704+i.val))=get4 s18 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<3301 → wantedMask (newAt (768+i.val))=get4 s18 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<3301 → wantedMask (newAt (832+i.val))=get4 s18 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<3301 → wantedMask (newAt (896+i.val))=get4 s18 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<3301 → wantedMask (newAt (960+i.val))=get4 s18 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<3301 → wantedMask (newAt (1024+i.val))=get4 s18 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<3301 → wantedMask (newAt (1088+i.val))=get4 s18 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 58, newAt (1152+i.val)<3301 → wantedMask (newAt (1152+i.val))=get4 s18 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1210) : newAt i<3301 → wantedMask (newAt i)=get4 s18 i := by
  by_cases he0_9 : i<576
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
        · by_cases he7_8 : i<512
          · have h := newPg7 ⟨i-448,by omega⟩
            rw [show 448+(i-448)=i by omega] at h
            exact h
          · have h := newPg8 ⟨i-512,by omega⟩
            rw [show 512+(i-512)=i by omega] at h
            exact h
  · by_cases he9_14 : i<896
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
        · by_cases he12_13 : i<832
          · have h := newPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
          · have h := newPg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
    · by_cases he14_16 : i<1024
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

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
