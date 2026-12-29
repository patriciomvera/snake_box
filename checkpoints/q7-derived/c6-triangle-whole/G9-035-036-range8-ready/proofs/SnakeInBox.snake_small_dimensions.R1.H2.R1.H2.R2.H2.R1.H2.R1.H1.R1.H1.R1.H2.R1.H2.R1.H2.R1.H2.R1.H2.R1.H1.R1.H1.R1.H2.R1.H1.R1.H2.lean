import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
  let v : Nat := (if page < 7 then (if page < 3 then (if page < 1 then 0x9284d809303e0328c468127021a1190cc032c0c9331f81460ebc1450ea81430ea4ca1042043a041843610d410410d03a602d839c02d039b32800700f7c06f0f6006d0f5c3b00e9c3a2083028007d02c807e830207f827c0b14c7b0ab80ff03f82a6019023b050013503a40e302b404a else (if page < 2 then 0xc6831b0c746560c7c6580b602931a8c22a08902270880229194c60418c8cfd3344c99321014e0438613181c5db01cc5d83338cc33258c810d183420c544a40c2830f127c55c0c484a132942d011b82cb156c2ce11b02b60ac42b210eccd8329028a1068283146428610605180938249 else 0x3494d00335053e1500541150870e149c5291aa8704348ccee3384cae32ac776347cd18342ccff334cc8612e84b612e44b812dc66919a84a6129c4a812bc65f12ac65b1c044ad197471711c447811d863a1c54ced337cca91070422183842018306fe33f8cd2321431c0c78319195c320)) else (if page < 5 then (if page < 4 then 0x2f38bee2fc0bde2f74bc02ee8bb92ee0a222890b402880b682c849e4278cb1e26f0ab326e8b432a58a941390a890f083c10efc93d24d093824e89dd2754998262892f24b087a239c8e623ac88621fc87b16805a6169c5ab16a0d023358c9e3224d01335456d15bc6c815c4561158c71a else 0x19d061e1608573159054414a8479110c4230fa83540c882d90af0295095422b070815004500bf3114c46311cc712e3cb8e2e40b9131c8b6c2db8c2f2dbcc303180c5a2d1cc1c2d28c1d3154c6d1de0ae92ae0c33282ca062fd8a0930acbf430889c82710bd62f54c162f5097625e4bcc) else (if page < 6 then 0x1158455114c450113844d11284471114444100c4020ffc3fd0fec3f80fdc3f50fc43f00fb02f70bd82f40bc82f00bbc2ed0b9c2e60b8c2e00b781e107801df07741dc07681d907601d307481d007381c92c484d0299c3991e9079a1e3878c1dec72c1c8871b1c447051ba06d21b306b7 else 0x1e3c7801df872f1cb80011b706db1b646d71a646981a5c6941a4c64719186451910642190463f189c623188061f17dc5f617c85f117b85ec154c552154454d1530548151c5131448510143850d1428504140c502140448e123448c122c48a12204871218483120847f11f845a1164457))) else (if page < 10 then (if page < 8 then 0x23c09b826cc8b622c88a420f883b20dc82320144e01d9c442187444111003e60f9c5e41bfc3bd0ef03bb1bb42bb0ae86be18646bc18606ba095025309486a41a886960dd01410b242c704fc2aa0aa428c02cc0b20a0427f090023f09ec10b040810003a0072019c065012404e3514d40 else (if page < 9 then 0x103026e2d38d420be07cb070c49501ac7c91414d472dd4198285c7cd28a47fb2ffca2828bc771304cc0030e87e42c9c7701dbc3ab059050b1f9c0281f74a5816a400f09c026d29644fd14b47a50ce0b410940b330864ad22fa8c5f3174bc73150a7e2a04a8031489a32f10c18296c9fb else 0x34e445f34e0d3434d4c671e246e01b8468c193c65017f851713ac46107c01f11a38d3200cc0d21dd0c6b2a78b131938ba8255c7c62a903231568550042453a11480ef0c942720c1059d1fb07e32954b250a50a4f107858128209a81b3cb602a7c316195486109f874f1d20307062c18c)) else (if page < 12 then (if page < 11 then 0x2840a0e2e58ad91250928254c819095c36d0d9c35f096068819f467a19f8267097c25e0980025006842710983ce046c0da1cb47651d986ea1c4c6e91bf07a01bac2da0b703720dc42c409e427a1e646a11a346b9350c5ff18bcd3e18c0d3f145855834f455734f047b13a847c13a4409 else 0xfd002e067857806701a00af417005a408101e816d15d45760cf033b045c33a139852f2b5cb6621ac859261cbb521c4abe30e4b842e189f127c085d2844aeb274839d23248dc04bc4d12030aa1238ca482b54b4d2a14b8526148692180a3228cca3728d0b502dccc0528d88d62730b87) else (if page < 13 then 0x60c6d8076c1761ea8083071c03517a818d017816507f4195090c16e064898802800680fe87eb2dc0475148852102682182c8010d2864a1a0ef87e225f818a0cb4a6e1e109bd2e040c4024c07c09c45651ab453014cc32e032c27313943310cb04b215985680cac18506401860490189 else 0x352c2021d4069f1f1c166064c77d1e888dd0570a3a1f387981e2033214f04aa12007ed05f0191058093f0fac15b05dc15907f0329081817a0c9c17b058417e081417905fc17d054446620e002911440ed2cd8209058c18f0558116))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 7 then (if page < 3 then (if page < 1 then 0x369447e1aa43d4369433836946a8113068d0df0da5369416812d4182333c55005f816036946aa0d4850612845be0d24da53694183056000129d835f064c16205e8185061037b061819e091c38108a037d0df83800c844e00dac382067475006f0aae20984f212787a9069422e208419f else (if page < 2 then 0x3694da53694da536943450b90da53694da53694da50600da53694da53694da53694da53694da51a8c17d0628da51f187d73694da53694da50624da53694da53694da53694da53694da50918da5369472d3694ab13694da51388da515284a036941a13694da50d3cbe236945f513c434b else 0x3694da53694da53694da505ecda53694da53694da51e94da51088da53694da53694da53694da53694da53694da53694da53694da53694da513a0da53694166369434d3694da512b8da53694da53694da53694da53694da53694da53694da53694da536941ad3694da50638da516f4181)) else (if page < 5 then (if page < 4 then 0x3694da51f24da53694da53694da5369418f1fd0da53694348079018b36941aa0568da536941ac3694da505a4da53694da5369415006344f30d4cda53694da53694da53694da536941a63694da53694da53694da536944f93694da536944ef07b4da53694da53694da517c4da53694da5 else 0x3694da50584da53694da53694da506acda53694da53694da52120da5369433e3694da53694da53694da53694da516d035c36941883694da53694da53694da53694da53694da53694da53694da536944e93694da5057cda53694da53694da536941753694da5369423a3694da53694da5) else (if page < 6 then 0xd286a53694da53694da53694da53694da53694da52704da53694da53694da53694da53694da53694da50dfcda53694da53694da53694da53694da53694da51a90da53694da53694da53694da53694da53694da53694da53694da53694da53694da505643733694da53694da53694da5 else 0x3694da53694da53694da53694da53694da53694da53694da53694da53694da50cf4da53694da5369419c3694da53694da53694da53694da53694da53694da53694da53694da53694da536946a63694da536947ce231cda53694da52124da53694da53694da53694da53694da53694da5))) else (if page < 10 then (if page < 8 then 0x3694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da5 else (if page < 9 then 0x3694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da5 else 0x3694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da5)) else (if page < 12 then (if page < 11 then 0x3694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da5 else 0x3694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da5) else (if page < 13 then 0x3694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da5 else 0x3694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da53694da5))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 7 then (if page < 3 then (if page < 1 then (0x1c80dc04e017ee03901b80cf901b80cc02fc80dc0660279984978810406202de204101880be080c405e0118203101780b65e12d9784a65e11f978447680b404a00dda03d0168097d016809401bb405a02b012da02b0128037d01680ac04b2b092eb01780ac017ac07602f015eb01680ac017ac07602d015eb01780b4057780b405600bec05e02d015e901c80a404bc80a404a009d2029013809690138094013c80a404e025938497380bc04e007ce037017809f7017809c00f9c05e029013de029013801f701780a404f4a0650168096940ca029012d280b4052025c20410108047081040420198202100c80470810404201d8202100e80470810404201f8202100f80460808403e0198202100f80763e111b603b00f806ed807c03600bec03e01b005db00f80740375c03e017003ee01f00c805e680b403a00db403a011006cd01680340176804401a00b920290088026480a4012007,0xab10a840a560a2909fc09e609b8098a095c092e0918090208ec08d608a8087a084d081f07f207c507af07810753072506f706c9069c066f0641061405e605b9058c05760548051a04ed04bf049204650436040703d803aa037c034e032002f202c402960268023a022401f601c8019b016d013f011200e400b70089005c002e0000) else (if page < 2 then (0x17c0b604f00fe102f813c03f840be05700fe102f815c09f840be05b00fe102f816c09ff40c205d00ef90308164033e40c205902bf10308144023c40a2049008f102881340234409a049008f1028813c023c40c2051027f1028813c093c40a204f026d3c2834f097d3c23f4f088dd028813401b3c09a04b005eb0278134097c40d2051024e902c812408f3c092047003e7027812408f41097d0425b4108fd042230204101e8086080fc072021fe04101f807ff810407e02f8203f017807e080fc06e01f8203f01b80bff810407e03b8203f01d807e080fc07602f9e8497e810407a01dfa04101e80b6080f405a01dfa04101e80ee080f407601d8203d01d80b7d80ec06601bec06602b00dfa03b015806fd01d80cc05739099ce424be408203900cf902080e40530407202900cf902080e406f0407203700cc101c80dc0530407e03901bf701b80cc02fb80cc04e017,0xa750a470a1909eb09bd098f09610933090508d708a9087b084d081f07f107c3079507670751073b0725070f06e106b306850657062905fb05cd05b705a1058b05750546051804ea04bc048e04600432040403d603a8039203640336030802da02ac027e0250022301f601c901b3019d016f0141011300e500b70089005b002d0000) else (0x5e42e3790a0de425fe40ea05901cf903a81a4073e40ee06901cf903b81d4073e40ee075034f903b819c06ffc0f207701bff03c81dc0affc0f2077033dd42d37509cdd426775093dd424bea07d03c81d6e2161b8853ee2149b88506e212fb88446e00f004001c40dc06c03400c2e00f003881b80d806802800c2e00f004001c40dc06c02800c2e00f004001c40dc06802800c2e00f004001c40d806802800c3881b40d2051e206f03481477819c09e02fde06b02780bf881bc09e02ffe07103780bff81c40de04fe206f03380bf881bc0ce04ffe071037819f881bc0d602fe206f035813ff81c40de06be206d02680b7e81c40da02de206d03580b7881b40d604dfa07103681aed2139b484ced2125e206902480a7c81c40d2029f20710348127881a40ce029e20690338127c81c40d2067b08506c212fb08447f817c09e01ffe05f02b807ef815c09e01ffe05f02b813ff817c0b601f,0xaaf0a990a830a6d0a3f0a1109e309b509870959092b08fd08cf08b908a3088d087708610832081c080607f007da07c407ae074a06e60682061e05ba058c055e0530050204d404a60478044a041c03ee03c0039203640336030802da02ac027e02680252023c020e01e001b2018401560128011200fc00e600b8008a005c002e0000))) else (if page < 5 then (if page < 4 then (0x70834419e0c9e1068833c19bc20dd0688337ac19e0cd065ed833c19a0cbe706b833c18fce0d7064831f9c19e0c9063eb833c1920c7ff05f82dc13ffe0bf05d827ffc17e0bb05bdf82ec16e09fff07d82fc177f60bf05d82cefc1760b304dde82ec16609bbf05e82ec167f20b90548267e41720b7054dc82dc152099ff07b82fc16fee0b7059829efc16e0b3053dd82dc166033e705b82a414fca0ad0528097941520a5012d682a414a025df05f827c11f7e09f04b823efc13e09b047df828413e08fdb05d827c1377609f04e826f5c16e09f04bdb827c132097d1058824411f620a1048823f4412208f044e8824411e08db1048823c11b9a0ad048823724152099044e482a4122089a904c8244113020710308106040f2071020c081f40e20418103e81e40830207f0388106fe141bf84befe11fbf8446fa141be84bfe81d40ba03dfa07503680f7e81d40da05dfa07b03a80f7e81ec0d603bfe07d03d80eff81f40f606b,0xb230af40ac50a960a670a380a0909da09ab097c094d091e08ef08c0089108620833080407d507a607770748071906ea06bb068c065d062e05ff05d005a105720543051404e504b604870458042903fa03cb039c036d033e030f02e002b102820253022401f501c601b0019a0184016e01580142011400e600b8008a005c002e0000) else (0xd1028e5812efc07f7a03dbb01ddc80e6dc06f5a02dab015d480a69c04f420219f00fce80766c037320199700bc880463c01f1a00d8b005c48026020fd07c8386020ff07c8386020ff07e8386020ff07e83e7fc1f60f705fc041fe0ef05fc041fe0f705fc041fe0fb05fc041fe0fd07dff83ec1b60bbff07d83ac177fe0fb075836ffc1fa0fb05dff83f41f60dbff07e83ec1d70107c83d41d3fe0f706b82dffc1ee0e706bff83e41ee0b7ff07c83dc1affe0f907b839e020fd07c83d7f41f20f503afe83b41d60adf907483241530107e83841bbfa0e106e8277841ba0cd04efe83841ba0cde106e836c13bfa0e106e836f841ba0db066c041f20e106cfc83841b2099e106c8324133f20e106c8327e41b20d7064fc83841b20d7e106c835c193c20d10648247841a20cd048f0834419a0c9,0x990097b09660951093c0927091208fd08e808d308be08a90894087f086a08550840082b0816080107ec07d707c2079207620732070206d306a306730643061305e405b505860557052804f904c9049a046b043c040d03de03ae037f0350032102f102c2029302640235020601d701a701780149011a00eb00bc008d005e002f0000)) else (if page < 6 then (0xac03980b3c01580700167002b00c002cac02a80b33815804e0166602b009802cc80560120059740ac01d00b2d81580360165702b005c02cfc05401f0051f00a803c00a3c01500700147002a00c0028a802a80a33815004e0146602a0098028c80540120051740a801d00a2d81500360145602a0058028fe04f01f803df809e03e007be013c07800f7802780e001ee004f018003d3c05500f67027809c01eba04f00e803d6c09e01b007ab813c02e00f56027805801ea804f00a003dfc09003f0043f012007c0087c02400f0010f004801c0021c00900300042400aa010ce0480138021980900260042e812003a0085b024006c010ae04800b80215809001600427812001e0086cc165b3019694149a5012404103fa07dfb03dfc81e7dc0efde06fed036f581afa40d3ce067e1030ef817f740bbb2059,0x9b0098e095f0930090e08df08b008810852082307f407c5079607670738071606e706b80689065a062b05fc05cd059e056f0540051104ef04c0049104620433040403d503a603770348031902ea02c80299026a023b020c01dd01ae017f01690153013d0127011100fc00e700d200bd00a80093007e00690054003f002a00150000) else (0x1fc0fc03f01f3f81f007e03c7e03e00f8078fc07801f00e1f00f003c01c3c00e6070fe07001f80c1f80e003e0183e01c00780307001cc0c1fc07e02afe01f00abf007802af801c00abc006002aff03380fc04efc06701f009df00ce03c013b380e604ef006701c009dc00ce030013b380aa04efe06601f8099e00cc0380133300aa04cce0660138099fc0c803f0123f019007c0247803200e0048e006401800919c0c802701233019004c0247f02e80fc03afc05d01f0075f00ba03c00ebc017407001d7002e80c003aba02a80eb3817404e01d7f02d80fc036fc05b01f006df00b603c00dad80e6036f005b01c006dc00b603000dad80aa036ce05b013806d980b602600db2016c04801b7f02b80fc02efc05701f005df00ae03c00bab80e602ef005701c005dc00ae03000bab80aa02ece057013805d980ae02600bb2015c0480175d02b807402eb605700d805dfc0ac03f00b3f015807c0167c02b00f002c,0xafd0ace0a9f0a700a410a1209f009c1099209630941091f08fd08db08b9089708680839080a07e807b9078a07680739070a06e806b9068a065b062c05fd05ce059f05700541051204e304b4049204630434040503d603b4038503560334030502d602a702780249021a01f801c9019a01780149011a00eb00bc008d005e002f0000)))) else (if page < 10 then (if page < 8 then (0xa104e8237641420999d04ce5823c1173608f045c782341178e08f043d3823c10f2e08f043c7822410f4a085e6033ea073f606b015fb035812f781ac057b40d602bce047013e9033809f4819c08fdc0d2067ea065012ed03280974819404bb40d2065f605b00ddf02d806fd817c0b77c0b604bf605d02ddd02d812ef81740b7dc0ae017be05700bd902b805fb81640af7c0b2057ea05594047e807401b7404201df404201d8403a00dba01d00dfa01d00dd901c8066c8064013c806401364042019e4042019b201900bf201900bf40332c05600b9601b005d601b005d600d005c7013801e3805c00f3805c00f3802400f6007e046efd6069d,0x7c0079e077c076707450723070106df06bd069b067906640650063c061b05fa05d905b80597057605550534051304f204d104b0048f046e044d042c040b03ea03c903a80387036603450324031002fd02dd02bc029c027c025b023b021a01f901d901b801980177015701450124010300e300c300a2008100610041003000180000) else (if page < 9 then (0x31102a00516980380188003e41ec0e806c02e3771ac67810201ecf051024411e084c005401a008403c01c00c0042bf82b805d4e03881b80bc04f024807c00f4409f048823c1096c05a02b00dba01c0e000fd07d03d01d80bca701c40c205e027811805e00eafe0e1050827f3c14409f0478213fc1be09ffd07083741b20b404270837c19fc20df04fc001c20de0668324141f80f507202d00e9b40d6ff06f833ffc1c20dfb404e0260109f80f807a8390169f00f507202d00e95fc0e7740ac01e80cc056025d2844016c05001b00c004001100769416c06a03300db841680a104f8212aa002800dc20b40508244109fe0ef072033c145f80f804081c4083c80d406603200880140069c01e007203601a00a00316a0afe01c00c7503981c80a2d280d6f008003c81a00aa038a204502181096004001840b60580280083660bb05bf203301680a8048023805f4a0b5b803c010007103701b00c202d008fd83ac157de0eb065fd83bc1d7f60ed075fb839c18fee0ef073f2831414bea0e5052f6839414bd60e7d7063825fdc1ae0c7db06bd2828f7414209d,0xcb60c910c6c0c220c0a0be80bac0b4a0b250ac10a850a560a3e09f40990095e0922090008b708950873082907ed07d807b607940765072906ed06d5068c061b05de05a2057d0541050504c90474041d03eb03bc03a6035c032d02d602b3025e024801d701b501930171014f012d010b00e900c700a50090006e004c003700220000) else (0x17e8ba77e8ba20ac0165f82e8da82b5da62bfe901e1dac1f0078e046ed07001837783800c1ac41ac05602a6b034d833809da7419c04ecbe0c802462305b00db1002d00697e015802cad45550480042bf0240021b10d36054afc555aa8086042001aaa022810800ad906940e9b20d283d2bf86941580a8ba05b02d01675fc19c04ee40640317c01800b10570243fc1e00c005f82c015c0a004f024011e084f007483901c20d906b82a2d3050018008001f00ec0600290104041fe0ac030010407a03b8083fc17407c03c00eae815802f015802e020ff07082a00f804101cc041fe0ac03e0180059800ae04001f40dc03e01d80c005e020007002ed3050018008001f00dc06002d0105a82bf830015803d00c5a82bf810404201fc00204001ea0e407083781a00b40500213841ba0cd05a027c12e084ff07d83dc1c80cb0514041fe0f50720384169c20be05e02dc16809f04d02301080198003fc1dc0e406f02f816e0a2b803c010007103701b00a0029c005b02b80fe03f8003841bc0d806802774a09c04c6701fc0c205ffc07d83a81ba0baba21a505602a31186cc08203f00ff002400e2051027fc83841700a004c82581112f070030010006102f014008203e0180080033fc0e006002040e3a507803940e15501a00a8050027412208c038813c05802800ff0837419a0c005a02a013c07102f00c005e0280074b815c0a803881b80ce04101f00dc05000e,0x1061104910170fff0fe70fcf0fb90f940f620f3d0f0b0ed90eb40e8f0e6a0e450e200dee0dc90da40d8c0d5a0d280d050ce20cb00c810c5c0c3a0bfe0b740b1e0aab0a540a0a09ce0977092d0896082307d707980783071206bc0673062905ac054804e404a8045e043b040c03d0039e035f032302cd023501f901c9012f008b0000))) else (if page < 12 then (if page < 11 then (0xfe06002fc16c0ae04f6002fc1740b6057027a020fe07e03e01e00c0fc07803b41d40e40565d02d81660ae0176702b813c090047f0030014209e0487302d815c0a70437203501980c805401a0088038018ba81c80d4066032008ab207203501980c80229981c80d4066032008b901680ac05401a00700317503901680ac0549981c80b405602a4940e405a02b01527207202d01580a97502a00d003801899815006801c00c4940a803400e00627205401a007003175011002800d33011002800d4107501e80dc06c03581280552f07501e80dc06c03581280557107301d80dc068033811804d2f04e017007802000e806801941045012805401a0070030017d041e007203876a3a081cba181cba11c0c1d40e40350193a01c5c1d406ae8470307303900cc064e80717073019bb583f80fdc58dda0e40325d22d3828813c02200f5d0051027804401eba45a9051008ae8169c144022b4c09c00e5a82bf8260031698130018ed60fc03e6ee36283580adac41b405a02a6ee36283680b5bb0d8ba70ce60c802465f06601334e197f4e19cc19804cd34673cbc62105b00db1182e8075978c47978c420ba01d672310df905a02b806802ebf60b401a62205a02b806802ec445f905a00d2fd1744150028,0xe6c0e230dda0d900d470d0b0ccf0c930c570be80b9e0b540b0a0ab50a780a3b09fe09c109840947090a08cd089d086d080907a5074106dd067906470622060a05be058c0540050e04e904b7046b042c03fa03c803a30371034c032702f502c30291027902470222020a01d801c0018e01690151011f010700c800a3006400320000) else (0x2d007803481980c80480144980cc036014009c044006a701b80bc050027811801d7e04001fc0f407603700fa9c06e028013c0940460075380dc05e028013c09400e9e01f007a03a01a00b00391e02f00f804001f00d003a3c03e010007c0340160074400a0030010004401c0088800c004001100700300111e02f00f804001f00b003afc08003f81d80dc05e01f5f810007f03d01b80bc03eb002000c205e02e01400416004001840bc058028008220050018008002200e00658010006102e01600a0020ba03d00f007503901900697804001e40e806802c00e3c01de0ed0720330159fe0fd077038417c0bbef07382e01600a90446802c01400910458223d81bc0d806b831812ddc0de068033c1940c6e806c03401920c60447d03b81d80eb06502aa000ff07d03d81dc0deff07d03d81dc0de05f4001fe0fa077037817df80c005e82e816809cfc06002f41680ac04e6802c01400910460223f81800bf05d02b813dfc0c005f82e816c0aefa06f03701b60ca04d4900c803401600a004bdc0de068033c18c08bec05e02c015a0aa04666027012008d04500326407201d00d8068033ce057024011e08a0437803a41cc0e406402a3b01b80d00668328119c80b405602a014a0a2f007683a81c80cc0564001f20f40740360171ec0ee074039c18c0a68003fc1ec0ee06f02fbd817c0b805b829812dd00b805802a414c088d805c02801320960447083781b80d80680282000e106e03601a00a08003841bc0dc06c0282000e106f03601a00a08003e41ec0f407402e2000fd07d03b01b80bc8003841bc0dc06c0342000e106f03701a00a0dc05e028013a09a0467d02f01760b2055026a000ff07d03d81bc0be,0x1366130f12b81261120a11b3115c110510ae105710000fa90f520efb0ea40e4d0df60d9f0d480cf10c9a0c510c080bbf0b760b2d0ae40a9b0a520a0809bf0975092c08e3089a0851080807bf0775072c06e3069a0650060705be0575052c04e304990450040603bd0374032b02e20298024e020401ba0170012600dc0093004a0000)) else (if page < 13 then (0x14e06701c80dc05e02a013c09a049011003a000ff07e83ec1f20e105c02800f0060d284001fe0f707702400f80780300042aa053c0dc05e01b80cc06002f00f803bb01c20cd06482d01600a20488230109698aa811003081400600290088038011c20be04f823c10e07e01d00d803c010dc04601f00c005e02600b00380100078003841bc0d005a028010804c02455409701b807c03b01800bc05200edc05002380f806002f010004400f698aa81100280124060020008803a3c05e02b80f806e02f010007c02355025c06e02580f806e030017803aaa05380dc05e02b813c03e01b00bd5408f01780b603e010007c03200eaa812e037019c07c03001780b401d0007f83f41ec0ee06f036018c096aa812e03700f806002f0070034013b80bc05002780f804e02000f801fb01880b405401c40a204f0144001c20de06803241680a00424001fe0fd07b03ac1bc0dc05e74238182d014a084035019805b7804001e40ec06802c010406f7e03f81d80e205e027810406f4803c81a00ae05002781240117007802000e206e02680b40230007e83b01b80bf05d82ce9c06e02f014009e046005c001fe0ee07202dc14409f8003fc1dc0e405d828813fea0b605a02cc14a075012f082f816809f04d0258109c20c905c02a414009904b5380ce050027812804e00ea003000fa03e01c00c0041ec0ee07383181620a9052c001f20e706c02dc1520788003e41ec0e806b82a4133fe0fd07b03b81c20cf05f5602380d804401800b802a5006801c00c00520260044400a003000880380180089c01e007203601a00a00317c04001f40e806c02e00f2f008003c81d80e806802c5e010007903b01a00b0038bc02000f207603a01a007140060020007c03801800825406a01d00b00560220055601b006002c8158090018ba01f00f0075039019006940060020007c03c0180082800c004000f007003001050018008001f00f0070030be02000fa07a03601700797c04001f40f407403600f2800c001f00f00700300104b807c03001780a804c00e9701b807c03001780a801d2e03700c005e02a013003a5806c01e00c005a02a0064b80dc03e01800bc04c00e,0x18a9181e17a0172216a2162515a5152814ac143b13c8135912e612751202118f111c10a910380fc50f560ef30e8f0e2b0dc50d610cfd0c990c350bde0b870b300ad90a830a2d09d70980092908d3087c082507cf077a072306cc0675061e05c70570051904c2046b041403bd0366030f02b80261020a01b3015c010500ae00570000) else (0x9784402000fd07b83c01c20de06c02d01440a104201d80e003e01c00dc068030013008803e0110075042000ff078038419e0bf05d82a014208f04201c008202f00f8047fc1e00c005f82b813c09004782100e36980abfe0f006002fc15c0a904f024011e084d2844015807102480c004001100755409701c40ce03e01800bc05a00ee821a507f83dc1dc0e103e01e3fc1e00c005f82b813c0900478210101f60dc06803341880ba05682334a11006402a00e2030014008002200ed284001fe0fb07703901c20cf06482dc143a507f83e81ee0e4070836419e0a10478213a083f00f9d041f0078d285001800b605402000fa03e0180082e8869416c0a802080e7a11c0c1c8071037819005f7c08003fc1f60f007203841bc0d0066832415c0ac050821010007101e00ba000f707083781a00c005c82d81680a104278030010007103701a007c03001780b404000ef004001c40dc06801f00f406002f016803bc01800b0054829810007103700f807a03701780b40400110077b82d815c0a7047e940e406a0330190058028f006002e813c08404001f40f407103000f806c02f01680a004001100778030010007d03a81c40dc03e01b00c005e02d014008001d69823c11002800f806e030010007c02200ed6255409704782200ff07b839019e0ac051023c10807103700f806e03001780b004001f008da60a0030010007d01f00dc060020ff07e03e81e00e406002ec16c0ae04f024011e08404001c407c02f0168080023e00c005b02b810007d03881b807c03701800bc05a0200076942800fc06002d810003e01800b40415501800ae04001f40dc03e01b80c005e02d010003ad3155022005001800b40400110075540d284041fe0c005702a413c08003e81b80c003e01d80c005e0200077e03e81e00ee06f034019e0c005d02b812008f04202000e206001f00d806602f01680a0040011f006002000fa07103700f806c03301800bc05a0200077e03e81f00f006002f01760b605702b013c09a04001c80e206e01f00c005e02000778030016c0ae04001f40e407103700f806002f016808001dd0834a0fc06002b815809004202000e203e010004001dd08e061a504201c40de02f016ff83d41c80cf05d82e016e0b405802a414409d047821e9c07203701780b4054028013c04401b00b803800dfe0fb06f02dc1580a905001f00f00600164801b80a003e01800bc05a02000880380170107f83e01e00ee070037818e0c005f02db3812008003f81c40c204f01f00bc040011aa811f04801b80a003e01800bc0400110076701b80a004f025011807c03001780a801d40088030010005002080f8060019008803b0012005001f00f0070030010004401c00c,0x1ed01d8f1cb61c391c211ba41b331ac01a5a19dd197a18fc187117e617c1179c171e16d21679158614fb146413da130f12d3127c119710d9104c0f230eb00db10cf30c750bce0b5b0a730940088f078306c5061105ab04fa045503cb034102b6022c019f0115008a0000)))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<884 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<3403 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank) i else 0x8000000100012081000241000000001000060000001000410000000000004191004480024000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<3404 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<3404 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<3404 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<3404 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<3404 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<3404 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<3404 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<3404 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<3404 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<3404 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<3404 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<3404 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<3404 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 52, refAt (832+i.val)<3404 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<884) : refAt i<3404 ∧ rawSeed i=rootMask (refAt i) := by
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

theorem seedOk (f : Nat → Bool) (h : ∀ j<3404, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<884) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<3404, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<884
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x205006ac069c01ab05d1006ac10a401ab03f1006ac0fcc0b3d0071827a801c6053e0071814e801c6039200718210801c6094a00718268801c60542007181f4801c60a8600718128801c6049e0071814d801c6038e00718201801c6076600718216801c6095a0071813d801c600e200d5829780356003200d5827b8035609b200d58112803560afa00d5813980356049600d5830a80356018a00d580aa80356032200d581738035605da00d5828280356063200d5818480356061e00d58094803560a1e00d580ce803560a3200d581c08035608f200d581c1803560ca200d5814680356030a00d5802880356025e00d582bc803560c1e00d58301803560aa200d580a580356050600d5806a80d1e04b20347813e80d1e04fe034782d38146a05cf04f50173c0a7c05cf029d0173c072405cf04210173c129405cf04d10173c0a8405cf02870173c0a6c05cf01c70173c0adc05cf02f70173c0bc405cf013d035040ade07d202b782a180ade09ea02b7821080ade085a02b7827180ade0a1602b7828a80ade0d3a02b7809e80ade0d2a02b7827580ade070604788125c029c049700a301784089609ea0225814f8089608060225814e8089607660225814d8089604a2022580e4808960842022582528089609a2022581508089607d2022582a18089600e2022582978089609ee0225826c80896095a0225800c8089605460225812780896048a022580e380896085a0225813d8089603d2022580f08089603ba022580738089605da0225828280896063202258187808960d4e0225809480896014e0225828780896018a022580aa808960a32022581c08089608f2022581c180896033a0225832880896051a02258097808960af2022580a78089602960225808b8089604fe0225806f8089606160225828d80896034e0225833b808960ba20225812c8089609aa022580298180a033b011100cec04d4029d00e782a18039e09ea00e782108039e085a00e782718039e0a1600e7828a8039e0d3600e7809e8039e05ee00e782758039e0d2a00e781c1811e200e304f50038c0a7400e3029f0038c071c00e304210038c10b400e305070038c12b400e3027b0038c13ec00e304fd0038c140c00e305090038c04a400e300a70038c143c00e305190038c0e0400e304e90038c11e400e3013d0038c0e0c00e304690038c1b2c00e300550038c005c00e301e90038c144400e3004b0038c181c00e3006d0038c054c00e306030038c053c00e3014b0038c096400e301170038c09fc00e305bd0038c069c09cd0055827a8015608420055814f80156018e005580aa80156029e00558303801560c02005581ed80156009e0650800cc0a7c00330403000cc0a74003303b3000cc14bc00330533000cc006c0033001d023e4005e0842001782168005e0a0e001782568005e09f60017827e8005e0a06001780538005e0a1e001782728005e0c220017828c8005e0116001781c08005e0d960017823c8005e08d203828001c13d4000704210001c10b4000704e30001c142c000705150001c0a7c000704030001c0a74000704ad0001c09ec0007025b0001c131c000705750001c1314000704510001c09a4000705730001c1b5c0007029b0001c11dc000706df0001c1b8c000703750001c0c54000702b70001c121c000703650001c0b9c000705470001c01c4000705a50001c10e4000704db0001c00bc000704690001c147c000703830001c14dc000702250001c092c000701e50001c15f4000703390001c1b44000703470001c132400070003000bc0674002f0379000bc08dc002f0239000bc10bc002f053f000bc114c002f0521000bc0154002f01f5000bc005c003300e7000cc006406a3006701a8c17bc06a3060901a8c097c06a3026b01a8c197406a304c302cf4039e09ea00e7814f8039e080600e7814e8039e076600e782108039e085a00e781ba8039e0a8e00e782348039e070600e7823c8039e070200e7828c8039e0a1e00e782818039e09f600e782978039e09ee00e7826c8039e0cd200e782f58039e04fe00e7807380d4604b2035181a880dde043606d480cec0b9c033b034700cec000c033b04f500cec121c033b04c900cec0ce4033b029f00cec100c033b029d00cec0ecc033b042100cec10b4033b037500cec151c033b046900cec0e0c033b047900cec0e04033b051900cec143c033b050300cec13ec033b052f00cec00bc033b04e300cec142c033b051500cec0d94033b04db00cec147c033b053700cec1694033b04ad00cec01c4033b029b00cec09a4033b029900cec067406ef037701ffc0ffc080300670200c0304080306370200c09d4080300410200c0234080306090200c14a4080300550200c0ff40803053f0200c11ec0803040b02d440ffe09ea03ff814f80ffe080603ff814e80ffe076603ff821080ffe085a03ff81ba80ffe0a8e03ff823480ffe070603ff823c80ffe070203ff828c80ffe0a1e03ff828180ffe09f603ff829780ffe09ee03ff826c80ffe04d203ff833480ffe0bd603ff813f80ffe01ce03ff812c80ffe06a203ff836a80ffe080203ff824a80ffe0b8203ff820b80ffe083a05b08112c13d4044b06e30112c121c044b029f0112c0a74044b06df0112c0b9c044b002f0112c1084044b042d0112c138c044b050b0112c1454044b03650112c136c044b051f0112c14dc044b05750112c100c044b04390112c1694044b04ad0112c0c54044b02b70112c01c4044b03750112c151c044b06d70112c11dc044b029b0112c131c044b04c50112c15cc044b02690112c1144044b027b0112c096c044b05c70112c0754044b06cf0112c0ca4044b057d0112c00cc044b00870112c1b94044b06370112c182c044b03790112c09e4044b022501ffc019c0dcd0225812d808960c12022583008089604de022581f0808960a7e0225811280ffe0b9203ff82d880ffe07f203ff80fc80ffe04b203ff81ff816ba0dcf02930373c13d40dcf029f0373c100c0dcf029d0373c0ecc0dcf04210373c10b40dcd) (ReplayFast.packedGroup 4 0x24f0073c091c01cf02490073c091401cf042d0073c09ec01cf01e90073c078401cf01dd0073c039c044b02ed0112c1414044b03190112c0c3c044b00310112c04a4044b06a70112c143c044b01550112c1464044b019d0112c0e04044b04790112c0e0c044b06510112c14f4044b028d0112c04bc044b06350112c15e4044b014f0112c052c044b03f30112c045c044b00df0112c10a4044b030b0112c146c044b03f90112c07cc044b05a70112c085408a500d5827a80356084200d58216803560a0e00d5814f80356095a00d5813d8035609f600d5827e803560a0600d5828480356025200d58053803560a1e00d5828c80356070200d582748035608f200d5809e80356070600d582348035600aa00d5836580356002e00d583088035603d200d5828880356009600d583038035602a600d580c780356029e00d580ce8035602ee00d5832880356030a060c8038c094400e3024f0038c0a1c00e302470038c092400e3029b0038c13d400e3029d0038c0a7c00e301c70038c072400e304030038c000c00e304750038c108400e3042d0038c138c00e3050b0038c145400e304ad0038c09ec00e3025b0038c01c401ab035f006ac12dc01ab0369006ac1b3401ab037b006ac0c6c01ab013d006ac00c401ab04db006ac11a401ab051f006ac0e0c01ab0537006ac11e401ab0381006ac146401ab050f006ac140c01ab04fb006ac006401ab06bf006ac0a2c01ab0117006ac044401ab051d006ac14ec01ab))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x29d0073c071c01cf029b0073c094401cf01c90073c108401cf04a50073c134401cf02a10073c0fa401cf05430073c035401cf00190073c06b401cf01b50073c0a8c01cf) (ReplayFast.packedGroup 0 0x73c12b401cf04f50073c096c01cf029f0073c100c01cf00030073c11d401cf))))
def a0 : List (Nat × Nat) := [(1,0xff078030017e0ae04f024011e084), (11,0x174434a14007c030016c0ac04001f407c030), (12,0x5d00d28278082021), (42,0xe847030a083c010808003881b80d803e01800bc05a00e), (56,0x4041fe0f0070830017e0b005702a414009e04782100e2030), (106,0x3a117441fe0f807803381800bf05702b010808003e81c406000e), (115,0x8083fc1e00e106002fc1760b105702a413c08f04201f40e2030), (206,0x17007802000f2071036019c09e030), (293,0xba05601f408203d), (347,0x3c019c0c004202000fa07101f00d806603001780b404000e), (371,0x2aa04041fe0f007083381800ba05702a413c08403e81c407c03601800bc04000e)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2e7821e80b9e086a02e7822381362056f027f015bc0384056f00df03374003e095a000f827a8003e053a000f814f8003e038e000f80288003e0806000f80018003e08ea000f81d98003e085a000f82108003e04f6000f812d8003e0536000f800780ade004202b7803a80ade002602b7818980ade058602b7817680ade0a1202b7818d80ade061e02b7807e80ade09f602b7812680ade01c602b7829780ade063202b7807380ade0c2a02b7830e80ade014a02b78048811f201cf010f0073c030c01cf05e10073c178c01cf05f10073c03c401cf03a9023e4004e095a0013827a8004e00420013814d8004e053a0013814f8004e038e001382108004e085a001382838004e0806001381d98004e04f6001380738004e05820013817d8004e09c20013827e8004e06060013817b8004e01fa001382818004e0a5e001381268004e027a001380718004e09ee001381808004e09b2001381238004e09ca001380f48004e05e2001381248004e021e001380618004e01ba001382f08004e0be2001382f48004e08ca001380788004e01de00138009818b2049304ad0124c18540493061d0124c028404930091023e4091e095a024780458091e0c3a024780638091e01ba02478332817d201cf029b0073c13d401cf029d0073c0a7c01cf01c70073c072401cf04210073c10b401cf04e30073c142c01cf05150073c12b401cf027b0073c00c401cf02250073c078401cf00e70123c07a4048f02450123c038c048f03370123c12fc048f004b0123c1854048f00c70303409160d7e024580f080916028a0245827a809160842024582168091609c602458285809160a2a024582568091606b602458275809160666024582a18091608f20245804f8091607060245802a81852044b013d0112c0d6c044b04eb0112c150c044b04790112c1b14070500e7814d8039e09ea00e782108039e085a00e782718039e0a1600e7828a8039e095a00e7835f8039e01ce022580f08089601c6022580a28089606da022581938089606e2022581b1808960a86022581268089609b6022581b7808960a3e022580458089609e20225802a8187203c304f500f0c0a7403c301ad00f0c185403c300c700f0c055403c3060700f0c017c029501ad827a806b6053a01ad802d806b600c601ad8303806b602a6014a8073c0a6c01cf06bf0073c13d401cf04210073c10b401cf04e30073c142c01cf05150073c0a7c01cf04ad0073c0d6c01cf04eb0073c0d7c01cf03230073c150c01cf04790073c093401cf03830073c0d7401cf01110073c022c01cf06510073c187401cf0127002a401d6095a0075827a801d600420075814e801d6053e007580e3801d600a200758201801d6076600758216801d608420075813d801d600ea00e781898039e058600e781768039e0a1200e781878039e014e00e7827d8039e01c600e7807e8039e0c2a00e782978039e021e00e780618039e0bc200e782f18039e0bd200e781cd8039e01e6047c803ac12b400eb04f5003ac008400eb029d003ac0a7c00eb01c7003ac014400eb03b3003ac09ec00eb00750073c09cc01cf01e90073c092c01cf06150073c043c01cf00c30073c031c01cf00dd0073c035401cf02ff0073c0be401cf02c10073c0bec01cf02f70073c04f401cf00e30073c03f401cf06010073c17d401cf05e30073c17c401cf05e90073c119401cf038d0073c0f0c0d2100d5827a80356053e00d5814e80356039200d5813680356084200d582168035609c600d58285803560a2a00d5801880356056e00d581508035609a600d581f3803560d6600d582a180356027a00d583628035609d600d581c1811e200eb04ad003ac13d400eb0021003ac0a7400eb029f003ac071c00eb0051003ac072400eb0421003ac10b400eb0507003ac100c00eb03b3003ac01c400eb02c1003ac0bec00eb04fd003ac0bdc00eb02ef003ac14bc00eb013d003ac038c00eb00fd003ac1ab400eb04f7003ac031c00eb00dd003ac136400eb066502fa401c609ea00718210801c6085a00718271801c60a160071828a801c6053e0071814e801c6006200718038801d6027a007581ad801d609d6007582a1801d608f20075836280e0a00e306a90038c0cac0d310021821080086085a002182838008609fe0021814f8008608060021814e8008607660021800c8008609f600218281800860a1e0021828c8008607020021823c8008609de0021801280086004200718014801c60a6a047c8028c01cc00a3007501764003e04a2000f81278003e050e000f81238003e0492000f814d8003e09ea000f814e8003e053e000f80e38003e0392000f82018003e0006000f823a8003e0842000f82168003e09c6000f82858003e0a2a000f81d98003e095a000f813d8003e04b6000f80388003e00a2000f81af8003e096e000f81b48003e05a6000f83668003e06f6000f818d8003e027a000f80188003e09b6000f82348003e0a3e000f81c18003e0a6e000f823c8003e0702000f828c8003e0a1e000f82818003e09f6000f82978003e0032000f827b8003e0d7e000f826c8003e022e000f80888003e0a3a000f829d8003e0816000f831a8003e0a7e000f81f98003e03e6000f80278003e09ae000f82928003e0c0e000f80828003e001e00d58034817a200a300030028c06b400a301b50028c13d400a3029f0028c0a7400a301c90028c108400a304a50028c134400a302a10028c0fa400a305430028c094400a3024f0028c0a6c00a301c70028c100c00a304750028c0ecc00a3042d0028c12b400a3027b0028c096c00a300d50028c14bc00a300190028c13dc00a304d90028c039c00a3057d0028c092c00a302730028c185400a302e70028c055400a301910028c0bb400a305050028c0c6400a303090028c0c3c00a301290028c143c00a3019d0028c146400a303810028c11e400a303830028c194400a3028d0028c014403c3012f00f0c061403c3057900f0c052c03c3060f00f0c154403c300df00f0c0a0c03c3027d00f0c169c0a35) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x32b827a80cae0842032b821680cae09c6032b828580cae0a2a032b814f80cae053a032b801880cae044a032b835f80cae03c2032b806780cae04fe032b815b80cae0caa03428173c113c05cf04f50173c0a7405cf029f0173c071c05cf01c90173c108405cf042d0173c138c05cf050b0173c145405cf05070173c0ecc05cf04fb0173c13f405cf05030173c142405cf00310173c143c05cf02250173c146405cf03810173c13a405cf04790173c0e0c05cf04690173c0adc05cf003b0173c054c05cf014b0173c04ac05cf01290173c146c05cf06cd0173c086c05cf020302c3400ee04f6003b8303800ee0c02003b8026800ee0096003b8027800ee0a22003b80f4800ee09ca003b801d80b9e0072) (ReplayFast.packedGroup 2 0x347827a80d1e08420347821680d1e053a0347814f80d1e038e0347827080d1e0a060347817f80d1e04da0347825680d1e04f6034781a380d460c2a0351835680d460496035180f481392068f04f501a3c0a74068f00c701a3c0554068f060101a3c052c068f014901a3c0f6c068f03d301a3c048c0d6d))))
def a1 : List (Nat × Nat) := [(7,0x8083fc1e00c005f82b81520a004f023c108071), (9,0x4041fe0f007003381800bf054827810807c03880c005e00e), (16,0x1a50700278082021), (29,0x188c25c0ff05f81b80c803001780b404400e), (40,0xae05601c4082031), (56,0x3c01c80ce06002d815c08003e81c407c03001780b404000e), (58,0x1fe0f007003381800bf05702a413c08404001f40e200e), (106,0x3c019c0c0054821010007d03880f806c03001780b404000e), (115,0x169828208003c81840bc05001f008003e00e), (214,0x3c0100071037014007c03d01800bc05a00e), (240,0x780300100071037014007c03001780b404000e), (274,0x1a6c1c80ce03881bc0c802f), (290,0x3c019c0c005d0210100071037013807c03001780b404000e), (291,0xaa80c004001e40dc05e028013c07c03701800bc04000e), (292,0x5a60a0030010007901f00ec060020), (347,0x10007083781680a004201c40a204f), (371,0x2e884001fe0f0070833817e0ae054828012208404001c406000e), (405,0x10007803901c20de067030014008404001c407c03001780b404000e), (419,0x2d303fc1e00c005f82a410007d03881b80a003001780b004000e)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x42d0108c138c0423050b0108c032c042301c70108c0144042304770108c1454042301c90108c00c4042302250108c004c0423019f0108c01d4042303490108c0c5c042302050108c06c4042301af0108c06d4042302e70108c13dc042304d90108c15f4042301e50108c076c042306db0108c13d4042304210108c0adc0423042d0108c138c0423050b0108c096c042300db0108c054c0423031f0108c0d04042305170108c0c84042301130108c0e040423021100a640c7e02a6031f806d80c7e09ea031f821080c7e056e031f806580c7e085a031f827180c7e0a16031f814e80c7e0256031f818f80da6029a036981c080da60226051c80edc13d403b7029f00edc0a7403b7003100edc113c03b701c700edc072403b700cb00edc150c03b7042100edc194403b7053d00edc0a3403b7022b00edc168c03b705c700edc174c03b7027500edc076c06d3060b01b4c113406d3027901b4c087c0b15021183708084608420211815b808460196021182a180846053e0211814e80846095a0211803180846024e02118305808460ca20211804480846019202118294808460bf60211810880da601fe036982c880da6042e0522818fc13dc063f04d9018fc1b84063f03b3018fc096c063f000b018fc0c7c06d3067f01b4c03fc06d30105023540d260a2a0349837080d2609b60349827b80d2609b2034980cf80d2608760349821b80d260d9a0349823480d2607060349823c80d2607020349813180d2604060349810280d260a2e034981a480da606b60369833f80da601b20369806d80da60be2036982f480da60c0e0369830080da60722036981c4810f206b700ff01adc041406b7052101adc10140a49026382c38098e0b1e026381088098e0412026382268098e04320452803ac13d400eb0421003ac10b400eb04e3003ac142c00eb0515003ac0a7c00eb0403003ac11d400eb029d003ac072400eb0031003ac089400eb043b003ac113c00eb00cb003ac150c00eb03b3003ac09ec00eb025b003ac0d5400eb04cb003ac13a400eb04eb003ac0d7400eb035f003ac136400eb0519003ac11e400eb02e7003ac0c5c00eb050f003ac0e0c00eb034d003ac09fc00eb01b5003ac06bc00eb01b1003ac081400eb0503003ac04ac00eb0343003ac13ec00eb052f003ac01d404c703230131c002c04c700c70131c1b6c04c706070131c013c0ca10075827a801d6084200758216801d609c600758285801d60a2a00758275801d608f2007581c1801d606ba0075814f801d6053a007580e4801d6006200758112801d6089e00758143801d60196007582a1801d604f6007580ea801d603d2007580ec801d606660075833e801d60096007582e3801d60c0e007582e9801d602a60075829e801d60226014c8005c12b40017025b0005c002c00eb0279003ac016c00eb00a5003ac181c00eb047d003ac14b400eb0069003ac003400eb021f003ac17bc00eb026302c24002e095a000b812d8002e0c16000b813a8002e0112000b823e8002e0a52000b81328002e001600758108801d60b2e007582c8801d607de00758141801d6042e0075826b801d60a460075801c801d60022007582a581802002704f50009c0a7c0027029d0009c00c40027019f0009c11dc002704210009c10ec0027044f0009c032c002705430009c100c002703b30009c10b4002705070009c13fc002705310009c09ec002700190009c02fc002704af0009c13ec002704d90009c140c0027050f0009c00ec002705190009c01b4002701530009c0e04002704e90009c11e4002702b70009c0e0c002704690009c1b34002702e70009c0c5c0027051b0009c08140027012b0009c139c0027014d0009c044c0027000703284003e095a000f827a8003e053a000f814f8003e038e000f80288003e0806000f80018003e08ea000f81d98003e085a000f82108003e04f6000f812d8003e0536000f80078004e04d20013821d8004e00ea0013800980d6e0626035b816180d6e05da035b828280d6e0a12035b818780d6e0636035b807e80d6e09f6035b807180d6e049a035b829780d6e0632035b807380bfa019703e90065c0f9c019702a102694001e009e000780688001e0c06000783428001e000e00cb8065810f2062f0587018bc11740b1d02e7810d80b9e0406058680d2c113c034b04ad00d2c13d4034b029d00d2c0a7c034b01c700d2c0144034b040300d2c0ecc034b042d00d2c1084034b02e700d2c14bc034b053300d2c0064034b01a5018bc0bb4062f031701adc141406b7030f01adc150c06b7050f01adc0adc06b7051901adc0e0406b7047901adc0e0c06b7012f01adc0bfc06b7015501adc052c06b7014901adc04ac06b7012701adc146c06b7065101adc115c06b70113027340bfe095a02ff813d80bfe0c2a02ff825980bfe013e02ff827280bfe03d20308809ac12b4026b0129009ac029c026b014b009ac05540c29012f8210804be053e012f8097804d6026a065080d2c113c034b028700d2c13d4034b029d00d2c0a7c034b01c700d2c0724034b026d00d2c0ecc034b042d00d2c1084034b04ad00d2c09ec034b032b00d2c0bfc034b04e100d2c0bdc034b050300d2c04f4034b02b700d2c143c034b051900d2c0e04034b047900d2c0e0c034b046900d2c0d1c034b06cd00d2c0d44034b061500d2c069406b7027901adc139406b701d501adc07a406b702f101adc092406b700a101adc1a3c06b7052d01adc087c06b7058701adc162c06b7065301adc080c0b450351827a80d46053a0351806380d4602aa0351830380d460c02035180a580d460292035181ed80d4607a6035181ef81ada034b02ff00d2c11e4034b038300d2c11a4034b054500d2c0bdc034b06e100d2c12b4034b061500d2c1874034b027500d2c022c034b008900d2c13cc034b047d00d2c14a4034b03a700d2c0844034b01a501a8c165c06a3058f01a8c164406a3025f01a8c080c06a3020501a8c085c06a305ef01a8c0bd406a302f301a8c148c06a300d901a8c03fc0cfd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x22500eac004c03ab01a100eac067c03ab007500eac0d2403ab031700eac081403ab01b100eac06d403ab02e700eac13dc03ab04d900eac1b8403ab02b700eac0a1c03ab046900eac1b2c03ab021100eac0754064301d90190c19f4064301db0190c1b6c064300db0190c054c0643031f0190c0a2c0643014d0190c04ac064303410190c145c064300c90190c0e04064305fb0190c03fc064301050190c148c06430405027640c7e03b2031f82cc80c7e0b1a031f80e880c7e044e031f81518134a042304ad0108c096c042300030108c13d40423029f0108c100c042304750108c10840423043b0108c003c042301a50108c0684042304690108c1b2c0423044f0108c09ec0423029d0108c0ecc0423) (ReplayFast.packedGroup 2 0xeac000c03ab04f500eac108403ab043b00eac003c03ab044f00eac096c03ab027b00eac12b403ab029d00eac0ecc03ab042d00eac138c03ab050b00eac0a7c03ab040300eac11d403ab00cb00eac071c03ab005100eac069403ab047700eac145403ab01c900eac00c403ab))))
def a2 : List (Nat × Nat) := [(3,0x2aa04b019c06e03601ac0a004f026812407c03c01800bc05a00e), (5,0xd625a62aa05002000fd07c83841bc0c0050023c11808804201b80a804d01f00dc06002f016809404001f), (7,0x4041fe0f006002fc15c0a904f023c108071), (9,0x2000ff078038419c0bf04f024410808103881b808203001780b404200e), (58,0x4001fe0f0070830017e0a9048823c10807c03c01c409c03001780b404001f), (101,0x34a073), (151,0x3a11c0c34a08403881bc09e02d), (154,0x3c018008003e81c40dc05001f00c005a020), (210,0x8003fc1e00e1067030017e0ae054828013c09104202000e200e), (234,0x38196982800ff07803841800bf05702a413c08f04201c405e02d), (237,0x38185002000ff07e83e81f20f007083301800b0054822010806601f00c005a020), (305,0x8003e41c20de06802d0140084), (371,0x4001fa0e106f0334140091), (383,0x31196982800ff06002fc15c08001800b805a020), (395,0x8003f41c20de06802d0140084), (399,0x6942000fd07c83d81d00bf05b82c0152088), (420,0x19ccb4c10007e03841bc0ce05a024410808103901c40dc04f02080f806002f011008003e00e), (424,0x14107802000e4071037014007c03001780b005000e), (429,0x6ee362817c09e01f)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6f0009c09ec0027024f0009c0de4002706a10009c1a94002703390009c07a40651000f827a8003e053a000f814f8003e038e000f80e48003e0806000f80018003e08ea000f82108003e085a000f82838003e0766000f82568003e04f6000f812d8003e00a2000f80078004e00420013800980346058200d1817d8034605da00d1827e8034605ee00d1807e80346034600d18071803460a5e00d1809e8034609ee00d1826c8034601a2010d8303804360c02010d832c80436087a010d81c880436072a010d82f88043601b205f48068c12b401a3010d0068c01a401a3048b0068c178c01a305f10068c0ea408f9001382568004e09ea001380108004e053e001382018004e053a001381d98004e085a001382108004e04f60013800980346062600d18161803460a0a00d1828480346061e00d180d18034601c600d1807e8034609f600d182978034605fe00d1808780346018600d182f0803460bc600d182f8803460bd200d181cd803460752047c8009c13d40027029f0009c0a74002700310009c12b4002700210009c10840027042d0009c138c0027050b0009c1454002704030009c0ecc0027027b0009c0894002700130068c034403b701a300edc11dc03b7036300edc13bc03b704db00edc11e403b7035b00edc147c03b7038100edc13c403b7051900edc143c03b7050300edc13ec03b7052f00edc13dc03b704d900edc075403b7006900edc036c03b705f100edc17a403b7066300edc149403b7040500edc148403b7001100edc198408f901d58065807560a8601d5821080756053e01d58303807560db601d5802781942034b04f700d2c1364034b035b00d2c01a4034b00db00d2c17c4034b05e900d2c198c034b000d00d2c1494034b052900d2c08b40c6100d1827a80346019600d182a180346084200d182168034609c600d18285803460a2a00d1814f80346080600d1814e80346076600d182568034604f600d180f0803460d7e00d180a28034601c600d181b18034609de00d1826d8034608f200d1828f80346070200d18278803460a3200d1802a803460a1e00d1830a803460a0600d1804f8034609f600d1819b803460a5e00d180f480346096603268009c13d4002700cb0009c150c002704210009c10b4002704e30009c142c002705150009c0a7c002704030009c0a74002703b30009c12b40027027b0009c13a4002704eb0009c0d5c002705190009c11e4002701a30009c143c002703830009c0784002706bf0009c0914002705030009c0514002701e90009c13ec002700550009c0c8c0027052f02594003e001e001382568004e09ea0013814e8004e053e001380e38004e00a2001380658004e0806001380018004e08ea001382108004e085a001382838004e07660013813d8004e04b6001382278004e0876001380d28004e08ee001380d08004e033e001380098034605f200d181768034609c200d1827e8034605ee00d1818080346060600d18281803460a5e00d1800c80346027a00d1815b8034604c600d18173803460a1e00d1827b80346040a00d1817a803460a3200d1826c8034605e600d181c08034600ea00d1833f8034601b200d1806d803460be200d18303803460c0200d181c8803460cb2043c8009c12b40027025b0009c000c002704f50009c0a7c002704030009c11d4002704210009c10ec0027000f0009c06940027019f0009c0684002704770009c113c0027029d0009c071c002700510009c0724002700cb0009c150c002703b30009c10b40027027b0009c00c4002700130068c0c4401a305050068c142401a3030f0068c0c6c01a303190068c143c01a304fb0068c0adc01a302e70068c0c5c01a305190068c146c01a300190068c06d401a301b10068c081401a303810068c04ac01a3030b0068c11e401a303830068c04bc01a300750068c19fc01a301590068c053401a3028b0068c044c01a3053d0068c08ac01a3031f0068c15f401a300dd0068c079403b50075807f801d6020a00758291801d6080a04ec8009c13d40027029f0009c0a74002700310009c12b40027025b0009c000c002704030009c11d4002704210009c10ec0027000f0009c06940027019f0009c0684002704770009c113c002701c70009c0144002701c90009c032c002705430009c10b4002704e30009c142c002705150009c0ecc0027027b0009c089400270013003ac01d401a302b70068c034403ab00c700eac055403ab003b00eac181c03ab060100eac140c03ab004d00eac013c03ab005f00eac13ec03ab014d00eac14bc03ab03db00eac1b8403ab065100eac10d403ab04db00eac0e0c03ab035b032c4034609ea00d1821080346000600d1821d80346001e00d1822780346095a00d1814e80346053e00d180e38034600a200d1812d80346080600d1823a80346034a00d1823b80346034200d180cf80346085a00d18271803460a1600d1828a80346039200d1801880346044a00d180098034600ea00d1815b80346019600d182a180346076600d1813d8034603aa00d182978034609f600d18281803460a1e00d1801d803460a3200d180a980346070200d1823c80346070600d18234803460d9600d183668034604c600d1817380346036a00d180d880346040a00d1828d8034609ce00d1809580346029a00d18089803460ca200d180ed80346051a00d180278034601a20211814b8153a03ab000300eac12b403ab04f500eac0a7403ab029f00eac071c03ab005100eac003c03ab025b00eac100c03ab047500eac108403ab043b00eac069403ab047700eac068403ab019f00eac10b403ab04e300eac142c03ab051500eac072403ab003100eac089403ab001300eac01d403ab044f00eac032c03ab03b300eac09ec03ab04f700eac1b8403ab04d900eac136c03ab034900eac0b9c03ab031700eac081403ab01d50108c0e0c042304790108c0d6c042303810108c145c0423051d0108c19fc042300d90108c036c042305f10108c17a4042306070108c1804042303910108c0e240879) (ReplayFast.packedGroup 3 0x50f00a0c140c028304fb00a0c14bc0283001900a0c13dc028304d900a0c04fc0283010d00a0c01a4028300db00a0c17c4028305e900a0c198c0283052500a0c10140283052100a0c004402830661023e404fe027e014180a08076e0a7e01db8205814ea021b06070086c197c021b004f0086c14ec021b040b029f4034600d200d18063803460be200d182f4803460c2a00d1830e80346074e00d181cc811f2002702870009c13d40027029f0009c100c0027029d0009c0ecc002704210009c10b4002700cb0009c151c002704690009c0e0c002704790009c0e04002705190009c143c002705030009c13ec0027052f0009c13dc002704d90009c12b4002700190009c0c54002701c70009c0bf40027))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x30007c11d4001f04210007c10b4001f04e30007c142c001f05150007c0a74001f03b30007c12b4001f027b0007c096c001f01c90007c071c001f000f0037c0c5400df03590037c0b3c00df03650037c151c00df02fd0037c136c00df04690037c00c400df006f00a0c147c0283038300a0c14dc0283047900a0c0d6c0283038100a0c14640283) (ReplayFast.packedGroup 0 0x1f04f50007c032c001f029f0007c100c001f))))
def a3 : List (Nat × Nat) := [(7,0xff078030017e0ae054827811e084), (9,0x10107f83c01c20c005f82b815209e04001c00dc00e), (58,0x6b102f815009e01f), (104,0xb4c12f06002000bc03e018008003e00e), (134,0xe807172aa04b80dc03e01800bc05a00e), (159,0x74038b81bc09e02f), (210,0x3771b14b4c12f08003fc1f20e805481b809e03e01b808003e00e), (234,0x381955034a12e04201c40dc03e01800bc05a00e)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2ed00f4c141403d3050900f4c0c7403d3050f00f4c13ec03d3051900f4c14bc03d3038100f4c079403d300c300f4c0664020301e90080c041c020301010146c13b4051b04050291407a60be201e982f4807a60bce01e982f2807a6079a01e981df807a60a4601e98202813b203cb04ad00f2c185403cb061d00f2c029403cb00a700f2c11f403cb031b00f2c024403cb0227018c4061e0342018780cf8061e0336018781bf8061e044e037c8082c13d4020b00cb0082c150c020b029f0082c100c020b03eb0082c0a74020b03b30082c10b4020b04210082c096c020b010500c3c14cc030f02c100c3c13ec030f06bf00c3c0784030f06b300c3c140c030f014500c3c0b4c030f050f00c3c089c030f051900c3c0b44030f038100c3c05dc030f047900c3c1874030f005501c14041609ea0105814e8041607aa0105814f804160806010581f5804160766010582168041604b6010580c38041608ea0105808280796060a01e5817b807960b6a01e580b980796021201e5802c80796018601e5806380796033201e582f8807960bca01e5830380796072201e581f28186a020b04f50082c1084020b042d0082c138c020b050b0082c1454020b03b50082c136c020b029d0082c0f54020b00cb0082c150c020b029f0082c0fac020b03b30082c1afc020b06b30082c041403cb060700f2c180403cb005b00f2c013403cb004f00f2c0f6c03cb061500f2c10d403cb065100f2c030c03cb038900f2c0e0c03cb05e900f2c11e403cb035b027540416053a010581ea80416076a01058256804160196010582168041600d201058063804160c2a0105830e80416014a010580bb804160c2e010582ae804160732010582f4804160bde010581e5804160aca0105808280796020e036080cac04ec032b013100cac04dc032b053900cac1514032b053b00cac102c0a7d0187827a8061e0196018782a18061e0842018782168061e0a0e0187814f8061e0806018781f58061e053a018781d98061e030e019582978065609f60195827e806560a060195835f8065603c201958359806560a1e019580a2806560a32019581c08065608f2019581c18065608d20195802a806560d9a0195830e80656044e019580bb81b2a030f029d00c3c0f54030f03b500c3c032c030f042d00c3c13dc030f04d900c3c1374030f01e500c3c181c030f060100c3c07a4030f030500c3c16d4030f025d00c3c05cc030f00c300c3c17c4030f05e900c3c0e44030f0389021e405ce0196017381da805ce053a017381ea805ce085a017382da805ce04ba017380af805ce015601738049805ce0c2a0173830e805ce02e6018783138061e0c2e018781cc8061e030e019582f480656032a05e480b9c057402e701730146c17cc051b03a7010840976020e025d808081582042305f10108c06540bcd01e9802d807a6009a01e9802e807a60c2a01e9821e807a6018201e981c3817aa03cb04ad00f2c032c03cb042d00f2c0a7403cb006700f2c031c03cb00d100f2c185403cb061d00f2c076c03cb030500f2c16d403cb010700f2c04040ac101db80308076e014a01db82f58076e0742047c8090c13d40243029d0090c0f54024303b50090c12b40243029f0090c071c024300510090c09b4024304210090c10b4024305070090c13fc024300cb0090c150c024304030090c0fac024303b30090c096c024300190090c13ec024304fd0090c140c024305090090c143c024305190090c0e04024304790090c0e0c024304690090c1a54024305450090c14e40243019b0090c01ac024304750090c13a4024301db0090c14d4024304f70090c1364024301d50090c031c024301530090c065c024301030090c05c4024302d10090c089c024305270090c04a4024300a70090c052c0243014f0090c1844024300e10090c0f5c0243039d0090c189c0243012102ff4040e0bf2010382f38040e020601e581e48079609da01e582028148a03b704ad00edc066c03b704f500edc0a7c03b703eb00edc032c03b7054300edc11e403b7038300edc1a5403b7029d00edc0f5403b703b500edc100c03b703b300edc108403b7042d00edc141c03b704ff00edc14c403b7001b00edc007403b704af00edc01d403b7055700edc157403b704d900edc075403b700c700edc065c03b705e700edc05c403b7043300edc185c03b700a70308405c602e201db80b98076e0d7a06108035c0a7c00d704030035c0a7400d703b30035c108400d7042d0035c141c00d704ff0035c14c400d7001f0035c14d400d702a50035c008c00d70027023e4007e095e001f800f813720003011b0000c13d40003029f0000c0a740003002f0000c032c000305430000c01ac000300db0000c054c0003014d0000c0494000305410000c102c0003053d0000c00dc000300c90000c18ac000305f70000c000403b700d3021e405be0596016f827a805be0842016f8216805be095a016f800c805be09f6016f8281805be0a1e016f828c805be0702016f823c805be0706016f8234805be0042016f8227805be04d2016f812e805be02a6016f80a0805be056e016f80a4805be0232016f808d805be05a2016f8273805be040a026280a0c054c028300c700a0c05ec028304f500a0c032c0283054500a0c0a1c0283042d00a0c12b40283024f00a0c09440283052700a0c1b2c0283011900a0c023c0283014f00a0c1844028303ad00a0c062c0283047300a0c0e7c0bb1006f828c801be0702006f823c801be0706006f8234801be089e006f827a801be0842006f80a9801be00de0141815b8050602920141808c805060236014183658050609ce014181028098a00df01530037c031c00df017b0037c13d400df00cb0037c151400df029f0037c0a7400df002f0037c0ecc00df042d0037c108400df04ad0037c093c00df02510037c129400df05270037c1b2c00df04d10037c046400df008f0037c0a8400df014f0037c10ac00df06110037c048c00df018b0037c156c00df00a30037c15bc00df061f0037c05bc0b59) (ReplayFast.packedGroup 3 0x2ad0146c1444051b00230146c009c051b05030146c11f4051b04fb0297407a604f601e9827a807a6053a01e9814f807a6038e01e980e4807a6084201e98216807a609c601e98285807a60a2a01e98065807a60a8601e981f5807a6001e01e982bf807a60b7601e98139807a604ee01e98212807a609a201e98269807a6076a01e981ea807a609b601e9828f807a60a6e01e98090807a6032a01e98176807a60a0a01e9818e807a60a1e01e98096807a6026601e9828c807a60ca201e981c0807a6070604788090c12b4024301870090c048403d303b500f4c13d403d3029d00f4c0a7c03d301c700f4c014403d3026d00f4c100c03d303b300f4c10b403d3042100f4c096c03d3010500f4c0b0c03d3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x315827d80c560a060315828780c560a32031581c080c5609d20315823c80c5607060315823480c5605fa0315827280c5602960315804580c5602520315836580c56044e06cc817ec0a7c05fb03eb017ec108405fb048f017ec1294056d02cf827b80b3e08fa02cf801181372051b029f0146c100c051b029d0146c0ecc051b042d0146c1084051b) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x315827a80c56053e0315820180c56053a031581d980c56085a0315821080c5600960315804f80c560c0e0315806380c5602a60315830880c56073a0315816780c560a5e) (ReplayFast.packedGroup 0 0xc56095a))))))
def a4 : List (Nat × Nat) := [(0,0x381955025e0f007201c40dc050027813409203801800bc05200e), (15,0x5a8048010404201f), (53,0x1a504f0240082021), (55,0x197c25e0ff07803901c20c0050024410808003881b809e03e01800a4038018), (128,0x1ac42fc11e04001fc0dc05401f008003e00e), (129,0x6b10bf02000fe076037015009e03e), (130,0x1fc0f5078030015809e04782000ea07103700f807403601800bc050020), (144,0x1fc0f5078030015c0a904f023c0ea07103700f8074036), (160,0x74109784041fe0f00708300100071037015007c030014808403c010), (183,0x9783fc1e00c004f024410808003881b809e03e01800a404201e), (184,0x2800f006002000f207703a81c40dc03e01800bc05a00e), (185,0x1a50a003d418008003f81d40dc03e01d00d806002c014008003e00e), (195,0x1fc0f504081d40e2041), (202,0xe2e0fe03901c40de02f), (237,0x169822004101e80e406002d012808002200e), (242,0x2d305001ea0c005702000ea03e01800b805a020), (244,0x78030017e0ae054827811e071), (264,0x10007f03b01b80bc03e010007c03400e), (302,0x24a07f039017c0a801f), (326,0x34a0ba0480104074021), (359,0x5a60480104042018), (382,0x34a0ff07a83901bc0a004801c40a204f), (394,0xff07a83c01c80de067030016c0a004802000ea07103700f807603001780b404200e)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3100eec032c03bb042d00eec0ed403bb010300eec05c403bb043300eec059403bb055700eec185c03bb03ab00eec04a40c05007d8256801f609ea007d814e801f6053e007d80e3801f600a2007d813d801f60842007d8216801f60a0e007d8201801f60766007d8167801f60a5e007d827e801f609f6007d8284801f60a06007d8287801f60a32007d81c0801f608f2007d81c1801f604de007d8065801f608d2007d82a2801f60a72007d8274801f60392007d82dc801f609ca007d80f6801f609a6007d8150801f60546007d80f1801f603ba007d80fd801f600fa0339830380ce60c020339802d80ce600f20610803ec11e400fb0383003ec09bc00fb0469003ec12b400fb04f5003ec065c00fb007d019cc1844067300a7019cc06b4067306cd019cc123c067300e5019cc0ca4067302b3019cc094c06730103019cc05b40571007d80cb801f602a6007d823c801f60706007d8234801f60116007d803e80ce6062a0339836580ce60c9a0339815980ce6092e0339807280ce606c6033980a580ce6051e0339809480ce60d9a033981298119a03f704f500fdc134c03f702a300fdc0a8403f7027b00fdc11e403f7038300fdc09bc03f704ad00fdc108403f7044900fdc115403f7022900fdc0ca403f701ad00fdc184403f7007900fdc07ec0c010329814f80ca607d60329821080ca6056e048e80fdc065c03f7015300fdc09ec03f704f500fdc0a7c03f703eb00fdc108403f7007d00fdc0c5403f7064d00fdc0acc03f7049700fdc039403f7064900fdc0d8c03f7014b00fdc0d3c03f7026300fdc0a3c03f701fb0323407b609ea01ed8210807b6085a01ed814f807b6080601ed814e807b6076601ed8256807b6059e01ed8297807b609f601ed8281807b609ca01ed8283807b609fa01ed8287807b60a3201ed81c0807b608f201ed81c1807b604de01ed8234807b607d601ed81da807b603da0329826880ca605420329818a80ca60c220329802d80ca6014e032980d680ca60c0e0329836680ca6091e0329807280ca6056e032980cb80ca604a60329808180ca602e202b8818ac01f4062b0079018ac040c062b01970300407b609ea01ed8210807b6085a01ed814f807b6080601ed814e807b6076601ed8256807b6059e01ed8297807b609f601ed8281807b609ca01ed8283807b609fa01ed8287807b60a3201ed81c0807b608f201ed81c1807b604de01ed831f807b204df04f50137c032c04df05430137c0a7c04df03eb0137c0a7404df00c70137c015404df005f0303407b6076a01ed827a807b6084201ed8216807b6053e01ed8201807b6053a01ed81d9807b6095a01ed8167807b60a5e01ed827d807b60a0601ed8287807b60a3201ed81c0807b608f201ed81c1807b608d201ed8283807b609fa01ed80f6809be0642026f8045809be02e2026f8308809be0206026f802d809be032e060680f6c13d403db042100f6c10b403db029f00f6c100c03db029d00f6c0ecc03db04ad00f6c0b3c03db052f00f6c13ec03db050300f6c143c03db051900f6c0e0403db047900f6c0e0c03db050700f6c13f403db04ff00f6c14c403db03eb00f6c04a403db00a700f6c184403db039d00f6c07b404df00e50137c008c04df014b0137c10c404df01530137c136403a901ed8210807b6085a01ed8283807b6053e01ed8201807b6053a01ed81d9807b6095a01ed8167807b60a5e01ed827e807b6014e01ed8094807b6053201ed827d807b60a0601ed8287807b60a3201ed81c0807b608f201ed81c1807b609fe01ed8298807b609f201ed81f5807b609ba01ed826f807b60a5601ed8218807b603aa01ed81fd807b6075601ed81d7807b600da01ed80c7807b60b7e01ed8301807b60c1e01ed8137807b6052e058280f5c13d403d7029d00f5c0a7c03d701c700f5c072403d7042100f5c10b403d704e300f5c142c03d7051500f5c032c03d7054300f5c0fac03d701ed00f5c07ac062b04cd018ac0a8c062b04d3018ac0f54062b03150194c0894065302ed0194c14140653030f0194c143c0653012f0194c1464065303830194c11e407010315827a80c5608420315821680c5609c60315828580c560a2a0315826680c5605460315826980c56076a0315826d80c560a3e0315814e80c5607aa0315826880c5604f60315825680c56053e031580e380c5600a2031580e480c5604da0315820180c5607d6031581d980c5601960315818a80ca60536032980d180ca60342032980cf80ca60c2e032980af80ca60b6a0329819080ca608d2032981c180ca609e20329823c80ca60956032981c080ca604fe0329828c80ca60a1e0329828680ca60a060329828280ca609f60329802580ca60a5e0329830380ca609ee0329816780ca600ce0329826c80ca60d4604dc8190c1b3406430227036540b3e09ee02cf816780c86004e04dc818ac13d4062b0421018ac1334062b02a3018ac134c062b04d1018ac09ec062b04ad018ac0a74062b029f018ac071c062b0051018ac0724062b0403018ac0ecc062b042d018ac0c54064303210194c0bb4065304710194c14240653030f0194c0aa4065303090194c1364065304fb0194c0bf40653009f0194c14bc065306150194c03040d450321827a80c86053a032181ea80c8604f60321814f80c86038e032180e480c8604da0321821080c86085a0321828380c860806032181d980c8601960321819080ca6054e0329827e80ca605ee032982da80ca605e20329807280ca60a5e032980af80ca606a2032981a380ca6049206168190c13d40643029f0190c0fac064301e10190c0bf404890315827a80c5608420315826680c5605460315826980c5609a20315825680c56053a0315814f80c56038e0315802880c5603920315820180c5607660315821680c56051a0315819080c56062a0329828480ca605520329827d80ca600460329801380ca60a5e047c8190c0a74064303d50190c0ed40643029f0190c071c0643026d0190c10b4064302a70190c16d4064300230190c009c0ab1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x381003ec13a400fb0479003ec0e0c00fb0469003ec151400fb0539003ec09bc00fb007d00e8c09cc03a301e700e8c0a3403a3009f00e8c012c03a3061100e8c181c03a3027500e8c0e7403a3006700e8c054c03a3019700e8c077403a304d300e8c0a8c03a301d100f6c078c03db00e100f6c123c03db00e500f6c139c03db04dd00f6c18ec0a5501e3823c8078e070601e3827a8078e019601e382a18078e053e01e381f58078e084201e3814e8078e029601e380a48078e00ca01e380938078e051601e383288078e0b3201e381eb8078e04aa01e380818078e0c5202b280eec181c03bb019700eec01b403bb047900eec0e0c03bb026f00eec184403bb039d00eec13d403bb029f00eec0a7403bb) (ReplayFast.packedGroup 2 0xfb01eb003ec131c00fb027b003ec12b400fb04f5003ec0a7400fb029f003ec071c00fb0051003ec09b400fb0403003ec0ecc00fb0421003ec10b400fb0507003ec13fc00fb0531003ec032c00fb02cf003ec14bc00fb04fb003ec13f400fb0503003ec142400fb050f003ec146400fb))))
def a5 : List (Nat × Nat) := [(62,0xf006f03381800bf05702a414009f04d025812008003881b804200e), (241,0x35885f82e011007802e01600a9053024010007f03881b80a004f01f00c005a00e), (245,0xff078037819c0c005f82b81520a004f82400e200e), (311,0x1c0c2820f004001c40dc03e01800bc05a00e), (359,0x2d30240082021), (394,0x6b104001fc0dc05402780f807203701980c005e00e), (400,0x74107a81f00f0075), (404,0xd284001bc0a004801c40a204f)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x61d00dfc027c037f005b00dfc0184037f00a500dfc029c037f060700dfc01a4037f006700dfc04e4037f01bf00e1c09cc0387016300e1c134c038702a100e1c1094038705ad00e1c0ab40387033500e1c156c038703a102f54058e04b60163835f8058e09ea0163814f8058e053a016380188058e0196016382168058e02ee0163830b8058e020a016380b18070e09a201c382d680a82037f04ad00dfc01ac037f061500dfc029c037f00a500dfc027c037f061d00dfc09fc037f029f00dfc0fac037f00cb00dfc10b4037f042100dfc1a9c037f01d100dfc134c037f02a100dfc059c037f031700dfc094c037f010700dfc0c94037f05ad00dfc0cb4037f009102ad4041e095a0107830a8041e014a0107830e8041e0842010782168041e0a0e0107827f8041e053e010782018041e053a010781d98041e0196010782598041e0112010780458041e00f60107829a8041e06fa010781b38041e0bde010782f48041e020e01bf81e58159a02cf016700dfc0aac037f00ed01934059e095a016780358059e0c2a016780528059e0c3a0167814f8059e08060167814e8059e0766016782108059e085a016782838059e09fe016782988059e0196016782598059e01120167803d8059e0a6a016782588059e0bde016782f48059e09ba016781e58059e01da016781b18059e06e6016780838159a0273025b009cc13d40273029d009cc12b40273029f009cc0fac02730403009cc11840273006b009cc18540273005b009cc181c02730067009cc029c027300a5009cc01840273009f009cc187402730031009cc131c027301c9009cc032c0273042d009cc10e40273013900b3c09cc02cf04a100b3c059c037f04d300dfc0a84037f042500dfc16b4037f033500dfc12f4037f009102ad4059e04ea0167814f8059e053a016780e48059e04da016782018059e0766016782108059e085a016782838059e09fe016782988059e09f2016781f58059e01960167812d8059e076a016780bb8059e0c2e0167825e8059e02ce01bf82ae806fe084a01bf82ff806fe04c201bf81d0806fe073201bf8268806fe07b601bf81ec806fe089a01bf82f5806fe0ce201bf8349806fe09be04d6809cc13d40273029f009cc0a74027301c9009cc100c02730439009cc187402730275009cc12b402730615009cc029c0273009f009cc0a2c027303eb009cc1084027306a7009cc0744027304d3009cc0a8c027304cd009cc17540273023b009cc1714027305c3009cc1ae40273024d009cc16640273068b009cc0fb4027305b30214401f609ea007d814f801f60806007d81f5801f604b6007d80f4801f608c2007d8236801f6038a007d80df801f603d6007d803e804e603820139818e804e60272030e80e0c04ec0383013d01b0401f604b6007d80f4801f609ea007d814f801f607d6007d8201801f608c2007d8236801f6038a007d80df801f603d6007d813d801f6095a007d814e801f6038e007d8028801f60392007d8210801f6085a007d8271801f60a16007d828a801f60766007d8065801f600fa01c180cd8070606d601c1829c80706063a01c181828070606c201c1815e8070609b601c182a280706006201c18072807060a3e01c18234807060a6e01c181c18070608f201c181c0807060a3201c18287807060a0601c1827d807060a5e01c1827b80706059e01c1826c80706021a01c1803381a8a00fb025b003ec07a400fb04f5003ec0a7c00fb03eb003ec100c00fb0461003ec11b400fb01c5003ec06fc00fb01eb003ec070c00fb01c1003ec09ec00fb04ad003ec0a7400fb01c7003ec014400fb01c9003ec09b400fb03b3003ec10b400fb0421003ec01f403cf01e7010fc0bb4043f0471010fc1424043f030f010fc0aa4043f04d9010fc13ec043f00e5010fc14bc043f06a3010fc0304043f0151010fc1854043f006300a54079e037e01e780e28079e09ea01e7814f8079e07d601e782018079e08da01e780e08079e08c201e7813d8079e095a01e782108079e085a01e782838079e053a01e781d98079e019601e7812d8079e03da01e781828079e054e01e782708079e09fa01e7817b8079e0d1201e782818079e0a5e01e780728079e05f601e7827b8079e06a201e7826c8079e0c2a01e7813c8079e045201e782728079e03ce021f81788087e0496021f80508087e0606021f823e8087e0a5a021f83418087e043e031582c280c5600ce031581fa80c560c0e0315825d81352045304210114c10b4045304e10114c140c0453050f0114c1464045303810114c18740453029f0114c100c0453029d0114c0ecc045305070114c13f40453052f0114c0be4045304ad0114c022c045303150114c1ab4045303010114c0a84045303030114c1344045302270269407b604f601ed8256807b609ea01ed814f807b607d601ed80f0807b60d7e01ed80f6808a60452033980f380ce6048a0339807280ce6055a0339804f80ce600960339830a80ce6018e06068114c12b40453029f0114c100c0453029d0114c0ecc045304210114c10b4045305070114c13fc045305310114c138c0453050b0114c1454045301dd0114c031c045306150114c1874045306a70114c029404530229019cc0394067304dd019cc0aac067300890218408a609d602298158808a606460229823c808a601da02298045808a609de0229812980d7203f702290224407b609ea01ed814f807b607d601ed8194807b6065601ed8158807b601da035680e8c12b403a3061500e8c029403a3061d00e8c0a7c03a3029d00e8c00c403a300cb00e8c10b403a303b500e8c074403db017700f6c134403db05db00f6c0a8403db016300f6c157403db008902d640776053e01dd814e80776006201dd81d980776019601dd8303807760c0201dd802680776009e01dd81ed80776086a01dd801c8110203a303b500e8c0a7c03a3029d00e8c00c403a304ad00e8c032c03a3042d00e8c185403a3061d00e8c1a9c03a300a500e8c05dc03a3022700e8c185c03a3032d00e8c02240ab9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1c581568071601da033680b3c12b402cf006b00b3c185402cf00a700b3c027c02cf01d100b3c059c038b02a102694070e09ea01c3814f8070e053a01c380188070e019601c382a18070e080601c381f58070e076601c382168070e084201c380608070e018e01c3802a8070e0c0e01c383008070e070601c380268070e009e01c3802e8070e07b601c3823c8070e086a01c381c08070e070e01c3828c8070e0bd601c382878070e09ba01c382818070e09ee01c3827d814ba037f025b00dfc12b4037f04f500dfc0a74037f029f00dfc071c037f005100dfc0fac037f040300dfc1184037f006b00dfc0784037f06bf00dfc033c037f027f00dfc01f4037f026d00dfc032c037f042d00dfc1854037f) (ReplayFast.packedGroup 2 0x59e04b60167827a8059e053a016782568059e053e016781f58059e0806016782308059e00d60167835f8059e03c2016780a28059e03860167830a8059e00b6016783038059e00d2016780538059e013e0167830e8059e08a20167822d8059e02ce01c581398071602c601c5826980716084a))))
def a6 : List (Nat × Nat) := [(62,0x3c01800bf05702a411e071), (131,0x69428011e07f03e018009e04000f806e03301800b404000e), (156,0xa003fc1e00de068033c1800be05702a412008f04001b80d204801f00c005e02d), (177,0x7f03c01800ac04f023c10007c03a81c40dc03e01d00e406c03001780b4050020), (179,0x3c01be0cf06002b012008f04001c40dc03e01800bc05a028), (223,0xa003c01bc0cf06002b81520a0048023c10007103700f805e02d), (224,0xfe06701c40de02f), (225,0x2820f004802000e206e03601a407c03001780b404000e), (232,0x1a50a0030016c08003e01d40d203e01d00c005a020), (238,0x34a12e05b01b80d203e01800bc05a00e), (246,0xf0072037819c0c005f828013e09004001c40dc03001780b404000e), (253,0x2020fd07a8390168074), (276,0x6942800c005602000fe06e02780f806e03001780b004000e)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3830050c0304014301510050c11a40143014b0050c0524014300630050c04a4014306130050c05dc06410099827a80266095a0099814f8026607d6009982018026608c20099803580266053a009980e38026600a20099813680266084200998216802660a0e009981d98026601960099812d80266020e009981538026605820099827e802660a5e0099827b8026609b20099805080266050a009982288026608b6009980688026605f6009983038026601da009981a8802660d0e0099830a802660c3a0099803f802660be20099804c807a2014304f50050c032c014304210050c10b40143029d0050c0a7c014301c70050c041c014304e10050c140c0143050f0050c1464014303810050c11e4014303830050c11a4014305450050c100c014303b30050c141c014304fd0050c14bc014304f70050c1364014303eb0050c1184014302c10050c0be4014302a70050c12b40143006b0050c01f4014300510050c07240143026d0050c096c014300a100b3c030c02cf00c100b3c031c02cf019900b3c0d4402cf060700b3c180402cf010100b3c03b402cf053900b3c10e402cf016700c9c1674032704a100c9c1abc05dd0167814e8059e053e016780e38059e05f6016782018059e0766016782108059e085a016782838059e09fa016782978059e09ee0167826c8059e0582016780e48059e096e016782528059e0d42016782688059e05e2016781508059e084a016781778059e01020167801c8059e0bde016781c8810f2014304f50050c10840143042d0050c0a740143029f0050c071c014301070050c1384014305030050c143c014305190050c0e04014304030050c0ecc014305070050c13f40143052f0050c13dc014304d90050c0fac014304610050c0b04014302f90050c0a9c014304ad0050c01ac0143007d0050c0144014301c90050c09b40143025b0050c18540143061d0050c059c014303050050c06fc014306870050c01fc014301010050c07a4014301930050c0284038b0683023e406fe095a01bf827a806fe053a01bf814f806fe038e01bf8028806fe0c3a01bf830a806fe080601bf81d9806fe084201bf8216806fe0a0e01bf827e806fe0a5e01bf8270806fe0a0601bf813f806fe01da01bf8074806fe01d601bf817d806fe05ea01bf8179806fe038a01bf80df807ae09ca01eb80f3807ae060601eb80f4807ae049201eb8050807ae060201eb8296807ae04a601eb81068126a03d304f500f4c108403d3042d00f4c0a7403d3029f00f4c071c03d304e100f4c140c03d304e500f4c0bc403d3042500f4c134403d3012102694079e09ea01e7814e8079e053e01e780e38079e095a01e780518079e049601e782128079e09a201e780908134a037f061d00dfc12b4037f008900dfc1ab4037f01bf00f3c14a403cf030300f3c0ff403cf021b02c44071605e601c5817a8071609ea01c5814f80716080601c5814e80716076601c5821080716085a01c582838071609fa01c5829780716095a01c581f5807160cde01c580e28079e060601e781298079e044201e781808079e0b2a01e780488079e041e052880e2c12b4038b029900e2c02a4038b057b00e2c14b4038b021300e2c08740b2901bf830e806fe095a01bf8045806fe0d5a01bf8180806fe04a6030280b3c185402cf04f500b3c108402cf042d00b3c138402cf050300b3c0a9c02cf04ad00b3c0a7c02cf040300b3c10e402cf016700dfc03b4037f02fb00dfc06fc038b04e500e2c1284038b04b700e2c1294038b024b00e2c109409a101bf817d806fe0c3a01bf8210806fe085a01bf8270806fe0a0601bf8287806fe0a3201bf81c0806fe08f201bf81c1806fe08d201bf814f806fe080601bf814e806fe076601bf8283806fe09fa01bf8297806fe095a01bf8045806fe0d5a01bf836c806fe096e059c80b3c187402cf061500b3c13d402cf029f00b3c100c02cf029d00b3c0ecc02cf042100b3c10b402cf050700b3c13f402cf052f00b3c13dc02cf04d900b3c138402cf050300b3c0a9c02cf04ad00b3c032c02cf068700b3c01fc02cf04e500b3c128402cf013900b3c052c02cf014900b3c058c02cf03d300b3c134c02cf05b500b3c0a8402cf042500b3c01dc02cf05ad00b3c092c02cf024900b3c0c0c02cf024d01804058e0196016382168058e053a016381ea8058e0b6a016380af8058e0316016380bb8185a02730151009cc054c027305df009cc196c0bd9007f8044801fe0d62007f823e801fe00ce007f81d3801fe0c02007f803f817ba020f04f50083c12b4020f029f0083c0fac020f04030083c1184020f006b0083c01f4020f029d0083c071c020f00510083c09b4020f00cb0083c10b4020f025b0083c0784020f06bf0083c09fc020f00cf0083c0514020f01c30083c1854020f061d0083c027c020f005b0083c0184020f00a50083c029c020f06070083c019c020f01670083c06fc020f01390083c15cc020f010700b1c09cc02c7016300e2c134c038b02a100e2c1094038b05ad00e2c0ab4038b033500e2c156c038b03a102f54041e04b6010782568041e09ea0107814e8041e053e010780e38041e00a2010780358041e0d7e010780f08041e028a010780e18041e0c2a0107802d8041e0c0e010780338041e014e010780528041e00c20107804f8041e0c3a010780658041e085a010780e88041e09a6010781508041e020e01c5815580716064a01c582d6807160bd601c581d08156a020f04f50083c12b4020f029d0083c0a7c020f01c70083c0144020f006b0083c096c020f06bf0083c0784020f01450083c070c020f06150083c027c020f00a70083c0744020f04d30083c0a84020f06a70083c016c020f06070083c01a4020f061d0083c09d4020f00cf0083c0a2c020f04c70083c100c020f03b30083c1084020f042d0083c141c020f04ff0083c14c4020f04b30083c0224020f010700e2c14bc038b04b100e2c094c038b04fb00e2c1374038b050300e2c1aec038b050f00e2c1ae4038b04e700e2c083408f5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4690083c0e0c020f04790083c0e04020f051d0083c145c020f06dd0083c04ac020f00670083c0544020f01dd00a640286082a00a1820380286085e00a1811e8114a013304f5004cc12b40133029f004cc0fac01330403004cc11840133006b004cc01f40133029d004cc071c01330051004cc072401330421004cc10b401330507004cc13fc013303b3004cc096c013300990050c02cc014300b90050c02dc014300ad0050c14cc014305350050c0b04014302a50050c0b1c014302c50050c0b54014304fb0050c13dc014304250050c1144014304390050c140c014304d90050c1344014304d30050c12840143050f0050c1294014305190050c0b34014303810050c03b4014304790050c1a8c0143) (ReplayFast.packedGroup 2 0x107827a8041e053e010782018041e0872010782ce8041e0b86010782508041e0cf6010782538041e0142010782e68041e020e016781b88059e06de0167811b8059e0456042e8083c09fc020f04f50083c1084020f042d0083c138c020f050b0083c1b64020f01fd0083c07fc020f))))
def a7 : List (Nat × Nat) := [(63,0x169823c06e028010407c03d01c80dc06002f010007c02200e), (76,0x3c019e0c005702a412008f04001c40dc02f), (80,0x1fe0fb07b839018e0a2), (131,0x8003fc1e00e406f033c17c0ac04801f00f0071037018007c03001780b404000e), (156,0xaa8171037014007c030017808002200e), (177,0xd281d40da06901e80e4058028), (243,0x1fc0f006002dc15c0a904f023c0fa07103700f807a036), (244,0xfe078030015c0a904f023c0e206e01f00e806c02c)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x51004bc09b4012f0421004bc10b4012f0507004bc100c012f03b3004bc032c012f025b004bc064c012f02a7004bc13f4012f02f7004bc14bc012f00e5004bc13dc012f02cf004bc0d44012f04d9004bc1854012f061d004bc04e4012f014b004bc0524012f03d3004bc058c012f05b5004bc134c012f0077004bc0a84012f01cf004bc019c012f0607004bc1804012f009700f1c01e40b5901cf830a8073e095a01cf83418073e0bbe01cf81d8811f2037f061500dfc12b4037f00cb00dfc10b4037f06ad00dfc028c0b590193804c8064e0aea019382568064e09ea0193814e8064e053e019380e38064e00a2019382018064e0766019382168064e08420193812d8064e032601bf80f0806fe0d7e01bf80a2806fe038601bf830a806fe0c3a01bf802d806fe014a01bf8303806fe00ce01bf80df8073e01ca01cf80ed8073e09d201cf82978073e0a3201cf827d8073e0a1e050280dfc12b4037f04f500dfc0a74037f029f00dfc071c037f005100dfc0724037f040300dfc0ecc037f042100dfc10b4037f050700dfc13fc037f053100dfc032c037f054300dfc0fac037f02b100dfc1374037f069700dfc123c037f046300dfc10c4037f032b00dfc0244037f0253015c4064e0132019382ba8064e098e019382568064e09ea0193814e8064e053e019380e38064e00a2019380e48064e0806019381d98064e0842019382168064e0a0e0193827f8064e0a62019380658064e0a86019381f58064e04b6019381678064e0a5e0193827d8064e0a06019382878064e0a32019381c08064e09d20193823c8064e0706019382348064e04de019382a28064e032601bf829c806fe037e01cf80d68073e0c2201cf813a8073e073a01cf80e28073e005601cf80118073e09de01cf82188073e09b201cf80ea8073e00ce01cf80a98073e032e01cf80a58073e029201cf83248073e03c601cf81478073e024e01cf80948073e0a3601cf81f88073e0ca201cf83668073e0b5601cf80898073e043601cf81fc8073e07ea01cf82738073e040205a680e2c11e4038b038300e2c13d4038b029f00e2c100c038b029d00e2c0ecc038b042100e2c10b4038b050700e2c13fc038b053100e2c13e4038b00cb00e2c150c038b03eb00e2c137c038b02b300e2c0754038b015300e2c065c038b014b00e2c0524038b010300e2c049c038b03d70328406fe09ea01bf8065806fe084201bf8216806fe053e01bf8201806fe053a01bf81d9806fe095a01bf8167806fe0a5e01bf827d806fe0a0601bf8287806fe0a3201bf81c0806fe08f201bf81c1806fe08d201bf82a2806fe039201bf80e3806fe032601bf829c806fe04de01bf8134806fe0a0e01bf827f806fe0a6201bf827c806fe07d601bf813f806fe01ca01bf8070806fe091e01bf8194806fe01be01bf826e806fe09be01bf8159806fe09ce01bf8157806fe03aa01bf80cb806fe020601bf80df807160d9a01c5812980716044201c5815c807160b2a01c580b580716040e04ec80dfc09a4037f04ad00dfc13d4037f029f00dfc100c037f029d00dfc0ecc037f042100dfc10b4037f050700dfc13fc037f053100dfc0fac037f029900dfc029c037f057b00dfc1844037f021300dfc09d4037f039d00dfc1654037f052b00dfc12a4037f01a902cb4064e09ea019382108064e085a0193814f8064e08060193814e8064e0766019382568064e059e019382978064e09f6019382818064e0a1e0193828c8064e07020193823c8064e0706019381378064e08d2019381348064e0a0e0193827f8064e0a62019380658064e0a86019381f58064e032601bf80d6806fe0c2201bf81ce806fe037e01c5801580716004601c5827780716086201c5826c8071603aa01c580a980716029601c580a4807160c9201c5809380716025201c5828d807160ca201c5836680716022601c581278071608ae04e680dfc13d4037f042100dfc10b4037f029f00dfc100c037f029d00dfc0ecc037f02cf00dfc14bc037f04fb00dfc140c037f050f00dfc1464037f038100dfc11e4037f038300dfc11a4037f026900dfc141c037f04ff00dfc14c4037f04f900dfc032c037f054300dfc0fac037f04dd00dfc137c037f043100dfc0754037f002500dfc054c037f04ef00dfc052c037f014900dfc04ac037f012700dfc04a4037f02af00dfc1944037f06cd00dfc044c037f024f00dfc115c09cd0193827a8064e0196019382108064e085a0193814f8064e08060193814e8064e0766019382568064e059e019382978064e09f6019382818064e0a1e0193828c8064e07020193823c8064e0706019382348064e0a8a019381378064e04d2019382838064e09fe019382988064e09f2019382a18064e07d6019380728064e091e019381948064e05fa0193826f8064e04a2019381278064e09a2019380ea8064e0572019382938064e0542019381518064e02a6019380c78064e0252019380538064e002e019380e78064e029e019380ce8064e0c22019381468064e0ca2019380bb8064e030a060c804cc01f4013304ad004cc13d40133029d004cc0a7c013301c7004cc0144013301c9004cc100c013303eb004cc096c01330461004cc01ac0133009900c9c0a6c0327047700c9c06840327019f00c9c066c032700b700c9c059c0327010700c9c0c140327030100c9c0c0c0327043900c9c1674032705c300c9c08b40327023902294059e08a20167822d81222020f04f50083c0a7c020f029d0083c00c4020f04ad0083c066c020f019f0083c0684020f01a30083c0a6c020f04210083c10b4020f04e30083c142c020f05150083c100c020f03b30083c032c020f010700b3c14e402cf036b00b3c0af402cf037f00b3c122402cf037d00b3c151402cf04db00b3c11a402cf051f00b3c0e0c02cf053700b3c11e402cf038100b3c146402cf050f00b3c140c02cf04fb00b3c14bc02cf04f700b3c136402cf010d00b3c019c02cf06dd00b3c1a8c02cf051d00b3c09fc02cf00e900b3c083402cf035300b3c086c0b11) (ReplayFast.packedGroup 3 0x1eb8201807ae053201eb80ae807ae089601eb8117807ae0b0201eb820c807ae048201eb8217807ae08a601eb8104818ca03c700cb00f1c108403c7042d00f1c0a7c03c7040300f1c0a7403c703b300f1c0b3c03c7052f00f1c13ec03c7050300f1c143c03c7051900f1c0e0403c7047900f1c0e0c03c7046900f1c151403c7053900f1c139403c7028d00f1c141c03c704ff00f1c14c403c704dd00f1c064c03c702b500f1c009403c7002902184064e0aea019381338064e053e019381f58064e0842019383398064e0b56019381fc8064e07ee0193831e8064e0372019380db8064e08a6019382268064e04820193810c816da012f0099004bc12b4012f04f5004bc0a74012f029f004bc071c012f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x42500fec0e0403fb04d100fec11e403fb038300fec11a403fb054500fec14e403fb01e300fec00ac03fb04ef00fec129403fb064100fec07ac03fb06cd00fec08ec03fb058100fec104c03fb023300fec10bc03fb045300fec106c03fb01bd00fec085c0b6d01eb814f807ae053a01eb80e4807ae084201eb8212807ae09a201eb8252807ae09a6) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x29f00fec0a7403fb01c900fec100c03fb03b300fec032c03fb042d00fec108403fb02cf00fec0a3403fb052f00fec13ec03fb050300fec143c03fb04e500fec146403fb) (ReplayFast.packedGroup 0 0xfec15d403fb))))))
def a8 : List (Nat × Nat) := [(75,0x7803781800ae054824011e08003881b807c02f), (76,0x1e00cf06002b815209004781c40dc02f), (131,0xf0072037819e0c005f02b012008103881b807c03001780b404000e), (179,0xdf0678300102071), (201,0x6941fe0e106f033817c0bb05b82b812008f03f00e806c010), (223,0x169834a140099030010007d01f00cc060020), (226,0x1ac41e009004001fc0e206e028013c07c03001780b402000e), (231,0x169828011006002000a003e018008002200e), (241,0x1a506f033817c0ae048023c0fc04101d00d8042010), (245,0x34a0ff07783841bc0be05d82dc15207d), (254,0x1a506f033817c0ae054824011e07e02080e806c021)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3f8028800fe04da003f81d9800fe0196003f8216800fe04b6003f804b800fe0166003f805c800fe015a003f80fe800fe03fe003f8153800fe05ee003f8177800fe060a003f8178800fe01ca003f8212800fe09a2003f8269800fe07aa003f82da800fe007e0059802c8024e023a009380af8024e012600ab8060802ae018e00ab80aa802ae0dba00ab82ef802ae0bda00ab80a5802ae029200ab8055806260c2e01898088806260d6e018981ef806260c0a018981c3817f20157015d0055c048c015705ff0055c0f6c015706050055c0e3c0c350093827a8024e0842009382168024e053a0093814f8024e038e009382708024e0a06009382878024e0a32009381c08024e08f2009381c18024e04da009381778024e05e2009382128024e09a6009381ea8024e0b6a009380af8024e0156009380728024e0392009382568024e0196009382a18024e01260189830b806260312018b83098062e0be6018b81328062e0762018b824c8062e0bbe018b80eb8062e02a2018b80a48062e0516018b808b8062e0222018b81798062e0a7a018b80d48062e039a059880c4c13d40313042100c4c10b40313029d00c4c0a7c031301c700c4c13840313050300c4c143c0313051900c4c0e040313047900c4c03940313040300c4c0ecc0313050700c4c13f40313052f00c4c0be4031303eb00c4c09d40313017900c4c05dc0313009100c4c13bc0313014900c4c14a40313043f00c4c0544031301b700c4c1b740313063b01794024e09ea0093814e8024e04da009382168024e053e009380e38024e05de009382128024e09a6009381ea8024e0b6a0093804980626084201898270806260a0601898287806260a32018981c08062608f201898201806260766018982838062609fa0189829780626095a018981f5806260312018b83098062e04f2018b80548062e0316018d80c6806ee08fa01bb8296806ee029601bb80dd8096602b6025980a8809660bbe025982f68096604b2026181d1809860946026182ee80bea031304f500c4c1094031304d100c4c134c0313015d00c4c0e0c0313029d00c4c0f540313029f00c4c07240313026d00c4c032c0313054300c4c10b40313042100c4c10cc031303a100c4c0e94031305ed00c4c042c0313015100c4c052c031301890130c048c04c305dd0130c150404c304ef0130c08fc04c304a50130c07ac0b8501ff827a807fe095a01ff803e807fe013201ff804b807fe016601ff805c807fe015a01ff80fe807fe0aea01ff814e807fe053e01ff80e3807fe00a201ff80e4807fe04b601ff80ff8098600be026180728098604120360802fc13d400bf029d002fc017c04c300c10130c055404c305df0130c01940295005f813d8017e04c2005f802f8184a04f704f5013dc0a7404f70063013dc018404f7014b013dc05440bbd005f827a8017e053e005f82018017e053a005f81d98017e0842005f82168017e0a0e005f827f8017e0a62005f802f809ee02a2027b8147809ee0bbe027b82f6809ee09b2027b8004809ee07420430802fc13d400bf029f002fc0a7400bf0031002fc0ecc00bf00cb002fc10b400bf014b002fc052400bf027b002fc019400bf005f0152c049c054b04d30152c177c054b02a10152c019c054b05ad0152c1814054b03db02b440a3e02a2028f80a980a3e0bbe028f82f680a3e00ba028f800280a3e0c0a028f81c3810f204f704f5013dc0a7c04f7029d013dc00c404f703b3013dc032c04f7042d013dc052c04f70149013dc019404f7005f013dc049c04f70177013dc177c04f70617013dc019c04f7056d013dc0f6c0c09026182568098609ea0261814f8098608060261814e8098607660261821080986085a026182838098609fe0261829880986025202618053809860296026183098098602a2026180a9809860bbe026182f68098600ba0261800480986000a026181d0809860c0a0261821880986070e0261826c810f2043f04f5010fc032c043f0543010fc1084043f042d010fc138c043f029f010fc0fac043f029d010fc144c043f0443010fc1464043f0067010fc0544043f0381010fc052c043f0149010fc11e4043f005f010fc049c043f0383010fc1814043f03db032840826053e020981f58082608420209813f8082601ca020980768082601d202098075808260666020981918082606ae0209821280826087e0209826880826094a066e80ffc13d403ff04ad00ffc01f403ff009900ffc025c03ff00b300ffc02e403ff00ad00ffc07f403ff029d00ffc0a7c03ff01c700ffc014403ff026d00ffc032c03ff054300ffc100c03ff03eb00ffc0ecc03ff042d00ffc108403ff025b00ffc0ac403ff04dd00ffc0acc03ff02bd00ffc0ab403ff02ab00ffc064c03ff04f700ffc109403ff048f00ffc0ad403ff052f00ffc134403ff04d300ffc13ec03ff050300ffc143c03ff051900ffc0e0403ff047900ffc0e0c03ff00f500ffc031c03ff015500ffc052c03ff014900ffc017c03ff012700ffc181403ff03db0328403d609ea00f58210803d6085a00f5814f803d6080600f5814e803d6076600f5827b803d60a5e00f5827d803d60a0600f58287803d60a3200f581c0803d608f200f581c1803d608d200f58283803d609fe00f58298803d601ea01ff8190807fe02f201ff8309807fe00c601ff8258807fe029601ff8078807fe02b601ff82f0807fe084e01ff807c807fe0a4601ff8202813b202f3017700bcc05e403ff014900ffc056c03ff05e100ffc109c03ff00f900ffc148c03ff04050276403d609ea00f58210803d6085a00f5814f803d6080600f5814e803d6076600f5827b803d60a5e00f5827d803d60a0600f58287803d60a3200f581c0803d6095a00f58283803d609fe00f58298803d6025200f58053803d602ba00f580a5803d60c2600f580ad803d601e600f58218803d6074a00f582f0803d6084e00f5807c803d60a4600f58202813b201e700cb0079c10b401e703970079c03cc01eb0433007ac178c01eb00f500ffc03e40abd) (ReplayFast.packedGroup 3 0x4f50014c0a740053029f0014c071c005300510014c096c0053003f0014c117c005304590014c009400530029002fc00ac00bf0059002fc0bdc00bf0305002fc0bec00bf00b9034440166095a005980f0801660166005980568017a005700e50015c03b406ad0029827a800a6095a00298012800a6056200298153800a6057a00298247800a6017201e08012c0a7c004b04030012c0a74004b03b30012c1084004b042d0012c141c004b04ff0012c14c4004b02cf0012c14bc004b04fb0012c140c004b050f0012c1464004b03810012c11e4004b04ef0012c00940053002b0014c00a400b30431026e400fe0132003f82ba800fe098e003f803e800fe095a003f827a800fe053a003f814f800fe038e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9382018024e08420093826e8024e057a0093815a8024e05720093815d8024e08c60093801f8024e00be009381518024e099a009380ec8024e045e0093833e8160200bf04d1002fc089c09a5003f8320800fe0476003f82c0800fe0826003f8116800fe085e003f8229800fe0836003f80de800fe042e05b68014c0264005305750014c12b40053) (ReplayFast.packedGroup 0 0x24e053e0093814e8024e0392))))
def a9 : List (Nat × Nat) := [(18,0x1a50700240082021), (20,0x1e00c005702a412008f04001c40dc02f), (21,0xe006701c40a2011), (31,0x4001fe0fd07c83901c20de05f02ec14409f), (44,0x780300100071037014006002f016808002200e), (47,0xd906941fa0f9), (73,0xd284001bc0be054827c12007e03e01e00c0010), (121,0x34a16004001f40f006102a014009e03901b00a004001d), (122,0x15fc2800f5078030015808003a81c40dc06102a014009e03601800b4050020), (188,0xd620f004001e40ea07103701840a805002780e4060020), (260,0x6941fe0e406f033813e07102880e806c011), (271,0xf005b02000e206e02800d806002f016808002200e), (317,0x3c0100071037014007a030016808002200e), (327,0x15502e206e02800c005e02d012808002200e)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3eb0030c035400c3027300384013609ea004d814e80136053e004d80e3801360392004d8256801360806004d8216801360842004d8134801360032004d80108013609f6004d8281801360a1e004d828c8013609d2004d80148013609b2004d80268018601660061805b80186015a0061816280186058e006180f580186084a0061825080186094a04d08026c13d4009b04210026c10b4009b04fb0026c140c009b050f0026c1464009b03810026c11e4009b03830026c11a4009b01290026c0a7c009b03eb0026c005c009b01d50026c1b2c009b01530026c0944009b02b700a5400a6053e00298201800a6053a002981d9800a6084200298216800a60a0e0029827f800a60a620029827b800a6095e0534800bc12b4002f00a7000bc13d4002f0421000bc10b4002f04fb000bc140c002f050f000bc1464002f0381000bc11e4002f0383000bc09bc002f0611000bc04a4002f0299000bc032c002f0543000bc0a7c002f03eb000bc0a54002f044b000bc005c005304d10014c1094005305110014c012c005306070014c054c0053018f0014c053c0053019d0014c05dc005306510014c06140c190009804c800260aea00098014800260012004d822f8013608b204888004c12b4001300290004c066c0013019f0004c0684001301a30004c0a6c001300990004c15d40013007d0004c13d40013029d0004c0a7c001301c70004c0144001301c90004c10840013042d0004c138c0013050b0004c1454001304030004c0ecc001300cb0004c096c001300930004c025c001300ab0004c0024009b037d0026c0c14009b05390026c0dac009b037f0026c00c4009b05450026c136c009b005f0026c11a4009b051f0026c0e0c009b05370026c11e4009b03810026c1464009b050f0026c140c009b04fb0026c14bc009b04f70026c1364009b06a30026c019c009b010d0026c02cc009b00ad0026c0cc4009b0425019f40026095a0009801480026033e000980d08002603460009814d800260132000982ba8002600fa0009827a80026053a0009814f80026038e000980e4800260806000981f5800260842000980048013605f6004d8180801360606004d821f80136007e004d802f801360546004d8266801360d1e004d811781602001304f50004c0264001305750004c00a40013029b0004c01f4001304ad0004c068c001301a10004c067c0013019b0004c024c001300ab0004c025c0013029d0004c0a7c001301c70004c01440013026d0004c10840013042d0004c138c0013050b0004c1454001304030004c0fac001303b30004c032c0013025b0004c00c4001300090026c02cc009b00ad0026c0184009b04d10026c134c009b03b50026c185c009b03210026c136c009b01610026c11a4009b051f0026c0e0c009b04f10026c11e4009b03810026c13ac009b05190026c143c009b050d0026c144c009b05030026c13ec009b052f0026c13dc009b04d90026c1a8c009b00670026c035c009b004d0032c135400cb03f90032c0fdc00cb063d0032c06dc00cb01b90032c113400cb04530032c090400cb021902db40136053e004d820180136053a004d81d9801360842004d82168013608f2004d81c0801360a32004d8287801360a06004d827d801360a5e004d827b8013609b2004d81f58013604b6004d81c280136009a0065826b801960c0a006581f7801960bfa0065831e8019607ba0065831c80196037a0065832280196078e05208030c0a7c00c3029d0030c072400c304030030c0fac00c304210030c0a8c00c3005d0030c0cf400c303370030c0cec00c304cd0030c10fc00c3022f0030c076400c3067d02c040176084a005d803080c9a001304f50004c0a7c0013029d0004c00c4001300990004c15d4001300290004c0a6c0013007d0004c12b4001301a30004c06840013019f0004c066c001300930004c02ac001300970004c131c001301c70004c0144001301c90004c09b4001304030004c032c0013042d0004c10840013025b0004c1a340013005d0004c09d4001300090032c022400cb06170032c134c00cb02a10032c0a8c00cb011d0032c16b400cb02770032c012c00cb04cd0032c181c00cb06430032c019c00cb01530032c177c00cb05ed0032c019402bf025500afc053402bf05d300afc0a2c02bf042f00afc166402bf041900afc074c0b01011d814f80476053a011d8018804760766011d806580476085a011d804a804760aa6011d8219804760cd6011d81d0804760732011d82f6804760ce2011d803380476007a011d830380476009e05688044c0a7c0113029d0044c00c4011303b30044c032c0113042d0044c0594011305550044c10cc0113066b0044c0e84011303990044c17b4011306710044c019c0113003d0044c181c0113004f02b640186065a0061801f80cba00bb0061002ec182c00bb0681002ec031c00bb005d03034002604e60009827a80026053a0009814f80026038e00098028800260392000982018002608420009812d800260112000980048047609a6011d8150804760546011d803c804760c02011d82668047602a6011d808e819020013029f0004c0a74001300310004c0ecc001300cb0004c10b4001303b50004c185c0013055d0004c15540013000900afc00e402bf05df00afc019c0c010061802d8018600c2015f83038057e00ce05de808ec09cc023b04f5008ec0a74023b025b008ec09d4023b0079008ec1804023b0067008ec177c023b05ed008ec0194023b0255008ec0534023b05d3008ec0a2c023b0599008ec0fc40ae100ab814f802ae07d600ab8210802ae04fe00ab8074802ae01d600ab8015802ae087e066e804bc0a7c012f029d004bc0724012f0403004bc0ecc012f00cb004bc10b4012f0421004bc09a4012f02cf004bc0094012f052f004bc13ec012f0503004bc143c012f0519004bc0e04012f0479004bc0e0c012f0469004bc1514012f06cb004bc1b34012f0539004bc00fc012f005f004bc0a8c012f04cd004bc0764012f022f004bc19f40b01) (ReplayFast.packedGroup 3 0x718061817a2009b04ad0026c13d4009b029d0026c0a7c009b01c70026c0144009b01c90026c09b4009b04210026c10b4009b05070026c13fc009b04030026c0ecc009b01290026c029c009b004d0038c018400e300b30038c02dc00e300ad0038c0b1400e302cb0038c14cc00e305350038c0b2400e302c70038c13ec00e304250038c140c00e304d10038c134c00e3050f0038c057400e305190038c0e0400e300650038c0b3400e301eb0038c129409410065827a8019601c6006580a58019602b6006580aa801960c26006580798019608fa006581d2801960bc2006582138019601f20065829180196080a04ec8030c12b400c304f50030c0a7400c3029f0030c071c00c300510030c072400c3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x39826c800e6095a0039805b800e60d5a0039801c8020601860081821e80206072205f08038c0a7c00e304030038c0a7400e303b30038c108400e3042d0038c141c00e304fd0038c14bc00e302990038c0a5400e3044b0038c134400e302a10038c01c4010302ef0040c1094010302f10040c09240103009b0040c030c0be100718356801c60102) (ReplayFast.packedGroup 0 0xe609ee))))
def a10 : List (Nat × Nat) := [(4,0xf006002b815209004781c40dc02f), (11,0x2e883c01c80c005602000fa07903881b809e03e01800bc05a00e), (20,0x57f0d28278082021), (28,0x5a606002000fa05e01b80c005e02b013808003e00e), (38,0x7f83c01bc0ce06002f815c0a904f02000fa07103700bc05a00e), (46,0x1b308003fc1c80de05f02ec14409f03e01e00c0036), (48,0xf0067030015c0a904001f40e203e01780b404000e), (50,0xd625a6078030010007d03c01c40dc06c030815009e03c01b00c0050020), (56,0xd283901800ac04001f40f205e01f00c005802b013808003e00e), (85,0xd284001bc0ce04f81c40a2011)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x510026c1084009b042d0026c141c009b03b30026c096c009b004d002ac015400e302f90038c0b0400e304e10038c13f400e302f70038c02dc00e305030038c14bc00e300190038c143c00e304f70038c146400e304d90038c0e0400e300750038c034400e306070038c180400e30071004dc19640137043d004dc0e4401370395004dc17c4013700d902fa401e6054200798222801e600f2009b821280bba00e304210038c10b400e304e10038c140c00e3050f0038c146400e303810038c11e400e3029f0038c0fac00e3027f0038c038400e300e30038c0bcc00e304b70038c13bc00e3043b032a4015609ea0055814f801560806005581f58015608ea0055823680156053a005580e480156095a0055821080156085a005582838015609fe00558065801560a86005581d98015604b6005580188015600e20055802a8026e0166009b805b8026e015a009b81658026e0a66009b829a8026e0592009b81698026e058a009b81638026e09f6009b827b8026e0476009b82128026e0a06009b826c8026e09a2009b82698026e00be009b82878026e05a2009b828c8026e0702009b823c8026e0706009b803d8026e012a009b80ab8026e02b2009b804c8026e09de009b821d8026e094a009b81738026e0baa009b82558026e0b02009b828d8026e040a009b81498026e0826009b81198026e09ce009b829e8026e09da009b808b8026e0192009b83258026e0a9a009b82fb8026e070e009b8069810f201330479004cc0e0c01330095004cc0554013304ad004cc05e40133009303094025609ea00958065802560a860095814f8025607d600958210802560296009580a480256024e0095808881942012704f50049c0a74012700630049c02940127014b0049c11f40127015b0049c03c4012704270049c1784012705230049c03e4012704050276401ee053e007b81f5801ee0842007b813f801ee01c6007b8277801ee0876007b8252812aa00ab025b002ac12b400ab04f5002ac0a7c00ab03eb002ac100c00ab046d002ac11d400ab0071002ac0a7400ab01c9002ac108400ab042d002ac138c00ab050b002ac145400ab01e1002ac1afc00ab027f002ac01ec00ab00550049c024c012b04d1004ac134c012b03b5004ac0c84012b04db004ac11a4012b051f004ac0e0c012b0479004ac13ac012b00e3004ac13c4012b043b004ac129409550093812d8024e09ea0093814f8024e07d6009382018024e08da0093823a8024e095a009380388024e03c20093835f8024e00f60093814e8024e0062009381d98024e0196009382168024e05420093804980256018e00958303802560c020095802580256009e009581ed802560ad205ac8049c0a840127025b0049c13d40127029f0049c0a74012701c90049c100c012703eb0049c11d4012704ad0049c11b4012700710049c0784012706bf0049c01ec012700550049c033c0127028b0049c00c40127026d0049c0ecc012700cb0049c10b4012706150049c18740127009f0049c09d4012705ad0049c02540127011f0049c10cc012705ff0049c0e84012703990049c0f64012703db0049c19c4012705530049c095c012704290049c0fc4012703ed0049c0fbc012705990049c06cc01270093004cc0cac01330097004cc10940133059b004cc08bc0675009781918025e01c603268049c12f4012704250049c0cb40127024d01974015603c20055835f80156028a0055813f8015609ea0055821080156085a00558271801560a160055828a801560196005582a180156053e005581f580156052a00558088801560112005582688015609a60055822580156076a005580bb8015609b60055830e801560a3e0055802a8024e07060093823c8024e09d6009380718024e09e20093821d8024e049e04aa8044c0a7c0113029d0044c00c4011303b30044c032c0113042d0044c0a84011300810044c031c011306070044c012c0113004f0044c15a40b590081815080206095a0081806580206085a0081830a802060c3a0081804f80206014a00818048802060b5a008182ad80206064a0081821280cd200f700cf003dc12b400f70421003dc10b400f70507003dc13fc00f7029f003dc100c00f703eb003dc0a7400f703b3003dc09cc00f701dd003dc01a400f700c7003dc185400f7061d003dc1a9c00f704b3003dc027c00f7008b003dc14bc00f70535003dc074400f704fb003dc134c00f70503003dc0a8400f7050f003dc01ec010305190040c139c010305e90040c0e04010304e90040c01d4010300fd0040c037c010303670040c0d3c010303630040c09340103043b022b401c609ea0071814f801c607d60071814e801c6076600718065801c6085a00718210801c604d20071800c801c6004200718014801c609f60071826c801c60a0600718287801c60a32007181c0801c609d20071823c801c6070600718234801c60d9a00718127801c605ce0071815b801c6062e0071828d801c6040a00718095801c609ce007180a5801c602fe007180a9801c602b2007180ea801c601660071805b801c6015a0071805e801c6058a00718165801c6058e0071833f801c6084a0071811d801c609a200718269801c60b0200718190801c6052600718119801c6022e00718310801c6076e04ec8026c13d4009b029f0026c100c009b03eb0026c0024009b04750026c11b4009b007d0026c12b4009b029d0026c071c009b00510026c0724009b04210026c10b4009b05070026c0ecc009b025b0026c013400e302f90038c0b0400e304e10038c13f400e302f70038c02dc00e305030038c14bc00e300190038c143c00e304f70038c146400e304d90038c0e0400e304790038c01d400e303830038c034400e304690038c181c00e306010038c09ac00e300710040c1b2c010300390040c0bbc0103022f0040c07640103059b0040c097c010303ef0040c17a4010304d70040c03640103046f0040c0e34010306590040c0bcc010304650040c037c010304ef0040c0bd40103043b0040c094408ad) (ReplayFast.packedGroup 3 0x20b023d401c6053e007181f5801c608420071821d80ada00db029f0036c0fac00db04210036c0d5c00db035f0036c10ec062d0055823b80156016e005580cf8015605360055827a801560196005582a180156053e005581f580156085a005582108015604d20055800c8015600420055805f8015600520055827d8015609b200558281801560a1e0055828c801560702005582748015608f20055815b801560706005582348015603aa005583668015600da005580a980156062e0055817380156040a0055828d8015609ce0055809580156000e005580a680156022606508026c13d4009b029f0026c100c009b03eb0026c0024009b04750026c11b4009b007d0026c12b4009b029d0026c071c009b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6d004dc038401370071004dc0d8c0137036f004dc13bc01370345004dc136c01370479004dc0d6c01370223004dc147c01370381004dc13c401370519004dc143c01370503004dc13ec0137052f004dc13dc013704d9004dc075401370069004dc036c013701a5004dc17a4013705f1004dc025c01370663004dc08bc013701d9004dc14940137) (ReplayFast.packedGroup 1 0x4dc10840137042d004dc138c0137050b004dc14540137029f004dc100c013703eb004dc0a74013703b3004dc09fc0137))))
def a11 : List (Nat × Nat) := [(38,0x3fc1e00de06002b815208f04001c40dc02f), (42,0x1e00de067027812208103881b808203001780b404200e), (54,0x1a508003781a00ce04881f00c004e), (56,0xd284001c20de04881c40a204f), (60,0xd982b007a03901600ac04e025), (61,0xdde1a507f83d41c80de04881c40a204f), (64,0x6cc34a14006002000f203e01b00c005a020), (68,0x3661a506002000f206e03300f806c03001780b404000e), (73,0x35896981e008003c81c40dc06102a014009e04101e80c005a020), (74,0xe0617007802000f2071037014006002d), (75,0x1c00ce05b01c40a2036), (76,0x35896981e00c004001e40ea07103701840a805002780c005a020), (77,0xd284001fe0de06702a412207c03c01c40dc06002880f806002f016808003e00e)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbd8234802f603aa00bd82a2802f60d9a00bd80a9802f6032e00bd829c802f6009a00bd805c802f60d9600bd8129802f6056e00bd8173802f6029600bd80958146a0173050f005cc146401730381005cc11e401730383005cc09bc017304ad005cc13d4017300cb005cc150c0173029f005cc0fac01730421005cc05c401730169005cc05b4017304d3005cc1944017304e5005cc049c01730425005cc053c01730511005cc05d40173009f0308401360206004d82f380136021202ca800bc12b4002f04f5000bc0a7c002f03eb000bc100c002f0009000bc11b4002f000b000bc026c002f0475000bc0a74002f01c7000bc0144002f0421000bc10b4002f0507000bc0ecc002f025b000bc005c009b02c10026c13f4009b02f70026c0c14009b01090026c14bc009b00190026c0344009b06070026c1804009b00390026c0bbc009b01e90026c079c009b01830026c1854009b019902f24005e095a0017804d8005e09ea0017814e8005e053e001780e38005e00a2001780e48005e07d6001782168005e0842001780948005e014e001780308005e04d20017800c8005e0042001780148005e09f60017826c8005e0a06001782878005e0a32001781c08005e09d20017823c8005e002e004d81c18013608d2004d80ea801360d96004d80a980136009a00b980a5802e6042602b6804dc02e4013700b7016a4013609ea004d814f8013607d6004d8210801360876004d8256801360196004d8216801360032004d80148013609f6004d826c801360a06004d8287801360a32004d81c08013609d2004d823c801360706004d8234801360a8a004d829c801360172004d81378013603aa004d83088013602a6004d813a801360296004d80a78013604fe004d80708013601be004d8145801360b2a004d8273801360a36004d810a80136034e004d82e580136043a004d8229801360932004d820481232001700090005c01f4001704ad0005c13d40017029d0005c0a7c001701c70005c01440017042d0005c10840017004d0005c0a6c001701a30005c06840017019f0005c002c013704e1004dc0c0c013702fb004dc0c0401370503004dc017c0137050f004dc0a8c01370519004dc029401370381004dc11a401370383023c4002e095a000b827a8002e053e000b81f58002e0806000b82368002e08ee000b805b8002e033e000b80d08002e0346000b814d8002e08ea000b82108002e085a000b82718002e0a16000b828a8002e053a000b81d98002e04b6000b802a8002e0136000b8005802f6017a00bf81b1802fe09de00bf826d802fe08f200bf81ad802fe0a3e00bf81c0802fe09e200bf828c802fe0a1e00bf8281802fe09f600bf8297802fe09ee00bf826c802fe03aa00bf8034802fe01b600bf82f4802fe0be200bf82fa802fe0bf600bf81c9802fe0716043c805ec13d4017b029f005ec0a74017b0031005ec02dc017b019f005ec0684017b029b005ec0724017b0421005ec10b4017b04e3005ec142c017b0515005ec100c017b03eb005ec0ecc017b00cb005ec10ec017b00bd005fc1344017f04d3005fc12ac017f03b5005fc0c84017f0203005fc0814017f04db005fc11a4017f051f005fc0e0c017f0537005fc11e4017f035b005fc0e04017f0519005fc145c017f051d005fc143c017f067f005fc140c017f00db005fc13ec017f010d005fc14bc017f04f7026c402f609ea00bd814f802f6053a00bd80e4802f6038e00bd814d802f6034600bd80d0802f6033e00bd805b802f6013600bd805e802fe07d600bf8210802fe087600bf8216802fe09c600bf8285802fe0a2a00bf8201802fe076600bf8065802fe054600bf8052802fe08d200bf81c1802fe08f200bf81c0802fe0a3200bf8287802fe0a2600bf8281802fe084a00bf827d802fe0a1a00bf8297802fe009600bf8370802fe069200bf8303802fe09b600bf818b802fe05ce00bf806d802fe06b600bf8102802fe0a2e00bf833f81472014b04f50052c0a7c014b03eb0052c1084014b043b0052c0a74014b01c70052c0724014b06cd0052c1b2c014b00a5005fc1334017f022f005fc0764017f067d02c0402f609ea00bd814f802f607d600bd8210802f6087600bd805b802f6033e00bd80d0802f6053600bd8216802f609c600bd8285802f60a2a00bd814e802f6076600bd8065802f604e600bd805e802fe09a200bf8269802fe095600bf81da802fe064200bf8101802fe040a00bf826d802fe08d200bf81c1802fe08f200bf81ad802fe070200bf828b802fe0a3a00bf8095802fe0cfe00bf806d802fe02b200bf80ee80532017b0273005ec13d4017b029f005ec0fac017b0421005ec10ec017b00b7005ec067c017b01a1005ec0a6c017b042d005ec138c017b050b005ec1454017b0403005ec0a74017b03b3005ec032c017b02a1005ec0a8c017b04cd005ec0294017b0469005ec0e0c017b0479005ec0e04017b0519005ec143c017b0503005ec13ec017b052f005ec13dc017b06e1005ec0d24017b04d9005ec136c017b0317005ec0b9c017b035b005ec0814017b0517005ec19e4017b067f028e4029609ea00a5814f8029607d600a5821080296087600a58201802960d9a00a583658029605ce00a5811d802960baa00a582c0802960bae00a5820980296045a00a582178029608a600a5820d80296042e00a582db8029603be058a8005c096c001704f50005c0a7c001704030005c0fac001704750005c12b4001700b70005c026c0017029d0005c00c4001701c90005c10840017042d0005c138c0017050b0005c1454001700cb0005c150c001703b30005c0d54001704cb0005c13a4001704eb0005c0d5c0017035d0005c0d7c0017006d0005c1364001705190005c11e40017043b0005c0b9c001701b50005c06bc001701b10005c08140017050f0005c0e0c0017034d0005c0d0c001705030005c07540017012b0005c13ec001700c70005c054c0017052f0005c002c014b014d0052c0c8c014b01130052c1284014b01d90052c174c0a79) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x10d029b403260d9a00c9812981b2a0113025b0044c12b40113009b0044c1afc011304f50044c04440113008b0044c031c011306070044c07740113004b0044c09cc011300890064c13440193010502694022e095a008b830e8022e011600c980bb80326010204d2805fc1084017f042d005fc138c017f050b005fc1454017f029f005fc0fac017f0355005fc0b24017f04cb005fc13ac017f0361005fc1364017f0479005fc0e0c017f01d5005fc01a4017f01970080402f6095a00bd804d802f609ea00bd814f802f607d600bd8065802f6085a00bd8210802f604d200bd800c802f6004200bd8014802f609f600bd826c802f60a0600bd8287802f60a3200bd81c0802f609d200bd823c802f60706) (ReplayFast.packedGroup 2 0x67c0a7c019f029d0067c00c4019f04210067c10b4019f04e30067c142c019f05150067c100c019f03b30067c11a4019f03830067c11e4019f03810067c1464019f050f0067c140c019f04fb0067c14bc019f05330067c13dc019f06e10067c1364019f04db0067c0d6c019f051f0067c0344019f))))
def a12 : List (Nat × Nat) := [(5,0x1fe0f006f030015c0a904781c40dc02f), (11,0x3c01bc0c005702a411e08003e81c40dc02f), (38,0x6b10bf027810007f03b01b809e03e), (68,0x3f81e00c0056027811e08003c81c40dc03001780b4050020), (69,0x34a14006002000f206901f00c005a020), (77,0xfe04f010407e02f), (82,0x74108003fc1e00e106f02f81660a904881f00f0060), (92,0x188c2e00f006002000fe07903b81c40dc03e01800bc05a00e), (94,0x7f03c01bc0ce060027812208003e01c40dc03001780b404200e), (95,0x34a0fe0670278100071037013807c03001780b404000e), (100,0x74108083840f8078), (103,0xe801a5072030013c080037013c07c03001780b404000e)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x398028800e607d600398201800e6001200398236800e600160039812d800e604da0039823a800e6050a0039800b800e6089e0039804d800e6009600398160800e6084200398216800e60a0e0039827e800e60032003981d9800e60a5e00398068800e60c0200398303800e6060a0039801c8016e05de005b80f48016e03ce005b80c18016e0c2a005b80cc81792009704ad0025c13d40097029f0025c0fac009704030025c00240097046d0025c002c0097025b0025c09b40097029d0025c071c009700510025c11d4009702850025c005c0097044f0025c026c009704210025c10ec009701c90025c10b4009704e30025c0ecc0097005b0025c02fc009700890025c0784009706bf0025c0184009700cf0025c1b2c009706cd0025c03240097005f0025c01540097050f0025c140c009704fb0025c14bc009705330025c0344009706070025c07740097004b005cc10940a19005b82568016e0136005b827a8016e0196005b82a18016e053e005b81f58016e085a005b82108016e0032005b80148016e09f6005b826c8016e0a06005b82878016e0a32005b81c08016e09d2005b823c8016e0706005b82348016e03aa005b82a28016e01b6005b80a98016e032e005b829c8016e0bce005b82f28016e0172005b83658016e009e005b83668016e0192005b802a8016e0bea005b82fd8016e0292005b81f18016e07b20650802ac09fc00ab00e1002ac037c00ab04e7002ac146c00ab020d002ac086c0b25004f827a8013e0196004f82a18013e053e004f81f58013e0842004f80948013e0302004f80a78013e07ae0650800bc12b4002f04f5000bc1084002f042d000bc141c002f029f000bc100c002f029d000bc0ecc002f0021000bc005c009f02c10027c13f4009f02f70027c0bec009f00b70027c14bc009f00e30027c13dc009f00d10027c1364009f06070027c1804009f06590027c10f4009f03910027c0e54009f05f10027c03640be9001782568005e09ea001780108005e0842001782168005e0a0e0017827f8005e053e001782018005e053a001781d98005e002e004f80598013e016e004f80568013e0596004f82998013e0a6a004f81648013e058a004f81638013e059a004f827d8013e084a004f80718013e0a06004f82688013e09a6004f82878013e0a32004f81c08013e08f2004f804c8013e0706004f82348013e0642004f80948013e014e0064800bc12b4002f04f5000bc0084002f0421000bc10b4002f04e3000bc142c002f0515000bc0a7c002f0403000bc0a74002f03b3000bc0784002f00170027c038c009f04ef0027c0d8c009f02cd0027c11e4009f04db0027c0e04009f051f0027c1464009f04f10027c143c009f026f0027c140c009f06150027c13ec009f005b0027c14bc009f00d103034005e0842001782168005e09c6001782858005e0a2a0017814f8005e0806001781f58005e053a001781d98005e0592001782658005e09d2001782758005e09b20017828c8005e08f2001782878005e0706001782818005e03aa0017827d8005e0a5e00d08005c13d40017029f0005c100c001703eb0005c0024001704750005c11b4001704ad0005c0a74001701c70005c0144001704210005c10b4001704e30005c142c001705150005c0ecc001700cb0005c096c0017000b000bc026c002f00170027c0a6c009f04770027c0684009f019f0027c066c009f04890027c0c14009f05390027c0dac009f03610027c0dfc009f037d0027c10ec009f00310027c0154009f05450027c136c009f00710027c098c009f02e70027c11a4009f02050027c0d4c009f03830027c0d2c009f012b0027c0d6c009f067f0027c0364009f00db0027c0564009f05e90027c17c4009f06070027c1804009f014d0027c0e24009f03910027c013c017b0113021a4005e095a0017827a8005e053e001781f58005e0806001780048005e08da001780058005e01360017823a8005e053a001780e38005e00a2001780e48005e04da001782108005e085a001782838005e07660017812d8005e002e00bd805e8035605f200d581608035609c200d5827e8035605ee00d5818280356060600d58084803560a0600d5829780356003200d582878035601a200d5828c803560c0e00d5830080356070200d5806a803c6060200f1802f803c601ae00f18061803c603320100806bc185401af0079030e4035609ea00d5814f8035607d600d5820180356001200d5823680356095a00d5814e80356038e00d5821080356085a00d582838035604da00d580e48035600a200d5800580356002e00d5805e8035609fa00d5800c80356060600d581828035608ea00d5817b80356013600d5806b8035601aa00f1807180bea01ab0421006ac10b401ab04e1006ac140c01ab050f006ac146401ab0381006ac0a7c01ab0403006ac0a7401ab03b3006ac141c01ab04fd006ac14bc01ab03eb006ac10ec01ab0071006ac088401a900d7827a8035e053e00d782018035e053a00d781d98035e038e00d782108035e085a00d782838035e09fa00d782978035e09ee00d7826c8035e07d600d780048035e08da00d782568035e003200d781828035e08ea00d7817b8035e058200d780848035e013600d780288035e04da00d780658035e04b600d781a88035e048e00d78124807a201ab02f9006ac12b401ab027f006ac038401ab0595006ac0bcc01ab0207006ac083c01ab04ed006ac14a401ab016b006ac024401ab0103006ac06640c3900bd8256802f609ea00bd814f802f607d600bd8201802f608da00bd804d802f608ea00bd8210802f6085a00bd8271802f60a1600bd828a802f6053a00bd81d9802f6019600bd812d802f6017a00d580f080356017e00d5804480356019e00d58071803560a8a00d5829c8035601a600d581b180356059a00d582778035609b600d580848035608f200d5828f80356070200d58278803560a3200d58137803560a1e00d5830a803560a0600d5802d8035609f600d58303803560a5e00d08069c032400e1) (ReplayFast.packedGroup 4 0x12e016e004b82108012e085a004b82718012e0a16004b828a8012e053e004b82018012e07d6004b814e8012e0766004b80108012e09de004b81b18012e06ae004b823c8012e09b6004b81c08012e0a3e004b828c8012e09e2004b82878012e0a06004b827d8012e0a5e004b827b8012e09b2004b80ea8012e00d2004b806d8012e0bd2004b82f88012e0cc6004b82928012e080a004b82908012e0022004b8330811f20073000b001cc0a14007304f5001cc0a7c00730403001cc0fac00730009001cc11d40073046d001cc12b40073029d001cc071c00730051001cc09b400730421001cc10b400730507001cc0ecc0073025b001cc005c0073044f001cc026c0073004b001cc0be4007302c1001cc1384007304fd001cc0c1400730503001cc14bc00730019001cc143c007300d1001cc146400730607001cc180400730381001cc11e400730383001cc11a400730039002dc1b3400b70061002dc035c00b7005b0044c017c0601006180618018603320100802dc13d400b7029f002dc0fac00b70403002dc002400b7046d002dc12b400b7029d002dc071c00b70421002dc10b400b70507002dc012c00b704fd002dc006400b703b3002dc14bc00b7000b002dc096c00b7026d002dc014400b70475002dc0a1400b70017002dc113c00b70305002dc0bdc00b7009b002dc08a400b7024900f4400e6095a0039827a800e6053a0039814f800e6038e))
def a13 : List (Nat × Nat) := [(5,0xf006f030015c0a904781c40dc02f), (11,0x1e00e0067030015809e04001c40dc05e01800bc05000e), (28,0xf006002b815208f04001c40dc02f), (37,0x34a0e006702780e206e030017808203001780b403e00e), (39,0x38185c01e008003f81f40f607703881b806002d), (42,0x65f08003f41f20e105001c40a204f), (48,0xd6214104001fc0dc05401f008003e00e), (105,0xe821a5070837812207c03c01c40a204f)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1581d9800560a5e0015818880056038e001581768005600fa00158028800560392001581368005604b60015800a800e60aea00398187800e600f60039803a800e60072005381898014e0132005381908014e02520053805380192007304f5001cc0a7c0073029d001cc07240073030f001cc10840073042d001cc14140073050f001cc146400730381001cc11e40073007b001cc0e0c00730469001cc0c44007301c7001cc0bb400730403001cc0fac007303b3001cc032c0073043b001cc1294007304a1001cc12ac007301eb001cc080c00730205001cc0c840073030d001cc0c2c00730095001cc05640cfd0015827a80056084200158216800560a0a00158287800560a32001581c08005608f2001581c18005608d20015814f8005608060015814e800560766001582848005609f6001582978005608e20015826c8005607d60015812d8005608ea0015821c8005605520015825080056094a001581898005601da001583518005602a20015820f80056012a0015809480c82001704f50005c10840017042d0005c0024001705090005c13ec001704ad0005c0064001702c30005c14140017050f0005c1464001703810005c0a7c001704030005c0a74001703b30005c14bc001703110005c071c001702ed0005c0144001700cb0005c096c0017000b000ac0a14002b0451000ac113c002b030f000ac0c4c002b00e3000ac00e4002b0135000ac0c64002b031b000ac017c002b004b000ac043c002b00c3000ac0374002b0155000ac178c002b05e1000ac17a4002b05f5000ac17ec002b0149000ac0f0c002b00cd000ac0f640845000b827a8002e0842000b82168002e0012000b82848002e09f6000b82568002e0032000b81618002e0a0a000b82878002e0a32000b81c08002e053e000b82018002e053a000b81d98002e0a5e000b81888002e038e000b81768002e00fa000b80288002e07d6000b80658002e04b6000b80058005608ea001581878005600ea0015800a8014e0626005380718014e026a0053818d8014e00720053818c8014e00be005380258014e021e005380618014e01ba005380aa8014e0bc6005382f08014e0bd2005382fa8014e0bf6005380a48014e0786005380668014e07b204228025c12b4009706150025c12cc0097009f0025c0c1c009704250184400e601c60039803a800e6095a00398049800e601ce0614800ac0c3c002b04f5000ac1084002b042d000ac1424002b04fb000ac12b4002b0019000ac1414002b050f000ac1464002b0381000ac11e4002b0383000ac11a4002b029d000ac0a7c002b01c7000ac0bb4002b0051000ac0a1c002b0015001cc0c6400730251001cc01c400730135001cc0c6c007300a5001cc0a8c00bd0015827a80056053e001581f58005608420015821d80056058600158216800560a0a00158287800560a32001581c0800560622001581878005600ea0015823c8005607060015814e80056038e0015817680056095a001580288005607660015806580056002a0039818d800e6049e00398038800e6062e00398173800e6012a00398102800e6061a003980ac800e60cfe030a800ac0b0c002b04f5000ac1084002b042d000ac1414002b050f000ac1464002b0381000ac0c44002b0075000ac1424002b04fb000ac12b4002b0019000ac11e4002b0383000ac11c4002b04d9000ac0a7c002b029d000ac071c002b02ed000ac00c4002b0051000ac0724002b00cb000ac150c002b0135000ac04a4002b00a7000ac0384002b0615000ac0c2c002b00c3000ac0374002b0155000ac17a4002b05f1000ac0674002b025f000ac198c002b053d000ac13b4002b01f3000ac081c002b023102e74002e09ea000b82108002e085a000b80048002e0a12000b827d8002e095a000b800c8002e053e000b82018002e053a000b81d98002e0a5e000b82388002e09b2000b80e38002e05da000b803e8002e00a2000b812d8002e0552000b82ba8002e0016001581898005601da0015813d800560d460015806081852001704f50005c0a7c0017029d0005c0724001704030005c10e4001704210005c10b4001705090005c13ec001704ad0005c0064001700cb0005c14140017050f0005c1464001703810005c11e4001703830005c11a4001705450005c071c001702ed0005c0144001703eb0005c0044001705270005c04d4001700a70005c002c002b027f000ac03a4002b00eb000ac1854002b0319000ac0c34002b030b000ac0644002b0251000ac1954002b06c302e14004608720011831780046049e001182e180046046e0011811c80046085e001181188114a001704f50005c10840017042d0005c1424001704fb0005c12b4001700190005c0b0c001705050005c143c001705190005c0e04001704790005c0e0c001704710005c13640017029f0005c0a74001701c70005c0bb4001700310005c0c44001700510005c0724001700cb0005c150c001703eb0005c04d4001701290005c029c0017027f0005c03a4001700eb0005c18540017030d0005c0c2c001701550005c053c001701110005c19440017053d0005c07c4001705cd0005c16cc0017027d0005c07dc001704d50005c148c001700050005c014c0017001502a440026095a0009827a80026053a0009814f80026038e00098028800260392000982018002607d60009812d800260012000b82368002e08ea000b8005800460072001180d18004608ee001180cd800460022004b81828012e089e02fa8008c02dc002302850008c10840023042d0008c138c0023050b0008c14540023029f0008c100c0023029d0008c0ecc002300cb0008c00c40023004b0008c113c002305390008c0dac002303610008c1514002304db0008c11a40023051f0008c0e0c002305370008c11e4002303810008c14640023050f0008c140c002304fb0008c14bc002300190008c13dc002304d90008c0434002300690008c036c002305e90008c17c4002306630008c1494002304050008c148400230011002dc198408f9) (ReplayFast.packedGroup 4 0x2e09ea000b82108002e085a000b80048002e0a0a000b82878002e0a32000b81c08002e08f2000b81c18002e053e000b82018002e053a000b81d98002e0a12000b827d8002e0a5e000b82388002e09b2000b80e38002e05da000b80188002e00fa000b82568002e00a2000b80e48002e0196000b82a18002e07d6000b812d8002e0016001582308005608da0015822f80056061e0015815480056059e001580728005604f600158351800560182001580a8800560c2a0015830980056012a001580a580056010a0015818c80056024e0015809480056060e00158117800560a820015818d80056046e0015812681602001704f50005c10840017042d0005c0024001705050005c143c001705190005c0e04001704790005c0e0c001704690005c0a7c001704030005c0a74001703b30005c1424001704fb0005c14bc001703110005c071c001702ed0005c12b4001700510005c09b4001702c30005c00640017000b000ac02d4002b0491000ac1344002b04d3000ac005400730451001cc113c0073030f001cc0c4c007300e3001cc026400730321001cc04a4007300a700324005609ea0015821080056085a00158004800560a0a0015816180056095a00158005800560922001582698005609a20015805a80056060e00158057800560612001582848005609f60015800c800560a1e0015828c8005607020015823c8005607060015823480056053e0015820180056053a))
def a14 : List (Nat × Nat) := [(4,0x78030015c0a904781c40dc02f), (5,0xff078030015c0a904782000e206e), (8,0x7f83f41c80e106f033c17c0a2), (37,0x169836614006002b810003e01800b805a020)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd8179800360022000d82938003608aa000d80068020e0d96008381288020e041a008381318020e0446008382ce8020e0942008383608168200cb01470032c054400cb015500e7400360842000d82168003609c2000d8281800360a1e000d828c800360702000d8269800360542000d814f800360806000d814e800360766000d82838003609fa000d82978003605f2000d82568003600a6000d80be800360186000d80c88003600b6000d8054800360496000d823e80036084a000d80488003605de000d82ec800360c3e000d8006801960772006582f4801960bde00658276801960796006582028148a00b70625002dc183400b70297002dc0f1400b705c5002dc148c00b70293002dc101400b70623002dc13b400b703bb002dc0edc0bd1005382568014e085a0053830a8014e037e0053830e8014e0152005380488156a001700090005c04dc001701310005c0a440017007d0005c12b4001704f50005c0a740017029f0005c071c001700510005c0724001704210005c10b4001704e30005c142c001705150005c032c001705430005c100c001703eb0005c0ecc0017025b0005c00c4001706950005c08940017056d0005c0e0c001704750005c1144001704790005c01ac001703810005c14640017050f0005c140c001704fb0005c14bc001705330005c13dc001706e10005c02dc001704dd0005c136c0017051f0005c14dc001700150005c002c00a706cb0029c00e400a706170029c1b3400a704d30029c093400a702a30029c170c00a704a10029c08ec099900398210800e6085a00398271800e60a160039828a800e6053e00398201800e6053a003981d9800e607060039823c800e607020039828c800e60a1e00398281800e609f600398297800e60dc20039826d800e60a3e0039827b800e609b200398256800e6025200398053800e60c2a00398060800e603220039836e800e60d460039828e800e604fe00398076800e609e200398128800e6041a003982e1800e60b120039814b800e60506060e8005c0024001701310005c04dc001704f50005c0a7c0017029d0005c0724001700310005c10840017042d0005c138c0017050b0005c1454001704030005c0ecc001703eb0005c032c001705430005c1a54001703830005c11e4001703810005c14640017050f0005c140c001704fb0005c14bc001706e10005c136c0017051f0005c14dc001700150005c0894001704750005c13dc001704dd0005c1364001704ad0005c14cc001700b70005c01ac001704510005c01f4001701c70005c01440017025b0005c002c007306cd001cc0044007304f1001cc03b4007306a3001cc030400730151001cc18540073008b001cc018c028d0015829f800560816053a8005c0a54001704f50005c0a7c001704030005c0fac001704210005c10b4001704e30005c142c001705150005c00240017029d0005c0724001700310005c0894001704750005c0ecc001700cb0005c150c001706950005c0e0c001704790005c0e04001705190005c143c001705030005c13ec0017052f0005c13dc001704dd0005c1364001704ad0005c14cc001700b70005c01ac001704510005c04c4001701370005c15a40017056b0005c0a44001701c70005c01440017026d0005c096c001702990005c029c0017044b0005c1854001704d10005c05f4001700c30005c0304001701910005c0a84001702a30005c1b74001706a30005c09fc001701430005c03b40017000b000ac005400730273001cc1094007306b5001cc0a5c0d3d0015825680056014e001580948005605320015827a800560842001582168005609c600158285800560a2a0015814f8005608060015814e8005607660015823c8005607020015828c800560a1e001582818005609f600158297800560dc20015826d8005609ee0015826e800560a660015805b8005600d6001581f580056099a0015835580056052e00158120800560c1e001581e081482001702a10005c12b4001704f50005c0a7c001704030005c0a74001703b30005c10840017042d0005c143c001705030005c13ec001705330005c02dc001705e90005c17c40017000b000ac020c002b0667000ac0034002b064f000ac0a040c31000b81508002e095a000b827a8002e053e000b82018002e053a000b81d98002e0842000b82168002e0a1e000b82818002e09f6000b82998002e016e000b82718002e07d6000b80658002e0a26000b82d68002e084a000b804e81ad20013007d0004c13d40013029f0004c0a74001301c90004c12b4001304030004c0fac0013042d0004c1084001300090005c14140017050f0005c1464001703810005c11e4001703830005c11a40017000b000ac0a6c002b01a3000ac0684002b019f000ac066c002b0313000ac0c64002b031b000ac0c74002b044f000ac0044002b005f000ac0a8c002b00a5000ac15d4002b043f000ac00fc002b0577000ac0764002b022f000ac19f40b01000b827a8002e0196000b82108002e085a000b80048002e0a0a000b82878002e0a32000b81c08002e08f2000b81c18002e08d2000b82a28002e053e000b82018002e053a000b81d98002e0a12000b827d8002e0a5e000b82388002e09b2000b80e38002e05da000b82568002e00a2000b81f58002e04b6000b8005800560a720015800a800e608c200398236800e6061e00398154800e6059e00398072800e604f600398351800e60182003980a8800e60c2a0039804a800e602960039824e800e601620039818c800e6025200398184800e60636003982128017a002b04f5000ac032c002b0421000ac10b4002b0009000ac1414002b050f000ac1464002b0381000ac11e4002b0383000ac11a4002b0545000ac002c002b0539000ac0a7c002b0403000ac0a74002b03b3000ac1424002b04fb000ac14bc002b0311000ac071c002b02ed000ac12b4002b0051000ac096c002b02c3000ac0064002b00bb000ac0184002b0615000ac12cc002b004b000ac027c002b04d1000ac048409a5) (ReplayFast.packedGroup 3 0x4210006c10b4001b04e30006c142c001b05150006c032c001b029f0006c0a74001b03050006c0dac001b01950006c00c4001b04db0006c14dc0a3d000b80048002e027a000b809b8002e0262000b81488002e00fa000b82568002e09ea000b814e8002e053e000b80e38002e00a2000b80e48002e04da000b82108002e085a000b82838002e0806000b81f58002e0766000b80658002e04b6000b8005800360582000d82708003609fa000d817b800360d6e000d805b800360a06000d8297800360032000d823a8003608a2000d81ea8003607a2000d81e9800360a1e000d8153800360a32000d81c08003608f2000d81c18003608d2000d82a28003600ca000d813f8003601da000d80758003609de))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb82308002e08a2000b8005802260536008980d080226033e008982e1802260b3a0089825080226010a00898266802260546008982698022607aa008982b68185a010b023b0042c08fc010b04370042c08ac085d0083809e8020e0842008382168020e09c6008382858020e0a2a0083814f8020e053a008381128020e006202f68006c04ec001b) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xb827a8002e053a000b814f8002e038e000b80e48002e095a000b82018002e07d6000b81d98002e0196000b82168002e0842000b80988002e026e000b80068002e0106) (ReplayFast.packedGroup 0 0x2e0012000b81488002e00fa))))))
def a15 : List (Nat × Nat) := [(4,0x3c01800ae054823c0e206e), (5,0x3c01800ae054823c0e202f), (6,0x6941fc0e405601c40de02f), (10,0x3a01c5c0d4066), (28,0xe041a507f83e41dc0de06002f815808003e81c407c030016808002200e), (41,0x2d306942800c004001f40f205401f00cc060020), (45,0x35885f02f011e07f83b81bc0be04001f40f207403601a00a803e01e008003e00e), (50,0x5a6078030010007103601a00a003e018008002200e), (65,0x6941c80ce05601c40de02f), (66,0xff07d83dc1c80bb05102040e2041)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f1000ec015c003b05b3026a4006e09ea001b814f8006e053a001b82568006e00e6001b80058006e00fa001b80e58006e0806001b81d98006e0842001b82168006e0a0e001b827f8006e0a62001b80658006e0a86001b81f58006e04b6001b81348006e0062001b827d8006e0a02001b82818006e005e001b82878006e0a32001b81c08006e08f2001b81c18006e08d2001b800d8007604ce001d82308007608da001d822f8007609d2001d8012800760046001d80488007602a6001d800e8009e0d96002781288009e056e002781318009e02920027824f8009e022a0027808d8009e0a7a002782738009e0816002781008009e0a82002780928146a004704f90011c1364004704df0011c008c004f00270218401be09ea006f814f801be053a006f8017801be0196006f82a1801be0292006f824f801be022a006f8091801be0a7a006f820581502003b04ad000ec023c003b0119000ec13d4003b0025000ec09a4003b017b000ec054c003b042b000ec0524003b00e5000ec05040651001b827a8006e0842001b82168006e095a001b80188006e09f6001b82818006e0a1e001b828c8006e0702001b823c8006e0706001b814f8006e053a001b80178006e04d2001b80398006e0196001b82a18006e0806001b81f58006e04b6001b80108006e00d6001b80148006e08ea001b826c8006e09d2001b80488006e02de001b800d80076003a006e8048c181c012306010048c00d4012300370048c10f40123053d0048c015c0123040b02a0401f6095a007d814f801f60806007d814e801f60766007d8210801f604b6007d82d2801f60926007d8267801f605ae007d8207801f60a5e007d8018801f609b2007d8268801f60066007d8059801f6015a007d8177801f6084a02f08019c12b40067002d0019c031c006704c10019c1874006702f10019c021c006704250177400b60cda002d8300800b605e2002d8019800b6084a02ee8005c12b4001700730005c13d40017029f0005c100c001703eb0005c10840017029d0005c096c001702710005c00b4001705a50005c124c001704cf0005c11fc0017040d0005c10440017050f0005c1464001703810005c11e4001703830005c002c00fb04e9003ec195c00fb0031003ec016400fb01e1003ec137400fb00b7003ec11b4057d0031814f800c608060031814e800c6076600318297800c607d60031800c800c608da02ce8005c1364001704f50005c0a7c001704030005c0a74001703b30005c14bc001704ad0005c01cc001703eb0005c096c001704750005c11840017006b0005c1374001705330005c02dc001701d50005c09bc001700670005c1854001701db030e40026095a0009827a800260196000982a180026053e000981f580026085a0009821080026053a000980e38002600fa000980048002e0522000b8005800c605da00318282800c60a1e0031828c800c607020031823c800c6070600318234800c6025e00318187800c600c60031818e800c608a200318018802460536009180d1802460342009180cf802460b3a0091836c80c4a00c700cb0031c150c00c7029f0031c0fac00c704210031c04b400c701330328400c600160031827a800c6053e003181f5800c608060031814e800c6038e00318176800c6001200318065800c60a8600318210800c6085a00318282800c60a1e0031828c800c607020031823c800c6070600318097800c6061e00318230800c6058600318234800c60a8a00318148800c600fa003180e4800c6095a00318228800c600c60031818c800c6011200318293800c600620091805780246016a00918248802460612009181838024609a20091825080246045e0091811a802460b8a0091811f802460482009182178024608a6009180fa80246039a059e8044c0a7c011304030044c10840113005f0044c0934011302a30044c170c011304a10044c08ec0999006380058018e09ea0063814f8018e07d60063814e8018e038e006381768018e0012006380658018e0a86006382108018e085a006382828018e0a1e0063828c8018e07020063823c8018e0706006380978018e061e006382288018e0806006382308018e0586006382568018e08ea006380358018e0552006381d98018e0a120063827d8018e0a5e006382388018e09b2006381888018e05220063803e8018e00a2006380e48018e04b60063814a8018e00c60089805a802260922008981838022609a2008982508022608960089825280226048600898189802260b8a00898076802260466008983518022609da008980858022601f6008980778178200c7000b0031c13d400c7029f0031c0fac00c7029d0031c071c00c702ed0031c002400c700cb0031c150c00c704210031c10b400c705050031c143c00c705190031c0e0400c704790031c0e0c00c7012f0031c0c3c00c704510031c12b400c704030031c118400c704750031c01ac00c702a90031c0ecc00c705090031c13ec00c7052f0031c11c400c704d90031c01f400c700510031c072400c7025b0031c00c400c7031b0031c004400c703130031c03b400c706a30031c030400c706150031c022c00c700630032400c6053e003181f5800c605da00318065800c60a8600318210800c6085a00318282800c60a1e0031828c800c607020031823c800c6070600318097800c6061e00318228800c6095a00318201800c608c20031823a800c600d600318154800c6053a003181d9800c60a120031827d800c60a5e00318238800c609b200318148800c600a20031812d800c6025200318053800c60c2a00318060800c6018a0031836e800c60d4600318185800c604fe00318076800c601d200318189800c6061a00318002800c6051200318217800c603f2003182e6800c607e6003180f7800c6085200318229800c607ee0031810a800c6047a05b68002c0a7c000b029d0002c00c4000b02910002c032c000b05430002c0fac000b04210002c1944000b053d0002c0f84000b01f10002c180c000b05b30002c001409a9) (ReplayFast.packedGroup 3 0x1d8039800760196001d800e8009e05d6002780088009e05ca002780768009e06a2002783438009e02720027830a8009e0c3a002781248009e0292002780a58009e00fe0027816d8009e02c60027816c8009e084a04d2800ec0a54003b06e1000ec12b4003b0073000ec13d4003b00cb000ec1084003b029d000ec0a64003b044b000ec1344003b02a1000ec014c003b00c1000ec031c003b0155000ec0d44003b06d3000ec09fc003b001d0013c0f44004f03d300a740076095a001d8039800760c02001d8303800760196001d821680076053a001d82da8007600ee001d800e8009e09020027801e8009e0b5a0027825a810f2003b00cb000ec150c003b029f000ec0fac003b053d000ec1adc003b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3d81a8800f60272003d830a800f60d92003d80a4800f60296003d8051800f6045e003d81e7800f60246003d816d800f60b8a003d811f81502004f04510013c10e4004f027f0013c03b4004f02e50013c0944004f05c30013c1674004f04a70013c02840b99001d827b8007609ba001d82288007609ea001d814f800760806001d821c80076095a) (ReplayFast.packedGroup 1 0x1d827b8007609ba001d82288007609ea001d814f800760806001d821c80076095a001d8039800760196001d82a180076003a003d8174800f60112003d8175800f6004e))))
def a16 : List (Nat × Nat) := [(2,0x381955034a12c07203781a00cf06481bc0d806601e00c005a011), (4,0x1e00c005702a411e071), (5,0xf006002a011e08003881b805e02d), (13,0x3fc1e00c0054023c10007103700f805e021), (14,0xe065a62aa03fc1e00e4067830017c0ae054024010007103700f805e02c014008003e00e), (17,0x5a82aa8240082021), (19,0x3fc1f20e406782f81500a20388144050011), (22,0x155036612e05601b807c03001780b005200e), (24,0x5d00d2823c082021), (25,0xb4c5540d9830015808003700f806002f01600a404000e), (49,0xe061a503f81c40de02d), (55,0x1c0c2e00f007202000fa0710370140060029), (62,0x34a0c005602a011e08003700c005e02c), (68,0xd283fc1fa0f907703901bc0be), (72,0x3a11c0caa812e07201b80c803e01800bc05200e)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x47807f8011e01ee006c8022c12b4008b00730022c1084008b042d0022c141c008b029f0022c100c008b03eb0022c0a74008b03b30022c11fc008b05010022c0b8c008b02bf0022c0b84008b050f0022c14bc008b05190022c0e04008b00750022c0344008b06070022c1804008b00370022c09fc008b00e30022c0384008b00df0022c0b94008b02dd0022c0b7c008b043b0022c06ac008b04830022c1214008b04990022c083c008b044f02ca400de0cb20037821e800de072a003781c8800de0bea0037806c817c2003b0009000ec006c003b04f5000ec0a7c003b029d000ec12b4003b0073000ec002c003b007d000ec072c003b00cb000ec150c003b0421000ec10b4003b0507000ec100c003b03eb000ec0ecc003b025b000ec11d4003b0439000ec1144003b0003000ec0074006f04d9001bc13dc006f052f001bc13ec006f0501001bc140c006f002f001bc143c006f0519001bc0e04006f0479001bc0e0c006f0047001bc031c006f0155001bc181c006f0601001bc00dc008b0045002bc14f400af014f002bc102c00af03df02a04011e0842004782168011e053e004782018011e053a004781d98011e09ee004782978011e09f6004782818011e0a1e0047828c8011e07020047823c8011e0706004782348011e0a0e004782808011e095a0047827f8011e0a620047830a8011e0c3a004783638011e011e004780468011e0942004783658011e0862004781268011e015206cc800ec1144003b04f5000ec0a7c003b0403000ec10e4003b04ad000ec01cc003b029d000ec0ecc003b0421000ec10b4003b0507000ec13fc003b0531000ec032c003b0543000ec0074008f04fb0023c1404008f05030023c00bc008f050f0023c1464008f03810023c11e4008f03830023c11a4008f00910023c031c008f01530023c1854008f061d0023c1b1c008f008f0023c0124008f008d0023c1284008f06cb0023c0524008f024d0023c0944008f06cd0023c13bc008f00a90023c03b4008f0431026e4007608a2001d827a80076053e001d8201800760872001d82568007600e6001d821080076085a001d8271800760a16001d828a80076053a001d81d9800760a5e001d82998007609ee001d83708007609ba001d826d800760a3e001d800e8011e07060047823c8011e07020047828c8011e0a1e0047823f8011e00860047830e8011e007a004780208011e008e005782788015e0c02005780768015e00ce06748021c0304008700c70021c181c008706010021c00d400870043002bc10f400af038f02f5400f60a1e003d823f800f6095a003d8210800f6085a003d8271800f6053e003d8201800f60c2a003d830e800f6010e003d8046800f60a26003d823e800f60942003d8054812e2003b04f7000ec1374003b04ad000ec01cc003b04f5000ec032c003b0543000ec0a7c003b029d000ec0074007b002f001ec0244007b0067001ec031c007b0615001ec1874007b0047001ec0234007b05eb001ec0ec408f9) (ReplayFast.packedGroup 3 0x478061817c2005f04f50017c0a7c005f029d0017c00bc008f04ad0023c01cc008f00cb0023c150c008f042d0023c1084008f04690023c0244008f00c70023c054c008f061d0023c023c008f00490023c1b2c008f01490023c09fc008f0047002bc13ec00af0503002bc143c00af0519002bc0e0400af04e9002bc11e400af00e3002bc13bc00af025100384011e095a004780638011e0c3a004780478011e0d96004780468011e010e0047830a8011e00d20047814f8011e08060047814e8011e0766004780658011e085a004782978011e0a66004783708011e01a2004782608011e08fa004781d38011e0152004782f78011e0d9a004781de8011e00be004781268011e0542004782d68011e0ac6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x50f0020c14bc00830503027d400d6084200358216800d609c600358285800d60a2a0035814f800d608060035814e800d607660035823c800d6070200358275800d60a3200358287800d60a060035827d800d60a5e00358299800d60dc20035826d800d606b600358068800d60c0e00358300800d6006a004180208011e087a0047830e8011e0722) (ReplayFast.packedGroup 0 0x20c0124008301490020c038c008304e90020c0b24008305190020c03440083))))
def a17 : List (Nat × Nat) := [(14,0x7f83c019e0c0057027811e08003881b807c02f), (23,0xe0655407f83c01c80de067030013c09104001c40dc03e01780a404000e), (26,0xddc5540d2833818009e04001b807c03001780a404000e), (27,0x15500dc05e028013c07c02b013808003e00e), (30,0x32f169834a14007f83b81c80e106f030017c0a804000f8060020), (32,0x2e012f07803381800b4051027810007103701840bc03e01c80d0060029012808804000e), (33,0x155028206e01f00c005e029012808002200e), (34,0xaa81a507f83381800ad054027812208003881b807c02f01600a004000e)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<884 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<884 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<884 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<884 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<884 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<884 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<884 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<884 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<884 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<884 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<884 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<884 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<884 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<884 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<884 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<884 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<884 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<884 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<884 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<884 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<884 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<884 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<884 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<884 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<884 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<884 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<884 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<884 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<884 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<884 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<884 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<884 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<884 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<884 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<884 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<884 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<884 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<884 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<884 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<884 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<884 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<884 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<884 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<884 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<884 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<884 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<884 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<884 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<884 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<884 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<884 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<884 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<884 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<884 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 37, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<884 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<3493) : outRef i%2≠0 → outRef i/2<884 ∧ newAt (outRef i/2)=i := by
  by_cases he0_27 : i<1728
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
    · by_cases he13_20 : i<1280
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
      · by_cases he20_23 : i<1472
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
            · have h := routePg26 ⟨i-1664,by omega⟩
              rw [show 1664+(i-1664)=i by omega] at h
              exact h
  · by_cases he27_41 : i<2624
    · by_cases he27_34 : i<2176
      · by_cases he27_30 : i<1920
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
            · have h := routePg33 ⟨i-2112,by omega⟩
              rw [show 2112+(i-2112)=i by omega] at h
              exact h
      · by_cases he34_37 : i<2368
        · by_cases he34_35 : i<2240
          · have h := routePg34 ⟨i-2176,by omega⟩
            rw [show 2176+(i-2176)=i by omega] at h
            exact h
          · by_cases he35_36 : i<2304
            · have h := routePg35 ⟨i-2240,by omega⟩
              rw [show 2240+(i-2240)=i by omega] at h
              exact h
            · have h := routePg36 ⟨i-2304,by omega⟩
              rw [show 2304+(i-2304)=i by omega] at h
              exact h
        · by_cases he37_39 : i<2496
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
            · have h := routePg40 ⟨i-2560,by omega⟩
              rw [show 2560+(i-2560)=i by omega] at h
              exact h
    · by_cases he41_48 : i<3072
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
      · by_cases he48_51 : i<3264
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
            · have h := routePg54 ⟨i-3456,by omega⟩
              rw [show 3456+(i-3456)=i by omega] at h
              exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<3493 → wantedMask (newAt (0+i.val))=get4 s18 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<3493 → wantedMask (newAt (64+i.val))=get4 s18 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<3493 → wantedMask (newAt (128+i.val))=get4 s18 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<3493 → wantedMask (newAt (192+i.val))=get4 s18 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<3493 → wantedMask (newAt (256+i.val))=get4 s18 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<3493 → wantedMask (newAt (320+i.val))=get4 s18 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<3493 → wantedMask (newAt (384+i.val))=get4 s18 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<3493 → wantedMask (newAt (448+i.val))=get4 s18 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<3493 → wantedMask (newAt (512+i.val))=get4 s18 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<3493 → wantedMask (newAt (576+i.val))=get4 s18 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<3493 → wantedMask (newAt (640+i.val))=get4 s18 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<3493 → wantedMask (newAt (704+i.val))=get4 s18 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<3493 → wantedMask (newAt (768+i.val))=get4 s18 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 52, newAt (832+i.val)<3493 → wantedMask (newAt (832+i.val))=get4 s18 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<884) : newAt i<3493 → wantedMask (newAt i)=get4 s18 i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
