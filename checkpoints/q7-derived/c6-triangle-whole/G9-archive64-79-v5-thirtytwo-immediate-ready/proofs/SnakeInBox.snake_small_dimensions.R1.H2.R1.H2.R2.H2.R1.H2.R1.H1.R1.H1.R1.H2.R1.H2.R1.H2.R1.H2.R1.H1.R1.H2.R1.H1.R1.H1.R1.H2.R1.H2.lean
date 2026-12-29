import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
  let v : Nat := (if page < 7 then (if page < 3 then (if page < 1 then 0x31c360031435c0d6c0c20d68ae301800840b7431301240480c500470c380460c340450c302e70b882a6060418006181852b840d302fc20302e8ae0016c04006ec03a2b28ab801500d1015c03602dc0f003b00e8039c0a802980a5028807901f807a01d8075009c0250088021008001d else (if page < 2 then 0x2dacae9019404f0138527148804b148051f2c34ae80a242a00a8c4c00f243c70f203ca12ac22608a822508a43942da41fa07e446e079834707941e90d18b6806b41ca10203ec0644190065433e063c33d0e381940e34b5c2d24b1b2b94abc04581170c08118047011b04640d70ba82e8 else 0xf483cf0f505bb0f403d616f43d30f546810e603970e70bd52dcc35319a834b0d2434d1554bd42f04b722d44306163060407c01f307b85502f44b6e06bc5ce069419f06981a0153054b068c5861520bca2ef8b9a2db4aeb2b0011e047c1230484b6c2ba80dc0338565158c0ca1588561)) else (if page < 5 then (if page < 4 then 0x238c8e21dc88ff1cbc29608747bf21d07bb077076a210476620cc8271e2c06801a8750139c4e813ac63e13a44ec18fc4f019046ab13a84ed19004f119086ac13c86431ab46eb2f64b7712d04b2188c6841b446f3126049c1264476182066d1b3c45611685f7115cc092f34b740f7468f else 0x24d897b21fc93525e846511a0466119c863219c9242188980248898f21949212650444111444711189792140977213c9760f8c83220ac91b20a882e250082d2454919246093f24f83c10ef09410e187e623cc7e523c47e423c08ef23b43550d5893024683371e5c8eb23a479523a08e4) else (if page < 6 then 0x287c7d215ec57c15fc57d15f8a101f3ca152810a0115005411508544150c7a21e8479e27b49ec1de49f41dd49ee13904e313884e113808b625884fe22ec96312e44bc2554958264c95426b895612904a5129888f224c945223898422489ab224494326bc489123848c122848b25f0880 else 0x25a86b11ad86b925ac6bb25b4a3c28bc67a19ec9492538a28253494c2898a832a1c670198865f198092724aca0b29bc92929dc65418f063a18e463822f48be2268a242260a54183086e281c86c29045ee170c5c420f483720d8a0320e883928809fe20f083b28a8a0027fca1e2850a21))) else (if page < 10 then (if page < 8 then 0x1447101c3c70e1c3470c271c9ca27209cd1c087001bfc6fe26f09bf26f49c02974a5f2a2c9b326d4a5826c89b4295c9b62964a881ba46e81b9c6e61b949a226949a626a0a4f2a009982668a46265c999291499b291ca7c1b4898829d06a71a986a51a906a31ab86b425986b01ad4967 else (if page < 9 then 0x914244090424008f423a08d826408d415109602f33074c162a546ce2a446a927404e625c440023842dc1c687121c106f41bb46db1a5868519e466f197864418b0624185c60a17e85da164c56d156452f13204b3127c47711703fb0f603a00da431e0ac0234085c1f5074414a034008d else 0x17c05f308901ba03200c002a47033314c6d3304cc031a0cbe19c4c6432ec655318464632d463d32cc60d32c45ef3164cae16b8cac160ccaa151cca61394ca43288c9e3270c9a30dc2bb30bc266324421f0774c8a05f4c2232240a03084c880064c200958000094024d093024b0928246)) else (if page < 12 then (if page < 11 then 0x24489f929e0a7629cca7929c4a6e221ca192218a5628608852954a17294c85827e0857291085629089f62900a4315748941f887e1223088a1f7c87621d487307f01fe21a07931e488602178790210c84221001b106c81b506d085b1f007b51eb07571d4875914b82fb15a421515a05f5 else 0x1a745bf232c8d512344dd245c8d723508ca30681131ce49b0265450322c801c1b8c8b420944de26dc7491e989701d2c451019c9c51afc6ee1bbc6d423588cc0ff03fd248c4db231cc7231b89922624c17276ca7532a0c8c24f4a1c24f0a1b2a1893b2868a842a0891427ec91327e8a7b) else (if page < 13 then 0x49473a16e0c2e1cd4728317cc2d1b2cc4f315cc553148c5b17b0c5d17705fd17f061c28fcc293098a2d17f861a29887271cb872325f46ca307836b1b7c8c813644d704cc70823346f81bdc70704108ce00386fc04dc192094439b0e7c6530d44a9c1c9023e1a7c98c23486a0231869e else 0xcc7090824e090c4d21b84239093c238095c2531cdc26509502551c8498a1bec7361af863516e407432e09b8306c11d233c4d8133c8d12340136))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 7 then (if page < 3 then (if page < 1 then 0x33746b612e4cdd3374cdd3374cdd3374cdd33744e51d44cdd3374cdd3374cdd3374cdd0340cdd33743851844cdd041ccdd1950cdd0bfccdd13a01b206c4a5e1fcccdd191c73b000025d1d1814a1ad4726044c6bf0414756090444d048024413ac4e609704e209784e30484260095825f else (if page < 2 then 0x3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd0c3435e13dccdd3374cdd3374cdd124ccdd3374cdd0650cdd33746bb3374cdd07989e03374cdd3374cdd3374cdd else 0x3374cdd3374cdd3374cdd3374cdd0f94cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd1c90cdd0c2ccdd3374cdd3374cdd3374cdd3374cdd3374cdd0478cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd)) else (if page < 5 then (if page < 4 then 0x3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd33747283374cdd337466d3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd33743433374cdd3374cdd else 0x3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd1560cdd3374cdd3374cdd3374cdd) else (if page < 6 then 0x3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd else 0x3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd))) else (if page < 10 then (if page < 8 then 0x3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd33747153374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd else (if page < 9 then 0x3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd else 0x3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd)) else (if page < 12 then (if page < 11 then 0x3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd else 0x3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd) else (if page < 13 then 0x3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd else 0x3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd3374cdd))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 7 then (if page < 3 then (if page < 1 then (0x1ac07602b005eb01d80bc057d80bc05600bd603b01680af580bc05a02bbc05a02b005f602f01680ae521119402a00d003801800a404c008d202901280271014809c04bf80dc05e027ce037013801f380bc04e007ce037017809f7017809c00f9c06e029013ee029013801f380bc052027bc052027003ee02f014809e940ca029012d280b405202581030810404384042019008c101080640238404201d008c101080740231d088c7013805c01e008003a01a0065b01d806c0176c07601d00df601d00d802e321118c02600b0038010006402c008ae03700b801eb80dc032017dc032017003c4421711083c40120050018004401c00c004440120050018008002200e006440120050018008002200e0044f017803c00f3c05e00f005cd016807401b3405a011006cd00e804401b6807402200d9a01d006802e6804401a00bb402200d005c2811404a015006801c00c005e20290088026480a403200992029008802648064022009a4032011004c9014802400f24032009003c9008802400f48044012007c804401200783021808c02600b0038010007,0xca90c7b0c4d0c200bf20bc40b970b6a0b540af00ac20a950a680a3a0a0c09de09b109830956092808fb08ce089f08700841081307e507b707890773070f06e106b306860670060c05de05b00583056d055704f3048f042b03fd03cf03a103730345031802ea02bc028f022b01fe01d001a201740147011900eb00bd009000640000) else (if page < 2 then (0x52425f49088d2019006802c014009204600467027811c00f5c09e047003e702b813c08f9c0ae049023cf024811c00f9c09e049023d7027812408f4108cd0422340060010407c03c01c00c00410204101c80860408203d010c081fc08203ffe03f01b80bff01d80dc05f0407e037017c101f80ec05f0207d02080f6080f405a01dfa03d01d8077d01d80b403b0407a03b00ec101e80ec05b3b097ce817407a01f00f007603200d4e817407a01f00f007602a00d4081e4082039820390148067c80e406e029e406e02900cc101c80dc03304072037014cdc25f3605b01d807c03801b809802ddc06e03300bd980ec06e033810388104063c4062029008c101880a40230406202d008f101880bc053880bc0520118203101780a7880c405e02dc405e02d008c101880bc05b2f096cbc2532f08ecbc2232f083cb80dc03e01800bc0540260074b815c03e01800bc0540260074b815c06e01f00c005e02a0134b815c06e01800bc0540260074b815c06e01f00c005e02a0074b815c06e01f00c005e0260074b815c06e01f00bc0540260074b015806c01e00c005a02a0066d01680ac04b880b4056025,0xd370d210d0b0ca70c790c4b0c1d0bef0bc10b930b650b4f0b390ad50aa60a770a480a1a09ed09bf099109620934090608d908ab087d08670803079f07700742071406e706b9068b0675061105e305b405850557052904fb04cd04a004720444041703e903d303bd03a70391037b031702b3024f01eb0187012300bf005b002d0000) else (0xfe06f02780bf7819c09e02ffe06f03380bff81bc0ce04fde06b02780bff81bc0d602ffe06f035813f881bc0ce02fe206f03580be040fa071036f1036813405bb40d604d016f103681ac05b6b0a7dac25f6a07501e80dc06c03581280550207903881a7c81a4092029d206702480a7881a40ce029e20690338126ce14fb38526ce12fb384a6cc0e603b01b80d0067023009be81740b604d8103c81840b3e40b204900cf902c815c033640ae04900ce102c815c093570a7d5c25f5606b01d80bc05802b811802d0207103081478814409a011a204d02480470814409e011a204f02480478814409e049c205102781268813c09a011c205102781368813c09a049a785369e149a784ee9e12fa784469e107a703380bc050027812808c00ea703380dc050027812808c00ea703380dc05e028013c09400ea703380dc05e028013c08c00ea684be9a111a603300d805c028013409400cd604f025802f5816c09e04bd605b026812e7813409600bd604f026812ed813c09a04b,0xbb40b860b580b2a0afc0ace0aa00a720a440a1609e709b9098b095d0947093108cd089e08700842081407e607d007ba07a4078e072a06fc06cd069f06710643061505ff05e905850556052804fa04cc049e04700442041403e603b803a2038c03760360034a033402d0026c020801a4018e0178011400e600b8008a005c002e0000))) else (if page < 5 then (if page < 4 then (0xb9054829c14b620a905382979c16e0a7043f382bc1520a7e405a02b01500a505102130014209e04e0260120020dc05e028013a09a04600736c17609b045ed82ec13a09bdb04e826c117b00b8050026412c08800c6b82dc12e087d705b826412fae09904b821fc41a20b1048f08344142091d1058824411350098048022410c0840046402a0120089043021001152091044821e040e2061020c081e40c20418103c81c4083020790388186040fa061020c081f40e20418103e81c40c30207d03c8106040fa079030c081f40f20718103f81840830207f0388106040fe071030c081fc0f20418103f81e40c30207f03c81c6040fe07d020c081fc0fa0618103f81f40e30207f03e81e6fe14fbf84befc0fe03f81e80ec06e02f00fa040fa07501ec081f40ea05d8103e81d40db0207d03d81d6040fe07d03dfb035816c077fc0f606b01dfd03d816c0770207903a80e6040f207502cc081e40ea0698103c81dc0ebdc0ce05701bff03b819c06ffc0ee06702bf903b815c06f710b5dc429b71097dc01e007103701b00d00500184081fc0e206f,0xc900c610c320c030bd40b7e0b280ad20aa30a740a4509ef09c0099109620933090408d5087f082907fa07cb079c076d073e070f06e006b106820653062405f505c6059705680539050a04db04ac047d044e0438042203be038f03600331030202d302a502770249021a01eb01bc018d015f0131010300d500bf00a90093002f0000) else (0x17e0bb05982afec17a0bb059de82ec16609bbd05d82cc1577e0bd05d82cf001720b605a02a0130038f806002e416c0b404c00e3e01720b605a02a0130038f806002e41680a804c00e3e41720a904cfc8304172099f906082e4153820b90548267e41820b905afc82e416e0a9f906082e416f820b905b8267041720b7054ff83dc17e0b7be05c02dc1640a604b00dbd81700b7059029812c036f605f02e016e0a604b00dbd817c0b7059029812c036f705f82dc1677e0b7059825fdc1720b7059dc82dc166097bf05c82dc167e00b105702b0150090018788304162091f105882a4123e20c105882a7041620a9048f882c415a091f106082c415b820b10568247041620ad054f882c415e0a9c105882bc153e20b105782b7041620af056f702f81600af055029805ddc0be05802bc14c08e0177883b41620adec05e02c015a0aa04600b3b415a0a5046f682f415a0a5bd056829411bda0b10568296c415a0a5046de82c415a0a5ed05682ac14b620ad0558297a815c0ac055828811402aea05d02b01560a204500abac1760ad055e082e41620a9e805c02c01520a604400a3a41520a5044f482e41520a5e905882a414b620a90528226e41620a9052f482a414e0a5,0xe090dda0dab0d7c0d4d0d1e0cc80c720c1c0bc60b970b680b390b0a0adb0aac0a7d0a4e0a1f09f0099a094408ee08980869083a080b07dc07ad0757072806f906ca069b066c063d060e05df05b005810552052304cd0477044803f203c3039403650336030702d802a9027a022401ce019f0170011a00eb00bc008d005e002f0000)) else (if page < 6 then (0x7083741a20cdec06e034019a0ca0620233701a00cd065031011804cec06803341940c40460133b01b80d0066832811804cec06e03341940c40460133b01b80d0066831011804ced0688334197d60db065822fac1b60cf065f883a41a20c9e106c8344193b00d006483181880880247403401920c60620220091d00d806483181880880247403601a00c90630220091d00d80680324188088024748344192089d90688324113a20c90638227a41a20c9063ec83441920c7e706b831c10fce0d7067831f5c1920c7043f3835c1920c780030417c0bc05c02c00810006082f81780b80500102000c105f02f01600a00204001820be05c02c01400408003041780b80580280081820bd05882870417e0b9058e082fc17a041c105f82f4143820bf05e82c70017e0ba05b02b813c03efe06002fc1740ae04f00fbfc17e0b7057ff830417e0afff06082fc16f820bf05b82bffc1820bf05de082fc1760afc005e82e81680ac04e00f3f017a0ba05a02b013803cfc06002f41680ac04e00f3f417a0ad04efe830417a09dfd06082f415b820bd0568277f41820bd05afe82f417609dfd06082f4177820bd05d82770417a0bb056ff83ec17e0bbbe05e02ec1640aa04d00ebe817c0bc05d82c813403afa05f02f01760aa04d00ebe81780bb05902a813403afa05f02ec1640aa04d00ebec17e0bb059df82ec16609b,0xfbb0f8c0f360ee00e8a0e340dde0d880d590d2a0cfb0ccc0c9d0c470bf10b9b0b450aef0ac00a910a620a330a0409d509a60977094808f1089a084307ec079507660737070806d906aa065405fe05cf05a005710542051304e4048e043803e203b303840355032602f702c80299026a023b020c01b60160010a00b4005e002f0000) else (0x1e20ed07482c7c41de0b1038f883bc1a2071f107783a40e3e20ef07482c7c41de0ed038f883bc1da0b1f107783b41a3fe0ef073833fc01da0ea072033015806cfc07683a81c80cc05601b3f41da0cd056fe83c41da0adfd07883b419bfa0ed07582b7c41da0eb056f883b41d60cdfd07883b41d7fe0fb07783afe81dc0ec075832815406af807803a41cc0e405401a3c01d20e60720320150068f807483981c80c805401a3e41d20c9054fc83c41d20a9f907883a4193f20f10748397c41d20e7054fc83c41d20e7f607703a01ce0c6053019a000e106f03701b00d00304001c20de06e03601400608003841bc0dc06802800c10007083781b00d00500183841b20d1050f083741a20a1fd070837413bfa0e106e8337841ba0db04efe83841ba0dbfa06f03701b60ca04d016be41c20d904cfc83841b20c9e106c835c133f20e106c835fd81bc0d806b831812c056e006883381980c80480143c01a20ce0660320120050f10708344123e20d10648247841a20c9048f883841a20c9f10688334123c20d10668247c41c20d1066f8834419a0c9f1068833c123c20d10678247c41c20d1067f8834419e0c9e1068833c193e20d10678337bc1a20cf065f883b41a20cd,0xe0d0dde0daf0d800d510d220cf30cc40c950c660c100bba0b8b0b5c0b2d0afe0acf0aa00a710a4209ec0996094008ea08bb088c085d082e07ff07d0077a072306cc0675061e05ef05c0059105620533050404ae047f0450042103f2039c034602f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000)))) else (if page < 10 then (if page < 8 then (0x21c00f0007f83e81ec0ee06f01fa000ff07d03d81dc0be03f4001fe0fa07b037817c07e8003fc1f40ee06f02f80fd0007f83d81dc0de05f01fbfc1ee0df05fff83dc1de0bfff07d837c17ffe0fb07b82fe000fd07d03d01d80dc03e4001fa0fa07a037017807c8003f41f40ec06e02f00f90007e83d01d80dc05e01f3f41ea0dd05efe83d41da0bdfd07d837417bfa0fb07682f7f41f60ed06efe83ec1ea0ddfd07d83d41dbfe0fb06d82effc1f60eb05dff83ec1d60dbfd07d836c177fa0fb07582eff41f60eb06dff83f41f60bbff07e83ec1b7fe0fd07d83ae000f907b03d01d00d803c4001f20f607a03a01700788003e41ec0f406c02e00f10007c83d81d00d805c01e2000f907a03a01b00b803c7c83d41b20b9f907a83a4173f20f707482e7e41ee0f505cfc83dc1ea0d9f907b83d41d3fe0f706b82dffc1ee0e705bff83dc1ce0d7f907b835c16ff20f707382dfe41ee0e706bff83e41ee0b7ff07c83dc1affe0f907b839ff41f20f503afe83e41ea0b5fd07c83d41cb0007883b81d80e806801c2000f107703b01d00b00384001e20ee07603401600708003c41dc0e806802c00e10007883b01d00d005801c3c41a20b1038f883a41a2071f10748344163e20ed05881c7c41da0d1038f883b41a20b1,0xe9e0e890e320ddb0d840d2d0cd60ca70c780c490c1a0bc30b6c0b150abe0a8f0a600a310a0209d309a409750946091708e808b9088a085b082c07fd07ce0777072006c90672061b05ec05bd058e055f0530050104d204a304740445041603e703b80389035a032b02fc02cd0276021f01c80171011a00eb00bc008d005e002f0000) else (if page < 9 then (0x19009e024007b0013c04000f5d027807401eb604f00d803d5c09e017007ab013c02c00f54027805001ea304f007a7804601e9e04800780213c08500f7a82cc14a0750198097e01c1e006c8349f507a7d40e9f10787c40e1c1060704081b30596cc065a505269404901040ff81fff40fbf607bf903cfb81dfbc0dfda06deb035f481a79c0cfc2061df02fee81776c0b7b2059d702be881473409b9604bc9024e3811efc07f7a03dbb01ddc80e6dc06f62031af017d680b6ac0574e027a1010ce80766c037320199700bc7803e2c01712009,0x6850656062705f805c9059a056b053c051a04f804c904a7045e04480425040f03f903e303cd03b703a1038b0375035f03490333031e030902f402df02ca02b502a0028b02760261024c02370222020d01f801e301ce01b901a4018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000) else (0x5f02c815ed815ee808403b0806402f2c05600b9601b005d600d005cf80fc03e77e3b5f6a3aa89cfab1d0faa1d07a11cb44d7d08e5f3503a80d5cb8e32267e587199981cc066e30703132cc80e4032702377cc00e00306ee36dcb40da02d6da363cac0d602b6c63588957581a764e067013b4e1a264c06601334419d64806401232f192e4006001032518df1b188f0717eefd179ef3174ee916f44471102880456f0b4e21f87813c01eb4c59387013801c860130018ad0555840120010aa853f105d542a0c1408a005540295881e9f14ae06043001a950817f813c07e00f7c02780f001e9e039807bc013c07000f7002780c001e9e02a807b3813c04e00f66027809801e,0x81b07fa07e607c507a5078407630743071f070706e206ca06b2068d06750651062c061405f005cb05a7058f056b0553052f051704f304ce04b60492047a0456043e041a040203de03c603ae0396037e03660341031d02f802d402bc02980274025c0238021301fb01d701b2019a0176015e012f010000de00af0080005e002f0000))) else (if page < 12 then (if page < 11 then (0x1d20e7053f4839c18fee0e9073f783a41cfea0ed072f5839fac1cbce0e5fb06d826fec1b60cbdf06d826fec1be0dbdf06d832f741b609bfb06e836f741b60cbdf06e836fdc1ae097f706b831f7c1ae097f706f835f641ae097f706c835f641ae0c7df06c835f6c1afd40da067032c11404add05e82777413a08dbd04e82377414209dbd05082768413a08ddd04e826ef413a09ba104e826ee813c09c04d8228035b40ba04f026c11401ad905c826764132089b904c822764142099b9050826684132089d904c825ee4132097a104c825ed813c09804b821802dac09e04c025c10c016d605b027813009700b6b02d813c097043005a741339609b045d5823c1173608d045e3822410f2e089043c5821fb819c08fd40ca025f605b025df02d806ef816c097dc0be057,0x93d091b08f908d708b50893087e086908540832081007ee07cc07aa0788076607440722070006de06bc069a067806560634061205fd05b405920570054e052c050a04e804c604a40482043903f003ce03ac038a036803460324030202e002be0275022c01e3019a018501630141011f00fd00db00c600a500840063004200210000) else (0x2000fd07883b81a00ad04881c26a13301fc0de04fff077839015e0a2ff077839019e0a2ff07e83041760aa04d00ea000ff06082dc1600a905001034a0ad054ff83c41de0e40517883bc1c80cf0517883bc1c80af0517d03801b2a703380e406e02f01500a004f026812404400e8101090007f83f41ec0de06082ee000ff07d03e41bc0c105be941820418003841b80d70680282b80dc04601f00c005e02600b00380100078003e41ec0f107083241700788003ec1c20db0680282000fd07883841ae0cd0500246000c105e02dc1600a00204001fa0f40760370179cc0ae054029c144086ea05d02b81560a20456f835c17c0b805b82cb9819c0c8063821b6603b01bd20190079034015c0a004f0248022000ff07883ac1bc0db05f4e4072fc07d83a81b40ba03d7f03ec1d40da05d01ebf81ee0e606b02d80edd40e6072028ae816c0b4059828ad81680b305100cae81680b305100ca000f907a03c41b00b8054c001820be05c02c013a040c105f82d01660af05177f13ef57139ecc1760b7d282d7e01a4e806c03401920c60627003640e5ce865fafc569fb07582afec1d60cbef07582afbc1d60cbfb07783afb41d60abed075832fec1da0ebef07683afdc1ce0a7f7073831fbc1ce0a7ef073831fdc1de0e7,0xe9a0e360df80dbc0d800d2a0cc60ca30c670c2b0bef0bcc0b340b1d0ac60a6f0a4c0a020978091408ca0866080f07c5077c073306ea06ae068b061a05c305ac0563051a04d104a20466042a03ee0397034002f702df02c702a4028e0278022f020c01f401dc01ba0198017601540132011000ee00cc00aa00880066004400220000)) else (if page < 13 then (0xa7033019006e02f016c0a004f00757f111887c109b1c0c205f027e22111887ff41c20dd06c82d01090007083781b60d006082d0130084dde261b4c21dfc07a8390168074c96241d3a24fd1224dcea249d8e257d8e05a02b6db12dca8054f806c835819009802c7003641ac0c804c0163f01c00dd06d02700b9b40d6b24219ad0211ff06f833fe01c00d906402600b1f80dd06d033013805cff070837ed01380980427083041680a10426082d01420910427e03e01ea0e405a7c03d41c80b403a5bd0f85602040fc07c038010406202c8003e41ec0e806b82a4132078ff05f82d01660af0514001b20c105f02e01680b00420102000ff07e03e41b20c105a02c015809c0420102aa00bc02200fe004001fe0fd07c83d81e20d806082d014407eff06082fc1680b30514001fe0fd07a03c41bc0db05102740f90007f83f41f20f7078837c1660a204e81f2000ff07e83e41dc0de06e036c1680b305282880fd5504382180880140060029010004401d0007f83f41f40f907883b81c20de05d82cc1455500140068003fc1fa0f4070836c17807caa852b027804401f550a5612e03700f806e03001780a80230007d03d01d80bc04f01f003dd08e060b4052828810806a03300b66407202d014a0a204200b7a11c640d40669702b80e206701f00dc06002f0157d41fa0f9e105a0284122084a904f01bc09e02f00f4001e20ee06803341920b005101c3e01ee0e606b02dbc41d40e9064828a000f107703b01820b905481c3c41da0e6056828a000fd07883b81c80d005802a4144070,0x11d41163113110ff10da1091102010080ff00fb40f9c0f840f6c0f540f3c0f170eff0ee80e9f0e560e0d0df80de00dc80da60d5d0d140cf20cc30c870c4b0c0f0bd30bbb0b580af40aab0a3a09a2097008d8088f0811078606e1066105c905a4054005010481041d03aa0352032002af028c025002070196015a011e00ba007e0000) else (0x38417e0b104f02040fe07803880c003d0007f03841b009e04e81f00f0071037010003dc209e04c82040fe07100f4001c20bd04f01f00f0071020007a000fd07c83601820bd05a02b01520a205002100f80780204001f20e706c02e016e0a903c78036c15c09e04080ac03dfe0fd07d036c1940bb0550278134081038807bfc1e00de06d82b813c06c01d80dc05601efb078036c15c09e040807bc01b60af04f02040fc01ee40660314109a5072827803d0007e03d81dc0ea05f02e813c07e00f4001f40ee07082f813c07e00f6782bc14408f0426230d982d7661a507e83e81d80dc05e02d00f9c80c806282134a0f1038ff83841b80d006082800c1b1c0fe05f027d5402780bc01e009e807038003f41f40f407602f2640e006ca9c071030817809e046017803b800fd07c830417a0b605a028b8010007c83dc1c20d906082f816c0b405102100813004001fa0f506f03601820b4054829412c08403001030787001680a2c1e1b305a028a2304f013c02200f,0xb960b190a810a2b09ba08fb0897084107aa072006ca0674064506150597053304f704d204610432040f03b903870348033002e602c2025e01fa015500a20070003e0000)))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<865 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<3271 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank) i else 0x200000000800200004000000281020000000000000001000040000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<3272 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<3272 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<3272 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<3272 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<3272 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<3272 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<3272 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<3272 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<3272 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<3272 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<3272 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<3272 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<3272 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 33, refAt (832+i.val)<3272 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<865) : refAt i<3272 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<3272, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<865) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<3272, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<865
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x167821c8059e091e016783258059e0cee0167819e8059e06620167832b8059e08e20167814a8059e07c6016781ef8059e08f6016782318059e02ce018b81fc8062e0d4a018b81d68062e06f6018b823c8062e08be018b82e48062e08ce05ea80b3c0af402cf062f00b3c116402cf045702f54023e08d6008f83238023e0302008f82478023e0c96008f821c8023e089e008f82428023e0cbe008f82378023e08e2008f82568023e0952008f833c8023e096e008f825c8023e097a008f82cf8023e0982008f82628023e0992008f82658023e099e008f82698023e09ae008f83328023e0cd6008f82458023e0b86008f82d58023e09d6008f82728023e0682008f834c8023e05d2008f823f8023e011e0167814e8059e052a0167814f8059e08ea016783248059e065a016782998059e0652016782988059e091a0167832b8059e099a016780e98059e02be016781e38059e08b2016780b38062e07f2018b81fe8062e0846018b81588062e055e018b83178062e0572018b82218062e06f6018b823b8062e08f2018b822b8062e0d6a018b80518062e031601b382d0806ce0d1e01b38232806ce0bf201b3826d806ce08a201b38229806ce098e01b38270806ce00a601b380fb806ce01da01b380c4806ce09ba01b38031806ce0c2601b380a8805320313057900c4c161404190167822c8059e0872016782358059e0c8e016782478059e0c96016781a08059e0c92016781948059e0cae016782988059e0a66016781968059e08ea0167834c8059e05d2016782388059e02ce0189835280626055e01898317806260572018983048062608ae018982b8806260b12018982bd8062608ca018982288062608a60189802980626041a01f680b3c10cc02cf042d00b3c11ac02cf047100b3c0dec02cf058100b3c0fc402cf045f00b3c0b1402cf05a500b3c114c02cf06a900b3c1a7402cf05bb00b3c17e402cf01f700b3c165402cf058b00b3c08fc02cf032f00b3c0c8402cf040b00b3c14dc02cf051300b3c10ac05e9008f82278023e0872008f82358023e0c8e008f80c08023e091e008f83258023e0682008f82258023e08e2008f80478059e02ce018982a9806260cae0189831080626078e018981f3806260d4a018982bb806260b02018982c5816ea02cf043900b3c11ac02cf064700b3c123c02cf064b00b3c0d0402cf069900b3c0ba402cf042d00b3c11c402cf03f500b3c0fe402cf05e500b3c0dec02cf03c700b3c117c02cf065700b3c169402cf032900b3c114c02cf06a900b3c178402cf064900b3c1a7402cf05f900b3c0b2402cf02c700b3c103402cf020f00b3c07dc02cf021f00b3c087402cf023900b3c07cc02cf032100b3c102c02cf053500b3c145c02cf042b017a4023e089e008f821c8023e08d6008f83238023e0302008f82478023e0c96008f81a08023e0d32008f81748023e08fe008f82168023e090a008f832f8023e08de008f82388023e095a008f82548023e0cf2008f825b8023e0972008f825e8023e0b3e008f82608023e098a008f82648023e0996008f82678023e09a6008f826b8023e0cc2008f83358023e0916008f82e18023e0b56008f82758023e0846008f81588023e055e008f81558023e0c5e008f823b8023e08f2008f823d8023e08ae008f80d98023e0cae008f82688023e064e008f81948023e0aa2008f82a98023e091a008f80e98023e02be008f822c8023e08ca008f82d08023e0d1e008f82f58023e08a6008f834d8023e09b6008f82308023e08be008f826f8023e0332008f831f8023e09ce008f82558023e094e008f832a8023e0946008f80b78023e0382008f82dd8023e09c6008f821d8023e033e008f803e8023e011e016781618059e04e2016781048059e03fe016782f98059e068a0167823a8059e06de016780518059e02ce0189826380626030601898084806260312016080e0c112c038303c500e0c0f9c0383058b01fe4023e0832008f834d8023e08ee008f82358023e08de008f82388023e095a008f82548023e0cfa008f82ce8023e0ca6008f82508023e0bce008f82488023e00fa008f8047807060be601c1811f8070608ea01c1824f8070602ce01c1830e80706030a01828047c11dc011f04730047c004c011f00570047c023c0383009b0037406e6040e01b980fe80d1202df016f00dcc05c40c2901b38238806ce0c5e01b3822b806ce055601b3823d806ce055e01b3823c806ce056201b3823b806ce084601b3821c806ce08d601b38323806ce0c9601b381a0806ce0d3201b38174806ce086201b38225806ce090a01b3832f806ce08de01b38256806ce095201b3833c806ce096e01b3825c806ce097a01b382cf806ce098201b38262806ce099201b38265806ce099e01b38269806ce09ae01b3833e806ce0b3a01b38329806ce094201b38245806ce0b8601b382d5806ce09d601b382a6806ce0c4201b381e3806ce07ce01b38220806ce070601b382bb806ce0d6201b3822f806ce08ce01b382d2806ce0c7e01b38347806ce0bd601b38229806ce0bc201b38255806ce09b601b38308806ce0ce201b3832e806ce0a3201b38299806ce094a01b38161806ce083201b3810f806ce08ea01b380fb806ce01a201b3811f806ce093e01b3800f806ce0c6601b38042806ce013a01b38045806ce0c2601b380b7818520303044f00c0c122c030305c300c0c12140303065f00c0c11bc0303047100c0c12b4030304a900c0c19e4030304b700c0c12e4030304bd00c0c167c030304c100c0c1314030304c900c0c132c030304cf00c0c134c030304d700c0c1a4c030304e900c0c13b4030304ef00c0c16b40303046b00c0c1134030301c100c0c06e40303018100d9c06cc0d770459035dc11f40d77048d035dc13c40d770611035dc17ac0d770457035dc1a840d770647035dc1aec0d7b06bd035fc19240d7f0337035fc1afc0d8303270360c195c0d8303b90360c0b240d8306c1016140ee6077206c3813081b0e07d206c381e7816e20d8304190360c06e40d81) (ReplayFast.packedGroup 4 0x46f00a9c11c402a704ad00a9c12a402a7067900a9c12dc02a704b900a9c12f402a7059f00a9c130402a704c500a9c132402a704cb00a9c133c02a704d300a9c19cc02a704d700a9c19ac02a7066700a9c19f402a7059d00a9c128402a7048b00a9c170c02a705ab00a9c13ac02a7044500a9c0e7c02a703ad00a9c0ea402a7055b00a9c157402a7048d00a9c11e402a701d300a9c057c02a7045900a9c062c02a7042300a9c0ac402a7062f00a9c11dc02a7045700a9c168402a7068f00a9c17ac02a7046500a9c1aac02a705bb00a9c136c02a7046300a9c118402a7045300a9c1a6c02a7043f00a9c05bc02a7019700a9c066402a7068700a9c07dc02a7061500a9c11cc02a7035700a9c018c02a700a900a9c06cc02a702c300a9c14bc02a7020f00a9c109c02a7009b00a9c11b402a7030d00a9c131c02a700ef00a9c053402a70153015cc0544057300fb015cc1a540111009b83198026e0022009b80448026e0136006e8107c0b8c097d01b38211806ce081201b38329806ce094201b3815f806ce047201b380f5806ce093e01b38200806ce0c6601b38037806ce0136008880c5c11ac0317064700c5c10e40317048f00c5c192c0317033d00c5c10b40317047100c5c0b24031702c700c5c083c0317052f00c5c0e2c0317045f00c5c16940317045300c5c1aa4031706ab00c5c16ec031701f700c5c0d5c031703c500c5c08e4031706a500c5c17e40317032100c5c109c05c5016782358059e0c8e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x16700a9c11ac02a7064700a9c10e402a7048f00a9c192c02a7067700a9c0cf402a7042d00a9c0cdc02a7064900a9c0cc402a7065700a9c0cd402a7048500a9c197c02a7) (ReplayFast.packedGroup 0 0xa9c113c02a7018100a9c023c02a7))))
def a0 : List (Nat × Nat) := [(71,0xfd07083701820b404f02040e201e), (77,0x55405702a00dc06802480f807003001780a404c011), (169,0xfd07b83841820b404f02040e201e), (179,0x4001fa0e106e830417a0b404f01f80e201e), (183,0x74238c81c40de02f), (192,0x1c209e04081fc0e201e), (196,0x3bc1ce0b805802a4110028), (220,0x7b03b81ce0c605882a414a066), (224,0x10007f83f41ec0eb06f037017807e), (263,0x9201d00d80630310110048), (476,0x10007e83e41b80db06c83041780b905a02cc14407c)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x25821c8009608d6002581df80096077a002581cb80096087a002580578009608be002582d280096026e002580128057e0682015f80a98057e0b76015f81e28057e0382015f81fc8057e0842015f82a08057e04ee015f83248057e054e015f82918057e0be6015f81928057e05ae035480a9c10bc02a7057900a9c15f402a703fd00a9c0fd402a7032500a9c0a0c02a7042300a9c18e402a7024f015b40096085a0025824780096015e0025822f800960b4a0025821e80096090a0025832f8009608de0025823880096095a00258254800960cf20025825b8009609720025825e800960b3e0025826080096098a0025826480096099600258267800960cc2002582a68009609a200258325800960cd60025823580096086a0025819a80096066e002581ec80096067200258240800960c92002582528009607f2002581fe8009608460025831c800960886002582fc800960af200258263800960202002580a9800960636002581aa800960be60025823a8009602d6002580128057e0306015f80c38043202a7047700a9c102402a7048100a9c10b402a7046b00a9c179c02a7049100a9c11bc02a7047100a9c12b402a704a900a9c19f402a7059d00a9c128402a7049b00a9c125c02a7065300a9c127c02a7032100a9c012402a7002100a9c18cc02a702dd00a9c00b402a701eb00a9c025c02a701e700a9c079402a7008900a9c11e402a700610249404de090a0137832f804de08de01378238804de095a01378254804de0cf20137825b804de09720137825e804de0b3e01378260804de098a01378264804de099601378267804de0cc2013782a6804de09a201378217804de091e01378325804de087201378335804de08d60137833e804de0b3a01378329804de09420137819e804de068601378207804de0c1e013782a1804de066a013781ec804de093e013780fa804de094a01378240804de07f2013781fe804de0a4601378010804de026e0153831c8054e0886015382fc8054e064a0153823b8054e098e015382128054e0c66015380808054e022e0153808e800b2015f064b0057c10e4015f03790057c0e24015f03fd0057c0f640685008f82258023e0302008f82478023e089e008f82378023e08e2008f82568023e0952008f833c8023e011e00af82d3802be0d4200af814c802be08ca00af822c802be03a600af8246802be073200af8132802be0c4200af832b802be064e00af81cf80efa011f01810047c123c011f064b0047c10e4011f044f0047c1214011f065f0047c11bc011f04710047c12b4011f04a90047c19e4011f04b70047c12e4011f04bd0047c167c011f04c10047c1314011f04c90047c132c011f04cf0047c134c011f04d70047c11ac011f067d0047c1674011f06530047c1284011f048b0047c170c011f05ab0047c13ac011f06470047c023c015f03310057c19dc015f03350057c0cdc015f06570057c0cf4015f04810057c1924015f042d0057c059c015f01530057c1794015f047b0057c02bc02bf026700afc062c02bf045900afc0b0c02bf02c900afc106402bf038b00afc08dc02bf023300afc108c02bf062f00afc11d402bf047700afc115c02bf023f00afc05ac02bf007300afc1a3c02bf05eb00afc127c02bf04db00afc184402bf063300afc05bc02bf048d00afc022c02bf015f00d9c06140305018b82278062e0bc2018b80e98062e0b4a018b82468062e08be018b81c4818ea015f01530057c113c015f01810057c023c015f01670057c11ac015f03370057c1924015f04090057c0cc4015f06570057c10bc015f06470057c10e4015f048f0057c192c015f06770057c0cf4015f00af00c5c0c940317018b00d9c07ac0367040100d9c0b640367051100d9c076c0367031f00d9c077c0367045f00d9c0b0c036705e102d24062e011e018b81988062e0cae018b82178062e08d6018b833b8062e02a6018b80c08062e091e018b83258062e015e018b81928062e084a018b82398062e089e018b82f28062e08f6018b819b8062e0c92018b82428062e0cbe018b82378062e08e2018b82568062e0952018b833c8062e096e018b825c8062e097a018b82cf8062e0982018b82628062e0992018b82658062e099e018b82698062e09ae018b83358062e0916018b82e18062e0b56018b82758062e09ca018b833e8062e0b3a018b82508062e083a018b812f8062e04d6018b823c8062e091a018b82e48062e03a6018b822c8062e0b42018b83478062e0bd6018b826d8062e08c6018b82308062e09c2018b81ec8062e0326018b81fc8062e07fa018b82118062e0562018b82218062e0bf2018b82c18062e08ee018b82638062e09ba018b80548062e00ae018b80af8053e029a014f80a88053e029e018b80448062e0d2a006e8057c11cc015f01810057c123c015f044f0057c192c015f01530057c1794015f047b0057c023c015f01670057c11ac015f03370057c1924015f06470057c10e4015f06770057c0cf4015f03310057c195c015f05e70057c1244015f046f0057c11c4015f04ad0057c12a4015f067d0057c1674015f04a10057c126c015f04970057c194c015f04070057c079c015f05250057c0794015f04790057c124c015f05c90057c0174015f018b0057c127c015f00af00d9c1784036701d300d9c16940367048d00d9c117c0367038901de402be015e01b3823c806ce089e01b38242806ce0cbe01b38237806ce08e201b38256806ce095201b3833c806ce096e01b3825c806ce097a01b382cf806ce098201b38262806ce099201b38265806ce099e01b38269806ce09ae01b38235806ce0cfa01b382ce806ce094201b38245806ce0b8601b382d5806ce09d601b3822c806ce059201b38347806ce0bd601b38211806ce056201b3826d806ce08c201b38308806ce08ee01b38246806ce02de01b38319806ce018201b380c9806ce011201b3805c802da0317064700c5c0c7c0317045f00c5c119c031705a500c5c16840317045300c5c1784031701f700c5c08e40585) (ReplayFast.packedGroup 4 0x2c10b4000b046f0002c11c4000b04ad0002c12a4000b06790002c12dc000b04b90002c12f4000b059f0002c1304000b04c50002c19ac000b04c70002c11dc000b041d0002c1214000b065f0002c1324000b04cb0002c133c000b06610002c1534000b04d10002c10bc000b048d0002c123c000b064b0002c134c000b04d70002c11ac000b05e70002c1244000b067d0002c1674000b04a10002c126c000b04970002c1254000b049d0002c194c000b048b0002c170c000b05ab0002c13ac000b05bb0002c10fc000b01c10002c0cd4000b03370002c1204000b06490002c0404000b063b0002c1494000b04730002c0c94000b00550002c015c000b04250002c1364000b04db0002c1854000b01590002c053c000b00b50002c001402bf05cb00afc143402bf049900afc009c02bf008900afc047c022d000582128001606360005816780016093e00058249800160c660005800281772015f045b0057c1844015f05eb0057c115c015f02490057c16e4015f03c90057c0ff4015f05f10057c117c015f05a50057c114c015f02770057c0824015f03b70057c054c015f01f70057c1a44015f036302dd40096085e002582548009608de0025823880096095a0025833c8009608b600258246800960c22002582f5800960d420025834180096096a0025825980096096200258257800960956002583388009608ae0025825b8009609720025833680096097600258247800960c96))
def a1 : List (Nat × Nat) := [(2,0x4001fa0f607403981c80e106c035c1a20ce05e02e41680ae05282780fc07803881b807c03701980c004a01e), (18,0x2000fd07b03841b00d706002e013c07e03c01c406001e), (71,0x3f41c20c104f02040e201e), (87,0x2000ff07e83e41ec0e907203781b00d706002fc1720b4051027810807e), (155,0x43810007e83d81ea0e407083601ae0d006002d016609e03f01c406001e), (167,0x2aa039815c0a803b01b80d0067027811807c03801800bc052026), (169,0x2000ff07b03a41ce0de06c035c1800b4059828813c07e)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5822d800160976000580e980016016200058246800160c22000582f58001608ae0005835080016000a00af833b802be065600af8193802be065a00af823f802be0cae00af8266802be0c9200af8219802be078e00af8057804be07f2012f81fe804be0846012f831c804be0886012f823b804be02be012f823d804be025e016782a08059e0a76016781508059e067e016781978059e08ea016782168059e0606016782148059e00e6016782638059e01da0167809b8059e004e016780148188a026f008b009bc047c022d012f8238804be0302012f8247804be08de012f8256804be0952012f833c804be011e012f822d804be096e012f825c804be0cda012f825d804be03a6012f8246804be0c22012f82f5804be0d42012f822b804be000a012f8193804be0cae012f81e3804be0c96012f8227804be08d6012f8196804be0c92012f8057804be07f2012f831c804be08ee012f81fe804be0886012f8211804be0d06012f825a804be0966012f8258804be095e012f8255804be094e012f832a804be0946012f8242804be0cbe012f825e804be0b3e012f8260804be098a012f8264804be0996012f8332804be099a012f8195804be08fe012f833b804be0162012f8225804be0872012f8267804be09a6012f826b804be0cd6012f8334804be0bce012f8248804be092a012f833e804be0b3a012f8250804be093a012f8329804be0916012f82e1804be0b56012f8275804be0c42012f81f3804be0382012f81cb804be06ea012f82dd804be0bf2012f822f804be0d6a012f821d804be098e012f82d2804be025e01378076804de08a6013780b3804de067e0137809b805ae03da016b824c805ae004e016b8045805ae023e016b808b805ae020a016b8085805ae0986016b830c805ae06d20474809bc10cc026f013701974059e0866016782078059e0c1e0167829c8059e093e016781978059e001e016783198059e0852016780158059e023a011680afc11c402bf018100afc123c02bf046f00afc12b402bf04a900afc19e402bf008f00afc116c02bf04b700afc12e402bf066d00afc12ec02bf01d300afc123402bf061100afc17ac02bf06a100afc115c02bf000500afc0c9c02bf065700afc0f1c02bf064b00afc113c02bf046b00afc0cb402bf064900afc02bc02bf03f900afc18e402bf047700afc0ff402bf044300afc108c02bf048500afc197c02bf04bd00afc167c02bf04c100afc131402bf04c900afc132c02bf066500afc133402bf032b00afc11fc02bf067700afc02c402bf044b00afc10e402bf066b00afc19f402bf059d00afc194c02bf04a100afc179c02bf049100afc16a402bf029700afc07bc02bf027f00afc11e402bf062100afc0f9c02bf01c100afc1acc02bf039700afc0dd402bf042900afc17e402bf06b500afc131c02bf012f00afc03b402bf013700afc0cfc02bf060f00afc127c02bf063300afc187402bf011f008b404de08be013782d2804de08a601378220804de081a0137819d804de05e2013780f9804de044a036c8057c0c9c015f06570057c112c015f03b10057c0e84015f06210057c0a5c0b71000582378001608e2000582568001609520005833c80016011e0005822d80016096e0005825c800160cda0005825d8001603a600058246800160c22000582f5800160d420005822b800160896000580c080016091e000583258001608720005822780016000a00af81cf802be073a00af81d0802be0cae00af82dc802be086600af8198802be078e00af81a1802be004a00af81bd802be08be00af82d2802be0d5200af82dd802be0b1600af82ca802be07ce00af813d80cba004b039f0012c195c004b03c70012c0cc4004b03a10012c16e4004b064b0012c1894004b06290012c117c004b045302d2400160952000582378001608e200058256800160cf2000580478001608b60005825b80016097200058336800160976000580e980016091a00058308800160bd600058350800160d060005825a8001609660005825880016095e0005825580016094e0005832a800160ce20005822b800160162000580c080016091e00058325800160872000582278001608d60005833e800160b3a0005832980016094200058002800960cae0025819880096078e002581a0800960686002581fc8009607fa002582078009603c2002582168009606f600258211800960c720025822180096093e0025822f800960d6a0025823b800960c66002582d28009601160025804b8009600560025831380096005a00258239800960be60025823a80096003e0025800c80096094a00258311800960a32002580018128a000b00af0002c11bc000b04710002c12b4000b04a90002c19e4000b045b0002c1234000b06110002c17ac000b06a10002c115c000b048f0002c192c000b042f0002c0094000b0005009bc0fe4026f03f5009bc0f14026f03c9009bc16ec026f05b9009bc160c026f024b0192402be091a00af8354802be072e00af82d2802be078600af81a58117a000b048f0002c192c000b04710002c116c000b048d0002c1844000b05eb0002c115c000b046f0002c12b4000b04a90002c19e4000b06a10002c0094000b02490002c16e4000b03c90002c0ff4000b04430002c09dc000b04790002c18e4000b04770002c108c000b041d0002c10bc000b06830002c12d4000b04b30002c12c4000b04af0002c12ac000b06710002c1154000b04390002c12dc000b04b90002c12f4000b059f0002c1304000b04c50002c19ac000b046b0002c179c000b04910002c1254000b067d0002c1674000b04a10002c1274000b06530002c17c4000b05f90002c117c000b04c70002c1694000b04510002c114c000b00af0002c0f0c000b01370002c10b4000b000500afc160c02bf032500afc101c02bf052500afc148402bf064900afc09d402bf050d00afc0cdc02bf05f300afc126402bf034100afc11d402bf007500afc009c02bf040f00afc078402bf008b00afc127c02bf009700afc00640059) (ReplayFast.packedGroup 3 0x1810036c123c00db064b0036c113c00db06610036c199c00db04fd0036c10bc00db00f70036c134400db06af0036c1ad400db05e30036c11e400db00610036c00e400db008d0036c146c00db00950036c061400db00010036c060c00db04010036c01b4015f04730057c09a4015f008f0057c000c015f00090057c11b4015f031b025f4023e0946008f8196807aa005300270014c00a40c45000580c080016091e000583258001608720005822780016090a0005832f8001608de0005823880016095a00058254800160cf20005825b8001609720005825e800160b3e0005826080016098a0005826480016099600058332800160cd6000583368001608d60005833e800160b3a0005825080016011e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4b90036c12f400db059f0036c130400db04c50036c132400db04cb0036c133c00db04d30036c135c00db06930036c13a400db04ed0036c13bc00db05ad0036c001400db04f10036c073400db04590036c1a1400db04b50036c12cc00db04b10036c12bc00db04ab0036c129c00db06550036c11f400db06470036c071400db048d0036c05b400db) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x4a90036c19f400db059d0036c128400db04770036c00a400db045f0036c169400db04510036c10b400db048b0036c170c00db04850036c197c00db06790036c12dc00db) (ReplayFast.packedGroup 0 0x36c0ffc00db046b0036c11bc00db04710036c12b400db))))))
def a2 : List (Nat × Nat) := [(2,0x1fa0e104f02040e201e), (18,0x4001fe0fd07c83dc1dc0e105a02cc14407e), (20,0x2aa013c05e00f), (54,0x1e00e106882d015c09e04081c40dc05702780c003c007), (71,0x10c03e41c20b80500258110018), (155,0x6702b80dc050027812808c03e01800bc05400e)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6d82d6801b6000a006d8278801b6039a006d823e801b6038a006d8246801b6003a006d8006801b608b2006d81e8801b607aa006d80368025608ae00958232802560d360095835681aba00db048f0036c11c400db062f0036c16e400db03a10353401a608b200698325801a60026006981fe801a60c5e006981d8801a608ae00698231817aa003b0647000ec10e4003b033d000ec0c9c003b032d000ec19d40cad000d80c080036091e000d82388003606f6000d822f800360b4a000d8354800360bf6000d823b80036001a001d8051800760152001d823a800760be604728006c11ac001b046f0006c11c4001b04ad0006c12a4001b067d0006c1674001b04a10006c0604001b048f0006c0dec001b045f0006c1694001b06a90006c17ec001b04770006c19e4001b04b70006c12e4001b04bd0006c167c001b04c10006c1314001b066b0006c17e4001b04c70006c00a4001b042d0006c110c001b048b0006c170c001b04850006c197c001b04c90006c132c001b04cf0006c134c001b04d70006c1a4c001b04e90006c13b4001b04ef0006c16b4001b00050006c13c4001b01cd0006c1164001b06850006c12d4001b04b30006c12c4001b04af0006c12ac001b04a70006c1954001b06710006c11f4001b06470006c0714001b048d0006c05b4001b064b0006c10e4001b044f0006c0024001b06230006c0034003b04a3000ec1464003b032d000ec1294003b0341000ec10d4003b02ff000ec1204003b064d000ec0414003b001d0034c1abc00d306b50034c043400d305e30034c044400d304790034c022c00d3006900464003608d6000d82f3800360922000d82378003608e2000d8256800360952000d833e800360b3a000d8250800360936000d824b800360886000d81bd800360302000d82478003608be000d82d2800360d52000d82fd800360bf2000d8004800360926000d83118003608ee000d833c80036096e000d825c80036097a000d82cf800360982000d8262800360cd6000d8263800360052000d822980036085a000d8245800360b86000d8242800360cbe000d8264800360996000d82678003609a6000d826b800360d26000d82748003609da000d8277800360b5a000d80028003609e2000d80e68003608fa000d832380036038a000d82468003608b2000d8325800360872000d8227800360cc2000d8204800360c92000d8006801b600da009581a08025606660095817f802560a920095832b8025609a20095835580256085e009581cf80256012a00b181fc802c6059200b18163802c606b600b18134802c60b7600b180fb802c60af200b182c1802c6047200b18192802c6064200b18287802c6084e02e2804ac11dc012b0471004ac108c012b02ab004ac18bc012b047b004ac115c012b019b004ac010c012b007b004ac17ac012b008b004ac1184012b00cb004ac06a4018d006d8235801b608de006d8238801b6095a006d8254801b60cfa006d82ce801b60942006d823b801b60cf2006d825b801b60972006d825e801b60b3e006d8260801b6098a006d8335801b6098e006d8014801b60916006d82e1801b6090a006d832f801b60992006d8265801b6099e006d8269801b609ae006d8349801b609d2006d8276801b609de006d82d6801b6000a006d8278801b6038a006d8246801b6039a006d823e801b608b2006d80c0801b6091e006d8227801b60cca006d82d5801b609d6006d8218801b60656006d8193801b608fe006d832b801b6099a006d8076801b60d5e006d835a801b60026006d8211801b60c5e006d8045801b6026e006d822b801b601fe006d8085801b60d1e006d807d801b609b6006d80ab818520027064b0009c178c002704590009c1a2407f1000d82358003608de000d823880036095a000d8254800360cfa000d82ce800360942000d823b800360cf2000d825b800360972000d825e800360b3e000d826080036098a000d833580036098e000d801480036085a000d823e800360872000d822780036090a000d832f800360992000d8265800360cca000d80068004e0cae001382668004e0d6a001381998004e0682001381958004e08fe001380768004e0026006d8007801b608e6006d8236801b604d2006d811f801b6062a006d8162801b60902006d8211801b6020a01368006c1004001b045f0006c1694001b06a90006c10b4001b04390006c11ac001b046f0006c11c4001b04ad0006c12a4001b067d0006c1674001b06530006c0c9c001b03410006c0bfc001b05490006c1aac001b006d0006c127c001b03210006c003c001b000d004ac0b3c012b0473004ac0d4405c5006d823e801b60636006d823f801b60026006d8239801b604d2006d811f80b0a0013046f0004c11c4001304ad0004c12a4001306790004c12dc001304b90004c12f40013059f0004c1304001304c50004c19ac001304c70004c11dc0013042d0004c122c001305c30004c12140013065f0004c1324001304cb0004c133c001304d30004c135c001306930004c13a4001304ed0004c13bc001305ad0004c0014001304f10004c0734001304590004c1a14001304b50004c12cc001304b10004c12bc001304ab0004c129c001306550004c11f40013046b0004c191c001301c50004c1234001301810004c123c0013064b0004c10e40013044f0004c1994001306670004c01b4001306630004c1334001304330004c0c9c0013039f0004c0d04001304350004c0bfc001304810004c1934001301010004c1464001305490004c128c001300af0004c0254001300030004c00240163046d0058c0c6c097d00af8157802be04c202c8804ac1214012b065f004ac11bc012b0471004ac12b4012b04a9004ac19e4012b04b7004ac12e4012b04bd004ac167c012b04c1004ac1314012b04c9004ac132c012b0665004ac1334012b03ff004ac11ac012b067d004ac1674012b04a1004ac19ac012b04c7004ac00a4012b0479004ac0184012b0035004ac1484012b0325004ac1094012b0117004ac046c0001) (ReplayFast.packedGroup 4 0x13048b0004c170c001305ab0004c13ac001304850004c197c0013046f0004c11c4001304ad0004c12a4001306790004c12dc001304b90004c12f40013059f0004c1304001304c50004c1324001304cb0004c133c001304d30004c135c001306930004c13a4001304ed0004c13bc001305ad0004c0014001304f10004c0734001304590004c11f4001301810004c123c0013044f0004c11ac0013064b0004c07140013048d0004c00740013000d0004c01b4001306a50004c18bc001304570004c1a3c001304db0004c0ff40013039d0004c1684001305bb0004c10fc001306150004c17ac001304610004c068c001302b10004c11dc0013016f0004c11940013069b0004c1ad4001302ab0004c11ec001306850004c12d4001304b30004c12c4001304af0004c12ac001306710004c10e4001306470004c01a4001303410004c0ccc001304a50004c034c001304230004c178c001304790004c10b40013016d0004c199c0013067d0004c1674001304a10004c184c001300cb0004c0614001300c70004c060c0013003f0004c055c001306230004c12fc001303070004401b608d6006d8227801b60302006d8247801b60c96006d8245801b60b86006d8242801b60cbe006d8237801b608e2006d8256801b60952006d833c801b6096e006d825c801b6097a006d82cf801b60982006d8262801b60992006d8265801b6099e006d8269801b609ae006d8349801b609d2006d8276801b609de))
def a3 : List (Nat × Nat) := [(4,0x70836c16809e04081c406001e), (6,0x7783841a20b404f02040e201e), (9,0x10007f83e81f20e106c830417c0b405102100fc040), (14,0x8003e41c20de0680304168084), (54,0x7d83841b60b404f02040e201e), (87,0x8003fc1f20c105e02dc140040)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x95832f8025608de0095823880256095a00958254802560cf20095825b8025609720095825e802560b3e0095826080256098a00958264802560996009582678025609a60095826b802560d26009582748025609da00958277802560b5a0095827880256091a00958308802560bd6009582d48025608f60095823e8025604c20095820d8025608d60095833e802560b3a009582508025608be009582d2802560d52009582fd8025608ee00958335802560ca200958263802560052009582218025600da0095820c8025608a600958350802560d060095825a8025609660095825880256095e0095825580256094e0095832a802560ce20095822b802560c5e009582f38025609220095824a80256093a0095832980256015e00958207802560c8a0095824f80256012a00a383248028e0a5a00a382918028e077a00a3812a8028e0af200a381038028e082200a382e88028e08e600a382868028e0c4e00a3824c8028e012e00a3803d80232012b046b004ac11bc012b0471004ac12b4012b04a9004ac19f4012b059d004ac194c012b049f004ac103c012b041b004ac1284012b0477004ac19e4012b04b7004ac12e4012b04bd004ac167c012b04c1004ac1314012b066b004ac131c012b0029004ac110c012b0437004ac1064012b045f004ac1694012b06a9004ac114c012b06a1004ac122c012b05c3004ac1214012b065f004ac1324012b04cb004ac133c012b04d3004ac135c012b0693004ac13a4012b04ed004ac13bc012b05ad004ac13c4012b048d004ac179c012b0491004ac1254012b049d004ac16ac012b04eb004ac1464012b0543004ac1a7c012b058b004ac087c012b05bb004ac11d4012b0247004ac10ec012b0585004ac1adc012b0619004ac0954012b054f004ac101c012b051f004ac1434012b0499004ac0064012b010b004ac00b4012b011d008a401b60d52006d8229801b608e2006d823e801b608de006d8256801b60952006d833c801b608b2006d8245801b60b86006d8242801b60cbe006d825b801b60972006d825e801b60b3e006d8260801b6098a006d8264801b60996006d8267801b609a6006d826b801b60d26006d8274801b609da006d8277801b60b5a006d8278801b6091a006d8308801b60bd6006d8350801b608ae006d8317801b608d6006d803680256074200688036c1aa400db04530036c11c400db047d0036c11bc00db04ad0036c12a400db06790036c116400db048b0036c170c00db04850036c197c00db04b70036c12e400db04bd0036c167c00db04c10036c131400db04c90036c132c00db04cf0036c134c00db04d70036c1a4c00db04e90036c13b400db04ef0036c16b400db04f10036c184400db05eb0036c1a8400db04570036c18bc00db04550036c11ac00db04790036c1a2c00db05b90036c02cc00db02c70036c0b2c00db02690036c09ac00db01f70036c192400db05430036c14e400db069f0036c08640bed0069820d801a604c20069831b801a60b6200698165801a6058a006981de801a60c920069814e801a60a46006980fb801a6040202548006c1164001b00090006c003400d3003f0034c0de400d305f10034c0dd400d303970034c1a4400d3068b0034c0e8400d3026101e0400fe08b2003f8308800fe0bd6003f822b800fe0c5e003f81fd800fe07ee003f8315800fe0742003f8324800fe0d16003f813580b2a001b06110006c17ac001b04570006c18bc001b03850006c0df4001b03fb0006c0fdc001b039f0006c0e84001b06570006c1a2c001b055f01f34002608b200098308800260bd60009822b800260c5e000981e38002607920009832b800260b72000981cf8002604c200098318800260c6e000982a78002606fa03f48002c122c000b05c30002c1214000b065f0002c11bc000b04710002c12b4000b04a90002c19e4000b04b70002c12e4000b04bd0002c167c000b04c10002c1314000b04c90002c132c000b04cf0002c134c000b04d70002c1a4c000b04e90002c13b4000b04ef0002c16b4000b00050004c13c4001301cd0004c1164001300090006c169c001b06a10232400260916000982e180026090a0009832f8002608de0009823880026095a00098254800260cf20009825b8002609720009825e800260b3e0009826080026098a00098264800260996000982678002609a60009826b800260d26000982748002609da00098277800260b5a000980028002609e2000980e280026091a000980e68002608fa0009822c8002602da000980c080026091e0009832580026087200098227800260b56000982758002608d60009832380026003a0009821680026001a00098004800fe0cae003f8193800fe073e003f81a0800fe07fa003f81fa800fe086a003f817f800fe0892003f8211800fe0562003f8157800fe0556003f8317800fe0c9a003f823b800fe08f2003f82e0800fe08ae003f82a4800fe0a8e003f82b9800fe087e003f82c6800fe0b36003f8232800fe0d1e003f8229800fe09b6003f80b7800fe0c2a003f8031800fe007e006980fb801a604d2006981de801a6040e02c2801fc11dc007f003f0034c1a6c00d3046b0034c11bc00d304710034c12b400d304a90034c19f400d3059d0034c194c00d304a10034c105400d305f30034c089c00d304730034c08e400d301590034c127c00d301830034c18cc00d301850044400fe0832003f8051800fe044e04748004c11ac0013044f0004c06040013048f0004c192c0013048b0004c170c001304850004c197c0013046f0004c11c4001304ad0004c12a4001306790004c12dc001304b90004c12f40013059f0004c1304001304c50004c1324001304cb0004c133c001304d30004c135c001306930004c13a4001304ed0004c13bc001305ad0004c0014001304f10004c07340013047d0004c07140013048d0004c00740013000d0004c11640013006d0004c1a94001302b10004c18bc001304770004c115c001304650004c0024007f00a3001fc02a4007f0475001fc17cc08e5) (ReplayFast.packedGroup 3 0xa3808e8028e09b600a380468028e0d1a00a3808a8028e0c2a00a3827b8028e01f20622804ac117c012b05a5004ac01b4012b06a9004ac114c012b0471004ac11f4012b046f004ac12b4012b04a9004ac19e4012b0459004ac122c012b05c3004ac1214012b065f004ac12dc012b04b9004ac12f4012b059f004ac1304012b04c5004ac1324012b04cb004ac133c012b04d3004ac135c012b0693004ac13a4012b04ed004ac13bc012b05ad004ac13c4012b048d004ac1844012b05eb004ac1a84012b0457004ac18bc012b046b004ac106c012b0261004ac02540147029d0051c0a7c014702c10051c07dc014706490051c1ae4014701fd0051c149c04a90095822c802560916009582e180256090a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa3825b8028e097200a3825e8028e0b3e00a382608028e098a00a383358028e098e00a380148028e088600a3820c8028e090a00a3832f8028e099200a382658028e099e00a382698028e09ae00a382458028e0b8600a382d58028e09d600a382bc8028e040e00a382dd8028e08e600a3821f8028e00ae00a3802a8028e0c4e00a3826c8028e012e) (ReplayFast.packedGroup 1 0xa382358028e08de00a382388028e095a00a382548028e0cfa00a382ce8028e094200a3823b8028e0cf2))))
def a4 : List (Nat × Nat) := [(2,0xe104f02040e201e), (4,0x10007f83f41f60f907883041680a204201f80e2040), (6,0x2000ff07e83e41e20c105a028810807e03e01e00e2040), (31,0x4001fe0fd07d03e41e20ee06082d01600a204201f80f8040), (52,0x4001fa0f907b03901820be05b82d01600a505102100f0040), (54,0x34a10007f83e816009e03e01e008001e), (74,0x2000ff07d03d81e00ef06f82dc13c07c03c014008001e), (81,0x8704300ef074839019c0b1057029413c07103081780a0037012808003c011)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5a70036c1aa400db00050036c11e400db047b0036c172400db05eb0036c184400db04630036c17c400db044d0036c11ac00db054d0036c0e7c00db03fb0036c0fd400db06a70036c194400db064b0036c153c00db058d0036c166400db006d0046c1814011b03b70046c07dc011b023b01c9401b6090a006d832f801b608de006d8238801b6095a006d8254801b60cf2006d825b801b60972006d825e801b60b3e006d8260801b6098a006d8264801b60996006d8267801b609a6006d8339801b609aa006d8335801b6098e006d8230801b60916006d82e1801b609ae006d8349801b609d2006d8276801b609de006d82d6801b60c22006d8278801b6034e006d8001801b608ba006d82d2801b60bc2006d8223801b60d52006d82d3801b608a6006d8244801b6089e006d8235801b6077a006d81a7801b6069a006d80fb801b608fe006d834e801b60476006d8096801b60722006d82d8801b60596006d8162801b60cb2006d8110801b60c8a006d8191801b6085602f48002c111c000b05f10002c1134000b03a10002c0abc000b02610002c0fec000b03f50002c15a4000b06570002c153c000b05cd0002c18c4000b03bd0002c0efc000b03470002c19bc000b05bb0002c11a4000b03d302da4000e089e000382458000e0b86000382428000e0cbe000382378000e08e2000382568000e09520003833c8000e096e0003825c8000e097a000382cf8000e0982000382628000e0992000382658000e099e000382698000e09ae000383498000e09d2000382768000e09de000382d68000e0ce6000382358000e0bce000382488000e0cfa000382ce8000e09420003824d8000e092e000383298000e0b56000382758000e000a0003826a8000e03ae000380df8000e03a20003809c8000e03960003822c8000e08fa000382478000e091a000382788000e0c22000382f58000e08ae000383508000e0d06000383178000e096a000382598000e0962000382578000e0956000382538000e0ce20003832a8000e001a0003822f8000e0b4a000382288000e08a6000383548000e0006006d81e2801b6078e006d81e4801b60b76006d832b801b608f6006d82dc801b60876006d81d1801b60b92006d8130801b600d2006d820c801b60032006d8239801b603ee006d802a801b6045e006d826c801b608ee006d826d801b602de006d830a801b600fa006d8030801b6053a006d811c801b6015e006d824f801b6081e006d8319801b60c4e006d804b8023200c304110030c016400c302550030c07a40925001981d1800660d6e001980fe800660aaa02548001c11c40007046b0001c113c000704850001c197c0007046f0001c12b4000704a90001c19e4000704b70001c12e4000704bd0001c167c000704c10001c1314000704c90001c132c000704cf0001c134c000706730001c0014000704d50001c075c000701bf0001c0744000701cb0001c11f40007048f0001c12340007048b0001c170c000704d70001c1a4c000704e90001c13b4000704ef0001c16b4000704f10001c1164000706110001c17ac000706a10001c00340007045f0001c1694000706a90001c114c000706830001c12d4000704b30001c12c4000704af0001c12ac000704a70001c1954000706710001c115c0007062f0001c1154000701390001c19f40007059d0001c194c000704a10001c16ac000704eb0001c01b4000704190001c01840007039f0001c0e74000703a10001c195c000705bb0001c11e40007068b0001c16e4000706ad0001c1ad40007043f0001c02cc000704770001c0254000702c90001c103c000706450001c127c000706330001c028c000704750001c1864000701710001c018c0007008d0001c025c0007002b0001c00b4000700190001c007c000706230001c1294000700030054c1464094500a382298028e043e00a3810b8028e0d3e00a382b280a22012b0269004ac0ecc012b01f7004ac087c0d210061822780186090a0061832f8018608de0061823880186095a00618254801860cf20061825b8018609720061825e801860b3e0061826080186098a00618264801860996006182678018609a60061833980186000a0061826a8018603ae006180e8801860396006180df80186091e006182358018608fa00618246801860916006182e18018609ae006183498018609d2006182768018609de006182d68018609e20061822c801860c22006182f5801860d42006180068018608be006182d28018600da006183548018608a60061822b801860c5e0061822a801860272006181fc8018607f60061804a8018608f200618345801860b72006180598018600c200a381348028e04d600a380fb8028e0c9200a3810f8028e042e00a3834f8028e0a7a02888030c11c400c304850030c197c00c3046f0030c12b400c304a90030c19e400c304b70030c12e400c304bd0030c167c00c304c10030c131400c304c90030c132c00c304cf0030c134c00c306730030c001400c304d50030c075c00c304590030c122c00c305c30030c135c00c306930030c13a400c304ed0030c13bc00c305ad0030c072c00c304f10030c074400c3048d0030c184400c305eb0030c115c00c306a10030c113c00c301390030c06fc00c3048f0030c11ac00c3047d0030c003400c3062f0030c0fe400c303fb0030c025400c305b90030c1a2c00c304790030c19f400c3059d0030c128400c3045f0030c169400c306a90030c17ec00c304770030c19ac00c306510030c131c00c300290030c110c00c304370030c01b400c304530030c114400c306830030c12d400c304b30030c12c400c304af0030c12ac00c304a70030c195400c306710030c199400c306530030c0b2400c3040f0030c191400c3049f0030c028c00c303bd0030c153c00c3052d0030c195c00c304cd0030c128c00c306b50030c15ac00c305670030c1acc00c300370030c165c00c302170030c085400c304030030c143400c306230030c03dc00c300610054c000c015301130054c046c0001) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x6d8002801b608f2006d82f0801b60be2006d8245801b60b86006d8242801b60cbe006d8237801b6095a006d8254801b60cf2006d825b801b60972006d825e801b60b3e006d8260801b6098a006d8264801b60996006d8267801b609a6006d826b801b60d26006d8274801b609da006d8277801b60b5a006d8235801b608f6006d82e4801b60bd6006d8231801b608c2006d8308801b609e2006d80d4801b600da00a9832b802a6011a00a981ce802a6076600a981d7802a6012a00a980fb802a6048200a982d8802a6054a02ca804ac08ec012b060301c940236089a008d81fd802360ad203f48036c000c00db045d0036c119c00db04710036c113c00db04890036c169400db04510036c114c00db) (ReplayFast.packedGroup 2 0x54c16ec0153041f0054c1174015305a50054c1784015305a70054c114c015304510054c0254015301f70054c0904015302690054c0e4c015306370054c16440153035d0054c16cc015302850054c19bc0153046902db401b608e2006d8227801b60006006d8244801b608ba006d8233801b60b4a006d8228801b608a6006d82d3801b60d52))))
def a5 : List (Nat × Nat) := [(1,0x4f02040e201e), (2,0xe004001fe0f907883901820b705a0294144025), (12,0x8003e41ce0d705f02e016e0b105482940f0036), (48,0x40c0f606b82f81700b701b00bc052027), (54,0x7f83e41820be05d027810201e), (70,0x2000ff07b03b81b60be), (74,0x10007883b81d00e606082b4144070), (81,0x1b30d283f41f40db05f02f01760b405882b40f803a), (84,0x8003e81f20f107703a01cc0e406082f81760b60510268108070)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4b90005c12f40017059f0005c1304001704c50005c1324001704cb0005c133c001704d30005c135c001706930005c13a4001704ed0005c13bc001705ad0005c1844001704f10005c068c001701a90005c069c001705ab0005c13ac001704e50005c1a3c001704db0005c1384001704630005c0aac0017047b0005c0ac4001704770005c108c0017044f0005c1224001704510005c114c001706a90005c0014001704790005c1784001705f10005c11340017063f0005c12ac001704a70005c1954001706710005c19cc001706610005c11ac0017067d0005c1674001706530005c1284001700a90005c10f4001703b70005c0d3c001703470005c0d34001704730005c07dc001705bb0005c1374001706030005c11fc001700570005c08ec001703910005c10b40017000b0025c19440097030f0025c0c2c009703050025c0ff40097049f0025c1354009704810025c0f44009700110025c18cc009700a70025c13440097004b003dc189c00f70047003dc01c400f7006f003dc02fc00f704a3003dc146400f704a5003dc008400f7004100224012e081e004b8025801ee0586007b814d812920017042d0005c11dc001700570005c11fc001700030005c1224001704850005c197c0017046f0005c11c4001704ad0005c12a4001706790005c12dc001704b90005c12f40017059f0005c1304001704c50005c1324001704cb0005c133c001704d30005c19cc0017066b0005c19a40017046b0005c19f40017059d0005c194c001704a10005c131c001700290005c05f4001700ef0005c002c00f704c3003dc0c5c00f70313003dc127c00f704d5003dc029c00f7067b003dc022400f7011f00894002e08fe000b82378002e08e2000b82568002e0952000b833c8002e096e000b825c8002e097a000b82cf8002e0982000b82628002e0cd6000b82638002e01de000b823b8002e02fa000b82358002e0cfa000b82ce8002e0942000b80148002e085a000b80018002e0912000b811d8002e00ae000b823d8002e08ba000b82d28002e0bc2000b831f8002e0956000b83388002e0b4e000b82278002e090a000b832f8002e0992000b82658002e099e000b82698002e0ce6000b82458002e018e000b803d8002e0c46000b81ff8002e001600b58065802d6011200b58053802d608da00b5818f802d60c8a00b5826a802d6058600b5833d802d6053600b582f4802d6094a00b58091802d6023600b58090802d602aa00b5807d802d6000200b580a6802d6028200b5805a803260cc600c9802080322019700ff0065c047c019700fb0065c17a4019701170065c13fc0197050303314031e01de00c780be8031e010e00c780658031e023e00c780a88031e018e00d382f48034e029a00d382828034e0a0206628054c000c0153045d0054c119c015304710054c1694015305a70054c01b40153062f0054c115c015305eb0054c11840153048b0054c170c015304850054c197c0153046f0054c12b4015304a90054c19e4015304b70054c12e4015304bd0054c167c015304c10054c1314015304c90054c132c015304cf0054c134c015304d70054c1a4c015304e90054c13b4015304ef0054c16b4015306110054c13c4015301a50054c068c015305ab0054c13ac0153068f0054c136c015304df0054c139c015304e50054c1384015302ab0054c11ec015302b10054c11dc015304230054c113c015304890054c1144015304530054c1aa4015300050054c11e4015305e10054c111c015305f10054c11340153063f0054c12ac015304a70054c1954015306650054c19ac0153046b0054c19f40153059d0054c1284015300a90069c090401a702690069c17cc01a703930069c0e3c01a703bd0069c11d401a703010069c10c401a706350069c01cc01a7036b0069c146401a705750069c163401a704a30069c137401a703fd0069c018c01a704370069c194401a7054f0069c131c01a704cd0069c00a401a7060d0069c03d401a700370069c064401a700870069c04f4027500a9823d802a608ee00a98238802a6000600a9822e802a60b4a00a98354802a6091200a982f8802a6089a00a98254802a60c7e00a98255802a6094e00a9832a802a60ce200a982d3802a608a600a98227802a6090a00a9832f802a608de00a98256802a60cf200a9825b802a6097200a9825e802a60b3e00a98260802a6098a00a98264802a6099600a98267802a609a600a98339802a60cc200a98335802a608d600a9833e802a60b3a00a98329802a6094200a98239802a603ee00a9802b802a6047600a9804a802a6072600a981c7802a60aea00a98180802a6044600a98112802a6085a00a98271802a6090200a9803e802a6015200d380588034e07fa00d382b18034e0ade00d380598034e090600d381878034e061600d3824f8034e09aa00d383198034e014e00d380488034e012e00d383138034e081e00d380258034e03e604a48059c00a4016701770059c040c016700870059c058c02c100b1821b802c60ca200b18263802c6005200b180bb802c6020600b1808a802c602ca01608054c1134015304d10054c1704015301070054c0ff4015304370054c1944015304c70054c00a4015301770054c04540153016500b0401b608e2006d8227801b60006006d8244801b608ba006d8233801b60b4a006d8228801b608a6006d82d3801b60d52006d8002801b60bc2006d8223801b60be2006d8226801b608d6006d8036802a6083e00a98054802c607f600b181fa802c6011a00b181e4802c607a600b1832b802c60b7600b182a7802c6068e00b181de802c6078600b18134802c604d600b18337802c603ee00b18324802c6047600b18148802c6072600b18163802c6043200b1829c802c6051a00b18234816da0153045d0054c119c015305a50054c1144015304530054c169c015300050054c1784015305f10054c0e7c0153039d0054c195c015305bb0054c0f54015305c50054c15ac015300a90058c0ed40163034f0058c07dc0163023b0058c0a440595) (ReplayFast.packedGroup 4 0x1608e2000580018001608ba000582d2800160d5200058244800160be2000582d38001608a6000582288001608ce00058227800160916000582e180016090a0005832f8001608de000582568001609520005833c80016096e0005825c80016097a000582cf800160982000582628001609920005826580016099e000582698001609ae000583498001609d2000582768001609de000582d6800160b56000582758001609ca00058235800160cfa000582ce800160ca600058250800160bc2000580028002e08f2000b80368002e0846000b81588002e0556000b83178002e08ee000b823d8002e08ae000b83478002e0bd6000b826d8002e08c6000b82308002e0c22000b82708002e09e2000b80d48002e034a000b8005802a607e600a981cf802a6073a00a981f6802a6076600a981d7802a60cae00a982dd802a609ba00a9804a802a600c600a9823a802a603ee00a98039802a6048200a981c9802a6071e00a98180802a60b1e00a98240802a600f600a98161802a60c8a00a9824f802a60c66004a803dc10cc00f702a5003dc152400f7053b01974012e0142004b80118012e0122004b804e80212001700030005c1174001704670005c11c4001705a50005c169c0017006d0005c18bc001704570005c17ac001704610005c122c001705c30005c12140017065f0005c11bc001704ad0005c12a4001706790005c12dc0017))
def a6 : List (Nat × Nat) := [(2,0x1fe0f9060827810201e), (37,0x5702b00d804d01f00f005e02d015009802200e), (61,0x1f80fa06f036c1940bd05d02d015803c), (88,0x2aa09381fe0ea06f81e80d806b028013405e02a), (89,0x2aa03a815c07a03601ac09e04d01f00bc054026)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3981cf800e607fa003982a780ef2006300030018c12240063048b0018c170c006304850018c197c0063046f0018c11c4006304ad0018c12a4006306790018c12dc006304b90018c12f40063059f0018c1304006304c50018c1324006304cb0018c133c006304d30018c135c006306930018c13a4006304ed0018c13bc006305ad0018c13c40063035d0018c0f14006304570018c10fc0063066d0018c0014006304bb0018c1174006305a50018c1aa4006305f10018c1134006305a70018c114c0063044f0018c195c00630031001cc18a4007303f7001cc0ff400730561001cc108c007303a1001cc0d640073027f015b400c6090a0031832f800c608de00318238800c6095a00318254800c60cf20031825b800c609720031825e800c60b3e00318260800c6098a00318264800c6099600318332800c6099a0031832b800c608ee00318245800c60b8600318267800c609a60031826b800c60d2600318274800c609da00318277800c60b5a00318278800c6078a0031822b800c6087e003182d3800c60cd60031821b800c60ca2003182b3800c60abe00318263800c606b20031834f800c601ea00318306800c608260031813c800c602260031823d800c6023e0031806c8022a001704710005c000c0017045d0005c1694001706a90005c16ec001704530005c11ac001705a70005c07dc001700050005c111c001704890005c17c40017044d0005c119c0017044f0005c122c001705c30005c12140017065f0005c11bc001704ad0005c12a4001706790005c12dc001704b90005c12f40017059f0005c1304001704c50005c1324001704cb0005c133c001704d30005c135c001706930005c13a4001704ed0005c13bc001705ad0005c002c006304f10018c1844006303c50018c0d740063039b0018c17ac006303930018c1a44006303eb0018c115c006302030018c1524006303c10018c0a9c0063039f0018c09dc006306570018c157c07ed000b82388002e0006000b822e8002e0b4a000b83548002e0b76000b82378002e095a000b82548002e0cf2000b825b8002e0972000b83368002e000a000b825d8002e0912000b82f88002e089a000b82278002e039e000b82438002e0c96000b8005800c607ea003182e2800c6073e06568005c11bc001704710005c12b4001704a90005c19e4001704b70005c12e40017066d0005c0014001704bb0005c073c001704870005c192c001701a50005c069c0017048b0005c170c001705ab0005c13ac001704e50005c12140017065f0005c12f40017059f0005c1304001704c50005c1324001704cb0005c133c001704d30005c135c0017046b0005c000c0017045d0005c1694001705a70005c1aa4001704530005c11d4001706170005c136c001704e10005c1374001705bb0005c07dc001704470005c1224001705f10005c113c0017066b0005c19f40017059d0005c194c001704230005c00c4001704190005c08d4001702030005c090c001704770005c127c001700390005c0e540017042d0005c0c640017030b0005c0c4c0017047f0005c131c001704810005c03bc0017060d0005c008c0017000b0023c0e7c008f032701de4002e0902000b82358002e08de000b82388002e095a000b82548002e0cfa000b82ce8002e0942000b823b8002e0ca6000b824f8002e0c66000b833c8002e096e000b825c8002e0cda000b80028002e0976000b80018002e08ba000b82d28002e0d52000b82448002e0be2000b82268002e0c7e000b82558002e094e000b832a8002e0ce2000b82278002e090a000b832f8002e097a000b82cf8002e0982000b82628002e0992000b82658002e0cca000b832b8002e099a000b81e88002e07fa000b81d08002e08f2000b80318002e0016004780448011e0a320047804b8011e094600478007800ba0073046b001cc11bc00730471001cc12b4007304a9001cc19f40073059d001cc128400730477001cc18cc00730423001cc19e4007304b7001cc12e40073066d001cc0014007304bb001cc073c00730487001cc192c007301a5001cc112c0073048b001cc170c007305ab001cc13ac007304e5001cc12140073065f001cc12f40073059f001cc1304007304c5001cc1324007304cb001cc133c007304d3001cc135c00730003001cc1174007305a5001cc169c007306a9001cc114c00730475001cc185c007304db001cc1384007304dd001cc16ec007301f7001cc1224007305f1001cc113400730451001cc113c007305e7001cc124400730495001cc12740073035f001cc16440073058f001cc163400730481001cc0ff40073039f001cc0e8400730657001cc11e4007302b7001cc10cc00730063001cc107c0073004b001cc01d400730499001cc07c40073032f001cc0ccc00730649001cc0a8c0073032d001cc0a1c007305b3001cc11a40b6d00318325800c60916003182e1800c60b5600318275800c609ca00318242800c60cbe00318237800c608e200318256800c609520031833c800c6096e0031825c800c6097a003182cf800c6098200318262800c6099200318265800c6099e00318269800c609ae00318235800c600060031822e800c60b4a003182d3800c60d5200318229800c60c2e0031826d800c609c20031826e800c60b7600318336800c6000a0031825d800c60912003182f8800c6089a0031831f800c6095600318253800c60caa00318338800c6089e00318332800c60cd60031833e800c60b3a00318329800c60942003181c9800c6071e00318180800c60b1a00318216800c6063200318185800c6063e00318240800c607fa0031823f800c6098e0031824f800c6073e003181d0800c601de00318340800c6015600318011800c6099a0031823c800c600160031828c800c609460031805e800c6001e003180a1800c6006e00318026800c601ce00318075800ea001704a50005c01240017002d0005c043c001700310005c011c0017010d0005c0114001704f50005c188c001703ff0005c001c001700670005c00e40001) (ReplayFast.packedGroup 4 0x63f0013c12ac004f04a70013c1954004f04670013c113c004f06650013c19ac004f05e70013c1244004f04950013c19f4004f059d0013c1284004f049d0013c1184004f05eb0013c115c004f00310013c112c004f01cf0013c19bc004f04870013c192c004f00390013c195c004f04cd0013c10cc004f03d10013c1714004f03fd0013c108c004f06390013c1114004f03a10013c11dc004f04790013c0adc004f009f0013c018c004f02810013c011c004f03bb0013c0cb4004f06490013c128c004f03330013c02f4004f00370013c0cbc004f00b70013c0bbc004f02ed0013c02e4004f04990013c131c004f00270033c01d400cf060d00494011e08660047822e8011e0b4a004782d38011e08a6004781368011e0406004783248011e0726004781998011e0b1e032e801cc111c0073039f001cc0c9c078500318223800c608e200318001800c608ba003182d2800c60d5200318244800c60be200318226800c608a600318227800c60916003182e1800c6090a0031832f800c608de00318256800c609520031833c800c6096e0031825c800c6097a003182cf800c6098200318262800c6099200318265800c6099e00318269800c609ae00318349800c609d200318276800c609de003182d6800c608d60031833e800c60b3a00318329800c6094200318278800c6078a003181ae800c6072a003181c9800c6085a003180f1800c608320031811a800c604060031824f800c608ee00318319800c60062))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4b70013c12e4004f04bd0013c167c004f04c10013c1314004f04c90013c132c004f04cf0013c134c004f04d70013c11ac004f00030013c1174004f05a50013c169c004f06a90013c114c004f04750013c185c004f04db0013c1384004f04dd0013c16ec004f01f70013c19b4004f00050013c12ec004f04470013c1224004f05f10013c1134004f) (ReplayFast.packedGroup 1 0x4f048b0013c170c004f05ab0013c13ac004f04e50013c1214004f065f0013c11bc004f04710013c12b4004f04a90013c19e4004f))))
def a7 : List (Nat × Nat) := [(5,0x1fe0f9074039815809e04081d407801e), (19,0xff07c83a01cc0ac04f02040e801e), (28,0x4001fe0f907a03a01c20d7)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4190028c08c400a3021b0028c127c00a304770028c18cc00a300670028c135400a301cf0028c014400db04f10036c189c00db00970036c047400db006d0049c0ff4012703e70049c10dc012706510049c157c012704c70049c1344012701770049c04240229006d823b801b60876006d81e4801b6078e006d823d801b60cae006d806c801b600fa006d8048801b60116006d8208801b602ee006d81a2801b605a204828033c11dc00cf042d0033c10ec00cf04710033c000c00cf045d0033c169400cf06a90033c122400cf05f10033c113400cf044f0033c11bc00cf04ad0033c12a400cf06790033c12dc00cf04b90033c12f400cf059f0033c130400cf04c50033c19ac00cf046b0033c179c00cf04910033c19f400cf059d0033c128400cf049b0033c125c00cf064b0033c0c6400cf030b0033c0c4c00cf03f50033c0ff400cf047f0033c131c00cf04810033c108c00cf028f0033c040c00cf01770033c11ec00cf02b70033c01f400cf01370033c109400cf00f10033c0d1400cf01fb02494011e073a004782ba8011e00060047822e8011e0b4a004780058011e0be6004782398011e08de004782388011e095a004782548011e0cf20047825b8011e0972004783368011e000a0047825d8011e088e004783548011e0912004782f88011e089a0047831f8011e0956004782538011e0caa004783388011e0b4e004782298011e089e004782458011e0b86004782428011e0cbe0047825e8011e0b3e004782608011e098a004782648011e0996004782678011e09a60047826b8011e0d26004782748011e09da004782778011e0b5a004783358011e08d60047833e8011e0b3a004783298011e0942004781b38011e0452004781118011e044a004782788011e071e0047806b8011e039e004782168011e090e004783258011e063e004781858011e07ea004781fe8011e093e004782638011e0846004782248011e051e004780568011e0d02004782e08011e0ade004782b18011e0062004781de8011e06820047820e8011e081e004780738011e01d206268018c0cb40063033b0018c19240063040d00f94002e08de000b82388002e095a000b82548002e0cf2000b825b8002e0972000b83368002e000a000b825d8002e0006000b822e8002e0b4a000b83548002e0912000b82f88002e089a000b82d38002e08a6000b82278002e0916000b82e18002e090a000b832f8002e097a000b82cf8002e0982000b82628002e0992000b82658002e099e000b82698002e09ae000b83498002e09d2000b82768002e09de000b82d68002e0b56000b82758002e08d6000b823a8002e03ee000b830b8002e09b6000b826f8002e09ce000b8005800c60aea003181ce800c609c600318013800c60062004782788011e0cde004780d18011e034a004780e78011e090e004783258011e07ea004781fe8011e0846004781478011e08f6004782e08011e00f2004782b68011e0ac6004780238019e06d6006782158019e0602006782ec8019e0686006782968019e0656006783248019e0d3a0067829f80bea008f043b0023c000c008f045d0023c1694008f04530023c1224008f044f0023c11bc008f04710023c12b4008f04a90023c19e4008f04b70023c12e4008f04bd0023c167c008f04c10023c1314008f066b0023c11ac008f067d0023c1674008f06530023c1284008f03950023c0e4c008f042d0023c078c008f030b0023c0c4c008f04190023c08d4008f01b90023c127c008f04c70023c1204008f04770023c1094008f06330023c05dc008f0103009b400c608e200318235800c6089e00318001800c609120031822e800c60b4a00318354800c6001600318013800c60916003182e1800c60b5600318275800c6090a0031832f800c608de00318256800c609520031833c800c6096e0031825c800c6097a003182cf800c6098200318262800c6099200318265800c6099e00318269800c609ae003182d3800c608a60031823a800c60c2e0031826d800c609be00318273800c60aea00318271800c6073a0031821d800c603ee00318336800c6000a0031825d800c6088e003182f8800c6089a00318233800c6089600318308800c60bd60031822b800c60062004781ca8011e0726004781018011e0372004781de8011e0aa20047816a8011e08620047832b8011e011a004781e38011e07fa004783258011e0abe0047832d8011e0d3e0047828c8011e08420047813b80a9a006304710018c000c0063045d0018c1694006306a90018c1224006305f10018c1134006305a70018c113c006304850018c197c0063046f0018c12b4006304a90018c19e4006304b70018c12e4006304bd0018c167c006304c10018c1314006304c90018c132c006304cf0018c134c006306730018c19ac0063046b0018c19f40063059d0018c1284006303d70018c0d94006303fd0018c0fec006304810018c10dc006306510018c192c006304230018c18e4006304c70018c1354006304770018c05dc006301030018c00a4006301290018c027c006300770018c022c0063011f008a4009e073a0027821d8009e0aea0027822e8009e0b4a002782298009e0b4e002780fb8009e088e002782f88009e08ce002782318009e0782002781e18009e0bd6002781368009e0406002781318009e03fe002782188009e08ae002783248009e0726002781c78009e0b72002781a28009e0882002781808009e0aa20027816a8009e06d60027832b8009e0cb6002782258009e052e06208005c11bc001704710005c12b4001704a90005c19e4001704b70005c12e40017066d0005c0014001704bb0005c000c0017045d0005c1694001706a90005c12240017044f0005c122c001705c30005c12140017065f0005c12f40017059f0005c1304001704c50005c1324001704cb0005c133c001704d30005c135c001706930005c13a4001704ed0005c13bc001705ad0005c16ec001700270005c002c006304210018c035c006304f10018c0f140063035d0018c0e6c0d21) (ReplayFast.packedGroup 3 0x65f0023c11bc008f04710023c12b4008f04a90023c19e4008f04b70023c12e4008f04bd0023c167c008f04c10023c1314008f04c90023c132c008f04cf0023c134c008f04d70023c000c008f045d0023c1694008f06a90023c1144008f04530023c002c008f05f30023c11cc008f00550023c1364008f04db0023c137c008f04e70023c19b4008f00050023c12ec008f04890023c17c4008f044d0023c18fc008f04ab0023c129c008f06550023c19c4008f044f0023c1a4c008f04e90023c13b4008f04ef0023c16b4008f06730023c1984008f066b0023c11ac008f067d0023c1674008f06530023c1284008f05750023c0e74008f04e30023c011c00a303950028c0e4c00a3042d0028c078c00a3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x66b0028c0d6400a304290028c014400cf039f0033c0e8400cf06570033c133400cf04790033c0bb400cf00db0033c131c00cf017d0033c03d400cf00890033c047c022d005182268014607fa005181fd80146086e00518328801460846005182638014602fa0051804480146023e01148023c122c008f05c30023c16ac008f04eb0023c1214008f) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x4850028c197c00a3046f0028c11c400a304ad0028c12a400a306790028c12dc00a304b90028c12f400a3059f0028c130400a304c50028c132400a304cb0028c199400a3) (ReplayFast.packedGroup 0 0xa304770028c10fc00a3))))))
def a8 : List (Nat × Nat) := [(5,0x3fc1f20e8056027810201e), (19,0x8003fc1f20f407883a01ce0e40560288108070), (24,0x1f20e106e03641a20bc05a0268118084), (35,0x3fc1f20e8073827810201e), (40,0x10007f83e81f20ee07603ac15c0aa04f019c0a0041018009803c00e)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9382408024e06460093803b8024e0c1a009380818024e0c8a009380588024e022a009381618024e033e0093809f8024e04ce009383318024e0946009382178024e01da0093801b804ea00db046b0036c11bc00db04710036c12b400db04a90036c19f400db059d0036c128400db06790036c12dc00db04b90036c12f400db059f0036c130400db04c50036c19ac00db04c70036c11dc00db00290036c000c00db045d0036c169400db06a90036c169c00db04530036c122400db044f0036c194c00db006d0049c0bac0127031d0049c0c44012703930049c127c012704810049c0d9c0127035d0049c11d4012701f70049c138c012700770049c02840127060d0049c040c0127008b0049c047c0229006d81c8801b6071e006d81ae8181a00cf02410033c08ec03ed000b80018002e0912000b82278002e08de000b82388002e095a000b82548002e0cf2000b825b8002e0972000b825e8002e0b3e000b82608002e0cd2000b83338002e085a000b80968002e0252000b80998002e097e000b82618002e08da000b81228182a000b04710002c000c000b045d0002c1694000b06a90002c1224000b05f10002c1134000b044f0002c1214000b065f0002c11bc000b04ad0002c12a4000b06790002c12dc000b04b90002c12f4000b059f0002c1304000b04c50002c1324000b04cb0002c133c000b04d30002c19cc000b066b0002c002c000b034d0002c11fc000b00670002c001400db03fd0036c01b4012706510049c192c012704c70049c04b409a900058033800160916000582e1800160b56000582758001608e2000580018001608ba000582d2800160d5200058244800160016000581a3800160b760005821f80016090a0005832f8001608de000582568001609520005833c80016096e0005825c80016097a000582cf800160982000582628001609920005826580016099e000582698001609ae000582288001608a6000581a78001608e60005802a8001609b20005826d800160c2a000581a68001608fe00058235800160b4e000580fb800160c060005821e800160cda000580028024e0976009382f88024e089a009382338024e089e009383328024e0cd60093833e8024e0b3a009382508024e088a009381cf8024e0742009381d78024e0cae009382668024e08f2009382318024e01e60093805d8024e00be009382f58024e08ae009382dc8024e0422009381ac8024e0ace009381768024e07ee009382638024e08460093831c8024e08ee009380528024e02fa014e8036c019c00db048b0036c170c00db05ab0036c13ac00db04710036c000c00db045d0036c169400db06a90036c122400db000b0036c0d1c00db05bb0036c10fc00db04850036c197c00db046f0036c12b400db04a90036c19e400db04b70036c12e400db04bd0036c167c00db04c10036c131400db04c90036c132c00db04cf0036c134c00db04d70036c114400db04530036c0d3c00db04730036c015400db04d90036c136c00db06150036c0d3400db047f0036c19b400db00050036c12ec00db05f10036c113400db05a70036c119c00db044f0036c1a4c00db04e90036c13b400db04ef0036c16b400db06730036c19ac00db046b0036c19f400db059d0036c128400db03fd0036c0fec00db04370036c194400db064b0036c108c00db04c70036c135400db00ef0036c073c00db04f10036c184400db05eb0036c115c00db06390036c11dc00db00a50036c016c00db00290036c05f400db00890036c047c0225006782458019e0b86006782d58019e09d6006782388019e00060067822e8019e0b4a006783548019e0912006780058019e068e006782dd8019e087e006782428019e0cbe006782378019e095a006782548019e0cf20067825b8019e09720067825e8019e0b3e006782608019e098a006782648019e0996006782678019e09a60067826b8019e08a2006782298019e069e006782398019e00aa0067826c8019e09b60067830a8019e00a6006782358019e069a0067834e8019e08fe006782d38019e03ee006783018019e0cda006780028019e0976006782f88019e089a0067831f8019e0956006782538019e0caa006783388019e089e006783498019e09d2006782768019e09de006782d68019e0cc2006783358019e0cfa006782ce8019e0ca6006782508019e07a2006782cc8019e0b36006781e28019e0cae006782688019e09e2006781cf8019e01ae006780e78019e090e006783258019e064e006781fa8019e0846006780238019e0722006782168019e063e006781858019e06260067824f8019e098e006782408019e015a006783408019e0202006780778019e0296006780288019e0682006782078019e0c4e006780748019e023a006780738019e022e0067805d8019e02fa0067823c8019e056604768028c193400a305490028c151c044d004781c38011e043a004781a18011e067a0047821a8011e0a86004783268011e085602f88005c11bc001704710005c12b4001704a90005c19e4001704b70005c12e40017066d0005c0014001704bb0005c111c001700030005c1174001705a50005c1aa4001704890005c17c4001704530005c11440017044f0005c122c001705c30005c12140017065f0005c12f40017059f0005c1304001704c50005c1324001704cb0005c133c001704d30005c135c001706930005c13a4001704ed0005c13bc001705ad0005c19ac001705ab0005c13ac001704e50005c11ac0017067d0005c1674001706530005c12840017000b0023c17cc008f04730023c0154008f04d90023c136c008f04e10023c011c00a305bb0028c137400a306030028c0e5400a303930028c10b400a301e30028c106400a302310028c085c00a3049f0028c11dc00a306330028c016c00a300510033c0f4400cf03d30033c0f1400cf06570033c11ec00cf04f10033c0e7c00cf00d90033c073c00cf04870033c0c6400cf030b0033c0c9c00cf047f0033c131c00cf03bd0033c056c00cf017d0033c10740135) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x9382678024e09a60093826b8024e0d26009382748024e09da009382778024e0b5a009380028024e091a009383398024e0c960093826a8024e038e009382788024e0cd6009382638024e03aa0093823e8024e0016009382358024e08a6009382d38024e00ce009382118024e0562009382d58024e09d6009382338024e0c5e0093822b8024e0d1e0093826d8024e09be009382738024e00da0093823f8024e0bd6009382308024e0326009382318024e0cfa009382ce8024e09420093823b8024e0052009381558024e08f6009381578024e08f2009380a48024e0c7e009382558024e094e0093832a8024e089e009382208024e06ce009381ae8024e07c2009381b28024e08ea009380fb8024e09c6) (ReplayFast.packedGroup 2 0x24e08e2009380018024e08ba009382d28024e0d52009382448024e0be20093821b8024e0ca2009382458024e0b86009382428024e0cbe009382378024e095a009382548024e0cf20093825b8024e09720093825e8024e0b3e009382608024e098a009382648024e0996))))
def a9 : List (Nat × Nat) := [(2,0xff07c827810201e), (5,0x77030413c081030814409e01e), (35,0x4001f80f107603a41c20de06d03601940c405882b414a060), (40,0x1f80ec06e83681980b005682a80b802c), (51,0x7883901820b40588294144084), (54,0x26a07e83b819c0c905802b813c08102f014007c01e), (73,0x7f83b41be0d105f827810201e)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f82658007e099e001f82698007e09ae001f83308007e08d6001f833e8007e0b3a001f83298007e0942001f82458007e0b86001f82d58007e09d6001f82f08007e00ce001f81588007e0556001f803e8007e0726001f823b8007e08f6001f821e8007e05d6001f82bd8007e0c12001f81a98007e0b76001f82a68007e0aa6001f82ae8007e0be6001f81058007e0412001f821f8007e09a2001f823a8007e0c32001f80398007e00c6001f802b8007e07ce001f81618007e086a001f82078007e0c8a001f82a18007e093e001f82528007e0c66001f80508007e003e00418068801060082004580488011601320044802bc0a7c00af02bb002bc192400af040900f54002e000a000b82468002e08e2000b80018002e08ba000b82d28002e0d52000b82448002e0be2000b82268002e0b4e000b82298002e08a2000b82278002e0916000b82e18002e090a000b832f8002e08de000b82568002e0952000b833c8002e096e000b825c8002e097a000b82cf8002e0982000b82628002e0992000b82658002e099e000b82698002e09ae000b83498002e09d2000b82768002e09de000b82d68002e0ce6000b82358002e0c96000b826a8002e038e000b80ea8002e09e2000b823e8002e00ce000b802b8002e07f6000b82ab8002e0cae000b82af8002e00fa000b8005801e60726007981f5801e607ce0079821e801e605d6007982bd801e60c820079814a801e6053e00798304801e606a600798324801e608360079812e801e60bea00798100801e60a460079812c801e608d205b48005c1134001704710005c000c0017045d0005c1694001706a90005c1224001705f10005c113c001700570005c0fec001705570005c195c0017056b0005c157c0017046b0005c114c001705a70005c00140017048d0005c12140017065f0005c11bc001704ad0005c12a4001706790005c12dc001704b90005c12f40017059f0005c1304001704c50005c1324001704cb0005c133c001704d30005c19cc0017064b0005c1354001701d50005c11f4001700670005c122c001705c30005c135c001706930005c13a4001704ed0005c13bc001705ad0005c071c001704f10005c1944001704370005c16ac001704eb0005c0d9c0017035d0005c11d4001705bb0005c185c0017043b0005c0eac001705890005c136c001706150005c11e4001700930005c107c001700790005c002c015304770054c08ac0153022d0054c14540425009382458024e0b86009382428024e0cbe009382378024e08e2009382568024e09520093833c8024e096e0093825c8024e097a009382cf8024e0982009382628024e0992009382658024e099e009382698024e09ae009383498024e09d2009382768024e09de009382d68024e09e2009380018024e08ba009382d28024e0d52009382d38024e08a6009382288024e089e0093823d8024e052a009381458024e07d2009382db8024e08d206408005c105c0017048b0005c170c001705ab0005c13ac001704850005c197c0017046f0005c11c4001704ad0005c12a4001706790005c12dc001704b90005c12f40017059f0005c1304001704c50005c1324001704cb0005c133c001704d30005c135c0017046b0005c000c0017045d0005c1694001705a70005c1aa4001704530005c1224001703670005c11d4001706170005c136c001704df0005c139c001703650005c113c0017047d0005c019c0017007d0005c19ac001704c70005c19cc001704d50005c002c012704670049c1724012700dd0049c17ac0127006d0049c118c012703230049c0f84012706450163401f608ba007d82d2801f60b4e007d8229801f60722007d8300801f606ce01f6802bc11c400af046b002bc000c00af0489002bc117400af05a5002bc114c00af05a7002bc1aa400af0005002bc123400af0485002bc197c00af046f002bc12b400af04a9002bc19e400af04b7002bc12e400af04bd002bc167c00af04c1002bc131400af04c9002bc132c00af04cf002bc134c00af0673002bc192c00af04d5002bc075400af047d002bc019c00af048b002bc170c00af04d7002bc1a4c00af04e9002bc13b400af04ef002bc16b400af01c7002bc13c400af05f1002bc113c00af0057003ec0d9c00fb0093003ec180403ed005782388015e00060057822e8015e0b4a005783548015e0912005782f88015e086e005783288015e0916005782e18015e090a0057832f8015e08de005782568015e09520057833c8015e096e0057825c8015e097a005782cf8015e0982005782628015e0992005782658015e099e005782698015e09ae005783498015e09d2005782768015e09de005782d68015e000a005782468015e0ce6005783258015e09aa005780e38015e09e2005783358015e098e005780ea8015e08fa005780058015e08d6005782298015e0b4e005780338015e0846005781588015e0b56005782758015e08ce005783178015e08ae005783478015e09b60057826f8015e09ce005780368015e08fe005782f58015e08c2005780c98015e032a005782728015e09c20057833e8015e0b3a005782508015e08ee005780148015e05560057823d8015e055e0057823c8015e089e005781c98015e00ae007d82ba801f606a6007d826e801f60c1a007d8077801f600c6007d8089801f602aa014c802bc11ac00af046f002bc11c400af04ad002bc12a400af067d002bc167400af04a1002bc19e400af04b7002bc12e400af04bd002bc167c00af04c1002bc131400af066b002bc131c00af0477002bc00a400af048b002bc170c00af0485002bc197c00af04c9002bc132c00af04cf002bc134c00af04d7002bc1a4c00af04e9002bc13b400af04ef002bc16b400af04f1002bc10dc00af0003002bc117400af05a5002bc1aa400af05a7002bc114c00af0489002bc113c00af0661002bc16ec00af04e3002bc0d2400af0177002bc01f400af0473002bc07dc00af00570054c0a74015300870054c0f9c0153011f0054c157c015301150054c042409a1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x6790020c12dc008304b90020c19b4008304bb0020c0754008304870020c03140083044d0020c113c008304890020c17c40083000b0020c0fdc008303fd0020c096c008304790020c108c0083063f0020c12ac008304510020c12140083065f0020c12f40083059f0020c1304008304c50020c1324008304cb0020c133c008304d30020c135c0083066b0020c11ac0083067d0020c1674008306530020c122c008305c30020c16ac008304eb0020c1424008301950020c1364008304db0020c1854008300410022c0cf4008b042d0022c0c64008b031f0022c0c2c008b047f0022c127c008b04c70022c0124008b00210022c1a04008b0045002bc17cc00af0475002bc02ac00af00d5002bc00b400af00e9007340116094e0045832a801160ce2004582358011608de0045823880116095a00458254801160cfa004582ce801160942004582398011600be00458056801160022004583138011600e2006e8020c1174008305a50020c114c008303390020c14a4008303910020c0e54008302070020c0d4c0083042701734007e0896001f82268007e089e001f82388007e0006001f822e8007e0b4a001f83548007e0912001f82f88007e0016001f81fb8007e07fa001f812d8007e08f2001f82118007e000a001f82548007e0c7e001f82558007e0ce2001f82d38007e08a6001f82428007e0cbe001f82378007e095a001f833c8007e096e001f825c8007e097a001f82cf8007e0982001f82628007e0992) (ReplayFast.packedGroup 1 0x8304710020c000c0083045d0020c1694008306a90020c16ec0083043f0020c00140083048d0020c11bc008304ad0020c12a40083))))
def a10 : List (Nat × Nat) := [(5,0x1fe0fa06f827810201e), (15,0x7f83f41f40ec060827810201e), (32,0x7f83e81d80e606e836018c0c4060027813208103a813403c01d), (62,0x2000fd07883b81c80d00580288108070)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x46f0005c12b4001706790005c12dc001704b90005c12f40017059f0005c1304001704c50005c1324001704cb0005c19940017066b0005c19b40017046b0005c19f40017059d0005c194c0017000b000fc0ff4003f03f7000fc096c003f0423000fc0104003f044b000fc007c006f0367001bc0d74006f0365001bc11d4006f01f7001bc16ec006f0481001bc1aac006f0053001bc161c006f0589001bc15ec006f03a9001bc195c006f04cd001bc00dc008b04bb0022c0314008b01d50022c121c008b03310022c011400c706490031c128c00c702730031c18b400c701450031c190400c701950031c013c00c7007d0031c083400c7042d0031c0c6400c7031f0031c0c2c00c704010031c11fc00c7049f0031c131c00c705c70031c008c00c7004d0031c02ac00c706810031c03f40059004f81028013e0702004f81a18013e0cba004f821380b92008b04870022c11bc008b04710022c12b4008b04a90022c19e4008b04b70022c12e4008b066d0022c12ec008b00030022c1174008b05a50022c114c008b04510022c014c008b063f0022c12ac008b06710022c1224008b044f0022c1464008b04a50022c0354008b005f0022c14c4008b05330022c14b4008b020d0022c0e04067d00378238800de00060037822e800de0b4a00378354800de0912003782f8800de089a00378227800de0016003781fe800de07ee00378020800de003e003781ae800de0b76003782bd800de0b1200378229800de08a2003781b3800de08ea00378029800de08d6003782d3800de03ee00378233800de0bc200378033800de0c5e0037822b800de0bd600378231800de07c20037801b8011604ce00458161801160a52020c801bc0014006f048d001bc000c006f045d001bc119c006f0471001bc1134006f044f001bc1694006f06a9001bc1224006f05f1001bc002c006f03f7001bc169c006f062f001bc115c006f05eb001bc1184006f0197001bc0664006f0463001bc11ac006f0041001bc114c006f0067001bc01f4006f042d001bc0ac4006f0477001bc1784006f048b001bc170c006f05ab001bc13ac006f0485001bc197c006f046f001bc12b4006f04a9001bc19e4006f04b7001bc12e4006f04bd001bc167c006f04c1001bc1314006f04c9001bc132c006f04cf001bc134c006f04d7001bc007c006f0367001bc11d4006f0617001bc136c006f04df001bc139c006f0665001bc0ff4006f035d001bc16ec006f03a9001bc1334006f043b001bc1854006f0365001bc1204006f01f7001bc096c006f0479001bc108c006f0445001bc18fc006f04ab001bc129c006f0655001bc19cc006f066b001bc199c006f067d001bc1674006f04a3001bc00dc008b051d0022c0114009f04d50027c00f4009f04bf0027c0c24009f04c70027c19ec00d9003d8216800f60cca003d8266800f60942003d801d800f6061e003d8263800f60cf6003d8076800f60206003d8014800f60232003d809f804ea00770653001dc12840077049f001dc008c0077000f001dc013c00770633001dc02840077002f001dc00f400750045821c8011606320045832e81a1a008300050020c1234008300030020c1174008305a50020c1aa4008305a70020c119c0083048b0020c170c008304850020c197c0083046f0020c11c4008304ad0020c12a4008306790020c12dc008304b90020c12f40083059f0020c1304008304c50020c1324008304cb0020c133c008304d30020c135c008306930020c13a4008304ed0020c13bc008305ad0020c13c4008306430020c0724008304630020c11f4008305eb0020c18bc08ad001f82268007e089e001f82388007e0006001f822e8007e0b4a001f83548007e0912001f82f88007e0016001f81fb8007e07fa001f812d8007e000a001f82468007e0952001f831f8007e0956001f83388007e08de001f82568007e0cf2001f825b8007e0972001f83368007e0896001f800f801060976004180ea80106090e0041802280106032e004180208018e094a0063828c8018e066e006381f38018e0a820063819f8018e06820063818c8018e0aa6065c8020c00140083048d0020c11bc008304710020c12b4008304a90020c19e4008304b70020c12e40083066d0020c007c008304bb0020c0754008304870020c03140083044b0020c11340083044f0020c000c0083045d0020c1694008306a90020c1224008305f10020c002c008303f70020c108c008303fd0020c096c008305a70020c12f40083059f0020c1304008304c50020c19ac0083046b0020c19f40083059d0020c194c0083040d0020c1924008300410031c0f9c00c704210031c017c00c705530031c14b400c706090031c0cfc00c7057b0031c10b400c7031f0031c0c2c00c703130031c0e4c00c7049f0031c131c00c704810031c106400c700490031c008400c70681002b4017e090e005f82378017e08e2005f82568017e0952005f833c8017e096e005f825c8017e0cda005f825d8017e0006005f822e8017e0b4a005f82448017e089e005f825e8017e0b3e005f82608017e098a005f83358017e08d6005f833e8017e0b3a005f83298017e0686005f81a08017e085a005f818f8017e0616005f81898017e081e005f824f8017e098e005f82408017e0042005f83408017e00ae005f80568017e0156005f831e8017e0be60472802bc00b400af00e900734010608d6004180018010608ba004182d2801060b4e00418206801060c920041800280106089a004182278010608e200418354801060912004182f8801060016004181fb8010607fa0041812d8010608960041802280106091a0041823780106095a00418254801060cf20041825b8010609720041833680106003e0041825d8010603aa004182438010606620041833b80106066a0041832b80106090200418355801060752004182ad80102008b00030022c1174008b05a50022c1aa4008b05a70022c119c008b044f0022c11c4008b04610022c1904008b05eb0022c186c008b04570022c09dc0b71) (ReplayFast.packedGroup 4 0xbc10b4002f0471000bc000c002f045d000bc1694002f06a9000bc002c002f03c5000bc16ec002f03c7000bc195c002f03a9000bc10ec002f0485000bc197c002f046f000bc12b4002f04a9000bc19e4002f04b7000bc12e4002f04bd000bc167c002f04c1000bc1314002f04c9000bc132c002f04cf000bc1984002f04d1000bc0f24002f047b000bc0014002f048d000bc1224002f05f1000bc1134002f063f000bc12ac002f04a7000bc1954002f0671000bc114c002f0451000bc113c002f04d3000bc135c002f066b000bc19b4002f046b000bc19f4002f059d000bc194c002f04a1000bc122c002f05c3000bc16ac002f04eb000bc12ec002f00c5000bc0754002f0487000bc192c002f0313000bc0c64002f031f000bc0c2c002f03f5000bc1204002f047f000bc127c002f04c7000bc108c002f0147000bc003c002f004d000bc1a04002f0101000bc007c002f0475000bc17cc002f0473000bc0154002f015d000bc02b4002f0627000bc1364002f00fd000bc00cc002f04db000bc03ec002f0615000bc03c4002f0623000bc100c002f0043000bc01fc002f001b000b4007e019a001f80118007e015600568005c00140017048d0005c11c4001700030005c1174001705a50005c1aa4001704890005c17c40017044d0005c12a40017063f0005c12ac001704a70005c1954001705a70005c114c001704510005c113c001704850005c197c0017))
def a11 : List (Nat × Nat) := [(5,0xff07d027810201e), (11,0x7f83f41a20c004f020403c019), (15,0x6002400a004d02080f8076038016808002200e), (29,0x56804c02400c2058028013409203801780b4032016), (30,0xd8e56812703c41ac0d104c01d80d606102c013409203801780b4032016), (32,0x1fe0fc05f827810201e), (39,0x10007c03c41da0e807083781b80d606303101620a905282600c0058), (43,0x6002400a004101f00f0070030010004401c00c), (47,0x1bc0dc06c030013c08103f01f00c003e01e00e003c01d)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x65f0005c11bc001704710005c12b4001704a90005c19e4001704b70005c12e4001704bd0005c167c001704c10005c1314001704c90005c132c001704cf0005c134c001704d70005c19ac0017046b0005c19f40017059d0005c194c0017048b0005c170c001705ab0005c13ac0017042d0005c078c001703130005c0c640017030b0005c127c001704810005c11fc001704c70005c0124001700210005c1a5c001706810005c00b40017011d0005c17a40017017f0005c05e4001701730005c11dc001706190005c08c408e9000582548001600060005822e800160c7e00058255800160ce2000582d2800160d52000582d38001608a60005823380016091200058227800160916000582e180016090a0005832f8001608de0005823880016095a0005833c80016096e0005825c80016097a000582cf800160982000582628001609920005826580016099e000582698001609ae000583498001609d2000582768001609de000582d6800160cda0005823580016089a000582f880016000a000b82468002e00160017800b800ce0a3200338204800ce094a00338019800de097600378062800de0392003780ea800de09e200378243800de078a003781e4800de078e00378325800de0b760037823d800de0cae00378067800de085e003781d4800de0652003781fa800de08460037802f800de07b2003781ed800de08c6003782f5800de08ae003780a9800de0b72003781ca800de072600378124800de049e003780f1800de06320037819c800de064a003780f5800de05a600378200800de040a01da8019c005c0067000b0019c11c4006700030019c1174006705a50019c1aa4006704890019c17c4006705a70019c114c0067044f0019c11ac006700670019c00cc006f03c5001bc01f4006f05bb001bc00dc008300410022c0a74008b03dd0022c07dc008b034901c940106078e0041832b8010607520041821780106085a0041822e801060b4a004182f0801060b4e00418165801060586004181f7801060c8a00418323801060a5a0041829180106064a0041816880106059a004182be801060646004181b280e4a006f03c5001bc16ec006f03c7001bc195c006f03a9001bc10bc006f045d001bc1694006f0453001bc169c006f0067001bc1784006f05f1001bc099c006f0533001bc14ac006f0525001bc07dc006f0367001bc0a74006f0393001bc0b1c006f057d001bc0fbc064900338238800ce08d600338001800ce09120033822e800ce0b4a00338229800ce0b4e00338354800ce00ce003382f0800ce001600338002800ce091a003382f8800ce089a00338233800ce089e00338245800ce0b8600338242800ce0cbe00338237800ce095a00338254800ce0cf20033825b800ce09720033825e800ce0b3e00338260800ce098a00338264800ce099600338267800ce09a60033826b800ce0d2600338274800ce09da00338277800ce0b5a00338278800ce0c8600338020800ce038e00338231800ce090e003382f5800ce0c8e00338325800ce08ae00338163800ce058a003381fa800ce04fa00338126816e2002f0005000bc1234002f0471000bc000c002f045d000bc1694002f06a9000bc1224002f05f1000bc1134002f05a7000bc114c002f0467000bc113c002f048b000bc170c002f0485000bc197c002f046f000bc12b4002f04a9000bc19e4002f04b7000bc12e4002f04bd000bc167c002f04c1000bc1314002f04c9000bc132c002f04cf000bc134c002f04d7000bc1a4c002f04e9000bc13b4002f04ef000bc16b4002f046b000bc1924002f00170019c13c4006706430019c0104006701c90019c071c006704630019c11f4006704870019c17ac006700670019c191c0067064b0019c115c006705b10019c0b1c006703f50019c09340067029302dc4005e0952001780018005e08ba0017831f8005e0956001782538005e0caa001782518005e08d6001782d28005e0b4e001783248005e0016001780028005e091a001782388005e0d52001782448005e0be2001782268005e08a6001782288005e089e001782378005e095a0017833c8005e096e0017825c8005e0cda001781e28005e0792001781e38005e0b760017832b8005e0876001781d48005e0066001780338005e09760017800b800de018a003780ea800de090e00378325800de066e003782ef800de07ea003781a1800de0a8200378211800de0aa2003782aa800de037200378137800de03ee003781b3800de0462003781ca800de0ba60037815b800de0afe00378320800de08360037812b800de08d205b48019c11c4006700030019c1174006705a50019c1aa40067000b0019c0f14006705bb0019c0f1c006706570019c0ea4006703c90019c12a40067063f0019c12ac006704a70019c1954006704a30019c11ac006705a70019c1924006700050019c1234006704890019c17c4006704530019c11440067044f0019c12140067065f0019c11bc006704ad0019c19e4006704b70019c12e4006704bd0019c167c006704c10019c1314006704c90019c132c006704cf0019c134c006706730019c01f4006700170019c17840067029f0019c00cc006f04d5001bc0524006f00370022c11cc008b01f70022c014c008b03670022c0e4c008b02eb0022c15f4008b057f0022c193c008b00430022c11e4008b00450031c030404e100458217801160b62004581618011607de00458158801160a7e0045819280116044e00458203801160a42004582868173a0087029f0021c11340087041b0021c0abc008705d50021c0fd4008705430021c1564008705d30021c094c008706410021c11a40b690037822e800de0b4a003782f0800de0792003782d3800de08ce003781a4800de0726003781eb800de08c6003782f5800de08ae00378317800de0b720037812e816c2006706490019c0a7c006703a90019c10ec006704390019c191c0067064b0019c0cdc006705d50019c0b0c006703410019c1074006702710019c1544006703490019c07fc0689) (ReplayFast.packedGroup 4 0x6704190019c000c0067045d0019c119c006700050019c123c0067046f0019c11c4006704ad0019c12a4006706790019c12dc006704b90019c19b4006704bb0019c06f40067048d0019c122c006705c30019c12140067065f0019c12f40067059f0019c1304006704c50019c1324006704cb0019c133c006704d30019c135c006706930019c13a4006704ed0019c13bc006705ad0019c06dc006704f10019c1844006705eb0019c115c006701c30019c121c006700e10019c18fc006704ab0019c19c4006705a50019c1aa4006705a70019c114c006704510019c12240067044f0019c11ac006705e70019c12440067067d0019c1674006704a10019c126c006704970019c194c006705ab0019c13ac006705190019c0cb4006704a50019c002c006700170019c0d3c006703470019c0d340067037f0019c11cc006701f70019c16ec0067047f0019c1a74006700550019c17fc006702310019c08740067043f0019c1664006703cd0019c0f2c006704d90019c127c006704770019c0ad40067047b0019c16e4006706570019c136c006700490019c0044006706330019c1724006703a70019c1854006700610019c0efc0067017b0019c0f64006700890019c0bf4006700970019c12040067013500154005e0776001781eb80e52001704190005c00140017048f0005c070c001704870005c000c0017045d0005c1694001705a70005c114c001704890005c12140017))
def a12 : List (Nat × Nat) := [(2,0x7f827810201e), (5,0x34416209e040810403c01d), (11,0x8003f41f60f907883b81d00d806802e00f0070), (25,0xfb07703001700b104f026410201e), (33,0x8003fc1fa0f807b03b81d80e406b83041740b705a02c014c0a50510274080025)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4770010c19e4004304b70010c12e4004304bd0010c167c004304c10010c13140043066b0010c131c004300290010c1064004305a50010c169c004304530010c12140043065f0010c1324004304cb0010c133c004304d30010c135c004306530010c122c004305c30010c16ac004304eb0010c127c004301310010c0084005704750015c1864005700ef0015c044c0057011f0015c022c005700890015c01d40057006503114008608fe002182358008608de0021823880086095a00218254800860cfa002182ce800860ca60021824f8008602620021820c800860916002182e180086090a0021832f800860cf20021825b8008609720021825e800860b3e0021826080086098a00218264800860996002182678008609a60021826b800860d26002182748008609da00218277800860b5a00218278800860c7e00218255800860ce2002182d2800860b4e00218229800860cc2002182f980086043600218239800860d3e002180088008606620021819a80086066e0021826880086090200218252800860cfe00218010800ae023a002e800bc11bc002f0471000bc12b4002f04a9000bc19e4002f04b7000bc12e4002f066d000bc12ec002f000b000bc1064002f0003000bc1174002f0467000bc0014002f048f000bc06f4002f048d000bc122c002f05c3000bc1214002f065f000bc12f4002f059f000bc1304002f04c5000bc1324002f04cb000bc133c002f04d3000bc135c002f0693000bc13a4002f04ed000bc13bc002f05ad000bc06dc002f04f1000bc1844002f05eb000bc070c002f0487000bc0384002f05a5000bc1aa4002f05a7000bc114c002f0451000bc1224002f044f000bc19a4002f046b000bc19f4002f059d000bc194c002f04a1000bc16ac002f04eb000bc00cc002f043d000bc0d3c002f0347000bc0d34002f037f000bc11cc002f01f7000bc16ec002f047f000bc0154002f05ff000bc086c002f0231000bc10fc002f04d9000bc127c002f0477000bc136c002f0011000bc18cc002f0615000bc05ec002f005b000bc026c002f0089000bc025c002f041d000bc0394002f002b000bc005c006f0135001bc1a7c006f03350261400ce001600338001800ce091200338227800ce006603948005c12a4001700030005c11740017063f0005c12ac001704a70005c1954001706710005c002c006f0041001bc1294006f05190251400ce083200338002800ce091e003380e1800ce090e003380de800ce091a00338245800ce0b8600338242800ce0cbe00338237800ce08e200338256800ce09520033833c800ce096e0033825c800ce097a003382cf800ce098200338262800ce099200338265800ce099e00338269800ce09ae00338349800ce09d200338276800ce09de003382d6800ce036e00338278800ce01c200338001800ce08ba003382d2800ce0d52003382d3800ce08a600338244800ce0cce00338235800ce0cfa003382ce800ce0ca600338250800ce0b5600338275800ce0882003381b3800ce06ba003381b2800ce07020033823a800ce03ee003382dd800ce090200338355800ce048600338102800ce046a0033821d800ce093e0033823b800ce0c3200338011800ce0c660033803b800ce02ea00338045800ce012e0033804e800ce010a00338071800ce005a0033809a800ce097e0033819580b7a002f0003000bc1174002f0467000bc0014002f048f000bc11bc002f0471000bc12b4002f04a9000bc19e4002f04b7000bc12e4002f066d000bc12ec002f01bd000bc1234002f048b000bc170c002f0485000bc197c002f04bd000bc167c002f04c1000bc1314002f04c9000bc132c002f04cf000bc134c002f04d7000bc1a4c002f04e9000bc13b4002f04ef000bc16b4002f01b7000bc13c4002f0611000bc17ac002f0457000bc070c002f0487000bc18fc002f04ab000bc129c002f0655000bc1694002f06a9000bc169c002f0489000bc113c002f0033000bc128c002f0037000bc0104002f00170022c0e54008b03270022c0d74008b03d70022c195c008b05bb0022c0f04008b03cf0022c0e940b710041820c80106000a00418247801060386004182438010600060041822e801060b4a004182d38010608a60041824480106090a0041832f8010608de0041823880106095a00418254801060cf20041825b8010609720041825e801060b3e0041826080106098a00418264801060996004182678010609a60041826b801060cd600418235801060cfa004182ce801060ca600418245801060b86004182d58010609d6004182168010603c6004181898010606320041818580106093e004182408010608fe0041826380106009a00418007801060d2e004183408010600560041808e801060bd2004180bf8010602f2004180b98010608ee0041830c8010604620474801bc122c006f05c3001bc1214006f065f001bc11bc006f0471001bc12b4006f04a9001bc19e4006f04b7001bc12e4006f04bd001bc167c006f04c1001bc1314006f04c9001bc132c006f04cf001bc134c006f04d7001bc1a4c006f04e9001bc13b4006f04ef001bc16b4006f0005001bc123c006f066d001bc12ec006f01b7001bc13c4006f01c3001bc121c006f046b001bc000c006f045d001bc1694006f05a7001bc00cc006f0649001bc0cdc006f063f001bc12ac006f04a7001bc1954006f04a3001bc1064006f0467001bc06f4006f048d001bc1844006f05eb001bc115c006f00e1001bc1aa4006f0453001bc1144006f0489001bc113c006f05e7001bc1244006f067d001bc1674006f04a1001bc126c006f0497001bc194c006f05ab001bc13ac006f043d001bc0d3c006f0347001bc0d34006f037f001bc0e1c006f0473001bc07dc006f05bb001bc11fc006f0055001bc030c006f05ff001bc086c006f0231001bc10fc006f03cd001bc0f2c006f04d9001bc127c006f03e5001bc11dc006f02b5001bc11ec006f05b9001bc195c006f04db001bc0ebc006f05c9001bc1854006f0061001bc05ec0135) (ReplayFast.packedGroup 4 0x2182358008608de0021823880086095a00218254800860cfa002182ce800860ca6002180018008609120021822e800860b4a00218229800860b4e002183548008600560021824f8008609420021800b800860bda0021823b800860cf20021825b8008609720021825e800860b3e0021826080086098a00218335800860bde002182638008600520021800280086091e00218242800860cbe002182648008609960021834b8008606e6002181bb80086088600218336800860976002180058008608320021823380086037a00218246800860916002182e180086099e002182698008609ae002183498008609d2002182768008609de002182d680086036e00218278800860c22002182f5800860386002182438008601c20021831f80086095600218253800860caa0021833880086089e00218330800860b760021821f800860b26002182ca80086004200338019800de0be60037810d800de08e60037834f800de06620037819a800de066e00378268800de090200378252800de020200378095800de00920037808a800de023a06268019c0cac006704270019c169c006704530019c07dc006702030019c0814006705db0019c0b7c006702e10019c1114006706ab0019c156c0067042b0019c0cd4006705bd0019c0bdc0067069f0019c16a4006704210019c1514054d002b8121800ae047a01f68010c11fc0043046b0010c11bc004304710010c12b4004304a90010c19f40043059d0010c12840043))
def a13 : List (Nat × Nat) := [(5,0x1a20b104f020408201e), (11,0x1dc0c0058827810201e), (16,0x1cc0c0058827810201e), (21,0x7883901680b10528288122084)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4cb0020c133c008304d30020c135c008306930020c13a4008304ed0020c13bc008305ad0020c06dc008304f10020c005c0083035d0020c16ec0083046b0020c0d94008306ab0020c114c008305a70020c0d9c008301f70020c0d3c008300210020c11fc008305ab0020c13ac008304750020c10ec008306190020c1204008300e10020c19ac0083067d0020c1674008304a10020c110c008305ef0020c17b4008304c70020c11dc008306970020c00a4008301270020c17a40083009f0020c01dc0083011f004540086063200218195800860b46002182c180e3a002f000b000bc0014002f048f000bc11bc002f0471000bc12b4002f04a9000bc19e4002f04b7000bc12e4002f066d000bc12ec002f01c3000bc121c002f01bd000bc1234002f0003000bc1224002f044f000bc12f4002f059f000bc199c002f00170010c12fc004303190010c0d340719001780058005e000a001782478005e08de001782388005e095a001782548005e0cf20017825b8005e0972001783368005e0976001780e18005e090e001782458005e0b86001782428005e0cbe0017825e8005e0b3e001782608005e098a001782648005e0996001782678005e09a60017826b8005e0d26001782748005e09da001782778005e0b5a001780db8005e09e2001780018005e08ba0017831f8005e0956001782538005e0caa001783388005e0b4a001783548005e08a6001782288005e0912001782278005e0cd6001782d58005e09d6001782728005e08d60017833e8005e0b3a001783298005e09420017800b800860be6002182398008600aa0021826c8008609b60021826f8008609c2002182738008600420041803e80106085a0041818980106063e004181858010609020041824f80106098e00418056801060d020041834b801060bfa004182f480106023a0041831380106009a004180248010609460041828c812920043048b0010c170c004305ab0010c13ac004304e50010c12140043065f0010c11bc004304710010c12b4004304a90010c19e4004304b70010c12e4004304bd0010c167c004304c10010c1314004304c90010c132c004304cf0010c134c004304d70010c000c0043045d0010c1694004306a90010c1144004304530010c005c004305f30010c11cc004300550010c1364004304db0010c13840043000b0010c00140043048f0010c19b4004304bb0010c070c004304870010c1a4c004304e90010c13b4004304ef0010c16b4004301b70010c13c4004300e10010c169c004304890010c113c004306650010c19ac004306690010c11ac0043067d0010c1674004304a10010c110c004305ef0010c17b4004304c70010c11dc004306970010c00a4004300a50010c006c0043038d0010c10f4004305790010c13740043005b0010c03bc004300890010c047c004301510010c044c0043014d0010c04c4004301270010c06340043046d0010c130c004304cd0010c183c0bad001b82358006e08de001b82388006e095a001b82548006e0cfa001b82ce8006e0942001b823b8006e0cf2001b825b8006e0972001b825e8006e0b3e001b82608006e098a001b83358006e098e001b80148006e0ca6001b82428006e0916001b82168006e0626001b818f8006e0902001b824f8006e0bd2001b80088006e023a001b808f8006e005e001b80448006e00360021802c8188a002f000b000bc0014002f048f000bc11bc002f0471000bc12b4002f04a9000bc19e4002f04b7000bc12e4002f066d000bc12ec002f01c3000bc121c002f01bd000bc1234002f00e1000bc000c002f045d000bc1694002f06a9000bc169c002f0453000bc1224002f044f000bc1214002f065f000bc12f4002f059f000bc1304002f04c5000bc1324002f04cb000bc19ac002f046b000bc19f4002f059d000bc194c002f04a1000bc122c002f0475000bc07dc002f034f000bc0e4c002f038d000bc110c002f05ef000bc17b4002f042d000bc0c4c002f031f000bc131c002f0477000bc1204002f049f000bc1a5c002f0029000bc027c002f05e9000bc008c002f011d000bc047c002f002f000bc022c002f0007000bc01d40c45000b80018002e08ba000b82338002e000a000b82478002e08de000b82388002e095a000b82548002e0cf2000b825b8002e0972000b83368002e0976000b80de8002e091a000b82458002e0b86000b82428002e0cbe000b825e8002e0b3e000b82608002e098a000b82648002e0996000b82678002e09a6000b826b8002e0d26000b82748002e09da000b82778002e0b5a000b80db8002e09e2000b83088002e0bd6000b80e18002e090e000b80708002e0b4a000b83548002e0b4e000b82298002e0912000b82278002e0cca000b83358002e08d6000b833e8002e0b3a000b83298002e0942000b82d58002e09d6000b820c8002e00160017800b800860886002181bb800860bde002182f68008606e6002182638008608ee0021834b8008600520021801580086093e00218010801060aea0041821d801060b02004182c18010600660041823f801060d3a004180988010600820045823a8011603ee0045830c8011604060045803b80116077a0045804580116064e0045808f80116099a004580768044a0083046b0020c11bc008304710020c12b4008304a90020c19f40083059d0020c194c0083049f0020c19e4008304b70020c12e4008304bd0020c167c008304c10020c13140083066b0020c131c008301310020c1284008304770020c00a4008304190020c114c008304850020c122c008305f30020c0874008304730020c0044008300370020c1204008305e90020c04740083011f0020c00bc008300890020c006c008300590311400de08560037819a80bca006704530019c169c0067002b0019c109c0067032b0019c176c006705a30019c0b84006702030019c1aac006704010019c14bc006701dd0019c07dc0067042b0019c0cd40067050d0019c086c0067021d0019c0d0c0067069f0019c0bdc006705690019c10a40a95) (ReplayFast.packedGroup 4 0xb80028002e091e000b82548002e0006000b822e8002e0c7e000b82558002e094e000b832a8002e0ce2000b82d28002e0d52000b82d38002e08a6000b82448002e089e000b82458002e0b86000b82428002e0cbe000b82378002e08e2000b82568002e0cf2000b825b8002e0972000b825e8002e0b3e000b82608002e098a000b82648002e0996000b82678002e09a6000b826b8002e0d26000b82748002e09da000b82778002e0b5a000b83358002e0cda000b82d58002e09d6000b82728002e08d6000b833e8002e0b3a000b83298002e0976000b80db8002e037a000b80e18002e09e2000b82468002e090e000b80058005e002e004181b38010606ba004181b28010608ea004180fb801060b7600418240801060d560041830b80106069e0041826d8010609be004182708010609ce004180108010608fe004180208011600fa0045821680116063e0045818580116093e00458263801160156004583408011600460045834b801160bfa004582f480116023a0045801780116005a0045800780116009200458251801160a3204a48020c113c008300030020c1224008300050020c123c0083046f0020c11c4008304ad0020c12a4008306790020c12dc008304b90020c19b4008304bb0020c06f40083048d0020c070c008304870020c002c0083045d0020c1694008306a90020c122c008305c30020c12140083065f0020c12f40083059f0020c1304008304c50020c13240083))
def a14 : List (Nat × Nat) := [(5,0x60027810201e), (13,0xf1070834419c0ae04f01b80bc04901f00c005201e), (16,0x2000f907883a01ce0e10648310160070), (25,0x3661a508003f41f20f607883b01d40e807203841a00ce06483181620a204201f00f0060), (27,0x3f41d80e1068033418808c)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1832f80006099200018265800060d2e000181808000609020001822080006085a000182f08000608a200018245800060b86000182678000609a60001826b800060d26000182748000609da00018277800060b5a000182d58000609d6000182f480006001e0001808d80006035e000180b280006000200158246800560362001582788005606ce001581ae8005608ea001582dd800560142001580408005608760015823b800560c32001580818005602c2001580ce8005608f60015814a80056055202c68000c00140003048f0000c12140003065f0000c11bc000304710000c12b4000304a90000c19e4000304b70000c12e4000304bd0000c167c000304c10000c1314000304c90000c132c000306970000c1204000300030000c12240003046b0000c1174000305a50000c114c000305a70000c1aa40003000b0000c019c0003044f0000c0e4c000304410000c17840003063f0000c12ac000304a70000c1954000304510000c122c000305c30000c133c000304d30000c135c000306930000c13a4000304ed0000c13bc000305ad0000c19f40003059d0000c1284000305ab0000c13ac0003002f0000c11cc000301f70000c0154000300150000c01ac000300a70000c0254000303670000c0d84000302230000c1364000304770000c10ec000304f10000c1754000302c30000c0b1c000304db0000c1854000301a10000c11e40003026b0000c0aa4000301030000c128c0003047b0000c05840003007f0000c188c000303ff0000c03c4000300350000400be0882002f8238800be08d6002f8001800be0912002f822e800be0b4a002f8229800be0b4e002f8354800be0016002f8033800be0bc2002f8002800be091e002f8233800be089e002f8245800be0b86002f8242800be0cbe002f8237800be095a002f8254800be0cf2002f825b800be0972002f825e800be0b3e002f8260800be098a002f8264800be0996002f8267800be09a6002f826b800be0d26002f8274800be09da002f8277800be0b5a002f82d5800be09d6002f8272800be0be6002f8134800be08ea002f8161800be058a002f830b800be0142002f8211800be09b6002f823b800be09c2002f8156800be08f2002f8345800be09e2002f81b5800be0342002f82ba800be0356002f80c781372002f0003000bc1224002f0301000bc10b4002f0471000bc11ac002f045d000bc1694002f0453000bc169c002f06a9000bc002c002f0067000bc1784002f0005000bc123c002f0467000bc113c002f048b000bc170c002f0485000bc197c002f046f000bc12b4002f04a9000bc19e4002f04b7000bc12e4002f04bd000bc167c002f04c1000bc1314002f04c9000bc132c002f04cf000bc134c002f04d7000bc1a4c002f04e9000bc13b4002f04ef000bc16b4002f0673000bc1354002f0323000bc06d4002f01bb000bc1914002f04f1000bc1234002f0611000bc0d9c002f05eb000bc07dc002f0457000bc09a4002f02c3000bc0b14002f068b000bc0f84002f025101e04004608e200118235800460006001182448004608ba001182d28004608a6001182d3800460d52001180058004600ce0011800280046091e00118233800460916001182e180046090a0011832f8004608de001182568004609520011833c80046096e0011825c80046097a001182cf800460982001182628004609920011826580046099e001182698004609ae001183498004609d2001182768004609de001182d6800460ce60011833e800460b3a00118250800460bce0011824880046080a0011830f800460052001182368004608ee0011818f8004609aa001180da8004603760011827880046091a001183088004606ce001181ae800460bd6001180fb800460b760011822b8004603f2001182d7808aa001f00050007c123c001f04850007c197c001f046f0007c11c4001f04ad0007c12a4001f06790007c12dc001f04b90007c12f4001f059f0007c1304001f04c50007c1324001f04cb0007c19ac001f04c70007c1a5c001f00030007c1224001f046b0007c1174001f05a50007c114c001f05a70007c1aa4001f000b0007c019c001f044f0007c0e4c001f03010007c1204001f04410007c10b4001f05e10007c18fc001f04ab0007c129c001f06550007c19c4001f04510007c122c001f05c30007c133c001f04d30007c135c001f06930007c13a4001f04ed0007c13bc001f05ad0007c19f4001f059d0007c194c001f04a10007c16ac001f04eb0007c17a4001f01250007c0474001f011b0007c0594001f000f0008c11d4002305f30008c0254002303670008c0d84002302230008c11cc0023043b0008c13c4002300550008c06c4002301a10008c06d4002304d90008c1234002304870008c136c002306470008c0c7c002306150008c1754002302c30008c127c002301030008c11e40023026b0008c0044002f0627000bc0584002f04a3000bc00bc002f04f9000bc13cc002f0623000bc0ffc002f00f1000bc01740001000f80018003e0912000f81808003e0902000f82208003e085a000f82388003e08d6000f822e8003e0b4a000f82298003e0b4e000f83548003e0016000f80338003e0bc2000f80028003e091e000f82548003e0c7e000f82558003e08ce000f82278003e0916000f82e18003e090a000f832f8003e08de000f82568003e0cf2000f825b8003e0972000f825e8003e0b3e000f82608003e098a000f82648003e0996000f82678003e09a6000f826b8003e0d26000f82748003e09da000f82778003e0b5a000f83398003e0cfa000f82ce8003e082a000f80fb8003e000e000f818f8003e0c8a000f826a8003e036a000f80dd8003e09e2000f82468003e0c22000f81348003e0bd6000f81618003e058a000f822b8003e0d16000f81f08003e04a203c08003c129c000f06550003c19c4000f06530003c1284000f049f0003c008c000f002f0003c00b4000f000f0003c001c002f04a3000bc188c002f0519000bc0414002f04a5000bc13ec0219) (ReplayFast.packedGroup 3 0x4b90000c12f40003059f0000c1304000304c50000c1324000304cb0000c133c000304d30000c135c0003066b0000c122c000305c30000c16ac000304eb0000c11ac000304c70000c0004001f01790007c05cc001f06190007c1854001f04750007c136c001f05f30007c1364001f005502394000608d6000182378000608e2000182568000609520001833e800060b3a00018329800060006000182448000608ba000182d28000608a6000182d3800060d52000180058000600ce000182278000607260001821380006002e0001818f80006093e00018323800060cf20001825b8000609720001825e800060b3e0001826080006098a0001833580006098e0001800880006000a0001824780006090a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xf82358003e0006000f82448003e08ba000f82d28003e08a6000f82d38003e0d52000f80058003e00ce000f823b8003e0d46000f80fc8003e0b5e022a8000c00140003048f0000c000c0003045d0000c1694000306a90000c169c000304530000c1144000304850000c197c0003046f0000c11c4000304ad0000c12a4000306790000c12dc0003) (ReplayFast.packedGroup 0 0x3e08e2))))
def a15 : List (Nat × Nat) := [(0,0x7703a01a20ce04f020409201e), (3,0xb4c5680a60440198090036014009e04d02480c005a00e), (7,0xee073833c1660a904f020405c01e)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4ed0016c13bc005b05ad0016c1994005b01b50016c06ec005b04f10016c1234005b02690016c0044005b06370016c0b2c005b04dd0016c0ef4005b068b0016c03d4005b03a702664003e0916000f82e18003e0b56000f82758003e09ca000f82428003e0cbe000f82378003e08e2000f82568003e0952000f833c8003e096e000f825c8003e097a000f82cf8003e0982000f82628003e0992000f82658003e099e000f82698003e09ae000f82358003e0006000f822e8003e0b4a000f82d38003e0d52000f82298003e08ea000f830b8003e09b6000f82708003e03ee000f833e8003e0b3a000f82508003e0cd6000f82448003e0002000f82f78003e098e000f82f68003e08ee000f80148003e000a000f82478003e0d2e000f82218003e085a000f80058003e0ce6000f82118003e001e002d826e800b6002a002d826a800b60376002d8246800b604d2002d8011800b6023e002d80d6800b60226002d808a800b60a16002d807a800b60356002d82838198a004700030011c1174004705a50011c114c004704510011c11d4004700530011c11ac004706a90011c11c4004705a70011c07dc004704770011c12240047000b0011c019c004705e70011c12440047046f0011c12b4004704a90011c19f40047059d0011c12840047049b0011c125c004700170011c0284004700810011c11b4004700870011c1044004700650011c0834004701d902494005e0116001780448005e00ea001780328188a002b046b000ac11bc002b0471000ac12b4002b04a9000ac19f4002b059d000ac1284002b0679000ac12dc002b04b9000ac12f4002b059f000ac1304002b04c5000ac19ac002b04c7000ac11dc002b0029000ac10b4002b045d000ac18fc002b04ab000ac1694002b0451000ac1224002b0653000ac1214002b048b000ac0c4c002b0319000ac0c7c002b0481000ac11fc002b049f000ac17a4002b00a1000ac0494002b011d000ac047c002b0007000ac020c0115000f82458003e0b86000f82d58003e09d6000f82428003e0cbe000f82378003e08e2000f82568003e0952000f833c8003e096e000f825c8003e097a000f82cf8003e0982000f82628003e0992000f82658003e099e000f82698003e09ae000f82358003e0006000f822e8003e0b4a000f82d38003e0d52000f82298003e08ea000f830b8003e09b6000f826f8003e09ce000f833e8003e0b3a000f82508003e0cd6000f82448003e0002000f82f78003e098e000f82f68003e08ee000f80148003e000a000f82478003e0d2e000f82218003e085a000f831f8003e0956000f83298003e0aea000f82718003e001e00158246800560376001582438005606260015818c80056063e001582408005608fe0015824f8005602d2001582f48005601420015809280056023a00068007c11c4001f00030007c1224001f045d0007c1694001f06a90007c0004001f05ed0007c11dc001f04750007c122c001f05c30007c16ac001f04eb0007c1214001f065f0007c11bc001f04ad0007c12a4001f06790007c12dc001f04b90007c12f4001f059f0007c1304001f04c50007c1324001f04cb0007c133c001f04d30007c135c001f046b0007c169c001f04530007c185c001f04db0007c137c001f04e70007c15d4001f04e30007c01dc001f05810007c108c001f04510007c014c001f01f70007c19f4001f059d0007c1284001f066b0007c17bc001f04c70007c00a4001f03710007c110c001f042d0007c002c001f00670007c0014001f048f0007c119c001f044f0007c1a4c001f04e90007c13b4001f04ef0007c16b4001f06650007c194c001f04470007c09a4001f01890007c0ef4001f05310007c0b6c001f047f0007c003c002b04f1000ac06d4002b0487000ac0c4c002b031f000ac0c9c002b0481000ac127c002b04cd000ac040c002b00a1000ac03b4026d000f82d38003e0c92000f82188003e0bc2000f82258003e0c22000f814f8003e0bd6000f81618003e08ae000f83238003e0a86000f832d8003e0d3e000f82a68003e0892000f8141816fa0003042d0000c11c40003046b0000c000c000304890000c1174000305a50000c114c000305a70000c1aa40003000b0000c019c000305e10000c00140003048f0000c119c0003044f0000c122c000305c30000c12140003065f0000c11bc000304ad0000c12a4000306790000c12dc000304b90000c12f40003059f0000c1304000304c50000c1324000304cb0000c133c000304d30000c135c000306930000c13a4000304ed0000c13bc000305ad0000c19cc0003066b0000c199c000305ab0000c13ac000303930000c003c000304c70000c0004002b0697000ac12fc002b0319000ac1354002b01b5000ac06ec002b04f1000ac1234002b0611000ac0d9c002b035d000ac17ac002b0475000ac07dc002b05bb000ac115c002b0617000ac0044002b04db000ac108c002b05af000ac137c002b04e700364003e0006000f82448003e0602000f82408003e0882000f82168003e08e2000f82358003e08ba000f82d28003e08a6000f82d38003e0d52000f80058003e00ce000f82f08003e000a000f82478003e08ce000f82278003e0916000f82e18003e090a000f832f8003e08de000f82568003e0952000f833c8003e096e000f825c8003e097a000f82cf8003e0982000f82628003e0992000f82658003e099e000f82698003e09ae000f83498003e09d2000f82768003e09de000f82d68003e0ce6000f833e8003e0b3a000f83298003e0942000f82d58003e09d6000f81878003e0616000f824f8003e09aa000f80da8003e0376000f82788003e091a000f83088003e06ce000f81ae8003e0bd6000f823a8003e03ee000f82dd8003e08ae000f80118003e04d2000f821d8003e0c32000f800780056082e00158319800560142001580ba8005600ee001580088005608460015804580056012e0015804e80056005a0015804280056081e0015821080b0a002302690008c18dc002302cb0008c1adc0d15) (ReplayFast.packedGroup 3 0x2d826d800b609c2002d80fb800b60cfa002d82ce800b60942002d8335800b60912002d8000800b60bde002d8263800b60bda002d823b800b60052002d8002800b6091e002d834b800b60886002d8216800b60226002d8016800be090e002f8189800be0632002f8240800be0bd2047e8016c11c4005b046b0016c000c005b04890016c1174005b05a50016c114c005b05a70016c1aa4005b000b0016c019c005b05e10016c0014005b048f0016c119c005b044f0016c122c005b05c30016c1214005b065f0016c11bc005b04ad0016c12a4005b06790016c12dc005b04b90016c12f4005b059f0016c1304005b04c50016c1324005b04cb0016c133c005b04d30016c135c005b06930016c13a4005b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2d8245800b60b86002d82d5800b609d6002d8272800b6090a002d832f800b608de002d8238800b6095a002d8254800b60cf2002d825b800b60972002d825e800b60b3e002d8260800b6098a002d8264800b60996002d8267800b609a6002d826b800b608d6002d8001800b608ba002d82d2800b60b4e002d8354800b608a6002d823a800b60c2e) (ReplayFast.packedGroup 0 0xb6001e))))
def a16 : List (Nat × Nat) := [(0,0x1dc0e8068827810201e), (7,0x3a01a20bf056027810201e), (8,0x38010007e83e41ce0c105f02d01600a905102100f0040), (10,0x3841a20ce05702780e006e02f00f805a01e), (11,0xaa812e05701b80ce03e01800bc05a00e), (17,0x9703a01700ae056027810206e03380f803c00e), (22,0x5381d00d1056027810201e)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4b70017c12e4005f04bd0017c167c005f04c10017c1314005f04c90017c132c005f066b0017c000c005f04890017c1174005f05a50017c1aa4005f05ef0017c131c005f06970017c17b4005f04770017c110c005f046b0017c114c005f05a70017c002c005f00670017c1784005f044f0017c191c005f00150017c0b14005f00df0017c097408f1) (ReplayFast.packedGroup 0 0x17c12b4005f04a90017c19e4005f))
def a17 : List (Nat × Nat) := [(23,0x25507783841a20be054828813c08103f80b404401e)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<866 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<866 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<866 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<866 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<866 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<866 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<866 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<866 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<866 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<866 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<866 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<866 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<866 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<866 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<866 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<866 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<866 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<866 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<866 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<866 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<866 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<866 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<866 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<866 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<866 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<866 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<866 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<866 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<866 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<866 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<866 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<866 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<866 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<866 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<866 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<866 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<866 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<866 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<866 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<866 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<866 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<866 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<866 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<866 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<866 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<866 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<866 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<866 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<866 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<866 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<866 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 29, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<866 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<3293) : outRef i%2≠0 → outRef i/2<866 ∧ newAt (outRef i/2)=i := by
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
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<3293 → wantedMask (newAt (0+i.val))=get4 s18 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<3293 → wantedMask (newAt (64+i.val))=get4 s18 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<3293 → wantedMask (newAt (128+i.val))=get4 s18 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<3293 → wantedMask (newAt (192+i.val))=get4 s18 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<3293 → wantedMask (newAt (256+i.val))=get4 s18 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<3293 → wantedMask (newAt (320+i.val))=get4 s18 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<3293 → wantedMask (newAt (384+i.val))=get4 s18 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<3293 → wantedMask (newAt (448+i.val))=get4 s18 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<3293 → wantedMask (newAt (512+i.val))=get4 s18 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<3293 → wantedMask (newAt (576+i.val))=get4 s18 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<3293 → wantedMask (newAt (640+i.val))=get4 s18 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<3293 → wantedMask (newAt (704+i.val))=get4 s18 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<3293 → wantedMask (newAt (768+i.val))=get4 s18 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 34, newAt (832+i.val)<3293 → wantedMask (newAt (832+i.val))=get4 s18 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<866) : newAt i<3293 → wantedMask (newAt i)=get4 s18 i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
