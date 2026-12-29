import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
  let v : Nat := (if page < 17 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x4f013378cdd367cd93364817405e02140848211365c20d364020c3630cec045cce20450cdb044c2800a082850a982921ac06a11e5c78b1a6479a05a816c177c7c808001fd07f07a21e7879d07e079007d81f41e1c7861ba40fd03f06b403e06ae1a986a503dc0f603d469d1a700f4 else 0x3c5c90b553d54e2720f373cd890d5989661271cf3554b89983c4e9f5a7669cca6b697d598c73835987561d007c41ef0db91e9c7bb36e29d8a5f064e32ac669194c660516c5e951914555151453a6ae97b14dcd5015a454714ea9aa118c47913844e540de9793d582f10bcc2f70c3c2fe) else (if page < 3 then 0xd203550d39a4a692422f6b2c22d08ac22a6ad82296ab82286aada5904b812d698c12b04a9a5404a5a5369381286932a01a76a9cda6ba97e2e40bab2e94b9c506967961f8b564c6167459c8b524ba5798599cae82c34b08557d55e2c3155446255533d64915244d74927e49f53d509a3 else 0x6f78a426f74a7f28f9bc329f9eea6f08a8f2901bd02a35f8d6f3ca7ca97ea06a7ee9836a5c7631dd07641da9adb79caa05a7ea98268cc6751a0c67b69c46f817cc5f5798aa45a89a9b1a605a8c16085a5164dacda912a03128c4a412bc4fa710dc3170bea24a80a9dba6be97f0d18347)) else (if page < 6 then (if page < 5 then 0x3e5e1c63fb5bf83e54fe86fd4fe73e58fea6fdcfe9a9cea6ea982a59a922a29a81e9fca7829b4a610be72fb4c002fecbf2826cb3977edfa22d6dde78260b6477e0b5c77d5f9f2d7df9c779a02877ba0502bb4b248144b222c69ef92c79ef77441d1a8090aa22919be22910aa07fc8a9c else 0x5c45fdc5ccd72e5c4d7245c71ff68d1633d7cd16b85b5d6b75ad16d65ada3405b4dfb5864d6cf8bdd5a456795c9568d5c67c515a28c695c57c45f0d5702a49a615e3150d942f793d42c50d538e784535f4d6d37f7815382782225d4e19e0c87a90de480a21d47f9d3885e1b166fecf98) else (if page < 7 then 0x93045ab132c18d026d9d885299cd674614367e59d4851a14f8b459e885223ab67ce1518b4e1558b5e3a7aa72a88a932a2da62207b618985d616988f625a09c62760a4aa6ea87a92e98780d97d25f3180b818a2258191811a5dd7845e160308beea94aa1aa62a92aa2ba8269fea6da986 else 0x941a5059410dee9c525039c4e7039bf0cc03304d4135224d193426fd933cd459be64ce9be0c0994c087321d087822308812b60ad7995cad29818ad598de63398e077b1ff87f893fe63a93f07fb98da4fb93e87f998ca4f9982c6861a1c6891c9071e1c764c71c826091c6e4c3930a605))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x99067239edd4f753ed4ff9c2e6169c2944d52927a39e092914ad92924a9d29d978a5df9c8a5de9786755978271c977671b445d13f446112f448e5c8971670597125c79d4a5c69c025c39bfe74f9d3a73a94e0e603988e7539a101140426fe9c6500e9bda6f59c5cd7d35f8deb37c6721 else 0x9a8e77e9e0277c62ce6a79e066a29f426a49df67ce5f79822609a68560a58239da2689609676b9a127bd9a1a7679daa7699f817395cd976d998577b5dc26675dd27399982736997a7b9998e7359ce265f9f326659cde7b69cd27b59f29625592162b58a26409ca263f9c916e85bba644) else (if page < 11 then 0x73d5cd4a1ea877a1ce53a6d31b4d6d59b51a17e84a7046850a121a9d6a7daf19449af06bda5106bbe50f6bd250e9436844a0c1a3c68dda396a0a4db6a064da6a01a85935da84935a82da0b26be650596165419496515a079b2a6cc9f7a6c89b35a069f7e6c99fea6cb9f7680961bd8ad else 0xa33607881d28cca32e0187f8dfe280260058036670804e676803266fa19e00699ce66d99ca8c999d666ea19a674a35e865803a671a31a862a315f7e7d61f607d65f5d7d6e64e7f31fd2a339ecd7ac1ebd7ac9eb37ad5f2298a6626a2d1e8ba2f1e8aa2e68b6a2d5e36769ddbb76d1dab)) else (if page < 14 then (if page < 13 then 0x89be2739e162799e2e8a39e1e89fa472789a28692ba4c620688d277088ce775a24e7719dce929878a1ae86921da9d0a7419d1e86d9d12743a1a69119d1a745a1ae9199b1211c846e8a6858208582260b882ca6a9a26a0baa2720b6a2620bba2760b7a36e899a3c28d99a36070a22a68e else 0x8ec27e19f923ba8ec67e5a49a3b28ee67e6a49e3338d2e7d29f567d3a3823528d627daa38691f9f628dfa50630a8c863289f123279f1e8d39f0232ca34a32b9f168d1a4fe2ee9e3a2c78af62c58b0e2c08baa799a2b62eca2be8aba48a79ca2b2923a4c292189c27869e227849e2a8a2) else (if page < 15 then 0x920e47f921e488a0568169242819a426817924681aa42a81ca4ee818a06e90ba07693ca07a93da53246c9196464918e462918680aa02e80ea40a811a036904a04a938908a41d906e41a906241990da8009ffe802a012437a00e94e8f6a3de8f768f4a3da7db8e9239a8e663988e5e3af else (if page < 16 then 0x837460f7d3060d7aaddbf73806096d9190c18114eb4ab0601227c5fb8a2442e836842d7d2c42b7aa442a72e44286d85908108c42153a84204a0441f107889e1060f7f3df4f793dd0f5c3ce4f06292493124b892d24b092b24a4922247091b24689192460916243890c24247de1ebc6a2 else 0x531d4c552ed4ba52dd4b352a5265496524d4929248490d23648c92bf48b922d487d21c43f50ef43a90e943950c238c8e1a38362933244c8d3231ec6322dce332259583218c853210c8232048602164856214484c2120844210c840229c83620d082a207c814203c80b22988038a3c610))))) else (if page < 25 then (if page < 21 then (if page < 19 then (if page < 18 then 0x8e4133027eb1fac7ab0eac22affabde2828a0227d8305f3f7cddf337a7de977a4de8e75f9d6e758dd5e7295ca3727dc987221c8271f9c746c95b156c31b0a6c022c9689a12f6889f786885a2073c1a1d636d8c9631196662dd60d57fd5fd57e55f357c95f157bd5ee57b54d553394cb else 0x45a0ec14b552d33b70c833200c7d30908c222fcb0022b8b4d1e8c5ae2c520332da0b275e70b622d54b212c40afb18085fa17e5e5750e5428305c39113c84de17605c516d04d7176c5c216bc1ec07a850913b00eb03a441d10584150e30379085c1fe07a41e704740fe03ec0ea03a00e6) else (if page < 20 then 0x96ca54492c64ea942650093fa4f393c64ed93ae4e993524c8931a4ba92ca49693be4d593024b7927d49d526e2f642a9c5d42a61ec87a1ae7863218934e9a7c85da2ff87ce1ee864a18d85ee17785cdc5279e5c4f808de456ec9d097781dde6e81cff687da1a419579641894193c10f02 else 0xa2aa861a182887a25e896a17a8849d667569eb67ef9d5e7339cca7659dee7309b866ce99666589a026559a7a65698f263b975e69d98e65c096fa611984268195d27f29aba6a69a4268899fa5f094766d1955e54897465c194f65ec97925dc94fa5bb978e5da93da4f496f64bd92ee4b9)) else (if page < 23 then (if page < 22 then 0x8b09f630f71ec839921118a6089476b9db784240400c60ff375b18413c9ca719ebe8c39ec68c29ec28c1a50293ea20692c9d6e92aa4a272a9cb672ca16a91d9cae9189c3270f9c3a841a45670da102912a4426dca09e92da47a91ba45a913a43e87fa30287ca3c68bfa3be87da2fa8ed else 0x7d0926c8a15d8683361ad3a19f5a190467f59f5b379b601972e39ea272a4c5b18994d92f4e3e394aa57772a123514ce3eb4418bfd963a11d2ea249e6d159442fd12978d10445062929005cd23f18f862e6574c5073a887915e4dc539bc19318b59628dd000039e48919b7a12422622bf) else (if page < 24 then 0x546d11e0b8064a96764a094ec78464a90f521a08678bc0af600583d20f1de028aca2c655b5be137e229a5bd26b568ea1236d6e59c0b6572673725f90d7c2cb2fea3892428caf966863318c80276f7165a655a0582f3cbd47f54bea95ee373644c026650236909d686e2b782499630288 else 0x5c6963126e52b954194f4541d2a564f510314fe29f5cb10c80f3075a6ebde2c3d3e5710d5d0fa5a945921dc472d2fbcba20d4c55a64822aa5c798df4c08d5e42fa2a57759b7c9602135594de3284b89ea81597024f7e520067243f08d10d264842cc1e60a455e40be11915afb084db33))) else (if page < 29 then (if page < 27 then (if page < 26 then 0x685da1568617925e455267caa0218089f867b5ded873f1b8284de138908eb1cac6eb1aac66b16ac52b0dac32b09ac1ab05ac06afeabf6af6abc6aeeab82adcab5ead3ab4aaceab2aac7019248409a4be49ae20417b29124093c26309397a98a40b840790e9d329d3772dd0f334aa9914 else 0x143823f1140447095024d09201b706cc1b006b41b806c41ba06b00b102b80ac02d80b302bc0b802d00aa78e17e47f94d832dac2418c0630317803fe17dc082059627b8bca2cc85ae18285ba1e485b618885c95e0593d6504b052c04b0cb2d31e0c7531d0c732d20af92be08a862d58b6) else (if page < 28 then 0x87481d208e03527c5eb4967a2dd21b65018cc09f30669d9b0665a165e2cadd7b426776d4194864d593f22702273998e6594f0df44354e70928c89722009dd4aa42da55bc2c844b075895642e136287f48c723ad8781b5f8900c633180c5f31483f00fa83e90f88056012cd73143c51a else 0x1e8601d2c1063544f8e8892842bc5ee0a5e1abd22792f92578345336929e4bf7cb52f94bc22054a089a943342ce072d11c63cd53863bc9d649c0761865e0ce2099b3c2a489b30621dad4a0df3b9390ae15c3e0d87b818d821a55372cb944c2486186860d7d17b7a11016288386cc8865)) else (if page < 31 then (if page < 30 then 0x93c1d900dc9b6d0dc5b7f9b7c2df8b294f65bfcbde2f70a9d2bde2c823847c649d627e31a0103948cadc08701e631a984d9024201614219165790cb833e6d981a583d650d0d05dfcc6793a005e0180083357d8d3329a0d7433990164d92f12cacc6e08654c621be4a24bdd222547dcb3 else 0x12343515c0192f020184902fc15b5c9d72826e03446b08278383dafd6355b6083f8a5d049d9236a9816371e49ae6b11a5e04ca0e3722d8f03bfe2940d758bd5795545078cb0231ae5176dace6939a9b528c64c6903fc236847883776c8f3473421680dce6da204c8128a4489d63dd26e) else (if page < 32 then 0x52e4e1c509497c71cd42262fdafc21088415bd87447200e1b3865b9045a58de0ffd54927ac23808dc2a8068541f50862a7071dcf822ec9db276422071bcbcb54a965c50743162f24bd84026015247490f659588a041810108100d371d42ed401cd9d0cc4d95045420e6bf821808f44ce else (if page < 33 then 0x41d93318c498225fe3f0266497525e88f025f54231000979101040125f8f03064a50b0ec540c5091f4526dd4300b7542972258be25ed40d5c04976664a2a4100ce7d39b9cad71b54188a3142071b1aed08ee4aa1008bca71f49747289dcb911d55c25e1417260d52b6645c8418d8736 else 0x2b21260497764e10cc26000f10420be5))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 17 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x878e63c5fa9197117d7e887a52cb064d5a56534a5b01a008b21a108e06a669f51944503094c2f738018437b52d207a00013e8451542423d80bba6c105f48bb0fc667e80b0dec37b83a503e457979a082a7ab42a31fad93658e4109045d4d053451963479eae49b852b032897e12854d7 else 0x3f11e7e6c9562a46a249c94d5ea1b1b91a624a0c3f41819a64b51e997941e717b4df284c01a133a40de96f288214cc5b2719dda358ef8cfc83ec7bb20a467b04e44184c70bb966c17128e810a5417c4ea05e1fd7600008181c8cce8a6814b22b0ede3a3d02541b8dd9304546b0d28177) else (if page < 3 then 0x8ebdb722199d7379ec292662825fb1b91e40aeac6eb1bac6e8639b63b1b9c575e0ac6e03f2c6eb1b889815eac6e6d003987c1444e1702c6e0a3486e01785c767ee3c7b1b82423f94c4db1bac6e2058c5a46e8412121cb854d06c6e32066e42e195e08efde9197b68219a7a61e08111c8 else 0x7b16c6eb1b962867e64964b2ac6e084c31a0a3d6d2b1bac6e5b442b030a5c0934c22967f5a2a075623ee2e38787031814279f64d40e6a1ef099c00722c4b394b3c640099a5dc304a1a76709d01306d36db1b9bc1974c58e1859251b1b82628699e476c26c6e09a48ad799de7c7e96c6e)) else (if page < 6 then (if page < 5 then 0x461a2886aa53c8aa4353949a3ec0a3813a33b07da04c665cb1bac6eb1bac6eb1bac6e7e321a9b1b91bd533c352b1bac6e97a879f478e82a027d6ac4f52c6e3a56c6e3bd0c59b1ba6220a9261fb12c10bb1bac6e6e3013cb1ba4da58042a5b1ba5f70aec8e0309d9c10c7ac6eb1bac6e else 0x17ace988190ee41ade56e862d37030a9346643d77968ecfb76fc2c6e5df5b3bb1ba4b332d13043b64bd55974cb73820cb257b09017abec6e66bdc646441a051b6cc76668e3aa79d8c7107d9ea02e1cb365741da121d8d488ed99dd082c8d5a7f205a42302d82d85c2b0930c1d1e788d4) else (if page < 7 then 0x767a6e5070ec6eb1bac6e95f25d1145265b950d4674c612ff8e94bf5963cbd6459c3333f99345067c2c022980d571d639c4c063d6018c92d2e24b8b2e46c6e5c608fd5f5933245ac38b234d8b82ae534910fe04b45a9c1a7118c8575a59f20c9579a69005e461cd5a6676e6618196672 else 0xb1bac6eb1bac6eb1bac6eb1ba492b1b814db1bac6ea0a6c6eb1b9bdeb1bac6eb1bac6e1ae6c6e99cec6eb1b9ec422c18683f1659eb1ba238b1bac6eb1bac6e7552c6eb1b8144b1b86c0b1b86b83f9dc075bac6fc0768451578468775ac6e27379e905d90145760e6696c99c3607881aa))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x57fac6e8f06c6eb1bac6eb1bac6eb1b90a3b1ba454b1bac6eb1bac6e9236c6ea089466b1b8c4b1f3ac6e92cac6eb1bac6eb1b8c4cb1b82beb1b89291ba2c6eb1ba22088dc5e8b1bac6eb1bac6eb1b8c3a110ac6eb1bac6eb1b8883079c1e3756ec6e7599302b1b9164b1bac6eb1ba820 else 0x9656c6eb1bac6eb1bac6eb1bac6eb1ba6d2b1bac6eb1bac6eb1b86b6b1b8249b1bac6eb1bac6eb1bac6eb1bac6eb1bac6e75b6c6eb1bac6eb1bac6eb1bac6eb1b9d6cb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6e55b0c75089032bb1bac6eb1bac6e8ee651db1b8671) else (if page < 11 then 0xb1bac6eb1bac6eb1bac6eb1bac6eb1bac6e6d7ac6eb1ba049b1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1ba651b1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1b8c78b1bac6e else 0xb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1b80c8b1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6e070ac6e813ec6eb1bac6eb1bac6eb1b9fb4b1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6e)) else (if page < 14 then (if page < 13 then 0xb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1b81c1b1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1b981cb1bac6eb1bac6e7eb6c6e094ec6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6e else 0xb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6e5d401ea69b2c6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6e) else (if page < 15 then 0xb1bac6eb1bac6eb1bac6e9a92c6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1ba15cb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6e else (if page < 16 then 0xb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6e else 0xb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6e))))) else (if page < 25 then (if page < 21 then (if page < 19 then (if page < 18 then 0xb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6e else 0xb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1ba6a5b1bac6eb1bac6e) else (if page < 20 then 0xb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1b824db1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1b9731b1bac6eb1bac6e else 0xb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1b825eb1bac6eb1bac6eb1bac6e)) else (if page < 23 then (if page < 22 then 0xb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6e4d62c6eb1bac6eb1bac6e0922c6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6e else 0xb1bac6eb1bac6eb1bac6eb1bac6e1a4ac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1ba621b1bac6eb1bac6eb1bac6eb1bac6eb1bac6e) else (if page < 24 then 0xb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6e else 0xb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6e))) else (if page < 29 then (if page < 27 then (if page < 26 then 0xb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6e5eeac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6e else 0xb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6e) else (if page < 28 then 0xb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6e else 0xb1bac6eb1bac6e07a6c6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6e7f82c6eb1bac6eb1bac6e)) else (if page < 31 then (if page < 30 then 0xb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6e else 0xb1bac6e044ac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6e) else (if page < 32 then 0xb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6e else (if page < 33 then 0xb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6e5686c6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1bac6eb1ba0e6b1bac6eb1bac6eb1bac6eb1bac6eb1bac6e314ec6eb1bac6eb1bac6e else 0x2c6eb1bac6eb1bac6eb1bac6eb1bac6e))))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 17 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then (0xa903480c40535203901880a6a4062029012e901880a404b52069014809ea4062029013e901880a404f26053019805c028013808800d26053019806c02e013808800d4e02f013801f380bc04e007dc05e027003e701b80a404fb80a404e007a701780a404f780a404e007dc05e029013d48294052025a5014809400b4a03501480975014809400b4a02d0148096d014809400b1802c00e004001900b00500111804c00e004001900b00500111804c016004001900b00500111804c016007002000c80580111804c016007002000c80500113205900c80566404201900acc816403201799010806402f3201900b80566412e01900bc5812c03600f006002e01200345812c05600f006002e01200345812c05601b00780300170094b815c06e0179702b805c00f2e03700b801eb80dc02e0079702b807c02f2e03700f805eb80dc03e017dc03e017003d701b806402f5c032017003ee01900b801eb807c032017dc03e01900bf502a80d402b2a03500a8016a80d402a005aa03500e8057500e805400b2a05500c80565406a01900ad501a806402b2a01900a8016a806402a005d4032015002d500e806402ba8074032015e806402a005,0xda80d790d4a0d1b0ced0cbe0c8f0c610bfd0b990b6a0b3c0b0f0ae10ab40a850a580a2b09fc09cd099e09710942091508b1084d07e90785072106f206c3069406650636060705a3053f04db04ac047d044e042003f103c2039403670339030b02de02b002830255022601f801ca019d016e013f011100e200b400870059002c0000) else (0x7901c80d4053c80d4052019b902080e406be408203901af901c80dc0337203901b80a7c80e406e029e406e02900cdc8104072037f204101c80de080e406e0198203901b80a7c80e406e035e406e03500cf203701a80a66e1359b84be6e12d9b84a66e119f207701c80de6c0b601f00e006e032013005a6c0b603b00f8070037019009a6c0b603b00f8070037019005a6c0b603b00f8070037013005bb80fc06e017ee037019805fb80dc066027dc06602700bfe037019805ff01b80cc04f35097cd42333405a00f007003501900900293405a01d007803801a80c80493405a01d007803801a80c80293405a01d007003501900900293405a01d007803801a8090029d407a035019cc816407201d00d00660220095980ec06e033b301b80d4067cc06e035019f603701a80ce5e1299784665c0ae01f00c005e02a013003a5c0ae03700f806002f015009a5c0ae03700f806002f015003a5c0ae03700f806002f013003a5c0ae03700f805e02a013003a5a1299602b007803001680a804800c9602b00d803c01800b404800cf405a025006fa02d0158037580bc05a02b948467c81a40720299401a007003001480980480089402a007003001480980480089402a00d003801480980480089402a00d003801800a404c0089402a00d003801800a4048008,0xf170ee90ebc0e8d0e5f0e310e020dd40da70d780d4a0d1c0cee0cc00c930c660c500c3a0c240c0e0bf80bca0b660b020a9e0a3a0a0c09de09b0098309560929091308fd0899083507d1076d070906db06770648061905eb05be05a80592052e04ca04660402039e0388032402c0029302660238022201f40190012c00c800640000)) else (if page < 3 then (0x14806401a00a004902301100114806401a00b005002481180114806401a00b005002481100119204902381174812408e045c7027811c00f8e057027811eb813c08e007c7024811c00f9c092047003e3815c092047ae049023801f1c09e049023cf024811c00f5c09e049023e48314092045c5026811400b9409a045002e2815409a045c5024811400b94092045002e28154092045aa049022801728154092045c5026812408b34092045002d5026812408b4109bd0425f41096d042534108cd0010004101f00f007003001050018008002080f807803001050018008002080f807003001050018008002080f0070030010608204082031bf03f80fc06f7e07f02080fff810407e01ffe04101f80befc08203f01bff02080fc06f0407e03700fc101f80dc05ffc08203f01dc101f80ec06f3c05e01f007a03a01a00b0039f407a03500ec101e80b403b7a04101e80d7e810407a0358203d01a8077e80f40760358203d01d80b6080f4076035b903c80e4053720390148067c80e4052019b903c81040737204101c8067c8104072019f204101c80a7c80e406a019,0xccd0c690c050ba10b720b440b150ae60ab80a890a5b0a2c09fe09cf09a109730944091508e708b80889085b082c07fe07d007a107730745072f0719070306ed06d70673060f05ab0547051804e904ba048c045e042f040103d303a50377034902e502b70289025a022c01fe01d001a201740145011600e800b9008a005c002e0000) else (0x6c81840b2049c20590248067c81840b2049f205902a8066c8154092019f205902a8127081640aa019f206102c8157081640aa049f205902b8066c815c092019f205902b8127081640ae019f206102c815f081640ae049b205702a8066ae14fab84deae135ab8466ac0d603b01780b0057029011aac0d602f01600ae052023005aac0d603b01780b0057029005aac0d603b01600ae052023005aac0d603b01780b0057023005bb817c0ae047ee05f02b814eaa137aa84d6aa119aa03500e805c02c01540a4044aa03500b805802a8148088014aa03500e805c02c01540a4014aa03500e805c02c0154088014ea05d02a8116a814c08a015a903480e405a02a014c084012a903480e405a02b014c084012e605702a814e9e149a785069e129a784669c0ce03701780a004f025011a9c0ce02f014009e04a023003a9c0ce03701780a004f025003a9c0ce03701780a004f023003b3c0be04f023d342934d09bd3019805c028013409404400653019806c028013409404400653019806c02e014009a0440065d026812c01b9606b027812f5813c09a04bb604f026812e92141a484de9212fa484a692119a401a00b00500248118088008a403200b00500248118088008,0xe0b0ddc0dae0d800d520d240cf60cc80c9a0c6c0c3e0c100be20bb40b860b580b2a0b140afe0ae80ad20a6e0a0a09a6094208de08b00882086c0856084007dc0778071406b00682065405f0058c055e05480532051c050604a2043e03da037603470331031b02b7025301ef01c10192016401360120010a00f400de00c800640000))) else (if page < 6 then (if page < 5 then (0x3881a4092029e903c81c40d3e40e2069014f903881a4093a40ca049014f90348194053e40d2065024f10348194053a40ce049014f9034819c053e40d2067024f1034819c053610abd842ab610a7d8429b610a4d842836109bd8426b61097d842536108cd8010006102f01700b00500105801c006102f01700b00500105801c008003081780b80500105801c008003081780b00500105801c008003081700b005001070837c0c205faf03780fc05f02d015809c01edf03f817c09fbe07f02f815ef815c09e01ffe05f02b813f7c0fe06102fff030817c03fbe06102f813f0817c09e01ffe06102f813f7c0c205f02be102f815c03ffc0c205f02be102f815c09ffc0c205f02de102f816c09f0207d0308176b80dc03e01740b40540260073740c205d00eee81f40c205dfa06102e80770817409a01ddd03081740ab840ba05500efd03081740ab840ba055026fd02e816c09bf40c205d02dec81e40b2019d902c8124033b207902c8127c8164092019d90308164033b20790308167c81840b2019,0xc020bd40ba50b770b490b1b0aed0abf0a910a630a350a0709d909c309ad09970981096b0955093f0929091308fd08e70883081f07bb075706f306c406600631060205d405a605770549051a04ec04be048f04610433040503d703a9037a031602e702b8028a025c022d01ff01d101a301750147011800e900ba008c005d002e0000) else (0x5e010007903b01d00d005801c5e01f008003c81d80e806802c5e01f008003c81d80e806801c5e01f008003c81d80e805801c5e01f007903b01d00d005801c5e01f008003c81d80d005801c5e01f008003c81d00d005801c7903b81a40b3f20f703c81de040fe07903bdd81ec07e03c01dc0e406602b7b81dc0ae037f703f81dc06ffc0ee05701bf7039815c06fee07903b80dfc81dc0ae037f703f81e40effc0f207701bff03c81dc0affc0f2077033f903b81cc06ffc0f2077039fa81d40aa035ea06502a80d7d40fa07501afd03a815406bea07903a80d7d40f207502af903a815406bea07d03c81d7e81e40ea035fa07903a8157e81d40e6055f207503980d6e2149b88466e00f004001c40dc06c0340143c4102071018f881c40d2031f103881a40a3c40da069018f881c40de031ef03f81bc05fde07f037813ff81bc09e02fde06702780bff81bc0ce02ffe06f033813ff81bc0d602ffe06f035813fbc0fe071037ff03881bc05ffc0e206f027ff03881bc0d76c07601c00da06a0320130059da07d03680b7b40fa071036fd03881b405bf40e206d026fd03881b40cb6807401e00e00690330190091d20790348127c81a4092029,0xdb70d530cef0c8b0c270bc30b5f0afb0acd0a9e0a6f0a0b09dc09ad097f0951092208f408c508970869083b080d07df07b007820753072506f606c70699066a063c060e05e005b2059c0586052204f304c4049504670438040903da03ac037e0350032202f402c602970269023b020d01a9017a014b011d00ef00c1005d002e0000)) else (if page < 7 then (0x274132095042e702b813c08f045021801d980ac04e023411408400663029812c08e044021c00d880a404a0230110085002404102061020c04102071030c081c40c20418103c81840830207903881860208103e8106040fa061020c081f40e20618103e81e40c30207d03c81c6040fe071020c081fc0e20618082040fe0798103f81e40830207f03c8186040fe079038c081fc0fa0618103f81f40e30207f03e81e6fe179bf8586fe149bf8506fe119bf03f810007f03d01d80dc05ebf03f810007f03d01d80dc03ebf03f810007f03d01d80bc03ebf03f810007f03b01b80bc03efe07702f80fff81dc0de03ffe077037817ff81ec0ee03ffe07b03b817efa179be8586fa149be8466f80fc04001f40f40740360172f80fc04001f40f407402e00f2f80fc04001f40e806c02e00f3f40fa05d01efe81f40ea05d8103e81d40dbfa07d03d8177e81ec0da03dbd845ef40fa03e01ec0e406a02d00eaf40fa03f01ec0e406a02d00ebf81f40f605bfe07d03d81cef2171bc8586f214fbc8526f2141bc84def2135bc84a6f2119,0xc5a0c2b0bd50b7f0b290ad30aa30a730a440a1509e609b609870958092908fa08cb089c086c083d080e07df07b007810752073c0726071006fa06e40680061c05b80554052604f804ca049c046e04580442042c041603b2034e02ea02bb028c025d022e020001ea0186012200f400c600b0009a0084006e00580042002c00160000) else (0x5b82bc14e087e7054829c10f6e0a9053821ebc1520a7013f382bc1520a7af054829c10f6e0af054829ef416a0ad052dc82d41520a5e405a02a014a0a20420093901680ac0528288108024ad052821404b6a0ad0528096d415a0a5042f282a414a085e505a82a414b6a0a90528216b41520a5012f282b41520a5ad054829410b6a0ad0548297801800a104f0270130020d805c028013209604a0222e014009904b0250110018d8050026412c09404400636017009904b0250110018d805c02801320960440063601700a004c8250110018d905c8264033b20a104c8067641720a104cec826412a019b9050826412bb209904b80676417209904bdc8284132097d906b826412fac0b604f025c12408600b6b82dc12e017d704b821c02fae0b704b821f5c16e09f04bdb827c12e087d704c825c02fae0b704c825f5c132097043db826412e0879f04c825c02fae09f04c825e7c132097043ec8354132095b404e026012a09204200535013809804a8248108014d405a027012a09204200535416a09500aea825410a015b504a821402baa0b504a8216d413209500aea82d41320959904a821402baa09904a8216d4132095042ea8274132095,0xdbb0d8c0d5d0d2e0cff0cd00ca10c720c430c140bbe0b680b390b0a0adb0aac0a7d0a4e0a1f09f009c10992093c08e60890083a07e4078e0738070906da06ab067c064d061e05ef05c00591053b050c04dd04ae047f0450042103f203c3039403650336030702d80282022c01d601a701780149011a00eb00bc008d005e002f0000)))) else (if page < 12 then (if page < 10 then (if page < 9 then (0x5c82dc166097b905b82cc14f820bd05c82d6f01700b50590290128034f405e02d41640a404a00d3d01780b805a8290128034f505e82d414b7a0b50528257d41720b5052f902e816c0b30510248065e60b705980cfcc16e0b5059ff83bc17e0afbe05802bc1540a604700bbb817c0b005782a814c02eee05802bc1540a604700bbb817c0b005782a811c02eee05f02c015e0a604700bbbc17e0af047f782bc14e08fef05f82bc14f7e0af053823fbc15e0ab047f782fc15e0abbf05782ac11fde0af055829ebc1560a7047df82bc1560a7bc05802b41540a404600b3b01780b005682a814802cec05802b41540a404600b3b01780b005682a811802cec05e02c015a0a404600b3b417a0ad046f682b414a08ded05e82b414b7a0ad0528237b415a0ab046f682f415a0abbd05682ac11bda0ad0558296b41560a5046de82b41560a5eb05782b4157760af05682afe41d20b9054f402e01600a90530290111700b005482981480880147402c01520a60520220051d00b805802a414c0880147402e01600a90520220051d20a905280a6e41520a5014f482e41520a5e905c82a414f520a705280a7a41520a7052dc82a414e0a5b905b82a414fcc0b6054029c1440860137302d815c0a7051021804d5e0a7043809edc15e0a7013f382dc15e0a7,0xef30ec40e950e660e100dba0d640d350d060cd70c810c520c230bf40b9e0b480af20a9c0a460a1709e809b9098a095b092c08fd08ce089f0870081a07c4076e071806c2069306640635060605d705a80579054a051b04ec04bd048e045f040903b3035d030702b102820253022401f501c601970168013900e3008d005e002f0000) else (0x3fc17e0af04fff82fc16e0afff05f82ec15f7e0bb05b82bffc1820bf01fff830417e09fff06082fc15f820bf057827ffc1820bf05be082fc16e09fc105f82dc15f820bf05d82dff017a0ba05a02b013803cfd05e827407bfa0bd05680f7f417a0ad04efe82f416a03dbd05a82b407bfa0bd05a82b7f41820bd04ee082f415a03dfd06082f415b820bd0568277f41820bd05ae082f416a09dc105e82d415bfa0bd05d82b70417a0bb056c041f20c105cfc03001720b605a0260071f00b905b02d015009801c5c82a4132039f905c82a4133f20c105c80e70417209901cfc8304172099c105c82a4073f20c105c82a7041720a904cfc82e416a0a9b905a82a4133f20c105c82d7041720b504ce082e416a0a9f905c82dc153720b70548267e41820b905be082e416e099c105c82dc153f20b905b82d6e416e0b5054e082e416e0b5c105f82e416f7c0b805b82c814c09601b7b02f81700b7059029806dec0be05c02dc14c09601b7b02f816e0b2053025806dee0b7053825fdc17e0b7053df82dc14e097bf05b82cc14f720b705380defc1720b701bdf82e416e097,0xcd20ca30c740c450c160be70bb80b890b5a0b2b0afc0acd0a9e0a480a1909ea09bb098c095d092e08ff08d008a108720843081407e507b607870757070106ab067c064d061e05ef05c0059105620533050404d504a604770448041903ea03bb038c035d032e02ff02d002a1024b01f5019f0149011a00eb00bc008d005e002f0000)) else (if page < 11 then (0x3b01b80d0066832818804cec06e034019a0c40460133ac1b60cf065f5836c19a0cbdb0678334197d00d8068032418c0c40446c03401920c60620220091d00d006483181880880247403601a00c90630220091d00d806803241880880247483641a20c9e906c832418f920c706281277c1ae0cf063ec835c1920c7e6067032018e0c2043011b981ac0ce063830810c046d7063821c08fce0d7063821f3c18e087023eb833c18e047d7067831c10f920c7043811f9c1920c7043eb832418e047d7064831c10f9e0c9063821f5c19e0c9063ec83541920c5e406a03301900c50610113901980c80628308108044e406a033018a0c204201135418a085022f2835418a085cd062821408bca0cd06282172418a085022ea832418a045d5064831410b9a0c90628117341920c5042f283341920c5d5066832418b0006082f81780b805802830417c0bc05c02c014004080030417c0bc05c02c00810006082f81780b00500102000c105f02e01600a00204001820bc05c02c01400408083041720418083041720a180830417a0a180830417a0b9c105e82e41430106082fc143820bf05c8106020c105f82e70417e0b9050c041820bf05ee082fc17a0a1c105f82f41730107f830417ffc0c005f82e816c09e01f7f82fc15e03f,0xeb20e5c0e060dd70da80d790d230ccd0c770c210bcb0b9c0b6d0b3e0b0f0ae00a8a0a340a0509d609a709780949091a08eb08bc088d085e082f080007aa075406fe06cf06a006710642061305e405b505860557052804f904a2044c03f5039e034702f002c0029002600230020101d101a201720143011300e400b50085002f0000) else (0xfd07083741abfa0dd06d8177741b60d502efe83741b60d5e106e836c1abf40de06e036c1a40ca02d7c03801b20d606a03200b1f00e006c83581a809802c7c8364132059d906482640b3f20d90648167e41b20c904cfc83841b2059f90708364133c20d90648167841b20c904cfc83841b20c9d906a82640b3f20d906a8267641aa0c904cf083641aa099f907083641abf20d906b8267641ae0c904cfc83641ae0c9e106c835c133f20e106c835f841b20d7064ec835c1aa059d906b8354133f20d906b8357641ae0d5064f083641ae0d5f606f03601ae0d2063015b781b00d7069031812c056f606f03601ae0d204b015bd81b00d7069031812c056f606f03601ae0c604b015bd81bc0d7069031812c056df06b834c12fb20d7063815f7c1b20d702bfe83d41ba0d5f406e03601aa0d20620153701b00d50690310128054f406e03601aa0d204a0153d01b00d50690310128054f406e03541a40c404a0153d01b80d806a8310128054f506a83140abea0dd06a8257d41aa0d304aec835c1aa0d3db06b834c0a7e60db06b834fcc1aa0d3029f9836c1aa0d3f306b83541a7b60d706a834fc01c00d10670330190050de068033c1940c6047013bb81bc0d0067832811c04eee06f034019e0c6047013bb81bc0cf065031811c04e,0xecc0e9d0e6e0e3f0e100de10d8b0d350cdf0cb00c810c520c230bf40bc50b960b670b380b090ada0aab0a7c0a4d0a1e09ef09c0099109620933090408d508a60877084807f2079c074606f0069a0644061505e605b70588053204dc0486043003da03840355032602f702c80299026a023b020c01dd01ae0158010200ac00560000))) else (if page < 14 then (if page < 13 then (0xf107782bc0dfe20ef06781bfc41de0cf057ff83c41de06fff07883bc15ffe0f1077833fc41de0e7057f883bc1ce0cfff07883bc1cfe20ef07582bfc41de0eb067ff83c41de0eb8083f41e20edfc07803b41d40e406601b3f41da0ad036fe83b419a0adf107682b40dbfa0f107682b7f41e20ed066f883b41ca0adf107683ac15bfa0f107683afe81dc0ec075832815406af807803a41cc0e406401a3e01d20e60720320150068f907482a40d3f20e906482a7c41d20c9054fc83c41d20a9f907883a4193f20e907282a7c41d20e5054f883a41ca0c9f907883a41cbf20e907382a7c41d20e7054f883a41ce0c9f907883a41cf0007083781b80d80680282000e106f03601a00a00304001c20dc06c03401400608083841b20d1e106f83440c3c00df06d035819c09e02f7f03801be0da06b02780bdfe0df06b817f7c1ae0cf02fef835c19e09fff06f835c19ffe0df06d817ffc1be0db067ef836c1ae05fdf06d835c19ffe0e106f817ffc1c20df067f0837c1ae05fff070837c1afc20df06b833ffc1c20df06df0837c1b60d7fd06e833413bba0d50668177f41ba0d5066f083741aa09d,0xd240cf50cc60c970c680c390c0a0bdb0bac0b7d0b4e0b1f0af00ac00a6a0a3b0a0c09dd09ae097f0950092108f2089c084607f007c1079207630734070506d606a706780649061a05eb05bc058d053604df04880458042903d3037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x1f20e905c81e7e41d20d905cc041f20d905cc041f20e903cfc83d4172079f907a83a41730107c83d41d3f20f705c81e7e41ee0e903cfc83dc1d20b98083e41ee0e9fe07b83c81cc0d605b01dbdc1ae0b703bfb839c1ae0b7ff07b835c16fee0f306b82dffc1ee0f306bfc83dc1ae077ff07c83dc0effe0f907b82dffc1f20f706bff83e41ee0e7f907b83cc16ff20f7079835ffc1f20f7079fe03d41e40e406a02d00e9ea0d505a81d7f41ea0d503afe83d41ca0b5f907a83540ebfa0f907a82d7f41f20f506afa83cc1aa0b5fd07a83cc0ebfa0f50798357e41ea0f303afc83d41e60b5f907a83cc1abfa0f907a83cfe81ec0f407983481640728003c41dc0ec07403401610007883b81d80e805801c3c41dc0ec07403401600708003c41dc0ec06802c00e10007883b81d00d005801c2000f107603a01a00b00384041e20e9038c041e20e9058c041e20e9068c041e20ed038c041e20ed068f883b41d20d18083c41da0e98083c41de0b1f107783a41a30107883bc1d30107883bc1dbe20ef07683a7fc1de0af037ff83bc19e0afff077839c15fde0eb06782bffc1de0eb057ff83bc1d60cf,0xd310d020cd30ca30c730c440c150be50bb60b870b580b280ad20aa30a740a450a1609e709b80989095a092b08fc08cd089e086f081907ea07bb078c075d072e06ff06d006a106720643061405e505b60560050904b2045c040503ae0357032702f702c7029702670238020801d801a901790149011a00eb00bc008d005e002f0000)) else (if page < 15 then (0x4041fc0fc07c03c01c00808083f81f00f007003001010107083041030107883041030107883841830107c83841830107c83c41030107c83c41830107c83c41c30107e83841830107e83c41030107e83c41830107e83c41c30107e83e41830107e83e41e30107f83841830107f83c41830107f83c41c30107f83e41830107f83e41e30107f83f41830107f83f41e30107f83f41f30007f83e81ec0ee06f01fa000ff07d03d81dc0be03f4001fe0fa07b037817c07e8003fc1f40ee06f02f80fd0007f83d81dc0de05f01fbfc1f40f6077037817c07eff077837c17ffe0f706f82fffc1ee0ef05fff83dc1de0dfff07d83dc17f0107f837c17f0107f83bc1bf0107f83dc17f0107f83dc1df0007e83e81e80ec06e01f2000fd07d03d01d80bc03e4001fa0fa07a037017807c8003f41f40ec06e02f00f9fa0fa07a03b01b80bc03e4001fa0f4076037017807cfd07a83b40fbfa0f507682f6020fd06e82f6020fd07682f6020fd07a82f7f41f60ed03efe83ec1ea0bd8083fc1fa0fbff07d836c0f7fe0fb07981eff41f60f303dfe83ec1e60dbff07e83ec1b70007c83d81e80e806c02e2000f907b03d01d00d803c4001f20f607a03a01700788003e41ec0f406c02e00f10007c83d81d00d805c01e2000f907a03a01b00b803c7c8364172079,0xefb0ea40e4d0e1d0ded0dbd0d8d0d5d0d2d0cfd0ccd0c9d0c6d0c3d0c0d0bdd0bad0b7d0b4d0b1d0aed0abd0a8d0a5d0a0609af0958090108aa0854082507f607c7079807690739070906d906a9065205fb05a4054d04f704a004710442041203e203b203830354032402f502c602970268023901e2018b013400dd0086002f0000) else (if page < 16 then (0x1c0093030700180027ac09302b6b0158027a809302a67024c09d980930266601300279009302460024c0816c036009da024c0695c0930175700b80273009300c4c0060027e008b0387801c0017c008b030700180017ac08b02b6b0158017a808b02a6a01500179808b0266601300179008b02460022c08180040005db00d80176808b01a5a00d00175c08b0175700b80175802c005cc022c03130018005fe830415207d02080a7e41820a903c8104053de0c105481bc082029d906082a40b2041014e082f415204101e80a70416e0a902080dc053820b30548104066029e106482640c204900cff82a413207f0148067e415209903c80a4033ee0a904c81dc052019f505482640ea02900cf882a41320710148067b415209903680a4033aa0a904c8154052019cb054826409602900ce482a413204901480671c15209902380a40338a0a904c8114052019c1054826408202900cde82a413203d0148066dc15209901b80a40336a0a904c80d4052019b3054826406602900cf0832412e061024805f0415209702080a402f5209904a80a4032015,0xc9d0c7b0c590c370c150bf30bd10baf0b8d0b6b0b490b270b050ae30ac10a9f0a7d0a5b0a390a1709f509d309b1098f096d094b0929090708e508c308a1087f085d083b081907f707d507b3076a072106d8068f064605fd05b4056b052204d90490044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000) else (0x1ac0b402b00d35016805401a6702d009c034cc05a0130069900b402400d2d0086034b605a00d8069f80ae03e00bbc015c0700177002b80c002ed6057015805da80ae02a00bb3815c04e0176602b809802ec8057012005d860ae01757010c05d800ae02000bad815c0360175a02b806802ef005601c0059c00ac03000b3581580560166a02b00a802ccc0560130059680ac01a00b3c01500700146602a0098028c00540100051e00a30387801c0047c0060011eb0158047a80a302a6a0150047980a3026660130047800a30206001000476c036011da00d00475c02e011d600b0047fc09803f0063e013007800c7802600e0018e004c0180031ac09802b00635013005400c67026009c018cc04c01300319009802400630c1300189802180630013004000c5b026006c018b404c00d00315c0980170062b013002c00c540260050018a304c006260046018f004981c3c00e0013,0xa950a660a370a0809d909aa09880959092a08fb08cc089d086e083f081007e107bf079d076e073f071006e106b206830654062505f605c70598056905470525050304e104bf049d047b04590437041503f303d103af038d035e032f030002d102a202730244021501e601c401a201730144011500e600b700880066004400220000)))))) else (if page < 25 then (if page < 21 then (if page < 19 then (if page < 18 then (0x43801e1400bc00bc58e07c08ddf938c77890c237e8bcf698b27fc0f003f01c3f01e007c0387c03c00f0070f007001c00c1f80d603e015bc01ac07002b7003580c0056fc06a01f00a9e00d40380153801a806002a6b03500ac054f006701c009dc00ce030013b5819c0560276a03380a804efe06601f8099f80cc03e0133e01980780267803300e004ce00660180099ac0cc02b01335019805402667033009c04cf006401c0091c00c80300123581900560246a03200a8048cc0640130091e00c30387801c0087c00c3030700180087ac0c302b6b0158087a8054021e6030c0999804c021f003000c0040d60600158081980c002601030c180040c00218103f016c07c01b7802d80e0036e005b018006dac0b602b00db5016c05401b6702d809c036cc05b013006d900b602400dad8086036c005b010006df80b403e00d3c016807001a7002d00c0034,0xa470a320a1d0a0d09f509dd09c509ad0995097d094e091f08f008c1089208630834080507d607a707780749071a06eb06bc068d065e062f060005d105a205730544051504e604b7048804590437041503f303d103af038d036b0349032702f802c9029a02780256022701f801c9019a016b013c010d00de00bc008d005e002f0000) else (0x82031016e202d014f101880be080c405f880bc0539808eb011ce023c2041010e10108066080840338404201d8403a019c202100fdf00f805fe017007dd01e80776c0b73e01f9d00edb01ddb00ff601fb601dec03bf00ee6013b804ea013d1028d880c6880c71010e2009c401b080368803f1007c200ff006c7803e780bc01f7807c01f3c01e007bc01e0078d006cd01680366803400b6803400b5802fc017a00b92029004d2019004c7013801e3805c00f3803c00f7007801e2809400b1402a0059402a0058a00d002ca00d002d401a005,0x688066706470626060505e505d205bf05ac058b056a05490528050804e704c604a704860471045c04470433041f040c03f803e503d303c003ae039c03870372035e034b03380325031202fe02eb02d802c702b20291027102500230021b01fa01d901b901a601950184016301430122010100e100c200a100800060003f001f0000)) else (if page < 20 then (0x65822ea413208999044821664112087c7053821f1c12e087a704b821e9c11e08797047821f1c112087a7044821e5c112087c505282171412a085a504a82169411a085a5044821708144092045021810916087c3042c982162c10b0e085f6073019f503980cfd81d40e7ec0d602bf606b025ef03580afd81bc0d7ec0da06bee067023f7034819f781a40cfd40ca025ea065022f50348197cc0e7d606be606be6067d6067e6065d6065ce065f605b025fb02d814ee816c0977c0ba05be2061028e102881270814409bc40a204fc2051027d102781268813c09b4c0871c087ec07602bf603d01dfa03b015f102080c7880c405304062029,0x7af079a077807560734071206f006ce06ac068a066806460624060205e005be059c057a0531051c050704f204dd04c804a70486046504440423040203e103c0039f037e035d033c031b02fa02e502d002bc02a802940280026c02580237021601f501d401b3019201710150012f010e00ed00d900c500a400830063004200210000) else (0x7883841a3e20d1064f08344193e20d1066f8834419fc20d1067e8833c193a20cf066fd82ec157760b3055df82ec167f60bd05dde82ec157e20b1054e082c4153e20b1056f882c415f620af054d2828f841820a1e1050826704142099c105082768413a099c1050827e8413e099df04f825efc13e0979f04b823efc14209fa104f825f7413a08dbd04e82377413a095bd04e82577414209dda05d02781380920456d82ef6c13f7609fdb04edd82767c13b2e093d0058028011c08c0446882874411342089d1046d0823634113a208fb1047d0823e3c1131e08dcf057823f3c13e08fcf047821ebc11e087ad04e82373411a085ad04682167411a085,0x7d707b507930771074f072d070b06e906c706a506830661063f061d05fb05d905b705950573055e053c051a04f804d604b404920470044e042c040a03e803c603a403820360033e031c02d302be02a90294027f026a0255024001f701e201cd01b801a3018e01790164014f013a0125011000ee00cc00aa00880066004400220000))) else (if page < 23 then (if page < 22 then (0x1fa0f107703a01a00b00387f83d81b60d806b835412c0568b816807401e00e0048015b80d806a83481880b502a7883241520a60520220051fa0f107083601aa0d00500183e41e20ee07083401600a90386c035416a0a90500264110018ff077035c1a00cf063023809ddc0de06b834019e0c9047013bfc1e20e106c034019e0a00307203501980c804201100480140060024a00d003801b80d406002f01680a40110007883b01a00b003c81a4053dc0d7068033c18c08e02f813afc0fe04001fc0f206e030815c07d7807c02000fa079034016006a029b0038010007903081780a0019f306982cfec1e60d3f707982cfdc1e60d3f507982cfd41e60d3fb07a83cfdc1ea0f3ef075832fec1de0ebed07582afec1da0ebef07683af9c18e0a7f7073829fbc1ce0a7ef073831fdc1de0e7e9073829fbc1d20e7e50628297d41ca0a5ed0728297b41ca0c5f50768397a41ca0a5e90728317d41d20e5ed0748397c81d40e60720308145e60c3f3075f9839fac1cfe60e5eb072f38397ec1b60cbfb06d834f6c1a60cbfb06f836f7c1b60d3fb06e836f741b60cbdd06d834f7c1ba0db,0xcfd0ca70c440bed0b970b410ade0a7b0a1809b5095208ef087307f50791072e06bd064c05e805c605a405820560053e051c04fa04d804b6049404720450042e040c03ea03c803a6038403620340031e02fc02da02b80296027402520230020e01c501b0019b01860171015c01470132011000ee00cc00aa00880066004400220000) else (0x1ac086042015ab810c084017780218108070ce043021009dc00860420183e01e00e9072032018e068f107282e016a0a904400a3fc1b00d7069031812c056e006a02000fa06102c01540a004401a80800295406a01f40f206102c0154088014bc03e010007903401600ae04101bf403541a00c9053822010e048fd07a83a81cc0e406102d41459e0c9053025811008700350018008003f810407003701800835010c08402a66021810804ca981c80d406603201080453405a01dc07803801b80d404801700a5a0218108034b0038010006102c015c0a004f0107e83e01e80f007603801b80c005e02000f9a00cd05682a414008e0447f83841be0ba04f027012408acc051024810c0840266602a414e08702600bb8019c08003701840bc058028013c08c0200074001fa0f407602f015609e04e024811407cac04302100597907002000c205e02c0140041fe0da06082fc1380920454001fe0e106e036c1a00a00305e418008002080f80700300106102dc1520a70510248114084e806c032418c0a10440123fc1820bc05c02c0140040bc838010006102e01600a0020ff07702dc1600af053023805dfc0f706b01e40efc008003081700b005001e008003a0140067403541920c60530258110087024001bb81da0b005782b414c0a504700ba980e406a033019008402e014009c0440068f043813805d3405a0104070035019009003a014c105a02a413809904b022010801800a7e83841820b805802b40811703901a80cc064021008bf41b80d0066831015a04ce1064826412c0940440063f819c08003f81d80dc05e028013c08c03e00754829c108037013dc02d415a0a905302200518c0af05302581100870035c02d014009c04c825811008400c0053f41c20c105e02e01600408003f41f20e806c02e016a078f105c02a414c08803480a3c41ce0b80548298110028f907082e01320960440063fc1fa0fb07303901840a2ff07e83841bc0dc06c02800c1b00d506082d41400990440063fc1e20ec0740340160070,0x172116f216c316941665163615e0158a1534149d142c13bb135812f5129f122e11ff11d0117910fb10cc105b0fd10f7b0f180ecf0e860def0d640d350cd10c7b0c170bb30b500afa0aa40a4009dd09a10917089a082a07a0077107000683062d05d60580052a04930457040103ab032e02d80274021e01c80172011c00b900560000)) else (if page < 24 then (0xd505e02e016a0b205200d3b01760b0056829011802c8c02600c205701c00dc0320089a02d00fa07901e00d405202400a7403081700b005482981480a2049022b541920a404a0230110085c2054828812408a044fc835c1700a004c8220030017fd07c83041700b00568280081f80f007203301780b0056829011806c0167c83541700a004c822010a018d806a82e01400990440214031f40f607a03cc1b60d505901cb701820ad050027412801cb404201d008803c01c009002800c004fe07d03d81980c804201100780380120057203501980c805a02100e804401e00e0048015c00df06b033813a061027f883b81d00e106082c00e1fe0f107703a01c20b00387e038010007d03a01b00c205c02c0140082035e004c01e40b2049ed07402f81600af05682a414c08701700a3fc1f20f107703401600a903850018008002080f8078038fd070830417c0b80568283901c20d10628308108044ff07883841b00d70500183a01b00d70678324110048da06082e814209204546013006102a80e006a0190045e01fe0f706b82000f206802c00e3f41d80db068033c19a08c0267c83241700a004c82581294806401a00c20550280134092008e004c02000c205802b813c07003701000640111907002000c205e02c01400410007f83e41e20d706482e00f11803081600ae05501b80d40520199a02d00e807301e00e006e0350127e83681820bd04f024811518030815c06e02900c80523006102c015c06e02900c8053901980c804201780b4056022009002800c004e606b032018e0c2043015c0937807c02000f2068030815c070037ff078830417c0b80500103f41ba06102ed801c008003e81840b004d0105800fe07903081700b00500278082c00e004001840bc05c02c4641c006102f01700b00500107f83f41f60da04f027012408a8003e41ec0d806a82e016a0788003e41820be05802640815406a02100e805802b01100480140060024001820bb05c02c01400408003fc1f20e806b82e0132078e006703200c205e02e01600a004f026812408c0300100038011f40de06e036c1a40cab7c59304f027003c01c9481400600200070030011fe0e106f82e81380920455a02600e805801e00e006a0240100064028008,0x1998194218ec18881817179a174416fb1698163515ab154814e51482142c13b013271291123b11e5118f10f810bc10320fcf0f780f220ecc0e760e200dd70d730d020c9f0c490bd80b410add0a790a080997094108ea088607f0078d071c06c60697063305c2056b050704a4044003e9035f030802a401d90190014400ed00970000) else (0x2c20f804001e40e806802c00e3d81820b805b82bc15209601b5e01f008003e81e40d005801a8067b819e0be05802bc14c02ef406082e016a0ad0548250069e80c105c02d415a0a404a00d3f41e80b805a82b415209401a7f83b816e0b005782a411c02eff07c83041700b705802800810007e83d01d80bc05802b413c09c049023011407c0166702b80dc05e028013c08c03e01800bc04c00eff07e83c41d00b005782b40e16107c02000f207603a0160071f80ec06002d01600ad052027011803c0165f81fc08003f81f40ec066032017808403e01100780380120055581ac07f03081600ae04f02480dc02d6007002000fe06102e015c0a0049b0038010007f03081700b00570287302d81500a7051021806e029e106e835417409e04e02481155706401a00b005002481180110007883b01d00bc05802b41480700167f83dc1ac0c305f813806f4906701b80bc050027811801d5606b01d80c205802b813c092016e006b02000ec06102f01600ae050023008002d1907002000c205c02c01400414006001f408203e01c00c00411906401a00b005002481180112e05701fc0e2037017809801d0006082d41600ad0548280081fe0f107403841600af0385e01f007d03c81d80d005801c4001fe0fd07883a01820bc05781c0081cc0b6057029c14408601b80be5c0ae038813c07c02f0137702f81780b005782b41540a401700b3fc1fa0f107703a01600ad03877037819e0ca063013ba01b00c90630310091b40c105f82bc1380920454001c20de06e03600c14006002000fe04101e00e006f7907802000e206e03601a00a1e20e106f0360182060b604f026012e09204300dc033ba0d50308176f00f804001fc0f206802b81240712907802000e206c0340140061a00c1057827c118088c906302bc14c096043801a000ff07b03b81820be05d028412408a03f52019006802c014009e049003f883a41820bc05c02c015a0a4050023008002cff07c830417c0b00548280081f009804001e40d005802b80e006e02000c80225c10e01900bfc0380130059024806725188417403ab003800fe07103081600ae0500107003500fa07903081600aa0500220080029de0ec074034019e0cd06483101180880260123a01600a9052022005e027003f403841aa0d0064822010a048,0x1a3e19da1977190618b0184d17ea1787172416c1160f1578151514b11427135b12dd126c11fb1198113510d110530ffd0f990f280e910e2d0dc90d650d010c9d0c470be30b650b020aab0a2e09cb0982093908e30899083507d10788072506f60685062105d8058204f7049303fc0399030202d3028a025801e7015d00c600630000)))) else (if page < 29 then (if page < 27 then (if page < 26 then (0xcec64d061010b3a192c184042c9e0c202164e31282e8075930c460ba01d63a30882d0069b141b40d602d015b771b141b405ad8e0da02d6c706b015b631a741a8054d3e0d402a67706601334f19d4190048e046ed07001837783800c1dac1f807cddc6c7dd86c5d8c69fd8869dd3c677d38675c98625c94623c74613c445fbc405f9c205e9bf05d1bec5cfb4857d97c49792c45b80c3dff7876fdb0e3f8e1b3f18365d9067b9e0c571016ad68043021000c0049d61000405a808c04400300116007001fc0f206102b8140041fe0f106082f01700af0507e03801ba0d406601730c0a9fa0f105e02c015a0a404600b292050018008001c00c0045040a004f01800bc04000c0045040a003001000380180088003f01820b805a02c01580a004e01000790007883b01d00b005081c2800c004001fc08203801780829c0ce03701780a004f024803800fe20c905c02a414c0289602b00fa04d01e00c005a024bf03f810007f03d01d80bc02fa0030010004101c00d405a020e405a02a014a0a204200d4053dc0ed05f02f41600af056823805dfe0f106082dc132040,0xccc0c9a0c680c430c110bdf0bad0b6e0b3c0b170af20ac00a9b0a760a440a1209ed09c809b0099809800968095009380920090808f008d808c008a8089008780860084808300818080107ea07d307bc07a5078e07770738071306d50671061b05d205bd055a0503049f044803bd036603020291024801e40180011c00b900490000) else (0x46413c05e01f008003e0160074e01700a003c018008003a01400700300116104e017007802000e80500191904e017007802000e80500196102800c004000e00600226e050018008001c00c0044640a00300100038018008ab821808c02600b0038010007a4821808c02600b00380100079a821808c02600b003801000794821808c02600b0038010007b0821808c02600b00380100079b821808c02600b0038010007bc821808c02600b00380100078c821808c02600b0038010007a4821008802400a00300100059a821008802400a003001000596821008802400a0030010005b0821008802400a0030010005a7821008802400a00300100059b821008802400a0030010005bc821008802400a0030010005aa821008802400a00300100058c821008802400a00300100058604070680143b61c682f00791688620d802c6cc33d053009b3c1888290140024010628096047023011001600700300113a897e0f607a01d80e92fc2000fa07a02000f4074b2856904c0248030012af80920450048015648ad20920095680450210014004ad008a043002800dd041e40f003901c3a183c80e5d0c1e0070e060ea07303900d406603274238b83a81cc06a03374238183a81c806a03274038b83a80d5d08e060e607201980c9d00e2e0e603374038183900c9938c460ba05b00e806d930c460b601b63a31282d806d880bee0ae0176122f482b805d840bf60ae0175d02d2828813c02200f5e82df8288045798b7a0a20115d02d38288045738b4a0a20115bc2d3827803d6f0b2609c00e5a62be8270039648afa09800c676325830818004202064d0610300084040,0x12cb126711dd1179111510be106710100fac0f480ee40e800e1c0db80d540cf00c8c0c280bc40b600afc0a980a3409d0096c093a090908d708a6085b07e9079d074406f806b906870648060905ca05a50580052704db048f045d041103df03ad0361032f02fd02cb02990267021b01e901b701850153012100ef00bd008b003f0000)) else (if page < 28 then (0x4a015006801c00dc060029003ea832414808c0440214068018d806b833018208802600d80317c07e02000fe07d03a01c40d605cbc03e010007d03c81a00aa03800cfa03841b60d806a8310128054e106e83541820bf0578248115fc0f007783a81cc0ce03f81c75c1920b8050026411008700c6b832415e0a904c821ff81f00f70730358166076bc03e010007f03c81a00ae03800ceb833c18c0b7054822010e006e6072035c1aa0d3068033c18c0c2057828812e08e0276b831814c09f044021c00da70c960c202164a2e882e80756f0afa09e04e0078039fa0f406d83601ae0d50620152de164c13c09cd806b833c1920c40440123f41820be05c02c0140040c105e02e016e0b005782800810006082f016e0b00500103601ae0c105b8264110018a703380dc05e028013c08c007c105b82c015e0a90520220051700b705802bc1520a404400a3241840a204902281130006082e016a0b005782b415208802000b00510006082f01700b005782b414e0a40460100059820b505682a414c0880146a832416a0a4046022010baa0c906082d41400990440063541920b8050026412808800c5e01f008003f81e40d005801b8067b81820bb05802bc15a08e0177c026010007903401600aa04101a80640117807c02000f206802c01540820358c02600b005502080d40400190047e83b016a0b005682a411802cab03580e605802b815408c03700b6d02e815a09e04902341151804c01600ae04101b80640114e084014009e6412e08400bfa82d40f2075808304102079f107481a664112048fd07681b6ee07203501980c80420115b40e406a0330190084022b481c80d406603201080452703901a80cc064021008af605a01d007803801200557c0b403a00f007002400aae816807401e00e00480153d02d00e803c01c009002ad204201100480140060024cc084022009002800c004a483980ec06e034019c08c0269482780bc03e010007c02c00eb082780bc03e010007c02c00e,0x16ab164715e415811510149f143c13d91376131312ca1274120311a010ef1099106710350fe90f860f540efe0ea80e450dee0d980d340cd10c6e0c250b8d0af50a9f0a4909e60983091208af082507b4074306e0066f061905b505860557052804f804d604b40492043b03e4038d033602df0288023101da0183012c00c800640000) else (0xa703380dc050027811803e017cee0da02d4b015807d03600c005a02400ec600f205802b80dc06201900a7483941780b005682a814802cd706483081700b705802bc15a0a90510248114028c405682a412808c04402163009802c015407001d00c8022f80fc04001fc0fa07402d81540791806b03501980b605a0260098019d606a02d00ac01900ae082e016e0b005782b414008e046821c08002ed006482c015a0a00470217c01dc0be058029811c0700177083601a00c105e82e415a09204782280c14e06701fc0bc050027811805fa00b0056828011c088042e803341920b0050023810bc20df03f817c0ad7e07f03bc10007f03b017806e02fbf03f810007f03b017809e037017fe03c01da0e4066032c0d9dc0b005782b414c0a5047023405d5406a01e40e805c02a811006a019ce06082f01700b0056829014008f046022810c0400167c0260100079034015c06e02000c8022f208602b811806e026007002000fd80c105a82c015a0a404600b3681820b805802bc15a0a004f027012408a0205e01f008003f81f40f206801b80d7401980c105c02dc16a0b005782801100870205e01f008003c81a00ae03700cf703041720b705802bc11c0870175581ac07f03b01600ae04f023005af00f807083641920c105c82000fe0790347083601aa0d006082fc1720af04381835c1920a6047021c06c018e806c035c1a00c9044021c0917807c02e410007f03c81a00ae019bc03e00f2076034015406a019d7053025811c088043811c00ddc0e106b834019e0c6047013af817a0b005782b414c08e04680bbf81f00e606f03601ae0c605b02580ec056d005802bc14008c044021f26164c1740a204e00e804401cbc03e010007903a01a00ae038e106d03601ae0d006082f41720ad04902280c17807c01fc0fa079034015c0abfa0e106c03401820b8058024811406002073035819c0c7061026010c018bc03e010007f03c81d00d003701ade62d3828813c02200f7902f41680b305102480657807c02000fa0790340154052019ed470307303900cdd08e2e0f307301a80cd7c07e03b410007d03a01c40b803cbc03e010007f03c81d00d005702af0836c1b00d706a8340140060a703380fe06e02b814009e0460076b033818e0980238063601ae0d506783241100850246c030416a0a004c822010a018,0x1a941a301a0b19a7194318e0183c17e61782171116a0165715c0156a1507147d141913c3136d133112c0124f11f91189111810670fea0f790f160e7f0e0e0d770d130ca30c320ba70b2a0ad40a710a00099c093908d6086607dc0786072006bc062505c1053704d40463041703c10350031102c5025401e30180010f00c600630000))) else (if page < 31 then (if page < 30 then (0x3401600a7050023010fdc0de06b834019e08702756804500a4014009b260da06402780915a01140190050026c9836c190048ff07c83dc1d40e4061028b80130080030815c09e03801b80640110007883b81d80e80387c83d01820b505682901280348003e01820bc05a02c01500a004c01000716007002000fa07903081540a0020b0038010007d03081600aa0500107403401920c404401840b2019d8e5be2c982ec13801cff07883a019e0c10384d81fe0f907b835016c05401f00e006e02600ceb033013004c01b805f0817ec1dc0b0055029810e02e8003f41e20ec07203701a00c205e02c014407c0386ee2c9830814404201146013005701a80a4040019002e783241600af0500230111888afa0a204f027004401e00e4b815c06e01f00c005e029003d3819c07f038815c0a004f007001f26164c1740a204e016c0451907f01fc0fa076037017807d0007e83e41d80dc06082d40f929043015c08c02f014806400f7e07f01fc0fa076037017807dd041e40f0038019fe41c20c105b82bc0810007f03841b00c906283041720af056822010a06002f0100059c20d8068030417a0b905802b41400920460228110060f907b83a81cc0e406102dc145c20dd06a01f40bb7e07f02000fe07103381780ae03efd07c83041780b80580280081820bc05c02c015e0ad053829014008c02000b377188c18405a02100eb77164c1840c105e82d414409e021008b5c1920b7057822010f64812408a009002800c004ad008a00500180095a011408700500125c0d606702b80e205601f00bc04d0007083601ae0d006283041720b0057822010e0600204b015807102680f006002d0124001c20d806b834017a0ba05002481140608003041780b005782b41480a0047823008002c8003741b40c105c02bc1400920450102000c105c02dc15e0a00205f81fc08003f81e40bc04f01b80bf26164c1740a204f027004401ec9459305d0288138022a703380dc05e028013c04e007fc07c03901a80bc05c02d414809403e8154069b00b7054828013208700c6a8324148099046022010b7e07f02000fe076038817806e02ffe077030016c0b0057829813c08e03f80dc05dfa0f405d82e016e0b505200d3b01b80d0066832410a04c,0x198e194518ef18b018711832180017aa172d16e3168015f51584151314b01464141b1383133a12d4122f11e3117f112910c3105f0fee0f950f310ecd0e690e050dc60d7d0cb10c000b9d0b610af00a8d09f609aa092a08e108880849080a079906e7068305f8056004e2048b041a03b403680304026d021701c1015000b900560000) else (0xad00f907883a01c20cc06082fc17a0b605482800e004c0140032900cc06401a00b005002601100117807c01fc0f2071034015c092038c105f02dc16a0ad0500102b4022804e0170050012fc0fe04001fc0ec06e02d80fa3208402200d4052014006002000b680aa049022810807402200f007002400a0034641f007d03c81d80e807102c00e2320f804001e40ec07402c00e2f00f803e81e40e206802c00d4033f00f107483581980c105c82d816809802f01600a004f02600e0011d00d806803300ae04f026011e000e106c03581a20ce06602800fe058028013c0980400070023a01b00d006602e01600a50260120051d00d8068033018c0880260122000e106c03401820b8058028012408a0300103a01b00d006483181840a20490228091fe0e106c033c1820a00305e01f00cc05b02000fe0790340160098019d40660130092045002c001fe0c105b82a4140040e806c035c1a00cc026012008f5a011403500c80540140068003a01a00cc05801fc0de04f0265e01f80f806602000f206802c013006a019e106883300ae04c023e6032418a0540260117901a80cc06283080aa005f907083781a00c105002640c1c20cc06082640f20710348132000da06082e01600a004f025412408a0205c01e007f03c81c409e030014c001e20e806802f41600ad05281c2900cc06401a00b00500260118011e20cc04c81e40ee0570260103c41980c104c81f809804001b5e01f008003c81cc0b005701c00d6c208602b811806e029007001f25164c14402200ed9307002140c0022e106782c013208e0460222c98320138048e806082e01520a404400a3c41920b80548290110028f907883601920c404401235016807d03c81d6ca830814404201152019006802c0140092015002d2019006802c015c0a0049003c001f60e106d8340140060cf063826009204700c77036c1a00cf063023809dc80c505a02a014a0a201a80a7b01b60d0066831011804ce060e607201c80d40660325680450124014009ff07b83a81c80c205b828bc41dc0be05b826010e02e00c7883b817c0a604c021c05c018f907b83d41e20e106102a4144070a90448062000da06082f015e0a004e0248114040ee06802f81600af050023010e02e,0x198018b2184117d0177a172e16ca165915c3155214ee147d13a51342127611f9119610fe1081102b0fa00f570f000e9d0e440dd30d480cff0cb60c600bfd0b9a0b0f0aab0a3a09c9096609030892082e07ef07b0075a072806d2067c062605ea05ab054704e3048c044303ed038a033402db029c024601e30180011000ee00700000)) else (if page < 32 then (0x3d01980c105c02b415209402600d3a01980b805802bc15a0a902600a3a01980c105c02a40e204c018fc83a01a00cc06082a413008602b8130062019f1077833015e04e0266602a40b204c018fc83601a00cc05482800c004c0207403601a00cc04b825411004c0246c035c1aa0cc06482e014008802600633017008803c816409804900c5e418008002080f80780389b02d80fe07902080e006e02600b66032418e08702b0133a01980c105c02c015e0ad0548130051d00cc06082e01600af0548254098028d906602640b204c024e602a4098031016fc83c41a00c105c02c015e0a905382800e0040ad011804c02280b003801b80d40620190055e01f008003e81e40ec05801c00d75816c09e04c025c12403700cd201e20e906602a40b0050027813000f4806603200d0058028013c098007a482600b0038010006402c00898043016008c0380130080032016007002000f6007003300fe07902c013c098031b003c41a20cc03f81e40b004c018ff83c41d80e806082c015e070a482bc1520a7043011802c00e004001ec98330099f00e004001fc0f206803081780b005001b80800336107c02000fe079034016006e0198c83e010007f03c81a00b003700cf883301700b00500220098049023810005c007d006602c015e0a0046022009c04cb004041e20ce06603040b00500260082f00f8078833017c0b805802800b004c02000e006e035bc03e010007f03c81d00b003801bd201e20e906602a40b004c02300c6900f106602e01520a402c013008c0310140022c01010788330182058028013c098020b0038010007f03081600a004f0107f83e41a20c105f02a40fe029d3e09d02d68833018206f0278130052019d106603040de04f02600e00520198003f41f20d106082d4081980c105f813007f6107c83c41d00d106603041320840260100070037014806400b6108003e41980c806081600a004c01c00a4032016002d8409e04901b80a403200794033015e0a7034013008a038014802000b0007f83e41dc0cc05f01f80c205f02781338019008003401840b0057028013c0920200047f83e41a20c105f02a40f2029cc057829c098029013ca016e0af05381a00700300148023b81980be0580238098037014809e000f906602c014004c02000a404a005f90708330098040014809c00fd00e106c035c1aa0cc0440130091980a9053813004e007ad014806402280d005802b81540a004900500233017a0ac052823411400c,0x1c261bb61b461ae31a4c1a0319c7195718e7186a180717b0173f16f6167915fc15b3157714e0145313e2137f13011290122c1195112410b310500fd20fad0f090e980e270d900d200ca20bf00b7f0b0e0a7609f80987092408ff089c082c07d5079906cd061b05c4053904ae041703b4036b02fa028a020c01a9013900f000560000) else (if page < 33 then (0x70035019807d03c8160098049018806400bfa0f106082e015a0a00207c03c41980b805b028013205802b813008003501880bc04c01900a6c83301920a902600c4033b20cc054826009803100cff83f41de0ec07203701840c105e02bc14407cbc03e01980c105782b4100068030817c0ba05802600dc06a019bc03e01980b805481c40c204c02000dc06a03100cde01f00cc05b82a40e206102e813008003100cc601980c105782a413007902600c4050019f807403301700a9052026010007f0340130062019f106602e016e0a903481300635a01f009804502000fe07903a016006e0350188064015f00cc064030417e0af04c02000d005802600e0062019ad00f8066032016c09804502000fe079034016009804901c00c403200aad00f8064026011408003f81e40d005802480e006e03100c802a000f807883801980c105c82a41300800340130062019cc0570130062029d706782dc14c08e044021c00dfe0f1074039c1ae0a9043de026812e07c03b01820b405702b411807d03c81c80dc06403081680b004902100dc06a03101780b004802200f00640280120055e02c010007c03c41d00cc05481fc0e006102600e006e035018d802000ff07883a01c00d706a83481980c1054829c14a0790380130063ec0de06b834814e08702b5e01f007d03c81a00c205801a8067c41700a905202200d20318c02600f206102a80d4032008b003800fa0790308154063f80cc04081e40c204c8003301520a003c81dc0ae04c0206c833015204c02080c4033f00e106c833019009904001fc0d005802600e00634907c02000fe079034015c0920388c03841b20cc04c016009803801a80c4033a00cc05802bc15a08103c81c0098041fd07883a01c20b005681c2b405e419009804501a00b004901c00dc0620190055b82d415e0ad05482200516e0b505682a414c0880146803301600af05002301100840267883b81ae0cc06302bc0be04e0265801dc0e806602dc1520790260104063fe0fd07883b81600ad04781c2c00f1077038019808703f81e40c205f02c0158098031ee068033010e07f030817c0ac04e0266b82dc15e0a6044021c08f5a02300e806602c015e0ad054826011408802c013007003701880a004001900500231015a0a904a022010b5a0290118064026011406802c012407003701880640156007e038019808003c81840aa0500260083641ae0cc04c81500994808c03641980c803c81a00b004c01c00dc06a03100cff83d01e20dc06602d415a07c0267883b81bc0cf06302bc09dfe0fd07b03c41dc0e607203781840a203f7e033009804101e80d6f016007f03e01dc0e0066030010007002c013006e03100cd801de0e006601e40b004c02080c7e41b20cc0548130062019a003e41c20cc06002c015e0ad05481c009804101c00dc06bd00cc05802bc15a0810380184098041fe06703300c205f0267003301900c1054829813008704001c40d0057026012406201900a4641dc0db066032819008e04301a00b004c02480c404c016,0x226721dd218720af205920031f6c1ea01dfb1d631cd81c341bd11b1d1a6c198418b6180417c81765170f157314a713c1136b12fa12a4124011e911a0112f10d910350fc40f390ebc0e660dbf0d690d130ca30c330bb50b520aa00a2309cd08be087507c1073606ed063b05cb057504eb04a203e30372031c025d01e0019700bf0000) else (0xf105c02a414c08803480c7c41b20cc05f02a409803100cf883641980a9042813006a03100cff83c41820b80578280081e20c105c02d41600af05682a41400880428100059e20d906602b815204c0188066f20c805a01d00d005802480f0070035018805000be20d906602f015206802600c4032005bc83800fe079030815c0a0020,0x40c03b6035302e3028d01e9018600e100640000)))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<2121 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<11041 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank) i else 0x2000000000000010002400000010000000200000000000002000000000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<11042 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<11042 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<11042 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<11042 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<11042 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<11042 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<11042 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<11042 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<11042 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<11042 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<11042 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<11042 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<11042 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<11042 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<11042 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<11042 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<11042 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<11042 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<11042 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<11042 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<11042 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<11042 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<11042 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<11042 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<11042 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<11042 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<11042 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val)<11042 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val)<11042 ∧ rawSeed (1792+i.val)=rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val)<11042 ∧ rawSeed (1856+i.val)=rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg30 : ∀ i : Fin 64, refAt (1920+i.val)<11042 ∧ rawSeed (1920+i.val)=rootMask (refAt (1920+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg31 : ∀ i : Fin 64, refAt (1984+i.val)<11042 ∧ rawSeed (1984+i.val)=rootMask (refAt (1984+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg32 : ∀ i : Fin 64, refAt (2048+i.val)<11042 ∧ rawSeed (2048+i.val)=rootMask (refAt (2048+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg33 : ∀ i : Fin 9, refAt (2112+i.val)<11042 ∧ rawSeed (2112+i.val)=rootMask (refAt (2112+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<2121) : refAt i<11042 ∧ rawSeed i=rootMask (refAt i) := by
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
  · by_cases he17_25 : i<1600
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
          · have h := seedPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
    · by_cases he25_29 : i<1856
      · by_cases he25_27 : i<1728
        · by_cases he25_26 : i<1664
          · have h := seedPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
          · have h := seedPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
        · by_cases he27_28 : i<1792
          · have h := seedPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
          · have h := seedPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
      · by_cases he29_31 : i<1984
        · by_cases he29_30 : i<1920
          · have h := seedPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
          · have h := seedPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
        · by_cases he31_32 : i<2048
          · have h := seedPg31 ⟨i-1984,by omega⟩
            rw [show 1984+(i-1984)=i by omega] at h
            exact h
          · by_cases he32_33 : i<2112
            · have h := seedPg32 ⟨i-2048,by omega⟩
              rw [show 2048+(i-2048)=i by omega] at h
              exact h
            · have h := seedPg33 ⟨i-2112,by omega⟩
              rw [show 2112+(i-2112)=i by omega] at h
              exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<11042, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<2121) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<11042, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<2121
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)



set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x979021082c2c07b20b5f047f828240746045d01bc831f4092a067702d78086616660dea809bc13ac078a081b052a81fcc0f9e08a7041c82fcc094a056b01f98424411960ff507ef8213c1282093f083e8422c1e720e9707bc82334119e077703bc821e4118e02c108108329200e3056b01e28206c1fea0fdf042780864118a0071052a812cc186e0137083e8422c119a05f30467404de026e02c682f9c3fac0ad603c5040d801c409660c37010c8231411960ff507ef8213c0fe607cf0453820e417e6094301a880b1c0be607770820837141fff00e7043c417ce1196035101e28206c096608c5016f83fd41fbe084f04a0824fc118e05f3065280e6c061e02fd072280b0c1ffd0feb82b580f14103600710259830dc14aa08cb010c8231405be0ff507ef8213c1282093f003e8260420fa108b04668233c187e0351082080c3c1b270ca50463430de1fbe084f04a18367c00fe0ffc8038c232c043208c5016f822dc0556056b01e28206c1fea0fdf0427825041286093f0452820dc113e098104bc803b4138602c706cf809ac04e60ffd02578129410f20feb0463830dc05f20f3501608233418d208cf0095808b4194a025d01a68096c179e0ae101a0802cc138a00d300688364c07f2002f0038430de118e03c5040d8250c1fbe084f044f826041ffa04af043c80f0c0ad602ab04e1803b412f20ff503f981f3c114e083905f982504127e0309018783294201a024b0467808ac186a08c10466829dc141e011903558289c179e043b021a810f4025a0c3687f5c232c113e09c300768175c20720c41046182334119e02c5008c804ac19470feb017c4270e06de103b053f8231a058f08b7046582504127e093d03f981fc41f8a0d3b03e781f3416d6030b0187805f41e3a0f8300b1805ac1a6e08c30460828240bae0a77033d8160c118e023181188092a043308b70465815ac078a081b07fa83f7c109e0941049f824f40fe607f107e2834ec0f9e07cd02e681714118e08c306518227c01da036f04e1841e4201a024b012483ba4043202c70185805ec02fa015307538305c02de102e8163c232c01da02f3017a836cc058e02db043c8405c119d1079846583fd41fbe084f0187841dc05e60db3015f80b1c10f208cd0821c12bc18e50d9784658231c06de098101e28206c1fea0fdf04278250c1ffa0fe3025780c3c1b66087884e1c232c118e036f0076826040556056b01e28206c1fea0fdf042782504128608a5041b8367c04d6027307fe812bc10f202c507f180cc4061e02f9016d80b54119e0677061a82334023202150148c2f5c0652065f04e18365c05210fe3846380dbc0556056b07fa83f7c109e094104a1824fc201a0ee9046682bfc186a10788651c0f14103603b702b581fcc0f9e08a7041c82fcc12860a55025980f4419460d9f003f83f8a194703c5040d812cc076e07f303e78229c10720bf3052a80f440b8a08c302e68231c119602ab02b583fd41fbe084f04a08250c127e104301b7841dc201a0ee9046681da40cba04d503548328c20f30fcb0467441de116e08cb04a0824f40fe607f107e2834ec0f9e07cd01878097c1b66017b043c8054c07060d388821c231c11960ff507ef8213c1282093f083e8422c119a08cf01b280afc1dd202db0810c0c3c05f902ab82b580f1410360ff507ef8213c0fe607cf0453820e417e6094104a1824fc1306097b04c280aac056202b304328227c14aa04b3083e8422c1ff608cd04678191c0c9206a30465837141d2e0521043c822341f4200e7072284104069e030f046382b841dd2062d880d823120ad703c5040d83fd412820935049e81fcc0fe20fc5069d81f3c0f9a08c904bd8261410ca089f025983fec156a056b01fc80fcc07ea088d069b818b40bd205d3045b823141cef002f00b4819461ade0f1c8316c3f7c109e083903f98232412f6086504c28227c078a081b025983fec156a056b01fa82d3c140607cf03e681fc41f8a0d3b069b80fcc111a03f9052a83fd4114e0bf304a0824d41286093f049e8232c0c5a05e102e883b4c118e08c5046080db4005e022b00b8835a40495062d846583f7c109e083903f98232412f6086504c28227c078a081b025983fec156a056b01fa82d3c140603f304468103c07ee0a5504c183fd40f9e08a705f9825041286093f080c839dc0ca20385043c82a8c118600e7021f8110c058a04d502248112c119a0521051380d8c0c5a02f304638402e061e0ee8855ac193404fa08ca82b5c232412f6086507ef8213c130603c5040d82614113e04b303f981f3c114e083905f98250c084203d905af828241b82087907fd829541fea0941049f82ad40c9605e102e8817640ad608cb04638231411860a2701b680b14086e0b390467830241c17030f070542ad60f9e07cd03f981fc41f8a0d3b07ef8213c1192098301e28206c130a089f02598229c10720bf304a18108407b20d3906e0821e414aa0ff504a0824fc116e0ab502ed8179417de08c304638233402a60f7b800b82dbe06ce0b6e855ac22dc1192097b043283f7c109e098301e28206c130a089f025981fcc0f9e08a7041c82fcc1286042101ec82d7c141208ff06e0821e407b60ffb07fa82504127e08cb05ba8194406f20ab501db80e8c08ba08c50446813cc01ce08cf01ab83dec2082030f06048231a078b0fdf042781fcc0f9e08a7041c82fcc1286100b04658410c113e107701e380f04077a1079045b80f141192098304bd83fec04f20865080c8108407b203db05af82dd4162b08ff058a44066116e08cb0464809e40fe607cf0453820e417e603f701fa81944169e0aa70810439de07ae04cd06e08149c07ee0449073b81942078b107701e280f1c2086089f07ef8213c0fe607cf0453820e417e609430843840642112108d043c44066201608cb08438410c113e108f02758223401ee0fdf0427841dc078e03c5083e82334211608cf01a8841e41fea07f303e78229c10720bf303f883f141a7607cd05af834e407ea10910841836e4099a030101858406410f1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1021082440b1e119603c5040d801c4026e08c502e68231c111a04a501db831f40dc608cf01ac81b940dc20a5503f981f3c114e083905f980f440b8a08c30275815ac07e6109107fa83f7c109e094304bc8365c20ee0641080682a8408520462809bc223409d603c5040d8129407e608cb02b583f7c109e07f303e78229c10720bf304a1804dc1302) (ReplayFast.packedGroup 1 0x26f088d0252815ac07e61091046583fd41fbe084f052a813ac026e08c502e681714076e08c70461831f40dc606e7046780d64058e107d07bc823341e46))))
def a0 : List (Nat × Nat) := [(56,0xf806c83301900af054813006e031), (155,0x7c03641980c806082bc152099044013006c031), (268,0x3f81f00f70730358166079), (280,0x160070037c10006102c015c0a0020), (328,0x5f01f80f107002b410007d03a01c80e006603201840b8058028013008404101e00d4058022), (341,0x1b20cc05481c4098031), (482,0x1b20cc0548130062019), (693,0x1e00d906602a4098031), (790,0x1b20cc04c81580a804c), (808,0xc804301a00b0057028012408c02600b0038010007), (1249,0x1e20cc05802bc15a08103c81c0098041), (1370,0x1d20cc05481c40d204c), (1418,0x18c0af0530258110087), (1463,0x7003500fa07103081600aa05002200d4040014), (1563,0x7883301700af05481a4098031), (1617,0x3e018008003c81d80e805802080f8078038), (1737,0x16007003300fe07902b8140098020), (1739,0x7c03a01c00d906602bc15206802a8130082031), (1797,0x16107c02000fe07903a01a00ae055), (1851,0x6402180d005802b81400920370130038010007), (1981,0x7003500fa07103081600aa05002200d4040005), (2033,0x5801d00e006c833015207902a8130082031), (2047,0x1980b403c8130072037), (2053,0x17907002000fa07903081540a0020), (2060,0x3e01e00e9066032015e0ad054829c12804c), (2064,0xb083e010007903b01d00d0058), (2081,0x7e83d016a0ad0548264128034), (2108,0x16107c03301900a904c82000d00550260104070031)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x84f04bc8219413020ffd03238232c01f202ab04618270c0c9208b7031c81904186e007107fa81fcc0f9e08a7041c82fcc1282093f049e81fc41f8a0d3b03e6809241846038100bd80c2c05e602c10164823340cba0623069c8280c07b20be901c282ff408860a5105268169408520a37035dc163c1541062384c28232412860fdf0427825e410ca098107fe8191c11960ff504e1830dc01f2093d04a081924116e017b018580bcc059208c30320801c40fe607cf0453820e417e6093b03f883f141a7607cd047d823f41a6e054301fa8167c0842001902ecc0f741ac1038184618231c1fea093f04a08250c1fbe084f04c28232412f2086504c083ff40c8e08cb04e1809241846100d0324822dc0c720641061b801c40fe607cf0453820e417e607f107e2834ec0f9a056b05af834e407ea0a09048480564162e045d02308109c08520aa102ce80e040bb205a902c68163c118a0a370652813fc119d05d98465803e4116e02c9035d80bcc2022108482cec167c15a205a682b5c280c070a053f073941516114e08390119808dc119e0bc1080940f160eaa075080d0c29dc03420a0f02ab82b8a0557094307ef8213c130a08c904bc8219413020ffd03238232c13860649045b830dc1fea0941049f824f40fe607f107e2834ec0f9e07cd006b82314055600f906d9841e40616017b00be8054c1d4e0c1700b78230414ee067b05078160c1c5a0623019ac092c118d02ab84a183f7c109e09850464825e410ca098107fe8191c119609c30324822dc0c820c37003881fcc0f9e08a7041c82fcc1282093f043c840d4162e088d01fa803b4169e1079050180e0c07920e73052b80554118e0ee902a2823340b3a0c72806bc250c1fbe084f04c28232412f2086504c083ff40c8e08cb04e181924116e0c3707fa81fcc0f9e08a7041c82fcc1282093d03f883f141a7607cd07c180c2c16d60db30446840d410f1007187ef8213c128603c5040d815ac00e204bf032380aac130200d68155c1f340f9e093d04a080f141036007102f483fd4116e05db04618174c118a07f303f883f141a76033507c18097c0bca08c702b58191c097e02ab07ef8213c127e089f052a841f4119a021501248093c06aa022b01dbc233c1dc208c0819ac0f141036007102e9823140bb608c302f4812fc0ad60fdf042781fcc0f9e08a7041c82fcc128607f107e2834ec0f9a007f061b84134161a086501ec80f5c0be60979069c821e4113e0017052a81dc4164a015181e8828ec0a3d007182b580f1410360ff507ef8213c128608cb0038817840ba205d903248231c118a08c300a8801fc066a097901b783f8c10ca030f07fe80424095e04a5043c82234073702c5019bc0b7c05f1033580a880f141036007102ec8230c0ba208c502f08231c1196056b07fa83f7c109e07f303e78229c10720bf3044f83ce414aa04b3083e8413420d208cd01eb8223406ca02bf0824821e4061e02c7807380be202a3056b01e28206c1fbe084f01638227c14aa04b3083e80544119902c781e28206c00e205d90461815ac0c9205e104bc8365c10c9015181e28206c00e205d9046181744118a05e10463815ac0c9208cb07fa83f7c109e094301b280afc2092030f071180bf400fa0f39006bc3ff412f208648038c232c0ad603c5040d83fd41fbe084f03f981f3c114e083905f9825041286093d03f883f141a7608a5041b81f34116e00710432825dc12f2089f052a812cc20fa08cd0163823140b9a05c501db804dc118e08c301e880c3c04be0365010a80afc05ee104d020d83ec405fa02f300bd8270401ae015300a8822341a720ea706408280c070e0c1704888233c11820a77051382834066a04d7060a40cd606620941049a824fc12760329059880cdc066a0d8105f040bde118608c707fa83f7c109e0941049f81fcc0fe20fc5069d81f3c0f9a03d901eb834e410f20153000b8301a058f02c707ef8213c00e2086504bc8227c078a081b0259815ac14aa107d04668232c1fea07f303e78229c10720bf3079c817cc07a2039b046180afc05ee08c7082480d94061e02fd017c8413420d203d70316c3ffc111905f3845b83fd41fbe084f03f981f3c114e083905f982504126a093d03f883f141a7607cd04f982d3c1a6e03d900b483e140066104d02d7c35bc02f902f787ef8213c00e2086504bc8227c078a081b0259815ac14aa107d046680aac1fea07f303e78229c10720bf304a1829fc0eee0c43028f821e405ee0d9f079e8413205ef08cb015f83ce4113e08b704a0824f40fe607f107e2834ec0f9e07cd07c180c2c05ee0e1f007383cda058f0fdf0427801c410ca0979044f80f14103604b302b58295420fa08cd04bb822dc11960ff503f981f3c114e083905f9825041286093d049d81fc41f8a0d3b03e68424408420b1701ec80f7410f20d39016380d94118e05cd02eb8231411860f8300a98005c1ac102c7846583f7c109e00710432825e4113e03c5040d812cc0ad60a55083e823340fe607cf0453820e417e60977058b821e4058207cd03f883f141a760943021080f641a721091045b83fd41282093d016380c3c04be02fd00bd83ce402a6062c8163c232c1fbe084f00388219412f2089f01e28206c0966056b052a841f4119a07f303e78229c10720bf304bb82c5c10f202c104a18108407b20b5f0848822dc1fea0941049f824f40fe20fc5069d81f34026e08c5079c80bf40616017d07c18058c118608c102eb829dc141608c7051383294086e0b390467404de0b9a05c504638412411850071846580aac0ad603c5040d83fd41fbe084f03f981f3c114e083905f9825041286093f00388223407e604a50848804dc113e098104bc8270c1ffa1035021082c2c0c82087901ec803e416be0a0901d180b1c09fa08cf08208231c0b5e0ca50806840a4049505af81f9822dc11960ff503f981f3c114e083905f982504127a030f012f8308402fa0495881282312058f045d0248812540cda0ad70550404de0fe607cf0453820e417e603c5040d801c4026d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa09037280e9408420a27018582314085a017d00b183fdc08c106e784a183f7c109e09850464825e410ca098107fe8191c119609c30324822dc186e0ff503f981f3c114e083905f982504127a030f012f805ec02fa056b05af823fc07ea0a09037280de40aba016b046241b96119603a501d181b8e118a0b6b04464188e118e098504648250c1fbe) (ReplayFast.packedGroup 1 0xdcb086504c083ff40c8e08cb04e181924116e0c37003883fd40fe607cf0453820e417e60941049e829fc14ae03cb05f482d7c07ea))))
def a1 : List (Nat × Nat) := [(56,0xd906602a4098031), (107,0x6602e015205702a8130082031), (155,0x16006c835c19809903e81e4098031), (168,0x4001820b8058028013a09904b0220080018), (208,0x3c41dc0d706782bc0be047), (341,0xcc05c02a41320550260104062018), (355,0x17807c02000f207603a016006e035), (379,0x1c00d406602a414a07d03c8130092031), (410,0x160070033010005e02c0140098020), (411,0x17807c02000f207402c015c070037), (448,0xb003801980b805482640a804c022810406a031), (461,0x2f00f804001e40b005702a80e006e035), (475,0x7883a01980c103f01c009c04c), (482,0x7f83f41f40f607883b81bc07e), (586,0xcc05b82bc14c0880438158098047), (674,0x17807e83c41dc0e6072035c19808003c81a00c205f02c013c098038), (693,0x35415a0a904c822010a045), (718,0x3cc1b80d806a8310128054), (727,0x6402180d0058028012408c02600b0038010007), (748,0x2920ad054829410804400a0030010005), (761,0x1e20cc06402e01520a704b815c098031), (785,0x5801c00cc05c02a413204c02080d4062018), (790,0x1980b605a01e4098039), (861,0x7503981c80db06a834c1840a2), (881,0x5e01f00d606602d81000790340160098041), (882,0x3c41c20d506602e01600ad05482640e004c02080c405c018), (883,0x16106a83301700a904c8130082031)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x94304c282324018a0d9f03f981f3c114e083905f983f7c109e03d9020f8280c12f20865006b812fc119609c3025282234095e08790260812cc1fea065d0634810fc088608cf008d8113402560aff05e7809741f95061f845b825e410ca098104a182614119200c506cf81fcc0f9e08a7041c82fcc083e03f701fc83f7c109e00d7025f8232c138604a50446812bc10f204c10259801c41fea02df016d80b84119e0c6904668046415ee06570550816341602016500b7823040c3e05bc8580c2504126a093d00c0806341ade00cd806682f3a15ef0979043282614119200d7025282234097e08cb016d8233c0cee02df045b82604128600c506cf81fcc0f9e08a7041c82fcc083e03f701fc801c41fea0fdf042782504126a093d03558110c14ee0429046082a8402ca058d02b08060416e206e581d4835ba052300c5006b812fc1196027301358261411920d9f04a183f7c109e097904328270c094a088d0257821e409820ff504a082294106e02c5017c80b5405b608cf033b831a417b208cd04638046420920215019880a4202d70fdf042780f64140609850464803141b3e094304bc8219401ae04bf04658270c094a088d0257821e409820ff503f981f3c114e083905f98250414fa0e89046180b1405f202db0467819dc18d20bd9058082334118e065f010a82f5a018b094307ef8213c130a08c904bc8219401ae04bf04658270c095e087907fa81fcc0f9e08a7041c82fcc02d606e50462837b4169e0a0301ec803141b66075d87448230a018b0979043281fcc0f9e08a7041c82fcc130a08c900b5826041fbe084f0372823141bda0b4f01ec82bdc07f20a0303e681fc41f8a0d3b069b829f40c920943006b812fc119609c3025282234095e08790260812cc00e20935049e80c24060a030f0155823040eba0e6702258111c02360bcf0062835941617016507a94031610f203a9001080f3c070e0385046180b14017300c5005c41d761fbe084f041c81fcc02d60979043281b94118a0ded05a780f64140609850464829f40c920943006b812fc119609c307fa81f3c114e0bf304a0824fc077e0a5705fa8231c201a08c3057f840720dcb09850464805ac14fa064904a183f7c109e097904328035c097e08cb04e181294111a0981003883fd40fe607cf0453820e417e60941049a81fc41f8a0d3b03e682dac061a02ab046083d9c073a0af70209c0f6416be0a090206819dc0cfe0e07046741036165a06aa81cec24d4127a03f901fa8392c1a6d02ab818780c24130a08c9053e8192412860fdf0427825e410ca00d7025f8232c138604a50446812bc10f204c1025981fcc0f9e08a7041c82fcc1282093f033d8283c0d5606a7057f8233402320bcf0096804ac08ba045f046780fd4081a043503ae82d3c1da608c7077480efc17ea08c280b5c0aac12860fdf0427826141192097904328035c097e08cb04e181294111a0ff503f981f3c114e083905f982504127a07f107e2834ec0f9a08b700be8104c118a0ad700b1805ac1a6e08c101fa8282406f20a77033d811840772039d078b8109c0a8b0dab05134104e1fea0941049e822dc0556017d04a183f7c109e09850464825e410ca00d7025f8232c138604a50446812bc10f204c1025981fcc0f9e08a7041c82fcc0fe20fc5069d81f34082606e504608305c02ce0d3701fa815120dcb08cb04c28232412f2086504a08250c127e0a77033d806840d4e0aff046680b04023202f3018480c3c179e012b046781d7406690413806b81294111a04b304c28232412f2086507fa83f7c109e094104a18104c0dca08c1053b8155c0cf60a0f02c18117408c20621030f81b9e025a0427028141b960fe607cf0453820e417e607f107e2834ec0f9a0fd500b3834dc0a8b0a0901c0c0e9406f102ab84a183f7c109e09850464825e410ca00d7025f8232c138604a50446812bc10f204c107fa82504127e030b012f80bcc05ea0b6b016080b6c118a08cd0467819740eaa0677063481aa40c820639053f829dc118e024b02a28230201af09850464825e410ca098107fa83f7c109e07f303e78229c10720bf304a0824d41286093d03f883f141a7607cd07fe830dc0c9208b7015581b94118a00d7046180e0411fa09d301ec815ac1d4e042100bd8008c02d20fc681c0c1b94118a00d7037380aac130a08c904a183f7c109e09790432826041ffa0649045b8191c186e0ff503f981f3c114e083905f982504127a07f107e2834ec0f9a0b5f069c80fd414120421058b821e4000e0b0b00bd805f407020163053f8295c11820a27033d8394a161708cb00828250c1fbe084f04c28232412f2086504e183fd4030a030b073c83084111a08cf0571c19dc18e106e5837380aac12860fdf042782614119209790432826041ffa064704658270c0c9208b70320830dc1fea07f303e78229c10720bf304a0824f4127607f107e2834ec0f9a06e505af834e411fe03f5050480e9408420b1701bc80f7410f2055d0003805f41ac2030b00a980e0418f608c3053f8295c119a0a2703b3819740bfe0437076c41b9e130a08c904a183f7c109e09790432826041ffa0647046580aac020a09c30324830dc20f206e7046142b5e16d60a0d818583c720dcb09790432826040fe607cf0453820e417e6094307ef8213c07b2042101f98223407f207cd03f883f141a7608fd07538280c13a602ab04c2823241ffa064704658270c0c9208b7061b83fd41282093d0311805f4182e08c1033d8283c03420f2d056e8231a0c470021046582614119209790432824d4127a030b06b7836e402ca016f046782304079b0677030f840520557094307ef8213c130a08c904bc8219413020ffd03238232c13860649045b830dc00e20ff503f981f3c114e083905f982504126a093f049e81fc41f8a0d3b03e680aac118606e703728231c0c46100d0125821e4206a0b1701c48223407f203f501e682d3c1a6e05f302b5800c4118a017b06b78068413830165046041b96055608c304a183f7c109e09850464825e40dc9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x67705ec84164116e045d023080bdc0852042f055081ab40523058d039d816e202d7094307ef8213c130a08c904bc8219401ae04bf04658270c094a088d0257821e409820ff503f981f3c114e083905f981fc41f8a0d3b03e6823f413a60a0301ec83a9c02d608b701488230c0ad603850739814f415ee08cd016080be405be061f046242bde1302) (ReplayFast.packedGroup 0 0x17bc12bc10f204c1003883fd4058202f9016f80b6c05c208c50467837b4074a))))
def a2 : List (Nat × Nat) := [(92,0x2680b403a00fc07803801b80d402e014), (98,0x3301520990340130082031), (102,0x14006002000ee04101e00e006e017), (107,0x3301700a904c8130082031), (181,0xbc03301520990428130082031), (328,0x2020ff07b03cc1b00d706a82fc12c056), (341,0x17906783301920a904c8130082031), (379,0x2f00f807883a01c80cc06102e41600af05682a414c0a5051026411c08704001f40f207002600dc06202e), (448,0x6b831814c099047022010e006), (462,0x15a02f20af054829c11405702300dc06200a), (486,0x3fc1e20d7067831815e04e), (518,0x7883b81d00d005802bc15a0a605282380e002e), (521,0xa703c41d00d006703301600af05682a414c0a5038015c0a004f026011805c00e), (674,0x3681a00ba05802b414009e0490238114088), (785,0xa483e01ae0cc04302000d005802601240820370188098032007), (882,0x2920d704c825c10c0460130038010007), (883,0x1fc0c005f82d815e0ad0558278082037), (942,0xcc064829013208c04402140a804c), (1248,0x19c0cc026012408e007), (1286,0xbc83200d005802b8140092007), (1387,0x7c032010007903401600ae050024810406e007), (1393,0x7f83c416e0b005782a411c02e), (1403,0x7e83301520990428130082031), (1413,0xe806c035c1a00cc027813008e007)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7cf0453820e417e6093f049e81fc41f8a0d3b03e680fcc206a087900838108407b20b5f069c8001c0092036b80c280c041f660de9024a4041e0fe607cf0453820e417e60fdf04278260412f20865081a821e4130a08c9033d823040cee08cf033f803140d1a00b3040d8191c1196010504a18270c0c9208b706cf83fd412820935049f824f40fe20fc5069d81f34082a049f008380124000e0d3907538280c1faa0165021f80634061601b100d18046c05ea033d05e74041e12f2086501f9826141192067b0460819dc119e094307ef8213c018a064704658270c1b3e00b3040d83fd40fe607cf0453820e417e6094103f883f141a7607cd00c280c041f660fd50719812541a6d00c580598206c130a08c904bc8219413020ff507ef8213c0fe607cf0453820e417e60943049f824f40fe20fc5069d81f341ffa0107006282234094e03f3081a8232c083e087901ec80f741a72000700248094c205a100d081c82334041f011900b5c0b04170100c580598206c12860fdf0427825e410ca098107fe8041c130a08c907fa81fcc0f9e08a7041c82fcc1282093f00628094c02d6036b020f80f6416be0a0901078117408c2040d02888120c085e0a7f053b813140d5a08c7046081d640ee60fad04674083e02d6087900628094c028200b3040d8250c1fbe084f04bc8219413020ffd00838261411920ff504a0824fc0cee067b046782304041e08cb025a84024118e100707d64083e018a025307fa8083c2019036b80b5803140282094307ef8213c12f2086504c083ff40166081b04c28232400e207f303e78229c10720bf3049a824f40fe20fc5069d81f34090a03f901fa834dc00420d63030f80dac0cf608c100b2805d41ec1036b843c8206c020e08c9057f81a9c119a051d01b580464098a0bcf05e882626025608ce830fc29f414ee09c1045b4083e12860fdf0427826141192097904328270c02d608790062805040166081b04c083ff4020e0ff503f981fc41f8a0d3b03e781f3420720c41010782334119e04b50260c0b0420cd016b8062803640166081b04a183f7c109e09790432826041ffa010704c2823240fe607cf0453820e417e607f107e2834ec0f9a04b101eb840d41196041f01fc80fd41a6e002100b5831041fd208ce8122c04ac019d016b83e781f340fe607f107e2834ec12f2086504c08250c114e083905f983f7c109e03d7020f80fd41a6e09350062824f407f200b3040d800841ac60b4f05018261411920ffd02588232c138604a901808094c1fea0941049f8231c201a0add0807831a4119a0ee90461836fc116e016900b28035e118a01a10460403160166081b04a183f7c109e09790432826041ffa010707fa81fcc0f9e08a7041c82fcc127e093d03f883f141a7607cd0811402ce130a08c904bc8219413020ff507ef8213c0fe607cf0453820e417e60943006b812fc096604af0252813041196087904468270c018a0d9f005980c24061e016b01fa82824083e020f080680914081a0413853b82302041f08c9081c83104119a08cf008c830aa02d7020f0462805ac016609850464803141b3e00d702528223412f2086504c083f7c109e07f303e78229c10720bf304a181fc41f8a0d3b03e682d3c0c3e0d368107c05ac016609850464803141b3e00d702528223412f2086504c083f7c109e07f303e78229c10720bf304a181fc41f8a0d3b03e68104c169e0d3701078187e07b2016901ce8107a0827016b005980c2c060a09850464803141b3e00d70257821e4097e08cb0260825e410ca098107fa83f7c109e07f303e78229c10720bf304a08250c127a07f107e2834ec0f9a08ff01fa828241bda03a507538107c06f203dd02aa8157411820181048480914207208cd01d4c0b0405ef0119005a409160166030f018482614119200c506cf8250c1fbe084f04bc8219401ae04bf04658270c094a088d0257821e4098204b307fa840341f9a045d0467804b418d2101105e74083e02d600b3018780c2c061209850464803141b3e094307ef8213c12f20865006b812fc119609c3025282234095e08790260812cc1fea07f303e78229c10720bf304a0824fc127a07f107e2834ec0f9a0b4f069b8280c07b20af7046680464179e01230094804ac119e067705ec8231c04920ee9012580874041e08c303128363c0ad60e89012280aae02ca018080b5c02cc061e09850464803141b3e00d7025282234097e08cb04bc821941302007107ef8213c0fe607cf0453820e417e6093504a1824f40fe20fc5069d81f34116e0a7d02b6805ac118a0ded07a982d3c1a6e03d9057b814cc13ca041f04668230c07f20d6501d480084163a10490463405ae016608b70155823040fe607cf0453820e417e6007104c282324018a0d9f053e815bc061a00d702528223412f2086504c083f7c109e0941049a8250c0fe20fc5069d81f3402e6039d02098107a016709850464803141b3e094307ef8213c12f20865006b812fc119609c30252822341fea016b05af80bdc119a065d081c831a4118e08cf0095802cc04d609bd045b829f41bda06ab0462840340577034d0570402ce01ae04bf0465812bc10f204c104a183f7c109e09850464825e410ca09c307fa81294111a00c506cf80bdc119a0c69046780b6c05f202bb04db804ac207208c700b582d7c07ea08ff0259826041282093f0452820dc0c3e08c501168329404ba034d012d82f3c067e0341005982714165600d2830fc035c097e08cb0257821e40982094307ef8213c130a08c904bc8219413860ff5025282234018a0d9f017b8233418d208cf016d80be4057609b70095840e4118e016b05af8282407ea08ff025981fcc0f9e08a7041c82fcc128209350452820dc0fe207cd01d280de40aba0555046083f340466025d01a68098c06820b1b00d382f3c1312067f04e282694022e0e8504ad82f7a05ef0fdf042782604128609850464803141b3e07f303e78229c10720bf304bc8219402d60b5f01fa8107c07b60a09006b812fc119609c3025280bdc1119) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3d901eb8103c16be08790504831ec059204610466810bc085607550242c2c1c0e61010780598206c130a08c900628191c1196010504a183f7c109e097904328270c0c9208b706cf83fd40fe607f107e2834ec0f9e07cd033b8233c20c60979043282614119206770467802cc103600c503238232c020a094307ef8213c13860d9f04c083fd40fe6) (ReplayFast.packedGroup 0 0x207c18e40c820d9f04328229c1072))))
def a3 : List (Nat × Nat) := [(89,0x1980a904c8130082031), (98,0x1d00cc0548130082031), (107,0xf1077033015e05f02b0138098047), (131,0x1de0cc0548130082031), (181,0xb404c01f40f205801e00e006a0240100064028008), (263,0xb404c01f40f205802080e006a0240100064028008), (290,0x13605b01fc0ec04101c00dc04c016), (341,0x14806401600a004f0248110010007), (349,0x16107f02000fe07903701840ae03e), (379,0x13405a01f40e804101c00d4048014), (437,0x8c83e01e20e906602dc15e0a9053022010e08003f81e40d005802600e0062019), (468,0x13405a01f40f204101c00d4048014), (519,0x2f00ff07c03c41dc0e906602c015a0a905282000f207502c013005c019), (521,0xf1068833009c04c), (578,0x4001fe0fd07a03b01cc0e406102f014407c), (608,0xad00f804c022810007f03e81e40b003701a80c403200a), (783,0x1e20d1066013008e007), (1220,0x1fc0cc026010407e037)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xfc5069d823fc1d4e09d300598227c00e20ff507ef8213c114e083905f98250c127a093b040d8295409660e8b083e80f240796088d046683694074a09f504f9823142122041d0211801f412ee007b003a80f5c10ca0879084580064119e02e5024a811fc061e039706aa83f2c0aea015907f84125610f2089f052a841f4119a088d046581dc40e060b93028f80b341f4204d70240c033c01c200b4823fc0b0406a202fe8062c1f340f9e07f303f883f141a7608ff0753802cc113e007107fa83f7c109e08a7041c82fcc0c8e064906cf8232c018a081b052a812cc1d16107d01e582234119a03a504f98231405be0397061f801f401ce0dc1043c40e5e1fbe084f00598227c103604b3052a841f4119a08b7003883fd40fe607cf0453820e417e6094104a1824fc127a07f107e2834ec0f9a030b018783c7c1f0608c30578821e401ce02c108428135c0a3e0b3903bb8364c119d00c58324822dc0c8e08cb06cf81f340f9e07f303f883f141a7608ff0753802cc113e007107fa83f7c109e08a7041c82fcc12820943049f824f405da00c5018080c2c061e0fb300bd83c7c02a6004900288230c14aa04b3001e841f407a608cd01c4821e405821085026b8147c16720691034f83ebc0eee0779046782304118e0add050581564047605828176c02cc113e0fdf042781fcc0f9e08a7041c82fcc096e007d0080803dc10f2088d0169c0fec162d00c583238232c1b3e07cd03e781fcc0fe20fc5069d823fc1d4e00b3044f801c41fbe0943006280b4c10f20397046780d6406a202ed0463823341c620a7f052c82bd41185039783238232c0166089f003883f7c109e07f303e780e5c09aa04d302648233406ca08c705c18309a072f094307ef802cc0c8e08cb0169821e4113e0779015981924116e063903208367c00e20ff5042782504127a07f303f883f141a7607cf03e680e5c1eaa051f0446812cc1fb6018500bd8054c118603ad01b2830fc118e10450207c2f24118903ad8453820e4119a065d058380dae06d6072c81cbc001c0c9208b703238232c0c72064106cf802cc113e0ff507ef8213c12820943049f824f4114e083905128295414b20049046380614209e017b04668054c0cba0b07046183b6406d705ab039840b4e113e0779042780f5c188604cd050e82964020f043f046381974208d00c583238232c0c72064106cf819240166089f003883fd41fbe084f04a180bcc05ea00c5046781d7c05a6087906218368c099a0a55025481494020e1065082e4041e113e087906218294c14aa04cd046581f340f9e07f303f883f141a7608ff07538274c114e083905f98041c111a0e41017082314162e0c7704f98149400160b43057e80e5a05a7075f04658229c10720c7b0164823340cba04d502424041e1196089f03f981f3c114e083905f980fec09de10330292821e409aa0f4c8062c191c11960d9f07fa80bd405e600b3044f83f7c109e07f303e78229c10720bf304a1836e41bd202dd04468231407f6049f01d7831f4092208650276825dc20660879063d80b24119a065d083e81da409aa0a1d0529831b201670ff507ef8213c0fe607cf0453820e417e60943049f824f40fe20fc5069d81f341302097904c282194119200b3040d803140c8e0d9f04658270c020a010702078223407e61035043c80b4c084203d905af834e41412000706388012406d608ce8169c250c1fbe084f04c28232412f2086500628191c119609c3049e83fd40166081b06cf81fcc0f9e08a7041c82fcc1302040f0446840d410f20db504618041c020a063903208192400e2094103f883f141a7607cd020a81204169e0d370501813fc05ea02f3063d80b24119a065d05fe8110c087e0429027082a8405a608cf0815831c205a707cf03e681fcc0fe20fc5069d834dc116e08cb026e8231405ba02d3024a81634075a047f035881c44146d04ff80598206c130a08c900628191c1196010507fa824fc127a030101858012c12220fb2826ec40fc1e39049583e781f340fe607f107e2834ec1a6e08b70453823140b1a05b902db8159402de05608240c1fcc0f9e08a7041c82fcc1fbe084f04c0825e410ca040f0446840d410f203f30083802cc103609850464803140c8e08cb00828250c13860d9f07fa824fc127a07f107e2834ec0f9a08ff050483a9c18e2045d00038233c0902004901bc8061406020fb30719815741189040f8083802cc103609850464803140c8e08cb00828250c1fbe084f04bc8219413860649045b8367c13020ff503f981f3c114e083905f981fc41f8a0d3b03e6840dc1b7202f304678103c0a3a0421024a834dc1412045d02888137418e204c4826ec2614119200c5031c81904114e083904bc821941fbe084f028e8041c128607cf03e681fcc0fe20fc5069d812541a6e0a090230810a415420ff503238232c0166081b06cf8270c020a0649045b840dc1b7208cf022e813ec09fe0ea7017a80b8405e6093f049e83934118a007104a08368c09ba0fb300bd8157402a6015904618163415f205a302de8242615020773851e828da09bb09850464803140c8e08cb07fa8367c12860fdf0427825e410ca09c300598206c020a07cd03e781fcc0fe20fc5069d81924116e103701798368c0c7206410453820e40a3a0107024a834dc14120461021482a8408ba012d04c0836e4119e040f05f9810840a2209d30753801c4127e093d00c680614179e004907ed81374121200090005811dc0a8608c30311c2b6c0b45049580598206c130a08c900628191c1196010507fa824fc127a002107e8812520a3b00b3049f8206c130a08c900628191c1196094307ef8213c12f2086504e18367c127a0e4d046281924116e0ff503f981fc41f8a0d3b03e781f3407f203f5069b8188c092b0ff504c282324018a06470465802cc10360d9f04a183f7c109e097904328270c0f9a07cf03f981fc41f8a0d3b008281924116e103706dc8233c127e093d072682314020e094107d983f540c3e016f04608283c15dd040f83238103c1195) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x107d046680b0400a2003d018780c2c060a00c500388229c10720bf304a08250c004a08c501cb83ca4083a03dd04fb80fec019703fd005a802dc09ae00cb028f82ce40eee077103bc8233c118e0e29011d82b72072f08ff07fa81fcc0f9e08a7041c82fcc1282093d04bb8219407ea0a0906f680de4116e079300be401d6018a07cd03e781fcc0fe2) (ReplayFast.packedGroup 0 0x72f07cd03e781fcc0fe20fc5069d823fc1d4e00070024812cc14aa))))
def a4 : List (Nat × Nat) := [(58,0x3c41980a90438130062018), (89,0xcc0548130082031), (98,0x3c41d20cc054821c098031), (101,0x5802680f106c035c1980c606082e016c0b405802b41520a7050025810e07903a01580a004c02000e006e035012006402e014), (131,0x7883801980bc05802b414808c04081e409802c), (361,0x5c02dc16a0ad054822010e028), (374,0x6602a410e07902600e4062019), (437,0x4001fa0fa076035417807c), (459,0x17908c03c41980c105a02b415208703c81a00b004c02000e006e0350188080032008), (470,0x4001fe0f107303901aa0cc05e02b40f804c), (519,0xff07883841b00cc05001800ac04c), (575,0x17803f81f40f20760340160070035), (576,0xb605a01d80e803e01e00e006e035013009002c014), (622,0x7c032010007f03c81a00b00570280124070007), (785,0x7a03cc1b00d506202cc128054), (953,0x3741b40ba04f025412408a), (1156,0x37c1ba0ba04f025412408a)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa2704668233c0876043d05fb83744096a088d046580d441b71009b806581f340f9e07f303f883f141a7608ff0753801d4018a0397043c8001c13a600b3044f83fd41fbe084f04a1824fc127a02e702598127c096e04b5002482234119604c100d581444046e0a7f01598026c119a065d081c81abc12f602b10432836e40cee08ce804dc232c10f204c1049f824f41fea004900d580acc14fe0253005f80294065a00b3044f801c41fbe084f03f981f3c114e083905f982504126a094303f883f141a7607cd0160831ec05f2106701588411405aa08cf035281a9c207208c5062083b840cde0679032c8197c0cae0bc903078219411820aa103198087c04a203270195808d4044e04d7008f804540e2a052306c883e84062e09cb004d82c640192041f01d6c0f74016d02b3853f802cc113e007107ef8213c1282093504a180acc0d4e1039046680d9406a20c270467818540c26060f033c82304118a0f6700d1408de00ea093f00598227c05ce04b703e681f3c0fe607f107e2834ec11fe0ea7006280e5c10f20007049e83fd40966004901298127c111a04b5046581304019609d307ef8213c1286093b04638147420aa08cf034f829f4116e023701b2823340cba0c35026a819bc18aa03dd01ed83544075a0f56811bc01d405ce00c501cb821e40166089f024f82234096a08cb0259813040a3a04b70065824fc0f9a07cf03f981fc41f8a0d3b047f83a9c000e093d07fa8012404a608c7082a8233c1dc208c1034f8287c00e20fdf04278229c10720bf304a08250c15ba0bb9011b823140d62065901ed8107c087e09f304fb813540b6a08cd017083f620d6300c500598227c05ce04b70065801d4072e0879024f82234096a08cb025981304127e07cd03e781fcc0fe20fc5069d823fc1d4e0007049e83fd40092025304638147420aa08cf077082304177208c5082c8250415ba0237012481a7c14fa08b707ef8213c114e0839035881b7c119a04d5058381cb61742072c836fc02cc113e02e7025b8032c00ea00c501cb821e4093e088d025a8232c096604c1049f81f340f9e07f303f883f141a7608ff07538001c127a0ff500248094c118e051d082a8233c1dc208c105dc8231420b208a7041c8250c0d3e0a7d045b8250415ba0237035881ab40cd20aa1036f826d41f920865033c8417c04e6023501248267c143e00bf005283f7c109e0bf30452820dc20fe105702c680f7420a2041e8358c0314118a1059003a81f340f9e07f303f883f141a7608ff0753801c41fea0fdf04278229c1072065d032b823341542107f02c681b7c0b55069f80598227c096e00cb003a80314072e0879024f82234096a08cb025981304127e07cd03e781fcc0fe20fc5069d823fc1d4e0007049e83fd40092025304638147420aa08cf003883f7c109e094104a18229c107206a50353819640cba06570337819d4119a0aa1046080b0406ca104905dc80be415ba08c3046280b84046e058d02d5c16e40acb09f502de414760166089f025a812cc0a390511849f802cc113e04b7049e83fd4096600490129821e4093e088d025a8232c098207f305128296414a6050d01cc814440a3b02b101598417a0a2308c704658130400e20ff507ef8213c12820943049f824f4114e0839082a81a940d4e08cf032c819740cae066f033a82334154208c1016080d9420920bb9017c8092415ba08c3046280b84043e023702c68169409ff0acf03a640b9e019607cd03e781fcc0fe20fc5069d823fc1d4e0075006280e5c10f2000704e9802cc113e007107fa83f7c109e08a7041c82fcc1286093f049e824ec1ff60fe507948107410ca03dd01ed827cc13e203fb01fe8223401ca02e7027f8289414aa0a59052983d8c0092039901298354402a60159028881a940ee204c08288c230c118e007107fa83f7c109e0941049f8229c1072065d032b823341542036502ce81416184602488260c02cc113e0ff503f981fc41f8a0d3b03e781f340ed2075f03bc82334098208ce827fc21e4111a00e503f981f3c114e083905f98250c083a0da707ef8213c0166089f07f2821941e520ff5083e823340582051107db813fc0a0a077907da8233a09ff087907ef8213c0166089f083e823340582088d007280f741ff6007107fa81fcc0f9e08a7041c82fcc1286093f049e8147c09ae04d3021b802d417020a27012c80f4c20f60a7f07e5813fa0a23087907ef8213c0166089f083e823340582088d007281fcc0f9e08a7041c82fcc1e5203dd04a1810741ff6007107fa824fc127a093b03f883f141a760771028f8148409ae04d3021b83dfc016a0b810513802fc04b203d307e5839e409ff039504678231420a604ed82c582d0a05cf00b3044f83fec00e20ff507ef8213c12820943049f8229c107208cb03b881c0c0e0a0f0705668231c15420657035281ab4144a0a770334841f4118208cf0466808cc05ce0355072b81256069a024a8065c1f340f9e07f303f883f141a7608ff0753801d4018a0397043c8001c0166089f003883fd41fbe084f0453820e417e60943018080c14019608cb025a81dc40e06049507948107407ba03fb0446803941fb60a55083e8147c119a04d70270c0b340169049584a1824fc127a007d003d8012414aa079f028f80f5e09ae00b481cbc02cc113e0fdf042781fcc0f9e08a7041c82fcc128603d702548106c17ee097705a64032e00ea02ed0180803140f9a07cf03f981fc41f8a0d3b047f83a9c0166089f07fa83f7c109e08a7041c82fcc1286093f049e8001c009204b3006580f5c0f12041a8065c3f7c109e00b3044f801d4127e03010176824f41fea07cd03e781fcc0fe20fc5069d823fc1d4e00070024812cc14aa107d046680b0400a2003d018780c14018a00710453820e417e6094104a181254111a002501cb8231400fe104d058680f7413ee00ca824ac02cc113e0fdf042781fcc0f9e08a7041c82fcc128603fb020e825dc00f60bf904328135c1ba5039787ef8213c0166089f003a824fc060202ed049e83fd4072d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xacd046680b3405aa0a25053b8422c1d2e051f04608233c111a04d7011982e041f3e024a816ac1a940d4e0657033982a82022b089f03bc80454119604b5011b8233406aa08cf0845819dc05630a250353408de0cba0c9305f740456113e077901b280d64119a08cf026a830f20193089f03f981f3c114e083905f9829fc0eee0a59081c831040d4a) (ReplayFast.packedGroup 0 0x5cf0bf304a0824fc127a08cb025a81dc4084607030382808dc07b6))))
def a5 : List (Nat × Nat) := [(77,0x3c41980a90438130062028), (100,0x17807883a01c20cc05802bc15a0a905302380e006802c0130080019), (101,0x5e41e20cc054821c098031), (138,0x7883a01980b005782b41520810380184098040), (283,0x4001fa0f907883a01820b805802b40e0040), (344,0x4001e20ee07402c0142070), (345,0x5382000f107403841980a904081e4098031), (362,0x8003c81e20e807203401840b005782b4144070), (371,0x7883a01c00d806603081820b405802bc15a0a9053028812408a04202000f0070030816009804001c00d40620290120064028005), (459,0x3a01980b5054821c098031), (470,0x2680b405682a414a07401c00d4064014), (491,0x2680c105e82d015a07401c00d4048014), (586,0xbf838010006102f01600a0020), (608,0x8083e01e20cc05482600f204c01b80d4062019), (624,0x13407a82d00fa03c01c00d4048014), (630,0xff06b83541a60c105f827012408a), (639,0x8003fc1ec0f5079837817c07e), (642,0x16007003741aa08003081600a0020), (654,0x2000f107003301720a90388130062019), (690,0x7b03781b00d7069025c10e056), (725,0x3d81bc0d806b834810e056), (918,0x8003f41f40ec05e01f00c205d)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7cd03f883f141a760ea7049d83f7c109e098304a1802cc113e04b5021080f741b820879040d8001c1aa200cb04668054c1186015901298190c0c760071049f8231c0492024b010f808cc118202e7028f81bcc0b52058d055080bb608520685023040b9e144a0a5306f280ade073205a68065c01ec007a08cb0325822dc0f9a07cf03f981fc41f8a0d3b047f83a9c02a608c300ac802cc113e0fdf04278229c10720bf3003a823241306097b043280fd41b820879040d8001c096a0ab500388250c17de0765058881b0414a605250801830bc1bb608c4801ec01d41192007b055a802cc113e0ff500658233c06ae003d0212812cc093e081b017783efc1119003d80598227c1fbe084f001e8233409aa007504648032c119e0357003d82ad40fe607cf0453820e417e6098304bd8219407ea0dc1043c8282411fe007107fa825041286093f021082c4407b608c7015b8206c05de02ed012980c041f9a024b065282304047608c502aa80de4075e088d016d836e405fe06ef031d82fbc058a05bd051283794118502b780598227c1fbe084f001e8233409aa094305888231c00ea08c900658233c06ae007b055a81fcc0f9e08a7041c82fcc1306097b043280fd41b8208790504823fc1fea0941049f829540a4e0bef02758223401ce02db017a80c3c0621003d80658233c00ea08c9003d82ad40166089f07ef8213c0fe607cf0453820e417e6098304bd8219407ea0dc1043c828240f9a07f107e2834ec11fe0ea7003883fd412820943049f80b04056e04eb04468039c05b6047f018080c14061e02e70177812cc0842003d05888231c06230fcd065282304118a055501c040bbe12f6086504c1802cc113e106d040d400f612860fdf0427801c40166089f03e681f3c0fe607f107e2834ec11fe0ea7003a823241306097b043280fd4114e083905f98370410f202c1015b813ac111a00e707fa8032c119e007b055a80b6c08fe0305017380c041412093f049e80f6c082a02ef0003841b400a20e79052a800f4118a051f01bc837b40df20b748177c01ec082a0fdf042780f741286007100598227c0f9a07cf03f981fc41f8a0d3b047f83a9c00ea08c904c1825ec10ca03f50453820e417e60dc1043c80b04056e04eb04468039c1fea00cb046782ad405b6047f018280b9c0622034f07d080d5c14120941040d829540a3e03c9037c800640efe00b5017780a64052a04610460810b41e5902ef81a180c74056902e783f981f3c114e083905f98370410f204d702848141c084203dd005a8001c003203c9040d40ade00ea08c9003d82ad40166089f07ef8213c0fe607cf0453820e417e6098304bd8219407ea0dc1043c828241fea09430232803141036106d018080ada019700750464801ec156a00b3044f83f7c109e07f303e78229c10720bf304c1825ec10ca03f506e0821e414120ff504a1813cc08ca00c5040d841b4060200cb046680ade1ed60237825a81be40842042b02924032e0166089f003a8232412f6086504c18250c0fe607cf0453820e417e60fdf042780fd409e60a090232803141036106d015b811740d16007b055a8250409aa0757029181494143a0a59020a8231c087e036d06cd80ad2018b0a5502598149c08560420803dc02cc113e0fdf042781fcc0f9e08a7041c82fcc00ea08c904c1825ec10ca03f506e0821e40f9a07f107e2834ec11fe0ea7003883fd41286093f049e83fec083e04b3024f812dc096a03dd040d822341196000707ed80c0400f600c5016080d8c05e602f905c08419c04f202df026b8233c116e08c5027981534167605228062c01ec13a607cd03e781fcc0fe20fc5069d823fc1d4e093b07ef8213c00ea08c904c18250c12f6086501fa8229c10720bf3020f80f74127a00b3044f8370410f20ffb02598206c000e0ff5025b8127c111a0fdb06a880c04096a08cb00388233409aa00c5052c8148c09e608cf01ab836e420ce02790162822dc11860a7b0064c14d40ad900c580598227c1fbe084f0466813540f9a07cf03f981fc41f8a0d3b07fa801d411920ffb02598206c114e083905f98260c12f6086501fa8370410f204b7024f822341fb603010129812d411960943020f80f6c14120941049f8231c06da0add012482e8420e60279004d8233c09e60bd3083a81172013708b70463802cc113e0ffb025a8232c00e20ff503f981f3c114e083905f982504127e0c0907e682314178e08c0803dc1f340f9e07f303f883f141a760ff500598227c00ea08c907fd812cc10360fdf04278229c10720bf304c1825ec10ca03f506e0821e4096e049f044683f6c06020253025a8232c1286041f050482504127e0da102878146c08ca042d0513801ec119a076d03ab8231c15ba02490467841cc1f9a02790460829cc116d007b80598227c00ea08c907fd812d411960da104e981f340f9e07f303f883f141a7608ff0753824ec1fbe084f04c18250c12f6086501fa8229c10720bf3020f80f74127a0dc1043c812cc1036000707fa812dc093e088d07ed8354406020253003880b0418f602f90833809e405be08cf045b823140ec2054d06188231c20920f48803ac1f340f9e07f303f883f141a7608ff0753802cc113e0ff507ef8213c128600c5003a80e5c10f2000700658026c13060977003f8219407ea0a0900648231c05ce007b03b481dc4209e08cc803dc250c1fbe084f00598260c12ee086504638045400fe007d043c8227c1fea07f303e7801ec209e02f3046680b240cba04d5039881ca40d4a0c55054382894082e0e98803dc250c1fbe084f00598260c12ee086504638045400f6007f003e821e4113e007107fa81fcc0f9e08a7041c82fcc127e093d025a81e8c08460237002480f6c119a00bf012980b0420920bf9017f8230c09ae02ef028f81c34144a06b5016a40b9e12860fdf0427802cc018a009b04c1825dc10ca0ff5003a8032c00fe03f5050480324118e0115003d801f40f9a07cf03f981fc41f8a0d3b047f83a9c072e087900038274c113e00710453820e405cd) (ReplayFast.packedGroup 2 0x32e1d4e00b3044f83f7c109e08a7041c82fcc00ea08c904c1825ec10ca03f506e0821e410360007003d800f41196064b045b812d4156a094301738400c019608c48173c1dd414b2051e8065c01d41192097b043280fd411fe07f303e78229c10720bf3050483fd400f60ab504a0824f4007a08cb0325822dc030a017d02ae80de413a6))
def a6 : List (Nat × Nat) := [(30,0x1980a904381e4098031), (58,0x1e20cc054821c098031), (61,0x1d00cc054821c098031), (77,0x2c00e8070033015207f0388130090031), (98,0x30417c0b005682ac1520a604c8220080028), (100,0x7403601aa0d00648220090045), (101,0x15a02320cc05e02a4130092045021c10007f02600c4014006), (283,0xf9074830417c0b005682ac1520a604401e4080028), (347,0x6e03601aa0d206202d013809804902100a8014), (371,0x3e41c20c105e02e0160040), (374,0x75833c1600af056829811c02e), (375,0x8c033015209803c81c4098031)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x35f0501801c4127e04d502648233405320a27003a80924042a021f015a8230c0a42053f0379816a40b1a0aa1021481a1408bd02b580598227c1fbe084f026a8233409a608b704bd8219407f2083903f9800f4169e03d9050183fd4128607cf0224830bc08ae0443080080a341ca90299850782894149e0bc5061283c5c0c2e068502da81b441541009b840d8074c06be00b3044f83fd41282093f046580bbc04a60301014c829640492106f0446836e404fa0279004d40a66119602ef01808094c103601d301af825ec10ca0fdf0427820e40fe6003d05a78280c01660ff503e78229c17e6094104a1824fc0532007507e6809241182106f076982234116e027906dc40a66119602ef01808094c0356081b00e980d7c12f6086507ef8213c107207f3001e82d3c140607cf03e681fc41f8a0d3b069b802cc00e20ff5045382fcc1282093504a1824fc144e0a0f046080a54046600cb05ce8068c20de016500ba822340ade0ab506dc4074e12f6086504c183f7c109e083903f9800f4169e0a0303e781f340fe20fc5069d834dc0166089f00388229c17e60941049a8250c118e0a59014c82314056a08cf003a8074c144e0ff3040d8283c1196106d0460806ac1d9902b5814c823140166089f04638296412f6086507fa83f7c109e0943027981d8418260c4307aa8148c0a4208cb043c8223409aa04b3025b80b7c119a02ef016083dba053300b3044f8231c14b2097b0432801c41fea0fdf04278250c053208cf027981d840c1e0c1306218148c0a4206310465821e409aa04b3025b829ec119a02ef045b80b0406c60301013c80bca053300b3044f8231c14b2097b04328260c1fbe084f041c81fcc007a0b4f01ec8280c00e20ff503e78229c17e60943003a8289c1fe60a0f04658230406ae01d3040d8032c05de0301014c8127c1cc6088d0223836e40896027d020f40a661196035704bd82194130600b3044f83fd41fbe084f04a18229c0fe607cf041c83fec1cea0ab507ac4074e12f6086500598227c118e0a5903f981f3c114e083905f983f7c109e003d05a78280c1286007505138283c11820295003883fcc1196035704c180f64128204b307a183fec08420e1d07af8393c07e6044b046681a8c099a088d0221821e4051a0c290722401d60166089f052c825ec10ca098307ef8213c107207f3001e82d3c07b207cf03e681fc41f8a0d3b069b83fd4114e0bf304a08250c14f60a75045b8230400ea00cb025983fec08420bcd029381484156a03f30466813340ef60775060b8223410f201b7846580c2c1c8900cb845b81f3c0f9a07f303f883f141a76003d069b8059412f6086504c183f7c109e083905a780f640166089f07fa8229c17e60941049a8250c127a081b006583fec08420ab501fc80fcc182e0d6f0010822320197081b00598227c1fea07f303f883f141a7607cf03e68127c096e04b50254822341196087907ed80d5c05b60279003dc0c0405e90075853d822dc12f6086500598227c1fea00750259812dc096a081b046580d5c04f21064803ac29d411820295053d822dc14fe097b04328260c1fbe084f041c81fcc007a0b4f01ec8280c0f9e07cd03f883f141a760d3700598227c1fea08a705f98250412860ffb021082c8c156a044904668305c08860353015c80a340569003d80598227c00e20ff507ef8213c0fe607cf0453820e417e60941049a8250c127a07f107e2834ec0f9a08ff04e983a9c00ea08c904c1825ec10ca03f505048370410f2003d0465812d4084200cb052a806dc09a6042b021b81194144e04f30285830bc119e007b046383cb411820f6501d281824079603d306168001c0bee0394803dc01d41192097b043280fd412860a0907ef8213c130607f303e78229c10720bf300598227c007a08cb025a81084036e042b02308119409e608cf014c8032c14aa0bef046680d4c09d6088d0269830bc1f4204370513801ec0c76064b055a8370410f207cd03f883f141a7608ff07538274c00e20ff504a08074c118a03a501e580de407a6000702aa80e540b120df102c5837cc0c560ac90149c2b2c171101d38467822dc1282093f049e80b94045a0ec301a580d3402fa0f4b0125406de128600b3044f800f4119604b507ef8213c01960a5505f78233400f6064b045b8190c0c760075046482ad412f60865050480fd40f9a07cf03f981fc41f8a0d3b047f83a9c13a60ff50453820e417e60941049f824f4114a083701738149c1672051f046383e8409d608cf01b982234062208c5017283e541812022d046080d3404be0267076180d041d6a017d00bd83e0c05320293018980c540ab2015704618118406f20b5d021483694154201d302c8806da062300b3044f8032c14aa0943001e8232c096a0b39046780b9c118e007b0325822dc00ea08c9055a825ec10ca0a0901fa823fc1fea07f303e78229c10720bf304a0824d4127a03a501bc815540aba08c100be80a5405ff023306284032e00f6003d04658192c116e007504648260c12f6086501fa81fcc0f9e08a7041c82fcc128600b3044f812d408420643031d82ad41fbe084f06e0821e4141207cd03f883f141a7608ff07538206c000e00cb044683afc09d608c70232810a408560aa1029281b4c06e60c7d080180ebc118900cb83e681f3c0fe607f107e2834ec11fe0ea700598227c1fbe084f0453820e417e6007504648260c12f6086501fa8370410f2081b00038250c007a08cb025a8108407ba007b0325822dc141209d3003883fd4127a093b007283f6c017e0d5100a980564118602ff00658233c09e6075b02924032e128600b3044f800f4119604b503e781fcc1fbe084f00388274c00ea08c904bd8219407ea0a090453820e417e6098306e0821e4084203dd03e681fc41f8a0d3b047f83a9c10360007007283fd41fb600bf003d8192c116e093b049e8354402a60159046180bfc05ce08c701af8032a05ff04d70269810ac016a0399023281b140b460c2f05418167a019707cd03e781fcc0fe20fc5069d823fc0195) (ReplayFast.packedGroup 2 0x2b5846280ad4088e0427022480a640a4d02b587fa825040f9e07cd03f981fc41f8a0d3b001e834dc0166089f004d812d41ff60ab50325822dc030a0f1d0462824d412f6086504c183f7c109e083905a780f64114e0bf304a18108407f2093d040d80fcc111a002106b1805bc02f60253006582304141e0643055b8191c03a6))
def a7 : List (Nat × Nat) := [(30,0xcc054821c098031), (58,0x7083441980a903f81c4098031), (61,0x8c83e010007903b01a00b0038), (77,0x7c033015209803f81c4098031), (101,0xcc06402a413007f038813c098031), (219,0x2920f806602000fe07d034013006e035), (233,0x1980a90388180098031), (329,0x3e81de0eb06f03701b60d2), (332,0x1f20e607203601ae0cf06303081820ba05b02bc1440a104c024811408602b013806e019), (346,0x2320f907303901b00cf06603181840c105c02d81600af05682a414e0a4051026012408c04502180fe07102b013809804001b80c4058019), (383,0x14906701fc0dc061028013c08c00e)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7cd02668135409ae087904668039c0966049f025b812d41036088d046583f6c0582032d018080c9c055a0c7a8073c02cc113e0fdf042781354119a04cd043c8026c12f60865003a8233c09e601d304c1820e40fe6003d05a780f6400e20ff503e78229c17e6094104a1824fc1ff60421055a80fcc111a016d040d829541826052105f48232c0ec20f23007380bbe18fe024880b6c25ec10ca098307ef8213c107207f3001e82d3c07b207cf045382fcc1286042101f982234013600b3044f801d4119e04f300e981f340fe20fc5069d834dc1fea0941049f8008401ca02990290805b40ec20b36814cc2504127e093d052a82964051b0c4b00254026e03a6097b04328260c1fbe084f041c81fcc007a0b4f01ec81f3c0f9a07f107e2834ec1a6e00b3044f801c41fea08a705f982504126a0943049f824f401360a55040d80a34099a04c9028a821e41ff60421055a82adc07f203f304468008401ca004b06b1806140602107103258190c116e0f1d060b805bc118a0299046040a3603a602ef010f808540166089f004d8295410360a5904bd821941fbe084f041c81fcc007a0b4f01ec8280c128607cf0223810fc084e028d05e280c4c062e069d028d82fb415460ffa818bc3f7c109e083903f9800f4169e03d905018250c087e04470461802cc113e097b0432801d4119e04f304c1801c40f9e08a705f9814940a3a0bed055182ab41556041f02d48113415120a8f03a540c4e1fbe084f041c81fcc007a0b4f01ec8280c1286043f0177802cc113e009b052a8206c149e0a25050a825ec10ca00750467813cc0f9e07cd03f883f141a760d37003883fd4114e0bf304a0824d4127a093b03ab81c9c064a031f019181c740a4a0d41024f832fc111a0c25065e800841a8a0d4b06578353c19620cbb0659832e41a9902ef80598227c01360a59052a825ec10ca00750467813cc03a60fdf0427820e40fe6003d05a780f6414060ff504a08250c127e07cf0466813540eae0ba1022381494084e049f025b812d409520bc504468232c10f2070f017781cbc04a6030101648092c05f2061d0188c0b840e99009b80598227c12f60865003a8233c09e60fdf04278250c013608cd015cc135404fb075702914026e0166089f004d8206c128600750467825ec10ca04f306098232c05de030100e9841bc111a016d0254821e40f9e07cd03f981fc41f8a0d3b001e834dc0042098307ef8213c10720b4f01ec8280c00e20ff5045382fcc126a093d010a8230c209e027d013c8107c116e03f90769814cc1ac608c10143c05d41861016d84a1801d4119e00b3044f825ec10ca04f306098074c1fbe084f059c841c4019704cd043c4026e128600750467802cc113e097b0432813cc182601d304c183f7c109e083903f9800f4169e03d9050181f3c114e0bf3025983fec0842108b06ea82334042a08c3074480e142031007580e9825ec10ca098307ef8213c107207f3001e82d3c07b20a0300598227c1fea07cf045382fcc12820943049e80d7c01360a55025983fec08420ab501f9822341d6200cb0266813541196087904668391406160075010a8230c0ad60e8907be401d612f6086504c183f7c109e083903f9800f4169e03d903e78229c17e6094300598227c013604b3021080fcc111a0a03052a83ac409aa08cd07fd82ad4019604cd043c8074c06be08cb072280c3c1fea0941049f80924173a007507dd4032e0166089f004d812cc1ff60ab5052a8074c06be097b043283f7c109e083903f9800f4169e0a0303e781f340fe20fc5069d834dc1fea08a705f9825041286093f05f78192c119a08b7015c8032c17d608c3010a805b4065e0331060b8092411820265850783cb202db094300598227c013604b3052a83f7c109e0bef0466820e40fe6003d05a781f3c114e0bf3015c8032c17d608c300388380410f202cb00e98085412f6086504c180f64084203f3044681f340fe20fc5069d834dc0796003101e480dfc070e0ffb0325822dc14060eb1026b80fe4156a035f07fa82504126a093f049e82294106e0df9018880c9c0eea028701248099404be0d6900df83c7402da08c501cf80c4a062b0449029340c4e09ae04c90194839bc146e031302ca806d616ba01b48188c295417de0b9306e18112409ae0e0d022140ae60166089f004d812cc1ff6064b045b8250c14aa0fdf042782fbc119a0ab500e980d7c12f60865041c81fcc007a0b4f050181f3c0f9a07f107e2834ec1a6e0ff5045382fcc1282093f049e8061404a6017b060b815ac118208c30507808541e5a02488065c1f3c0f9a07f303f883f141a76003d069b825ec10ca098307ef8213c10720b4f01ec8229c17e6094300598227c013604b3021080fcc111a002107fd8192c116e0a5505f7823340c860647055a8074c06be0a03003883fd41282093f049e8032c1b8a0b9306e182e3c10f204f1022a8112409a60a3700728289c08860051003a81624051a03870006819941caa03d3046182b14076a056b02c58185c02f60b89012f80ad6043e02488065c1f3c0f9a07f303f883f141a76003d069b825ec10ca098307ef8213c10720b4f01ec8229c17e6094300598227c013604b3021080fcc111a002107fd8192c116e0a5505f78233407f20ab500e980d7c00e20ff504a0824d4127e093d03ba81bcc0dd600cb007280144070e000d000180f4c1186056b00bd8097c1ade0c0901258092402de08c5011d8087c073e05bd05f28162c1c8d00cb8259821e407060c76804dc25ec10ca098307ef8213c107207f3001e82d3c07b207cf03e681fc41f8a0d3b069b802cc113e0ff5045382fcc1286093f049e8206c013604b507fd8108407e6088d00108032c009a004b0072821e41b8a038f037983bb2019707cf03e681fcc0fe20fc5069d800f41a6e081b04bd8219413060fdf0427820e4169e03d9045382fcc128600b3044f8026c096a042101f98223400420ffb03258032c118208b701fc8190c156e0ab50501801c41fea0941049a824f4030a0d63078e805bc0569) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7cd03f981fc41f8a0d3b001e834dc1fea094300108039410f204a9059c814940532075b007b8232a01cb07cf03e681fcc0fe20fc5069d800f41a6e002100738026c0166089f04bd8219400ea08cf02798074c1fea094104a1824fc02da00e5025980a641fb60523012981d84049100e7804d802cc113e0ff507ef8213c0fe607f107e2834ec0f9e) (ReplayFast.packedGroup 0 0x3960f9e))))
def a8 : List (Nat × Nat) := [(58,0x1980a903f81c4098031), (77,0x3301520800388174098031), (101,0x1980c105e82b4098034), (114,0x3fc1980c105f02f015208003881840b804c02000dc062019), (115,0x33017a0a904001c4098031), (218,0x3480e406a03301900b40560298108044012), (306,0x38419e0b00578264118088), (318,0x7f83f41820be05e02c0140040), (323,0x7403601920c4027812008e007), (326,0x70026010006102e01600a0038010006402c008), (346,0x160070037410007d03081600a0020), (348,0x7f83f41820be05802b4140040), (375,0x7c038010007903a01a00c205c02c0140070020), (392,0x10007f83e81bc0be03f01e40ee037), (394,0xc105e02e01600af055829c140040)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8a703e781fcc1072003d04248041c050208b706e382304021e094304c1825dc130208c90432825f4109e089f00388233c111a02db003f82504127e0333018783ebc1f9a06a50353829640cbe01348083c2304007a084900878250c1306097704c08232410ca097d04278227c00e208cf044680b6c00fe0941049f8229c0fe607cf041c830fc0666034f018080c2c061a030f07d783f340d4a06a707a7829640cbe0107045b8371c026b0a2705048116c169e052306008133409ae08c307918130c064e05e1010a8398a020f003d042482604113e08cf046083f3414b2093f04a08260c11920faf016d825f4109e09770432824d4128607f303f883f141a7607cf03e68041c0466023d072d82314184e013702e48407c1035010787618068c026a01650291834dc08660a090059c3bfc08c9007f801e82124130608c9053f829f414ee08c7045b82304050201fb07e6801d6061e0c3e8038c1d7c09e6067707e481a9c144a0a190026c320c0a45003d849a8250c127a07f303f883f141a7608a703e781f3410720bf307ef8213c1fea007100598227c007a0b4f069b8280c07b200750464801340966049f025b812d40952081b04468232c10f2002107ed80c04020208cd01608041c20ce0c7b017c8233c00fe0d9f016f8107c1dc208c507c2823041ac6061f05854041e12860fdf0427802cc113e083903f9800f4169e0a0301ec801d411920101046681f340f9e07f107e2834ec1fea004d02598206c09520879025b8127c111a0fdb00d5812d4119604c1003882504127a007d01a880d94119e08c7061382f241eb602b3030a83da411810101826a8327200fb084f052c81454020d004d803a823241fbe084f041c81fcc007a0b4f01ec81f3c0f9a07f107e2834ec1a6e00b3044f8229c17e60943003e8219412ee0f290210818e40c8e0f8504658101c009a04d50466806dc0202035101b28233c118e04ef052c82e8a036f003d041c83f7c109e07f305a780f640f9e08a705f98250c00fa086504bb8108400ea08c900598227c1e52063903e681fc41f8a0d3b069b83e14080e0f2700388206c1b9e0a550462817cc0795010180598227c1fbe084f002681354119a04cd043c800f4107207f305a780f640f9e08a705f98250c00fa086504bb8108400ea08c90794818e40f9a07f107e2834ec1a6e0f8502038191c11960f27045b8413400e20ff504a0824fc127a0101063d80c0406160fb1078e82444118a004b00288295402db03a701c380f4a009b003d041c83f7c109e07f305a780f640f9e08a705f98250c00fa086504bb8108400ea08c900598227c1e52063903e681fc41f8a0d3b069b83e14080e0647046583c9c116e064108268280c00e20ff504a0824fc088e043f0563819740d2e0aa10466814940a3e04e902778122c09120a55052c82f14119e081b046380d44009a0101082781374061e08c50125818640137059302dc4013600ea08c907ef8213c107207f3001e82d3c07b20a0304a1810fc0cba08cd03e78229c17e600b3044f801f410ca097707948191c11960421031c81f340fe20fc5069d834dc1f0a0407034b8149409de08cf01a88147c14b208c7052a8206c090e0ff504a0824fc127a087905ff811e41186038f07748094c04be004d048883ec200fb07f303e78229c10720bf3003a823241fbe084f001e82d3c07b2104d0501802cc113e007107fa8250c0136016d021f806dc14aa081b014c819240c8e069702928370c20ca007d021040a660166089f04a181fcc0f9e08a7041c82fcc1fbe084f001e82d3c140603d9003a8232402da01b7052a8206c00e2009b082682fdc1b86075f03b8841ac119d01b7821f8147c1d6206970211405b612860fdf0038802cc109e083903f9800f4169e0a0301ec801d4013607cf045382fcc1192104d03e681fc41f8a0d3b069b8227c1fea094102668135410f208cd00b6813ac09e6050904468233c05320a7f05138283c08aa045b04608108c15e601b707ea40a660166089f00b6813cc119e04eb0446814241fbe084f026a82334099a087904a1801c4107207f3001e82d3c140603d9003a8026c0f9e08a705f982324209a07cd03f883f141a760d3707fa82504127e093d046380a640c8e0bf707ee829f414ee061f045b823040627017d011980ab604be024a814cc232c0532030f0722405b60fe607cf0453820e417e60075046483f7c109e003d05a780f64209a09430038802cc1406009b01568227c0a42016d052c8231a055b00b3044f83f7c109e04d504668133410f200750464820e40fe6003d05a780f641fea07cf045382fcc1286075f03bb81dc40a3208cf046580a64061e0e45056f8372c11190299803a823241fbe084f041c81fcc007a0b4f050183fd40f9e08a705f98250c1f960fcd07dd4074e141e08c080b6c02cc113e0fdf04278133410f209430038820e40fe6003d05a78280c07b20075004d823241fea094103f883f141a7608a703e781f340a420a25052a829641036016d032383ff417ee0ff9035281a9c00fa03f301fb823140cae0659033b819ec111a0aa10467823041fb606d101198094c15ba070480b6c206c0166089f07ef8213c09aa08cd0266821e40fe607cf0453820e417e600750464800f4169e03d9082681f340fe20fc5069d834dc1fea0943049f824f411960101082780c040616004b07ed82444111a0fb3008ac0fcc17ed009b84648227c109e0779004d81354119a00e7029082964118e011501b28191c119500e7844f81de40fe607cf027981424119e035504638039614fe0f5e804dc227c0ef2084f021f814940a3e065d027982964119a08cf01aa8231a00eb00b3044f83f7c109e094304bd8219403a600750467813cc0136036d01b380dcc119608cd025a8031609aa0524804dc250c0fe607cf0453820e417e600b3044f83f7c109e003d05a780f641306097b04328372c111a00750467813cc140600e702238026c10360a55025983ac40189009b80738026c0166089f04bd8219400ea08cf02798039403a5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb4f06e3827ec116e081b014084182020f003d04248043c1286098304bb826041192086504be8213c113e007104678223405b6007f008082504126a093f049e8229c0fe607cf041c82304020e0281045b8371c026a02f9016080afc10f208c30255836fc10360b5f05048289c14b2051b046383f3417720f4f01198098c118a01a302e083d4a026b) (ReplayFast.packedGroup 1 0x20f07f303f883f141a7608a703e781f34107201070507819ec0d4e050f028d83c04144e))))
def a9 : List (Nat × Nat) := [(30,0x6602a4098031), (38,0x8003b81da0c105f02c015e0ad050023808002e), (56,0x1fe0f107403041600af05681c008002e), (58,0xb083e00fa07903b01a00b0038), (62,0x7883301820b9058029014208c04081e409802c), (63,0x1f00d106601fc0fa07903b0130070031), (77,0x7b03cc1bc0db06c035c12c056), (89,0x1a00be05802bc1540a0047023010e02e), (98,0x8003f41820be05c02c015a040), (114,0x8003c41c20d806082e01600a004902280c0040), (115,0x7883601980bf05e82e01600af04081f4098040), (128,0x7e83c41820b0056829011802c), (131,0x7c03c41d00d006603041720b605802bc14808c04001fc0fa079038016009803801b80c405c029), (138,0x3a01840b805b82c015e0a9052028812408a), (154,0x5e41f80f807403381980b905b023010007d03c8160098031), (182,0xd806b82e016e0a004c822010a015), (233,0xcc057823c09c04c), (342,0xa4838010006102f01600a0020), (393,0xe006402000fe06803081600a004f0248118040008)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3d04248260c1192097704328250c0d4e067b0460820e4114e097d042781a940cb202d5032f82604113e007104678232c02020941049f81fcc0f9e0397036881c2c0d7206b504618108c084b0ee704634108e14b20383026b81324064e0215074e40e0e088e01f782288148a03d7003d042482604113e097d0427825dc10ca098304648250c0fe607cf0105807f403ee01eb04638309c118608c5052c829fc0c12062f0710837cc0a45035f801e821241302089f04658128c111a04ad043c812e4103604bd0263825dc10ca098304648250c114e07f303e7820e41b8e0a7d032281a9c0cf60673046080d7c0bd6038304628079c03d60f670463815bc0abe0a59071340e0e119605eb041c8229c1286003d0424825f4109e098304648191412ee086504c08227c098e0a7d03528196405aa007103e781fcc1b8e04b9040d81b440e1606b50461807cc03ee08c70613815bc1e4a061102a683af4169d035f801e82124130608c904bb821941196064504a1829f40d4e067b0460820e4114e097d042781a940cb202d504c08227c00e208cf03e781fcc1b8e081b049a824f40fe20fc5069d81f341fb601d901af80e0c0aea056f00b080e5c0da2070b035a8230c0a820f4704e983a9c082f0065020ac0084073f016506b140e5e118a0edd017283d9c1c790383840d824fc127a05df02e78231c177208c481afc07641036003d042481fcc0fe20fc5069d81f3c0f9a038302a680d7c071f02e5046240e0e1a6e0065019140d7e0a9a0553046283b741c790323849a824f41a6e002100ba8358a020f003d042482604113e097d0427825dc10ca09830464825041286093f049e824ec0fe607f107e2834ec114e07cf03e6820e4021e03230083812e4095a04a3037f81c04098e06f703788206c10f2088d0038832a405820fdb04678094c06020fcb016d81a9c08fe0d43033d801e400e60281065f82304116e0cbd07e68371c1a960a5906538353c144e0cad065d811641a8e0cb906a4832dc196901078191800f41092010f04c08227c12fa084f04bb82194130608c904a1824fc127a08a703f981f3c1072010702508126410360879016080ca405020d9f045b801c41b8e0a7d046780d7c065608c3000680124038a0301017c80b64118a038301c3c14dc070b057102b1815b2070708c30006800f4109209830464829f405820981044f82db41ca208c7075b829640eee05c9031740d7e114e07cf03f9820e41b8e081b001e8212412ee0865049f824f40fe20fc5069d81f3416be0d3907558001c118a00490199c0b641ed9032b84a1800f41092098304bb826041192086504be8213c113e00710467822dc14fa08a703e781fcc10720dc7040d82504127e093d06008091c0a6608c701c8815b4009205c101298329411890329840d800f410920941049f824f40fe607f107e2834ec114e07cf03e6820e415be030101858012c009200070007800341a720ea70461824441e76024786e382fd2020f0323001e82124021e094304be8213c1302089f04c18232402020977043282504127e07f303f883f141a7607cf03e6820e4020e0d9f01958296414fe077701af80c74144e0c1d02668135c09a604c9028382824141e0a37043c8130c169e0d37046080b0415be0333018580c3c1fa60e8902f08230c1cc6021505ce80944065208cf012381c5c06e7067703a540d7e114e07f303e7820e41b8e037f01af40cae007a084904c182324020e0d9f01918043c1302089f04be8213c12ee086504a08250c127a08c70195822dc06be0a550255821e415be0303018580c3c02fa017b08248230c06e6037f01b6c0c740a0e036c81bfc1fcc107209f904fd82d3a06e707f3041c8284c14120b4f047e80e140a7e037681b6c00f41092098304648367c12ee086504a1824f40fe607f107e2834ec0f9e07cd051381a4c0c3e045d07cc83a9a06c70a19022981aa2063b0447021f81a640d2e031d051340d7e116e003d04248260c11920d9f044680c8c021e0981044f825f4109e097704328250c0fe607f107e2834ec0f9e07cd040d8130c20ca1037023d839241b7202f5022381a5c0d1a08cf01708109c183205228195c231c007a084904c182324020e0d9f044680c8c021e0981044f825f4109e09770432825041286093f049e8229c0fe607cf041c818dc0c7e032b050a829540a2a050d040d8111c087e0e4d05638109c0d1a08c5055082f1408ba0f8d02c98102413e609f701a58230c0b8205b702dd80b840c32035385a2830fa06970941049f80d0620160df68195c00f4109209830464829f4114e07cf03f9820e41b8e010706cf8043c1302089f04be8213c12ee086504a18289c14120b4f01958130c08f60e490197c111c0d2e031c8195c229c0f9e07f3041c8371c118e0323001e821241302089f04a0824fc09560e89043c8230c20160ade8191c00f410920981044f825dc10ca098304648250c062e032304638080403f6081b045b8367414fa032a8191c00f410920981044f80c5c12ee086504c18232412860a7f01918080403f6081b045b83674065701b7081840c8e007a084904c1823241302089f03bb829fc062e097d0427825dc10ca0943045381fcc0f9e083900fa822dc1b8e05e3051380c7e1cc60e9a818ec113c0a4501f5801e82124130608c904c08227c0eee0a7f018b825f4109e0977043281fcc0f9e01f500f4808241186031d046240ace1c420f028083c2234007a0849008782604113e097d0427825dc10ca098304648250c0fe607cf00388233c05b6007f008380c5c056608b700fd807d403d2020904638230c118a0777018ec38240c5e0e21030083c0a062f0a55052c8206c040208c68159c229c0f9e07f3041c8371c007a084904c08227c12fa084f04bb82194130608c904a18289c14120b4f00db8231c0bc6077705ed8398c0533045b0291406de114e07cf03f9820e41b8e020100f8806ae0eba081a8083c00f41092010f04a18260c12ee098104648219412fa084f044f801c4119e088d016d801fc020d) (ReplayFast.packedGroup 3 0x120c09041afe0c62819ac2304007a084904bb82194130608c904a0824fc1c5a01a1019a41226116e07f303f883f141a7607cf03e68305c02c60167069b83a9c118a09e900a9816dc0b1a08c28243c19b408f7065703544108e0fe607f107e2834ec0f9e07cd05048283c13820d3681b6c00f410920981044f825f4109e097704328260c119209430512828641446036c816ac00f410920981044f825f4109e097704328260c1192094104a1824fc00e208cf016a829fc14ee08c707d68230205ab0943001e821241306097704c08232410ca097d04278227c00e208cf046581a9c0cf608c1016a8108c118a0edd01728114e02c60e3c8211c2504127e05cb02e18231c04920397810a8230a05ab))
def a10 : List (Nat × Nat) := [(131,0xcc05c829011808003e81e4098031), (213,0xcc06482901180880428150098018), (219,0xcc064829011808503c81840b204c), (245,0x8003301720590260124062019), (250,0xe106602e40f206002c8130092031), (251,0x10007783041780b005782ac140040), (288,0x17e08c83f81be09e04001fc0fa07603301900ae04201f008804001c00b004801c00a), (291,0x1aa0c906102901440940490230114085), (332,0x10007783041780b0057828011e040), (345,0x8003841b40d806b83401820b905782b414009c04902280c0040), (362,0x17c0b005582000e8066029013008c04001f40f0058026012406e031), (395,0x1980c105081e40b204c), (398,0xf107483041780b005782b41480a0046022008002c), (399,0x2000e106c03401820b905802bc15a0a4050024811e08c045018008002c), (401,0x15a02320c7045021809e037018809803200a), (404,0x1f00cc052026011808003e81e40d005802600e006a031), (405,0xe806a833014809804602140f20580260120070031), (407,0x1e20ed07483041780b005782b41480a0047823008002c), (409,0x11907c02000fe07903a01600ae038), (410,0x160077035c1a00cc0630238100058027013008e031), (416,0x7c038010007d03c81a00c205502800e0040019), (421,0x3e01c008003e81e40d006102a80e0062019), (425,0xf807002000fa07903b01a00c205e02c0140070020), (431,0x66032417208c04001e0098031), (433,0x8003c41d80b005782ac11e070), (438,0x9403a41a20cc05c829011804c0238114070031), (441,0x8003fc1f40f106f02f815e07e), (447,0x66026411204c), (449,0x8003bc1820bc05802bc15a0a4050023008002c), (450,0x3a01ae0d00648310110048), (451,0x74035c1a00c90440214090045), (455,0x1ac0cc03f81dc098037), (459,0x1a80cc03e81840ba04c), (463,0x119043013c09202600b0038010007), (522,0x232086027812406e02600c8038010007), (523,0x232086027812406e02900c8038010007), (529,0x1980af0478130092047), (530,0x2c00e006602000fa05802a8140098020), (553,0x15606b01fc0ec05802b813c092016), (573,0x8003c41dc0eb06802c015a070), (579,0x8003c41d60d005802bc15a070), (580,0x2900f607983601980c804481a00b0050027813008e045)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4b00248068c12220f508227c078c118e007d001e821241302089f04be8213c12ee086504c182324128608a7041c8232c06ca028100fd81024142a0a55040d8042c0696033501948230c10f204cd07248149417fe0657032c81d7c0d1e045d0227810041eb208ce8200c11a408020aa08227c206c007a084904bb821941282093f049e81fcc0fe20fc5069d81f3c0f9a03010185840dc0096017d04468244407fe0d368204c00f4109208cb0140801f41302089f04be8213c12ee086504a08250c127a04090266821e401fe0adf019480c2c06fe017d02118289a081308cb001e821241302089f04be8213c12ee086504a18111c0a4e04eb022782234144e00f301bf80cd620ca081a80f1c231c00fa003d042482604113e097d0427825dc10ca09830464825041286093f0512829dc211608c10467808cc06aa0107046580a0403f6024b018782b7c10f204cd072481a6c0a3d0107851182894118e07f3041c8041c03fa01ff00f1807bc103603cb04628230c074a0beb05a74041e007a084904c08227c12860a2504c1823240ee2052107d0825dc10ca0e970446825f4109e051f02698135c099a108b04678231c14ee08c101198288c12820935049f824f40496026700838206c066a08ff00b2801941e660d6905f882312066b081b043c81fcc0fe20fc5069d81f3c0f9a0d3707538274c044a0da501d2831841189022585118289416260157800c80f42020f025901a6821e4007a0849007182604113e0983046481dc4119e0a770460828941282094303f981fc41f8a0d3b03e781f341f4e0f9b019f83a9c1f16000705ad83e7200fb003d042482604113e097704328260c11920941049f81fcc0fe20fc5069d81f3c0f9a010703bc801f414fe0a7d053b8231c116e08c101b280d54044a08cb0467812e4095a04a3025e813cc0cee0f97040d821e4111a01eb05cc83f6a00fb003d042482604113e098304648041c0ef2097d0427825dc10ca094104a1824f40fe607f107e2834ec0f9e07cd00ab80cd4116e007d046380d9406aa08cb0467812e4095a04a3025e801c41036087904468367c03d60c4707ed401f6066a08b700ab800f410920981044f8260c1192010703bc825f4109e097704328250c14b2007d0504810241196035101408233c09e6067706208148c0d520433032c8118c156e064e8204c1f3c0f9a07f303f883f141a760d37001e821241302089f049a824f4097204ad0251812f41f12081b043c8223403d60fdb01c1c00841ac5007d819a822dc02ae003d042482604113e098304648041c0ef2097d0427825dc10ca094104a1824f40fe607f107e2834ec0f9e07cd041c801f4144e08cb01bf812b4094604bd040d821e4111a01eb07ed8061402fa007306cf81a940d4e067301c18141c0866046504f581022066b0107001e821241302089f04a18229c0fe607cf041c8371c091208c7019a80db614b20a26819ac041c091208c7001e8212412ee086504c08227c114e07cf03f9820e41b8e0c1d04c1823240ef2097d04278250c142a0335046580d44119e04f302918134c0992036d051b40cd6142a010702448231c007a084904c08227c130608c903bc825f4109e097704328250c0c8a033501c181a9a0913003d042482604113e097d0427825dc10ca098304648250c06ca035504658233c0c8a007081b6c00f410920981044f8141c142a0983046481de412ee0865019a8232c06a20365046783c6c0cee035f830581d2a066b003d042482604113e097d0427825dc10ca098304648250c0fe607cf03228177c00e20e6300bcc0d54119d0157801e821241302089f04c182324020e077904be8213c12ee086504a18229c0fe607cf041c8055c00e206a503538233c0cf6035101aa82304119608c7052c80e0c0a0e043300bc822dc1b8e05df075d405e6007a084904bb82194128607f303f883f141a7607cf03e68108c02ca0a270232827ac1a6d015784a1800f4109209830464825dc10ca097d042782604113e010703bc8121c1282093d03f981fc41f8a0d3b045381f3c0f9a083906cf805e4116e0423003e8232c097204ad0251812f40482081b043c8223403d60fdb00ab80cb6030a017a803ec00f410920981044f8260c1192010703bc825f4109e097704328250c00fa0351046780c7609e60677029180b56190606a88120c18d40c7a0aa080bcc041c007a084904c08227c12fa084f04bb82194130608c904a181fcc0fe20fc5069d8229c0f9e07cd041c8371c0c8a08cb003e80d941da60a27018e8231c11820a090731834dc0b92017104624055e15360a97001e82124130608c906cf8041c1302089f04be8213c12ee086504a08250c0fe607f107e2834ec0f9e07cd0211805e40c9e04b902568128c097a06fd03768206c10f2088d07ed80234030a024100ab81a340cf6043f04608145409120a268120c05e4007a084904bb8219408460981044f8260c1192077904a08250c127a07f303f883f141a7607cf03e6813cc0a1a08cf051380d54091208c70613818bc1182060d06f9823141f0608c280abc2234007a084904bb821941286093d03f981fc41f8a0d3b03e781f34107202408083c00f410920981044f825f4109e097704328260c1192094104a1824f40fe607f107e2834ec114e07cf03e6820e4020e08cb025c812b4094604c7025e8206c10f2088d01af822dc03d60fdb019680234030a01d9012980b540dfa0d9f0376818d40c7a017b00be80db40846048705508055c0a2a050d021f81a340483045d07c6810241f320ea480abc00f4109209770432822dc1282093d00c2805f40846017b04c18232412860a270244823040cf6003d0424825dc10ca0423012981fcc0fe20fc5069d81f3c0f9a0157069b805a402de033504624055e11820943001e8212412ee086502118289c04a6008d01a382604113e0935049f824f40fe607f107e2834ec0f9e08a5041b81f3411fe09ed078083a9c1e2e058307d0813c409e60f8b00ab830bc119e008504ac8019c066a08c5076e80b940481) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7f303f883f141a7607cf03e6819ec08a208c10223808cc099a0509043c8289c01c6037f040d807f4176e0fda824fc00f410920981044f8260c119207710463825f4109e0977043282504126a0943049f824f40fe607f107e2834ec0f9e07cd05c981494103604cd00fe821e401fa02d5033b819ec0cfe08cf046080d540466048b81258094c04c6) (ReplayFast.packedGroup 1 0x254c00f410920981044f825dc10ca04f30467813ac111a08c704be8213c130608c904a08250c127e))))
def a11 : List (Nat × Nat) := [(62,0x3301720a404601f4098031), (131,0x1f20e006883301900b80400130092031), (171,0xb8050026412c08801a806002a005), (188,0x1fc0cc04081f40c204c), (241,0x1c00d1066032014808c03e8130092031), (274,0x1a20b805a027013209604200d4030005), (288,0x3e41e40f107503a41840a2), (362,0x8003c41dc0d005f02f41600af05682380e002e), (398,0x10007f83c41a00c105802bc15a0a004701c008002e), (406,0x8c83200d00580280124088008), (410,0xf806603201820bf057826010006802c0130070031), (431,0x8003fc1f40ee070836c17c07e), (438,0x3841a00c10580238118088), (449,0x119043011806e02600c8038010007), (512,0xea072030816e0b505982bc14e0a2), (516,0xf806803301900a4050023010007d02c0130092031), (551,0x1f00e0066032014808c03e8130092031), (580,0x33019208103e8184098031), (581,0x15a01c00ce04c022810006e03081780b005002780e006a02000c8038014008), (591,0x3e41c00d006602f817008e03e8130092031), (596,0x7783801a00cc05f829011c08c0400130092031)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x86504c18232401ae08b7053e8229c0fe6083906e38289c14120ed307278133410f202c1007f8135c169e108b046780d4411820941049f81ddc0a1608c70119806dc0496025301878096403c60adf017c83edc00f202d90446802d4118a00cb02e8805b2019708b700db800f4109200ff049e8206c2096032b04614004603e608cb006b822dc00fa0943001e8212412fa084f04c08227c130608c90080825dc10ca0941049f824f4142a0a55052c80c5c103608c7008581224019605190289810fc0cb20697034781174065208c307748094c00920bc3000883a3410f10329801e821241036010b04c182324116e0a7d045381f3c0fe6083906e380cac16d20b5e8065c035c116e003d042482604113e0a5904638122403e608cb052a8206c0216031704c18232414fa007d04be8213c12ee086504a1824fc127a08a7041c8121c01960d9f031b818fc0696032905508230c10f206bf026682ffc08ea0525023480e4c09e6088d002483efc119d00cb801e821241302089f052c8231c14aa081b04be8213c12ee086504c182324128607f303f883f141a7607cf03e681a9c0992067b033f810241182052502118032a03e7003d04248260c119200d7045b829f4114e07cf03f9820e41b8e007d04c08227c12fa084f04bb82194128607f107e2834ec0f9a077103228121c00e206a703528233c0cf60673033f8196411820aa101048295414b2081b046380d540992040902928133410f200fd0211807cc062e05eb046181ad40e05042384a0824d4127e093d0245410260a12025182288111a0413052100d5c116c144d00d7803e800f410920981044f825f4109e097704328260c1192094104a1824fc127a07f303f883f141a7607cf03e68035c14b20a7f03bb8147c1d2e04cd026b8223410f200e300d583d7c041205df02f28179c0b9605d5040d8231411860e6d016580034030a0b81003c83e0a041307cf03f9800f410920981044f8250c01ae0983046481ddc00fa0a7f052c806ac1ebe097d04278147c099a087904bb821941d2e088d00718422c119e08cb014080d440412032902f0810220357003d042482604113e097d04278250c00fa098304648035c0eee0a59028f8133410f20977043283a5c111a00e3029083e84211608cf053f81fcc0fe20fc5069d81f3c0f9a035500d58232c050201fb072280b6c06520409018380dfc0bc207a7051380f2c14120785069b807be00ca00ce80d5c00f410920981044f825f4109e094304c1823240eee0a59028f8133410f207cf0269825dc10ca07f30290830bc1d2e088d026b8422c119e0a7f03f883f141a7607cd041c806ac169e0d3707c48113c14260a0f02118116c11820bdb01198367c0c8a025100fe807bc093d025183e781f340fe607f107e2834ec1a6e083905a7800f41092098104bb82194130608c9044f8422c119e035504a0824d4127e093d00be8097c1ade0251001080854093f04c1040d4113e0f9e07cd03f981fc41f8a0d3b069b800f4109200e304bb82194130608c9049a8250c127a0a2701bf8206c03fa0fdb00108358c02ca016f046080e460cf60f1680d5c21e4007a084900718260c11920981044f81ddc14fe0a5904bb821941286093f049e824ec0fe607f107e2834ec0f9e07cd047f8274c14120ea7051383e2c06fe081b00fe83f6c000e0b8106a880e64059a02cb00ac8230c0baa0df4806bc01f4007a084904bb82194130608c904a18229c0fe607cf041c8231c01ae0dc7053e8122403560a09051380e44089e0645024f812a40d4d044f801e82124130608c9006b829f4118e048900d58229c0f9e07f3041c8371c12860977043282824144e039104c08227c14aa081b00fe801f412fa084f04a0824fc11960281008580ca410f204cd0292813ac09e604a904468233c096a0fc281c8c231c007a084904c08227c14aa081b00fe825dc10ca0a0904be8213c130608c904a08250c127e075f03b8814640a2608cf0465810fc0502068f025a81174049603ff0193c0c3c1eb101ab84638035c0912003d04248260c11920a7d045381f3c0fe6083906e382604113e0941049f824f40fe20fc5069d81f34169e0d3700d580c9c1036044f04618091c1b7e0391043c803f40092025301808092c03c604c903b88232c0502104e80f1c00f41092098304648367c0c8a01e28264c00f410920981044f825f4109e097704328260c11920943003881a9c119e067b0263c08cc1181044f846381224007a084904c18232414fa0981044f825f4109e09770432825041286093f010a80924061e0263022781dc40c8a06a70038819ec200a04328227c232c050203308219c00f41092097704328260c11920941049a819ec0cfe0c8f046040cc61c2608ca8193c231c01ae083903f982d3c035607cf03e681fc41f8a0d3b069b81224007a084904c18232414fa08a706e3801f41286097d042782604113e010104bb8219412820935049f829541d120ed308458289c1f7a08c304608393c119e021501198133409ae0249043c80cc4061e026301658068c064e067f032f81aa40d56077106cf8078e15be08ca80d5c229c0f9e07f3041c8371c03fa01ef00d54035e118e007d001e821241302089f04bb82194130608c904a181fcc0fe20fc5069d81f3c0f9a083900f18113c0ee20433050a8284c14120a0f084583a5c0a420b4f069b82304119e088d022d808cc06aa06a706cf8035c096e01fd00f78130617d608c2825bc231c1282093f015683f4a0867003d042482604113e098304648113c0ee201e30463801f412fa084f04bb8219412820943049f81fcc0fe20fc5069d81f3c0f9a0839024f813ac09e6088d046780d54095206a703548367c0c6a0433028f82954103601fd00788035c096a024b01298097c203d04b58119808b4204d00d7801e82124103600f10463807f412ee086504c18232412820935049f824f40fe607f107e2834ec0f9e07cd069b801940042004b00c28094c1ac60c17078e8035c0495043382758142408660a270230827ac18b5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8c904a181fcc0fe20fc5069d8229c0f9e07cd041c801f401ae08b706e3829f403e608cb00088422c1da60a270467828241c9e0351069b8133410f200ff003c83a5c0a420209044683e840d4e02db00328367c1c8a030701878033c0042003100178206c079601370462401e603e608cb001e821241302089f04be8213c00220943003e81f3c12ee) (ReplayFast.packedGroup 1 0x3cc147c09ae00b500038005c00320dbb046140046007a084904c08227c12fa084f04bb821941306))))
def a12 : List (Nat × Nat) := [(8,0x1980a404601f4098031), (60,0x4d02000cc06483041700b405802b414009904401d009804001c00d4048005), (213,0x77834017e0b00578280118088), (247,0x13605b01d807c03801b80a402c007), (260,0x4001de0d006082e01600af0500230110040), (296,0xef05f82f01600af056829011802c), (403,0x5841f00cc05b02000fe0790340160098019), (408,0x2f00f806602000fa06802a8130052019), (456,0x78836c1a00cf06302bc11c04e), (529,0x2b4038019c09804502000dc06102f016009e03801a80c403200a), (537,0xa703bc19805e0260124062007), (602,0x77034019808703f81840be04c), (603,0x3801980c804001a00bc0580278130062007), (611,0x19c0cc03f81840be04c), (612,0x8003a01a00cc030817c098031)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x84904be8213c00220a03069c8281c143e0a1d04c08227c12ee086504c18232412820943049e824ec114e083906cf801e4103601e303b8819140c6a063d024383e2c116e0aa1010581bf40dea010d02568128c03d60879044683f6c000e008d00c2835440732017d00ac8054c1f3208c3006b8168c0cf6058d04608087e02c608c48105c22dc143a003d0424826040f9e07cd03f981fc41f8a0d3b04be8213c14060d3904a18227c130608c903b883e2c10360a07050f825dc10ca0941049f824f4127600e3028f81484099a04d7021e830bc10f206a90003819ec073208c10105801241702018506a880b340596017d00ac8230c02c6058f02d18170c1189020b850f82874007a084904c08227c128607f303e78082c03fa0f5f04634078e00f2081b001e82124130608c906cf8250c12ee09810432825f4109e089f0008807cc119e07cf03e681fcc0fe20fc5069d8280c1a720b5f0508828741196035100858087c10f20057000380c1c066201e307348223206630879040d800f4109208cb008580d441302089f04be8213c12ee086504a183bac1d2e04d7044682fe4060a0e448183c2844143a04c3024b838fc07fe04650348810c41dd5021f84a1800f41092098304bb826041192086504be8213c113e001100f98233c11960351003c8206c1b3e0a0305af8286c143e0a1d049f824f4099a00e7044683934118a01e3028f8148c0486021f0198836e41186020d0100838e4118d02438346805b2043f030301808206c007a084904658042c130608c906cf81f3c0f9a07f303f883f141a76097d04278280c1a720b5f050d8287c1302089f04bb821941286093f049e8035c0d520ab707c8827dc0cb2008503278241c0092020d0103808040ae60ea104634078e1196003d04248260c11920d9f04a1825dc1302086504be8213c113e01f304678280c16be0a1f04a081ddc0d2208c7025a808041f820adc8073c12641c850079801e8212412fa084f00088280c16be0a1b050f828741302089f04bb82194130608c904a1801e4097600e303b88232c01fe00f3043c8390c111900e3801e821241302089f04be8213c12ee086504a183a5c0a3e088d02668038c10f10079801e82124130608c906cf8250c12ee09810432825f4109e089f0008807cc119e0a0305af8286c143e0a1d0453820e400f208b700f1821e4043e032b025c81dc40c6a063d05c98147c090e0aa1021e8039c02ff045703544039e007a084904c08227c0f9e097d04278281c12ee086503f98260c1192077104a182e4c185e0a1d025c8147c116e01f3046781f340fe20fc5069d8280c1a720b5f05088286c1282093d01218035c03620263033d82304060e017d00bf80d2c0bde015900a98039c118606b502c781c1c0b5206d102fb817ec118a0c5f046340cae007a084904c08227c11960351056f830841c8a0fe10103837ec1189021f801e821240f9e07cd03f981fc41f8a0d3b04be8213c00220a03069c82874143e0a1b05af8250c1306097704c08232410ca089f00f98233c00f208b700f1821e400ae0d9f049e80c0c061a008507c88090c11960351010f4090e1286003d04248260c12ee098104648219412fa084f044f807cc119e0a0305af8284414360a1f050e82504126a0771006b819ec0cfe08c101838068c0466024307a28231a060f08ff00b18059c070208c4810fc00f410920977043281f3c0f9a07f303f883f141a76097d04278004414060d39050e8287c14360b5f04a18260c130208c9044f807cc119e0079045b8078c10f20057049e8367c0606008507c880c3c06160a11046580b04060e0691033d819cc0d1a08c1032782a94154e031d010f80cac03ea034b810383fb206570943001e821241306097704c08232410ca097d04278227c03e608cf045b80c3c119607cf03e681fcc0fe20fc5069d8280c1a720879002b824f40606008507c880c1c0cf608c1018e80c2c060a0a1f050e8250420820f1f07af802d402da0329826b8148a043f08b7046580c7411fe0941049f824f403f60b9d0820805f4043e021500b18059c0c6608c3046280de40b6205a8818ec231c03f60fcc8183c250c007a084904c1825dc130208c90432825f4109e089f00f98233c14060b5f050f82504127e00d703bb8231c03f604b501254078e007a084904c1823241b3e0981044f825f4109e09770432825041286093f0255813341c86051f044681ddc0ee2077903488231c119604b500fd80b6c06a50079801e82124130608c906cf8250c12ee09810432825f4109e089f0008807cc119e0a0305af8286c143e0a1d03228232c06a20079043c812ac099a0e43028f822340eee0691016d8231c096a03070187830fc174a020100f140c1e007a084904c1823241302089f04a1812ac12fa084f02668147c0eee08c704a0824fc2092031c803cc250c007a084904c1825dc130208c90432825f4109e089f0008807cc119e0645046580d441b3e0a0305af8286c143e0a1d04a0824fc060e00790187812ac099a051f03bb81a44118e1049025a80c7604960add0461817b416050079801e82124130608c903228232c05820d9f04a1825dc1302086504be8213c113e001100f98233c14060b5f050d80c1c061e00788183c232c05820e230722823141d56088c80f9c2844143e0a1d03af80c7200f3003d042481f3c0f9a07f303f883f141a76097d04278280c1a72005704c1823240c8a08cb06cf82d7c14220a1b050f828741302089f04bb8219412820943049f824f40606008507c8801e40ebe077703488233c118e045d025a8329415ba050f00f1c37bc11890079801e8212412ee086503e781f340fe607f107e2834ec12fa084f0501834e400ae093d04c1823241b3e0303004283e44060a0a11050e82604113e0943003c8035c0d1a016d00dbc38ac0a45016d828381144088900d785088287c0d5200cb821a8118200fb08ff01dd815a418350079801e821240f9e07cd03f981fc41f8a0d3b04be8213c14060d39002b8286c143a0981044f8250c00f1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x37902e783f5a03c7003d0424825f4109e0a0703f98280c1302089f02568206c0f9e07cd03f883f141a760d39043c8001c073204a304468287412860983046481dc41f16010d04bb8219403e608cf04a0824fc127a093b00f583f6c04a60d5100ac8054c118606b502c7816840bee05fb0463808cc049d007983e781f340fe607f107e2834ec007a) (ReplayFast.packedGroup 1 0x1e38339819fc087a0659046082a840a460f0307d0813c408ae01e3045b8082c0a9a08c5017283b54047a0ec88105c23fc0ade))))
def a13 : List (Nat × Nat) := [(60,0x1d20cc05201f4098031), (62,0x7483641920b90578298132087), (101,0xee07682c015e0ad053023811a02e), (107,0x2000f107702c015e0ad05302340e002e), (113,0x4001980b80500130072031), (115,0x3401980c105b82d41600af050022010e040), (182,0x1de0ec06082fc1720b005782b414802c), (191,0x10007883b01a00bf05802bc14e070), (219,0x80030417c0b005782b414c0a0047023408002e), (241,0x4001fc0f907883bc1da0ea074034019c0cc06103041720b605802bc15a0a20500270130092047023411408804381fc0fa04c02000dc06a0310148080032005), (249,0x1fe0f106082c015e0ad04681c008002e), (271,0x1ac0cc0278130092047), (289,0x3c41de0e906082fc1720b005782b414802c), (398,0x16007003300fe0790278130092031), (404,0x80030417c0b0056828008003d), (405,0x17807c033013208803f81f40d004c02480e006a031), (421,0x33017008803c8164098049)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa0705018284414360a1f050e82504127e000b046280794194a02d901878039c118602c301c4821e405cb00ff07ec40b0e007a084904c1823241302089f04a1825f4109e0011003c8030c015e077704a08231c0ee208cb04bb8219403e608cf049f82874143e0a1b05088280c140e000103bc8002c118a0ca5018780b6403ca0b5f017280be4058202c3063a821e205cb010b007980f44047b03a304464039e05b202bf070f8022e011602f88005c232c118e07cf03e681fcc0fe20fc5069d834e416be03a5000580f4407a6020102e28174420fe08b68005c232c118e0b5f001e821241302089f04bb8219412820943049f8002c01ce038904468230c05b600f300f88082e1dd202bf06334002e16be03a503e781f340fe607f107e2834ec1a72003d0424821e416260395002b80f04001500af850f828740d4a043d028f4002e10f2003d0424803f41302089f04bb821941196035100578002c05b602dd0446807a609d601e381ff81242015f034b010083e1c118d000b843c8232c0582003d042482604113e097d0427825dc10ca09830464825041286093f03f981f3c05f20305018782fe409ae051f029383ebc185e08c1033d815541e2d0001806181f3c0f9a07f303f883f141a76003d0424825f4109e00110501834e416be0a1b050e8078c118a000101d28002c07160019800c821e2001703d101e9800242035000180618250c007a084904c1825dc130208c90432825f4109e089f0008807cc119e07cf03e681fcc0fe20fc5069d8280c1a720b5f05038286c143e0a1d049f824f4114a08a70673833fc1a7a0837041c8206c000e000900058000410f208c306838133401ce0bff028f8149c08ea088d053581ddc0ee20779027882b4c0d9600f104638232c08da0201016d802bc05f20cf701808332c009608f1000e8385a03c700c304a1800f41092098304bb826041192086504be8213c113e001100f98233c0f9e07cd03f981fc41f8a0d3b0501834e416be0a1b050f82874127a01e3040d8001c0012000b043c8230c099a00e7028f811d4111a077703b881de40d9600f101728231c1196020107b682fea03c700c304a1800f41092098304bb826041192086504be8213c113e001100f98233c0f9e07cd03f981fc41f8a0d3b0501834e414360a1d00f48001c003201e301e4407a601860943001e821241306097704c08232410ca097d04278227c002201f304678280c16be0a1b050f828741282093f043c8133401ce038b028f811d4111a077703b881de405ca08c7046580794194a0da300798319a03c7003d042482504127e001704618176c0bae05dd04658231c06a202d9007f80b0403bf0c6706524030e00f20943001e821241306097704c08232410ca097d04278227c002201f3046781f3c0f9a07f303f883f141a760a03069c82d7c140e0a1b050f82874068e067b033f8230403c604bb0250812e40956088d0465821e405b6035101608082c01860017000c8230c065608c5011e8077c0bae05dd01e34077e118a08c104a0824d41ece03cf00d1800d413ea01df00e7807a41ec1032b81d2808360b8a03ce8061c233c007a084904c08227c097208cb02508223405b604ab025d8230416be020d04628030c116e031d82e8838d20187003d042482604113e04b90465812ac10f202c103e781f340fe607f107e2834ec1a720057046780d440942088d016d812ec16be097d0427825dc10ca098304648250c127a093b014080cac069e0303018280c3c1aaa008505fc802dc026e031d00a98135c01860777046180cfc0a460233071c4083611960879016080d441182003d042482504126a023d010680a0402c6032b0186c0c340345020d8460808f4119608b70106817840bda03c7863383f32041b08b7001e821240f9e07cd03f981fc41f8a0d3b069c821e400ae08c105af82504126a093d049d83d9c0ade056d00d1827d41ab203cf029a80e520417003d042481f3c0f9a07f303f883f141a76097d04278280c1a720981044f812ac10f20057025c8232c0942088d025d8260c1192097704328250c068e067b0460807cc119e0b5f050d8287c078e0007010580834116e056f02a682314073301ed073c40836119608790160800f41092093f049e80a04040e032b002880c0c060a00850063c031c016d020b84658250c007a084904c1825dc130208c90432825f4109e089f00f98233c14360301010580a04065501e3803c8250c007a084904c1825dc130208c90432825f4109e089f0008807cc119e0a0305af8286c143e0a1d040d8043403c608cb01a8808340502020701cc80c0415be0db9043c8039c1119039984658206c040e003d042480a041286098304bb826041192086504be8213c113e01f3046781f3c0f9a07f303f883f141a760a03069c82d7c14360a1f050e824fc127a004900258001c120e08790073822341b720303081b8021407270f9101cc408361286003d04248260c12ee098104648219412fa084f044f8004403e608cf003c8078c11960351040d80434068e067b04608280c16be0a1f050e824fc127a08b7010580e4c0d4a043d06e88148c111a045701cc8012c041a020100fc8231c1c7208c281ccc206c11fe0c0f076e8153418350393801e821241036010d04c18232412ee0865033d823040cfe094304c0825f4109e089f00f98233c14060b5f047f82504126a093f049e81ddc0a2e068f0463811140466020102268092c0096026306078068c06a70553060d40d1e14220a1f035381aac0a1e0331821a8117a0417025301a38250c007a084904c1825dc130208c90432825f4109e089f00f98233c14060b5f050d8287c143a0941049f8082c118a023d00f683ebc1e9e02d9076181a941f420307821e8148a041708b702a6815bc0b92020d07e64078e10360943001e821241306097704c08232410ca097d04278227c03e608cf03e781f340fe607f107e2834ec14060d3905af8281c14220a1b050f82874127e08a7041c81dc4095a04a3024381a9c0d4a08790446819ec03c5) (ReplayFast.packedGroup 2 0x3d042482604113e097d0427825dc10ca09830464825041286093f049e80044143e0a0305af807cc119e0079006180004015e077703b881de4118e08cb00058206c0402010b00248094c1f5e024b0460819ec0969000b801e821241302089f04c1823241286097d04278004400f200c3005781dc411960777046381de4000209770432807cc119e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xd3903888016c0e62046f01f640006007a084904c08227c12fa084f04bb82194130608c904a180004119a04d5032e81da402020c55050e8287c20fa0523012181aa20003) (ReplayFast.packedGroup 0 0xb85018281c1e06))))
def a14 : List (Nat × Nat) := [(0,0x660290098031), (5,0xad010007e83cc1d80e406082f01720af05682a014a0a2050024811a08a03e010005200a), (12,0x1980b404a813002a005), (69,0x17807c02000f207603a01a40b0029), (87,0x2000f107403041700b005682340e0040), (99,0x2680b403a00e006e035013809002e014), (115,0x2f00f804001fc0fa07902c015c0aa029), (239,0xf807002000fe07903b01d00c205802b8140070020), (241,0x7b02f81700b7057825810e036), (244,0x7b03041700b7057825810e036), (261,0x7c038010007d03c81d80c205802a8140070020), (262,0x6b835414009904b0250110018), (286,0x19809904b821c098036), (370,0x17807c02000fa07903b016006a029), (387,0x100076830417c0b0056828011a040), (390,0xbc83380dc05e028013c08c00e), (398,0x74035c1a00c904c822010e048), (405,0x6b835414009904a022010e018), (408,0xee07682f81600af056823811a02e), (419,0x3c41dc0e806082e41600af05682340e002e), (425,0x32415e0a604b021c08e006), (457,0x1980c9057826010e04c01b80a404e017), (460,0x4600f205701b80c4032014)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa7d045b829fc118e0a190512801cc0016000104c08227c12fa084f04bb82194128607f303f883f141a7607cf03e6812e40ee204ad025e8206c10f20fa500fe8030c119e00e38279819dc0a46042b022f4030e06aa02330211401ce00160001001e821241302089f04be8213c12ee086504c1823241286083900618422c119e0073028f8133408720437043c80434057e0a7f053e8231c116e00e301aa8041c119500e3801e82124130608c904a18260412ee0865044f8030c00e6000104be8213c0a3e0439021b820e4099a0879008680afc14fa08b7053f8422c119e000b01a88041c01c502bf810481aa2021b0a2304ef81a9401ff0aa906424038e007a084904c0825dc10ca098304648227c0186108b0467801cc1d2e088d016d825f4109e000104a18147c086e043900718002c114e07f303e7820e400fe06a9035282b940ce6020905548371c0c9d00738061800f410920981044f825f4109e097704328260c1192077703b88231c1196010d0039803fc01e608790446804de09d60f788086c229c0fe607cf041c8080c03f6020100f880794116e08c304628371c1fdd00738061800f410920981044f825dc10ca0983046482504127e0073009b80434057e030f033d83ee2026f0073040d80dfc007a084904c08227c130608c903b88232c12ee086500618422c119e000b016c80b6c05ba08c50446837ec074e04eb009b80d64092102bf80398206c06fe003d042482604113e0983046481dc411960777046381de412ee086500618422c119e000b04be8213c12820943049f81fcc1072007f008680c3c1f5e024b0460812d4141e0e5f05a7404361036037f001e821241302089f04c1823240ee208cb03bc8002c05f20c3f016080afc050208790461836f4116d0073801e821241302089f04c1823240ee208cb03bc825dc10ca00c308458233c0016000104be8213c128607f303f883f141a7607cf03e680434061e025b01ac80f04078e0fa102758223405b60db9003f801cc1b3e00cf02068008414120d3681e3c149c0856046281e0c043406b2030f01a6800f410920981044f8260c11920771046581ddc118e077904bb821940186108b04678002c12fa084f04a181fcc0fe20fc5069d81f3c0f9a067b033f82304046603a302938133410f20423016083edc05f2088d016c80b74092203a7046240e8e119e000b001e821241302089f04bb821941f4204eb076180e2e05b6088c81acc00f410920981044f8260c11920771046581de40186000104be8213c12ee086504a18229c0fe607cf041c83e4403fe028106cf822dc1b8e0a7d01ac81aac08ae0459029380e26086e0a2681acc10e4087605270182c1154144d010d801e821241302089f04c1823240ee208cb03bb8231c0ef2097704328030c211608cf0000825f4109e094104a1824fc0fe6083907d782b741f960ca50460808ec118a0a0f033d83bf4169e0a030085c277c144d00c38000800f410920981044f825f4109e097704328260c1192094104a1824fc0fe607cf050a8287414420a25052a82964103608c7008681d7c0ee20779028c8144c119e08cb018b8042c01860db7022f81174178a042f07c881aac1b3e0aa9055b8193c03fe0faf065282304118a02c382a483c5a03ff08cb000580004007a084904be8213c127a030f012a82b7c010a03e7043c4030e1036003d042482604113e0983046481dc41196010b03af8233c0ef208c704be8213c12ee086504a0824d41286093f049e81fcc0fe20fc5069d81f3c0f9a067b033f81a3c1182044107d7808cc089a025301318012c03460911069b8030c181e08c500b980de2021b003d042482604113e0a5904638295410360a250510828540016000104be8213c12ee086504c1823241282093504a1824fc127a07f303f883f141a7607cf03e6820e4021a04cd0215810e40a120879035481a9408ca00fd002c819dc0cf6067f06cf82aa41f2203ed00428233c11820f15047e806b404aa0355011983a9c0346024b0219805d4040a0573045b40436007a084904c08227c14b208c7052a8206c144a0a1500058000412fa084f04bb82194130608c904a08250c127e093d03f981fc41f8a0d3b03e781f34107205250275813cc111a08cf007880d5400f2042f008681a9c08c20d9f055b83e4418b608ff025a83a9c00b60085012a82b74049608cb00fe81914116d010d801e82124130608c904be8213c12860977043282604113e0525003c8196400160a590463813cc119e0355052a8206c09d6088d007882894090e0a21000081fcc0fe20fc5069d8229c0f9e07cd041c819ec0ce6067f03468115c11820aa102648043410f20f15021183b9403fa08b68086c002c007a084904c08227c14b208c704bb8219409e608cf01aa82954103604eb0446803c4127a08c1077882314144a04c90510828540002097d042780f9416be00c3018b80814119600f5835b81c0a018708ff04a0824d4127e093d01258094c04c6004b00d18303c1c5d000b801e821241302089f04be8213c12ee086504c182324128608cd026a819740ed2000b083e8149400f30a1d0512800460882045103544002e007a084904c1823241302089f046681da412fa084f032e813540002097704328250c00160a25050f829fc14fa052306e881104118e08b702798223408a208cf007a81ab41b3e0aa90008812ac1f46081b04658303406b203348008c00f4109209830464829dc11820a7d045b829fc118e0a2305128000412820935049e81fcc0fe20fc5069d81f3c0f9a0839043c80164190a08fd04e98278c1d4e061f003280214030e0d6b060b80084006201ff01e78206a0017003d04248260c11920981044f823340ed2097d04278197409aa000104bb82194128607f303f883f141a7608a703e781f34107206a9024381a940cee067b0339819fc155208cf046082a841db2000b02208109c08a20523052a8296414a60a4f05e28206c118e0b4902fc80434046606f502378230c1196087900f880d640845000b826a828740015) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x73000580004007a084904c08227c12fa084f04bb82194130608c904a08250c127e093d03f981fc41f8a0d3b03e781f3414460a7f053e829dc118e08b704608030c1196010f01b280a0403f60f9504628038c119e023307e6801fc096e025f00ff80b6c1a6e017d07c884094111900e3850c828940ebe00e28061c00f4109209830464829dc1182) (ReplayFast.packedGroup 1 0x20f058302a4805f20187000b046580d44007a084900398043c1302089f056f830fc10f202db024c8223200ff))))
def a15 : List (Nat × Nat) := [(5,0x6601f0098031), (8,0x8003c41d80d005f82f01600af05682300e002c), (57,0x6602e0098031), (60,0x4001e20ec05f82f01600af05682840e002c), (63,0x688330098031), (97,0xbc03e019807f0340160098031), (113,0x1fe0f106883041600af056829408002e), (122,0x8003e41e60e806c02e016a078), (127,0x7482d01500a5051021006a029), (131,0x2900ee06f035c1a00cf04701a00b0050027012408c008), (133,0x3401600a50500238118085), (155,0x30416e0b505782b4140040), (351,0x10007883b01a00c105c02c015e0a004602200e0040), (353,0x77036c1ae0d0067832411c04e), (386,0x6802fc1600af0538280118088), (452,0x6802f41600ad052828011c088), (453,0x1980b603f81e40ee04c), (465,0x17e07f033017e0790370178098031)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xfa905c34049e10d60035042d403a613fa041904f1811bc07c603d904f080f7c13a609d904eb8296c0eb604b3052a8298c076a0a3105158291c14920a4b05138304c0a52094507c983eac0f1e07ad01e48139c0f5e05e502f4812240db606cf036a83bcc160e074b01f381a040f62068301b8803a410da08670431821ac024e086e81b8c223c11160897044982254024f022b00b180dc412de0c4c8074c260401d2005f00938033c029200df004e824cc125a013f046a80dc411ad0489838481c6c0e99046f8259829540ba6045f0236c1e8c07910469824682afc0dd1045f83ad82e3208b70ab9075c4076e05c600ab00d9802ec03b601d6822cc25bc027e0455812e81112059b02cd016081c2206d3096f01b4804fa089f075905da40b7e05be02e9817481c1201d7002501b88049c01d601cd812580734019d044584ca82d5a07a70a5702f080f4a072b0a3d01ca40d8606c20b628220c009403c301e10028410f6024e00eb0624410ee147609e3023880e52086b0a7f0575410ce0b7e060f01e04102607b20a03063240fc609620b0e80a2c3bec0286014500438025400c203ed848f83a9a07cf0669033782a82078305ff058240d5e06ae03a7813d80bd20747073f03a2812420727028301408106a06f70d7100ea40dbe147e037a81a8c009403da005081a7c206c066b0a5501e540c0614aa03d28147c09ec1b3e0ae5056181a9a03eb049d05ca407ae125a0993064b405d6132e0c98802dc25bc00b50107850e816fc0c660a41062c4021612de036f009d401fe143a062f03188290416a100738616818c40bee0a39051b4016e01da036f059f82e9200b30efb0040837fc00b60ea6801ec1c3c172d000b81478366c1199000184a1800f41092098304bb825f4130208c904328213c113e0001003f8002c119e075f0279819dc0d52042f021c8117c142a05228005c016400fe0001001e821241302089f04be8213c12ee086504c182324128601070005829640eee04f3033b8148c087206a8802cc01fc00e60001001e821241302089f04be8213c12ee086504c182324128608a7041c81dc4095a087901e38043c190a09d304ef80164116e0645079280e9c0ae203c101b28173c0ce6055e802cc00f41092007304c08227c0946088d03e681f3c0fe607f107e2834ec095a08790000820e4128609830464825f4109e007f03b88043c190a08fd0753801940972081b00108274c00b204bd04bb82194126a093d00f583f6c011a0d630042805941b3e08c1009ac19ec0d4d010f831e8030e0cb206a48005c01cc00160001001e821241302089f04be8213c12ee086504c1823241286093f049e8232c021e03510083829640eee01750140807d4018603010181804d41552034f044680e8c07e204ab01f380f940a46081b00258021416be0393019a40e8e001608cb01a8800f410920073008780004127a07f303f883f141a7607cf03e6820e410f20059016083214081209d3069b40d3e00e60001001e821241302089f049f824f40fe607f107e2834ec0f9e07cd0250812641036004b0024821e400b2000707bb80212026b003d04248260c11920981044f81ddc14b208cb003f801cc0016000104be8213c12ee086504a1840e417b606a5033d810e408760dd1009a407d600e601fb00fa405d6007a084904c1823241302089f008381ddc14b2007f0000825f4109e097704328250c114e07f303e7820e4116e0dc700ba80e9c0d4a0439021d806ae0356052280bac229c0f9e07f3041c822dc1b8e003d04248260c11920981044f8041c0eee0a5900058232c06a2007f00398000412fa084f04bb821941286093f049e81fc41f8a0d3b03e68367c1552043300ba8279c16be0d3905048016c144e03ed021d810dc0956049903548148c1036088d033d819fc1c9a08c1046283a840466020101d180d3c0185043380838002c11960351001e8212400e6010f04c08227c127e093d02e4817840bc60e3b04628206c06020c11081e822340932087880bac00f41092098304648367c114e07cf03f9820e4116e0dc700058232c06a2007f0039800041302089f04be8213c127e093d02b9805d40956049901f28206c111a0b5f072683f9a02eb003d04248260c11920637000082aa41b3e08a703e781fcc10720dc704c08227c020e0777052c8002c1196035100398043c00fe097d0427825dc10ca0941049a8250c127a07f107e2834ec0f9a0879002c80b04190a08fd04e98280c1cce0ea707698230402ea055f0204822341bf60dd1021c8398c0d52023301008413c0863067f01864102608120e1881acc0c0c0109010780058232c06a2003d0424801cc021e007f000082604113e09830464824f40fe607f107e2834ec114e07cf03e6820e4118e0107045b8371c06b20203010080794103608c50255837ec10f202db002c80b04078e056d02b98367c0a9a02fb069b8102606060065004240f1e15660f1481acc229c0f9e07f3041c8041c116e0dc704638232c00fe00730000800f410920981044f825f4109e097704328260c11920941049a8250c0fe20fc5069d81f3406b2030f01318030c1b3e03650460808cc074e067f00d180f0411fe05530753815c40ade0ab302a383d1c118503c184a1800f41092098304bb8232410ca097d042782604113e0073003f822dc114e07cf03f9820e41b8e03650460800040fe20fc5069d81f34169e0d3704f3805d40ae103a784a1800f41092098304bb8232410ca097d042782604113e0073003f822dc114e07cf03f9820e41b8e03650460800040fe20fc5069d81f340d4e034703558146c0a1e042f07808118c169e0d3704f3815b40ae2017505608158c0abd0365833d81a9c068e051b076940d66118e000b01a8801fc007a084904bb82194130608c904a0824fc1f9a024b065282304047608c500ffc283c021b067b05764041e118e000b046580d4400fe003d0424825dc10ca0983046482504127e093d0140807ec0186030b018783f3404960ca50460808ec118a0a0f033d80684020d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x6db036a83bcc0e82074305d78313c111e057b05d3830ca003f08310444833ec11ea0d1d04798331c1a2607eb03e28008c003e0d37069d823bc1a1603710688400b607be09d702088106414b6075b02598295414c60c6f03d581b6409de049303d981c240a5207a9056983852005709fd020c8278c08de09d304ec8275c13aa0a5b03ad812cc14aa0a630074825240f0603a105c7800b4006200350015812260faa083f0455833b41a6e0cd9069d8335411de0cff068583a4c1a220a2f04788332c199e0cf7067e80f2612ae00338669833cc19ad002d84a4820c41112089303e2833ec0066002d069b823d41a760d1d0477823cc1a160cc706888344c06e308f106658347c1a420cff04ab8253c19aa) (ReplayFast.packedGroup 2 0x371806c803a40e12079f035981c94016a02cf8426821dc10b2097d002f8022404fe0883007ec0f9c1ddd00e9836d83bcc019e00d104d9825c400ca005f00338252c10b2086903de8217c016a00ab016782ba2004704f5048a81d6c10e6089104458224c112a00fd0006825b4003e0051005f80764016a02d1016581c241132))))
def a16 : List (Nat × Nat) := [(0,0x330098031), (5,0xed06601b409802d), (15,0x6102e816c0a204f024811408602b80d8032017), (17,0x3fc1f20e807203801ac0d406403081820bf05e82e81700b605a028812408a04301e00b003c01b00a4048019), (21,0x1fe0f906082d81520a504c825c10a029), (22,0xff07c830416e0a9052826410a029), (25,0x67506d03580b4056), (30,0x3fc1fa0fb04f027012408a), (44,0x15a02500a805282280d003801b80c005200a), (45,0x1f00c003c81a00c205702080f806e030), (57,0x4001c20de06c03541a00ba04f0248114060), (63,0x4001fe0e106c034017409e0490234114060), (66,0xa003000f206102080f8070030), (97,0x8003c41d00e506802c015a070), (116,0x13609a03fc1f20f707203501840b605a02b814403e01e00e006e0290120058028004), (117,0xb004d81c00b603881840b0057028011c0820370178098040019), (126,0x2000ff07903c41d80e80720308144070), (131,0x4001c20de06b83541a00ba04f024811a08a), (134,0xf106f035c1a00cf06482bc11c04e), (135,0x8003e41e20e506802c015a070), (147,0x1ac0b6057025c05c017), (154,0x8003c41d00d006782c015e070), (162,0xad014105602a011406c01e00e006002f01680a404800a), (186,0xa081c409e0300178080018008), (213,0x4001de0d006082f01600af0500230110040), (230,0xb004d81c00b604001840b0057028011c07c03801b8098040016), (237,0x1ac0b403a01cc0bc05802b815408c03c01c00dc06a024), (240,0x11802b815407002000c8058028008), (245,0xa0813c0920300178080018008), (250,0x8003e41ec0d806a82dc16a078), (255,0x7883781ae0d0067832415e04e), (327,0x8003c41d60d005801e40d2029), (358,0x8003e41ec0e805c01f40ea035), (359,0x4a02000ff07903b01d00e406403081680ae056028807003701a00a4048008), (367,0x8003e41d00d805c01dc0ae037), (372,0x10007c83a01b00b803c01dc0ae037), (384,0x3601820b804c8258128088), (410,0x3601820b804c8258110018), (423,0x6c03301820b804b0220098018), (424,0x11803c815c0700370100064028008), (427,0x17807c01fc0f20760388160070029), (428,0xbc82a00d00380148098048008), (432,0x14006001fc0e204101c00dc060020), (434,0xf1074034019e0c906082e41600af05682200e002e), (436,0xa001f40c204101f00f0070030), (439,0x33017a0ac046822810800c), (440,0x13409404642000ff07e83e41d00e406a03201840bd05c02d81680ae05602a414409903c00f807803801b80a404801900b0050010004), (445,0x6b02180bc05802b814808c02600b0038010007), (457,0x5c02c01520a404401e40d2049), (458,0x3741a80b404a8248108014), (465,0x7f83bc1be0b805b829812c036), (467,0x17807c02000f20760388160070029), (480,0x7f83f41c20de06c0354140060), (483,0x3141680a8052828806a029), (484,0x67506d03580ac03b), (489,0x3841920b804c8258128088), (499,0x3fc1e40f107783901840a2), (502,0xad008a0168034014006), (504,0x8003f41f20e806c02d4152078), (516,0x3f01d80c005a02c015a0a904e021407802c), (536,0x2f20f1077833815e05e028013c08c00e), (537,0x3fc1fa0e106b8354140060), (538,0x3fc1e20e106c033c140060), (541,0x1a80bd0528254124014), (542,0x14006001f408203701800bc040019), (544,0x11802b81540700370100064028008), (546,0xb0038010006102c015c09e020), (551,0x3fc1f20f106b8324170078), (554,0xa0838010006102c015c09e020), (556,0x38010006102c015c09e04101f00f0070030), (557,0x7c83dc1de0ea072030816e0a2), (559,0x7f83e41d00d706082e0132078), (564,0x3f81ee0f206b029c12e076), (566,0x1f20d805c02a414009904a02200f2029), (567,0x1fe0f9074035c1820a904c8250110029), (580,0x6b03081740a204f024811408602b0078024006)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x92d00dec2ba4033b00a304e380272030f004700068029e1172008d813f82372008f0877013f8220a008b08db0245822e200870803013f81fba001f002d001f8295414c604b303c782ce40f1a075b05c9813cc09ee041903d182e3401e2078b00118017414b609fd038281c0c05be06cf036a81d040e7a079f05588033c07d600df007082fbc086e043902158134c0d9a0799064f82a841366065304ff80114016a000f0180828a413ba0947047f8010c130609770777821ba008b09ff0279813dc0fd2085905a1815ec10f60c3907778220a008709150078813dc0f1600cf006d8022414aa0a63025981e3c1672078d0070803040f2e09ff03cc8327c1542025b00ee8037c033a04f50279827f4008e0781002280c04145203b505a1827bc0af2057b054682a14144e05a704a281e4417960543053e81e54008600a7069c834ec1f8a00bd0046821b410e2086f0074c0d9c173d00c184ba802ec105d00bd84c68263c03a1008d8550826cc1b120ed7047b823e4011a09a704d7809a41a6a0d228046c03c4011a0d2504d5809c41a69008d804680a1418720bb1043d4029e000e09010442821e4110600a5814480662011b0ae906ca8001c050a0c39043d4010e1232091b06ba400b6007e0a550531812cc0f1e0b3903c681d6c172604f3027b810640f460b8d007881e2c122a0023002e8296c115a07f903ea820fc1156086b05bf825dc00be08ff0021821fc005a0705038181b6c0d9e06d503a081e7c156200cf055080fac01b600e104d9810e4011200b5005d803a4000e00ab0138809a415d1002d820c81d6c096607a305c68010c10fe002305bf823fc14c6078f05c9813cc10d6005f04bb822ac107e07f9001f829541672078d027b803c40f1607a5048a801740bde05e502ed817a4077a08e10735822ec12da0051001680234014a00bf006c824ac011200bd00678028c013a09bf013b802ac0f4209c7004cc366405d50043853181d6c0f1e0b93027981064096607a305c6821ac00be0977001f829541672078d027b803c40f160915002e8310c08e604d1042981c0c0e1208e502f481b6c0e8208bb00678036c01ba00890645809fc118a08e30020c29e40d4d003f852a8298c0966078f059c81e340eb60b93027a813cc171e041903d182e3401e2091500118017414b6094906d28008400820025001f80074008608ad03ea81fec0fae083f0455833b410d60cd904bb8017c19aa0cff00168310c08e6047102688133c10a6070305de823941d2605e502ed822ec1a7608e1046c8266c1d4e021500a98247c1ab60d5d06a9802540492032100de400b60832075b025981e8c171a07fb052a8298c0f1e0b3904fe802640876002d01808179411c10099820c81d6c096607a305c6821fc14c6078f05c9813cc10d607d703fd822b414aa0b3903c6813d409ee0023002e8296c13fa05db038281c0c060206cf036a81d040e86073d03cf82ac40b360f4102cc82a84016a03eb04ae817d40182043902bd83a8c01d1002d853181d6c0f1e0b93027981064096607a305c6821ac12ee002305bf81fec14aa0b3903c6813d409ee0b8f048a8017414b6043b05de822ec1336002d01f58214c15620aaf038481d040e8600e9013f80224013200a700c383a7c1872017d04628234c0f2601c78538803f6141605828074c3bbc11c5002d846c821fc115608ad06768336419aa0cff041f81f5c0ff607d505f78134c11ca0e93010a80b2c1a7600b507538071c0057015300de4008e0832005d052d81d6c13fa04b3052a8298c13aa09d704ec8274c13c603df01f1811bc005a002b018080f44177a05ef02f28176c0f46078f05c982ce4171e04f503c68008c01d20949001080094003a04888074c12cc14b6005d020c8275413ae09d904e980f7c07c609fd04f1811bc005a0a55001580f44177a030102f7817940bb607a3053181d6c0f1e0b93059c82e3c0f1a00230279813dc11fa00fd0735821fc11c2096d0074403f613fa0a5502598278c005a002b01e88296c00ba041904ea8275c13b209d301ef80f8c08de0bbd0180817bc0bca05db03d18298c0eb6078f05c982ce4171e078d0011803c409ea04f3027b8245407b209e10168803f409b202cd0426821f411020877042c8221412fa099b002f80854091a079d0770821ec0456092d00b180df417160a27024bc29e410f1048d84cd825f4092e08828166c295414c604b304fe8278c005a002b01e881e3c1672075b052d80174083203df01f182ef4060205e502ed81e8c172604f7027981e3413aa09d704ec8274c08de05ef05c78008c05a200fd026c803c40f4a091501ec823f401d203a10006825dc00be0851046d822e411be099b024580b340e1206cd0567812340f3a0497813f80a2c06ce0491860f80222091b08db04cd823741dc208d10115824b402c60bdd03a8819e418d500e9807881e8c122a0419002e8296c00a200bf006c802d401d2037183cf81c2205a300f1048a8274c13b209d704ea823f41266004504b6821040ffa07d9045e822041e5e08db0436834ec00be0ea700b48359c1ada00e9005a80b3e05a20708807ec0f7c14c603d904fe82954096609e30016800ac07a2078f059c81e340eb60c95052d80174083209d504eb8276413a603e3023782ef4060205ef02f28176c0f460b9305c78008c01e204f50279813dc122a08fd01b88251c07420977002f81244105e087503e0821f411020877067d8001411ea0cf506638344c091a00fd004481c2404fe06cf07798220c0caa02ce8246c1234170e0d3b07538124e02d20ec48248c0e8400be0947007881d6c001a00030454820ec19d207d1046d822e419aa0d3d067f8341c09160709007e8036c01aa00a9067b8332c11e20d11068581236045e092b06c14122e00be09770078824540db60edf006d8077401120c4f013f823441dc208dc81d0c2164001a0868807ec03c4122a06b3039280b3c001a0851045c821a412fa0ae7013f803f411b90371807881e340f460915020c8017414b600510046802fc06e1) (ReplayFast.packedGroup 2 0xa63025981e3c1672078d03ad82e4c09e604f7020c81e8c171a00f103c5824540046005d01d0825dc0112018703ce83b840316000d005d8011406e1018b80ee8062c1102087d043b821ec13360163011580604037201d4805dc03c401c200c1048a8036c0742097700448251c01be00bb000380034015608a903e882d84117208d1047f809bc04ee))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xd9005d82eac00a208af042081ff40fb20b77046d822f419c207ff03ed822c4127208ff076b834ec1d4e015306ab402ee01b6000f02f48176c0bca05ef0016800fc14aa) (ReplayFast.packedGroup 0 0xbb8016800fc01e2091500118017414b6))))
def a17 : List (Nat × Nat) := [(7,0x7f83e41b00c105a02a414a09901b80a404c019), (17,0x7f83e41820a9052826410a029), (21,0x15406a01d00b805802a8124028005), (22,0x1fe0f906082a414a09902b00dc052019), (31,0x1fe0f906082a414a09901b80a4032017), (32,0x4001e20ee0740334160070), (33,0xf0064024c0d2029), (34,0x7f83e41ee0e807003581a80c806082d80b005702a00f806e02f0148090032016), (35,0x1e00c805a01a4068029), (70,0x1e00d40348150092029), (76,0x3d80fc07803b81c80d40660320158084022), (82,0x14c06601f40e2050026812808800c), (83,0x1e00d406401a40a8029), (93,0x9b83fc1f20e006a03201820b4054829413205801b80a404c019), (94,0x5581ac07602c015c086016), (96,0x4d016807401e00e0048023), (116,0xb003800fa071030816009a020), (126,0x3b81bc0d0067831810e04e), (206,0x9702b80d603e01800bc04c00e), (222,0x9702b80e4066032010807c0300178098044012007002800c004), (227,0x3b81bc0cf066831810e04e), (359,0x10007c83d81d00b803c01d40aa035), (464,0x1a80b405700b8032015), (584,0x7802000e206c03401400700300148098048008), (585,0x9482180ae04901780a4032007), (587,0xf106882d0098034)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2bd053e8205c100e0dc704098260402060805040a80b340d2202e301ad823fc13ea054b02a982074132a044501538313404ba034d01878098c03460961009d80d1405ea02f900d4804ac139a0275013680c820263076703b181da4059a082703aa820a410260103041080d7403ca07b903db81f8c0fc20d3d068280af414fa081704038371c0ed60a65032482bfc05c6035b00988152c1022081d009581114054e02ba81aec079405b2035704ce8420206b70821040b820a410260abb070d80d560cf6067d0406804bc192202eb81a482b82026308290410808b4104e01e5016c8205c0f7207e304038371c10260981008181f84100a08150166823fc07f602eb05b282074132a0445012e80d34061e02630133804ec192202f5017c804cc0262012b040683c2404ea026d033f8306c068a055304e68073c03520321801d82724164102eb83dc81edc0fc607e1069e834141e0a082701d7827d4104201e5016880af40c920a7d0171c15bc0ae2054702f840b460502099b084083082059b02cd04b6825bc102502cd8411825ac114502cb855e8115c080d02c581e583412057b0ef50795828ac1df101ed80f6836a20547049b074140a260c920a7d02b6407e60fba07df041283bdc12d601f906d8409fe058a0017800b802d203bb0845045a8200c0fbe0f5d045f4074611f2027100ee809fc153201d08142c23ac0232013906438250c1302085704258280c1ce60409051d810fa050706d7036e8091411d9027f854a82a4c152e0d31013f409c61a6208f9013882a5c152a027f813b834941a5a09b1069a409de135a09af069a834a2040f02070141805f204e308f900ee834c403a20d23069382a741d81026f8097804fe03d6013e8108c288c03630a1f00cfc23f406ed018f80d88067c0422018f00d38066e1262019a8134c27bc148e03b4811fc2114116607dd045a834c410020843040181f7c07b203db069c834ec1dae08f7047c807741a4601d1054e82a641a6a09af0693408ae12fa02158491835da03bb09ab04d48269c03b30d31004b834d41a5201d5854c8349203a30d3106958348c135a09b1069a82a6c1a4d01cb847e83dca03930e7107b84071606ba035b02904070e0c9a064b00be40706143e0a1d03b082d02037f099504b6806ce1ae6004880c5c25a41af90187846b806160c3601778505803c202b7003504f980ed20297015b00a5822fc02bb064b0618403ce0eca06c3076382a1c0e6100f182bb8038614e20586806fc161c0bea0a710650403760ea200db8548830ca01b30355062e4035609a20eb28068c0a8c1b0900bb86d280094161100b18014808fc039d00ab84fc827ec16f500a9853181ed417dd0097854d8383a012b0923049082e420113092d06354006e0382001b00e140176124a0045821b83e02007f099b00b18315c189d002d80be8058c11a208d505dd82302001f091700074008e0af605808007c017c12ee00f3014080222001b0a77033a83c5a000b0023020c8017414b6075b02598295414c607a303c781e2c01e20b8d05c982ce4171e04f7027981e34007e002d00068310c07c20473026881c0c0e1205ef02f28176c0bd206db03a08003c000a097104b9820ac105a00cf04be8037401be00970004c24c40145000584a38133c09ea04f3002281ef410be0b7d03df81f9c10c20869047f833ec001200050753823d41a760ccd0684834641a220d13047882e1c1a2e0953067c823ca008b0947036d813dc01e2091504bb8017c008a00cf00048072401b600dd00ee80224017a0065003b8019c012a0d3b03f78010c189e027f077081fd2012b06db005e81b54099e04d1027a83cac189e026f013b8314c1de60ead04d9823dc1c220f11066f806cc057a0dad010a805dc038500678033834e200ef0919048e8025c0f75006784ed81f2c1956092700b48359a00cb07d9067081ffc0fb608b1069c801461dae0d3a8007c295414c604b303c782ce40f1a00f103c5824540832005d0007825dc00be00cf006c8036c01ba0bab002880224117a0855049c809fc012a08e703cd83bba001f08710436821a410c6021504b682eac133601d901298313c0492086701b383b8410dd000d80168298c0eb6078f05c9813cc14aa04b305c782ce40f4609150011810440832005d04fe8003412e2007700328017c16fa000f0033817bc0bca05e901de821b410c60bab04cd8061402fa079300b182ca406f100678531812cc00ba041902088008c0f46075b03c782e4c14aa0b3905c78003412e2005f0007813cc14b607e703f281efc0f7a0d3d06608343419860d1b04308217c19f60859003380194005a003f03c6813d409ee00f103c58245413fa0705038180b7c0d9e06d503a081cf40f3e0ab10550802d407d609b3005f803840872042b02698194c01a20b430055802a40af20d33067c8302c10ca08f3067e8345c19a608f1066b8344419b60dd9069d83a9c12420d5f00a68057c02ba08630693815b414f60bad06714003e14b604f304308217c19f608f50666834641a2607e703df82df40f7a07e5042c813d40eb603a100038000c0bb60d39038281c0c1a760741055880fac085604d3068482e1c1a2209530478833e411e60eda8006c00b4007e0a550531812cc0f1e0b3903c681d6c172604f5027b82e3c01e2078b03d18008c0832005d052d8003c0bde05e502ed817a4017600d500678252c12ea078703d080b8c0e12079f055880fac17de04d3036682a7c030e018b000680024000a07c303f4821d40f820b59069c833ec11fe0d3b047a8361c19ea00b106638254c03730d1305c34062e12ea094b0454821f419d207d103fb81f4c000e00030054833541a720cff0712834ea030f00f100c3821f411b600b5005f82eaa030f00f100c3821dc117a00b5005f82eca030f00f1048a8061c12da0bab04cd802fc038a0253005a82214042a01bf00e58093a030f08af03ec8220416ee0ce103ff81f6c016a08ff076b802fc1a7600510753824e402a60d5e805dc003c0bd205db02f2817bc0175) (ReplayFast.packedGroup 3 0x54905e3816b40b05032184138079405b207b703dc81f8c0fc20807040b82014102a0f21069f83bec10260981008180b341b3e064901b3404c60f6e07b903f181f84100e08170402820541e420d3f077d81da41026098103b18209c02060755041481d9c059a076b041080b6403ca035d009880c8406b60d9f01b3c1a8405ea0309018180c3c02760c910041811140266012b04068207410220403063c40d6e0eaa08290410808b40ec6082700f281ee40f6e07e303f0834f41a0a02bd053e8205c100e0dc703b48204c0ece02cd03b58199c05c60aff052f820341922025d05cd83294088a0ba104cc820741f8a054b074082772064308290410808b4104e01e5016c81ee40f6e07e303f0834f41a0a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd3f03aa820a40ece02cd03b580794045a032101aa82074132a044501538097404c6013b0648804ac101a08110755834dc02e3017106e640d5610520355040940c860ece076303b480b34104e075504148204c0206035d00f2804c40f7207b703f181f841a7a0d05015e829f4102e080706e381dac06420aff050b8297c101a0c91012e81114103a) (ReplayFast.packedGroup 1 0x643080703db81f841a7a0d05015e8371c0ed2081304c081d8c104e01030402820541e42))))
def a18 : List (Nat × Nat) := [(2,0xff07c83041520a504c80dc052019), (4,0x9702b807c03001780a804c00d), (6,0x3fc1e20db067831811c04e), (7,0x4a00f204901b80bc052024), (11,0x13405a01d00aa03c01c00d4048005), (13,0xaa03500b805802a8148088035), (17,0x7703ac1bc0db067831811c04e), (22,0xa403801a80ce06603200d005802b8140092008), (31,0x35819007603401840b0057027812402c008), (34,0x1980bd052823411400c), (40,0x37715a41840a20490108044012), (46,0xcc05e829411a08a), (50,0x7002881080600210088024004), (51,0x15a026e0c8042015c05e02600b0028010004), (59,0x2580ac01e00c004800b), (68,0x33815c06e02f014009e04601f00c005e026), (74,0x2a80d404d02100e80560220090034014006), (75,0x74238b83cc0d4066), (84,0xfd07c83041700ad05482800fa029), (85,0x780264112070), (88,0x15606b01d80b0057027811806e01f), (93,0xf907082e0132088042015c06e017), (104,0x14907301d80d0067027811805e026), (106,0x7e83e41820b805a82c0140040), (108,0x16007001fc0fa06102e01600ae050), (109,0x3ec1dc0de06d833c18c04e), (110,0x2000ff07b03b81bc0db06783180fc04e), (111,0x1f80fa07003781b60d4069033c1940c604701700b404e), (112,0x37819e0cd065031811c04e), (120,0x3781b60cf066831811c04e), (121,0x7e83e41d80db06082f016a07c), (152,0x10107e83c41ac0980308120052018), (159,0x40013c09204101f00f00700300178080018008), (165,0xf9078036018c0a9038015409a045), (173,0x6b02d814e09e04b82480ae037), (174,0x3e41b00c90630310152048), (184,0xa703380dc05e02b814009e007), (187,0x3781b60cf066831810e04e), (194,0x3fc1b60cf066831810e04e), (195,0x7f83c01b60cd063021c0e004e), (197,0x2700c205c02800f006001d00a0038018008), (199,0x52419c0cc03e81780b6050027813408c044), (205,0xa603300b8050026812808800f), (207,0x1880a404a0230110085), (216,0x1a20c40520250110085), (217,0x2600b005001c00c004001900a0038018008), (220,0x2f4164c14409e04e008803c01c), (223,0x2600c205802780e006001900a0038018008), (224,0x3fc1c20dc06d830411a060), (225,0x14807c83a4152058028012408c008), (226,0x6082f81700b005002040fe079), (228,0x11804c01680b0055024811408403a01c008803c0190090028010006), (229,0x8c811006a02900a0030010005), (232,0x1c0c1e0070), (234,0x3a01c5c1d6066), (236,0xe2e0f003901c00d4066), (238,0x3c01d00d806803180e0048), (246,0x8c02600f205702080dc032008), (252,0x56808c03c01300790380154082035), (259,0x14807483200f20500248118032008), (264,0xd10620290128085), (266,0xb0814009a030016808001c008), (277,0xb0814009a02d014808001c008), (287,0x1e00ad05482940e0004), (308,0x1ac0b604b824811e016), (311,0x4001fc09e04902080f00700300178080018008), (312,0x38183c01cc070), (315,0xe2e0f207803a80e0067), (319,0x13405a01e40aa03c01c00d4048005), (321,0x9b03e41ee0f006b82d80e004101c00dc04c016), (322,0xa003f01e00ec06203001680a4044021410007002080e006a020), (324,0x3c41b00c906202a4110048), (337,0x7e83d01760b705a82a4148034), (350,0x164c190048), (354,0x2c915f41b00b80500258110018), (357,0x3bc17e0b6053828810c026), (358,0x700300130021), (360,0x3e01c008003f81e40c205702480e0052020), (369,0x3e01d00e006b03401920c604c02200b0048), (373,0x14107f02000fe07903701840ae03e), (400,0x10107e83c41ae0c204c024811406102b8120052018), (426,0xfe07883bc19e0c004c02000f206102b80e0040018), (430,0x1f00e003f81e40e206102b80e0052020)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2d1041081edc0fc20805040a83c841a7e0efb009d832440266012b040883aac1f1e0d37022e824bc141e081d0119805940496030f01318050e05ea0139819d8068a02630143018180954010f013b002bc0bd400ab033d01254014e0f6e07b903f181f84100e08170402820541e420d3f077d81da41026098103b18209c02060d3d068281d5410520767016681dac0cce02bd06e3829f402620057002a8152400a6013b0648804cc0256080d04088297c141e0eab00d68117413ba03f302018069400c20083012a8092c1736099905d0804e200c30d9f013d82bfa00a7013103dc81edc0fc607e1069e83414057a005502a48015c14fa0807040b82014102a0f21069f83bec0ed2081304c081d8c104e010303aa820a40ece02cd03b58050c04ba005304068297c141e008700d68092c077a01a504ee8018404e9024d86cf8020a00c308ff04068205c0f7207e304038371c080a0de30030406b60476023302c140696102e07b903f18201c0f6e07e1069e83414057a0dc700f88080c1c06081e8043c015400a6080d05078297c0286013103dc81edc0fc607e1069e83414057a0549002b829f4100e08170402820541e420d3f077d81da41026098103b18209c0206076701668199c0eaa099904ce826541f8a029b057f8160c1b3e062100418018413ba0e81072e8181c07a9006184068205c0f7207e304038371c10520eab0202806b200a7025d00a18015400ae013103dc81edc0fc607e1069e83414057a0a7d04038205c100a08150790834fc1df607690409826040ec60827008181d5410520767016681dac0cce012f0126806941332099d04ca83f1400c2023b05cd82e841d0209dd069c8282c00be029b00418021c1b3e0053057f80a7e14c2080a814dc29f414ca0649057f401860a920a7d077d8160c1dfa0a17069b8018415fd01a580a18093404ba07b903db81f8c0fc20d3d068280af414fa0807040b82014102a0f21069f83bec105201a50125808ec1dfa09dd069b80f4400c30061013a409360f7207b703f181f841a7a0d05015e829f4102e080706e382014102a0f21069f83bec03e2020301de8207c1bae0d9f0324814cc010609dd05058017a034b0349012e8050c0f7207b703f181f841a7a0d05015e829f4102e080706e382014102a0f21069f83bec10520233049680a9404960c97019f807c4040603bd01788207c1bae064902998065601020903069c40156026207b903db81f8c0fc20d3d068280af414fa081704038371c100a08150790834fc1df607690409826040ec60827008181d5410520767016681dac103a09950119801541922092d0152806bc04ba0c9700d1806940496024d02a78065403e2020302b983f140127052b040f401560eaa0829040e808cc132a0057009881ee40f6e07e303f0834f41a0a02bd053e8205c100e0dc70402820541e420d3f077d81da41026098103b18209c02060767016681dac0cce080d052f801540286025d012580934077a0ba106cf8192401060093047f8153414120eab02028378c035b0e8504084024e035e09dd069b824a41226029b064b40156101a0a5f03aa820a4103a023304ca8015c026207b903db81f8c0fc20d3d068280af414fa081704038371c100a08150790834fc1df607690409826040ec60827008181d9c059a076b0333804ec0266012b040883c2c13ba0d3704948024c0496024d00f88080c077a0ba1040f8367c0c92053302b98153c00aa01ad05c280a6e034e0195009cc3a041f8900558409826040272080d040b81ee40fc6080706e381edc0fc20805040a83c841a7e0efb07c78020408ba0a11002a8202c09c603e9021f40156190e005506fe4024e103a07b903db81f8c0fc20807040b82014102a0f21069f81d5410520769040981dac1302076304138040c0ece02cd009d804cc00ae012b040883c2c1a6e0929009c8203414be0995069e83414057a0a7d077d83b5c11ee030f012a835dc0642029b019d80a7c052a0aff06cf819240c7e063707c780bec0102046304dd8024c1a5e0429040540c8604aa026303aa820a4103a023304ca804c40f7207b703f181f841a7a0d05015e829f4100e08170402820541e420d3f077d81da41026098103b18209c0206076b033381d9c06ce0e8f013ac367c0c920082802bc04c40f7207b703f181f841a7a0d05015e829f40ed2081303b18209c02060755041481d9c059a076b033381a440d2a0057012e83244101a067f033d80d9a00af0763041381ee40f6e07e303f0834f41a0a02bd053e804c40d2203bd01908205c100e0dc703b48204c130201030402820541dae08f70790834fc0eaa082903b380b340ed606670203827741a72054d02b8815bc0a8e081f02088092c04920ee9011d808cc17420213040e83f140cf6067d0338819ac1416052d040682a84025e0c9104da8050c028e030901a48017c01420057016d80bd40686027501368272c1e21005783db81ee40fc607e104038205c100a08150790834fc1df60811071b81b8407f61051004382b4415b20053002b81cac10160419826d8203a0823081304c0824dc132a081d033d819f41416080d009783244028e009d002fc017c00c70063071b4101e102e07b903f18201c0f6e07e1069e83414057a0dc701e882664132a0fc5040e80f860a5e0a05060240f46102e07b903f18201c0f6e07e1069e83414057a0dc70125809240466081d02a482f1c0ae205c102978207c07970213040d40ef6102e07b903f18201c0f6e07e1069e83414057a0dc700f88080c103e03b582b6815bc06fb053301b8c153413b90367840e808cc132a081703dc81f8c100e07b703f0834f41a0a02bd06e38204c130201030402820541e420d3f0166804ec02720c9100958203410220eab04ee834dc125203670125807c40406081f0299815b206cf081d040b81ee40fc6080703db81f841a7a0d05015e8371c100a08150790834fc1df6026306bb8068c124a054f02b88279c0a5e081b01158202c06b704e3021f40c860262081703dc81f8c0641) (ReplayFast.packedGroup 2 0x28104c081f8c0fc20807040b82014102a0f21069f81ee40f6e01a50406804bc19220147012e80c24049602f5011d808cc0672081d077e83b3c1a6d01a5853e80b34104e0813008180b4410420bd504cd8297c034a025d0125808cc103a027b82a480956141e01ac80d2c205c0f7207e304038371c059a082704098040c1302028104cd82f540262))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x82700a3809740612024b017a808cc05b60339019e820741022067b040683b3c1a6e0a0b071b8017c010703fb00414069614fa02cd04138204c020602d1041082f541336) (ReplayFast.packedGroup 0 0xbf08150790834fc1df6))))
def a19 : List (Nat × Nat) := [(41,0x8083f41e20980308120052018), (42,0x2c00e004001fc0ee06102c014007e020), (43,0x2f016007c038010007f03c81a00c205802800fc070020), (47,0x5042500f807883bc1c00d70648308144098049022810007f03401840b005001c00c0052022010006002400a), (48,0x7e83c41dc0d005801e40d2029), (49,0xd7064823810e03601780a404e018), (65,0x2500b7053821c0d003801800a404c008), (67,0x1780b005001f00e006002000fe07903401840b005002080e0060020), (73,0x19a0c906282600a8018), (152,0x4a41f00e006002000fe07903401840b005002080e0060020), (156,0x29c0ce03f81dc0bc050027811807e00e), (161,0xbc05381f00ce04001fc0f206802f01600a004f02300fc07000e), (202,0x2b404a015008a04201a00700300148034014008), (210,0xf807883b81c00c9060026010007f0308124052018), (214,0x77034019e0c604701fc0c205f), (294,0x12807883a415003801800a404c008), (298,0x77034019e0c605781fc0c205f), (314,0x12807883a419203801800a404c008), (317,0xee06b834019e0c905781fc0c205f), (333,0x1fa0f10770324152070), (335,0xf10588260058018), (429,0x7e83b01600ad052023007a02c), (440,0x6b832418e0c20510248114084), (446,0xd706a832418e0c5061028812408a), (474,0x7403601ae0d506803241840a20490228110048), (478,0xe806b83401300790308164090018), (485,0x19809803081740aa018), (488,0x5801d00e006b834013008504001fc0c20580280120040018), (496,0x3bc1d80e8068033c19a0c90440214098048), (515,0xb003bc1d80e8070035c1a009804282000fe06102c0120040018), (524,0x1fa0bd0568260068018)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x698414808cc132a0f05053281f8c0fc20807040b82014102a0f21069f81ee40f6e02cd06cf819240d22081905ea83c3c04960f9501a68097c10420c1700be834dc02ce0a0901fa840941bc60811074a83a12007300530404829940fc607e104038205c100a08150790834fc0f720755041481edc0ed2081303b18209c0ece02cd03b58203412f20039040e826540466092d00348367c0c92081905ea83c3c0496025f06bb8305c02f609050753401a6101a0829040e80a94125a023304ca8204c12f2012f040483c140f7207b703f181f841a7a0d0504038205c100a08150790834fc059a013d06488051c035e025d01a4802741cc20ca5012580cfc1d1e082100f8807ec05b60d37040f80af4102203af01fd8154c165d003983b48204c101a097903aa820a4025e0053040483c1414ca07e303f08201c102e0805040a83c841a7e07b903db81d8c104e0767016681dac14ee006d06cf804f41922014700a4809740612034900358204405b60069069b8274c141600d3058c80ff413ee008f015480d541cb20f7501a1820840472023b001c4034e083e009f020e400e60f7207b703f181f84100e08170402820541e420d3f069b820a4104e0811016d82034013a00a100678034c126e098b04e580ec4007209d1071482bec04060249017c8085c136e081f05908170404d608188047c29dc0ed60755057f806b41d0d00698493801a4013a0c45015482bfa00d7076b03b48204c101a0767016681d541052076304138014c10120a6500368367c027a0c91012e829dc1e0a07e303f08201c102e0805040a83c841a7e07b903db8199c00d60aff013c80abc194a0821005180ef411f603d1069c401ae1026080d0166820a41922025d00a38367c14ee0979009783c1414ca07e303f08201c102e0805040a83c841a7e07b903db819c40cd602a901aa82084014608fb0493834e4013a006b0047809cc077a0406809ec20241e0a081703dc81f8c100e00f9007680424101e08110048c106c0122041c804fc0fbc0989008f840683c14102e0805040a8201c0f7207b703f181f841a7a0d05076b823dc1e420d3f047d8249c1a72009f004e8300c07c603d906978023c1015006d840681f8c0fc20807040b82014102a0f21069f81ee40f6e013d0787801b2027b0a770029820240f7207b703f181f841a7a0d0503aa820a40ed2081303b18209c0ece02cd03b580af40c92013d0648809740612018300f280ef41041018383b18209c0ed20813002981ee40f6e07e303f0834f41a0a02bd009e820240c920a7707828201c102e0805040a83c841a7e0755041481d9c059a076b033380bd405b602d90408820840a920081047d834e407a2040704ce80a6a00db0a7704068014c10120f0503aa820a40ed2081303b18209c0ece02cd03b58266c17aa006d0324804f41922018d012e80c24194a024b012480bcc1042028102a48060c02c201bb02ba806260b82081e809ec20241e0a081703dc81f8c100e00f9007680424101e0811079383234012303df059e401b60ece0763041382f5413360a7703b48204c101a097903aa820a4025e0053040483c1414ca0817040282054100e07b903db81f8c0fc20d3d068283b5c11ee02cd03b5801b4104202d901168329404ba034d01878097c02760ae1064480bf402f600f9008480a74055202a1014b827341372080f05b982bfc0c720f108036c1d9c0ec6082705ea8266c0ed208130406825e40eaa082900978014c10120f05053281f8c0fc20807040b82014102a0f21069f81ee40f6e02cd03b58024402fa018d012f804ec027a0ca501258092401f200ed00848257c0472022904078204400da00a3869b815540101006d80c483c1411f608ff0493834e407be042100368028c1ade098701d9800de15f600368048c1d9c0ec6082705ea8266c0ed208130406825e40eaa082900978014c10120f05053281f8c0fc20807040b82014102a0f21069f81ee40f6e02cd03b58199c0aae025701258092404720229014080ce401f200ed00bd8203c1022018d00c480204027a092704898257c064a04df064d8028c130e00910090c362c0241025782ab8204c101a0979078281f8c0fc20807040b82014102a0f21069f81ee40f6e025d012b804ec027a00f900768203c102204df0040823ec124e0913069c835dc014603df049280d9a0673055703b381d8c104e0bd504cd829dc0ed208130406825e40eaa082900978014c10120f05053281f8c0fc20807040b82014102a0f21069f81ee40f6e02cd03b58199c050200f9007680424101e08110040823ec124e0913069c80f7c0836069100d68284406720249012e8095c1aee013d00518137c06cf0091019dc10fc1015033983db81ee40fc607e104038205c100a08150790834fc1a720d3d068282e840672021300a78207c071a0376819cc3f1405bb053b02be40a060aae08130406825e4025e0f0503f181f84100e08170402820541e420d3f03dc81edc104e0c9100a380c2405ea02db019c820440102013184938040e1226009c8040c379c1a6d005f81fd80de200a707e303f08201c102e0805040a83c841a7e07b903aa820a40f6e0769040981d8c104e0767016681dac02060981077d8014c0502099b05ea80b4410420131002f80204028e018d012e80c2402fa017b01258092405ea02f3011d808cc037602db016e80ce4067a081d040f820440aae01a1040683b3c1a6e032181d780c0e0b6602fb82cb816d20343067b00d040206133607b703dc81f8c0fc20807040b82014102a0f21069f83bec102609810166804ec1922013300958203410220f8f0178820740466024b012f805f402f60c17004040bc614be01a5833d831e201030efb07c7834dc1d4e1025048583c140101005f81668209c1026010304c080a0413360bd5009880b44104207e303f08201c102e0805040a83c841a7e07b903db8371c034a005f009d832440256080d0408819fc0cf60eab040e834dc04660165049482d2a00bf07b703dc81f8c0fc20807040b8201400bd) (ReplayFast.packedGroup 2 0x31880ddc1dac0ed2081303b380b340eaa0829064882bfc1e16098500d7c04cc02750183840980f7c07b2080f00bdc321c1015014983b581da40eaa012b016d804ec067e098500a3c0a9c15fd008f875580fd401a5006b83dc81edc0fc607e1069e8341403ca006a8036c1ee40f6e07e303f0834f41a0a0ca50125801ae104201fb015e829f40779))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x80f047f83aac190e082101718202c05b20f350702827d40aa203db017c8073c03ae02c100dd819fc0cda0ae101a2839fc03520aa10092800ee1346003b04e481c4c0636) (ReplayFast.packedGroup 0 0x49614fa0149040880fcc083e041d00c18126c13ba))))
def a20 : List (Nat × Nat) := [(27,0x2580b405601d00d803c01c00c005c02400a), (28,0x4041fa0f105702600c2018), (29,0x3f41e609603e01ec0e405302580e806c01e00c005c024006), (41,0x4041fa0f104c0184052018), (47,0x6302dc152096047022010e006), (52,0x2020fe07883a41c00c005782a413008003c818409e018), (53,0x3c41d009803c81840b2018), (54,0x16007883a01c009804001fc0f206102f0140040018), (64,0xad00d7067831816e0a90450220014006), (71,0xf8074035c1920c005802bc152098044021c070028), (72,0x7403081700b705a82c01520a20490228110028), (79,0x7c03001720b60548294130038), (81,0x56806b833c16e0a90450220014006), (105,0x3e01d00c005b02c01520a604c0220070028), (129,0x12e05701b808e03e01800bc01c007), (144,0x2f00f805a01e80e806802c00f007002400a), (146,0x5f82f01560a705002020fe07e83e01e20e807003381920c206002c015e0a9051026012408a04402000fe07903081780b005002781200820380140080030012), (152,0x9702b80dc04701f00c005e007), (158,0x7402c013007902080e4050018), (163,0xfd07883a01a00b003f81c00de04f), (189,0x2800c0056026010004101c00d4040018), (193,0x2800c0054829413008504000e0040018), (196,0x1b20d706482600a8018), (208,0x1e20d706782bc0be047), (210,0x3c419e0be05802bc14c02e), (215,0x14006002fc10007f02080e0060020), (221,0x14008083f41e20ee074034016e0b004c021c070018), (366,0x7603701a00cd0460214098045), (376,0x1e20cf05f02bc14c02e), (381,0x7b03781ae0d5069831812c056), (385,0x3d81bc0d706a831812c056), (400,0x7b03781ae0d506302dc10e056), (413,0x7602f01600a404c0230058018)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd3b03ef82fcc10de07dd04a1824f412760a2705a9810b400020465023381df4097e06fb025382094112e000707ed8356c03fa015f80af80e960ada08be81c6c21bc0fba07df040182004116a08b304218211403a208f7076b834ec1a6e03f5050483a9c11ce0bf301b38209407aa01e700038290c11c6004901bc80dde0a9a01fd045f40d9e149a04bf051b81df406ab0427027d8119203cf082500f380d36000e004881a4c1dac068b065b035240d0e0f8e0833041a8227419de0be3066c83cc419aa0d02819cc33040672033f8516828ac067b0c0b019dc089c1a29033981ea8341c14620ddf06874089e19920cc480d3c089c034d024f81ff80fec10ba097704234069e1282093500d382684049d017380b98157411410325833b82cd206370a25051080ed206330a2f051980f52061f089b044e83404199e0cf7068180c2e12ae0e7c8184c29b414ce0478817ec2274106a07ed03e4800d4108e02f9852e812941b9102f583a481d3c15160a6f051b40bce0e92074f0545818a205b3076f032281c0a006b09f904fd82772004b0025001a82c7204770835061d8221a03af023b00eb40876043a0159045c40b5e14660a2f0164c259412d20ddc8157c155405530617007840a9e14660a2f051a8044e0226011d808e80a9619ee0ed08150c28741e260bc48145c0a2c1cf5029d84f382acc07d5029784868243c019d0295852b81734050303a501e7409e60e520a6903994087602be05310461405860aea016102b74000e00060967010e8047e023e0d788139c1974099607288136c053404cf015f02b84075e1076083d04548327c19d20cd5067f8334411e60cc70689823bc04ce026d051882e1c12a201d68136c23bc04ce08a9064f833a419aa0cff041d820f41d220e93067e828cc19a60ceb0135c3b2c19dd026784548327c19d20cd5067f820ec107a0a2d0515828bc1a160d1104788332c199e0cf7067e8255c19a602578677833aa0477083b041e823bc1a1e0cc50664822a4193e095504a9808ec145a0a2f0605833bc01420cfc811dc253412a6095b041d820f411520c9f06748335419fe0cd104798331c1a260dd90688823c419960ccf067b833f41dc600a186758334a013b009d00508249c17510233820f8102c0835022d8505808a607f60104807cc03e4042f02c901794075e12b208a9064f833a419aa0cff041d820f41e620cfd0669833ac19de01cf851a828cc1d2501a98299814d4168e019984918066203230b790299823420307052b029782d8202fb099100c8806a2027707ef015e81f2c1d510051879f81f7c1006084303ee822cc108a01d1069b823dc00a1006f84b8801ba025f02d7013680bd2021306c705b34041611fe105a807bc280c01db03e5021f401b608ea047d023b401ae0266012f022e401a601ee010504434014e1b3e0279057f400e60ed20767016681dac0eaa076304138204c102a080503f081edc1052080703f181ee4102e0f21069f8014c10120a650782800e400da0a77033d8283c00d60d9f0324801a41032099b05ea83c3c027600f9007680424101e081101f98108407be09dd047f8073c0146025f0410805f4045a0f1901bc8160c1e2e016381d58189a0277076703b581da4059a0763041381d54105200390036801ac1b3e005304048192402c607b903db81f8c0fc20807040b82014102a0f21069f820641e1e0bd504cd801a4141e067b053b829941026066700eb827741a6e0183026e82084042e024b00d0805f4061602f5019e804ec179e097f04058280c06b5021783b481dac0ece02cd00c18204c0eaa0829064881ee40f6e07e303f08201c102e0805040a83c841a7e0819078781d8c104e0bd50507819ec14ee0a65033380c3c04be02f500be80b6c1e32081102c183c5c07e606210178804cc09f2013b05e7828dc12fe04e5050080cea03af082705ea8266c1e0a07e303f08201c102e0805040a83c841a7e07b903db823fc039e030f061080bd4104202db005182042039f0ca50125806ee1042019382aa806b202c707b903db81f8c0fc20807040b82014102a0f21069f820641e1e0bd504cd8063404ba017d06528092c034208208035c00e400da067b053b8014c10120f05053281f8c0fc20807040b82014102a0f21069f81ee40eaa082903db81da410260763041381d9c059a076b009e82bfc133a006b04ee823fc07ea00d30051806ec10420125812e8329200d7099d00358204c10120a65009e8283c0cf60a7703f181f84100e08170402820541e420d3f03dc81edc059a012500c680974194a024b0410806b4034203d102a483c3c0293027900be4049610260985040483c1406c20183040880fcc083d006d801c8014c10120f05053281f8c0fc20807040b82014102a0f21069f81ee40eaa082903db81da410260763041381d9c059a076b033382074132a02330034804f400da025d01a680c3c04c6025f003580494029209dd069b8060c02ca0929020f8106c034603f3026280a9c052a0811057f804ac143e013b04bf836bc1015014983dc81edc0fc607e104038205c100a08150790834fc1e1e0763041381da4102608090532804f4103a0f05069e834140ece02cd03b5823fc07ea0ea7020f8107401a6049b04078321c101603db00a48058c02fa01810139809ac02a6014d00ac8207c1f8a0603053c81ee40f6e07e303f0834f41a0a0fc5040e8205c100a0815040383b5c11ee066700dd819fc0cda06730550826d403520f1100c9815fa02c7016308128208202930809053283c1407ea041f03b48204c0ece02cd03b581d8c104e013d0069810740936080f06438202c07b6081d040b82014102a080703dc81edc0fc607e1069e834141dae08f703aa820a414fa008f00dd820840cfe0673016c8308402c60f3501a2806a404e6026b04e483c42024b0763041381d9c0eaa076903b58014c10120039040e801a400d602cd0414826540466006d01338098c061e034d012e8204c14ca013d078281ee40f6e07e303f0834f41a0a08170403804940579) (ReplayFast.packedGroup 3 0x8f7076b834ec1a6e03f505048098c04a608e7066e8336417e60d3d0528812fc0772038d068381df406f20a35068781a2c0d120cc5046b83324046a0c0b00d1833f40aa6016706724004e130a08430422822d4116601d1047b83abc199608f106888220c01f607dd03ef8200c10020ed7069d83a9c04b20253047380dd41a7a097f042b825e410de098104258250c127e093d01d8828bc146603190685812fc094a0d0703be823a4112e0117000982c9c0e6a0719034181a1c04fe00b504e7802b4154208dd036482f9a076307df0401820040fba0d3d06608074411ee08b50422822cc10860cf101c68335c1bc2033e81d5c0fbc110603dd01298239c10060801045a822cc1086084500e8823dc1dae))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3f5020e8107c07de03db01ee8220c01f603ab002481294112e00130088c0444015b012305e74004e130a0883007d8239c06ea097f042b826041096097904a0824d41286093f049e802b400250049845a82114100607df041282f0c03ce0007046e8238c009201fd02e380c6c117d00ad84a6821bc0fba07df040182004116a08b304218211403a2) (ReplayFast.packedGroup 0 0x4e17e6097f042b825e410de07dd04a1824fc127a0d3707538274c1412))))
def a21 : List (Nat × Nat) := [(1,0x8c82700fa06101a807403200c), (9,0x5680b0850023010107e83c01de0e807003401840c0054828812408a04001c00c205a02080c4050006), (18,0x708324132094044015c06e017), (26,0x1840a204c8248114089), (28,0x2020fd07882600c2018), (36,0x8c03c01d00a104c01c00c203801a8080010005), (40,0x5c01e00c204301fc0f204f01800a4024006), (41,0x7e83c41dc0d005801e40d2049), (52,0xc005b01e4072019), (53,0x7702c015e0a604701fc08203f), (54,0x7a02f016e0b50538290128034), (55,0x49814c06601b00b804e006), (78,0x9702b80e406e033019008403e01800bc05a0260110048014004), (80,0x36319d41a8054), (86,0xa0030010004101e00ec070037), (118,0x7602f016a0b0056823010a02c), (123,0x3b01780b505802b410a02c), (124,0x17807c03d41000790340160082035), (130,0x35c19e0b70530238110087), (132,0x3f41ea0ea073030816a0a2), (136,0xa0030010004101d80e006e035), (137,0x1930afa0ba051027813804101e80b404401e), (142,0x32615f41740a204f027008203d01d00b404401e), (143,0x11904e01f40b8035010007402800c), (146,0xa083800fe079030815c0a0020), (151,0x17807c02000fe0790338160070029), (157,0x190048009002800c004), (164,0x14806401e40e2058028012408c008), (175,0x1e00e806c0340110070026812008a005), (176,0x3a01b00d00648318110045), (177,0xfe070037c1b40d605b825c10e05e), (185,0x18e0c0043813c08e040), (190,0xa703380dc06b02f013c09a046), (193,0xcd064831410c054), (200,0x19c0c906282180a804e), (201,0xee06b834019e08e04381fc0c205f), (204,0xa603300d8050026812808802d), (211,0x58029c0e006701840b60580278118062020), (212,0x5301aa0cc0648314158086036014009a04a), (221,0x3b81a00cf04c023810e07f030817c0ac018), (231,0x1930b260db051027004401e), (235,0x164c1a8054), (267,0x17807c03d41000790340160070035), (270,0xd4062815008a005), (275,0xc405d1), (276,0x35c19e0b70548238110087), (278,0x1ae0cf05b82a4110087), (281,0x3a016e0b00548290110028), (285,0x73030016c0ae053821808002f), (295,0x1800b7053821c080031), (299,0x69d06d03500b4054), (307,0xe8068032418c088026812008a005), (309,0x3639930b260da05d0288138022), (310,0x7403401920c6044013408a005), (313,0x8003f41e80f106e02ec15a07c), (316,0x4001fa0f4076037017607c), (320,0x6c035c14009904a022010e018), (325,0x9602b00fa07101800b404801d), (330,0x3841ae09904a022010e018), (331,0x9b02d80ec03e01c00dc01e007), (334,0x18a0b40560294144024), (336,0x1d80d006683101820ba050824811404c), (338,0xc9857d05d028813c09c01d008803c01c), (339,0x64c2be836c14404101e80b404401e), (340,0x36c1ae0cf066831811c04e), (343,0x36c1ae0cf066823810e04e), (356,0xb7857d04f02700c2021), (363,0x5bc2be836c0c2021), (364,0x7c83d01e20e106c0324170078), (377,0x4001fe0f607703801ac0ce05f02780fc05e), (378,0x4001fe0f607702f815609e04e024811407e), (380,0x2dc15e0a90520264110028), (382,0x30016e0af0520264080028), (388,0x2ec1700b50558290128034), (389,0x19dc1b403b), (391,0x62306d0300174040), (396,0x1c00db0600284130020), (397,0x3a01b00d706a83241840a20508248114048), (402,0x7f83c416e0b0057829811c02e), (412,0x32515f41c00c0051028413003a011008003c01c), (413,0xc405a5051027804401e), (414,0x32516941740a204f00e804401e), (415,0x1928b4a0a204e80e804401e), (417,0x164c1b40c002d010808003a00f004800c004), (418,0x8003f41e20e80680334160070), (420,0x7e83c41d00d006682c0102070), (422,0x11804c01600700350100064010005), (426,0x7f82ec1600af056829811c02e), (435,0x4041e00e006d03001720b005782b41520a60508270132092047022810002e), (443,0x78035c18e08703801840b2019), (454,0x8c04041e00e006d03001720b005682a414209c04001c00700350170080010006), (466,0x7803a01b00d006202200e0048), (472,0x23010107803801b40c005c82c015a0a905082000e005a01d00e006a02e0100078010006)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x20100f8807ec104a08dd0744822fa009f098104c28212c116a080303ef8211417e6094304bf8215c13ba03d9020d8239c1282093f01248092c006208bf0027815b2006300ef04c2825fc10ae084503ef8200c116a09dd050181f74100208b304218074411ee0ed7069d834dc1302084b05f9824d4127e093d00b7800c40ace0e7301df80086104a002107e7400c6130a07dd03ef8200c100208b504598210c108a01d1047b83b5c1a760d3700b7803bc12fe085704ee8280c1a7a0981042582504126a093d00c081584031a0d6f04b180084104a04af05288293411060a37008883abc199608f106888342c1a0e021b046481984177d002f845a8200c0fbe084505f98250c13ba0a03051381f74100208b304218074411ee0ed7069d834dc11ce0941049a824fc127a01dd00fd8092404960049005f806041ade002f00188189411c500bf82ba8013e0a66052f0027400c611c60a03045a8200c0fbe084505f9800c400420b7102da8209415aa03bf0550839cc0a7a05390027c2374042600008024c05a402ca08e305778235a002b001304c28239c06ea08b5040181f7c108a0981042582fcc12fe085704bc821bc12820943049f824f41276041d020f80fbc047e03d901ee8220c11f609dd007d82824002a0379002781df411d20119005f8046c085a0a2701dc820940092000780038354202370465023381182023308e904378282411ce03bb01018027c075e0c7104718045e0d120445046b402fe11ce01dd005b807ec02b2015304648092411ba0605058f4013e130a084503ef8200c116a097f042b826041096094305f98107c07b209dd011f823ec12f2086f05048005406f2041d01f78220c01f603dd00098239c06ea080103ee82504127e093d049d812fc0df6075302538209403ba08ed044b8001c181e01fd00958013c0492024b00a08354417420239008882f3c029a0153008c8045c016b0d8d011140056130a09790437821140fbe0803045a825fc10ae098104258250c17e6041f01ec827741412041d01f78220c01f603dd011f8239c06ea080104598210c03a208f7076b834ec0fba093f049e824ec002a046502308119c11da077d0099812fc0df604a704128225c000e00b505a980004016e0d5105fd83f6c06ee08e2805bc053402bd00b5852280f54003b0a2d028140056130a084503ef8200c116a097f042b826041096094305f98107c07b209dd04fa825e410de0a09020e80fbc110600fb01ee80f6c047e0013047380dd41282093f049e810b4085e042902158289c002a08970253812940efa08e904128012409fa0f0d063880804000e00bf024782aec04920aa105d082b4c08d60b550160802da002b0985045a8200c0fbe084504c08212c17e6094304bc821bc12fe0857020f80f6413ba0a0902168289c0856042902178109c083a03ef0441803ec07ba03db011f8004c11ce0375040081f741a7a0cc100e8823dc11660843049a824fc127a0015022e802d414560a2f0528833c4104a0049066b8050419a60111067e80cfc0252001d06bf808bc046a08e302aa8235a016b09850422822d415760aa10441803ec11f608e701ba8074411ee07df0401820040fba0d3d04bf8215c12f2086f04c08212c1166084304a1824fc127a093b008d828cc12b60a4d067880e34104a0cd700a0802fc000e0cd30088833f406720003008b82f3c1af200b50095808840d7a08ed038c81caa023709f504738200c0fbe03d5051b80f0c097e077d047481ce40e6a0689008d8235c025b01e5022240056130a08b5040181f7c108a0981042582fcc128609790437825fc10ae03d904ee82824085a0a2702148109c13ea03ef0441803ec047e08fb01ed8239c06ea0941049f81144148a048300968140c0e6e0753039d823a4013e0a5101e180efc06ce011b00f281114049208d702c2817f416ca0a8d02bb822fc0002014d01098150c0b4e08dc8009c261411ce0375040182004116a08b304218211403a208f7076b834ec0fbe0981042582fcc0fba0d3d04bf8215c12f2086f049a8250c127e093d012e8094c00260015047d834dc141203f5073281074083e046101f780f6c084e042d02148220c144e00fb00248291414a203c3025f80ee4094a0a3703be80de4112e0737028081cec02220bcf07578045c19960d070478834441a16011b00a7c08bc0053002906c04046e116a084504718156c0b72059305504033e0ab20553046b8059c117d001580098097c130a08e7040182004116a08b304218211403a208f7076b834ec0fbe0981042582fcc12fe085704bc821bc0fba0941049a8250c127e093d069c83a9c047e09d305018106c083e023301fc80fdc112e00ef00918109c0892044b05138012c14a20a4d01df812fc146e0e730474800540a5e053b045f807ec0302016500b78009e1e2e08d6800ac261410860845045a822cc03a208f7047380dd404ba0897007782604109604af0441804441d5e0ccb047883444097e077d038c825fc10ae0a03040181f7c17e603bf07398294412f2086f04a18048c084e0a4d051b80f0c0852080103ee834f4127e093b00008009c0cc6043f03918046c0e3e0bcf00948342c1a0e021b06bd8005411ba05a5029e81aea00970253041282fec004208e30025835a403fa0205045f8153c03b9002784c28225c01de097f042b8280c04b60261012e8239c06ea01d1047b8337419b208b5040181f7c108a0981042582fcc100207dd069e822cc10860935049f82944149a03bf025f812bc146e0e7303be823a41106011107578332c11e20d1100a78009c025200cf06c080b6c05c2061d03a34053e00020cc104a0824ec1a2a0d0b06628341c1992021b06058065c19fa053700a78339200270985040182004116a08b304218211403a208f7076b834ec0fbe0981042582fcc12fe085704bc821bc0fba09430009823ec1a72023f05018107c089a0123822381c8408850013812980974130a08e701ba8200c100208b504598210c108a01d1047b83b5c1a7607df04c08004c1095) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4f00ee800bc009201188027c2604130a084b045a8200c0fbe084505f98250c12fe085704ee80f64083600ef050181f74100208b304218074411ee0ed7069d834dc126a093f049e8013c01f6016f008cc0084077e056b07398055411b9002183ee81f7c10060801045a822cc1086084500e8823dc1dae0d3b0010834da01f708bf029b815b2017f) (ReplayFast.packedGroup 1 0x17c280c017e094305138106c01de07dd0400822cc108601d1047b83b5c1a760d37049a824fc127a))))
def a22 : List (Nat × Nat) := [(3,0x119042011006a02400c8030010005), (9,0x5842020fd07803a01c00d00600168082031), (10,0x4041fa0f007403801a00c00530168082031), (14,0x3f81800bf05b027813a03e), (16,0x78026010c07002c0118070037013008001c008), (19,0x7803b81b60d006302380e004e), (20,0x16104f01780ae03e01b808003e00e), (23,0x2c00ff07e83c01dc0ea07403981c00d806803081800ba05682a41480a20490238114088043021410007903801840b404101b80c4050026), (24,0x1fa0f0073034018e0c005d02e414208604001840be05d02d016009204402080dc062026), (36,0x1fe0f0077034018c08e038012408e007), (37,0x5841e00e8068026010c07003080e006e0260100038010007), (39,0xb003f41e00e807303801b00d006383001740a104302000b405802080dc062026), (90,0x3700f805d02d015009803a00f007002400a), (91,0xf007403601a0088038013408a005), (95,0xf0052023011008503c81c00c2059), (103,0xf0063821c0e0047), (125,0xf007403601a008804281c0090045), (139,0xb003fc1e00ef07002bc10007003081600ae020), (141,0x3fc1600af055029811c02e), (145,0x8083f41600ad055029011802c), (150,0xb00380100079030815c09e020), (167,0x16104f01840ae03e01b808003e00e)]
def s23 := carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits4 (runProg 6 (evenMask 34) (s22,get4 s22 0) p22).1 a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step22 {f : Nat → Bool} (h : Good4 f s22) : Good4 f s23 := splice4 h ok22

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p23 : Prog := ReplayFast.packedGroup 1 0x12602de00488017c2614116a080303ef821141302084b05f98239c13ba097f042b80f64005d
def a23 : List (Nat × Nat) := [(23,0x2c00ff07e83c01dc0ea07403981c00d8068030017408e04302000f205a02080dc062026), (36,0xff07803b81a008e038012408e007)]
def s24 := carry4 6 s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits4 (runProg 6 (evenMask 34) (s23,get4 s23 0) p23).1 a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step23 {f : Nat → Bool} (h : Good4 f s23) : Good4 f s24 := splice4 h ok23

theorem allReplay {f : Nat → Bool} (h : Good4 f s0) : Good4 f s24 := by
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
  have h24 := step23 h23
  exact h24

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<2121 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<2121 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<2121 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<2121 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<2121 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<2121 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<2121 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<2121 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<2121 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<2121 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<2121 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<2121 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<2121 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<2121 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<2121 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<2121 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<2121 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<2121 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<2121 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<2121 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<2121 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<2121 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<2121 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<2121 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<2121 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<2121 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<2121 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<2121 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<2121 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<2121 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<2121 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<2121 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<2121 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<2121 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<2121 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<2121 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<2121 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<2121 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<2121 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<2121 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<2121 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<2121 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<2121 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<2121 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<2121 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<2121 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<2121 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<2121 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<2121 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<2121 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<2121 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<2121 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<2121 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<2121 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<2121 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<2121 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<2121 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<2121 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<2121 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<2121 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<2121 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<2121 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<2121 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<2121 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<2121 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<2121 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<2121 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<2121 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<2121 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<2121 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<2121 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<2121 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<2121 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<2121 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<2121 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<2121 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<2121 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<2121 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<2121 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<2121 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<2121 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<2121 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<2121 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<2121 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<2121 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<2121 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<2121 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<2121 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<2121 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<2121 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<2121 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<2121 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<2121 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<2121 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<2121 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<2121 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<2121 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<2121 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<2121 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<2121 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<2121 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<2121 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<2121 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<2121 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<2121 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<2121 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<2121 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<2121 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<2121 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<2121 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<2121 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<2121 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<2121 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<2121 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<2121 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<2121 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<2121 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<2121 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<2121 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<2121 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<2121 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<2121 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<2121 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<2121 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<2121 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<2121 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<2121 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<2121 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<2121 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<2121 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<2121 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<2121 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<2121 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<2121 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<2121 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<2121 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<2121 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<2121 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<2121 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<2121 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<2121 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<2121 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 64, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<2121 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg143 : ∀ i : Fin 64, outRef (9152+i.val)%2≠0 → outRef (9152+i.val)/2<2121 ∧ newAt (outRef (9152+i.val)/2)=(9152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg144 : ∀ i : Fin 64, outRef (9216+i.val)%2≠0 → outRef (9216+i.val)/2<2121 ∧ newAt (outRef (9216+i.val)/2)=(9216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg145 : ∀ i : Fin 64, outRef (9280+i.val)%2≠0 → outRef (9280+i.val)/2<2121 ∧ newAt (outRef (9280+i.val)/2)=(9280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg146 : ∀ i : Fin 64, outRef (9344+i.val)%2≠0 → outRef (9344+i.val)/2<2121 ∧ newAt (outRef (9344+i.val)/2)=(9344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg147 : ∀ i : Fin 64, outRef (9408+i.val)%2≠0 → outRef (9408+i.val)/2<2121 ∧ newAt (outRef (9408+i.val)/2)=(9408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg148 : ∀ i : Fin 64, outRef (9472+i.val)%2≠0 → outRef (9472+i.val)/2<2121 ∧ newAt (outRef (9472+i.val)/2)=(9472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg149 : ∀ i : Fin 64, outRef (9536+i.val)%2≠0 → outRef (9536+i.val)/2<2121 ∧ newAt (outRef (9536+i.val)/2)=(9536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg150 : ∀ i : Fin 64, outRef (9600+i.val)%2≠0 → outRef (9600+i.val)/2<2121 ∧ newAt (outRef (9600+i.val)/2)=(9600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg151 : ∀ i : Fin 64, outRef (9664+i.val)%2≠0 → outRef (9664+i.val)/2<2121 ∧ newAt (outRef (9664+i.val)/2)=(9664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg152 : ∀ i : Fin 64, outRef (9728+i.val)%2≠0 → outRef (9728+i.val)/2<2121 ∧ newAt (outRef (9728+i.val)/2)=(9728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg153 : ∀ i : Fin 64, outRef (9792+i.val)%2≠0 → outRef (9792+i.val)/2<2121 ∧ newAt (outRef (9792+i.val)/2)=(9792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg154 : ∀ i : Fin 64, outRef (9856+i.val)%2≠0 → outRef (9856+i.val)/2<2121 ∧ newAt (outRef (9856+i.val)/2)=(9856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg155 : ∀ i : Fin 64, outRef (9920+i.val)%2≠0 → outRef (9920+i.val)/2<2121 ∧ newAt (outRef (9920+i.val)/2)=(9920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg156 : ∀ i : Fin 64, outRef (9984+i.val)%2≠0 → outRef (9984+i.val)/2<2121 ∧ newAt (outRef (9984+i.val)/2)=(9984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg157 : ∀ i : Fin 64, outRef (10048+i.val)%2≠0 → outRef (10048+i.val)/2<2121 ∧ newAt (outRef (10048+i.val)/2)=(10048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg158 : ∀ i : Fin 64, outRef (10112+i.val)%2≠0 → outRef (10112+i.val)/2<2121 ∧ newAt (outRef (10112+i.val)/2)=(10112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg159 : ∀ i : Fin 64, outRef (10176+i.val)%2≠0 → outRef (10176+i.val)/2<2121 ∧ newAt (outRef (10176+i.val)/2)=(10176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg160 : ∀ i : Fin 64, outRef (10240+i.val)%2≠0 → outRef (10240+i.val)/2<2121 ∧ newAt (outRef (10240+i.val)/2)=(10240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg161 : ∀ i : Fin 64, outRef (10304+i.val)%2≠0 → outRef (10304+i.val)/2<2121 ∧ newAt (outRef (10304+i.val)/2)=(10304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg162 : ∀ i : Fin 64, outRef (10368+i.val)%2≠0 → outRef (10368+i.val)/2<2121 ∧ newAt (outRef (10368+i.val)/2)=(10368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg163 : ∀ i : Fin 64, outRef (10432+i.val)%2≠0 → outRef (10432+i.val)/2<2121 ∧ newAt (outRef (10432+i.val)/2)=(10432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg164 : ∀ i : Fin 64, outRef (10496+i.val)%2≠0 → outRef (10496+i.val)/2<2121 ∧ newAt (outRef (10496+i.val)/2)=(10496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg165 : ∀ i : Fin 64, outRef (10560+i.val)%2≠0 → outRef (10560+i.val)/2<2121 ∧ newAt (outRef (10560+i.val)/2)=(10560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg166 : ∀ i : Fin 64, outRef (10624+i.val)%2≠0 → outRef (10624+i.val)/2<2121 ∧ newAt (outRef (10624+i.val)/2)=(10624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg167 : ∀ i : Fin 64, outRef (10688+i.val)%2≠0 → outRef (10688+i.val)/2<2121 ∧ newAt (outRef (10688+i.val)/2)=(10688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg168 : ∀ i : Fin 64, outRef (10752+i.val)%2≠0 → outRef (10752+i.val)/2<2121 ∧ newAt (outRef (10752+i.val)/2)=(10752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg169 : ∀ i : Fin 64, outRef (10816+i.val)%2≠0 → outRef (10816+i.val)/2<2121 ∧ newAt (outRef (10816+i.val)/2)=(10816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg170 : ∀ i : Fin 64, outRef (10880+i.val)%2≠0 → outRef (10880+i.val)/2<2121 ∧ newAt (outRef (10880+i.val)/2)=(10880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg171 : ∀ i : Fin 64, outRef (10944+i.val)%2≠0 → outRef (10944+i.val)/2<2121 ∧ newAt (outRef (10944+i.val)/2)=(10944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg172 : ∀ i : Fin 64, outRef (11008+i.val)%2≠0 → outRef (11008+i.val)/2<2121 ∧ newAt (outRef (11008+i.val)/2)=(11008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg173 : ∀ i : Fin 64, outRef (11072+i.val)%2≠0 → outRef (11072+i.val)/2<2121 ∧ newAt (outRef (11072+i.val)/2)=(11072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg174 : ∀ i : Fin 64, outRef (11136+i.val)%2≠0 → outRef (11136+i.val)/2<2121 ∧ newAt (outRef (11136+i.val)/2)=(11136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg175 : ∀ i : Fin 64, outRef (11200+i.val)%2≠0 → outRef (11200+i.val)/2<2121 ∧ newAt (outRef (11200+i.val)/2)=(11200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg176 : ∀ i : Fin 64, outRef (11264+i.val)%2≠0 → outRef (11264+i.val)/2<2121 ∧ newAt (outRef (11264+i.val)/2)=(11264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg177 : ∀ i : Fin 46, outRef (11328+i.val)%2≠0 → outRef (11328+i.val)/2<2121 ∧ newAt (outRef (11328+i.val)/2)=(11328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<11374) : outRef i%2≠0 → outRef i/2<2121 ∧ newAt (outRef i/2)=i := by
  by_cases he0_89 : i<5696
  · by_cases he0_44 : i<2816
    · by_cases he0_22 : i<1408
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
        · by_cases he11_16 : i<1024
          · by_cases he11_13 : i<832
            · by_cases he11_12 : i<768
              · have h := routePg11 ⟨i-704,by omega⟩
                rw [show 704+(i-704)=i by omega] at h
                exact h
              · have h := routePg12 ⟨i-768,by omega⟩
                rw [show 768+(i-768)=i by omega] at h
                exact h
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
          · by_cases he16_19 : i<1216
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
      · by_cases he22_33 : i<2112
        · by_cases he22_27 : i<1728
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
        · by_cases he33_38 : i<2432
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
          · by_cases he38_41 : i<2624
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
    · by_cases he44_66 : i<4224
      · by_cases he44_55 : i<3520
        · by_cases he44_49 : i<3136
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
            · by_cases he52_53 : i<3392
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
        · by_cases he55_60 : i<3840
          · by_cases he55_57 : i<3648
            · by_cases he55_56 : i<3584
              · have h := routePg55 ⟨i-3520,by omega⟩
                rw [show 3520+(i-3520)=i by omega] at h
                exact h
              · have h := routePg56 ⟨i-3584,by omega⟩
                rw [show 3584+(i-3584)=i by omega] at h
                exact h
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
          · by_cases he60_63 : i<4032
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
      · by_cases he66_77 : i<4928
        · by_cases he66_71 : i<4544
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
        · by_cases he77_83 : i<5312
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
  · by_cases he89_133 : i<8512
    · by_cases he89_111 : i<7104
      · by_cases he89_100 : i<6400
        · by_cases he89_94 : i<6016
          · by_cases he89_91 : i<5824
            · by_cases he89_90 : i<5760
              · have h := routePg89 ⟨i-5696,by omega⟩
                rw [show 5696+(i-5696)=i by omega] at h
                exact h
              · have h := routePg90 ⟨i-5760,by omega⟩
                rw [show 5760+(i-5760)=i by omega] at h
                exact h
            · by_cases he91_92 : i<5888
              · have h := routePg91 ⟨i-5824,by omega⟩
                rw [show 5824+(i-5824)=i by omega] at h
                exact h
              · by_cases he92_93 : i<5952
                · have h := routePg92 ⟨i-5888,by omega⟩
                  rw [show 5888+(i-5888)=i by omega] at h
                  exact h
                · have h := routePg93 ⟨i-5952,by omega⟩
                  rw [show 5952+(i-5952)=i by omega] at h
                  exact h
          · by_cases he94_97 : i<6208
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
        · by_cases he100_105 : i<6720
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
          · by_cases he105_108 : i<6912
            · by_cases he105_106 : i<6784
              · have h := routePg105 ⟨i-6720,by omega⟩
                rw [show 6720+(i-6720)=i by omega] at h
                exact h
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
      · by_cases he111_122 : i<7808
        · by_cases he111_116 : i<7424
          · by_cases he111_113 : i<7232
            · by_cases he111_112 : i<7168
              · have h := routePg111 ⟨i-7104,by omega⟩
                rw [show 7104+(i-7104)=i by omega] at h
                exact h
              · have h := routePg112 ⟨i-7168,by omega⟩
                rw [show 7168+(i-7168)=i by omega] at h
                exact h
            · by_cases he113_114 : i<7296
              · have h := routePg113 ⟨i-7232,by omega⟩
                rw [show 7232+(i-7232)=i by omega] at h
                exact h
              · by_cases he114_115 : i<7360
                · have h := routePg114 ⟨i-7296,by omega⟩
                  rw [show 7296+(i-7296)=i by omega] at h
                  exact h
                · have h := routePg115 ⟨i-7360,by omega⟩
                  rw [show 7360+(i-7360)=i by omega] at h
                  exact h
          · by_cases he116_119 : i<7616
            · by_cases he116_117 : i<7488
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
        · by_cases he122_127 : i<8128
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
          · by_cases he127_130 : i<8320
            · by_cases he127_128 : i<8192
              · have h := routePg127 ⟨i-8128,by omega⟩
                rw [show 8128+(i-8128)=i by omega] at h
                exact h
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
    · by_cases he133_155 : i<9920
      · by_cases he133_144 : i<9216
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
          · by_cases he138_141 : i<9024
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
          · by_cases he149_152 : i<9728
            · by_cases he149_150 : i<9600
              · have h := routePg149 ⟨i-9536,by omega⟩
                rw [show 9536+(i-9536)=i by omega] at h
                exact h
              · by_cases he150_151 : i<9664
                · have h := routePg150 ⟨i-9600,by omega⟩
                  rw [show 9600+(i-9600)=i by omega] at h
                  exact h
                · have h := routePg151 ⟨i-9664,by omega⟩
                  rw [show 9664+(i-9664)=i by omega] at h
                  exact h
            · by_cases he152_153 : i<9792
              · have h := routePg152 ⟨i-9728,by omega⟩
                rw [show 9728+(i-9728)=i by omega] at h
                exact h
              · by_cases he153_154 : i<9856
                · have h := routePg153 ⟨i-9792,by omega⟩
                  rw [show 9792+(i-9792)=i by omega] at h
                  exact h
                · have h := routePg154 ⟨i-9856,by omega⟩
                  rw [show 9856+(i-9856)=i by omega] at h
                  exact h
      · by_cases he155_166 : i<10624
        · by_cases he155_160 : i<10240
          · by_cases he155_157 : i<10048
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
          · by_cases he160_163 : i<10432
            · by_cases he160_161 : i<10304
              · have h := routePg160 ⟨i-10240,by omega⟩
                rw [show 10240+(i-10240)=i by omega] at h
                exact h
              · by_cases he161_162 : i<10368
                · have h := routePg161 ⟨i-10304,by omega⟩
                  rw [show 10304+(i-10304)=i by omega] at h
                  exact h
                · have h := routePg162 ⟨i-10368,by omega⟩
                  rw [show 10368+(i-10368)=i by omega] at h
                  exact h
            · by_cases he163_164 : i<10496
              · have h := routePg163 ⟨i-10432,by omega⟩
                rw [show 10432+(i-10432)=i by omega] at h
                exact h
              · by_cases he164_165 : i<10560
                · have h := routePg164 ⟨i-10496,by omega⟩
                  rw [show 10496+(i-10496)=i by omega] at h
                  exact h
                · have h := routePg165 ⟨i-10560,by omega⟩
                  rw [show 10560+(i-10560)=i by omega] at h
                  exact h
        · by_cases he166_172 : i<11008
          · by_cases he166_169 : i<10816
            · by_cases he166_167 : i<10688
              · have h := routePg166 ⟨i-10624,by omega⟩
                rw [show 10624+(i-10624)=i by omega] at h
                exact h
              · by_cases he167_168 : i<10752
                · have h := routePg167 ⟨i-10688,by omega⟩
                  rw [show 10688+(i-10688)=i by omega] at h
                  exact h
                · have h := routePg168 ⟨i-10752,by omega⟩
                  rw [show 10752+(i-10752)=i by omega] at h
                  exact h
            · by_cases he169_170 : i<10880
              · have h := routePg169 ⟨i-10816,by omega⟩
                rw [show 10816+(i-10816)=i by omega] at h
                exact h
              · by_cases he170_171 : i<10944
                · have h := routePg170 ⟨i-10880,by omega⟩
                  rw [show 10880+(i-10880)=i by omega] at h
                  exact h
                · have h := routePg171 ⟨i-10944,by omega⟩
                  rw [show 10944+(i-10944)=i by omega] at h
                  exact h
          · by_cases he172_175 : i<11200
            · by_cases he172_173 : i<11072
              · have h := routePg172 ⟨i-11008,by omega⟩
                rw [show 11008+(i-11008)=i by omega] at h
                exact h
              · by_cases he173_174 : i<11136
                · have h := routePg173 ⟨i-11072,by omega⟩
                  rw [show 11072+(i-11072)=i by omega] at h
                  exact h
                · have h := routePg174 ⟨i-11136,by omega⟩
                  rw [show 11136+(i-11136)=i by omega] at h
                  exact h
            · by_cases he175_176 : i<11264
              · have h := routePg175 ⟨i-11200,by omega⟩
                rw [show 11200+(i-11200)=i by omega] at h
                exact h
              · by_cases he176_177 : i<11328
                · have h := routePg176 ⟨i-11264,by omega⟩
                  rw [show 11264+(i-11264)=i by omega] at h
                  exact h
                · have h := routePg177 ⟨i-11328,by omega⟩
                  rw [show 11328+(i-11328)=i by omega] at h
                  exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<11374 → wantedMask (newAt (0+i.val))=get4 s24 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<11374 → wantedMask (newAt (64+i.val))=get4 s24 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<11374 → wantedMask (newAt (128+i.val))=get4 s24 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<11374 → wantedMask (newAt (192+i.val))=get4 s24 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<11374 → wantedMask (newAt (256+i.val))=get4 s24 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<11374 → wantedMask (newAt (320+i.val))=get4 s24 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<11374 → wantedMask (newAt (384+i.val))=get4 s24 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<11374 → wantedMask (newAt (448+i.val))=get4 s24 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<11374 → wantedMask (newAt (512+i.val))=get4 s24 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<11374 → wantedMask (newAt (576+i.val))=get4 s24 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<11374 → wantedMask (newAt (640+i.val))=get4 s24 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<11374 → wantedMask (newAt (704+i.val))=get4 s24 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<11374 → wantedMask (newAt (768+i.val))=get4 s24 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<11374 → wantedMask (newAt (832+i.val))=get4 s24 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<11374 → wantedMask (newAt (896+i.val))=get4 s24 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<11374 → wantedMask (newAt (960+i.val))=get4 s24 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<11374 → wantedMask (newAt (1024+i.val))=get4 s24 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<11374 → wantedMask (newAt (1088+i.val))=get4 s24 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<11374 → wantedMask (newAt (1152+i.val))=get4 s24 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<11374 → wantedMask (newAt (1216+i.val))=get4 s24 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<11374 → wantedMask (newAt (1280+i.val))=get4 s24 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<11374 → wantedMask (newAt (1344+i.val))=get4 s24 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<11374 → wantedMask (newAt (1408+i.val))=get4 s24 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<11374 → wantedMask (newAt (1472+i.val))=get4 s24 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<11374 → wantedMask (newAt (1536+i.val))=get4 s24 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<11374 → wantedMask (newAt (1600+i.val))=get4 s24 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<11374 → wantedMask (newAt (1664+i.val))=get4 s24 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val)<11374 → wantedMask (newAt (1728+i.val))=get4 s24 (1728+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val)<11374 → wantedMask (newAt (1792+i.val))=get4 s24 (1792+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val)<11374 → wantedMask (newAt (1856+i.val))=get4 s24 (1856+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 64, newAt (1920+i.val)<11374 → wantedMask (newAt (1920+i.val))=get4 s24 (1920+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg31 : ∀ i : Fin 64, newAt (1984+i.val)<11374 → wantedMask (newAt (1984+i.val))=get4 s24 (1984+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg32 : ∀ i : Fin 64, newAt (2048+i.val)<11374 → wantedMask (newAt (2048+i.val))=get4 s24 (2048+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg33 : ∀ i : Fin 9, newAt (2112+i.val)<11374 → wantedMask (newAt (2112+i.val))=get4 s24 (2112+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<2121) : newAt i<11374 → wantedMask (newAt i)=get4 s24 i := by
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
  · by_cases he17_25 : i<1600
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
          · have h := newPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
    · by_cases he25_29 : i<1856
      · by_cases he25_27 : i<1728
        · by_cases he25_26 : i<1664
          · have h := newPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
          · have h := newPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
        · by_cases he27_28 : i<1792
          · have h := newPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
          · have h := newPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
      · by_cases he29_31 : i<1984
        · by_cases he29_30 : i<1920
          · have h := newPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
          · have h := newPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
        · by_cases he31_32 : i<2048
          · have h := newPg31 ⟨i-1984,by omega⟩
            rw [show 1984+(i-1984)=i by omega] at h
            exact h
          · by_cases he32_33 : i<2112
            · have h := newPg32 ⟨i-2048,by omega⟩
              rw [show 2048+(i-2048)=i by omega] at h
              exact h
            · have h := newPg33 ⟨i-2112,by omega⟩
              rw [show 2112+(i-2112)=i by omega] at h
              exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
