import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
  let v : Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then 0x1644585161058d466c58c3880583126849c4656c6542b03700dc83900df904c3b54dfe3b2c1b1098cece0980ec5097cec3b0fc0993844e0a0504e080b902e60ba46d40c3c2fa21c07641d8c86e069887b21dc8760918245091085f217823e1df4778022c08d1ee07791dc4770045c116 else (if page < 2 then 0x5c812e82b910af281d9322b74ad942a8a042a1d06627fd70f2a150652ab9089280583b2aad0875bb16ea418ac99b1a48093a6c8282044884220cef722648982200eeeb262c681c2cdd91cac7141c787881e1c7ac38ec78558286a7580ec97b19c5e6179c61c17e4ee73b6cdce14a8510 else 0xb1b4637197c64818e9cda7335e5bb444548169c5a0167c5a516905a371804a47982d10b26ec6b0f383df0f5ddf9716dcc6731428872e40a2056dc59714acedb38acc6b2e6c9ab1a8c92325ccb032a0c9e57019336784c463130c4b310cc50313cc4531299e767697274ba59e04c29308)) else (if page < 5 then (if page < 4 then 0x3180c5f3154c598b0cbd77d3e1568af5f49854e1507cea2618971d1724a091d2478b8a2caddfb2ca8b87897cb832ca1df62d94b24776cb64850ddd92dd4b2677a21f92dce1f8779cb6184cddd784cac9f212883f23248c887d60bbb1ba14585007c91f747c871e5c7382d5c72b44ac9d else 0x926a4ee93853b7549e05b53d54f1545604e5462051548a05953d24eb5472056545204d90695178142476927534d92a53767d893704dd244d74a5e1643c1e1243be4524521e1143b5143783914290010ee4515144905ad153408d233464d0f896e25a895e3053184c573158c5b3168c54) else (if page < 6 then 0xb1c98f9892591c645d8fb6439904650245b89a2cb3978d7bc62e989662a18b2887d8b98895895629e5e762da22162c659b970a5bb5e461715dad77e5e3a16f5da977d85825be5e3616b901d789859d788859a598b536d35b45accdb286c7155de07c569557b567158e56124539112443 else 0x8f19bfb6f5657d6f9e3c96fce3d395d5bd76fa63cb997dbf58f5a5776fe63db95ee659b626d88b60ad38b466cecb342ca4693da4d69323128c6630f8c76d87b606d18b3aeca3b1ce6e167099b966bd9b78b15a0c92da5c467e22cc92c668265ba68591ee59fb602d36b45ecf5b33aca2))) else (if page < 10 then (if page < 8 then 0xaad17fb607d7fc5ff98c6a4b18c56346aa15b5d6b25ad17a2a2e1447507141e54e154354de8c64a0d2b14a192894e4e8143e90fa645d516a2f7e80a2580992259097a25b8bc1a074bb4a39e8e6a07291a21488dda46e8ed1d347501fc87efa3b87eda3aa8e919943ff6f39bf86f49be3 else (if page < 9 then 0xa9f2ac76975a616982a68a9aaab9a999aa5a9adaa1aaeaa67ab6aa69aae19cc672d9c9a5b1a19a5baa526871a15a95696baa9ea51686ea54aa9aa50686aa53ab29920a521965656a94ea88e947a52ea20a515961aa8e94aa87d964a536a22a519963aada94ca886aa0a526a1eaa7eab7 else 0x870e1bea4c6b43ad02bb38416112842a175a422178a43a907acaab29ae9aba0829a0a7ae85fe57ff9ff4a3328cbacf68cdad99eec7bb9f027bf2b24ad8eb1f7915e847649d6275b5d6878c2b1dac59d04740eb2f723ab17a695b4e6d09c096ffdc0b701eac8a6c1c0c7015c08702aae5)) else (if page < 12 then (if page < 11 then 0xa6f6bed8bda2f48ca232b8cba327ae2232aaf1eb84af72b86af16be58b5e2dfa5d2b758b969788b7a973ade22e1a5d6bb9add2b778b82bb8af6ab76aede27689ea95789d6280a576279a55ab5289f695a89f2959aed6b4e89d295ca556b5189fa95baf0eb50a562bb1af061e886ee1c6 else 0x97d65f9aafa5ffab12bcdb0ca5b396b65aeaab2aab974aab1aefea78957a5669592561961ea83962658cb03aa86963658f93564d293ee4ff940ea7093faa6f9422a75ae3a49292364c0a966a5fadfa43990be430919246691aa469a8aea31ad629ac8e6e3a88e8e39f8e7a3ef8f963ec) else (if page < 13 then 0xafd6b02ac16bf6ac1ebf89d2eb03ac1abf7ac22bf9b0a2b09afeac29b0e272c9c8e7229c8271fabd6735abdabee9cdabef9b6e6d39b4a6e79bb2ae8af9abe7afa6af0b0826789a3268bab86656992e647992a649999266599a6acb99a266f999a66daf52bd6b0465de97665f297daabf else 0xa74dc2e4ab68d71b4a89113225748f5e3d28f223c78efa21079fde7e79d1e056fc9bcf61cd85f538d4bf524515f457515b44010f943b10d443450ce43350cb42cd08b41a103a40e502e40b100d2e74b9b2e68b962e54b932e40b3b2c10a1a28308d11e4a73e9d1e74cac02749ac06b04)))) else (if page < 21 then (if page < 17 then (if page < 15 then 0x51a146640912c63108c402690c5119b087c21e46680004c5c3138be7828d5e75740d3d10d442110445ae1664581101069319fc40515cc69619ac66908c05b5164c1070414439107040b10240f603d02230884269092c24708881240474106041010203dcdc502a6e0cb82edecb79a615 else (if page < 16 then 0xa6e69afa0d282da0968b4a2b68a4a06a8d0a3228c0a06e89ea31e8aca28282ca0928219f3a795593564c967659a965d1ee482120779e647879e0f083c6dcf63c69cf53c664189054e547210e6b720e40439a9c8290063ff901a3fe772df3576a602776ddf2956f9051413d2de4b71008 else 0x927d9db3f718143f4da3368ba97d91310768928b5682055a0a7729dba76a9d9adaabacada6bdbaeaabd9ae56b4cad2eb72adc6b48ae0ab81ad26b6fab6ead9ab5ea7fa876a1ca93ea4ea866a65a992a1aa92a9d1a73e9cca72e9b6a50293fa5a6971a3da8f5a59a856a5de96f9fb2a80)) else (if page < 19 then (if page < 18 then 0x8e616ca267694194b0985264c99492ee2705479ffb4cf64ad25ca8e82f829797d81f64010694249455ce503d21a4ed12a755c205793994429280fa37651dcc5e2d6e80e6d6eba6b941755a552f4a1e427a4524473e8039888928f1260a4ac505914f3e892b00c70fdb60469124c26455 else 0x83c5ecc56546505a3e6998e9a54f6b8926aa1be63a25f89206d7db5b8df9574259462d75bd90d6d8898126597fd3e049485f99d402600989511944489b626f37812aa3f7aa3321d06639581440a75014f50421c56d221c94a017257da452449fdf6ba04c40e510c96b09b48ef93dd813) else (if page < 20 then 0x7850cde3d8e223913dee28c7972e3e869d25f6c3ef33919be606440d5b254450b316d35988fdd6c2c029a6a1b3e8ea674643c56d26304303868839a0eec39c10da9d710c17e071796d198ed8101621ecf606a8651c598120bb28742dc637486813f2945dfbb8d1aa48616042098226d8 else 0x94fa52ea1da99c69423a775c99dd349c34b6a5a5f06d56525454cf6a3a022305690997732a4a24ab927e63b59101661f059715a0d0144624452441e3a6a14924414637425d712e1663754763894de2378a1ee2c17b3967292842cf3f5590f5a9c3650c765eaa73a9cd8b116cf266dba9))) else (if page < 24 then (if page < 22 then 0x299d81e0140dd531c639d6c302fd4ddda4b2a7803d540806f8de4dcc98b03a05e3c0253641f2072558b732925460c6d9073a46537a660c740df4382764c3a9062800a011e3b88ec4acf8b0a40a90318ea0fb03390c345d633e16d60d4e6518ecdefe41c557632f557d217254e959e484 else (if page < 23 then 0x216e69a9bd48d39706661a75a46c75da4cd3634d893610d7f0014002017005b015c054014804c012c04a0120de517185c817085bf16f45be16f05c417005c916ec5cb17285c107c405f965a3f58fe23f78ff0be6705a28cb816e00b7e2df3b7cadeab79ede433f94b88e8a39098ac2ac else 0x84f8ab906d81891498d705f4a18d63de19f980d3f106545b85bfe1398df1aca1b55780165ca982858a140baa1375a987298e467a60214042a20981d09bc85d5a400262b541c0010d4fe1b5c8237599b45b7b5b3d263803275a8ac25cce61098fa7070cd58eba1e830010e03540eacfd6)) else (if page < 26 then (if page < 25 then 0x95a545c9fd9a3909b8af64d99a420659b5d8b562264d6d69f177222768b596765a19692bd635229549f56bdde9a6ccd4848e2826b6ab500355489ed8d11fa6522a8754ca087a0e8c1ba0ca675b4ec02db8d314cc8eda8688eb2385520c16b55b4a8d270033b4bc5ffc92796f64d68ad4 else 0x8e910a79872350a1711226b95b615c158316cc0a9b199253f0e0c5db001009c1fd9af88e394f61a99ac56b1a37da14dae841d1cb76bda3626b9d04b01198f375a65bd0a423a166492d84115ff27be03885c743a899f9afb263e88374c5f160bfa3706bb55738e1e56d16c8cf42b6a39a) else (if page < 27 then 0x5f963d86b70f7e5c4dd5a639d8ee70d4cda97917c091524e29d724ab3485593287a386749e0dc56aa37f760a7577b795a256793bb01843fd94e15c5804234b9c78f9d9c152843e9c3d6194541d98e66c53eb573583e41b84299cee0d5813c7ee4c4d05bce870c8cdca35ea60f98e238c else 0xb83857615dd7c915fcc58a10058a31257c86d70b63970035b16c17cb16bd7da5f6665c311152422216d031210204f5858915f99e44940aad0f2035c16c45b315f45751858ca541295910674c5d8dad0a560fdacd6b0c3ca16743b75efd4b69491047548c3fe5a317e131f9048)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then 0x8209ef27851719bd258d3bd255c416aa4846285725720a2859b4e4c96bd578393388d61758cd42d085de628aab09de186b279c3216a2a431119dc7401b52de16e222713e6f4958588d516cc2e6587a440bd2400116de4803365ef132d4cb051ade16118c5b51eecfb61f5431d3368122 else (if page < 2 then 0x409939c0f1c5d3306af49bd26f498c7160f91eaf49235c95eab9a01a820656a0ef21e151bc2ae0f2a43c79399f28a11e34a5210601afe82510e4f6d52f546d0ce4cd58a6403c6421027910c5ae625831b0e085586c5c3179605a60330292b67111d416d2f49190c5e6170a8135c15659 else 0x169e4adbd26f49713e5608991343673d0cc17d8cd2872863332a408fbd2477f538ef4932ae46b0b64cc5bd243c982945dd7b0d825bd24852633d79b91d2a1ebd26f490ddef49bd245ac539ccec523e4953f8cbf110dde1832faf490f21f889322f49bd267c45f943991f448df33a83a3)) else (if page < 5 then (if page < 4 then 0x9246f49bd2473e95a5fa7331e4af333af490382f491806f49348189d0ab5de46e62b08bd265809fc5f9a80bef49bd243eebd250d9bd25de68fc43f217d560b4ff4997bd25064876ef498bc437221507df4c5280516d806887957580ef4d9351b2f4916acd9a8791fd795a0fd1bd261ff else 0x4be45a195fd05c573163d60c23bd1df044a148dc993df2f49bd26f495a3af49bd26f49bd245bd90d06bc7e12f49593c8b64aa2f4951405fb0bdef49bd25eeebd26f49bd26f4985adb04946622a0dd89865d02f495886f49bd26f49bd257410d2c5f73dec66505d2f49bd2644c10daf49) else (if page < 6 then 0x95b2f49bd253efbd26f49bd26f49bd24d6c335c30cbd24031641ef494015c437bb48bebd26f49bd26f49bd26f4967cef498fca17c1ae9a6959448b517cef49bd26f494c46f49873041d59482f632a91c317703750b69849bd24b4f68ae292bd26f495ee5f2bbd25609bd2517b62785c5 else 0xbd26f49bd26f49bd26f49bd26f49bd26f49bd243ec9ddaf49bd26f49bd26f496cad3f0170cfcd33048bbbd246af0111ddbbd26f49bd264989b8d2fb6e3a16c1796f490e60c3d32f660f17f41c0523af4930f91537615c420240110bd261c6bd2680e18152a61751ef5bd2564e6c8160a))) else (if page < 10 then (if page < 8 then 0xbd26f49bd26f49bd26f4916a661dbd26f498202f49bd26f49acd0a25bd26f4962c629b1791e09bd26f494c4af494756f49bd26f49418af49bd26f49bd26f49bd26f49bd26f49bd263b9bd26f49552037dbd264bfbd26f49bd2667dbd26f49bd26f49bd26f49bd26f4951c66a0bd26f49 else (if page < 9 then 0x7016f49bd26f49bd26f49bd26f49bd26f49bd265f6bd258bcbd26f49bd26f49bd26f49bd26f49260ef49ab7ef49bd26f49bd26f49bd26f49bd26f49668af492366f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49 else 0xbd26f49bd2587392f148d92eaf49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f490b62f49bd26f49bd26f49bd261e0bd26f496eaef49bd26f49bd26f49bd26f49bd269b1bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49a0f6f490dcccb6bd26f49bd26f4955295c8)) else (if page < 12 then (if page < 11 then 0xbd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd260a3bd26f49bd26f49bd26f49bd26f49bd240271a829ae0f7002fbd26f49bd26f49bd26f49bd26f49bd26f49bd2653fbd26f49bd26f49bd26f49bd26f491766f49bd26f49bd26f49bd26f49bd26f49 else 0xbd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49913af49bd26f49bd25e47bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f4958ca3b8bd26f49bd26f49bd26f49bd26f4995def49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49) else (if page < 13 then 0xbd26f49bd26f49bd26f49930ef49bd26f49bd26f49bd26f49bd26f49bd26f499f3af49bd26f49bd26f49bd26f4917e6f49bd26f49bd26f49bd26f49bd242febd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd245fabd26f49bd26f49bd26f49bd25898bd26f49022af49 else 0xbd26f49bd26f49bd26f49bd26f49bd26f49bd26f491760600bd26f49bd26f49bd24a18bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd25fae8fd69b2bd26f49a184025bd26f49bd26f49bd26f49bd257debd25524)))) else (if page < 21 then (if page < 17 then (if page < 15 then 0xbd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49 else (if page < 16 then 0xbd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f499116f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49566ef49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49 else 0xbd26f49bd26f49bd25313bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49)) else (if page < 19 then (if page < 18 then 0xbd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49 else 0xbd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49) else (if page < 20 then 0xbd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f490c02f49bd26f49bd24d92bd26f490bf6f49bd26f49bd26f49bd26f49bd26f49bd26f49635ef49 else 0xbd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49))) else (if page < 24 then (if page < 22 then 0xbd26f4977c2f49bd26f49bd267c3bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f4917d2f49bd26f49bd26f49bd26f490c06f49bd26f49bd26f49 else (if page < 23 then 0xbd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd25131bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49 else 0xbd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49)) else (if page < 26 then (if page < 25 then 0xbd26f49bd2636bbd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd25848bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49 else 0xbd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f491322f49bd26f49bd26f49bd26f49bd26f49bd247ce) else (if page < 27 then 0xbd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49 else 0xbd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49bd26f49)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then (0x1b407a02d006ed016809401be80b404a00dda02d0158037680f405a02bf405a02b006ed01680ac04b680ac04a00d9502a80d403a01600ac04400a9502a80d403a01700ac04400ad602f01680ae52119f206901c80a65006801c00c00520260120022500a801c00c00520260120022500a803400e00600290130022500a803400e00600290120023480e4062029a903480a404fa4052027012f2037014809e4c0a603300d8050027011001b7017809c00f9c06e029013ee029013801f380bc052027bc052027003ee02f014809e4a1159202900c80340160094044004ca0350148097280b4052025b4052025002ea02d01480963005801c008003201600a00223009801c008003201600a00223009802c008003201600a00223009802c00e004001900b00523009802c00e004001900b00223009802c00e004001900a0022640b201900bcc806402e015b201900b8056c815c0320178b02580ac03600c005c0240069702b807c02f2e03700f805eb80dc03e0179700f805c00f5c03e017003ee01f00b801eb807c032017dc03e01900bfc032017003cc8254032015b205500c80562809402a007003001500900122809402a00d00380150090012540aa03500aca81540320159501a806402b5406a01900ad500c805400ba806402a005,0xee10eb30e850e580e2a0dfc0dcf0da10d740d100cac0c7e0c680c3a0bd60b720b0e0aaa0a7c0a4d0a1f09f2098e09610933090608d808ab087e0868080407d607a8077b074e06ea0686062205be055a04f604c70498046a043c03d803a9037a034c031d02ef02c202940267023b020c01de017a011600e700b80089005b002d0000) else (if page < 2 then (0xfa04101e80d6080f406a02db903c80e40337207901c80a7c80e4052019b903c81040737204101c8067c8104072019f204101c80a6080e4052019f203901a8067c80e406a029e406a02900cf902080e406b0407203500cc101c80d40537203901b8066e4072037014f20370148067c81040720378203901b8066080e406e029b901c80dc06be407203701af203701a80a66e1299b84666c0b601f00e006e032013005a6c0b603b00f8070037019009a6c0b603b00f8070037019005a6c0b603b00f8070037013005adc06e02700bf701b809c02fdc07e037013db80dc066017ee037019805f7019809c02ff80dc0660279a84a66a1199a02d007803801a80c80480149a02d00e803c01c00d40640249a02d00e803c01c00d40640149a02d00e803c01a80c80480149a02d00e803c01c00d4048014ea0350128057d01a809402bd406a03300af501a80cc04ba80cc04a015ea03d01a80ce640b203900e806c033011004b980dc06a0339784a65e1199701b807c03001780a804c00e9702b807c03001780a804c00e9702b80dc03e01800bc05400e9702b80dc03e01800bc04c00ede03f017809f780bc0560279602b00d803c01800b40540249602b00d803c01800b405400c9602b00d803c01800b404800c,0xe880e5a0e2c0dfd0dce0da00d710d420d140ce60cb80c8a0c5c0c2f0c010bd30ba50b760b470b1a0aec0abe0a900a610a330a0609f009da0976091208ae084a081b07ed07bf079007620735070806f206dc0678061405b0054c04e804ba048d045f0431040403d603720344032e031802b4025001ec0188015a012c00c800640000) else (0xa784669c0ce02f014009e04a023003a9c0ce03701780a004f025003a9c0ce03701780a004f023003a9c0ce037017809e04a023003b7817c09e047be04f025811f7814409e04ba68506980cc03601700a004d02200336817409a00dda04d0228036e813408a00dcd026812c01bb409a04b006dd026812c01b7409a04b022d2819406a02d01300960420056581ac09e04ba4850692129a48466900c803401400920460220022900c803401600a00490230022900c803401600a00490220023240d2059024e902c812408b92059024811f48164092047c7027811c00f5c09e049023d1018806402a013008a04200255024811400b940aa049022d5026812408b4109bd0426b41097d0425b41094d0423340040010407c03c01c00c004140060010407c03c01c00c004140060020008203e01e00c004140060020008203e01c00c004140060020008203c01c00c00418208102080c70410204101ce0820408203dfe03f017807efc07e03700fff01f80dc03ff80dc05e01fbf02080fc03ffc08203f00fc101f80bc03f0407e03700fe082f408203d8103e810407b7a07d01e80d7e80f406a02dbd03e810407b7a04101e80b7e810407a02d,0xdb00d9a0d360cd20c6e0c0a0bdc0bae0b800b6a0b060ad80aaa0a7c0a4d0a1f09f109c3095f0930091a090408ee088a082607c2079307650736070806d906ab0647061905eb05bd05a70591057b0565054f053904d50471040d03a90345031602e702b8028a025b022d020001d101a301750147011800e900ba008c005d002e0000))) else (if page < 5 then (if page < 4 then (0x1be06102f807ff81840be01fc205f027807f0817c0ae01fe106e81840bb5c06e01f00ba05a02a0130039ba07d02e8137740fa05d02aee81f40c205dfa06102e8137740c205d02afd03081740ab840ba055026f083640c20598103c81840b35806c01e00c005902b01500915806c01e00c005902b01500315806c01e00b205602a01200315806c01e00c005902a0120031b207902c8067640b204900cec81e40b2049f20590248067640c205900cec81e40c2059f206102c806708164092019f206102c8127c81640aa019b20550248067c81640aa049c205902a8067c81840b2055c205902a8127c81640ae019b20570248067c81640ae049d903081640af840b205700cf903081640af840b2057024d902b8154033e40b205702ad902b8154093840b205702ad5c2535606b01d80bc05802b814802d5606b01d80bc05802b811802dae05902b805fb81640ae017ee05f02c815fb81640ae053aa8467c81d40b2055c205d02c8157a815408a015ea05d02a8056e815408a015ea05d02a8117a81540a6045ea05d02a814ee81540a6045a785069e129,0xca90c7a0c4c0c1e0bf00bc10b5d0b2e0aff0ad00aa20a730a450a1709e809b9095508f1088d082907fa07cb079c076e073f071006e206b406860658062a05fc05ce05a005720544051604e804b9048b045d042f040103d303a50377036102fd0299026a023c020e01e001ca019c016e0140011200e400b60088005a002c00160000) else (0xf103881bc0dbe20ef03881be040fe071037db81dc07e03781a80cc04e0177781fc0de02fef03f81bc09ffc0de04f017ef033813c05ffc0de067017ff037819c09ffc0de06b017ff03781ac09fde07103780bfbc0e206f027f1037813c05fde07f03881bff81c40de02ffe071037813f881bc0ce02fe206f033813ff81c40de067e206f03580bf881bc0d604ffe07103781ae040fa071036f1036813405bda07d03881b7e81c40da02dfa0710368137881b40ca02dfa06d03580b6040f2071034da01d007803801a40cc0640247481e40d2049f206902480a7a40e2069024f10348124053d207903881a7c81c40d2029f2071034812748194092029f206903280a7c81a40ca049e206903280a7c81c40d2065d206702480a7c81a40ce029e206903380a7c81c40d2067b08506c008003081780b80580280082c00e004001840bc05c0280082c00e004001840bc0580280082c00e004001840b80580280083840c205f02cc081840be059c205f02e8166040fe06102fef81fc0be01fdf02f813c03ffc0be04f00fef817c0ae01ffe05f02b807ef815c09e01f,0xcc00c910c620c330bcf0ba00b710b430b150ae70ab90a8b0a5d0a2e09ff09d109a209740946091808ea08bc088e08600832080307d507a60778074a071c06ee06bf065b062c05fe05cf05a105720544051604e804ba048c045e0430040203d403a60378036202fe029a023601d201a301740146011700e800b9008b005c002e0000)) else (if page < 6 then (0x5e42337804001e40ec07403401600717807c02000f207603a01a00b17807c02000f207603a01a00717807c02000f207603a01600717807c01e40ec07403401600717807c02000f207603401600717807c02000f207403401600710207902c80e6040f2075034f903b81d40b377095c081fc0f2077bb03d80f007703901980ac036f703f81dc06ffc0ee05701bff03b819c06ffc0ee07301bff03b81cc0afee07903b80dfdc0f207702bf903b815c06fe40ee06701bfb81fc0f2077fe07903b80dff81e40ee057f207703980dff81e40ee073f907a81e40eb0207d03c81d7d40fa07501afa81f40ea055fa07502a80d7e81d40ca035f503c81d406bea07903a8157c81d40aa035f207503280d7c81d40ca055f503e81e40ebf40f207501afd03c81d40abf40f2075032fd03a81cc06bf40ea07302af903a81cc06be40ea07302afd03c81d40e7710a7dc4293710a0dc425f71094dc42337004001c40dc06c03401400617007802000e206e03601a00a17007802000e206e03601a00617007801c40dc06c03401400617007802000e206e03601400617007802000e206e03401400617007802000e206c0340140061e208103881a7c40e206f034c081c40de069,0xdfb0de50d810d1d0cb90c550bf10b8d0b290afa0acb0a9d0a870a5809f409c509970969093b090d08de08af08810853082407f607c8079a076c073d070e06df06b006820654062505f605c8059a056c053d050f04e104b304850457042903fb03cd03b703a1038b0375035f034902e50281021d01b9015500f1008d005e002f0000) else (0x10207903881860208103e8106040fa061020c0410207d038c081f40e20418103e81c40c30207d03c8106040fa079030c081f40f20718103f81840830207f0388106040fe071030c0410207f03cc081fc0f20418103f81e40c30207f03c81c6040fe07d020c081fc0fa0618103f81f40e30207f03e81e6fe17dbf85e6fe171bf8526fe141bf84d6fe12fbf84a6fc0fe04001fc0f407602f00fafc0fe04001fc0f406e02f00fafc0fe04001fc0ec06e02f00fbfc0fe06f02fff81fc0ee05ffe077037817ffc10207f02fdf42f37d0b8df42837d09adf42537d08cc041fa08103edf01f808003e81e80e806c01e5f01f808003e81e80d805c01e5f01f807d03d01d00d805c01e5f01f808003e81d00d805c01e7d03a81b40bbfa08103e80f7f410207d036fe82040fa075fa07b02e80f7e81ec0ea05dfa07b03a81b6040fe07d03dde81f407c03d81c80d405a01d7d81fc0fa07bfe07d03d81aff81f40f6073bc85c6f2149bc8506f2137bc84bef2129,0xb710b420b120ae30ab30a840a550a2609f709c80999096a093b090b08dc08ad087e084f082007f107c207ac07960780076a0754073e0728071206ae064a05e605b70588055a052b051504ff04e904d304bd04a70477041303af034b02e702b9028a025b022c01fe01d001a20173010f00e000b20084006e00580042002c00160000)))) else (if page < 10 then (if page < 8 then (0x6082fc1720b7be05c02dc1640a604b00dbd817c0b805b82c814c036f605c02dc1640a604b00dbd817c0b7059029812c036bf05b825c06fee0bf05b825ee416e09701bdf82e416e037c105e82e416be80bc05c02d41640a401a7a02e016a0b20520250069e80bc05a82c814809401a5e82e416a035ee05f02c015e0aa053023bb817c0b005782a814c02eee05802bc1540a604700bbb817c0af055029811c02eef057823c05fde0bf05780befc15e08f017f782fc15e08fbc05802b41540a404600b3b01780b005682a814802cec05802b41540a404600b3b01780ad055029011802ced05e82b405bd00b805802a414c0a40445c02c01520a60520220051d00b005482981480880147482e4152029b90548224053b80bc050027412808c00e6c02e014009904b0250111b00a004c825812808800c6c02e014009904b0250031b00b804c825812808800c6c02e014009904b0220031b00b8050026412808800c6c82e4132019b904c82541133209704480676413209704adc826412e0959904b8254113720b704c825f5816c09e04b824810c016d705b825c02fae0b704c825ee416a09904ada02701300950490210029a80b404e025412408400a6a82d412a015d504c825402baa0b504c82567413209500aea8274132095b504e826412b9c0ae04f023c1140860076402a013008904302100110207103081060208103c8106040f2061020c081e40e2041,0x105310240fce0f780f220ecc0e9d0e6e0e3f0e100de10d8b0d350cdf0cb00c5a0c040bae0b580b290afa0acb0a9c0a4609f0099a0944091508bf0869081307e407b5075f070906b3065d060705b1055b052c04fd04ce049f04700441041203bc038d035e032f02d902830254022501f601c701980169011300bd008e005e002f0000) else (if page < 9 then (0x30417e0bd058e082fc17a0b9c005f82e816c0ae04f00fbf81800bf05d02d813c03efe06002fc1740ae04f00fbfc17e0b7057ff82fc1760afff05f82ec16f7e0bb05b82bffc1820bf01fff830417e0afc105f82dc07ffe0c105f82df0417e0b7057ff830417e0bbc105f82ec15f820bf05d82dff01800bd05d02d013803cfc06002f41740ac04e00f3f017a0ba05a02b013803cfd05e82b413bfa0bd05a80f7f417a0b504efe82f416a0adfd06082f407b820bd05680f7f41820bd056e082f415a09dfd06082f416b820bd05a82b7f417a0bb01efe82f41760adfd05e82ec16b7a0bb05a82b70417a0bb01ee082f41760ad8083e41820b9f806002e41680a804c00e3e41720a904cfc8304172039c105c8264073f20c105c8267e41820b9054e082e4152099f905c82d4133f20b905a82a6e416a0a904ce082e416a039f906082e416b820b905a8267041720b5054fc82e416e039f905c82dc133f20b905b82a6e416e0a904ce082e416e039f906082e416f820b905b8267041720b7054fc82e416e0b5b905b82d4133720b705a82a7041720b705afc83dc1720b7,0xcd20ca30c740c1e0bc80b720b430b140ae50ab60a870a580a2909fa09cb099c096d093e08e80892083c080d07de07af07800751072206f306c4069506660637060805d905aa057b054c051c04c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x3d81bc0d806b831812c056f606f035c1a40c604b015b7c1ae0c704bfb837c1ae0c7f706b834c18fc20dd06c8357701b00d50690310128054f406e03601aa0d204a0153d01b80d806a8310128054d506282540abea0d50628257741aa09502afa83741aa095dd06a831412bea0dd06a8317d41b20d5062fa83741aa0d3d906b83541a7e40da06a034c1840920297903681ac0d306102480a5b60d706a834f781a00cf065031811c04eee06f034019e0ca047013bb81bc0d0067831811c04eef067831c11fbe0cf063823fbc1be0cf063ef833c19608fef06f833c197b80d0066832818808c02676034019a0ca0620230099d80dc068033419408c0267603701a00cd0620230099da0dd0668317b41ba0cd065ee83341960c5ea06d03381960c2045012b6c19a0cb025f403601a00c90630310091b00d006483181880880247403601a00c90630220091d00d8068032418808802474832418a049e906c832418bd20c906383175c1920c7023e7832418e047d7067832418f9a0c906281175419a0c9062c001820be05e02e01600a080030417c0bc05802800810006082f01700b00500102020c105c8107041720a1020c041820bd020e082f417204180830417a0b9c105e82e41430106082fc083820bf05881070417e0b9020e082fc17a04180830417e0bd,0xf220ecc0e760e470e180de90dba0d640d0e0cb80c890c5a0c2b0bfc0bcd0b9e0b6f0b400b110abb0a650a3609e0098a0934090508d608a70878084907f3079d074706f106c206930664060e05df0589053304dd04870458042903fa03cb039c036d033e030f02b80261020a01da01ab017b014c011c00ed00bd008e005f00300000))) else (if page < 12 then (if page < 11 then (0x1c20df06e8286020ff070837ff81c00df06d033813c05efe06f83681ac0ce04f017bfc1be0cf02fff837c1ae05fff070837c0bfc20df067817ffc1c20df067f0837c1ae05fff070837c1afc20df06b833ffc1c20df06df0837c1b60cfe106f836c1af0107e83841bbba0cd04e8177f41ba0cd02efe837419a09dfd06e835419bfa0e106e8177f41c20dd04ef0837419a05de106e833413bfa0e106e8337841ba0d502ef083741aa09dfd07083741abc20dd06a8337f41ba0db066ee836c1aa05dfd06e836c1abfa0e106e836f841ba0db066f083741b60d5f906c82640b3f20d90648167e41b20c904cf08364132059f907083640b3f20e106c8267841b20c902cf08364192099f90708364193f20d906a8167e41b20d504cf083641aa059e106c8354133f20e106c8357841b20d5064ec835c132059f906c835c133b20d70648267e41b20d7064f083641ae059e106c835c133f20e106c835f841b20d7064ec835c1aa099e106c835c1abc20df06c835fd81bc0d806b834818c056de06c035c1a40c604b015bd81bc0d806b834812c056,0xc850c560c260bd00b7a0b4b0b1c0aed0abe0a8f0a600a310a0209d309a409750945091608e708b80889085a082b07fc07cd079e076f0740071106e206b306840655062605f705c80599056a053b050c04dd04ae047f0450042103f203c3039403650336030702d802a9027a024b021c01ed01be018f01600131010200ac00560000) else (0x3e41ee0b703bfc83dc1ae077f907b835c16ffe0f907b81dffc1f20f705bff83e41ee0d78083f41f20f5fc07c03d41e40e406a01d3e01ea0f20720350168074fc07a83c81c80d405a01d3f41ea0d505afc83d41aa0b5fd07c83d40ebfa0f907a82d7f41f20f506ac001e20ee07603a01a00b0f107703b01d00d005801c2000f107703b01a00b00384001e20ee07403401600708003c41d80e806802c00e10107882c40e30107883a4163e20ed06881c7c41da0e9038c041e20ed074c041e20ef058f883bc1d2071f107783b40e3fc0f007783a81cc0ae0377f03bc1d40e606702b80ddde0cf05781bffc1de0af037ff83bc19e06fff077833c15fe20ef05781bfc41de0cf057ff83c41de06fff07883bc15ffe0f1077833ff01e00ed075039019806cfc07803b41d40e405601b3c41da0ad036f883b419a0adfd07883b415bfa0f10768337e01e00e90730390190068f007483981c80c805401a3e01d20e60720320150068e906482a40d3f20e905481a7e41d20c9034f883a4192069f10748324153f20f107482a7e41e20e9064c001c20de06e03601a00a0e106f03701b00d00500182000e106f03701b00a00304001c20de06e03401400608003841bc0d806802800c10007083701b00d00500182020e106e8187841be0a1030f0837c1b2061,0xf020ed30ea40e750e460e170de80db80d620d0c0cb60c870c580c290bfa0bcb0b740b1e0ac70a700a1909e909b9098a095b092b08fb08cc089d084707f107c2079307640735070606d706a80679064a05f4059e056f0540051104e2048c043603e003b103820353032402f502c60297024001ea0193013c00e5008e005e002f0000)) else (if page < 13 then (0x10107c83c41c30107e83841830107e83c41830107e83c41c30107e83e41830107e83e41c30107f83041030107f83841830107f83c41830107f83c41c30107f83e41830107f83e41c30107f83e41e30107f83f41830107f83f41c30107f83f41e30107f83f41f30007f83e81ec0ee06f01fa000ff07d03d81dc0be03f4001fe0fa07b037817c07e8003fc1f40ee06f02f80fd0007f83d81dc0de05f01fbfc1de0df05fff83dc1be07fff07b837c17ffe0f7077837ffc1f60df03fff83ec1de0df8003f41f40f407603700f90007e83e81d80dc05e01f2000fd07a03b01b80bc03e7e83b417a07dfd07a83740fbfa0f506e82f7f41ea0ed06efe83ec1da0ddfd07d83d41bb0107e83ec17b0107e83ec1dbf80fb07903a81b40ba03d7f83ec17607bfd07d82ec0f7fe0fd07d82ee000f907b03d01d00d803c4001f20f607a0360170078f907b03d01d00d805c01e2000f907b03a01b00b803c4001f20f40740360170078f906c82e40f3f20e905c81e7e41d20d903cfc83a41b20b98083e41720798083e41d2079f907a82e40f3f20f507481e7e41ee0e906cfc83dc1ea0d9f907b83d41d3fc0f807b83c81cc0d603b7f03dc1e40e606b02d80edee0d705b81dffc1ee0b703bff83dc1ae0b7,0xe510e210df10dc10d910d610d310d010cd10ca10c710c410c110be10bb10b810b510b210aca0a730a1c09c5096e093f091008e108b20883085407fd07a6074f072006f106c2069306640635060505d5057f0550052104f2049b044403ee03970340031102e202b302840254022401f501c601970168013900e3008d005e002f0000) else (0x1860a3a3021d6028c05946093a3009d1822e8c017f60f907881ec0f2071ff07c83840fe079030fd83e41c207b03c8187ec1e20e103d81c40c3f20f107081e40e2061f107683840e206d030f883841ae071030815ff41e20cb03e81c4097f60f106581ec0e204bf9070832c0f2061025f7838419206f0308127ec1f20c103d81e4083e20e106081c40c2041e106482dc0c204901bf0830416e06102080dfd41960af03a812c05fc20c1057818408202ff105b82bc0e2037017fe83c415207d03880a7e41e20a903c81c4053ea0f105481d40e2029e106582a40c204b014fc832415207902480a7841920a90308124053f20c105481e4082029f106082a40e2041014f0830415206102080a77c1820a902f8104053b20c10548164082029c105e82a408203d014e082dc15204101b80a70416a0a902080d4053c20af054818405e029d905782a40b202f014e082bc15204101780a6dc15e0a901b80bc053820ad054810405a029ff07082640fe06100cfd838413207b0308067e41c209903c8184033e20e104c81c40c2019ef07082640de06100cf483841320690308067dc1be09903b817c033c20cb04c8184096019e106082640c204100cf082a413206101480670415209902080a4033f20f104b81e40e2017c1054825408202900ac041f80f807803801800808083841820818083c41c20818083c41c20c18083e41820818083e41c20c18083e41e20c1,0x10591044102f100d0ff80fe30fce0fb90f700f270ede0e950e4c0e030dba0d710d280cdf0c960c4d0c040bbb0b720b290ae00a970a4e0a0509bc0973092a08e10898084f080607bd0774072b06e206990650060705be0575052c04e3049a0451040803bf0376032d02e4029b0252020901c00177012000f000c00090006000300000))))) else (if page < 21 then (if page < 17 then (if page < 15 then (0x7101880be080c405f880bc053880bc05b8404201f8202100fc201f00cdf01f807ef807c01f7c03e017fc03e017f805c01f3e01fb601fec03ff00ee88146c40634406388086880271004c2009a200dc401b0803740134401f8803fc013e00d8f007cf00f803ef00f803fe00f003c68036680b401b3401a005b401a00589004c9014802648064013480640134802400b900480169004801f2009003c7013801e3805c00f3805c00f3802400f1402a0059402a0058a00d002ca00d002d401a0058a009002d1808f80178b1c0f811bbefd179ee816f7e0146078,0x6bf069e067d065d063d061c05fb05db05ba05990578055805390524051004fd04eb04d604c104ad049a048604730460044c043904260415040103ee03dd03cc03b703960376035703420321030002e002cb02aa028902690249022a020a01eb01ca01a90189016901480128010700e700c800a700920082006a0052003a00220000) else (if page < 16 then (0x688286c4143a2089b1044d082274411b6208da1046c682274411f6208fa1047c782263c11b9e0af047e682b411b5a09d046e482a411392099044d4826411346087a3042fb03980cfb81cc067ec0ee073f6075039f703a81cf5812c057ec0d602bde06b015ef035812fd81bc0d7b40d604bce047013f7033809fb819c08fbc0ce027de067023e9033809fb81a40cfbc0d2067ca045012f503281176819404bb40ca045ea06d032e903280974819408bd40d2065da069032f3032e7032f102881278814409b4409a049e2051027d102781268813c09bc4082031e2031014c101880a7880c405b0406202dc405a029,0x76b07560741072c0717070206ed06d806c306ae06990684066f065a06450623060105df05bd059b05790564054f052e050d04ec04cb04aa0489046804470426040503e403c303a203810360033f031e02fd02dc02bb029a027902580237021601f501d401b3019f018b016a01490128010700e600c500a400830062004100200000) else (0xa304481f40e206da304481f408203df907882e0146028f906b82e014609901b5c02c01460990145f81fc08003f81e40dc06102b80fafc0fe04001fc0f206e02f015c07dc20dd06a82e814609ea0028c0fe07d03c81c40d37807c02000fa079034016006a029bc03e01820b9051826410007d0340162c00e004001e40c205e0280066e00f005182000fa0790370142e00f005882a414608003e81c40dc05001879828fac147ce0a3e5051fd836c197f60db069ef836c197f60dd06dee836c1a7be0dd06df883841a3e20d1064f08344193e20d1066f0834419ba20cd064f8834419fc20d1067e8833c193a20cf066fd82fc177f60bd05ddf82f4177e20c1058f882c4153820b1054f882c415b820b1056d882b4153e20b1057e082c415f620af054d882bc15b660a3ab051d3828e94147c20c1050f08284133820a104cf0828413bba0bd04eee827412b7a09d04ade828413bb40ba04f027012408adb04edd8277401600a00470230111a20b1,0xb600b240ae80aac0a630a2709b6094508fc08a5083407b6075206ee0663064e06390624060f05ed05cb05a9058705650543052104ff04dd04bb0499047704550433041103ef03cd03ab0389036703450323030102df02bd029b0279025702350220020b01f601e101bf019d017b01590137011500f300d100880073005e00150000))) else (if page < 19 then (if page < 18 then (0x4001fe0e106c035c1a00a00307c835414609901a6c035c16e0a90500264031f20f105802a4146099f907883b81c20d005802a40e1b00d505a82a414009904400636016e0a9050026412c018d806a82dc16a0a004c8258031e20ed05181b7c41a20a303c8167b81ae0d0064828c11c07103780bffc1dc0d7068033c19208e0275301980a303601700a004a016f083741aa0a303881b7601a80a305002701320960440063501720a304e026412bb80d505e028013a0990460072000e106f03601aa0d005d028c14009ea303f81c40de06d026d8028c1180710368137901a80cc064021008802400a0030013a01820b00548298148099b803f41820a304001c40d002ca303881bc09e031ee051823405ddc0cd05181b405c02cee05181c40da04d01776028c11e02cb803c010007f03881a009e030b005182380e206f027d4828c0fe071037f7033c1600af05180ba8c14207d03881b7a01700a304400a3e41d00d506803341920c60246f836c146051024c001f20f606b82e014607d03c01d406b7807c028c10007f03e81a007003701aca00d003801b80d406002f01680a4011700b005180e406e035da05f82f41460a1ee058028c11c02eb803c010007103601a009a030f007783a81cc0ce05701c405ffa0b005682a814808c0167483841a20a805181a3fc1c20df051826012f0007883b81d00b005181e40e0069e805802981480a304400a2500f907883a407003001480980117c0b805181e40ee057d405a028c138095d805c028c14009604400630417a0b505181c40db7c0b0051823805d0007883b01a00b003c81a4053700b00518220051fa0f106082c014602c8c028c13006102480e00400160047c83a01820b005180a3f81f00d605c028c13c09801b6b028c13c09804bfc82e016a0a302080f405b700b0054828c0e2069,0x14e3147f144313ed13a4134112de1288122511f611ba114a10e71083103a0fca0f810f1e0ea00e570e0e0d920d3c0cd80c9c0c6d0c240bdb0bac0b480aff0ac30a7a0a3e0a02099f096308e5086707e907a00764072806c40661060b05c20579050804b2044103f803bc0366031d02e1027d024101f80187013e00db009f00490000) else (0x35010c08402a66021810804cb803c010007f03881b00d605001853819c07f03881780a004f023003ad010c08401a7e83e01e80f007603801b80c005e02000f9fa0f107083601aa0a00307e83e41e20ec0680324160070c004302100815808604200b3fc1b40c105f827012408afd07c83d01e20d806482e00f1f20d505c02d413209604400638417009904b02200f004800c7e83841820b805a82c0081fa0e106082e01600ad0207e83841b00d50680304140060b803c010007d03d81c40dc05d02800c38419209904b0250110018fe06702000fe07603701780a004f02300f801dd00d806a83341920880245c41f008003c81d80d005801c7e83841820bc05c02c0081f20e105c026412c08800c7c838416e0a904c8258031fe0b805b82c814c09601b5402181080289804302100316c08604200db2010c08402470832417009904b0220031b00d506082d41400990440063fc1e20c105180bbb817c0b005180ba820a304001e40b3b20c905181e40b33406a82d014609503a00f007003501258028c13a095016788324146028fa05f02f01760b205551825c032017a7035c19c0c906381b80bc050027803bfc1e20ec0740340160070ff078828c14202ed406603141472805401a007003501800a400bfe0f1051823405dec0de06c035c19e0c904b015a000ff06082f01760b00500103fc1ec0db06c035c1aa09602b7602c014608c01658028c11807d01e80d7c414608f03e81b409b2c05601b007803501800b405200cbc058028c11802cbc058028c0fa06d026f883241700b0054828c111e20c90518064013fc0ee06002f416c0b005180bb6016e0a004c82501100189402a00d003801800bc052007fc07703601aa0b7058028c14009601700b0031e20ef05181fc0dff20d705b828c132036,0x147a144b141c13ab133a130b1281122b11c81199116a111410b1104e0feb0f950f3f0edc0e5e0e080d710d1b0cb70c610c0b0bb50b5f0b300b010ad20aa30a4d09ea09ae0972093508f9087b083f081007c70798071a06c40688065905f505b9055604f2048f0453040a03c10350031402cb0275023901d60180011c008500490000)) else (if page < 20 then (0xb805181e40d2049b0038010007d030816009a020f807802e01600a303400a2e014609603c81dc0af700a303c81c40d3d80dc068031014608c02670837c14607f02fdf01ea0dd04001f40e204d02080d6dc16a0b00518220051fe0fa05e02ec16e0a3f806b02e014609603c80da900c803401600ae05002781240116003f81e40c205c02c014009e020be03c41da0bd05182000fa07402e00f3fc1ae0c105c028c06d700b00518064013e80d5060828c132034f106782c014602e9704a015c06801f00e006002f01680a404c00e0068023f41f20c105180d3f41e20c105c028c080034f907883041460288003e41820be05802640815406a02100e805c02b01100480140060024001c20dc06c035c1a00cf0504001820bb05c02c0140040ff07883601ae0d0060828c0c1e20d1060828c1030007f835c1700a304c81a4092029fd06a83041700a301a6b02d814609e04c825c06f3609402d815003e01c00dc06a030014809802c0150047f83e41ee086042015a5007902480e006e03501800bc05a0290044a01500a303c812407003701800bc0112805400e006e03501800bc05a029004788304146081004eb033818e0a3c1058028c092009f1060828c102036cd062828c092045fd07c82f01700a301a4001f20f607883601920b803c5f02e014609e04c00da000fd078834016008604201e40d202d0148037f41e20ed0430210099fe0f9060828c06db40c105f82dc1380920454d016807d02a80f00700350120053d81ac0b8051826006d6809803a016007803801a809004001900a0023681820bd056827812408ad404e026012a09204201540330006c034017a0ba051828013c060d604302100ad5c08604200bbc010c08403867021810804ee004302100c1e00ed07503901980acbc03e010007903401600ae04101bf80300100071034013c08203801b80bc0130007c83a01b00d506282e012a0788003f41f40f4078835419a07c,0x162415e81584152e14e514a91453141713a6135d131412be124d11dc115e111510d9109010540fa20f660f100ed40e7d0df30d8f0d380cd50c990c280bdf0b890ad70a8e0a030985090708cb089c0860082407e8079f073b06f2065a061105d5057f050e04c5042e03d80375030402d502a602770248021901d0015f00d500640000) else (0xff07e83c41dc0d005802b40e1fe0f907883b81a00b005481c3681820bd05a827812408afd070830417c0b80568282fc0f1077837c15e08003f81d80bc03eff07883841b00d70500183a01b00d70678324110048cd058028c0fa04101ed041c00a304001e40b805001046013006102a80e006a0190046082fc14607f01ffc83dc14607f03bff82e01460408003b81d00d0058028c0e1d20a303480a6e01600a303480a25009904481a0070030014809b1c16c0a304f026412e057b803c01820a303e81a00c2030f906482e01460a004b00631c146049023e0828c0fa071036f883341600ad05180b3c419a0b0056828c11802cbc03e010007d03c81a00b005501c5e01fe0f706b82000f206802c00e3f41d80db068033c14602d006fe83b01b60d0067833411804cf907a828c0fa075c105e828c0fa03da3810804401200500180094e06701c40bc050027811805e00ee106c82e014607103480a7841b20a301480265c0ff07883bc15c0a301f00c004dc20d905181640abb00d605c02d81460a004f026411003700c5c01e00d105182000d0030017f4035c19208804302100a804c0247c83a01aa0cd06482200910007f83c41700a303081640330007f83e41d00d706482e00f1ae0d0064828c11c07103780be000ff07083601a00cf0500183f41aa0d0064828c11807103680b6000ff07e836c1a00a30500183f41b40c105e827812408a8003841bc0d806802800c205dfd070837410c08402660828c13208604201f40f207502a00d2c014607d03881b6500a801c00c005a02b014809801a008f105c028c132028bc03f41ea0b504001e40d005801c7e82e014609401a4601ae0b7051825c0b00380100022300a304c016007002000b0023fc1ee0a303c81dfc41920b8054828fe41920b805802a4147fa0dd0308177d01780b805180d35c1920b70548280132018b803c014608003701a00a0041,0x15b0154d14ea1494143e13c0136a131412cb1267120311c7118b115c110510d6109a10360fe00f7c0f260ef70ebb0e720e1c0dab0d3a0cd70c740c380bfc0ba50b340ade0aa20a3109f5096b09070897084107dd0779071606b2064205de0588052404db045e042203a4036802f702bb024a01e601aa016e012500f600ba00640000)))) else (if page < 24 then (if page < 22 then (0x3e018008003e81e40d005802080e006a03000ceb82f81700b7059029806d45021008802400a0030012580ac03e81340780300168092800c004001040700350168083e41e20e106e03601a00a00307f83c41820b704c8102f209802c00e004001900a00233010c08403881b405b7907f02000fe076037017807d7807c02000fa079034016006a019f207703501980c8057021008802400a0030012e00f003f81f40e206c02800be300e406a0330190098042016008803800d0050012000e106e03601620a00304a015007102480e0052024ff07c83a01c20d805c02dc0f12805401a007003501680a40110007c83a01b00d505c01f40ea035e406a032010806e029013808802400a0030012f607203501980c804201176037019a0ca06201329009904481a00b0050024811b5810c08403c81dc06f4006001f408203e01c00c0041fe0f107403841600af0384601c20a102c00e00320160045e01f007d03c81d80d005801c4b815c07102780f805e026f107703a019a0b005681c2000c105f02d41600ad0548282800c004001f40820380168083c015008003881b00d005001c00c00520240045c415006801c00c00520240047403601920c60620122500a803400e006e02f0148022500a804201a009404401c00a80480140069402a010806802200e005402400a00300122a04201100480140060024001c20de06e03600c1e20e106f0360182060b604f026012e09204300dc033ba0d503081778b83c81d40e6032f1707903a81cc072035019af00f804001fc0f206802b81240714806401a00b00550268124011f009804001e40d005802b80e006e02000c8023e013008003c81d80d005801c008003201600453819c077037015c0a004f00b803ac00e003f81c40c205802b8140041aa0bc05c02d41640a401a46013006102b80e006e0190047f83f41f20e806b83540f10007f83841b80d80678183f41f60f5068033418808c0265e01f008003c81a00b005501a80a6e00f004001c40d606802800c28007f038810407c03c01c0082e00f003f81c40d806802800c3e41ae0b8050026411001800bf883b81d00e106082c00e1fe0f107703a01c20b00387683a81c80cc05e82d413a06c,0x1926188f183917e2177e171a16b7166e160a15c1155d14ec145613f2134e12f712a0123d11d9116810d2107b10320fce0f850f210ecb0e670e030dac0d560cf20c8e0bf70b930b4a0ae60a5c09d2097b093108e808850856081707be074d06e9065205bb054a04d90483041f03c90372030f029e023a01d60172010f00b900630000) else (if page < 23 then (0x12e08400c005ff010c08403e7f021810807e9904b821002fea0b503c81d6020c104081e7381900c7051f883a40d3320890247e83b40db6f03901a80cc064021008aba07203501980c80420115140e406a03301900840229581c80d406603201080451804c02100b004401c0090034014006002440120084028011006002400a00480180097b021008802400a0030012ee04201100480140060025a4084022009002800c004ac810804401200500180094b021008802400a00300126604201100480140060024ac084022009002800c004938108044012005001800917021008802400a0030012820e403a01b00d00650220092ae09e02f00f804001f00b003ae209e02f00f804001f00b003a9209e02f00f804001f00b003a6a09e02f00f804001f00b003a5a09e02f00f804001f00b003a5e09e02f00f804001f00b003a5209e02f00f804001f00b003a9e09e02f00f804001f00b003a6e09e02f00f804001f00b003af209e02f00f804001f00b003a3209e02f00f804001f00b003afe09e02f00f804001f00b003afa09e02f00f804001f00b003a8209e02f00f804001f00b003a82086023009802c00e004001eca0248114086042004801400600274307901cb8183a81cc0e403501980c9d08e060ea07201a80c9d08e060e607201980c9c58dda0e40325be2ca82700399c8c920c20216ec36183680b5b08d37a68ce7920c43888bf7880bf37e0ba3798b7f6f0b2b6007001fc0f206102b81400417007801fc0e2068028010405ffe0fd070836c1a00a00304001fe0e106e033c1400608003fc1f20f107403541700b703c5040a00300100038018008,0x12bd128e125f1230120111d211a211731151112f110d10b6105f10080fb10f270e9d0e460def0d980d410cea0c930c3c0be50b8e0b2a0ac60a6209fe099a093608d2086e080a07a6074206de067a061605b2054e04db04b6045d041103c503930361032f02fd02e502cd02b5029d0285026d0255023d01d90175011f00c800570000) else (0x2f00f803e81e40ec07103401600ab7807c02000fa079034015406e019d706481c80d40660320158090047021008800dc80d4066032015408402200c805402400a0034b015807103600f006a02d0148033e80f807b03901a80cc06402d0108074022b805b82c814c09603f81e40ee036e106f03601ae0d5068031818a0a004b01800ad7807c02000f2074034015c071c20d90648218108056f80610218108078da061030416009c049023811408604200bb901a80cc04201680a404a022009002800d7104f017807c01f00c805801d7807c01e40ec06802c0154070035bc03e00fe07d03c81a00ae055fd07083541a00c906082800c1fa0e106c03401820b8058024811406002046013005702a80e003201600a5e01f00b904001f40f207603400d73010c0840168036f00f804001e40d005501a8066f00f804001fc0f206802b80a40337807c02000fa07903401540520198c02600b005700f8064028008bc03e010007f03c81d00d005702afa02e016a0a304a00d2680b403e81e407803501680a4029c20db06c035c1aa0d005001836819c0c105f827012408f045021b901a80c804201780a404e0220090028009fc0fa07b03501980c8042011004801400600270837c1ae0c105e82d412408a80835c1820bd05c02dc1640a601b4a015006801c00dc060029003f0835c1920b804c8220030017c105c82dc10c08401a530198084036017009c04401200500180097807c02000fa0790340154070019a3035c19206602b012008e0420037f03e81ec0e4066032010804401200500180097007802000fe071034014005f1804c016007001900b00526c0b603f81d807003701780a402db00d706783241880880247e830417c0b80580280081888bcf0006082f016e0b00500103601ae0c105b8264110018d506481900a804802281080440120050018009b00d5066832418c0880245e01f008003f81e40d005801b8066f00f804001e40d005802a810406b0007e83e41d00d505c02640f10007e83e41d00d806a82e00f10007f83e81f20de05d82dc0fd1804c01600aa04101a8080032008bc02000f207303401600ae05501c7e83841ba0ba04f02481151804c021810805801c0080028008f906082e410c084004c6013005802b810406e0190044a015006802080dc05e02900460828c132028,0x1a721a01199018f9186317f2176816f8166115fd15b4157814ee146514011390132c12c9123f11db116a112e10ca10590fe80f840f130eca0e590df60d860cfd0c670c040b930b2f0acc0a8309f9098809170881081d07c6075506ff06a90691063a05e4054d04f70486041503b1034d02e90278020701b1014000f70093002f0000))) else (if page < 26 then (if page < 25 then (0x1fe0f1074033c182070b801fc0e206c0340140082030017e783241600af05002301117e07f02000fe07a037015c07d2e05701b807c03001780a400ffc0f007083081820a803f81a00c00500240100033c20d8068030410c08403881b40c002dbf03f80fe07d03b01b80bc03efe07d03d81c40de06602100b40520250110048014006f9070830416e0af0207083741a807d02ec001f20e806c02e00fe07702bd301c20dd066032418a08604201c40a002ddd06d030417e0bc05c02dc16a0b20520248114034b882780bc05701f007c03200e8003e41e80d805c01fc0ee057bf03f810007f038819c0bc05701f6ee310830813a05a02100eb7718841b40c205d016808403addc623061016808403afe07803841840c104001fc0d006002b014009004000cc001c20d806b834017a0ba05002481140609402a010c08403400dc05e0199402a00d003701780a40330006e83681820b8057828012408a02070837410c08402a0132000c105c02dc15e0a00205f81fc08003f81e40bc04f01b80be000e106c035c19e0a003053819c06e02f014009e027003ff03e01e00c206081a00c00500240102500a803400dc06a03001780b4053f00f004001e40e807103601a00ae05001c00c2500a803400d405a02900cff03e01e00e106f03601a00c005002000c1c20d7067832411c07f03881bc09d7e07f02000fe076038817806e02ffd06d02f41740b504f02481154c06601c40b8050026811005b4e06701b80a004f023007c02f7105401a007003501680a40114606b83240ac048023810804e0068c02600b005701c007c0320088c03581a80c105c82d81520860427e83b01c20c9047813809802eae05401fc0dc06801c00dc06002f0148038011c20d8068030417a0b9056824811e08a03053819c07f02f014009e046017c001fa0e106d83601ae060e106f833c17409c049022bf41c20d806803341820608003f41c20d80680334140060bf03f810007f03b017809e037017cb015807203601a80cc04201e00b40520220090030014006b803c00fe07903881a009e030aa03500f207402e015408803500ccd016807903a01540780350120067e013008003c81a00ae03701000640117c07e02000fa079036017006a02dee070835c19e0c9047013b841aa0c9056821810807d03881b6f00f804001fc0fa07903400dc06b7007802000fa071034014005b7807c01f40f20710340154070019,0x1b851b3c1acb1a751a1119ad1909188c18281778172f16f3168f1604156014fc1498142713ce1368131c126b11e0117c112510a7105e10070f960f3f0edb0e5e0ded0d560cff0c750c050b940b310acd0a690a050994093008bf085c07c5073b06d70680062a05d4057004ff044003dc036b02fa027d020c01b6014600d500710000) else (0x1fe0fd070835c1aa0a00305e01f007f03c81d80e205801c00a6000f907b03601aa0b705a81e2000e106f03601aa0d005d027812408a0307f83f41f609e04e02481157807c02000fe07d03c81600ae055014c001de0d006082e01600af0500230110040f907083041780b80580102f007f03e81e40ec06802c00e006b7807c02000f207402c015c070037fd07883041700ad0500102f00f803e81e40d006102c00d4033a00ce05802b814009e04602281100860077e83c41d00e105802b40e12807c83c41d206801c00c005202400446413c05e01f00dc04001f00c803a30098042015809404401c00900340140060026201c80d4066032015009804502100880091804c01e40b005501a806402d0006d030416e0b5058028012408a0204001c20dc06d833c1400608003fc1e20e806802c00de04f017d901c80d406603201080740360198088025f20e106c03401820a905002481140600204001c20d806803041700b005002481140600207f83841b00cf06082800c1ba0d305d02781380920454001b40c105e82d41600a004b8248114040bc03e00fe07d03c81a00b0035014f403601ae0d006482200900478003f41c20dd06d03041700b7050027812408a0207c83841bc0d006082801320608003681820b8058028013c09504902280817007801fc0f207102780c0053e40e407103501a4084022009002800c004bc03e010007903a01cc0b005701c7c83c41b00c90620220091a80b403e81e40eb4806401a00b0057028012400f0007d83841b60d00500182fc17c07f03f010007f03e81cc0dc06c01f00f2e007f03e81c40dc06802800c005bc80a803e81b00d0065026812407003501800a7b81b60d0067831811c04eec06d834019a0c40460132500a803400d40600290130022f80fc04001fc0fa07303600f006b2805401a006e03501780a4011fc0fc07d83c81d407a8003f41c20df06783041700b004902280815208900c7f83f41c20df06e82e812408ae906401c40d2048fd07083341880ad0264601c20a104c015c07001900a0022000f907083701a00990304001b40c105e02bc14009c04902280817007802000fe071036013c0610007083601aa0cd0500182000f107703b01d0070b803c41de08003881b00d000db0038010007d03c81840aa0500105802a414c0a404401040720198003e41c20de06b8340140060,0x1aed1a971a2619c2193718e1186317d81782171116a0164a15d9154f14f9147b140a137312e91285120711b0113f10b5102b0f930f3d0ee70e5c0deb0d880ce30c800bf50b910b080a970a410a0509a1094a08b2084107aa075406fe069a062905c5057c04f104cf046c043003e70376031f02a1023d01e6019c013800c700640000)) else (if page < 27 then (0x1fe0f905f02e014608604200dae014608604202040f2061b8051821810807e0207c83241700a30440218108028b8051826410c08403c80e406bb00d606a034019c0cc064828c110048a083601920a304c821810807f03c81a00c205802a8140090038bc03e0146099043021010007f03c81a00b005501c52013208903401600a0044a0838014608003c81840aa04d0107c82e014609904302100fe07903bfc82e014609904302100ac036f806c02e012408a04302100e2069d0054824811408604201fc0e206fe406a032018a0c20430213b415a08604201c40db6007f837c19e08604202000b00500105c01fe0ef06782000e206802800c2f00e106c832418408604202000fa0710148067fc1fa0e106f034019a0a00307403841bc0d806803341960c906302800c0048c9062821810807d03081740a97007803781b00d0067831818a0c2050024811c08604202000fe06c0187083781b00d0066832c18a0a00307403601ae0cf06482640916c09e04c025c1240860427e83b019e0cd06082f412408f0450132e00f005c02c014608604202000fe07903881400617007882e01600a3043021010007f03c81c40d80500187882c0146086042013805dc80d4066032010806600a0030012300b404c021810807903081540110007883a019a0b005681c3c0180041018ff838419e0c6057813b841b00d706a83401740af04e024811e08a0307f83f41ec0ee06f02f80fd6a0ad05482981320880144001fe0fa07b037815e07efd05e82c015a0aa0520230059f20b0054829814808801450419006802c01400920440045381de0ce03f81780a004f023003bfc1600af055029811c02ef907a03c41c20d806482e00f10007e83d01d80dc05d81f3a016e0b00548290110028bc03e01ea08003c81a00b004101ae6832418a08602a49814c06601b00b804e006bc03e010007f03c819c0b0038014f8835c19e0af02f811e3009803c815c08203700c8022680b403c815407803801a809000b0007f83d81dc0de06d833c18c07e0275581ac07602c015c09e04601b807ea80d404d02100e80560220090034014006ce05701b80bc050027811807c030017809b5819007603401840b0057027812402c0089401e409203701780a4049ec07e03c01dc0e406a03301900ac0420117f83e41d00d706082e0132078ff07c83c41ae0c905c01e3fc1e20e106c033c140060,0x1b2d1aca1a741a2b19c8196518e8181c1777172016af163f15dc156c14fc14a6145d13df136e12d6127311dc1179109310230fcd0f770efa0e550da30d4d0cde0c6d0c160be70b9e0b070ab10a5b0a0409a1094b08e70876082007bd07660710069f0663060c059b055204ee047d03ff038e0304027a01f00199010f00ac00560000) else (0x1fc0f906082f81700b7051826410c08404001fc0e205e01f00d803e00d8003e41e00d806082fc14607f03c018406c01f00c0037f81f20f005c028c14009604001fc0dc05e01f00d8052018006e0828c10207f03080dac20c1051807c01b0007c838414008604201fc0c005f02b007f741b40c105f82dc12a0920455002000f907883681820b8058028c14009e04e826412a092045021810807f01f00a401bf20c105180fc06c01fc105182040f206101b7e83841820b70568102f00fc07c03501700a304a02000fa07903401600aa019fc06a021810807903ac601ac0c105182600f203600f8022000dd06c03541820b805b82c01460a004f018001b7807083641ac0b8051826410007903b01a006d70078030414609904001e40c000dc105c028c10207901b60828c10c08404081fc0f2036f0043021010207f03cdf81fc0f106b830414609904001d80c003e017807f3810c08403f81bc05f7807c035c1820b705182640f2076034018408202900bfe03e01780b805180d3f81820a304c81e407e03600fff830414608604201e40d202e014ff830414608604201c005d2e07f83c41820b8051828007c03d01b80a401b1805182600f206101c00dc03e00df906082e014608c02080f6e00c1051821810808003e01c40d002cff07c830414603901b8066300ff07c8304146098030815c06e0088c03fc1f20e106c830414603700f8023fc1b00d7060828c0c000df006603041600a30460218108071006c602000ff051828013007903000e006e01f006c601c20d906b828c13003700b00365c0ae05181fc0e2037014803a800f906082c014608c040010407c0380180082e00f0058028c10c08404001fc0e205002480c00537007802c014608604202000fe071034014006170078030414608003f81e405200d0034001a00a305002640fe06002f807e000e106f035c1a00a004c8182f00f804001e40ec06102480e0053820a303c80e406ff20f1060828c1320600204001f20e106803041700b0050026412408a0300102500fd07c83c41b00c105c02a01460a004a81240800380045001f20f1060828c13207f02080f807000d9404001fe0f106b83041700a805182640920370148023e41700a304b021810805601b7c83c41dc0e8060828c0fc070027810405f0007c83c41dc0c9058028c0e12e057021810806e02780f806e030014c001d00c104302100fe06f017d201900c505182181080680308160011e80b8051825010c08401a7c835c1700a304b0218108036fe07c82e014608003f81e40e206102b80f806002f0104b81fe0f1077828c10c08401f00dc060029,0x1dcd1ce81c361b6b1b221ae51a5a19f718dd1894184b180217501707169615f1155914e8149f143c13f3134e13051253120a11a7113710e110490fd80f820f040eae0e300db20d5c0cdf0c470bd60b720ada0a35099d091f08ae084a07d9079d074706a205e3055804a6044303b9035502d7027301f5019f013c008b0000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1790 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<11790 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank) i else 0x4200000000000002418000080200005180020000400000004040000080002000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<11791 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<11791 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<11791 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<11791 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<11791 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<11791 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<11791 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<11791 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<11791 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<11791 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<11791 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<11791 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<11791 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<11791 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<11791 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<11791 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<11791 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<11791 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<11791 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<11791 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<11791 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<11791 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<11791 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<11791 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<11791 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<11791 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<11791 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 62, refAt (1728+i.val)<11791 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1790) : refAt i<11791 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_14 : i<896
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
  · by_cases he14_21 : i<1344
    · by_cases he14_17 : i<1088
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
    · by_cases he21_24 : i<1536
      · by_cases he21_22 : i<1408
        · have h := seedPg21 ⟨i-1344,by omega⟩
          rw [show 1344+(i-1344)=i by omega] at h
          exact h
        · by_cases he22_23 : i<1472
          · have h := seedPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
          · have h := seedPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
      · by_cases he24_26 : i<1664
        · by_cases he24_25 : i<1600
          · have h := seedPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
          · have h := seedPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
        · by_cases he26_27 : i<1728
          · have h := seedPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
          · have h := seedPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<11791, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1790) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<11791, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1790
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)



set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa8a8372c1f540fae098f034182064081e06f9037a831b41986099105be8295415cd06a383eb81f541316052f04c981a0c1032075103a18263404ba017900a18251410960cc102c381a7e10a20578834bc1f5c0faa098b034182064128e040f03a881d3c0e8606fd037c81bdc0dea06f3038682084103e081d057e8143c188e046504c68264404e6017905638023402f6072103e48343c12fa084702c48161c0ac6055104d04183e0fae07d504c58080c1be102e983eb81f540152098b0341820641bd60947020781d9c0e9a074304d88213c05d20351030781a5c166202030105832041325069783eb81f541316084f04ea820d40d06081903a781d340e7206f9037a81a7c110a050f034b41a7e13aa0d9d00768365a0c1f07d503eb8251c081e02e901a8802a41316084f04ea826c4106a0683040c837ac1346076703a781d340e860739037c81bd41042081d06c280fe407fa099302ff8119404060991059882cd406860d8b030781a5e199e00ed06d640d460fae07d5000c824bc1b2502e983eb81f540152098b042782754106a0683040c837ac128e040f03b381d340e8606f9037a820841036094906d2814bc1b3a0cc106488214401ce0b7905988365c01c20977053d83194093500e783eb81f5412920947037c81bd41042081d01fe837bc077100a986f581f540fae094702078268c1be6076703a881d340df206f504308217c1042081d00fe837d412ba083503408275405d200e704a48205410f2099300da8086c042e00a900fb814bc109e0b7f02c880fe407fa095101dc829640bfe045f02328264406a20a8506c58171406860c1d02b280d3c1bd90351840a814bc0d02084f00fb8164413aa0835037c81bd40fae07d505b88182c0d2e015901a880d0c04e6098d060e81594101a0cbf0502803841b2d069785b78213c03ee075103a581ce40df206f503eb81f541ade0d8905698059c0286097d04fa826340b4e0c1d05be80e3c075b01e904bf406d6036201b504c1402a60e86074d00fe837ac0ece0b45059a82d1c169607d503eb8251c081e00e704a4821e4132608150174825740d02083506fa8268c1be6075103a581be40dea0821040e8086c042e01f702978213c0b2203ad02ff80d0c0346090305428363c16e200a904a28342c07fa03b900a78263408be0185060e81326071e097e81d6c1f5c0faa00e704a4820541be60df500fe81d340ea202170297825740d02084f010d807dc0b22074306f581d9c168a0b3505a38251c081e087904c9820d413460821040e80fe407f6046504c8802a40c4603a786c5821d2015307d703ea825240ec2076303a881d2c0e7206fd037b81bcc0e1a082105b88164c1b12094500a7832cc02a2071500b38050c15660b55057d825f413ea098d02d38131416fa04c900f48200c12fe014101d3823f409de05e903cd80af40f5a000f048c80264015100e78174825740d02083506fa807f41bd607d503eb8251c081e09a306f981d9c0ea2074d03a581d0c0e7206f504108207401ce0815043c8264c003201b305a382cd40436021700fb81a8c0a5e069704278164418da069f01fc8188c075a0b7102c98200c1b12094501c581324029e01670350c131412f9069f83ea81f5c0d2e0c6d04c882054081e083503408273419e2052f0427807dc0b2206f9037a817fc06860273034f8362c131a0d8f05b88182c193a0c1d06c482df4101a01e90277825fa01cf095d04ea81a041bea01fd06f581f540fae094702078268c1be6076703a881d340e960743037c81bd41352045f0232826440d42099304ce831e4003201b301398362c166e021b00198085c131a0b71030781654114a060b00fb8039c10320d87050281644101a0c1c8350c27540d020deb03ea81f5c128e040f06f981d9c0e9a074302fd83614125e0b3701f981a84039601d104d5825120d43092f04ea81a04106a075103a681d2c0df206f503eb81f5404360033010b807dc01ce00ed040c8143c109e059104bb833c40ac60cc881f9c1d340e9601cd007b800ca05d3095d04ea837d403fa0deb03ea81f5c128e040f04d1837cc0ec6076703a781d340e8606fd037b81bcc0e1a081f037480fcc0d4209a902328264404be0c7902fd83614125e0b41059a8022c011a0c7701a180d14009a07cf03e381b9405ca02e905ae81ccc00dd06e583a881d34036606e5010b41a860ea2074d03eb81f5410f206a104c981b660366021681f9c37cc0faa07d704a38103c03fa0df504ae81ba413aa0681041a837ac1346076703a881d340e960743039c81be40dea0949040a821e41bf60993023282a6c1322025f04c18086c042e01f7036c8213c0b2203f305b8817440b26091b039b825f413ea04c106c48215c168e0cbf05bf80ee207e7084f04c181f5c0faa094903a881d3c0e9607390311831a407e6034304a88296406a2035305b7808dc029e029306c4805a40dce09f484c1c1f5c0faa094900d78069c128a0b6f065b825fc0b260983048441ba60ea2074d03eb81f540dd2086905858318e1ad2094884aec37d41bd607d503eb8251c081e09a303a781d34131e0c6304a48257410f20dfb04c9811941b0609908631c1f540fae098f06fa807f41bd6094702078268c0ec6076703a881d3c0e9a0743037e81bcc0e1a081f0631826a408ca0991012f831e41b0a092f05a082cd41692008b004680d0c068a0bad014581ecc0f8e07cf03ce801e4192f0b6500374166e0472059b064b431e60faa07d704a381d9c0e9a074304c982674003205ff059a80d0a18c707d503eb8263c1bea01fd06f58251c081e09a306f981d9c0ea2074d03a1821e41bf6099302328006403660c63054d82644166a021705d68097c06860683034e831a212bb07d503eb8263c1bea01fd06f58251c081e09a306f981d9c0ea2074f03a681d0c1292081505c0821e413260dfb02328264404be0a9b06fb837e416f20683033b82cd41692021905be8257418f10a9b83a881d340a5e0539054d437ee1bea01fd06f581f540fae094702078268c1bf5) (ReplayFast.packedGroup 2 0x74d03a581d0c0df206f501a882cdc16620b41059a82d24167a069704c981b9c133a09a902ff8117c08ca0991012f831c416fa09d905c581e6c0b0e051f0298825fc000a003683cdc1f5c0faa0841042582634184206e980a1825120dcf07d503eb8263c13160683040c8103c0ea2074d039c82e040a5e06a30420833040b0e05650372803b41b82))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x36b05458038412ee08fd04ec829ec12fe0b7d0502831ac14aa02c1816080c920bff00a903eb81f541316081903418183c05d2098f06f58251c081e09a303b181d9c0ea2) (ReplayFast.packedGroup 0 0xd2f))))
def a0 : List (Nat × Nat) := [(84,0x7c830414607f03080d803e00d), (115,0x1ba0da06c03041700a3050025806c018), (218,0x4001f20f105c02dc1460a003081640ae018), (352,0x17c07e03d410007d03601700aa03c), (372,0x7c83c41820a303f80d803e00d), (424,0x3e41700a301b007c032017), (467,0x2fc10007f03a018208604202000fe079030815c07c02f), (470,0x1a808604201f40c205d), (505,0x8c02600f2061014806402c00d), (612,0x13a09904a8218108054), (717,0x7c83a40e2069), (767,0x7c830414607f01b007c03200d), (775,0x8003e41460a003f81800be01f), (843,0x2f814007c83841ba0da06082e014609e04c824811408604201fc0e204101f00f0052020), (847,0x3f81be0dd06b033813c05e), (848,0x6e03401940c4046021810804c), (849,0x29c0fe07c835819c0c1051827813207f03881800bc00d), (876,0x16007002000c205e02b8140040019), (882,0x17007c83c01c20dd06d030416e0a304f01fc0a0040), (884,0x190086042015c09e047), (973,0x14e070834414607f02f015c0a002f), (1357,0x16007c836413207f03881840ae00d), (1585,0x7c82e0146086042015806c018), (1611,0x2a80e406a033019008403a01600ac04400a)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x68704e7411fe170206e5040c81d0c0e7206f503eb81f540d3a0233011d8263c128a0b6f041a829cc19cd043b807c807f41be600a9038082d1c0ea2074d00e68086c170200f7035381d8c0eca076703a181bf40e1a07d703ea8264c01ce02cd059c82cd4068e0343017b80bcc1a3607c1035280c640f9a022d05fa4068e170206e5040c802a40e0207d503eb8251c0e7201a30119808ec14c6098f04a282dbc095e083505cf8200c136a04cf05424068e087600a903808237c17020819007c807f40faa07d704a382084103a01a3007380e8408fe0b9f047d80fe40ff2035503028373c092d01a3805481c0411be0b81007c807f4168e0df303b381d440e9a074303eb81f5416960b39059a823ec132601b101668086c05e601a3017d8061c01d2048104bf825dc13be0af182f582df211f7070105a381f540fae0947042f821741042081d01cf8278c15fa0b9f047d80fe408ca07db0302826440b42048386c580d0a08ff043b03728206401f201fd005481c04168e07d503eb8251c1be6076703a881d340df206f504108207401ce03a1057e82e7c07720483023f82dbc197e01c902b1826861442021a846fc044c091b0a6706e5412061702070103eb81f5417c20cc704bf825dc16ee09de821dc2e04103200f900fe802a40e020b4703ea81f5c128e076703a781d340e860821040e819c40d0e067d06e58263c16fa0233052d80c2c052e0b49057882ef401cd00f9805481c04168e07d503eb8251c0ece075103a781ce41042081d04c5820640dca0c1d007c826840ce20687033e8263c16fa0233052a82a2406160297021d8123411be0af1024082bf40c110af183eb81f5416fa070103a581ce410ea0dcd06bb80abc15ba0bef047d8264a11bf070103ea81f5c1316068704c7808cc0cfa0b7d040c82d1c128e076103b381be40dea0821040e82f4c17a2099304bf82bf4178e045f02408202410e208de8246c1c040faa07d704c581a1c131e0233033e82df40ce20b47037f8252413520bd302448120418ae0dcd00e9821b2087707d703ea8262c0d0e074f04c781d440cfa0b7d052a82a24052e0671039c81bfc0822040d02058100c092a048d04a4831d415c20977001e821d201f30c1d03eb81f54131600a903808251c0e9a074b063c803e405fe030b0578825241bc2043b007b814240806003104bf83206000a09768578c1f5c0faa098b005481c04168e0af103438376a08770c1d007c80c2c05fe00a9038081f5c0faa098b063c82d1c0e9a074b04a48378401ee09e30019810ec002a068706d3430760fae07d504c5802a4128e076704a582e041062040b0530826a413f604670343810ea01f300a9038081f5c0faa098b063c82d1c01f20c1c863cc1f5c0faa01d502968251201f307d703ea803dc01f2006704a4814441bba02cd04c9430760fae07d504c581b94103200a9038082d1c128e076705a283074131e0687021d82bc408ce065104d48162c080604f50632c25dc18ab02b704bf43076168a070104108206c0fae07d50119833f4059a09930288814241292097f05ea82ecc0572097705be8111c080603ea85a3c1f5c0faa0dd685a2c1c040fae07d5017880bdc047602cd057dc2fb412890af183eb81f54131607670054826840dca0819021d8251c08ce065102c5813d412fe0a39038081d340e860b810206836940a56051106ec8299c128a00e70089803bc13fe0b3906b8410ee0ece00a904d081f5c0faa098b0372820640e02094703a681d0c0a2603ff0234837640876058b0283827cc132600e7044380b3416720b8102958377415a7023b04a2410ee0152070103ea81f5c128e0767028980ffc1bb20469021d82684131606e5040c81d340e8606f9037a813d41716097f05be828e415a60b8106d281444132600e7059c833d215a704f5042e8218c0fae07d504bf81c0416fa02ad02f8828e40df20949044381434128a09ff0569837341b0e081104cb42b4e0e9a074b000282a2e01d609ab857882baa0a27043b04d081f5c0faa098b0372820640e02094703a681d2c0df206f50410820740c1205110284814340a260507057e8252412fe094502c5810440816040305c58252c12ee0b7d011d800140c730af10663410ee134207d703ea8262c0dca081903808251c0e9a074b04108207408be06090288814240a260507057e8252412fe058b02088102c0806063904a5825dc0872043b000280adc0df6099b801e8266a0c13070103ea81f5c128e0863042f82084103a0993016681822134307d703ea8262c0dca081903808251c10c6085f0410820740b0e058903738264c059a064b04ca8117c0ca20609830480fec07ee040d0442419460faa07d704a382084103a065101fd8260e07ee040d04514192e10a207d703ea8262c0dca0739037c81bd41042081f043a81cdc12fa055103e3826841012064b0498421d60fae07d5043a41b9e0fae07d504c5820640dca058902c382144128e073906db81b9c0f8e095d84be81cdc10eb096d04168244a0f8f07d703ea8262c0df206f504108207c18360551034b82684126208088373c1f5c0faa098b040c81b940b12058704288251c0e9a074b037c81bd41042081d062a82efc1446045f021c810ec12ee0b7d057e81bec055e041102068102c0e6e094904a5825f4007a0c8b04bf80014038e099a8372c1ce40fae07d504008213c108e0db504c7418e60e720821040f8206c0fae07d5049881a5c0a9e063904be81cdc0d4703cd04b641a5e10c6086103eb81f5416fa031181888327a0bff07d703ea825240e02074d03a581be40dea087105c5825fc16fa02ad00028071c06b202e9857880bda01cf070103ea81f5c128e0993000c800941292040d04f5402a60faa07d704a38268c081e0deb00548262c103206830174817fc12920879029781a5c16fe095103fd833040b0e0851007341a5e0fae07d504c5814bc1702081903418183c131e040f03b381d440e9a0743039c81be40dea0b31059982d24167a06a30420833040b0e05650372837040d2d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xeb04fb8263c106a068705b881644150a046982b48171201d706e5005481d9c034607d503eb8251c13520467044381194132200f900fe837cc0e020b4703a881d34129201cd010d807dc09020469040c81be40dea0695007b803ac01e2094b04bb820c412c609fb06e681a1c0d3b0bbf02c841a560e0207d503eb8251c1042081d023f82fcc08750481840c81f5c0faa025f013981204131d047f83b381d340e960743049782cdc1421043b857680bca034706e5040c803e403fa00a9038082d1c0faa07d704a3837cc0ece075103a781d341042081d05c08237c034606a700e6803dc0d2a021b00fb810ec073e0afd01fc811940c0a0991023f80bcc06aa0301018580d0c120e027306d381206131a) (ReplayFast.packedGroup 0 0x1d7088704c8807dc0902))))
def a1 : List (Nat × Nat) := [(84,0x3e41820a303f80d803e00d), (115,0x3e01ac0c105180d803e017), (117,0x3f81f00ea07303841b00d006082e015c0a3050027813008604201fc0f206102e80d803e00d), (124,0x30414607f03000d803e00d), (209,0x1c20d806082e014609903f80d803e00d), (372,0x7c026010007903b01d00b00380100064028008), (392,0x3f81f80fb07903a80fe07d), (541,0x7f03e010007f03c81d80dc06802f016007c038), (564,0xfe07783a81cc0e106f835c15c06e), (575,0x35c16e0a304b81780b003e01c007c03200d), (576,0x1c20dc06c035c1a00c105181fc0de02f), (577,0x17e08003f81d00c1043021010007f03b017807c02f), (582,0xc105c028c13207902000fc06c01f), (649,0x4001fc0f806082f814609e03f818006c00d), (767,0x7c03841ba0ba051827813007f03b00e006a00d), (772,0xfe07c03581820be05182780fe036), (796,0x1f009803f81f40f206802c00e006a0290100064028008), (805,0x37c1ba0d806082f016e0a304f01fc0c000d), (808,0x7f83841be0c105f028c0fe036), (843,0xfe07e03ec14607f), (846,0x8003841b80d806b83401820bd05a828012408a), (849,0x7602f01540a4046021810802c), (882,0xe1068830414600d), (883,0x4001b00d7060828c13c07f03c818006c00d), (995,0xfe06e83681b00d006683041780b705182780fe060), (1082,0xc105e028c11802c), (1135,0xc105c028c13207f03c80fc06c01f), (1198,0x6603041780a3046021810800d), (1217,0x7f83d81c20df06082f81720b70590298146036), (1229,0xb404c01d00b003c01c00d405a0290100064028008), (1232,0x16008003841bc0d8068028010006102f01600a0020), (1237,0xf804c02000fa07903401600700350100064028008), (1349,0x7c026010007d03c81a00b00350100064028008), (1385,0x19008604201e40d2029), (1400,0x1ea0d505a821810807c), (1405,0x1c20d904302100ac048), (1442,0x5e01f00e106c828c10007f03a0160070029), (1443,0x1820a304081fc0f2036), (1578,0x1a808604201e40ea035), (1586,0x1a80b404302100f2075), (1596,0xe106c828c0f2059), (1600,0x1680860420154032015)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4fb04c7824fc13920049003280f0c0e6e003d04be825dc08360a6706be8282c06e6098b05be8079c138a054f0245c358c13e903c383ea81f5c131e09c9041881d0c0e7206f5043a8223416fa037301b88299c131603c101e18122c159a0803063f80e2a09f701a304188367c0ce6074f03a581ce40df206f503eb81f5406fe038101b78262c14ce0b7d040c81b94160e041b0511825dc10ea04990459811ac132101a386cf819cc0e96081f040e81f5c0faa0ab900d182644127e09770413811ac1a52098f03f480e0414ce047f81f681262034b003706cf819cc0e9e07d703ea801a4012a01a504c7820d4127e09c9008b836040bba01e705be80dc41592098b016a8206413260db30288836da03cf083503eb81f5401f2088c80d2c069400d2003706cf819cc0ece0739037c81bd40fae07d501bf80dbc13160b7d040c81b94144a0db30511821d40e6e097d06ac8306c0ad6056f02958264c131a0945016a8050c1a2101a386cf81d2c0e72081f040d81f5c0faa0add055c825b4127e047e801bc1d9c0e9a074b039c8207c103607d703ea8251c006e0b7b04d18119c0e0201a303b68079c129209a902088102c0806094b04bb803ac00660069017f80ffc15ba01bb04b6826c408ff082d04538263c06de0b7c81ffc1f5c0faa0233011d8298c131e0945063f8263403f6020101048262c132603a1828682aba037707d503eb8252c0e02074b039c8207c10360add0436825b416fa082d0453403ae0fae07d500dd803ac1325039983a681d2c153d01e780d181dc40faa07d7001b82dec1346070104a38119c0e9e074d041082074102a0b8102068376413c60a6701fd8264c01de060300fc808041316098d0338833340a560945011d83774060e030b00968376c021a0835024d4068e0faa07d7001b82dec1346070104a38119c1be607670410820740346040d06ec8278c07f60993030180e64131e09f700f340e6603460b8103ea81f5c006e0b7b04d181c04128e040d0533803bc13c600e706ec8205408ce076703a781d340e860835049f819bc09360111008682cc4025901e785c081c04081a0a6700778205408ce085f042e82074103607d703ea8079c1062069303ec823540b4a03ff04c5814ac0766068f03388212c0fae07d504c5820c40df2049b01d08161c10220ddf01cc40ffe0ea2074d00d881af4042d03a1841881f540fae098f038081d440e9e0739037c81bd410c2085d01e782b0c088e0895053d81cdc16fa05af061f825f4055a0d1f06534079e03ce07d503eb8263c1702070103a881d3c0e960739002f80e8412ee03cf003e80a1c187e030b05bb80bcc13be01ab04bf40f3e0fae07d504b68111410e903a183ea81f5c131e070103a881d3c0e960739040f8206c15ba096d043a820b4079e0d610225830fc053b02af05be4079e0e020301014b80bcc03620dda80d1c1f540fae003705bd8268c0e020947023381d9c0e960739037c81bd41352041102058100c1296097700d1826c40ce60de904c78262c0466036f040c81b9416fa0a250511821d40e6e0add04be801a418360d59028383782034707d703ea8251c006e0b7b023381d9c1352040304bb8102c1296041104a48268c0e020df303a582084103a00a904c9822141bc201bb01fb80bfc0c0602f3017b808cc047602af04c78251416fa0835033782134134e088c807cc1cdc134900a983ea81f5c129609a303808251c08ce075103a681d2c0e860821040e8180407ee00eb0508805fc05fe00a90119808ec14c6098f04a2831fc106a093f033782134131a0cd500bc8129401f2050d00c6c085c131500f983eb81f54128a00eb03a881d341b6e04af04348086c0fee056b0510403ae039a01d906db402a60faa07d704a581c040e9a074b039c8207c10360a110436801a416fa0c3d04b6821d4105a0d30801bc1f540fae094706f981d440e9e074d03a581ce40dfe085d0410820740152070105a3803e403fa00eb00e78086c042e01f703728068c129203ff02848143412fe0d6304a2807a403ce09f505be825f416da05a704c7808c415120295018580a741a82014f02018063403160037017d80e8417e503ff80d1803e40152070100758073c03fa0b4703ea81f5c128e076703a681d2c0e8609930073822141bc202cd04f580bfc166e0411020580ffc05e6011d04a5837240c1101a386f9802a40e020b47007c807f40e9a075100758073c042e07d503eb8251c0ece07430206814ac0a2208df04a28264c01ce09ff016682ce41bb900eb807c807f40152070105a381f540fae094706f981d440e9a00eb010b821a4161601c904a48264c16de0b9e8075c03e403fa00a9038082d1c0faa07d704a3837cc0ea2074d040c81b9401d6040d01ff82524039a021b00fb8068c0ce2065102c84068e01f201fd06f9802a40e020b4703a881d340fae07d504a3803ac081a094900e68086c03ee040304bb8102c129603ff020881b940ece074f03a581bf40dee06f3038682084103a060900d1811fc07ee06050179813ec05fe03010240800cc00c20925000a81a560f6e0bb4823fc1c04039a07d503eb8252c03fa074d03a58284408fe0069017f8044c15ba0ce904b68379c16f9016183a881d0c0e7206fd037b81bcc0e1a07d703ea8263402f6017903908058416c504fb83a681d2c05e6043b017f81dac006501a383b3802a40faa07d704a3803ac07fe0609007c807f41be6070105a381d440e9a040d04a480734043601f702058252c0dca081904308217c1042081d0119808ec14c6098f04a2820d40d0e0a8502c88240c0ad205c500d18224c0fce04f98257813ec08cb04f901fb4068e103200f900fe837cc0152070105a381d440e9a07d703ea8251c01d6040d04a480734043601f70372816440ac6094501ff810440ece06f9037a82084103a011d0368811fc174203f70511813e416fa0abb00f48355201d706e5040c803e403fa00a9038082d1c0faa07d704a3837cc0ece075103a68218410be01a304a4826a4039a04670232803ac0435) (ReplayFast.packedGroup 2 0x48f01c180dcc10ea098b05be81cdc0ae60d5904be41946139207d503eb8252c1062081d040d8299c1afa03c701b98262c0fee0b7d02b9822341ab20bd68301c1f540fae094b041881ce4103a081b01e78106c0e6e0a6706be80f1c12fa037304c581fdc16fa05af82b983562034b003706cf81d9c0e9e074b039c81bfc10ba07d703ea806940346))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x55104b582024098704990249c20e40cb10173839c81bfc0dea086103eb81f54111a01e7039b8177412fa05b304d78263409860ca700b9812da091f073903eb81f540926) (ReplayFast.packedGroup 0 0x1546132604fd05578162c0a12085304bf82a8c12fa))))
def a2 : List (Nat × Nat) := [(27,0xc105180d803e00d), (84,0x16007f835c1820a805182000bc03801b00d403200d), (117,0x3fc1820a303c816403200d), (124,0x3f41e20ed043021005a00d), (176,0x53819c0a303701780ba02c013807001a004), (185,0x2000ff07e83c41a00c1058028c0e005f024811c08a00d), (198,0x160070021810808002f01600a0020), (209,0x4a01fe0c1054028c10207903400dc05200d), (210,0xbc03fc1f00c105182040f206802c00a403e00d), (221,0xbc04a01f00c1054028c10006802c00e006a00d), (243,0x1fa0f1076830414600d), (334,0x1f808604201e40ea035), (460,0x3e013008003c81d80d005801c006402c00d), (464,0x3c41c20de06b8324182060), (481,0x3fc1820a9051827810207903800b005200d), (487,0xc105a828c11802c), (511,0x7f8304146079034817c05201f), (562,0xdf06b831c17c0b7059029812c036), (575,0x80030417c0b905a82c0140040), (581,0x7603901b80d406803201840a3046021810804c), (583,0x1fe0d006082e414608103c817c08200d), (585,0x8003fc1ec0de05f02f417607e), (609,0x4001fe0f606f030417c0bb05802800fc040), (636,0xe806f83601ae0d006482f816e0b20530220090036), (637,0x9403fc1820a304f02040f207103400dc05200d), (680,0x5202000ff07b03c41c20de068032018c0c1058028013c096049022810c08403f01a00c005802b0124080008), (727,0x7f83f41c20d006682800c005f), (769,0x1fe0d006082d414608103c817c05000d), (808,0x1fe0f106082e014608103c817c05000d), (842,0x2980de04201b00b804e022009002800c004)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x81d040d810ac11f2059504a480f240bb20017006d81fdc03ce0b7d01af80d74139a049704c58183c132a0b370298813ea04f7068500c0800dc0faa07d700d182dec0232036b01b480d6c13160b7d040c827640c1e00570418809ea00af074f03a581f5c0faa094b06528015c0ca1027b83eb81f54131606e5040c800dc0ece074d03a181be40dea042b0668822c40a5e053104a48338409f5018183ea81f5c03460b7b001b81bfc02ae0181041880f8417d60685021581864131e035b013d82df4116209d8830cc1f5c0faa042b041882824128a0069001b81d340e9609d5047c82524002e00db04458078a07c3083103a881d2c0e7207d703ea80d9c06c6035901b08262c16fa098f03728223403ce073702ec825f40b2e0c1b02a78251418f209f50108c26bc029d0181804a81f540fae01a305bd800dc0e860739042f821741296020d00c081c0406ce036301ac80d8413160b7d04c781b94111a01e7039b8176412fa05a1060d8153c095209f480c0c1d0c006e07d503eb8068c16f6009504a580834030200db00908033c129209d905be80d6c06ba0d9d04c7408360fae07d5041a8209c1b5e098e80c0c1a140302003703ea81f5c03460b7b008c81d9c0ea2074d03a181ce40df206f50108809ec131e09dd04e48078c131a036d01ae8083416fa0b3f04468079c00420017001181cdc0bba099304a4825f412060519040a810b402f603b9065f80a360a8a04b50260409ee0d0a0297001b81f540fae01a305bd804640ece075103a781d340e86073901b480d6c04f6098b00f182df4051a0819037282db40c1e091b059f831cc004203d982878264a0423068503ea81f5c12960297004a800dc03460b7b008c81d440e9e0743039c801240422036901ad809ec03c60b7d01468024416da024f803c8246a0423068503ea81f5c1296003700d182dec0232076703a781d340e96074304c78272403c6036d01ae8083416fa0b3f00f38005c0bba094904818274c07b20c2480f1c04c4006e011903b381d340e8607d703ea8262c1032060f059f8005c12920d9706ce4068e006e076703a781d340e960743037f81f5c0faa067300d182fac034a033b00f18299c085a040f006e82524002e024f04c7820d4127e09c9008b8012415720b3f003480334012a04fb0061836040422019b02ed8264c0c320db68127c00dc0fae07d5037f8068c17d601e30533810b412920017020f825dc081e0767037c83534034a00dd019d81d340e960743039c81bd4103e081d012780dd416fa06510034813ec11160a6d06dd807440422094504bf8264c167e03e102fa82474022e0a2304c8821d4104e0d2903f68289a0ca3074b039c8207c103607d703ea82ae415ba099104b68209c114d024f83eb81f540dfe01a305f58078c14ce041f04bb80694006e00dd019d819cc0ec2074f03a581ce40dfa06f7037981c341316081903728093c0b120529028f814c41b72094504bf801a402aa0bbb056e82a8c0787092505b14093e0fae07d504c5800dc0dfe01a305f58078c14ce042d04a48005c083e097700d2803740676076703a581ce40df206f502b3815cc07860b7d012780f8415ba096d04cc821d207c3003703b381d440e9e074d03a18207c103a07d703ea80a5c167e0117008d82644127e082701f0816be0b82028c81e1c1f5c0faa098b0372800dc0ece074b039c81be40dea0a23043a81cdc15ba097d0034836e4183501e383ea81f5c0dfe01a305f580cec034a003703b381d340e960743039c81be40dea00d5008780f0c070e037700f18262c16fa056702b5815cc13b20a2304c9821d400420b3f056e40f0e006e010f03ea81f5c0dfe01a305f58069401aa033b033981d9c0e9e074d03a581d0c131e0835049f8272415720069004a836040bba01e705be80dec1316081906dc836dc0b12099302b980084167d033b80d2819cc006e07d703ea820c408560a0905338251401aa033b01e18263c11f20949027d828bc0d7201b90258c36dc132503c3819d810ac14ce003703b381d2c0e7206f9037a81f5c0faa038701bb8078c13160b7d02b381b941b720a23060d825720677003702158299c021e01a503b381d3c0e9a074303eb81f540126033b01c38078c1316056b035d8264c00420b36819dc20c40fae07d504c7827241b020a7c80f1c19cc0e7206f9037a81f5c0faa038701bb8262c16fa081903728289414460d5904ae406960ce6003703b381d340e960743039c81be40dea081d040d81f5c0faa094b05c08275410620d2f021582524131e07f703fd8299c002e010f01c380ddc13160b7d05128288c10ea073704be8306c1ab20db902b982cda0347003703b381f5c0faa0d9f00f180694067604fb00348068c129609d502158263c07020a6680d1c068c085606c1053340cee0ece003700f1806940ce6074f03eb81f541702042d0533835f4021e06c101c080dcc131601a304c782df40dca0095041a8360403ce05dc80f1c19cc0fae07d500f1803ac13160949040c81b9418f20db706668161c132609b500db806ac128a0b6f04bf812c409ca090904e18256a034b003706cf81d9c0e9e074b03a181f5c0faa01a5017f80c040606033b04c7824fc022e04fb05c08068c0786004902148019414ce007103568023a09f7074d03a58123e0fae07d504a4811b6002e0032819dc0c0405fe003706cf819cc0ece07d703ea80dfc09f6098b05c0820641b6501a5801b8367c0ce6076703a681d2c0e860739037c81bd40fae07d500d28252c1702083104a48005c0066033b04c780dfc0702036f04c582df4103206e505838288c10ea0499039b811b412fa05af059b40cee0e96003703eb81f54034a0b8104a48005c0e9a0d9f00198055412960831033981d9c0ea20743039c81be4127e09c904998045c128a014f059b8054414ae0651020583534091e033b05be8223403ce0173039b80dfc12fa098b032cc26bc0aa3054f04fa40cee067607d703ea8251413920d9f033981be40dea037105648262c05b202d5040c815cc0aa1) (ReplayFast.packedGroup 2 0x9d8830cc1f540fae01a305bd809ec07c2098f04e482754106a068500c0800dc0232076703a681d2c0e8606ff037c81bd406be035d04c5836741032094903078005c01b60c51059b8264409f600390298800440b0e0ccf04bf8151c0a76054b04be82fa4191e07370611825b207c307d503eb8263c139209d5041a81a14006e011903b381d340e86))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xb7d04c7820640dca01e7041a817741236073704be8306c0a9e058b02608082c0a0e08570263815e20303018103ea81f5c03460b7b001b809ec07c206190328c2df400ae) (ReplayFast.packedGroup 0 0x9ee1316))))
def a3 : List (Nat × Nat) := [(43,0x12807e83041500a303400dc06a00d), (192,0x3e41820a304081a003e00d), (209,0x3fc1820a304081a003e00d), (210,0x7f83e41820a304080a003e00d), (241,0x4a42000f9078830414607f03000e003e00d), (262,0x9703041620a303f80dc05200e), (264,0x2900cd064031414606802c0140092008), (295,0x3b01600a304601b405600d), (317,0x2000fe060828c13c08c04302100fe07c038018003e00d), (326,0x7e83b01b60d0066823009804b), (413,0x7f83e41820a9051820403e00d), (481,0x12805402300d004c02100e006a03001600a404401c0090034014006), (492,0x1f20e106c8218108056), (496,0xf906082a414608103f81c003e00d), (566,0x11804c0160070037010007c032008), (583,0x11805182600b003801b808003e008), (600,0xff06c030414608604201800ac00d), (637,0x8c028c13005801c00dc03e00d), (680,0xfd07603841a00cd062028c11804c), (727,0x2e00ff07803bc15e07103601a00a0030), (808,0x4a01f20c1054028c10c08403e01a006e00d), (812,0x1fa0ec070834019a0a30460130092045)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdb04bb823f413b203cf04bf82df40e6e097d01c382d04041a044b00f480cdc0436021905b7814e4034e06830372833c407660993065f812c6177e044f829e8164208970815037c81bd40fae07d504c581a0c0dca0d9a81c3c205400a6003706f981be40dea07d703ea8008400460993052c81464150e094503fd81fe4066e033b84c581a0c199d033783a881d34037a02ed80f48086a050b07d703ea8298c046e098f0340829920503003703eb81f540502043106de8299c129200d505c040a060cd600dd0029800dc0ece074f03a681d2c0e860739040f820740fae07d501408299c1b82012d009882cc40042001700118264c12920519040a82e04112e07e703fc82dbc193609c7055c813d2050300dd0029800dc0ec2076703a881d340e960743040f820740fae07d502168103c083e042b04a4813ec12ee094b000b800e417ca0b3f059d82cf40022071104bf805fc0092004f04c8824fc104e046b0694824f40fda07e302e08263402f2098f03a881d3c0e7206fd037b81bcc0e1a07d703ea80a2405160147052a82364128a0b7d051382d8a02ff074f03a582702013b009d00314037600a6003703b081d440e9e074d03a581d0c103e081d03eb81f540ed6010f008c8045c02360b7b04c8824fc14ce082706948263c127a07e903f681f9c0fc605c104c68037416fa0a55014580cdc052a029f014b805e402fe066b04e98107c08560431024c8252409f609770522800e40022097f029380a040b36014704a2812bc094a09b48140c1c440faa07d704a582df40e9e074b056e8017c00c2016100d2c02940649017f83a88014c0faa07d7001b8046416f60117049f8263c1322011b0413824f40b82074f052a80a2c052e030b014a8043c14ce074b03808367c01d60b81021481074046609770030802f6017a0bd88075c00dc1b3e07d703ea8252401d604fa806ec1f540fae0037008b82644103e081d008c82dec104e0d2903f1826340236093d02e081fb40fd2093f04c78043c14ce076b002981d940ece075103a781d0c0e7206f9037a81994093203ed02258288c12ee06fb05128034c0e6e097d02a2803740e0201a506e1805fc052a017b0145812d403a30b6d0260406960faa07d704c781d440e9e074b05c0810a404660197861780a2201bb07d703ea81cdc12fa054503998034c0e9a074b04e9810ac1292094b001e803740066088b0536800e403a2094504bf8347c000e018182f1813ba01bb07d503eb8252c12fa098d04c781d440e9e074b03a181bf40dee06f30386801a402fe02950031805ec0516004f03df812d401630b5700ae4014e006e076703a681d2c0e8606ff037c81f5c0faa0181002982fac0d0a0197012082dec034a0a63017680e1c046e037505338251416fa042d02078037412920d4d000b80da4016a0b37008b82644104e07d503eb800dc0dfe005305f5806040d0a0197012082dec05da03870533810b41292001703a681d9c0e9601a5053180dd416fa00dd01b481d0c046e0945037c8103c1a9a00b5059b8045c1322011b00bf80a040ea20739037a802c41126091b03f481f8c0e6e049904c6825f41446017b02a2812d40fda04c0805ac1f5c0faa01f900fd807fc1326098d02fa81454124100b183a5800dc00a6019703ea81f5c030206ff05f581a1404820b7b00d28298c05da037505be80e1c14ce042d006e80da40162006904a482764083e023704a280a140676074f043082174022e011b044981fa40fce049902258113c0df60989001e828c400c6097f005a80f86000a00ae81b4c1f5c0faa0949037f82fac13b20a6d06dd80c5612fe0a9504c940bb6030207d503eb81bfc00a60beb03428065c04820b7b00d28298c006e076703a781d340e86098f063f820d41392093f0495826340bb6011700f3807ec1b020b7d05a080dec002e0a67021682522048307d703ea80da406ba098f05be820d416e209c900f381762032f07d503eb81bfc00a60beb00c08090416f6019704a5820c40856088101f04065e006e07d503eb8090416f6011900cb8262c0dca0819037f8014c17d6068500c081d9c0e9a074b03a181ce40df206f5053180bb4131e083502ed81764120608ef00f382df406be031506ce82524002e00db059b82ccc166a0033001c831c40a62001101718161c199e097f03148107c0a9a0a4704bb82464064d02ed83eb81f54131606e5040c81a140e7206f9037a808dc06b6094505be814a41836058704be814fc0e6e0a23043a40906032e07d703ea8262c0dca0819037f8014c17d6068500c0800dc103e081d00d28298c048209450294836dc199a058702c48264c136a098d0259812bc0fce07f905b780bb4050204b1008b813d61a5209908258c00dc0faa07d7037f8014c17d6094906de80084030201a5053181a140ece074f03a681d2c0e86081f040e82cdc1682003306c6806b408d603e304bf8193406cf04e3031440bb6030207d503eb81bfc00a60beb00d28298c0482098b04a2814a40dca08190666836dc136a04af03fc800dc1326002104c68065c0d0a076703a781d340e86098f06c782b34127e05b7008b82d041b19024180c081f540fae06ff002982fac034a0a6300cb8262c006e075103a781d2c046e098f063f820d4127e0a8304c682b34022e004902db836041a1a009300a1836e40961019783eb81f54131606e5040c81bfc00a60beb0342806040c1e0b7b00d2815cc14c6058902948143c128a0993011b80804131e013b863f8263200a70181001b81d840ece074f03a181ce40dfa06f7037a81bcc0e1a07d703ea8367c16ea024101768263c106a0b7104e4822840bb201e705be80d6406e20b7b04c5824fc18fe05b702da82064022e038b0401809ec12920db300d18024c0162019702b980ffc1476008d05578162c126606030029813d418d6094504bb825fc18220919038a804ec19be0c0e813dc2e0404760b6e80d1c1d9c0e9a074303eb81f5412920ce106d9406060ece073903eb81f5403460b7b00c081c0406ce036301ac80d8404f5) (ReplayFast.packedGroup 2 0x7d704c781d440e9e0a5501458323415ce0261029ec23041319038783a881d3c0fae07d504a5827541062042b01c34033e01ba0053001b81d9c0ea2074f03a181f5c0faa0431006782524002e00db05f28252c13aa083101c3c263c14c20da88067c10c401ba0053001b837cc0ece075103a681d0c0e7206f9037a81f5c0faa081505c08033c01aa))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xb7d00f38178c111a073704be815641092098102608190c10b60a2282a2c1d0c070e020d03a881d3c0fae07d504c7835241b520daf02cd814fc16fa067705c9414fe0faa) (ReplayFast.packedGroup 0 0x2acc1f5c0faa))))
def a4 : List (Nat × Nat) := [(41,0xc1051820403e00d), (78,0x2500a801c00d4066030014809802a008), (88,0x3280d405a026012c084022009002800c004), (90,0x7f83e41920a304b01840be01f), (94,0x5e01f00b904001f40f206801f80dc06a027), (103,0x7c830414607f02f00e403e00d), (110,0x1820a302f00fc03e00d), (117,0x8c03fc1820a304c01e403e00d), (157,0x7f83c41d00c104302100e004e), (191,0x13609402d815003e01c00dc06a029013005802a00d), (192,0x7e83e41b80d806a8310128054), (203,0xf005402000e206e034014007003501800b4052008), (209,0x10007f828c14009803c81800bc03e01c00dc03e00d), (210,0x2f80fc04001f40d805c01e00d404a015), (232,0x7e83701a00cd06502300da04c), (288,0x80030414608103f81a40c200d), (317,0x1820a304c82240f2069), (320,0x8c03fc1f20c1051817803e00d), (322,0xf907703401820b005181a4092029), (374,0x16004001f40c205e02c01540a0020), (394,0xff07e83e41d008604201e00ac054), (411,0xb002000fa06102f015409200d), (413,0xf906c03401820b8058028012408a04302100c0040), (435,0x10007c83d81d00dd06c035418a078), (436,0x8c03fc1fa0e8060828c13007803080e006e008), (451,0xb803e41820a304001fc05000d), (496,0x13405a015407803801a80c8048019), (549,0xf906082e01600a304c818008000d), (551,0x8003841bc0db06c034019a0a0), (600,0x100070836c1b00d706803341820bd05a828012408a), (634,0x7f82c01540a6047021810802e), (670,0x7702c015e0a3043021009c02e), (671,0x2e00f006082c015e0a304001fc0fa00d), (674,0x17009703e41e00d806a83041700a304001fc06e00d), (684,0x10007c83c41aa0c1058028c13c09204602280f800d)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x84d021b812bc10060b31026780e2c1b2e0cf2826bc0e1c17020a630216820540faa07d7014082dec01ba0053001b81d9c0e9a0743011b827dc128a0b6f029a810dc16820b3506d782d24041a04d7034080a0c0c4602e3817180d0a09af07d503eb82dec0e720c7b04c680974068602e3029f818940c4605f305be410de0fae07d500108005c150e099280f1c0e1c085a0b81040a81f540fae028105bd8037400a6003703b381d440e9e074d03a180254052e0b3f01068005c00460a5904a28078c1b56098e80f1c0e1c102a003703a1803740ece074d059f8005c085a002303ea81f5c00420993028c80ee414b20945014082dec170200950106804c402a6097f00678014c1be606f9037a81a0403c60d97065f80cdc092e080705be8111c1131015381c3810b41702081503ea81f5c05020b7b00678037400a6003706f981d840ece075103a781d340e860525047e80d5c02a606830340819dc1316021904c782df403da097d01e5836a416920017000d8008c112e0c9b014b80f0e0e9e074b039c81bf40dee06f3038682b74078503cb83eb81f5414c6023704a282dbc1461035783a781d2c0e8607d703ea820c4105a0827010681bec1322009504dc40cce0092006280a9c0e1c11fa0525021682e04102a07d503eb80a0416f600cf006e8014c006e075103a781d2c086e0017001180ed40fce0b6f064d8054c131e023706d480d4c052e0ca5055c8015c017e08ad05be8098418e1015381c3820540a4a042d001b810dc0046001701dc80e3c072a039301da8326c16de07e703fd829640faa07d700108264c00360767030c823f41702028105bd8033c01ba005306f981d840ab2034d019980cc402a50333839c824640faa07d705bd81d3c0e960ca502e880a1406660357048180f2c18e1034d839c824640faa07d704c982dec0ea2074d037f81bf40df206f7037a81bcc0e1a0049005b802fc13ba08ad05f482dcc120604d70281831c40ac6034d010c802bc03da0713001e82d8a0ba30739048c81d3c0e9606fd037b81bcc0e1a0063044e81c4c007a0adb043a8116612360b6300f68279202a70037006e80a040faa07d705bd8033c070e0b81002881ce41232081502168005c00460a5900108264c0036005303b081d9c0df206f5009880d240166015706cb82734092e0cbf01e5831c41206028500a940f2e05c602cf005c822dc01550153839c824640ea2074f03a581bf40dee06f3042e81c340fae07d50481822b404be0273013581774131a0ca900f3823bc14ae045906518054c0796071505b181516195608d68028c1f540fae0b7b03a781d2c05be005101128018406920c710481809bc1159043781c3823f40a4a042d05c0820540faa07d7014082dec019e00dd0029800dc0ece074f03a681d2c0e860b3f059882d0416660b3505a4815141b2e08f902ac8125c0ba20437016f8014418e207af0652417460e720559048c818640e9e074b03eb81f540e160bbb00278174414c60063056d800f412da091b069f827940b5b01ed04be410de070e08fd039c81d9c006e005303ea81f5c05020b7b03a681d0c01ba0b490292810b41682054502ac82464102a00cf05988365c092e0b33030c81bf40dee06f30386810dc12fa0737039a807b412da091b0446827940b5a02a9015e82ebc06510437801b8014c0faa07d7014082dec0e9a0743006e81d9c169203870292810b416820545039c810dc089b0a5104b6410de006e005303ea81f5c05020b7b03a681d0c01ba076705a480e1c0a4a042d05a081514109208fd039c81564123208f9059a82ccc16860b3f05c08033c0ec6074f03a581bf40dee06f303868207c0e660add001e8174416a60a630031834fc0bb20adb00248079c11de032b004280c3c00d9038783ea81f5c05020b7b00678037400a6003703b381d440e9a074b03a181bf40dee06f303868252409f60017001c82f94167e0b41059d82cf40022071104bf8149c070e020d02268103c083e04370215825dc02fe004900288013c14860619044582a5c128a099305d88174c0e6e0add04be8298c108a0a31045d81f9c094208ad0695826320ba707d503eb82644086e0739040f8206c12da08750453811f416fa0893029f81f8c0ba50619839c81f5c0faa098b0279820640dca097d02c381cdc10e2096d021c821d20ba707d503eb826340e1a06fd037b81bcc0e96074d04a4800e40e220a4303a881d0c11160a9704a28264c1762054380bc8240c04ba0d8e8279c1f5c0faa05428226c1d0c006e07d503eb80a0416f6074d03b3803741292001705a08014c17ca038701068033c09f6074b001c8004412fe0527059982cfc0a8a0681022681cdc12fa04f302a1c262c10320c8a8279c1f5c0faa0767002980a0416f600cf001b82524002e074b03a6800e40e8600dd059f82ccc09f6001104bf8149c17ca038705a0808340a8a044d039b825f40ab206810003837cc0ea204f300f78151c0431000783eb81f54000e039704bb413de0fae07d50342413ce109204fb03eb81f541292001703a581d340072001104bf8149c1b86088b054b8251413260593068f8188c117604f70279411360ab20681039c81be40dea07d703ea825b410ea03cf048d81124089a043904bb816ac1012097d02e98279403da054302edc213c131505d383a781d2c014a0adb05b88338a0a8707d703ea8150a0ba30559034081f540fae0b7b01c381d440e9e0739037c81bd414aa0d4702ed81744148e05e904bb82464064a032b065180c3c0c32096d043a8246c0892043902e9816ac1012097d02a1c150c03da068584c5819ce10320586830cc1d440e9e06f9037a81f5c0faa0737001e825f41092061906b2822041959061983a781d2c0dfa06f7037981c3400be00630114808840c07004f046b417460faa07d705bd81d3c0e960739037e81bdc0de6070d03138188405c60b7102ca822740ba20c7101a382eec00be005106378246a0bb707d703ea827640bc6088d0366825a4007a0ae104a2415660d020739037c81bd40ab1) (ReplayFast.packedGroup 2 0x28105bd8033c01ba0053001b837cc14c604d704c7820d40d020503011d8149413160d9d029782a141b2e0623048180d3c05c5052583ea81f5c131e083503a881d34066e01bd05be8085c03ce06e502ec4140e0faa07d7026b8263c0d02083501c382e0414c6042d040a80a0416f600cf006e800dc0ece074d03a181ce40dea094505b7814d41b1e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x7d7014082dec019e0835047c82ae40e9e006102168205401ba005303b381d340e86034f0598810dc017e07e701a18240c115904d783eb81f5402a6097f01c3810b41702) (ReplayFast.packedGroup 0 0x292c0cdc0ca10503826b800dc0e96038705c08078c0faa))))
def a5 : List (Nat × Nat) := [(3,0xd50518254032015), (40,0x3f81e20b0054028c11c07d033817809203e01c00dc05200d), (169,0x8c03e41aa0c1051817803e00d), (241,0x9484601f20c1051817803e00d), (369,0x17e07f03dc10007f037017807c037), (409,0x12805400e006e03001780a4048008), (422,0x16007f03c41b00d506403041680b0051827012c08e04001f40c205e02b00f807003701a80a404e01c00b805001a006), (427,0xc1058828c0fe03801b80d405200d), (451,0x8c03e41820a304c017803e00d), (481,0x4a01500a30340130070035014807001a006), (485,0x7c835419a0a304c81c40d2029), (539,0xf905c028c14009904400dc03e017), (550,0x7883341600a3046021810802c), (556,0xbe03c417a0b0051823010007d03a018408403c0160088038012006802800c004), (619,0x8c03e41820a3034817803e00d), (633,0x4001b00d50668304146060), (635,0x4001b80d80680304146060), (641,0x14108c03e41e20c1051817803e00d), (658,0xb004a01f20c1054028c10c08404001a00c205e02a812406e00d), (673,0x29c10007c83c419c0c9058028c0fe05e028013c08c00e), (674,0x7202a00fa07203601a80d0066026812408403801a80c0052022009002800c004), (726,0x19808604201f40c205d), (744,0x2f812808003e41e20d806a83041700b0054028c10007d03080e006a029013007001a006), (749,0xf10688218108060), (769,0x3901a80cc06402100dc0520270110048014004), (780,0x8003601aa0c105182780c000d), (825,0x4001c20dc06c0340182060)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x94505b7825fc12fa0d1f04ab8173c13e900b3801b8033c0e0207d503eb805940136093f05bd80b3c106a09dd04c6826441b3e00dd0029837cc0ece075103a681d0c05e6043b018380d5416720903012e80d1c004200170011822b4127a099303f681f9c0166068700c6402ce106a081503eb81f540bba01e705be802cc1316051102c38225c07760619040781074113100b3840a81d440e9e074d037c81bd40fae07d5010d8085c03d201ef018d8144412fe059100968225c0776038f02b1811f4191d009b80b2800dc019e070106cf8037400a60df303b381d440e9a074303eb81f5406960271018480c04167e002104c98026c05e602cf016c82dec0b6a066f0235819540ad6018c804dc1f540fae003703a1803740ece074d018482cfc0042099300118005c016600cd018080d240262034b013882e0400920165041a82054019e070106cf8014c0e9e0739037c81bd411da051b01a98251416de0c7b04018225c173e03bb04c680f5c07b6041d04bb81944037e097f01c780e540d02066f017580be4018e0bd9015d8026c16fa012d00f3833dc0932065b8323815060a820a228175c1f5c0faa0977037c81bd4059e0a0d005c80bac0cb600ab067b81a1612320b7c8340c1f5c0faa0c4905bd4194602ca00cf03808037400a6003703eb81f541b6e0b7b01678374a06a707d703ea80d4a0613034b0138800dc1702004900b28033c0e020d9f03b381d3c0e9607d703ea82ae400ca0429050581aac0d5a0945053380c240d5e035380e18072412fe098b03438186206130037006781c040faa07d705bd80b3c128a071306cf8037400a6076703a881d340e960743037e81bcc05e6043b01aa80c1406120b390135809bc068e00c700a78006c0fa607ad06a140d2e006e0b81002482054019e070106cf8037400a60df303b381d440e9e074d03a581d0c0fae07d5004a82d0415720a5f00108005c0046042904c980ed40a36051100c6409c60696003705c08012402ca00cf03808367c01ba005303b181d9c0e9e074d03a181bf40dee06f303868207c0fae07d500478022c0f8a0677018082cfc06a60021000d80b4c04e20993068780be405e6098d028d825f4032a0db70328825fa0cef0b810024820d4102a070106cf81d3c0e9a074b039c81f5c0faa0ab90032810a400e20a6706e280f3c111a012d04bb82df4060e093b043640d2e006e0b81002480594019e070106cf8037400a6076303b381d3c0e9a0743037e81bdc0de6070d040f81f5c0faa0b7b016780d2c06920301004a82cfc06860c17017c80bcc011e0021000d809ac131a019504c98343c12fe0dd3028d825f40ca30da104a282dbc0ba304a105cd40d2e006e00cf038081f540fae0b7b016782e0400920165041a8367c01ba005303b181d9c0e9e074d03a581d0c0e7206fd037b81bcc0e1a081f055c8019408520a0b0389825140696008f004581f1400e203cf0446801bc12ee0b7d05a98301400360b3881a5c1f540fae0b7b05c081c04069603030552836841ba6099281a9c0594106a00cf006e8014c006e076303b381d340e860739037e81bdc0de6070d040f81f5c0faa013101808033401660b3f000d8343c12fa044d03808367c0e9e074d037e81bdc0de6070d03eb81f540e6600750038804b415e60a67020e825dc06a600b90165802b40a7b02b5046b40d4e0e0206fd037980be4018e02a5015a8350a02cb0b81001b8033c0e020d9f006e8014c0ea2074f03a581d0c0fae07d504c7808cc02ca082d0413814fc0df60991004a80a5c00920287014cc01e4011d016585c08033c0e0207d503eb8263c046600dd0029800dc0ea2074f03a18059416f60da9016780d4c05320c3701a1836bc04c2025d029e415660fc6098c80b2c2e04019e070103ea81f5c131e0233001b8367c01ba005303b081d9c0e9a0743040f8207408960503014d82d240042001700118264c0ba20991069481f9c0ab201650140817ce12ee05d3820e8299a0ab30b81038081f540fae098f01198205410be085d040e8206c0ab105d185c081c040faa07d704c7808cc102a0d9f03a781d2c10be085d040e8206c00920ab9052f8156611aa0429044b814960a2e05a48281c2e040faa07d704c7808cc1b3e075103a781d2c1bb6028701448296c070e0b7d00248234c09af007d00324112e170207d503eb8263c0466075103a781d0c103e081d004a80a5c1bb6028701448296c16fa08d3003c80e1c0092026301338023c131a046b01f1c1f8c07c5038783eb81f541322046b02e0824f202cb07d503eb8263c0ea2074f03a581d0c0e720861042e8207c103a0ab905dd8015c15ba03c304c88246c11b2046b0694816c4050e093d03f180594053e05c101a6c05ec1319028183a781d34025a07d503eb8263c0ea2074f03a581ce4021a087500a9c01fc00f60abe8067c037400a6003703b381d440e9e074d03a181ce410be085d03eb81f5402a6012f014a82cdc0042001700118264c12920519040a82e04085a03b5052c81fe416de0c9b00678263c046e05a306d482dec1a0a0a6706cf8078e1b82012c8067c00dc01ba074d03b381d0c02a60b37000b81f5c0faa094902168008413260519001182054076a0c9b05b781fe40fce0a5901dc82e04003600690197804bc00a60df303b081d2c0d020d9505bd8033c1b2e0497022583664101a0b7d019b825fc11fa039301ca80d340ba10153806e800dc0ece075103a681d2c0e86073903eb81f5405020b7b006780e1c102a0b8102168078c09ae053f029281a0411f2050300a982ae41b2e094505b78264413ba053502c982134086e04af04c6833cc167a09b50252825e41b1d053f83eb81f5410620827055c826420a4b07d503eb8263c09ae01e301c3810b417020815014082dec019e00dd0029800dc0ece075103a781d340e96074306d480d4c16920017021b81f9c19360a5f055c802fc115a026101a14054e09ae01e303eb81f5402a6097f01c3810b405020b7b00678037400a6003706f9820d411f2050306cb814940895) (ReplayFast.packedGroup 2 0x27105be8079c111a02bb839b825f41a3e09f48138c1f5c0faa00cf0380802cc03920b6f00e68073c102a01bf04bf8250412ee094500b28026c127e0b7b05c0800dc1b3e00dd002981d840ece074d03a1822d403da0301059c825f40036095702cb80f0a03df08ed03a881d340e7207d703ea81a1c0cf6098b010c82df4039201cf00df807b403de))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xb3901928006c17720917021480f0a057707d703ea825fc106a073900f3822340a9202ba8138c1f5c0faa00cf0380802cc037e097f00e48251402ca08ed041a81ce41556) (ReplayFast.packedGroup 0 0x2eb848c80ce40602))))
def a6 : List (Nat × Nat) := [(77,0x60828c13206802f00bc03e00d), (89,0x60828c13206802f016003e00d), (103,0x1f20c1051817803e00d), (169,0xf005402000e206802800f407003001680a401a008), (178,0x3c01820a304c817803e00d), (241,0xa003e41820b8051823010004101f00e0060020), (247,0x5802020f1060828c13208003c81780b200d), (312,0xc105182640d006102f017403e00d), (320,0xa003c01820a805182000d004101f00e005200d), (332,0x25c0ae03680f806002f016809801c00d), (349,0xfd07883841a00c9060828c0a800d), (373,0x5e41f80f1070835c1920c1058028c13c099047823011008003e81d00d005e02e00f807003701a80a404001f00e006001c00d), (422,0x14e067021810806e02f014009400e), (425,0xf106c030414609e03c816409200d), (451,0x1fe0c1058028c0de02e), (497,0x3b819e0be05802bc1540a6), (549,0x9483fc1e00c1058028c13208003c80f806e00d), (619,0x25006d03400e006002d014809801a008), (641,0xb804a01fe0f006082c014609904001e406e00d), (658,0xf807803a41cc0e406c835c132068), (670,0x3c81d40e406a033010806a022009002800c004), (671,0x12806082c414606801c00dc052008), (672,0x7e83741aa0c105e827812408a), (684,0xaf047821810804e), (744,0x6c035c1aa0cf0668324110048), (745,0x1fe0c105a828c132040), (761,0x7f83041460990430210080034), (813,0x8003f41f40f407603541820bd04f024811407c), (827,0x4b82500ff07c03c41820a304c82000d003e01b80bc05600d), (832,0x17e07f028c10007902f013c06e02f), (834,0x7e02c014608c043021007a035)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdbd04a582ab407ea040f032a828b414ce05bf02cd80a0405360a0080b2c1f540fae018904c78026c0166098b00fd82634107e01f904c9807f416f601ff04a481dc400a6003706f981d9c0ea2074f03a681be40dea0d9f00e6803ac042a012f014a80bfc02ca0287052d8357402d60b7d0474825f411a60b6d03f481fac00fe066506a5804b4049e049680b2c2074103607d703ea80ffc046a01648127c1f540fae098f04c681284107e0b7b03a881d3c0e7206f9037a8218c10ba0287052d83574149a0b7d06898234c16da0a0705138288c12fe0643030980ae4142a05ee80c4c1f540fae009b00598262c03f6098d041f807e4132601fd05bd807fc129207710029800dc0e9e074b03a181ce4127e066f02d9824cc009208e9006d81f8c02d2018900e6803ac00d20093017f82ae400ca008f05268282c00e20655023e821d2031307d503eb807f416f6066f00fc8264c12920767037f81be417d605930516802d4081e0aac80b4c1f540fae01fd05bd807e4132601fb04c6820fc0b6608e903f3824cc0dfe059901ff831fc17d602370067c145414e500b383eb81f541292009b0029800dc0e9a074b040c81b94016606870067824cc02d20b7b00c48264c03de0529038080ffc18190189801b802cc019e093303ea81f5c01360819037281a1c02d20b7b049f80124129200db03b681dc40e9e074d03a581d0c0a1a0db700fd8084c131a003302d9812841a760069004983024011607e700ba82ae40d8605970539405d60b320283063f405a60fae07d500fe827cc04060bed02c44033e016606870372820640fae07d504a48026c0eda0053001b81d340e960945006781c041b3e01d3001980bfc02d20b7b00fe80b3c13e6020305cc8162405ee0993011d827fc0a12094b020d8319202e702b704bb405a60e96074d03eb81f541292003704a28033c0e020d9f004d81db403a60033017f801a4065e00b3002981d3c127e09bb00b982e6402d10173804d815cc0d0e083503728206400a6073903eb81f54047a09ff01188176408360c7f00f3823bc12ee098d05be8246403f60201015780c940b12058b04c98142418d50169804d815cc0166093f03a581d340fae07d504a4800dc128a00cf03808367c0eda01d3001980bfc02aa0687041a81b9410320771002981d9c0ea20c0d00a88053c073202f104c98295c05b2016902da816cc131a017500fd805cc0b120b7d028482ff412fd0175814a8024c0e9e0743039c809f40b920c8701278023202d307d503eb8264c0dfe06f90431819540cba046706a6813fc09fa0509042c8136c0312097e8067c02cc0d0e08350372820640fae07d504a48026c0eda0771001b81d3c0e9a074b04ea80bac01b60b7b049f815cc009202990019801a40126089d06c080a1415060ab9021581afc14cd00b38372820640fae07d504a48026c0eda07710029800dc0ec2098f00598033c02ea0683011c80bac16f6057306de80a6402d102eb80fe8183a04730239011b806c20533021300eb8162202d307d503eb8263c0dca094903a881d3c0e9a074b039c800cc02aa029500a780a1c02d20a5504be82df4135e0b6d02a8405d60faa07d704c7825240ea2074f03a681d2c0e860739037e81bdc0de6070d03808367c03a60231001980e6401260155014a80bfc059e02d3016580544029e0a8d014480a1c05e20b7b052b805d40e2a07ab00b48263411ae0b6b0572835741a760721014c809e2019f00b303ea81f5c131e06e5040c825240136076d0029800dc0ece075103a781d340e9606f9037a80bac0e020d9f00e9808c400660aa101cc80a54132602cf016c80a24050e056d028682dec14aa0db7033882df40dba00ce8175c20640ece06f903eb81f540d06052900f78264c0ada058900fe81b5c16f60d4d005a402ce0dca081903eb81f541292009b001b81d9c0dfe06f904a2802cc17d606830294807bc1326056d02c4807f416f600b5055680fc40daa0a6680f7c07e4040a058880ecc20c408560a0880d8c1f5c0faa094b041882222016707d703ea82514131e081d040d802cc046a023300b2c252c106200dd83ee80f12016707d703ea8251412920053001b81d340e9600b3029481434181a09928059c00dc1b3e07d503eb8263c0dca081904a48026c0eda005303b381d440e9e06f9037a802cc1b8601cd00fe807e403f601ff014a80bfc16f6099304c680a2414b60a4d0338816fc16fa00cf82c88195408c60b8a8059c367c0faa07d704c781b941292075103a781d340e9600b304bf8071c0066029501438295418e60dbe8059c367c0dca081903a881bfc1042081f03eb81f540c32095f033881a0c16f60c430167827cc0d2e0491024a812240b1e093102ff8373201370053001b81d9c0ea2074d03a181bfc0df206f503eb81f5401ba00cf03808367c01360949000b82cdc16620b35027d803ac1b8601d300e38076416f6098b04bf80b3c103206e5030c8257c0686068705be8263c1aca086f04a580a0418e9009b806781c0401ba0053001b837cc0ece075103a681f5c0faa0b8100b2820d401360a63013d808ec046609450426802cc03620219010b8064c03de093904bf8224412ae01e70138c25f4039f01ed05be406c6102a0739041a81f5c0faa094504268200c0ea20743037a82a140a5604af0267826d4094a098d01c582b340b760b7b016782562016707d703ea82e04047609450426809ec14c6083504c581a1c0a560891027b81864095a04bd04934026e02ca0835040a800dc019e070106cf8037400a60df303b381d340e860739037c81bd40fae07d5004d82644127e09dd05bd80b3c016608ed00f7806c413160c7902c38162406a60619042882dbc12fe080300e38065405f20355059c829dc0046093d01dd8203c178901b180b28033c0e0200b3047681f540fae009b049f82dec106a0b81040a800dc1b3e00dd0029837cc0ec2076703a881d340e86073900e48073c037e01cd00d88251416de097f04c98200c1282097701388086405760b7d015780bac1169) (ReplayFast.packedGroup 2 0x18b038a80c6e02ce0cdc8184c1f540fae098f04a4825140396075103a781d340e96073906de808e411160155014a8053c1b120287052d8059c16fa097d05b68093e140e0189841e812fa02cb07d503eb8026c0166098b00fd8263403f2099300fe82dec03fe094903b88014c006e076703a881bfc0df2018904c78059417d6066b00ec817d4016a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x16504a28072c042a009b00fd8263403fa0b7b03b6800dc0e9e074b037e81c34131e030903808367c01d6023100aa80a5405fe039901788053c1b120a8d016980b2c0f56) (ReplayFast.packedGroup 0 0x52b))))
def a7 : List (Nat × Nat) := [(77,0xc1051817803e00d), (89,0x1c20c1051826003e00d), (103,0x3e41d00d70678324110048), (110,0x3a01920b00548298148028), (178,0x1920c1051826003e00d), (180,0x7883241820a303481840be01f), (185,0x16808604201e40ea055), (186,0x3fc1e20cf06483040de069), (196,0x3b01b80cf066831011804c), (216,0xf90740304146028), (231,0x1f808604201840ba04d), (236,0xf906483041520a3), (247,0x8003841b00d0050017c0ae01f), (284,0x1f20c105181c40d2049), (295,0xfd076033c19a0c404601840ba04c), (312,0x1f80cc04302100c205d), (330,0x5801e00e0060828c13008604202000c2050010007c03200d), (332,0x10007083781a00a002f8164092019), (373,0x4001f20a305001fc0be01f), (397,0x6201c80d406603201740a8045021008801a004)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x98f028881d440e9e074304c68304c04620235012e8251416de01790425833120377056b03a881d340cda084f04d0829d2032b01f7010d403ae0faa07d7001b825bc021e074f03a680364024e012f049d813ec069e021d03b081d8c0eca076703a181ce40dfe06fd037c81bdc0dea06f304318218410be085d05bd80b3c0282099300c281444102e00eb04c68081c1662068101a18005c0036002304c88097404ea026901368263c1052093d045681f9c076a03ef023c8242c100a0913039982cb416420b0f038282c5418b20707038482aa41651018583a881d340fae07d504c58055e03fa021680a0c1d9c0e9a07430010804b604060b308075c1f540fae0b7b001b825bc021e074f03a680364024e093b010e81d4401d6020b02b48063201d707d503eb82dec059e003704b78043c0e9e074d006c8049c025e093b027d80d3c060e021d03b381d440e8600cd00fe82cc40436021701a180d1c003601f70420814440b2200eb01798024c021b067505be403ae0f82076303b281ce40dfa06f7037981c34103e081b03eb81f54013607af017b81e7c063207cd056b8235c16fa03130399818d40c6606a28066c1f540fae0b7b001b81d9c0e72098b00aa821040a22058f02b082df40126009b061d80bdc055a097f04388151c12fa0737037d80abc105e0977021e8244a013707d703ea8185c0cfe09f704c74024e0fae07d5017980bf419de00758156801a611fa097e801bc1f5c0faa003700298026c00d2081505c0801d416f601fd01058080c040e098b04c9826340dca051100aa83304155e067d03808263c1bb60b7d06cf80b3c0466030b060280bcc05f20195050e401d600d20b81040a8026c0eda07710029800dc0ec2074b039c81f5c0faa009303ed803ac1b3e03ff00a08264c0a2e057506db807f403f6098d00ab8025413220075055c40256104e0c7a803ac0254019a0331009882e04009207d503eb8264c131a04a1041f8145c1b3e081503a781d0c0e7206f9037a8023c011605bf047481fac0896066f003a8299c15e6041d0061825dc05b204ff032a8344c0752047d04b5821d4077e0737003c825f40abe055b060582df200eb074f03a681ce4025a00750086821d202af0d9f03ed82e04102a074f03a681d2c0e72081d040d81f5c0faa0831046a810a418f60597053382644089605030024801940536012d035b801ec10e90141840a81f5c0faa01f901008262c131a052b0666403ae01260069040a8026c0dfe07d703ea82fac0a6a00eb04c9807e40402098b06668263201d7074f003481f540fae06ff05f5810b414ce0053004d81dc40e9a003705c0803540e720dc10096804c4012601d9029a81f6c102a074b0681834141b6e098f02cd807ec0a7e0b8304c6831ec13210093803482e04102a009b03b88014c006e075103a781d340e7206ff042f821740fae07d504a28024c131e023700758264c0aea014105f5819ac05d6042d0682814640bea0a6703138168c1b6e00d506e0820c403f6012d04c680a6c1aba028901438296c0cba0387046c82df4146a097d05488178c1ac5014183ea81f5c01d60993003482e04128a009304c7808dc013607710029800dc0e9e074d03a581ce41b3e018500ab810b414ce0dc10096804c40536014080c2c075403920db680abc217410be006905c081f5c0faa094500498263c046e05a5001b8014c02ae0d9f00758264c0136077103a58207410360a4d017880bcc0f9602cf01698061405360297029f82354050201bb02f940856083a097680c2c026c0faa07d700758264c0aea006905c0825140126098f011b81dc400a6003703a881d3c0e8606fd03868376c05120a8d0143807ec14b607a504c682df416d60d5d0469834dc04f2007d003c811ac00920d0900b2c0254011d015786cf82e040e9603010185805060a7e05028075c01a4170207d703ea825140126098f011b8205401360053001b807e4040a098b0372819c403de0cc1029981c041b3e02d504aa8376a012707d703ea8251400d20b81004d81db40ee20053001b81d3c0e96093f00248024c0e020d9f01ff803ac132601b7016a80bcc0602030504dd8030c0d6a0af28075c1f540fae009b0034803ac131a05b30421815dc17020945004981c0407fe003706cf824fc0092066f040a81dc400a60df303b381d440e9e074d03a581d0c0dfa070d00aa807f403920165010a806140602009500ab8368405e2015100a78362405a602cb03d58062c1a32071500b380504011e008b03e282d9a030b01c906cf82e04127e00490337820d4102a075103a781d340e9607d703ea826ec14be0429053381afc0d2605dd00f382df4190a09fd04bf825f40a16094102d5825dc137a06fa80b2c1c0403920d9f0337820540a22059100c280c040606016480c2c1c040df206f503eb81f54149a02f1032a8118c1716087106f1405960e020d9f05c0824fc0092074f03a581d0c1376067703588023a02ab07d703ea8262c027705110623403ae0fae07d500fd80824040200cb84c582abc0167051104c94024e006e006905c0824fc0092066f041a8205401360771002981d3c0e9a074b039c81f5c0faa08f90175810b414ce00d506e0804b402620135055c822741b02023706c8804ea00d3009b03b681dc4006e075103a781d340e960743037f81bf40e1a07d703ea825240166098b00fe807e403f601ff05bd8264c131a016504a28072c052a0835049f819bc108605b3007582fac13aa05f506de80a140092065504458119c08d6006900498032c02aa00c300648023c0116006500a88053c0f7207d103e281eb41a0d00eb83ea81f5c013600b304c5807ec131a01fd05bd80a540b66066f002981d340ea20df304a480594128a01cb010a807fc03f2003703b38367c01d60155017f8061406130b710118831fa030b07d703ea82514131a099305bd81d440e9606ff037c8218c149a015100a78195414ae046706898353409fa04ff026e825fc030a04da814ac014c0e9a07d703ea802cc1316075106f980a541291) (ReplayFast.packedGroup 2 0x58f03348198c11ca0de301784072601d607d503eb800dc12de010f03a781d3401b201270097824ec09f60307014d8087403060751016780504030a099302888205c039201fd010380d0414ea098d0500807dc131d01c9840b814440fae07d500dd8263c039201f70179819a40dde0c4680fbc1f5c0faa0231011a807561a9e094480e4c1f540fae))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x63105be80b660dda0a4e814ac1d2c0e7207d703ea819a40cc60585017882df4055a024901238092c12fe096d04fa8301c1b11026d8288807dc1082081703eb81f5402aa) (ReplayFast.packedGroup 0 0x4db028706ae809b4052a0591032a8197411ca0855041d825fc1716))))
def a8 : List (Nat × Nat) := [(27,0x60828c03e00d), (52,0x3e414609904302100a8034), (58,0xf9051826410c08403e81e40ea034), (73,0x5e014609904001fc0fa07903b01a00b0038), (74,0x33c1920c10578280118088), (77,0x2020f9070828c0f2069), (89,0x1c20d904c8218108056), (101,0x78837818209904302100c0056), (102,0xbc03f81bc0d7067828c14009904001e40ec06002c00e003e00d), (117,0x3f814608003c80dc03e00d), (134,0x2020f9070821810807c), (150,0x14104f01fc0ae03e010007c02c00e), (157,0x4001c20d70678280132060), (160,0x5040fe05701f00dc03e00d), (170,0x4001ae0cf0518280132060), (171,0x16007002000fe06102c014004001f), (178,0x9482b807c03001780a804c00e), (194,0xb0038014608003f816003e00d), (202,0x160070837410006102f01600a0020), (221,0x5801fe0f107083601ae0a004001780b000d), (228,0x28c10007f03c80dc03e00d), (234,0x7403601ae0cf04c8218108048), (251,0x6c035c19e0a304c81e40e2069), (266,0x1820b904c8218108034), (310,0xbc05c02900ff07b03c81e00ea07083781b00d7068033c1460a004f026412408a043021010007e03c81c40d005802800e006000d), (330,0xbc05202020ff070834014608003c81c40da068030816007000d), (364,0xbc03ec1c208003e81ec0f206803081600aa038), (388,0x3fc1e20cf06081e40d2049)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4a7014ac0b4409fd026d83eb81f540e7201a3039b825f40b4e08490064800dc12de076703a881d3c0e9a074b04c5819e40a9e05dd02ec827d416e201ff05bd8044c06ca026d02c582ac4102e0c79025482524128a00f104d7834b4024d026d83ea81f5c0ece00c9039c8068c0e6e097d04248169c1316067902a7827d403fe0b7b0481800dc12de0365008982dc40982094703a781d340dfe06f9037a8218410be020b02638215c0b8a0579025b8141c0b0e07e9040b8204c1292080900788349408de012703088224c060e093b036980bc203ff07d703ea8262c128e0821040e807fc0ad6064d032980fec07ee03a50442407fe0fae07d504c58153c0dfe06f9037a821741ab20ab10409807fa034304e10323403260faa07d7001b825bc0ece0739037f81be40dea085d006480e1406ca038101b980e0c16f6098f05be8262c109e01a102b98068c0e6e097d06ac8153c0b4e07fd040982ac4125609f500ffc33dc0952064702708358a0347081f040d81f5c0faa096d04178229a034307d503eb800dc12de00c901c08263c0706098b042780dcc16fa036505bd80e1401b2010f03b381d3c0e9a074b03a18068c13260021016a82cdc16620b4b009580724102e026d02b78263403fe05870299814ac0dd201a080ffc1ce40df206f503eb81f541932054f0221825f40e6e01fe8136c1f5c0faa098b042781ce40df206f506ac8162c12fa0b8b039b8110c03ff096d04178244a039307d703ea8345c129101a383ea81f5c006e096f006480e04131e038304c58213c06e60b7d01b282dec070a00d9008781d9c0e9a074b03a1815ac01d6094900d18005c166e0acb06d88071c1562018b82a4825fa01d7081706d1403260faa07d7001b825bc01b2010f03b381d440e9e074d03a18049c025e015900c18087405360307049d813ec01d601c9006482cc40042002304c9805ac102e051102b5806ec131e026d04c6807fc05fe019500c5407fe0faa07d704c6814440ea20743040e8206c046a023301188252c128a0b6f01e28212c095e08250252829041321018b83ea81f5c131e099302b581d440e9e0a4d0143813fc16e6084b014a8164202d7075103a681f5c0faa018c8064c03ac0faa07d7001b825bc021e074f03a680364024e012f049d813ec060e0159009c804d40262076103a881d2c0eda030104c5829bc03f201fb00ff8264c131a016b0421807ac03aa0a4d01638032412960a170499810cc08460d8900a78054405e20977052b8062c1a4204ff04bf80ea402cf0aab0277403260e9607d503eb8264c131a01d5016382934108605b303a78059c0fb604a10474813fc0fd6039f04ee826ec00920d0903628243c019202f102118027c12ed016783ea81f5c132601d503a881d3c0e960743039c81bf40de6070d00a7805440e2a0167052b8346409fe099101cf801241a1200c300458023c0f5a02d3016581f1400e20ae48163c1f540fae098d0421816cc128a0b6f0499823a414e607eb02cb82ae413b901d583eb81f5416e20279011d8075204f3081d040d81f5c0faa094b03ec820cc078901eb83a681d4414de07d703ea8262c043a0739037f821740a16051704bf8358c190a0d6d00f5827d403eb09a505be4061e0fae07d500c3405ae0faa07d701808262c03f6098d00fc8264c006e096f008781d3c0e9a00d90093804bc127604fb04c7805ac030f01f701188145c1289016b83ea81f5c131e030104c5807ec131a01f904c9807fc006e096f008781d3c0e9a00d9009381d4414de00eb0097824ec09f60307014d805640262074b039c81bfc10ba0a4d01438357402d6097d041e807d404f2068d00c38281c16da050b028b8122a04f307d703ea818540cbe061705be8286c0492087f04b682334117a082b05c14061e0fae07d500b5825f4107a099304c581d2c0e7206ff037c8218c0d1a02f1050382db413ea0a4906c4812741a3e04a100c38136c0a0901f583ea81f5c006e096f008781d3c0e9a00d9009381d4406020a6f014d8263c050e016b04c5807ec131a00eb06ae82a34051201f904c9824ec060e0a4d00ff807240ec2076503b381bf40df206f503868197404f202f3017880b4c0596032303d282df416d20cf7050382db403ea0b97015c825dc08a60974813cc072401d607d503eb80c04131601f904c9800dc12de010f03a781d3401b20127049d80c1c149a01ff032a81974107601fb04c681d4414de016b04be820f4025e04fb00ac804d40ec2076703a581d0c0e7206fd037b81bcc0e1a02c7017e80b4c0596032f04a28053c02a2071503d38295c11ae0ae505b5813440e420079013c81f8c011d032f83ea81f5c03f6098d00fc8264c0ece00b5047480e7c060707e3023d40b1e0fae07d500b5825f40e960739037c81bd4058e032305be833dc140e0b6d04fa8190c1b120d1f0229805ca060301c9007581f540fae003704b78043c0e9e074d006c8049c025e093b027d80c1c05360159040b80b6413260201016a807e4131a084101808263c06060987029780c160cd201ee8181c1f540fae020104c682104102e02330118827dc129609450211810cc0a560977017b807bc055e066305be40c061082081703eb81f540cda0d0102d9814bc0a56098704a282dc4047602310532820cc129502d982b98205c0ece07d703ea814440602066d0427829d40b2201fb04c6816cc060602d905b8822840fd60833060482b4c129502d9837c81bd410c6086103eb81f54149a0655032e8215410760b8b043882df40c6202d904bf40c0e0b6608170427814440cda0591053a81be40dea08630430807dc149a0655032e81bac10aa083b05c5818c20603051102b98205c0ece0751040e8206c0fae07d504c7809b4131a01fb017f808cc0462023504a58251416de084b01e28163c0b12082502b08264416fa0263043340bfe0faa07d704c781d440e9e028901438099404c608cb04be82334108e0d59017cc300c16f9026d83ea81f5c131e0511040b81d440e9e06f9037a8218c10c2084100fb8293404d9) (ReplayFast.packedGroup 2 0x2f100c78347a037f06df03ea81f5c12de038303a881d3c0e9a085f042e80e7c0d3208f304a58168401de04ab068f8049c037e0d728163c1bfc10ba07d703ea80b1c102e05910290812a41ac502c783ea81f5c16f601fd001b825bc0226038303b381d3c0e9a074b03a182524039a00f10093804bc02b2034f0598830ac1b12034304978264c0a1a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x74b037f81bd410c2067902a7817740bb209f502608240c16e202c702c08131c10ae058302bc812dc0dbe01bf04a48073401e20127009780564043a03070018836240436) (ReplayFast.packedGroup 0 0x63e128e076703a881d3c0e9a))))
def a9 : List (Nat × Nat) := [(100,0xa303c80dc03e00d), (117,0x4001c20de06b8340132060), (179,0x7a03601aa0c404a01840ba054), (181,0x5801c00a304001780b000d), (195,0x35c19e0a304c81e40e2069), (197,0x1fa0e106e8218108054), (199,0xfe07e83c41d80e106803341800b0051823010c08404001fc0f2070030817809804101f00d803e00d), (208,0x10007e83e81d80dc06c835418a07c), (209,0xfd078828c11802c), (228,0x8c028c13007902b810406e008), (234,0x7883601ae0cf05182640f2069), (245,0x5041e20e006c835c1a00a304c82000f200d), (250,0x1e20ed04302100f804c), (255,0x2000ff07e83bc1d80e9068033418a0a304f01f00c0036), (310,0x1fa0f1058028c0f8079038018003e00d), (316,0xf1074028c132028), (330,0xde06c035c18c09603f81e40ee056), (364,0xbc05c02900ff070835c14609904001f80f205f02c00e003e00d), (380,0x2e00fc078021810808003881a00a002d), (385,0x67830017e0ba05b027811e03e), (386,0xff07c83841b00d0050017c0ae01f), (407,0x1fe0f907703401920c005f82e8146099030817c07c01f)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6f3038680224131e0381003d804c405360307049d801fc056607370399825f4069200dd050080a1c151a030b012d82db400fa0245051a827d406960d1f01aa803bc00be006500258235c054602f1020a8282206ab081d040d81f5c0faa094b03ee827bc1a5e0b9704bb40376103a081b03eb81f54046a023301188252c01ba09448185c1f540fae099104c781d440e9e0a0106d482dec08ea030182e08056a00ff007b014d804c40faa07d7001b825bc0112098f01c081d440e9e074b003f82644104a082304a581bec01de0233014fc017c04ab007d0143401fe0ff207d503eb800dc12de008904c780e0400f6093b009780324128e074d03a5801fc04aa02350119808c413ee094b04a28104c080a082b04a4800c412ee06fb0615800140e6e0a3304c94095600fe007b014d804c40faa07d7001b825bc0112098f01c081d840ec6076503a881d3c0e960739037f81bf40df206f7037a81bcc10c2085f042e8207c10360a01014382a3404b60b6d012a825b4079a082b02288115c1296090704bb8017c124a07a9059682ca416420707014bc2c3c18b20ba2812ac1f540fae007b010e81d44006e096f00448263c0702074d049d80a6c175a0b7b05008098c131a0d5f03a780a1c16da025b013382a3400fe011103f5820040ffa030703b381d0c0e7206fd037b81bcc0e1a073703998091412fa034b04758289c1326097f05c68235c003a0b3100fc8095200ff0801003d80a6c0faa07d7001b825bc0112098f01c080324128e076703a881d3c0df206f50078803d401de00e504a4827dc1426094b04bb82804050e0bad01c6820ac04c60b6d05bd81bec131a0a4b067b82024087e09ec803dc1f540fae003704b780224131e038100648251c0ece075103a781d340e86085f042e82084103a081b003d803c401ea00ef00728252413ee0a1304a5825dc0fb2087701c9834d4117a07fd04008209412fe06fb04c881cdc0222097d0094811541106007f01f581694050e0b77050180c2c132609eb05e68009416f60b4900fc8081404ab0d5904c5401ee0faa07d7001b825bc0112098f01c080324128e075103a781d340e720127009281dc4022a011100898264416f6015b02de8170404aa089303f380acc15ee007f04bb80a2c13de029f014b808cc00f502b3840f8206c0fae07d5013fc229c12d9007b83ea81f5c131a075103a1805e412de074f03a680494128e074b037e81bdc0de6070d040e81ccc15ee007b04bb827bc00ca0c4503de82ed204ab07d503eb8263c0ea2074f03a5820941046094b037d808cc00f60abd01444056e0faa07d704c88207c103a093d0095c1fac07b9008983ea81f5c006e096f03a781d340596012b01c08056c01120127008a8044413220829049e4022602b6012b017f81f540fae003704b780e040596073900d181cdc12fa05a7042480324128e076703a781d2c0262021d0183824ec06960301049980d2413ea04c1068f809b40bc2083304148063c00c2099100448095204db0933037c81bd40fae07d502cb8164c15ba026c812ac1f5c0faa073704be8127c1a3e093301c0824ec060e029b010e804d40262012f017f80b2c1092073303a881d3c0e9a074b03a18264404fe0c7d014982dec04c6025b012a826341abe035505c680acc009609da8159c1bf40dee06f3042e81c3411ae0be7015982d3206ab07d503eb8098c131a074d03a58264c0c020a1104758128409fe07eb0254817820693075103a680d2204ff074f03a1809fc04fb007900464056e025602ff03ea81f5c006e096f01c080b2c0e7201a303a781d340e86027d01a98049c026a029b049d8321c02b6007900468264206a707d703ea804440226099102da82dea069707d703ea825f40ea2074d039c805641276021101a4827d205ff07d703ea808cc0462018584998251202b7034f010e8060c04fa07d703ea81ce40346073704be8169c1092073303b181d940ece075103a681d0c0dfa06f7037981c340b6a05b905bd82634030a020701a28153c1662017900bd80d0c0982071f03718056c0f9e06e105af80c4a031f07d503eb800dc12de074f03a682644067201110093404ae0faa07d7001b825bc0596073900d181cdc12fa05a7042481d3c0e9a018f03fe820cc10520991008880bfc070a036501b980e0c16f6098b06ac8153c0b0e09f501a58322404ee0649019c8191402070103009540d2e10be085d05b88186c095205a0817fc1f540fae003704b78063c105209910088820cc0596073900d181cdc12fa05a703b381d440e9e074d0093804c402b2021d0183824ec06020339013b8322405fe034982ae8153c14dd0339809a804c40faa07d7001b825bc1322011104a581ccc0ec2076303b281d3c0e960743037f81bf40df206f7037a81bcc10c2085f042e8023401160c770038801ac009a0b2d002f82c34045a0703059482c4406630707058980c8e18b20b15038282c3c18ba0b208180c1f5c0faa067903308061416f5027783eb81f5404ee05b705bd40bfe0e7201a3039b81f5c0faa097d02d382124098209f504198252c0e9606f9037a82dc40baa0211056e8164c1a3e026d84bb80bc4142a02ad06928191c0c86085b061a4063e0faa07d7001b825bc0596073900d181cdc12fa05a7042481d34031e098b0136819e40a9e037305608176413ea01590183824ec16e2021104b88293c1a3d021183a881d2c0fae07d5010882512031f07d503eb800dc12de02cb039c8068c0e6e097d02d3821240e6600c903b381d440e9e074d03a581d0c0dfa06f7037981c34103a038300c781984125605dd05b8816dc0b6a05b304c882634022201fb0093804c4026a0183010e824ec1662008d0045805ec02f2016b003881c740f7a054f05a88130400aa06c7002f4063e0faa07d7001b825bc070602cb03a781d3416f6011300c78049c043a093b00c240b2e0fae07d50078803d401de0a1704a440b1e098e01bf842b815ea031f07d503eb82dec03fa003704b78044c0706073900d181cdc12fa05a7042480324031d) (ReplayFast.packedGroup 3 0xe0e0e9a074b037e81bdc0de6070d02048105c12ee094900188028c055e0043001980bf40656001503e080d2e0f9e08d681a4c1f540fae003704b7803bc00f60b7d01b980324128e076103a681d2c0dfa06f7037981c3405e2086d015680ac412ee097f01518361c080e09490018800cc001a0015055940a8e0e9a074b03eb81f5404b7039301cb82e22024b07d503eb8251c0e9a074b041082074103606cb046180bc410da0b7b036480ab412ee097f020280fa4129a03930044c28441109007f83ea81f5c12de074f03a681ce41582012500828244a00f707d503eb80324128e003704b781d440e9e074b039c81bf40dee))
def a10 : List (Nat × Nat) := [(61,0xfd05181e403e00d), (63,0xa003001600a304001f407000d), (68,0x2300b7051827813009702c00e0040008), (110,0xb005181e40e2069), (129,0x14006002f408203e01c00c005a020), (146,0x17808c03c41520a304f02000fa07903881bc0d005801c00d805200d), (149,0x3b817c0b105782a814c02e), (173,0x7702f814602e), (194,0x1e20a30430210090028), (199,0x15c0a805182000f206e01c00b403e00d), (223,0x3f81c00df067032c13c05e), (264,0xa403341900c505181a00b000d), (298,0x2e00f004001c40d005001800b404a00d), (301,0x2300d505a825410c08402c00e0040008), (310,0xbc04a02000fd07883b01d20dc065832414609e04001e40d005802a80e005a008), (315,0xf1077828c0de02f), (318,0x25c0ae03701b407c03001780b401c00d), (319,0x7e82c01540a4046021810802c), (331,0xddc5bf061016808403a), (335,0x2e012807802a0100071034014007003001680a401a008), (337,0x8c035416a0a304a816007000d), (345,0xfd058028c11802c), (355,0x3f81de0e006f832c13c05e), (357,0xf105181e4082039), (383,0xf105181e40e2069), (384,0x1fe0be057828c0de02e), (389,0x2e00f005b82c0146080034010405c00d), (401,0x3771884b2a0c202d010807401c), (408,0x38117e4b2a0c202d010807401c), (412,0x2820ae054028c0f206e01c00b403e00d), (420,0x5e02300f805181e40d0058014807c01a004), (421,0x1ec0ee06a0330190084022009002800c004), (425,0x1e20ef051810407e01f), (426,0xbc032416e0b005182000f206802c0154082028), (449,0xbe05e02300fc07c82e416e0a3043021010007d03c81bc0d80680330160070029012807c01a004)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f041481f540fae003704b780b2c00f60b7d01b9820cc105e06fb00c781ccc0e9e074d01a98049c127603350183804c4025e094b006481d2c00c2005f01a481edc00fa0383003a8028a0113001f041481f540fae003704b780b2c00f60b7d01b9820cc105e06fb00c781d3c0e9a03530093824ec066a03070098804bc1296074b03b6801bc019a008905b88018400be007503db801f4070500cd83ea81f5c006e096f016581d3c0e9a007b05be80dcc06a601270097824ec0eda006f000f820a41066082f037d8063c060e07fd05bd8080c03fa020b010380cf4132600cd04c6402260faa07d7001b825bc0596074f03a6801ec16fa037301a98049c025e093b03b6801bc003e08290419820bc0df6018f039980c1c0536015904a5820040ffa03410092819b405b2008904c980bfc03de052f01a4404960faa07d7001b825bc0596074f03a6801ec16fa037301a98049c025e093b03b6801bc003e082f037d81ccc060e083304a5820040192094703a582084103a098b00fc807ec1326098d0508807ac129a01d5020b80d220113001f041481f540fae003704b780b2c00f60b7d01b9820cc105e06fb00c780d040e9e074d01a98049c025e093b03b6801bc13220277039b825f4060e029b00ac81fac100207fd02b9819b405b20c8904c98080403f2098d003fc134c0976058a800fc1f540fae003704b7801ec16fa0373004480374131e02cb05b8801fc025e0159014d80c1c1276001f03b680efc1326006f013c808ec128a0b6f028b829cc131a01fb01038262c05b20b7a8037c1d340e960a0e800fc1f540fae003704b78022401ba098f01a9801ec16fa03730165801fc1276021d009a82dc40ece074f03a681d0c1662016b003781c74003e0b7b0566828ec1505006f83ea81f5c006e096f003d82df406e60089006e8263c0596007f010e824ec02d60319009280d4c069e030700c1804d416e200c903b181d440e9e0743037e81bdc0de6070d040f8207404d20b5305a882b341506099102db816cc1476008d04c681ecc00aa017b002d81f240672006e818cc1ce40fae07d5039981cd412da091b02d5825f2003f07d503eb8022401ba098f001b825bc00f60b7d01b980b2c00fe021d049d805ac109e074d03a181d9c06a60b3100928060c02620b7100648251c0ea2074f03a580074002a071f000f81c741326094902888104c080e0279040b8075400c60977011d8263402f2003d04a282dbc04e6027504b682414095a0ac50493409a60faa07d7006e8263c045a0b7b011581bf40dee06f3038680c640f6202c9046b408b60faa07d705bd80c3c068a026b013483512045707d703ea808ac045a0184818cc1f540fae0b7b006e8263c16e206fd037b81bcc0e1a034301a38240c0f8207af01868228411ae061703cf80bda024b07d503eb800dc12de0089006e8263c06a6007b05be80dcc0596007f049d80d3c025e00c904a381d340e9606fd037b81bcc0e1a0821040e829840446022d00928252400620c2b0019824bc002a071104c981db4129a03f905bd818140686034703e082f02024b012503ea81f5c011200dd04c7827fc128a084d001b825bc06a6007b05be80dcc0596007f049d80d3c060e021d009782dc40192094703b381d440e9a0743039c81be40dea0861042e82084103a0b6f01eb82cc402d60b79040b814ac129a03f901fe827ac100601d5025682dec0c0a038b04c680d1c05ee046f01ea80c5c063202af01568177c13ce097706e6825fc1a3e0a81069c40f5e16de07d703ea82514128e074d03a582084103a03bf04c9828440a2e0a7304a6826340787020705bd40d4e022a011101a98056a077f07d503eb8263c0406020100fc82dec077e098c8092c1f540fae0089006e8263c13fe09450426800dc12de007b05be80dcc0596007f049d80874025e0b71006481d9c0e9a0743005182dbc0a6a087902578264c136a09dd0088804941662020300fc82dec077f098b01ccc16cc1505012583b6800940032095100b54028e0e9a074b03eb81f54077d008983ea81f5c006e096f003d82df406e600c903a681d2c024a098f0165801fc025e0307049d8022401460399003a80efe129203510019401d60fae07d5003d82df4006e096f01b980b2c025e0307049d80224073203bf017e80abc00e903bf83ea81f5c0192087904c9800dc12de076703a681d0c1ad6089b04fc82dec022a0b79033382cc4040201f904c68262c108208170297807ba073307d703ea80bc410da02ad0158825dc12fe02a306c34028e0faa07d700928263c006e007b05be825bc06e602cb003f804bc060e093b004480324128e00a302038105c10da09768051c1f540fae012504c7800dc00f60b7d04b780dcc0596007f009780c1c12760089019a80874026200c904a381d840ece074f03a681d2c0e720821040e8252400620c2b001981c441326076d049780054069205fb00b580fdc082a061d02048187c0c2e084f002f825dc0bb20add005180abc078608ef048980c9403da083704ca8204c08b9008983ea81f5c006e096f0165801ec16fa037300648251c0ece074f04a580e640faa07d704a381d340e960821040e8285c10f60089017982dec110e02d101d2c284407f1012583ea81f5c006e096f003d82df406e60a1b009280e9400fe00f1007a80ea610ee094881d2c1f540fae094b001b825bc00f60b7d01b980324128e076703a881d3c025e029b049d80a1c052602cb046182dec01120399820981054080a0949057f825da011307d503eb8251c0e9a074b041082074142e008904a6404960fae07d5003d82df41436003704b780dcc0192094703b381d440e9e074d03a581d0c10c6086104108207401de007f0097804c405360307019a824ec050e029306438049400c2005f03db81c4c0692038306a382dec129a066702fb835fc14220691008a811c41326088505988080403f2020504c68262c0cba0841040b832c4070b06f1031840e0e0e26034903ea81f5c006e096f0077801ec16fa0373006480e0c128d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x12f009b8060c043a0307049d81cdc0e66010104be802241662016b003a82dc40476022304a28033412920c2b000a8264c1486050d00dd829cc17620b7b061082632019b07d703ea82514128e0b790295812b41a3e02ad00518101c12ee003d05e48303c0017000b04ad4028e0faa07d704a382084103a089704a680fe406a20b7b016880bda00eb) (ReplayFast.packedGroup 1 0x75803d82df406e600c903b381d440e9e074d03a581d0c0dfa06f7037981c34059603530419820bc1052012704a581bec1322))))
def a11 : List (Nat × Nat) := [(5,0xe1064826412c08802a80d4030015), (15,0xb005181e403e00d), (55,0x46014609802c00e002c00d), (58,0xf106803001620a3050022010c08403c810403e00d), (63,0x8003b81da0e106f034019e0cd05002380c004e), (81,0x5e01b00b8051828012c08804001e40e805801c00d803e017), (102,0x2f013407403841a00cd051828013208804001f40f205802400f007003601680a403e017), (277,0xf105181e40d2065), (278,0x2fc0fe07882c014608003e81ac0bc03e), (308,0xbf05e01fc0b9058028c10007d03c81a40bc05801f00e000c004), (396,0xf1058028c01a005), (425,0xf1051810407e01f), (450,0x1f80fb07c83c81e20ea06d02e80f2071), (460,0x3fc1e20e8070833c160070), (466,0x11807b035c1700b7059029814605801c00d8040008), (468,0x2e01600a30430210050018), (479,0x3a01600a3038017c0ae01f), (481,0x1fc086042017c09e01f)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15b03f680454095a04af04da817d400da01c100f4807ec12920219059882de41772066901dd8109c0c5204ed0042c291c0bd9006d83eb81f5413160669047f4012e066a029b009981f540fae06ff000f82fac006e096f03b181d440e9e06fd037981c34103e07fd040081fe4009609910414820941046098f04a581bec0492073700808300c0516097d02cd808dc0442022900648251412fe053700ae80164010a07c5003682d94054e032b019280c34032601f105bd8262c02fb066902c3405760fae07d50025826441052098f04128252c05360751041181bec1806023704a281fe40dfe001f05f58166c10020537025781cdc12fa00c904bf808a40442074f012480a2c0e6607fd00c181d8c0eca0743037e81be40dee06f503798218410be085d03868051414860b57059682c340e060b11058980fc40eda03f504c982ec414e6098d012e8094c04ca017d05bd82ca402b6015d025a811cc0e0e0c5a81fac1dac0fae07d500d380084035a098b01fa8252207e307fd03eb81f540096099104148263c104a094b014d81d44104606fb0601808dc128a07f9037f8007c17d6059b0400814dc095e0145039b825f40192097f0114808840e9e02490145800dc12de0101039981d9c0e9a074301ff826340b860a7300ad8264c022a01a7059880fc4131503ff83ea81f5c13220335009c81bf40dee06f303868097404a6026505bd8235c02b602a7008a811d40656094703e78030a028b07d503eb81bfc003e0beb03a581d0c07f60b2f025180514131903fb83eb81f540036001505bf8251c12920417052c4012e0536013103b081d3c0fae07d50025820bc1046082b04c78252c07f60ae1011b81c4c120e008881fdc1f540fae098f001b825bc022207f9014d804d4025e06ff000f82fac0ece074d03a581d0c128a053700478262c07de03f504a480fec1662003901f8800441326097f003880f5a07f707d703ea800dc12de0111037f8007c17d60945029b8023c13160743009a8263c07de03f504a48251c0ff2029b009b81d440e9e0029001580d44132604090038825dc0512008b01eb803fc00b2099f04bf40fd60faa07d704a381fe40ffa06ff000f82fac0ece074d03a18105c10f2099301f882cc4005e0b79044b40fc6100207fd03eb81f5403de0203033482dea07df07d703ea8262c100207fd06d78012416f60ac701f5c19a41452098c8047c1f5c0faa094504c7800dc12de011103fc80a6c026a06ff000f82fac0ece074d03a18023c12fe03d7012f801c416f6099300fc806cc166203dd84a482de4004203db8410820740fae07d504a38105c129903d783ea81f5c131e075103a780a240516059b01eac091c069300c904be4023e0e9e074303eb81f54038201a704a48264c00e2008b0024801d6120209468038c1fac10020a2a8025c1f540fae003704b7804440ff20335009a804c40dfe001f05f581d940e9e074b03a181bf40df206f7037a81bcc0df6073703998040412fa00750419820a41296004b00308017c15ba0ab904838013400e20041003e825dc128e0b2d004681024161a0703058882c4c162e0b1f058c82c6c011e007904a28164c1462097f00e08069c18c5008f840081ff410c60861042f821740fae07d504c5814c40cfe058902c38322c10a2055304bf82c74064a0329059180a9c0f820aa6803cc1f5c0faa01cb00de801a41291004b83ea81f5c0df6007504198252c1052003704b7804040e660111009a804cc026206ff000f82fac0ece074f03a681d0c0dfa06f7037981c3416e20349003c81ebc04ee00870047801640092004b004282d6c169e079d0477808fc19120667033f82dec131601fd00e5806bc1662094905bc8009a010f074f03a58021c1431007983ea81f5c0dfe001f05f5800dc12de0111008080d241066094b041481cdc12fa0733019a804d40ec2076303b281d3c0e8606fd037c81bdc0dea06f304308217c10ba070d063b8022c011a0b5b059681ecc00d60079058681c0c16220b1301ea808bc16520707019140f5616e207f9040081ff40faa07d7037f82fac128a023f0064814dc0f3e097f01928064c03e20383857a8262a06930b7103ea81f5c1066094b041481cdc12fa073303fc820040ffa0335009a81d3c0e8606fd037b81bcc0e1a05d7012480a0c046e02210114831dc011a09450064801ac0a6e097f046b80a9c064a019300f88161c1315007583eb81f540e6e097d03f581fe4100207fd014d804bc0dfe001f05f581d440e9e098f0601809240b36028b05738098c04ce0b7b04c6801d41296023704a28032411d6053704bf8264c034e098b01a0c19a41451007583ea81f5c0dfe001f05f58166c0ece007504a48063c05b3001704a38105406a1018f83eb81f54129207f903fe81d340e9600390008825fc0a4e00c904458262c024b06690645403260fae07d5003dc28c412890075813381f540fae06ff05f58166c0fd607f90400814e4086608bd011b80f2c128a04af04bf823ac132601a700d68262c12a20adf052e4007e0faa07d7001b825bc00f60b7d01b98007c031e093b00924007e00ea001f03ea81f5c006e096f003d82df406e600c904a381d440e9e074d0078803bc1292094b0412820ac06720991037d80a6c022201298080804a2024b07d503eb801d4131e001f001b825bc00f60b7d01b980324128e076103a88063c0262029b009280ce4129602d90119826441806033d8411825b2067307d503eb8263c10560413037d827dc180502d983ea81f5c131e074f03a58252c046609070044807ae0e26005e80c7c007c0faa07d7001b825bc00f60b7d01b981d3c0e9a0ac10567825b402220127841182642024b07d703ea8252400ea098f000f81fac1002003704b7801ec16fa037303b081d440e9a074b009780a6c00de0c2b00188219c002a09930388802240466023104a58209413220267047582512011307d503eb8263c0ea2074f039c81bf40dee06f303868300c050e024705b1401d6003e07f9040081ff40faa07d7001b801d412dd) (ReplayFast.packedGroup 3 0x7eb0667033f82dec131601fd00f48086207e307d703ea816dc12060b7a8195c1d440e9a07d703ea8262c03d202a780fd80862045307d703ea80a9a02bb07d503eb81bfc003e0beb039c8057404c6026704c6820fc045207e904758264c054f01a700d68262c04a7081704a4408a60faa07d7013182634107e025f05bd8099c04520803047582dbc132601ad04a4408a6107e053703eb81f540fce0a7302578264c099a01a704c5807c60cd2058880aec064c0fd207e700ae4064e0faa07d704c88207c103a08ad06948098416f5015d83ea81f5c132206ff000f82fac0a6e021d001b825bc0ece075103a681d0c0e720863042e831ec131a025d013282dec115a))
def a12 : List (Nat × Nat) := [(15,0x5181e403e00d), (37,0x2820fc058828c10007d02c80e003e00d), (54,0x7f83e41b00d7068028c140060), (56,0x35c1920b105181c40de02f), (58,0x3e41ae0a304c8218108036), (60,0x1f20a30308164092034), (61,0x7c83a01aa0cd0440218108048), (66,0xfc07c83d41e40e406a02d014607d), (67,0x12805401bc07002f01680ac05200d), (68,0x2e00f005182000fa06800e003400c004), (71,0x2820f005882b814608003e81840b204801780a403e00d), (100,0x3e41d00d5066828c110048), (146,0x7f83e41c20d806a8334140060), (147,0xb1056821810802e), (148,0x14006002000fa04101f00c005a020), (162,0x141064831c1460a0013007c01a007), (174,0x5041f80e806482c014608003e81c40de05902a812003e00d), (190,0x7f83e41c20dc06c0340140060), (199,0x8c03fc1f20e806682c414609802c80e002c00d), (201,0x1600a304701c40de02e), (245,0x12805401a00700300148034010005), (248,0x7f83e41c20de06c0340140060), (276,0xa305081640ae055), (297,0xe10508218108018), (339,0x16007002000c205c028013c04001f), (364,0x7c82a4146086042007c032017), (405,0x160070028c10007d02a813c03e00d), (412,0x5c01e00b705882a414609904001f40f2050), (414,0xb1057821810802c), (416,0x7f83e41c20d8068033c140060), (420,0xf907403541460880430210098048), (449,0xf907883701b00d00500218108060), (490,0x3e41d00d5051822010c08403e81c40da048), (491,0x5c01f20f006a828c11008003e81b809000d), (493,0x1fe0f9051826412c036), (494,0xff07c828c10c08402b807c030017), (501,0x1fe0f907083601a00a004302100c004e), (503,0x12e07c83601620ae05181c40c003e01b80bc05200e), (504,0x7883bc14606f), (506,0xb004041f20f1043021010007d02a814004001f), (509,0x3e41920a3050007c02e007)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x97f019a804dc0ece074d03a18199c04ce09930221817d400da005903148291c0bd2032504bb8029c041e002b05984099e0ece074d03a181f5c0faa01b3000c8262c03de0b3080cfc1f5c0faa07db04a481f9c0ff607f7037f8007c17d60537014d800dc12de076703a881d3c0e9a074304c78286c05160193008882b9c04ce0b7b04758264c0366001904c580c141661008983eb81f540dfe001f05f58012c0786023f04bf814dc0536075103a781ce410c2085d00448263c14360287053180534033b095704be816c40e6e091a8044c1f5c0faa06ff000f82fac009603c3011f825fc0a6e0335001b825bc0e72035304268164c033e014d04ab812b4095e097d039b8244c1236010500ce8199c0112099304da827740092094701db82c0c082e094881dbc1f540fae06ff000f82fac0ece06f9037a806cc025a098b02b7833e410720b908044c1f540fae06ff05f58199c0bea062905238138c011209e480cec1f540fae06ff000f82fac0b26084d002580c64006e096f01a980f0c047e0b7b00ce804b41326044b00a4404b60ece074d03a1800640259019d83ea81f5c16f60739002581bfc003e0beb01e1808fc12fe053702c98067c029a095704be81cdc123608ef001b825bc12260105002c80c6406a60335009b81d9c0e9a074304a4823f41946045700a08080c033a0947059881e7c082e0b7f04b3824dc076d045783ea81f5c0dfe001f05f5814dc0ece074d03a181bf40dee06f303868264c03ba0a7305ac826340e3a030f810382cc2033f07d503eb81bfc003e0beb02c98213400960319001b825bc06a60537002780f0c047e097f01a780cd40262076703a781d340e960743039c8017c033e0949047e82b7412320043048d823bc08aa0b7b065180674004e0b310105807f4061d0027837e81bdc0de6070d03ea81db40e3a0b7f011682d3c15b2002680cec1f540fae0b7b018c800dc12de035301a781d9c0e9a0743037e81bdc0de6070d010182cc4045a071d00ce8235c0f6e0342822ac1f5c0faa0949001b825bc06a606ff000f82fac0ece074d03a18199c0886099301ee82cc403f2020504c58205c0b1103dd83eb81f5407b9019f83ea81f5c0dfe001f05f58164c109a003704b780d4c009603c3011f825fc0a6e076703a681d0c0e7206f9037a8067c132601b900d98006412ae04af04c582cc412fa09b5033f8080c040a073704ee82dec19f209130024820e41722094680cfc1f540fae06ff000f82fac0b26084d002580c64006e096f01a9814dc009e03c3011f825fc066a076703a681d0c08860b7b02258262c061e014902b68067c1661044b83ea81f5c0dfe001f05f5814dc0306076703a881d340e8606fd037b81bcc0e1a081d00e5807f4095e0a73059881294131a071d000b830840d2a017880a4c2134063207d503eb800dc12de035304bf81bfc003e0beb01e1814dc066a018303b381d440e9a0743037e81bdc0de6070d040e8262c061e056d02b482cc4131a071d000b82d4416b201e100a48308402f2032983db83472061f07d503eb81bfc003e0beb04c5819fc0632003704b781d9c0e7206fd037c81bdc0dea06f303868162415620cf903f4814ec0a8e054d04be81cdc12da0913048d80414087a08af047780ca413ca0977044981f34061e02bd05e14110e066a013103ea81f5c0dfe0beb03a581ce40cce05f503148291c0bd20977056e8246412da0913048d816ac13ca097d00f98022603da098b002dc15ac1561004f83ea81f5c0dfe001f05f580f0c0536012f001b825bc0ec2076703a681d2c0e860a09002d810cc082a094904a38043c0092004f000b82cc40072071100448213413ba098d0103807ec04020b7b04c9824a400d903c3840e8206c0fae07d504a581f741a5d023f802580a6c0faa07d7037f8007c17d6075103a7808fc02ba0a6302c980e2e131e0275850d80a1a02bb021d022581f540fae06ff000f82fac0a6e029b03a881d3c034e015d00a6806a4037a01c504c982524102e006d05bd8094c0cfe0da904c74094e0fae07d500aa8263404ba02750532408fe043a044b03ea81f5c0dfe001f05f5814dc053601830097800dc12de075103a681d2c0dfa06f7037981c34047e0a01018c8164c07ea01a701958299404a6098d022180e2c129201ad00088264c0072071d06188290c1859038b83ea81f5c131a06ff000f82fac0b26076703a881d0c0e7206f503ed8205c095e080304da80e2c094a0acd01e1805e2088707d503eb826340ea2074300a4806a4037a01c500bc8264c1292020900754094e043a07d503eb81bfc003e0beb02c98069c07ea0319001b825bc06a609dd0026816cc16f603ff022180bac038a02528195c1d440e9e0a1b01494069e0faa07d7037f8007c17d6053704c580cac037a01c100d38263408a7094906a78264a089707d703ea8212c107e032b04c6408fe00b2014d03d98298c0faa07d7037f8007c17d60537014d80874026e003704b781d440e9e0739011f8286c05160353018c80fd40886045304ee80124128e05f702258188c1316041700e08252208a7021d01fa81f540fae003704b780d4c0dfe001f05f5814dc03060137009a81d440e9e0743039c826340656044b04a38360400920929045681f9c095e09b5053a8129403f601788225c1f540fae06ff05f5817dc15be0629020b81024148e044a811fc0164029a07b3053181f540fae06ff000f82fac0a6e021d009b804d4006e096f03a781ce40dfa06f7037981c34131e0353018c80fd414ca044302da816cc1b020991063b82634128e0b5b019582b7c047e0417020481e7c0897094904bb80044123200a68221c1f540fae06ff000f82fac0a6e0b7b01ff8080c040e02eb04c982634087f07f7053940ffe0faa07d705bd80d3c0dfe001f05f581d9c0e9a0743037e81bdc0de6070d059880d1418e2071d0186802fc033a0a690172c2d7405c903f583ea81f5c0dfe001f05f581d440e9a03f480aec08740faa07d7037f8007c17d6075103a680574131e084d01f880fd414c9) (ReplayFast.packedGroup 2 0x1f05f580f0c047e034f019a804dc0ec6076703a681d0c0dfa06f7037981c341042005905bd804b41326014900fe82cc4045a071d000b80d4400560b5504a38102412ee0ca3004c802bc008608d70133c1edc041f07bb0638401660faa07d7037f8007c17d6004b00448067c0b26003704b780d4c0fb60949043e81fec0fee0537002780f0c047e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x31902c9800ac11de0a1b048d8177c0bb2092b003e80fc40cfe0b7b002f8262c0f6601fd01ff400ae0096008900cf80c640faa07d7001b825bc06a607db04a4821f40dfe) (ReplayFast.packedGroup 0 0x57008903fd8067c06a6))))
def a13 : List (Nat × Nat) := [(19,0x17e07f03c41600a304001f40e406402b00f805202700f806002e004), (21,0x28212807e03e41920b0054028c11808604202000fa05902080e0060029013807c01a008), (39,0xa083601920b0054828c10007d01c009c03e00d), (45,0x4001fe0e106e03601ae060), (150,0x5040fe05701f007c03200d), (174,0x14107e03a01920b005182000fa06f02c815403e00d), (206,0xfc07803a81d00e406c03541920b0051823011008604201b009000d), (207,0x5041e00c9058028c11208003e816403e00d), (211,0x5801d00e0064828c10007d02c815403e00d), (263,0x17e07f01fc0fa06e033817807c027), (297,0x4001d00d706802c01460a004c81fc0de060), (307,0xbf03f80fe07d033817807c027), (314,0x2e00f0058028c10007d03881a00a0030), (370,0xf603c01dc0e406602b010806c022009002800c004), (391,0x14104f01fc09e03e010007c02c00e), (404,0x49814c06f01b00b804e006), (405,0x170058028c10007d03881b80d000d), (453,0x5c01e00b0051821810808003e81a00a0030), (481,0xf906482c0146028), (494,0x3fc1f20a302b807c030017), (506,0x16008083c414608003e815403e00d), (511,0x2820fe05182000fa06e03301780b203e013807c01a004), (543,0x3a01b00d70678324142048), (545,0x14107f83c41d00d806b83541600a805182000fa07803400e005200d), (553,0xe806c033c1920860420158090018), (554,0x2820ff07883a01b00d506802c01500a304001f40d0038014807c03000d)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbeb014d80034128a0089018c800dc12de035303b381d340e8606fd037b81bcc0e1a002f04c58213c0cfe081700148161c16620b7f00108006c086e03bb05ac8109c101e01df027482262005f07d503eb81bfc003e0beb014d8012c001a09450044809e411f2003704b780d4c069e013103b381d3c0e9a074b03a181ce400f201bd00d78246412fe002f05988006c012e0b7b0116802bc004e004301178017a004f031903ea81f5c006e096f01a980d3c0262074f03a581bf40dee06f303868235c004e02250030402be05ba009f818680d1a012f027903ea81f5c0dfe0beb047c804d40e9e066702fa8110c1b02023706448299411de08490028c052412f9002f813c81f540fae06ff000f82fac11f2003704b780d4c026a074f00fe807ec16f6098d03338110c1b020843004b4003e0faa07d7001b825bc0dfe001f05f580a6c0096000d04a28022406a6013503b381d3c0e9a074303fd80534005e0949064d8014400f201bd00d7825fc13260075000782cc403fa0b7b0333811541b020097811b82992001f07d503eb81bfc003e0beb04a48264c00ea097f064d800dc12de087d03fb80c6406a60335009b81d840ec6076503a781ce40dfa06f9037b81bd40de6070d03b68006c15660b2d005d8025c084e03af00078027c014e003d022c8244a013f07d503eb81bfc003e0beb04a48264c00ea013103a781d2c015e009f005bc02dc00c500af815e80aa40faa07d7037f8007c17d6094904c9801d40036076d018c800dc12de035301a7804e4026e0761039c81bf40dee06f30386802bc007a091b05b1823bc029205fd02fa8009c018d009783ea82dfc0fae094903fb80d3c026e0131037f81bf410c60861042f821740772039501c980e3c16420b0f038282c5418b20707038482aa4012e00ab015482b6c16560667011682c9a012f085f04308218c0e120aa9042e802dc012e0a5f059580894164900bb83ea82dfc0fae06ff05f58252400ea00bb020b823c40bf603b9031280e5402bb0a470055401d60fae07d5003a401460fae07d5000681bfc003e0beb014d8012c128a00890017825240ff607f7001b825bc06a6076703a681d0c1316067f00148161c16620b7f00288251c082e087901dc81884132604e700a3c06a412fd005183a681d0c0ece07d503eb800dc12de06ff000f82fac0536004b0006825140112035303fd81fdc1316067f001482cc4005e0c9b04a4805340fce031900c1804c40ea2074f00108264c188e006d04c682dec00a2025301ff805e4028e0a5e8017c1f5c0faa094500a681fec0fee003704b780d4c0dfe001f05f581d9c0e9a074b03a18072c1316067f001482cc4002e0351001780f040711014d83fd81fdc0faa07d7001b825bc06a606ff000f82fac0ece074d03a18252c10f60415064d8251c039601b9000b8262c13260b31033f815b40531008983a881d3c103a081b03eb81f54131e0a1b014380a2c046e059b04a580f14118607f703fd8326c16f601d700e5806e400cb006d04c9400360096029b03ea81f5c0dfe001f05f581d440e9e07390430821740a6e03c300068263c033e0a1b014380a2c14c6014d00ae8067412fd000d801581f540fae06ff000f82fac009603c3029b804e40262012f001b825bc0ece074f03a681d2c0e8606fd037b81bcc0e1a0353018c821340b26000d00328018c029a0a0903ee823e4082a04af04a48251c002e0b31001c8030c03e6001100cd8264c03c204a5059782d62001b07d503eb81bfc003e0beb02c982134006e096f01a98012c07860537010e8003412fe03f500d3802240366094905bf81f6c12b6095101ce825dc1132003d049a406ce0fae07d504bf81bfc17d60863042e806b4002e035104c98251c081205fb04bb805160c5202bf02f640226025e076703a681d2c0e8607d703ea82cc404260029040b82524008b0011001c400a60fae07d500f7816240ada09928006c1f540fae06ff000f82fac0b26084d002580c64006e096f01a9800ac07860537019a804c40ece074f03a681d2c0e860739037e81bdc0de6070d0044825f40e6e0913048d8041411de000d0014825240fb608f9003080534095e01b3059880114064a02bf00f98262c03b6081700a282d6203e707d703ea807e403f601dd84c98070614e6098c80d9c1f5c0faa094903ed81bfc003e0beb029b832dc066a021d03a881d340dfa06f7037981c340eda0b7f00d9807b404320325040b82594057e03fb020b82d64128e002100ee406ce0fae07d504a481f6c109a098b033f83244008f04e504ad400a60faa07d7037f8007c17d6004b01e1800ac0632008904be81cdc001a0739048d823bc006e096f0489804140b26084d029b82084103a004703b6824bc002e035100148251c07ca099302fd80fdc106e045d04058204407060149819a808740faa07d7037f82fac0ea2074d00f680864064a067f0523818a2008f07d503eb81bfc003e0beb002580f0c005603190044825f40e6e000d039c8246c11de003704b78244c020a0593042680d4c0a6e0335009c804c4025e076703a781d340e960743059880114064a0a470052800e40fb608f9003080534095e004700d9807ec132604a104c64011e0faa07d7037f82fac0b26084d04c5819fc1a4e081703148105c0b12069b00618251a008b07d703ea807b403e6098b033f82ac40ada020504c9400360262012f03ea81f5c0dfe001f05f581d840e9e074d03a581bdc0e1a081b04bb823f400b205e904a4800e400220007000682f2c008e0425002281e8c00c1008983ea81f5c0dfe001f05f58164c109a031901e1814dc025e074d03a581ce4093a007d001e825dc11fa005902f4825240072000700448004409de054704c5402260fae07d5037f8007c17d608fd04a48001c0a6e0761037e81bdc0de6070d003c8255c117601c103fb805141569007d83eb81f540899005983eb81f5412ee08fd04a48005c06a2004f82048251a005707d503eb81bfc003e0beb002580f0c0a6e0131001b825bc0e9e074b039c8013c0055) (ReplayFast.packedGroup 2 0x9770523802840c5205fb02fe80312001f07d503eb800dc12de06ff000f82fac0536004b0006825140112035303b381d340e86002f00078264c028201af001082dec13160b3103338213c102e01ee8017c1f540fae003704b780d4c0dfe001f05f581d9c0e9a074300e58005c13160b310427819fc102e00288007c003c009607d503eb81bfc003e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x74d03a581d0c0e7206f9037a8003c129201c500e5806e4002e097f04c58264c166200390427819fc0ada0ab1067c8151c0a9a097d039b825b41226091b0082810f413ca) (ReplayFast.packedGroup 0 0x3e0ece))))
def a14 : List (Nat × Nat) := [(6,0x2820fc064828c10007d02c80e003e00d), (7,0xbe050426c11807e03e41e20e806c02c014608604202000fa07802c812408203e01c00dc03e00d), (19,0xa083f81e20b0054028c10007d03901a80c805602480e005201f00c005c01a006), (20,0x10007083601a00a305001800be01f), (21,0x5041f80c905182000fa05901c009c03e00d), (34,0x11804c01640aa038010006402c008), (35,0xe106e83541920c504c8258110018), (39,0x1f20b905a8218108036), (40,0x2820fc07b03c41d00d8066028c10c08404001f40f006c030817807800d), (44,0x1f20d505180d003e017), (50,0x1fe0f906c03401460a004302100c0056), (58,0xf906b828c132036), (62,0x1e20cd058028c11802c), (68,0x2e00f907802c014608003e816409200d), (79,0x17e07f02000fe07d03b01cc0bc03e), (87,0x17e07f02000fe07d039817807c037), (91,0x2500a801c00dc066030014809002e008), (162,0x2000fc07c83d81e40e807203601a80b403e81e00aa035), (163,0x1a808604201640ae049), (164,0xa083f01ec0f1074036014608003e81e00d806102f013407800d), (174,0x4d01f20f505a028c0fa03c01c00d4064014), (217,0x8003f01d00d806a028c0fa07802c807c032017), (224,0xe806c035c192088043021009c048), (238,0xe806c0324110086042015809c048), (249,0xe806c0324146088030817c09001f)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3583b981f5c0faa003500188005c136e00ad04c7408960fae07d50050825fc1316012f037f8218c10ba077501be80d7c06e6037705bd82fac131e084f01a9806bc03be07fd040b824a41292077d00798041c12ee02bf0002817b403f209930287817d40c52059304a281cb4042701c505c7407e600320bda80efc1f540fae098f01a981dd41316012f00ef82524035200f302948143c0a62094504c9807860e5a0c2a80efc1f540fae098f04c5814bc082e0a7504a380314132501af83ea81f5c131e035304c58213c0eea0767043d8038c02160949008dc14bc14ea0d0100148264c131a03dd00d34042e06a607d703ea8262c025e00ed0395806a40a1e052f0084c14c4020b0c2b04c94038e0faa07d704c7821ec0f0e0353042781dd40ece012f0410820740ffa081704948252401da072b00698251c129a0351044280114142100d383ea81f5c131e01350098836040092089d0532402860fae07d504c581d9c026206ff037c81bd41042081b00688263c109e06890050825dc01a6094903b98038c06a6035f01b98042c16f60beb00d78147c020a0a4700d481ff41252073d03be82cc40ae60cf9008382a640c4209e1043d820dc16e20595007682ae41351010783ea81f5c131e0135009881024084a094704a5831441b020b7105324038e0fae07d504a481dcc131600d104c781a24109e012f04b7820d41362081904db8005c01c603ed02108107c0932003303808046c0a46035900d482dea01c707d703ea8262c12de0819037c81bd414ce0ccf05bd8147c06b207008069c1f5c0faa0977047e81c0406e6035904b78174c16f500a183eb81f54131600d104c781a24109e06f9037a8038c0142010b00838042412de096d043a820d41362081904db81f940fbe0499024b8034c03be094902908076c155e04f703808214406b2096b05bd4077e0fae07d504c5804bc0ee6001700ef814840a46003280efc005c0ee607d703ea8262c10320835042781bfc0df206f50557813dc0052085100a082fa201c707d703ea8262c01a2098f03448213c0ece06ff037c81bd4058a02c305f58147c01c60b7b01af825bc03b6083504d882064155e04f704a48005c0232002904288152c0ee60b3100a081d0417d100e383eb81f54131606ff05f58147c131e0689042781d9c01c60949040b829d400520d0104c98263407ba073f00ed80d4c0eea0b3080edc1f5c0faa0d9d04b74038e0fae07d504c581bfc17d6051f04c781a24109e076703b98066c12de03530071806a40ffa0817049481cf40efa01af0598806f40c5203bf04df406f60262012f03eb81f540b260b7102ca825141296072d002f80296014a003880d7c1f5c0faa098b028f81d9c0df206f5041082074002e001904978251c132605f702b580fdc08e20cf880d4c1dcc0fae07d504c58213c0ece0a750014834041326098d000c8069e0e7e0b3080cdc1dcc0fae07d504c581a24109e09b1040c824fc002e002900a0403460fae07d504c581bfc06ee036f01ad80de412de0beb05bd8014c1032051f0533813cc199a042d0215825f4131a094904a581e540e7e0773039581e24160100a1805081f5c0faa098b009781a24020a070101b980d6401a2096f05bd826dc03360c7900cec14240a4209930615825220337093f03eb81f5413160819041a8213c0ece0335009982084103e04f3027b8272c0052097d0438815341326009902318008412620141021c81d640ee606fb057c82524007a0b808082c1f5c0faa098b03448213c01420767037f81be40dea051f0082825bc1b3a083505578206409ee09490428800a40a96001703b980504127e0be905bd81d04029b01190598405060ece073d008b82cc2020b07d703ea8262c0a3e06890427802840ece0335009a81be40dea081d040d80d4c0eea035f01bb82dec018a0993053a815ac0fee07fd049482ac419f2077d02a38153412fa009902fa819741b0200c786978252a018b07d703ea8262c109e076700108031403de0d01059881cfc131900c5801081d9c026207d703ea81ff4102e092904a481cf4166203bf05b88165418a500a183eb81f5413160767019a81bfc128e00ad04c7826c40d1200a104b780d4c0eea035f01b982dec17d6051f02fb802ee0faa07d704c98262c109e094703b381be40dea0821040e802ec102e092904a4822140e7a001901fb82cc408e20205067c402ee0fae07d504c58213c128e076704108207403de0d0102c38263410e2073f023882cc407ee001905bf402b60dfe07d703ea80ddc06de035b04b782fac014f09a305bd402860fae07d504c581424128e06ff037c81bd4109e09b10344825bc06be037305bd82fac14ea056b03fe82ac419f2054702a682e4412fa00998317820e4122203268025c1f540fae06ff000f82fac1316050f033f8213c128e05fb001b825bc0e96073904a481dcc0ece0335037c81bd410c6085d0311818a4081204150523825dc129600ff004b817b40096035f01bb82dec14ea056b03fe82ac419f205d902a682e4411de062f01934025e0fae07d504bb804dc025e094900d18178c007a097f005380044171d004b83ea81f5c006e096f04a381bfc003e0beb04c58143c0bf6067f03118102412ee00ff03148291c06a6074303b981d9c066a0863042e82084103a05ed001782cc4002a092f01fb8012c0ffa082f064582f5c0df5004b819a81f540fae06ff000f82fac1316050f04a3817ec0cfe06290523800dc12de06230204825dc01fe085d0431817b4005e041504a58213c06a6073903b181d9c069e0137037e81be40dee06f5037981c341042031905aa8010c0b0e0ab104098158c0ad2056b0404822bc131a0b7b02378244c1322003d0139802b4068a07d3004c4010e0fae07d502a3821c40a9a097d041b824440649002f83ea81f5c0dfe001f05f58262c0a1e067f042781ce40ada0029055881ff40a8e054d04be80c940e6e08ef048d4003e0faa07d7001b825bc0dfe001f05f580a6c0096000d04a28022406a60335009c804bc001d) (ReplayFast.packedGroup 3 0x1ac1be40dea00a10112825bc1032068b001a8299c16f6035b01ac8263c17d6084f041a826c4136e09d500ed8333c1292050f02988036c02090035809a804c4025e07d703ea800d41292042d020e8103408520b810380825dc128e036f01ac8263c16f6083504db824fc022e077b06508360416e208a0801ac1f5c0faa097f03b9802b4053200350216810341702070104a381cac038e02a9800b800ea053307d703ea8037c08220946801ac1dcc0dfe07d703ea800d4038a01c704a282fac03b2040f04a58251c0e56023f800b800e2015b07d703ea825fc10c6085d04108206c000a000904bb8107c07da070101f380b140be1))
def a15 : List (Nat × Nat) := [(7,0xa083f01d00d805182000fa05901c00dc03e00d), (23,0x2f80fc078835c1aa0a304001f40e806002f80f003e00d), (26,0xa084601f80e1061028c10c08404081f40c001f), (33,0x17c07e03841ba0d505f82c014609e04001f40e803c), (37,0xa083c41d00d705182600fa06001c00d803e00d), (75,0xa083f41f20f507882d014609804601d008203c01c00a4040008), (76,0xbe03fc1f80fb05d82c014607d03a017009a03c), (82,0x23009803a80e006a025010006402c008), (83,0x3e41820a304302100fc036), (93,0x28210007f83d81e20d806b035414606001f00d804001f), (98,0x28210007f83e41e20d805181c00c005701f00dc04001f), (99,0x7c82c014c0a40440218108028), (104,0xa0835414608103e81c40c001f), (105,0x5042000ff07c83401600a303800f807003701800bc052008), (113,0xa084001fe0f907082e01460a1038015408201f), (130,0x2300d604c021810805801c007c032008), (131,0x28210007f83e41a00b905a82c014607001f00c005e019), (132,0x8c03e41c20d906b026010c08401c007c032008), (133,0xa084001fe0f9078828c14006002080a403e019), (141,0x28210007f83e41e20e1068028c14009e04c821810806001f008003e018), (160,0x5040bc037017808003e016), (166,0x14104f01fc0bc037010007c02c00e), (205,0x2820ff07883601820a3040818003e019), (206,0x2300e106c835410c08402c00e003e008), (211,0xa082780bc04f01f008003e016), (212,0x5042000ff07883601460a003000f803e019), (215,0x5042000ff07c82e0146070030015408201f), (222,0x14107c83c41d20a304c01d40700350180080032016), (237,0x1f20f105182640c0040), (239,0x5042000ff07c82e41460a0038018008201f), (240,0x8c02600b005702480e003e019), (252,0x8c02600ae05501c007c032014), (265,0x11804c015409204101a8080032008), (287,0x11804c00e006e02000f8064028008), (332,0xc105c828c072019), (340,0x11802c00e006e02000f8064028008)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3d05bd80d4c0186076703ba8009c1662060f00978006c018a072b03fe81fdc00a60acb040b800e40022097f001a824ec0416020304c98143c1562078702fd833ec005e09768013c006c0186003d03eb81f541316067f042781dd4006a0767041082074002e001904978251c06a2099302fd8105c082a0409020c8143c07ee094b04bb81e1c0e56002704a28164c00960b010048802fc12fa078d04c6810fc188d00bf83ba804bc0fae07d502a38153c12fe0b8f049d806ca012307d503eb82dec131606f9037a8218410be0587055881ff41026056302b482024131a046f03c88264414ca027302e24009e0faa07d704a581cac12ee0821040e8251c132605fb01fb8262c0a1e00c3033f8213c0262002702c382ac40fe207fd02b1815a4115e098d048981e3c187a0b0105b88012a004f07d703ea825dc12960821040e8251c132605fb01fb8262c0a1e067f00988218c10ba00270623815a40fe207fd02808214c115e0913061e82dc4047606290523818fc00c704df02f64009e0faa07d704a581cac1042081d04a38264c0bf603f704c58143c0186067f042781d9c0262081f040d826340f1e0b01039c8012c0b260b7105b9830f409fe096d02bf820bc07a6001d841b82652003700c303ea81f5c007a0b7b04c5819fc06a6084f03ba800d40ece013504a48205c0a5e0c9106d28162410a20b3105bf80074131a0579003a808940036075d0419820a412960991013983632003707d503eb826340f1e035303b381dd401860b3104a4821440af20075000d80084069e0b7b005781d8c026206fd037b81bcc0e1a08f901168252c0f0e00d500318264401220b01039c800dc004e079901178017c00c20be70060802fc12260a770485408960fae07d504a4814bc128a0b6f065b8250c12b604e5008dc109c101e08988048c1f5416fe07d704a481cc40e5e0a8701dd82514084e080f065b813941131006383ea81f5c1296078704c682dec069e0183009a804c40dfa06f7037981c34182e0273002480b7c0122006303ab81ca40e5e0c21052182ec41289006383ea81f5c12960049006a81e1c0dfa06f7037981c34103e0b83003181e8c17ce0c96800ec1f5406a607d704c582524102e084f001e82dec0cfe0da503b381dd401860b3105bf832440a5e05890428800d4069e0131037e81be40dee06f5037981c341042081d06238264c0042001d04a38105c11e6087b044b80fe407fa03b903c381cc40fde07f905348203c045a09dd01a180d1c101203f1012f809bc061a083705328244c16e2060b05f382814021300e1002f4030e103e081d03eb81f540e82073d039f82644131a00bb8414816e407bd003d83eb81f541316067f01a98213c0eea0767001e82524102e011a801ec1f5c0faa098b033f80d4c0eea0767009c804d4025e003d00d481fdc0ffa0817049481df400a600c50395802ec128e00170024836041596003900a08030c0022057302fc80cfc12fe0ab1032e8195410760870805dc1f5c0faa098b033f80d4c025e003d00d4803140e5607f703fe8014c1252077d039e8213c026a01310071802ec01a60c51002481b3c011702830045402ee0bee07d703ea8262c0cfe03530097800f4035207f703fe8014c102e077500848264c01760c2b00d6825fa021307d703ea804bc0eea098b001e819fc06a601a9040b81fdc0ffa005300848102412ee05f7049481df40e7a0813001a815ac156201bd0565824ec005d01bd83b381be40dea0821040e80064125e03f70280811c41995002f807f81f5c0faa098b033f80d4c109e0775001a81d9c066a012f001c82cc4000a097f02a48151c0a9a097d00858164c037a094500178077e0f260b008085c03fc0c520a4704f880c9411de05d88084c17dc0fae07d504c5819fc109e0767037c81bd41042081d06bf8253406a2099d02388228c14220039067c8041e0022097e8071c1ff40fee081d040d81654018f041501e4403160ffa07f70056c2074103607d703ea8031a00a7081d040d81f5c0faa00ed06418252a007b07670410820740fae07d502948143c0a5e053104a28264c110a072d05c2830ac128e00f302fb80fe2006b07d703ea8262c025e06ff001a80cb4063a0321002980d7c06e6037705bd82fac131e084f0056800f4128e05f7006280344129200ed00858038c0a1e01088071c1f540fae098f03f88068c125207fd04a4803b40dfe0beb02fb81e1c06a6084f03ba804c401c60107020a825dc012e0c3d05b8818a201c707d503eb81bfc17d600e300d7c189c033705e304bf403460a5e0c91020b818fc0c4d00c583eb81f541316084f037f82fac0e560a3d039782524128a0c91020b8164c0c7e0620801ec00d4065a005301bb81f540fae035f05bd81bfc06e60beb00568263c06a6077504c580354007a072b051e82524018a0817053a8264a015b07d503eb8263c103a081b04a5821ec106601df03fb834ba007b07d503eb8014c06ee098f037f80dcc17d6035f05bd800d4065a098b001e81ff403be010b00d78252412fe052f04b9400f60faa07d7009a8014c06be0b7b01bb8263c06a6078706c08262c109e06ff01b982fac006a032d00988034c14ca08f702ee829fc12520b71032081bec03be005f001e826b200a7003503eb81f54131601330098825bc00a608190056803441292042d020e81034085e042905c081c0412ee094701b780d64131e0b7b041a826dc111a093f006dc1de4137100d18099800d40faa07d704b78014c13160819005680344085a03b1038080dbc06b2098f00cd82dea01a307d503eb825bc0266003500298262c103200ad014c81dcc025e00d1038080dbc06b2098f05bd826c4136e019b000b831e4006500d183ea81f5c12de0133001a8014c13160819005680a640ee6012f02158103c13b2094b04a381cac002e00390019800140a62097f04b980344131d00ad83ea81f5c12de0321018f81bfc14ce0b7b01ad80d64131e0beb041a8275419d6088d04eb802860f020914801ac1f5c0faa098b009781bfc0069) (ReplayFast.packedGroup 2 0xb0100b681cec029607a1038c82e741289001b83ba800d40fae07d504c581d9c02720131009781be406a6067f001e82dec0186001b001382cc40416060f01018081c0fee07fd040b803141326098d0029827740f0e072b028782b2c00720ab1049d8004412fe002f04a3835341752004902fe822740a02004b826f818a2005f07d703ea8262c0cfe))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xa1b0013c23140515000f83ea81f5c131e078b03ba80a6c02de012f037e81bdc0de6070d04a48035c006600390008825fc0a92054702a68239412fa079501438166c001e) (ReplayFast.packedGroup 0 0xf814d8003c102e015504c681cfc0f220b31001481fb41002))))
def a16 : List (Nat × Nat) := [(7,0xa084001f20f007083741b00d7051827810c08404001f40e206002080f806e030010007c02c008), (13,0xa083e41e20a303e818008201f), (14,0x10006c034017e0bd051828013c060), (19,0x5c01e00b00518238100071036014009e030), (26,0x2820a304081f40c001f), (37,0x10007c83d81d00dd06c03541a6078), (41,0x1600a30440104072019), (49,0x7e03d41e40e406e834c168074), (69,0x25c0f105701c40d203e01800bc04c00e), (80,0x9602b00d803c01a80b405200c), (86,0xf9058028c110028), (93,0x3c419e0af055029811c02e), (97,0x78828c03e00f), (98,0x7c828c142028), (99,0x7c83a016e0b00548298148088), (104,0x4001fa0f907b03841a00b704c81f40f0060), (109,0x12805400e006e03501780b4052008), (113,0x1f20f105b82a41460a1), (131,0x1a80860420164032015), (132,0x12805401a008203501800a4048008), (133,0x5f02000fc07c83d81e20e806e83601a00b005182000fa07802e0134082035), (141,0x3e41ba0d405c828c132095), (205,0x1fa0f907a8218108054), (215,0x2000fd07c83d81b00b804302100f0054), (222,0xff07b03781ba0d806b82dc14609c01b007c032017), (239,0xa081340920300100038018008), (274,0x7c83c41c20dd0518258090018)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x97e806ac1f540fae098f010f81fac0ffa080103fc804bc1316000f0380800d41276075703cb82514044e02c504c980c1c0df206f50078803d401de00e5006c82524112e0d6704a582e0412ee094701d982de4105608f501c6803540df6097f008082f8417fe0b7b044d8198c08e2045b06e64089e0fae07d50286814ac132609490078830aa043f07d503eb8263c0eba0035000781c041276001f03ba8262c060e029b0099804bc0dfa06f7037981c3410ce003d019281bec0202024906018020c046209f701138087c0f8a0945007a814340a3a052b04c9825fc12920c2b015681c8c0e4e0ae9017b40c960eba07d703ea8208c1056099104a581cf4147a0b00801ec1f540fae029b0380808bc16f6086704c781d74100207fd04c5805bc067e035b014380c94007a057d02c740d6e0fd607f9040081ff40fae07d504c5808c40466023504a28252c095a04af0412820ac136a0991037d816fc0ade026302c78134c06b304b9063340cfe0faa07d7014d81c04045e0b7b04338263c100207fd04c5815ac0b1e03250118808cc128a094b0196c01c4064f082504c840c960faa07d704c781d740e02093b018380a6c050e0c030472825b412fe082b01568252c064300ef0178408be10ce07d503eb8263c0eba0305012f8252c1322023304118006e180606fa8007c00d40fae07d504c580a6c0306012f000d8263c0f1600f30007819a416f6022f04c980afc0ffa080103fc81fac058a031d04a280a24131a073f012e8231c040e0179018fc166c1989031d83ea81f5c131e078b05bd80c14129602dd011b80a1c175a0c030123c091c061b08cd04be40c160faa07d704c78230c10c9030183ea81f5c131e0c8d046380924046e096d016fc20ac129502dd83ea81f5c16f6098f04308217c04c205c705008209405b7023704a540a260faa07d704c78251414e6059b01448231c187102c583eb81f541316079703ca81e44128a097d04c681284174e056906a881352057f07d503eb8263c131606ff037c8286c01020c8d04c6815a40496079703ca8251412fa04a1015f8097c051e059b0539812cc0fee07e706a940afe0faa07d704c6825140942098b02b480204131e099103f18064c09aa028f02cd829cc0fee0d568125c1f540fae098f050d83234131a0ae704c881f8c0495022f83ea81f5c16f6011304c781e2c0eea0767014d8080c04de0949015f8286c05860b31015e8326c16de022f04a540b0e0e820749039e8092a057f026f03ea81f5c16f60203008981dd40ece07f9015e82cc404a3073d03a481fac0faa07d705bd8263c0f16029b04c8820941046094b037d8092412f60250815ec1f5c0faa094900128008412a20283820b8251a04a306fb0124804040faa07d705bd8044c0406034f062f804cc0dfa06f7037981c340e86073b060a80b6c04a1026f83ea81f5c16f6098f00898080c069e0c5f03c581dd40ece029b009981bf40dee06f30386804b400320b3103a081d240e7a073b04c88094405b6026f04a58092c104606fb0080809240106028b03e283052049707d503eb8263c1436024a8137c1f540fae098f0461820941436028a8128c1f540fae099105bd80d3c026606fd037b81bcc0e1a034301a38064c1186025101868208c129606fb008080924182900f383ba81d9c1042081d040d81f5c0faa05290287814bc0a3e053104a28264c110a094904bf81cb418560b8f05e782e1401e6097700048251c07f2060d01f44003e0faa07d7000d8263c0f160775001a8262c0ece029b000782ac4007a008106488161c129207e903fe8009c131a056902b882a4c13260b7b000c8044c16620749039e8092e0326028a8013c1f540fae098f03c88009a010307d503eb8263c0ebe07ed040082104051608c504c6400f60fae07d504c58286c117e0ae28007c1f540fae001b04c781e2c006a098b014d8003c1326003d00b68020400320b7f001082524128e041704a78225c12960b6f043f808be046e01b983cb80a1a010307d503eb8263c0eea076700408286c0492096d0411826440e7a01b3808882cc2010307d503eb8263c01aa078b03ba800d41316076303b380a6c026606fd037b81bcc0e1a081f01458046c1662074303a081cf40e76073f00c982644131a080104128208c0b12094b037d815bc02020b7b00408020c04a2003f04e8405b60fae07d504c5800a40402014b842082632023707d703ea8044c0222011505bd8035e06020990806ac1dd40fae07d504c581d9c0ebe074903c8800a40b120b3104c68044c0183056f05bd402fe0faa07d704c780a6c035a097f02a48151c001a097d03ca80a2c16020741039e8064a007b07d503eb8263c0f16029b00b7804bc10c2085d03f881fdc0ffa07ff040b80314117e0949007681cac185601ad00dc825fc128a054902a3816c412fa091b03ca8319c050e059b02564003e0faa07d7000d8263c0f160775001a8262c066a029b00978003c128e007502fd82524007a07f703fe8204c018a057f045f8014c0e5600bf0019800e41276001104bf8151c19f6097d04bb81e5413e2028702cd818a2017f00c503fe81fc40fae07d5003a82524128e05fb04c780a6c02620821040e80064125e035100de8140409fe03f7020a8102416f608530457825dc191a091304c6830f409420091811b82512007b07d703ea801d41292094702fd8006c131e078b03ba800d413160767014d82084103e081d040d8311c131a073f00178286c0492024b040081fcc12da0029003680f3416f60995041b8044c07ee092f05984003e0faa07d7000d8263c0f160775001a8262c0ece029b0087800f4001e07450598815b401220949039581cb4018a09450425800a2012307d503eb8263c1316081700aa803ac131a0801050d800ba007b07d503eb8263c1316001705bf82524102e015504c6800bc10fe08e505438046c0775002f83ea81f5c131e0791040f82074191a028b05bd8098c00da099103f6820041a51000f808781f540fae001b04c781e2c0eea003504c581d9c001d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x7d704198252c001e070101658030c06a607f9040081ff4006a093b03ba8262c0ece0307009b8087c166200190012800841292024901dd80ed416e2023b01ce82514019a097705e4812b4072a0926810fc1f5c0faa098b00148080c0cda0b7a806ac1fac0ff2080103fe800d4001e0701049d81dd40fae07d504c580c1c025e06f9037a8263c043e075703cb81e540f22094504be82634044e02c504c980354067e00190137830ac0076056f02c78151c12fe0c0100028359c0466097702118252a067f07d703ea825140ff20701037c81bd41292024906b3808cc046a094b04ab8104c08460947065a833b2049307d703ea825240ff207fd03808261c05e20947015780ab401cb090904bb803660726) (ReplayFast.packedGroup 0 0x3360faa))))
def a17 : List (Nat × Nat) := [(7,0x5041f20a303e818008201f), (13,0x17007802b014608003e81c40d0050), (19,0x17007802c014608e04001b009e030), (23,0xb803e41e00d806b828c140080036018009e030), (30,0x5041f00f006c02c414608003e81800a0041), (64,0xb803c01c20d105182000d8030), (72,0x19008604201c40d2029), (95,0x2820f007083741920b005182000fa06c02c815c070030010007c032008), (96,0x1c20df067821810807e), (102,0xa083c41b00b105181f40c005702080f005a01f), (106,0xa083c01620a303e818008201f), (107,0x3fc17c0a304302100de02e), (108,0x16a09904a8218108054), (114,0x1b00b705002641100860420150068018), (121,0x4601f20e106c828c08201f), (141,0xa3037810407e01f), (165,0xe1068821810804e), (182,0x8003601460a0030017c0ae01f), (217,0x14104f017808202f010007c02c00e), (220,0xb803c010007103601a0092030), (271,0xf106c03401460a0030017c0ae01f), (275,0x2300e106c832414607902c010403e008), (279,0x17007802c414608003f81f40f2050), (291,0xee051821810807d03881b405c02c), (293,0x17007802c014608003f81f40a0030), (296,0x5041fc0f0058828c10007d02b810403e00f), (321,0x1f20b904c8218108036), (324,0x5c01f20f007083601ae0cf051823811008003f8140090030), (350,0x7c838414608802b807c030017), (351,0xb803e41e00d806b82c014608003f81f40c0030), (353,0x17007802c014608003e80c003e00f), (354,0x1b00d7068028c14008e04401c40c0051), (365,0x15008604201c40d2049), (366,0x2e00fe07803bc1620a30400140092041), (367,0xb10568218108028), (384,0x2e00f0058828c10007f03e813c092030), (386,0x2e00f005882a414608003f81f40a0030), (390,0x77028c10c084036813005c02c), (398,0x2e00fe07802c414608003e8140092041), (399,0x1f20d806b834019208803881a4090047), (400,0x17807c02000f20740340160082029), (402,0x2820e106c82c415a0a3028008003e00c), (403,0xb1054821810802e), (406,0xd706482c41520a304302100e206f), (428,0x5301c20dd065832418a08604201c40a002d)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x25f013082644119e0094801fc1f5c0faa098b040c80c1c053606ff03ae820d4104e083104168263c1322094b037d829541806028f03cb81e4404be094504c682dec199a052b06ad82522003707d503eb825bc05360757001f820d4105a001b04c7400fe0fae07d504c5825bc10320307014d81be40dea09b304a28212c001e090d049981a1c12920a3d06ce8333c0e02093b04354003e0eae075503eb81f5407150003801a81f5c0faa098b018380a6c001e0701049d800fc008200cd000181cc40eaa075700de82b2405e207cb015780ab40556097704bf802e40e56072d04a5803fc128a059701c5402e60eae0755039881c04127607d703ea8262c060e029b037e81bdc0de6070d04a48205c11ea039304a5824240e52072504a380b4c017208d7010fc2a34131d01bd800181d140e62000f0380800fc019a07d703ea8262c006a0041049d81dd40ece034f018380374131e084f01a982dc401fe023b039581ca40e4a0945025782524102e01bd059882de412860269053a83404136900ff840e8206c113d0003800781c04007e00cd03eb81f54131600350020824ec0eea076101a780c1c0536012f040d8000c128a017701a9803fc129200310019830ac002e092f000a81db4132609470105808ec13fe023d04a58348c080a07f704bb829d4000202688105c1f540fae09470380824ec060e013104108207415920bb305758181412fe097701fc80e5c080a019d04a581c5c02030787002f403fe05360035000781c04007e07d703ea8000c128a0177006180d4c1316084f0066801041276077503b380c1c102e0101003e803fc16620ac9010f802e4132601e181cf8251a02ef07d703ea8263c0f160a1b006e806e2020307d703ea8000c128a000f03808007c0eea076905bc803fc131e078b03cb82c0201ff07d703ea8262c102e000304a28003c0e02003f0066800d40082093b0183801f4159202f1015780ab40562097704bf802e402ee08f104a3402e60e0207d703ea8262c130e02cf04c9802ae14ea0b7a803ec08ec047a02788001c003c0e02003f006681f5c0faa098b001a801041276001f03ba81d8c0ece034f0183804dc0dfa06f703868208410960101006e8263c06a600c3049982dc404560787011d8088c1602000304a48205c0fb601bd025682cc416fe03b501dd80e7412ee00ff0157800b405ee017104be8249c0f1a039504c6802ac1a0200b903e8808b419a50003800781c04003e07d503eb800fc020200dd04c78030c0eea093303c382c040446023b05b880d4c1316084b0066800d40082076700018205c0fb604ad00de82cc40032092f000a801f4124e0a710016805c2037b07d703ea8262c102e0029010f819b413260b7b00ea8081c1319017183eb81f5414a6096c8001c003c0e02001f03ea81f5c007e0101006e8263c01860775049981e1c16020223011d82dc406a600cd04c5800d40082093b01a780c1c025e0821040e800c400660c2b03b68005c125e001504c98251c00fa097f01568000c05ee060501fc809a414ea056b03368204c037a0ab0803ec1f540fae099304998262c1096034f019a804cc0dfe06fd037b81bd40de60861038680784131a078d04be8255c093a054703fb81fbc14e20bc7053a825cc098a09f5003e82dec045a04b70477816ac182a017106574078610960a7302b4812840fee0bf10259406760dfa06f7037981c3415690101800781c04007e00cd001a824ec0eea07610183804c4025e06fd037b81bcc0e1a07d703ea80bc4055e02ad0158825dc12fe010100bb800c400660007000b800541796094702028252c0f0e0ab7002f405de0fae07d504bf825dc0eea07610098804bc0dfa06f7037981c3407260bcb02038108c128e094b000b81e1c0076005f05dd82ada020307d703ea8003c0e0200350183800fc019a093b017880ab412fe02af04bb8262c0eea00410051825f41592001f03b380a6c1292081703ed80e4c11ea090901dd8252c128e078704e180b3c16f60a7504c780b0c01ab07950580403360fae07d50078803d401de03a88051c1c0412760307009781f5c0faa02f1015780ab40562097704bf8347c0a8e025b0277401060e02093b014d804bc0fae07d500208263c0f160a1b006e80a1c0eae079701138251200830701049d81dd4060e012f040e8206c0fae07d50165801041296093304a28013412fe02ad017882dc413fe027901e2825240e62003305c78005c010709770035c1014128d004d83eb81f540a12052104c980784129100418380824ec060e012f03eb81f54147a022704a2808ec05e202ad00ce825fa007f0035000781c041276001f03eb81f54131603070099804c4025e06fd037b81bcc0e1a075d006a80b2c1066082f04148252c0df6099100808028c147a022704a2808ec00be0ac9017880184120e0041001f81f2c009a08d700358090c010500a3806a820bc0df6010103ea81f5c1066094b0414820d4001e070101658030c06a607eb03ae81fe4100207fd001a824ec003e077504c581d9c060e00cd04c9829d416f600a30598800a40416020702e68163c131a0c0904a281cbc04760b01017881e4c055a0c4c8051c1f540fae094b018381c0412760b7b068d81bec0186001f03b3804dc025e076d012481cac002e092f000a82c04005a00310051805dc04d6043480bbc0c1c0e02093b068d81f540fae099100c1804d40dfa06f7037981c3405e202f705b8808ec045602c904a2812b4095e0a730252826340f1a027304be805dc011a0d1f03e482fe204d707d503eb8251c16f60991037d80d3c026606fd037b81bcc0e1a0821040e8206c055e02ad015080ac412fe000701f380d6c07ee02d101a180d1c04d60317060a40d6e106e04768051c1d9c014609a9015780ac408ee08370502400b60faa07d7009b80924002e09470497824ec060e002d01378101c014603bd019fc0ab401b1026f83eb81f54179209768124c1f5c0faa094905bf80eec076a039d04bb82f2407220395044c4033601aa082f037d804040199) (ReplayFast.packedGroup 2 0x7d70001825bc007e029b04c78286c0446028701488097e0efe025b84688090e0172098c8111c00d40faa07d70001825bc007e098f050d8006c13160819014d804bc0eb6079703c880a3c128a098d0020825240172025f05bd8299c199a029900dec14b40a1a0104805cc1f5c0faa099103f18064a008307d703ea8262c103207db02958333416f6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x8070223825fc132e0de48135c1f5c0faa098b04b781a1c109e003f040c80c1c0df206f506ce81c041276086b05338333c16f605210288825fc17c209928111c00d40faa) (ReplayFast.packedGroup 0 0x27384b782064060e012f037c81bd417320aeb04a38378412ee0cd905d0814240806))))
def a18 : List (Nat × Nat) := [(1,0x2820a303e818008201f), (7,0xb803c01600a304001f40d0009), (13,0xa0828c10007d0340180080009), (22,0x5041b00a3050026411008003e81e407803801680a403e017), (31,0xa083041620a304001f40d0060), (32,0x6783241820a304c81c40de060), (38,0x11807083641aa0a302c012407001f), (53,0x1720b50548218108036), (62,0x1e20a304c81e40d2049), (65,0x1720a9043021006c034), (81,0x14107c03841b00cd064828c10007d03400e0040008), (85,0xf107083601ae0a004302100fc060), (92,0x19e0b005181c40de02e), (102,0xb005181e4082039), (106,0xa081c409a0300100038018008), (127,0xe8058028c110028), (128,0x9402a00d004101c00a4048008), (184,0xf106682c014602c), (187,0x17007802c014608003e81e4092041), (206,0x5182500a803400e005400c004), (222,0x4601c20d9064826010c08401c007c032008), (240,0x1ae09904b8218108036), (261,0xa083e01ae0a304b02000fa06802080e006c01c00c8054010006), (271,0x170078021810808003581a00a0030), (273,0x5041e00a303e81a00c001f), (289,0x58028c10c08403881bc09c02e), (292,0x9a03601460a004401f40f203c01680a4030017), (301,0x58028c10c08403881bc06202e), (303,0x2c014608604201c40de031), (309,0x141078828c13208003e81a00c0040), (311,0x13405a028c0fa07901e00b4052014), (313,0xa084001f00e106c82c0146098043021010007f03e81e40d0058020007c032008), (415,0x5a826412a08604201f40f2075), (429,0x3f81800bf05e82b813c03e)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7d504c582064060e02ab05bd8299c083a022304bb8264c151e02af867f825fa0557093b03eb81f54131601a905c082064060e029b037c81bd4054a084f041a825cc17ba097f0217835c2054b07d703ea8262c131e07890469832f4131a0841060d831cc1156097c8074c03dc127607d703ea8262c00060b7d00c18006c03520b81040c80c1c0536042d04ec803a4054a0a6706ce82dec131e0d6b03c4832f405fa098d015b8210412be097e8152c2e040fae07d5000182df413b200e90216803dc1276098b00c18006c0352067d040c81d8c0eca034f018381bf40e1a07870360809ac16f601130175835ac05fa034301a380adc054a02b503e081b6c12fe031304b982b5c04ae098e8135c27640fae07d504c5820640536013106668268c131a016d04c781e4411a6028700dbc093418e6084704be405b6106a088d0620824fa01ef07d703ea8262c00060b7d00c18006c03520b81033e82064026a01b7007b810b41bb2026b04c9805b4004202ab03ba80d940702014106e382dea0557042d03eb81f5414ce0d9d06ea82dea04d707d703ea8262c0cfa081903b381be40dea0c47060f809a4131a0a23039f809aa036f07d703ea8262c00060b7d00c18006c03520b81033e820640ece0135009881be40dea02ef00d58264c188e0c1f013480aac131a0a2305bd81cfc06c20b470106809ac131e0429020e82234136e00fa80d5c1f5c0faa098b040c806ac036e097f04a28212c12bd02ab83eb81f541316067d040c815ac19fe058904bf8212c03860944807bc1f5c0faa098b000182df40306001b00d482e040cfa081903b380c1c026a06f9037a803dc13260c47060f826341446073f0134809ac083a042f04bb80a3c16f6056b02c4816341002091f05c540a3e0fae07d504c580d8405ce098f017a809ce12e60c548135c1f5c0faa0dd905338254c041a0b7a8134c1f5c0faa098b01b280e0416f60a7504c7403de0fae07d504c5806a41702081901838088c1bb200f706cf80b5412fe097304c780e0419fa0d7a8111c1f5c0faa098b00d482e04103203070098810a4081a041d02178251c12ee02d5017a80adc12fe095f03fa82004109602b304a281cbc15b901a985c080c1c02b20131037f821740fae07d50297814ac0a4205110299828f4128a097f06b18264c1546097d064a81bec006a00f700a6c10a4022f041d0217803ee15ba0976807bc1f5c0faa0dd906cf80b5405ea02b70033c0ae412ee005d822382812006b0b8103eb81f54151e0977020e8111c14260a0501d582ddc13f202fa800dc2e040fae07d504c5803dc04760011829582512000707d703ea8262c006a000304b78006c0022005d05c0814bc0a560ad303804017610320037009781bfc0fae07d504a481dcc002a0a3d003382fac0d0605290287814c40352094504c982dec046e0c2b04c78017401860835014782c0200cf0a3d03eb81f541292012f049d8019c04760c2b057d400560fae07d504a481dcc025e094b0418829840532042b020581c04128e093b006e8005c131e003305b881cc401fd0011800d81f540fae000304b7800d40306012f0008824ec01ee094903b98005412960831006e82984131e00fb020582dc4128e00ff000b81cc40065001583eb81f540306000304b78006c002200f704a481dcc006a093b04c582064069e0307009781be40dea0067011981cac1856003104c7800cc1326084f041a81a1c155e076d03b58005c002a0a7502b18333c128e0269066c8000600020976807bc1f5c0faa098b040c82e0404f60233011d8298c131e094504278030c106a0687055782244095e002902c3812b4150a04bd01f88132c12fa098d04da81e341259001183eb81f541316000304b782064006a0767014d804d40dfe0beb0341800440e62074503a981d540eae003f053382dec05d600bf04a48225c1b3a0b8105bc8092c1662020d06f5402fe0e6207d703ea81cac0e5a0d7904a2400fe0fae07d505c3400460faa07d70001825bc131606ff05f581a0c103200370097800fc16f60a6706668268c0862042d0215826341292094b039f81dcc002e0033001c8004412fe04f304be81e341602078903bd8371a007f07d503eb8000c12de098b037f82fac0d06001b040c800d4069e029b037c81bd405d6003f06ce82e04085a098f0531808dc0f120623052a8251401020c8d0534816240b0e098d04288313c0082099105338047418e1003f83eb81f541316000304b7820640d0602eb000d800d40ece029b04a481dcc007e098f011c829540b36094500d881e24191a098d06238264c003200bf0413826440e7a011d0598402fe0fae07d504c58000c12de081904258161c131e0a5504a481dcc006a012f037c81bd4199e0299005f830aa007f077303eb81f541316096f040c81a0c05d60767037c81bd4109e00c3041a80534199d001b83eb81f541316000304b782064006e003503b381bfc0df206f5000d800fc0446084f006181a1c04d6094903b98045c16f60273058080aac0faa07d704b7805640dfe00f705f5827540a52051f029881e04128a097f00b880ab61546097c807bc24ec01ed011783eb81f54006a00030111809ac12920773000d825bc1316030700978299c0532011700d481c041766093b04bf800cc0a1200170073406a61b7209a2808bc1f540fae000304b78088c127e0a67001a809ac1292098b0343800fc00360819037f82abc03520567008b80a8413460bea8139c1f5c0faa003500018088c04d6094903b98262c12de068700618213c007e001b040c81d9c0dfe06f9037a809cc05570aaf00148161c199e0851015082fac029b040f04a38005c029902a183ea81f5c12de0949014c81dcc060e012f037c81bd412760033000b8251c19b2040f0575825da04e707d703ea8252412de0687040c80a3c0e02093b013940a3e0ee600c303b381f5c0faa052901758143c128a099303c780064131a0b31008e8277201ef07d703ea8252412de06870097809cc13aa050f007b8041204e707d703ea809cc1291) (ReplayFast.packedGroup 3 0x4985c0804c40fae07d5022f81184128e099100a08012414be0436807bc1f540fae0b7b04c5819f410320863042f82084103e0a6901a1803dc068d01a985c081e1c0fae07d5000182df40dfe00e905f582764085a098b0297819f41032076701a781be40dea0863042f82084103e06b302f28111c04d60627031082dec14d208a5008980bac0b0e034301a382e2c01ef062d04988117c08c2060704c88311c1ba100e985c081f5c0faa000305be8262c060e029b00c18006c035200f7049d803a404460787007780bc40556097f05cb8085400cd02ab83eb81f541316067d040c813cc12e6095f04be8263c0fea0801046c8020200cf07d703ea82e5c00cd0223849d82e040fae))
def a19 : List (Nat × Nat) := [(0,0x168086042006402a005), (1,0x14105181f40c001f), (8,0x1c20d904c8218108048), (10,0xa0830414609804001a405001f), (13,0xa7030414609903c81a40c001f), (26,0x17807e83e01b20c1051826410007903401600ae055), (31,0xf906082e4146009), (36,0x5041f20c105f82ec1700a305002640d005e01c00c004001f), (46,0x3f41e80c105c02d4146034), (51,0x17807e83e01820b805182000f207503401600aa041), (95,0xf905c028c032009), (116,0x5041820a304c81e40c001f), (123,0x2fc0fe07e83e41ee0d806082f01760a304001800bc03e), (125,0x2500b4054021810806801c00b4052008), (139,0x4a01820b9054026410c08403400b4052008), (166,0x2500c105c826410c08403400b4052008), (182,0x9403fc1fa0f106082a014606801b80d4060029), (212,0x2820c105a828c132080034018008201f), (213,0x7e83601820a303c81800b2057), (219,0xe106c030410c08403881b40c002d), (308,0x6c035c1460a004081e40c0041), (313,0x3f41e20e106c028010c08403c81d40c0035), (327,0x2f00fd07c03601460a004081fc0f20680300160070035), (336,0x5042000da05c82c01460a004c02000fa079034010003e008), (338,0xb803f41e00d8060828c10007f03c81a00c0029), (341,0x17007e83601aa0c105182000c0030), (342,0x2900cc064021810806802c0154092008), (343,0xff07e83841ae0a004302100c0054)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5a7025f82b540bba07f100ffc131c0b1501c783eb81f541316000305be819e4109e0767037f81be40dea085d00e381ce4003e02b305f581cdc12fa054f02d38161c156204bf0260825c41026085706b18202403a705e306924071e018607d503eb8012412de0775000182df41316012f007481fc40fee081704a481cac01da0b0100e38153c0a92097d04bf8249c0f1a079304c682514174e099300d6830aa038f07d503eb8012412de00ed03958000c16fa02b304c5819e401860353042781dd40ece0307009882ac403ae098d03c781e340412094504be8074c166205a704bf8005c097e04c102ee8176412e201ff053181c0416f6036500e3809b203af00c303ea81f5c0092096f01a981dd4131607670091c15c40ad2012305984074e0fae07d504be8169c097e04c102ee81274098e094503c782632037b07d703ea8262c102e0949040982df40cf206f9037a804e40a920007055880e6c192605eb04c9815a4183e098d040481e34134a0d24809cc1f5c0faa0949037c803de132e097e8074c1f5c0faa098b000182df40cf200c30024825bc06a6084f03ba81d9c12e6002902c382cc40a9e055504be803a412920b7f047181cc403be0b6e8074c1f5c0faa098b000182df40cf2084f02c38153c12fa004904b780d4c0eea07670061800a41662072b000c82c041326078d006fc311c1319004983eb81f5400060b7d04c581d9c027206f9037a800dc1032067d0024825240ee600e9007b81cac037a01c50135816240b0e0c1b04288155412fa0a230647826440e7a0b0103ca81e34131e098d041a83334188e0ba105bd8264c128e0ccf000c80b8401be0ba880e2c1f5c0faa075d03c481e04111a098e80dec1f5c0faa004904a4803dc0e56077304c5804bc038a029900de8251403ae0031001980134002e097f04a380014176d01bd83eb81f54037a094880e2c1f5c0faa004904a4803dc0e5600e903b9800dc00060b7d04c581d9c02620a6700e281d74106a08270418820b4131e0991037d828fc0e7a0c3d062882c0413b20797044381434128901c583ea81f5c01d20a6705bd803dc0092094903b98262c00060b7d033e82064006e0767037c81bd4092e0ba504e68258414460a6b05c581bec19ae078104c6809ac0e7e020702c582cc40a0e0123800c8264a01ef00e903eb81f540092094904c58000c16fa067d040c81d9c02b2012f037c81bd412960831007b8047c02460a6104478125c139a07fb03ee8288c1716094502c58335c03ae0507045c8263413d20992808fc20c40fae07d5008f403de0faa07d704a5820c41292098b033e820640dfe00f702158102c0246073103ab81cb401fe094502cf8212c12660bdf0621816240ad60c288091c1f5c0faa094902058251c002e042b038080a640ee6098b040c804cc128a084b05ef800cc024301c704bf403de0faa07d704a5820c4131606f9037a8223c0ff60bdc8074c1f5c0faa004904a481dcc13160819000182df402b2012f00748252c106200f700908048c128a013305308223c0ff6095f060d825fc12fa01a980e282a8a026707d703ea825240ee6029902158102c0e02094700e9811b2024707d503eb8252c1062094904c582064103a081b042580f0c0fba0bdf038080f1c12fe041b00e382e3c12ed012183ea81f5c1296083104c582064060e012f040e8206c0e62072d04f0803fc1a5e0945020d8102c0e02084b02cf82f7c12ee0c2904bf809a417a900f7841881f5c0faa0949007b8047e0e5a09e104a28102c0a1a051d0614403de01e60701063c81f5c0faa0949007881dcc044e0031001982514002e004d04a3825fc08160b8f00048284a01d307d703ea801241292077304c58000c16fa067d040c800dc025e072b03c3803b404d600e9007981c0418f202270615800cc128a099303b48141c1602058b03c98287a01d307d703ea8262c006e004904a481dcc0f0e026b000182df40cfa081903b381be40dea0821040f8206c0b12058704af821441716055504bf8288c132e00e904bb8284c07ce0485031b824c201d307d703ea8262c006e004904a481dcc0f0e026b000182df41836097d040c8257c12fe00ed0395819f4025e0b8f0002806b40072099303b48311c160200e183c682632009307d703ea8262c00060b7d033e82064006e076701a7804d40dfe06f9037a82084103e0b81007482fac0a5e042d00248298c0c420623007081dd40f0e026b0014816240b0e0b8b031d818dc0c7a0931008a8121c0c9e0b7b007b80dac0bb2098e8070c10b40fae07d504c5814bc17020d9d04c7808e401c2011d842582512009307d503eb81bfc01d20beb02168262c0a5e0b81000182df40536013500248367414ce098f05bd81e2401c2075f03fa82004108e0a89057780aca01c307d503eb8299c16f6098b033e820640ece06f9037a816240b0e0ccf04288313c1986099104a381cf4023a03ee8024c03840faa07d7037f803a417d6042d04c5814bc1702000305be819f41032003703b3804cc0df206f504108207c0eea011f0091804840352026b00148161c04460b8b02238012409360931041a818ac131e036b05bd409ae0fae07d503af8212c1082094504c681cbc0e7e0b0080d4c1f540fae06ff05f582764085a098b029782e040cfa0819027982e5412e6095f04be82294131e07f5040080acc11b206a905fb403860fae07d504c581bfc01d20beb029782e0400060b7d03b380a6c03520787015580382035309d9021681f5c0faa098b029782e040cfa0819014d804c40df206f506ce8299c131e0b7b03c48234c118e098d0420805540b12058706688333c0aca0cc3061e81fe4146e09468070c1f5c0faa000305be81bfc01d20beb04ec82e041316029b03ba81e1c01c201a9011181d7c0fda08010427828d41402019304c74088e0fae07d5000182df40dfe00e905f582764085a098b029782e040cfa081903b3804c40df206f50014816240b0e085105c5815541446089900248126c14f207f9041881bec187a03b28024c10b40091) (ReplayFast.packedGroup 2 0x4904b780d4c109e077503b3804c4025e058702c5828f401e6050703808264c01de0c7901028089c16620945000c80084004a023b04a48251c13d60add0111c101c12ed01c783eb81f541316000305be819e40186084f0024825bc0eea012f037f82174038e0a3d007981c04003e00ef063c82c04044e094503c981e3c009a097d04c68358c0a9e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x98b009781ff40fe601a301028153c0a92097d04bf81cdc01d20a3d0079828e416020701011381e4c1289020583eb81f5400060b7d03f98068c106607fd04c5819e40186) (ReplayFast.packedGroup 0 0x20583ba8000c16fa))))
def a20 : List (Nat × Nat) := [(36,0x141060828c0c001f), (111,0x10007083601ae0a004302100c004e), (112,0xce04302100a204d), (116,0x2820f106c028c14006001800a403e00c), (123,0x6a02701300950490218108019), (142,0xe10688218108048), (143,0x8c03841b20c1054828c032009), (144,0x1a808604201e40b2019), (145,0xa083841be0cf04f021810803e010007c03200e), (153,0x11806082e41520a304c012403e008), (156,0xd40518270130095), (212,0xa403200d00550268124032008), (222,0x8c03c41b00a3050827812a07c0300144070008), (226,0xfd060828c062029), (227,0x14107882c014607003000c005201f), (233,0x8003f41f20ec06e035417607c), (235,0xa083c41be0cf051818003e019), (255,0x10007783841b80d0067832c140060), (258,0xa083c41620a304302100c004101800a403e00e), (273,0x1720b704c8218108034), (309,0x1410708344146030014808003e00c)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe903ca805bc022b097d0089c153c00c100e981c080a6c0fae07d50580828040e62072d011a825140a1a0a72804bc1f5c0faa011300888045416f6099102de8056a007707d503eb8264c13160841001c8252c0092096f03ba81d9c069e012f001d81c04070200e9004b805bc0246013d03a282cc400320021001282524032309470209827aa027b012f03eb81f541316004904b7805bc0702093b000f81dd4044e0b0104a28030c0462013c80b7c1f5c0faa075703cb8089c12890123810181dbc0eda0039001d80d3c0faa07d704a581c040092096f01c0803a4012e098b02b78000c16fa0663049d8007c1082077503b380c1c0536016f009781bf40df206f7037a81bcc0e1a0b01009183564160a097d05c5815240aae062b04bf806b413ee00dd011880bfc01ea032504a281bec0a56024d061982524175608e7014581c3c0322072303e1832e4197501ad838080e0412760307014d81f5c0faa0d5d04c38195c08e209468091c15bc0cc6070101c0824ec060e029b037c81bd40ffa0813006e8033419ee0d5d0179803be05ae065c8074c1f5c0faa0b7b01018017a012f07d503eb8012412de070101c08262c1082000305be80c1c02de012f0331815bc00c2058902a7815240aae07f103fe8205c12fa097f006e80acc019a094900fc81e5417de019106194017e0fae07d505bd8230c10e5003b83eb81f541316084104a58012412de000305be80d3c0536012f033a803cc018a058702c4800a40a9e056f04be82dec0f2a036b046180d0c05c20947020a821ec18d2059d0500400e60faa07d70024825bc0eea000305be8262c0ece034f014d804bc0dfe06f9037a8025c131e00e9002f82fac0cea00ef05bd80dac0226016304208048c0e8a074103a481cf40ede076901028264c00720817064882e2c0a9e054902aa825f412fe0005001d82384113205e506308188406860a630076c236c050d003b83ea81f5c1322003b0237824240ff20892801dc1f540fae099305bd81be4128e03a3017080eec0686001383fc802e2000b07d703ea803b4035a003b00098001412ee019982138284a007307d503eb8264c1316084105bd80dac0cea034f009781bfc0df2086304a4803b40066003900d6825fc0a9205e300038161c156204f103fe8159409b200b900cc80d0a024707d703ea8262c0092096f03ba8025c01de098f05bd80dac0226016304208000c16fa06ff002f82fac0cea00e903b38081c0f2a097d02a7832441562012304a44081e0faa07d70024825bc0eea009700778263c16f6036b00898058c00060b7d04c581bfc00be0beb033a803a40ece029b01028264c04060b31000c82524057a07f906d582dba040b07d503eb8263c13160c4703f481fdc0ffa0dab01444058e0faa07d705bd8263c0ece034f014d8060c0dfa070d04c681cfc0f220207012e83234118e0b3100bd80d0c068a017903df808dc0f3a0221038f82a740f9e094505fd8264a01df07d703ea8000c16fa098b037f8017c17d6067500748025c131e004904b781dd40536018301028263401de01c7039f81e44040e015101b5809741602056b0646805ec15620163050f408160fae07d5000182df4131606ff002f82fac0cea00e9004b8263c0092096f03ba8207c103a084102b7801840b12054f03f481fc40ffa081704be80acc12920795039b81cac1602073d027a4071e0fae07d5000182df41316067504c78012412de0767037c81bd410c2085f04c6805440ad605f5055882e2c0c560d33032e822a413210151839f81dd40ece0821040e81f5c0faa09930100804141662010f008a8251c1afe0401020b804fe110a03f68082c006407b900ef83eb81f5400060b7d04c581bfc00be0beb033a803a40092096f03ba81d2c0e62072b0397809ac1292094506488205c0a9e05490036835d200bf00e9004b81f540fae004904b781dd400060b7d04c58007c04d6005f039881d5c0e560729039281cbc12920945040b803bc16f6066302c3816240a9e054902b7815ac1ae900ef814d81f540fae098f01c0808cc050e0b6d054682804127600ef018381bf40dee06f3038682c24197a0da9046d8098404ae0c2704c681fcc12fa08cd060480914144e0993009f8235a00bf07d703ea8262c0092096f03ba8007c04d6009704c780e04127602330077803a400060b7d0183804bc027a005f03ca81e4412fa098d02a78018416f601310179819d419220ab104a4815a40209013183eb81f54059a02cf01688264c128e056902508284409fd0061833182a4a00bf0097000f81f540fae004904b78263c07020233049d8262c0eea026b009e803bc00060b7d018380a6c026206fd037b81bcc0e1a0b01014382804151a0741039e81cec0e7e099100c982634104605c303f9820940df60c0900308017c144e099303db82f9c027f0b8d04bf404f60faa07d704c78012412de0775000182df41316029b00ac825140f2e014f058080a1c14020741039e81cfc16da099100c9826340b8607f304658196412f900e983ea81f5c012e098f0024825bc13160307014d80564025e06fd037b81bcc0e1a0a3d007981c0401de0c7901c0808cc044e02f10179825140f96004d03cb80544029e097f011d82804151a07b5009e804fc0e7608d6804bc1f540fae004904b78000c16fa098b009780814038e02b104be8153c012e00e903ab81e5c0f22094504c680ad401e607010113c14b4044d02b583eb81f541316000305be819e4109e058705588205c03ae0948804bc08140fae07d50158825f402e2000305be8169c1316054f033c8030c109e004904b781dd40ece06ff037c81bd40e72074b03a88007c0982023b05f58161c15620c9104098215c129208090076834940bce05e5004b803f601fa09768158c0814038e07d703ea8000c16fa0795007481ce40e6e02b28074c030c047607d503eb8012412de077504c5803a4160208170136c1cac1291023b83ea81f5c0092096f03ba8262c025e0a3d007982c04003e07008102c030c0faa07d700248081412dd) (ReplayFast.packedGroup 2 0x7fd0461825f401ba08d903ca80a4a027b07d703ea8262c027a050d0101c1cb4128901ad83eb81f541316066302b4821040df206f5003081624171607fd03158037402df0a4d032e4048e0fae07d504c58143c018a006c8074c1f540fae05bd04c881cf40b6605bf04c58012412de0097001d815a41082000305be8198c01d6094903ba804bc003e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xe983eb81f541316004904b78025c007605690420800e41296000305be81d9c060e029b0331803ac12920123038080e04127600f10074804f400c2058900d68153c0fe2) (ReplayFast.packedGroup 0 0x6b601ba00ff05cc8251c080a097705ea825fc0a9202b50463830240b49))))
def a21 : List (Nat × Nat) := [(2,0x11807e83e414609902b8154082029010006402c008), (9,0x19e0a304481c40de02e), (28,0x2820a303000c005201f), (29,0x14106b033c14607103000f806001f), (47,0x2fc0fe054828c10007903881780ae03e), (48,0x3fc1fa0e106e036019e060), (75,0xcf051810407e01f), (116,0xa083fc19e0a3038818006001f), (118,0x5c01e00a304001fc0e206f034014009a030), (119,0x10007f83e81dc0de03f01e40ee057), (126,0x168086042010407a02d), (130,0x1fe0f9051815c03e017), (137,0x3fc1fa0e106c033c19a060), (138,0xff07e83841b00cf04302100c004c), (145,0x3fc1f20d7068028c0c0028), (152,0x118070836019e0c905181fc0f207702c00e0040008), (158,0x5041b20d7068028c0f207103000c003e019), (159,0x1ec0d605f02dc1640a60518278130036), (168,0xa083fc1f20d6051813c08201f), (177,0x5041fc0f0067028c10003e01800a404001f), (183,0x17808003fc1f40ee06f035c10007e03c81a00b0038), (200,0x1f00d6054828c13209604302100f2036), (204,0x3f41f20b50518264128034), (214,0x2f01700a083f41f00ee07303901c20d806b833c1720b0054828c11c088043021010007f03c81c40c005801800a003e019), (227,0x2820ff07c83c01b00ce05181f80c001f), (257,0xc80430210032009), (275,0x11807083641920a303c810403e008), (310,0x980430210052009), (346,0xa083c41b80d8067828c0c001f)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x93f00b88263416fa0b7b04be807ec06ba01ed010d80864127601e5042781a1c10320beb06368251c02320b31000b800840046094904c98274c085a0461024b80ee4088a0449065f82264009b0563046e400c60eb6075d000181ddc043a06ff040e8206c0fae07d504a5800c416fa004d03c181e2c0efa037b04c7827741266017104c68251412fa01fb00f68086c127601cb05f58326c1a5d004d83eb81f5400620b7d03ad81d740006029b04b782e04009a098f03bf80dd414360015012d80a42009b004d03eb81f5412de0b8104a4800c416fa094b03ad81d740eaa000303bb80874025e093300b882754128a097d0380804cc039601ed01b88299c0436005580fe82dea009b07d703ea825bc1702094904a581d6c0eba0755000180c1c043a012f03c281de4131e099104ee824fc126609d504c682dec128a070100fd80d8c026601cb04ff821a4173206870026400c60faa07d704a581d6c0eba0755000180c1c0536021d0097800c412de0b810004825240e0201cd001c81e140ef2098f04c882774127e0933033d8263416f6094500fd80d8c026609ff043482e64009b08190024c312c128d003983eb81f54111a098f01bf8037411a5003183ea81f5c1296075b03a381d740eaa000303bb8087403060159040e8206c0f06078b03be825b40566098f04c882774124608cf03f781f841266098d05bd816ec1a5e00ff04be8251403f6036d00bd81c04047a093b00a78057c13cd000983ea81f5c1296075d040e8206c1a5e09d503f78263c0f0a02b28001c1d9c060e06f9037a8207c103607d703ea8262c00060b7d0024825bc0012075d03c181e2c0f0e0d3d03be825b40566094b0427819e419ca05a901e881fc4124607df05b88165408a2044105bd81c0412ee099505c58202406ca0c79069080096196206468004c1f540fae004904b781dd400060b7d04c581bfc0072094b0018826340e7e0009002682fac0cea00c50012800a412fa0847060c400a60fae07d503c682c040e72073704b6820ac05650025801c81f540fae06ff002682fac018a000305be8262c0cea002500048252c0092096f03ba8207410360731005f834bc082a080104128251c00520991000b80502009b0025000481f540fae003104c681cfc0072094b0024825bc0eea000305be8262c05360135037e81bdc0de6070d040e8007c01e2003304a28212c1266098f03c880e0416020723039382d44007608250415826440df60111013182b1c05160a0103d9809340ffa005504be8005c0282054f01048163a007707d503eb824cc131e0381049d81e44060e029b037e81bdc0de6070d01e18037414020287054680bc405e6025903e581e9411ad0025800481f540fae003104c6800e41296004904b78000c16fa098b018380a6c103a081b04a48326c102e004d0380800ec128a084b04998263c0f220381049d801cc13220825006680f1c01ba0413021182804050e094704bb8099403260b6d00128233c11920a2704bf401ce009a0701000f81f540fae004904b781dd40062098d039f800e40076094504998263c0f220b0101c08262c1096094b064d8252400060b7d014d804dc026a06fd037b81bcc0e1a0111013180a2c140209f7006e803d4084607f30412820ac12ee008d056381bec0e360073003b8289c16c20d1504bf401360fae07d504c582524102e003904a58326c0012003104c681cfc0092096f03ba8000c16fa0767040e8206c0cea0d2f0219825441002082505bc800a403660990801dc1f540fae003104c681e3c13160949040b800240072004904b78000c16fa0767014d81be40dea0019001d8212c1266098f060980e0416f60a0103318098c04ca058704c88056c08e60b8a801dc1f5c0faa0949000c800c4131a078f0024825bc0eea073f000f82c040072094b064d8002400060b7d018380a6c10be085d001d8285c117a098f060981694038e0b7a801dc1f5c0faa0949000c8262c102e094b064d825bc086600f502098108c128e0977001d825cc12fe01c30012400ee0faa07d704a5825bc10be085d04c781694070209850193803fa004b07d703ea80adc172e02f5013482b42003307d703ea808c400fa098e8004c1f540fae003104c681cfc0072094b0024825bc0eea098b03b38060c025e00f30380800241292052b0288825141326078f01008050c02f2011b059880084004a01908004c1f5c0faa098b00978012412de00f30380831e4003e003104c681cfc0072094b03ba8000c16fa07670078800cc128a052b0286814741326097f000c807e404020cdb000482cc412ee0a130087801aa0067078f039682c02006307d503eb800e41296004904b781dd400060b7d04c580c1c025e003b04c7824cc128a00e9038080b2c02620c790026825fc035a09490396800c400660b8f00048005c12ee006b0509406b60e020c7903eb81f541266094504a5820cc10ee051102098108c00fa099304a3825dc027b02d505f1404c6007207d503eb800ec131e00e903808007c1266094504a5820cc1316000305be819e40186004904b78025c1082077503b382074103602b502a7815240aaa097d03c982c040e62072d01e382524102e08e1001480eec16f20b308074c1f540fae094b04198262c00060b7d033c821040092096f009782074103600f30062834bc0b1201d7064d400ee0faa07d70024825bc012e098b0420800e400060b7d001d815a401d2050f033a803140b1100e983ea81f5c0092096f004b800ec131608410380803a40a22013d04a4403a60faa07d70024825bc01d20b7b01b58262c012e003b02b48210400060b7d01028205c129207d703ea8262c00060b7d00248210412de0097001d815a401d20b7b01b5808140fee003903fe803fc0e0200dd049d81dd4060e029b00978217c10ba00f100d680bcc0b960da902d281d5c0261020582c4819e4187501ad83ea81f5c0092096f007482dec06d60701049d8025c0076003904a58000c16fa098b018380a6c10be085d040e8206c0fd207f703fe806b4078d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x21d00108085c04360a3d00f4825fc1282095704bb8298c10d9002183eb81f541292081504a28030c00060777001b8005c16020731010e81bfc12fa01ed010d808641276053305f5800fc196e0d2701d9813ac124d0017800181ddc0ece021d037f81be40dea07d703ea81d740e8e075b001881e1c0f12078103bd825bc131e096d04c882774038a) (ReplayFast.packedGroup 1 0x860e02093b03eb81f540186000303bb800dc002e0b01039582524102a072f04a281cc4060e))))
def a22 : List (Nat × Nat) := [(1,0xa0828c0c001f), (4,0x1fa0f9060828c062028), (11,0xa0828c06201f), (12,0xa304c81e40d2049), (16,0x5041f00f1060828c10007d02f014005201f), (18,0x4001fa0f407603841b80db06802800f8060), (20,0x2820fd054828c09e04d018008001c008), (25,0xa0813c092030010006401c00c), (28,0xb803f41820b005181e40c202c), (29,0xa083241600a303c813c08203801800a000c004), (36,0x10006082e015e0a00430210080036), (38,0x4001c20db06c035c1aa0d005d028c14009e), (42,0x1fc08604201840be01f), (158,0x2f00f803c81a00b005702a80e006e035), (258,0x3f81fa0f807083781b00d00600280100060)]
def s23 := carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits4 (runProg 6 (evenMask 34) (s22,get4 s22 0) p22).1 a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step22 {f : Nat → Bool} (h : Good4 f s22) : Good4 f s23 := splice4 h ok22

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p23 : Prog := ReplayFast.packedGroup 1 0x430037000b82c040e5e0945039582524060e0701049d8008403fa016905bd821ac14cd
def a23 : List (Nat × Nat) := [(16,0xa083e01e20c1051821810808003e81840a0040014808003e00e)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1790 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1790 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1790 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1790 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1790 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1790 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1790 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1790 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1790 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1790 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1790 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1790 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1790 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1790 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1790 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1790 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1790 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1790 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1790 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1790 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1790 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1790 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1790 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1790 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1790 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1790 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1790 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1790 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1790 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1790 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1790 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1790 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1790 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1790 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1790 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1790 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1790 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1790 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1790 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1790 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1790 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1790 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1790 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1790 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1790 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1790 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1790 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1790 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1790 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1790 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1790 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1790 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1790 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1790 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1790 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1790 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1790 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1790 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1790 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1790 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1790 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1790 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1790 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1790 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1790 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1790 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1790 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1790 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1790 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1790 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1790 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1790 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1790 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1790 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1790 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1790 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1790 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1790 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1790 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1790 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1790 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1790 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1790 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1790 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1790 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1790 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1790 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1790 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1790 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1790 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1790 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1790 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1790 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1790 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1790 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1790 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1790 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1790 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1790 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1790 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1790 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1790 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1790 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1790 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1790 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1790 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1790 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1790 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1790 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1790 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1790 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1790 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1790 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1790 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1790 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1790 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1790 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1790 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1790 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1790 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1790 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1790 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1790 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1790 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1790 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1790 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1790 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1790 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1790 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1790 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1790 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1790 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1790 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1790 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1790 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1790 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1790 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<1790 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<1790 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<1790 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<1790 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<1790 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 64, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<1790 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg143 : ∀ i : Fin 64, outRef (9152+i.val)%2≠0 → outRef (9152+i.val)/2<1790 ∧ newAt (outRef (9152+i.val)/2)=(9152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg144 : ∀ i : Fin 64, outRef (9216+i.val)%2≠0 → outRef (9216+i.val)/2<1790 ∧ newAt (outRef (9216+i.val)/2)=(9216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg145 : ∀ i : Fin 64, outRef (9280+i.val)%2≠0 → outRef (9280+i.val)/2<1790 ∧ newAt (outRef (9280+i.val)/2)=(9280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg146 : ∀ i : Fin 64, outRef (9344+i.val)%2≠0 → outRef (9344+i.val)/2<1790 ∧ newAt (outRef (9344+i.val)/2)=(9344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg147 : ∀ i : Fin 64, outRef (9408+i.val)%2≠0 → outRef (9408+i.val)/2<1790 ∧ newAt (outRef (9408+i.val)/2)=(9408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg148 : ∀ i : Fin 64, outRef (9472+i.val)%2≠0 → outRef (9472+i.val)/2<1790 ∧ newAt (outRef (9472+i.val)/2)=(9472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg149 : ∀ i : Fin 64, outRef (9536+i.val)%2≠0 → outRef (9536+i.val)/2<1790 ∧ newAt (outRef (9536+i.val)/2)=(9536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg150 : ∀ i : Fin 64, outRef (9600+i.val)%2≠0 → outRef (9600+i.val)/2<1790 ∧ newAt (outRef (9600+i.val)/2)=(9600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg151 : ∀ i : Fin 64, outRef (9664+i.val)%2≠0 → outRef (9664+i.val)/2<1790 ∧ newAt (outRef (9664+i.val)/2)=(9664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg152 : ∀ i : Fin 64, outRef (9728+i.val)%2≠0 → outRef (9728+i.val)/2<1790 ∧ newAt (outRef (9728+i.val)/2)=(9728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg153 : ∀ i : Fin 64, outRef (9792+i.val)%2≠0 → outRef (9792+i.val)/2<1790 ∧ newAt (outRef (9792+i.val)/2)=(9792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg154 : ∀ i : Fin 64, outRef (9856+i.val)%2≠0 → outRef (9856+i.val)/2<1790 ∧ newAt (outRef (9856+i.val)/2)=(9856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg155 : ∀ i : Fin 64, outRef (9920+i.val)%2≠0 → outRef (9920+i.val)/2<1790 ∧ newAt (outRef (9920+i.val)/2)=(9920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg156 : ∀ i : Fin 64, outRef (9984+i.val)%2≠0 → outRef (9984+i.val)/2<1790 ∧ newAt (outRef (9984+i.val)/2)=(9984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg157 : ∀ i : Fin 64, outRef (10048+i.val)%2≠0 → outRef (10048+i.val)/2<1790 ∧ newAt (outRef (10048+i.val)/2)=(10048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg158 : ∀ i : Fin 64, outRef (10112+i.val)%2≠0 → outRef (10112+i.val)/2<1790 ∧ newAt (outRef (10112+i.val)/2)=(10112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg159 : ∀ i : Fin 64, outRef (10176+i.val)%2≠0 → outRef (10176+i.val)/2<1790 ∧ newAt (outRef (10176+i.val)/2)=(10176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg160 : ∀ i : Fin 64, outRef (10240+i.val)%2≠0 → outRef (10240+i.val)/2<1790 ∧ newAt (outRef (10240+i.val)/2)=(10240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg161 : ∀ i : Fin 64, outRef (10304+i.val)%2≠0 → outRef (10304+i.val)/2<1790 ∧ newAt (outRef (10304+i.val)/2)=(10304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg162 : ∀ i : Fin 64, outRef (10368+i.val)%2≠0 → outRef (10368+i.val)/2<1790 ∧ newAt (outRef (10368+i.val)/2)=(10368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg163 : ∀ i : Fin 64, outRef (10432+i.val)%2≠0 → outRef (10432+i.val)/2<1790 ∧ newAt (outRef (10432+i.val)/2)=(10432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg164 : ∀ i : Fin 64, outRef (10496+i.val)%2≠0 → outRef (10496+i.val)/2<1790 ∧ newAt (outRef (10496+i.val)/2)=(10496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg165 : ∀ i : Fin 64, outRef (10560+i.val)%2≠0 → outRef (10560+i.val)/2<1790 ∧ newAt (outRef (10560+i.val)/2)=(10560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg166 : ∀ i : Fin 64, outRef (10624+i.val)%2≠0 → outRef (10624+i.val)/2<1790 ∧ newAt (outRef (10624+i.val)/2)=(10624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg167 : ∀ i : Fin 64, outRef (10688+i.val)%2≠0 → outRef (10688+i.val)/2<1790 ∧ newAt (outRef (10688+i.val)/2)=(10688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg168 : ∀ i : Fin 64, outRef (10752+i.val)%2≠0 → outRef (10752+i.val)/2<1790 ∧ newAt (outRef (10752+i.val)/2)=(10752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg169 : ∀ i : Fin 64, outRef (10816+i.val)%2≠0 → outRef (10816+i.val)/2<1790 ∧ newAt (outRef (10816+i.val)/2)=(10816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg170 : ∀ i : Fin 64, outRef (10880+i.val)%2≠0 → outRef (10880+i.val)/2<1790 ∧ newAt (outRef (10880+i.val)/2)=(10880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg171 : ∀ i : Fin 64, outRef (10944+i.val)%2≠0 → outRef (10944+i.val)/2<1790 ∧ newAt (outRef (10944+i.val)/2)=(10944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg172 : ∀ i : Fin 64, outRef (11008+i.val)%2≠0 → outRef (11008+i.val)/2<1790 ∧ newAt (outRef (11008+i.val)/2)=(11008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg173 : ∀ i : Fin 64, outRef (11072+i.val)%2≠0 → outRef (11072+i.val)/2<1790 ∧ newAt (outRef (11072+i.val)/2)=(11072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg174 : ∀ i : Fin 64, outRef (11136+i.val)%2≠0 → outRef (11136+i.val)/2<1790 ∧ newAt (outRef (11136+i.val)/2)=(11136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg175 : ∀ i : Fin 64, outRef (11200+i.val)%2≠0 → outRef (11200+i.val)/2<1790 ∧ newAt (outRef (11200+i.val)/2)=(11200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg176 : ∀ i : Fin 64, outRef (11264+i.val)%2≠0 → outRef (11264+i.val)/2<1790 ∧ newAt (outRef (11264+i.val)/2)=(11264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg177 : ∀ i : Fin 64, outRef (11328+i.val)%2≠0 → outRef (11328+i.val)/2<1790 ∧ newAt (outRef (11328+i.val)/2)=(11328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg178 : ∀ i : Fin 64, outRef (11392+i.val)%2≠0 → outRef (11392+i.val)/2<1790 ∧ newAt (outRef (11392+i.val)/2)=(11392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg179 : ∀ i : Fin 64, outRef (11456+i.val)%2≠0 → outRef (11456+i.val)/2<1790 ∧ newAt (outRef (11456+i.val)/2)=(11456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg180 : ∀ i : Fin 64, outRef (11520+i.val)%2≠0 → outRef (11520+i.val)/2<1790 ∧ newAt (outRef (11520+i.val)/2)=(11520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg181 : ∀ i : Fin 64, outRef (11584+i.val)%2≠0 → outRef (11584+i.val)/2<1790 ∧ newAt (outRef (11584+i.val)/2)=(11584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg182 : ∀ i : Fin 64, outRef (11648+i.val)%2≠0 → outRef (11648+i.val)/2<1790 ∧ newAt (outRef (11648+i.val)/2)=(11648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg183 : ∀ i : Fin 64, outRef (11712+i.val)%2≠0 → outRef (11712+i.val)/2<1790 ∧ newAt (outRef (11712+i.val)/2)=(11712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg184 : ∀ i : Fin 64, outRef (11776+i.val)%2≠0 → outRef (11776+i.val)/2<1790 ∧ newAt (outRef (11776+i.val)/2)=(11776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg185 : ∀ i : Fin 64, outRef (11840+i.val)%2≠0 → outRef (11840+i.val)/2<1790 ∧ newAt (outRef (11840+i.val)/2)=(11840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg186 : ∀ i : Fin 64, outRef (11904+i.val)%2≠0 → outRef (11904+i.val)/2<1790 ∧ newAt (outRef (11904+i.val)/2)=(11904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg187 : ∀ i : Fin 64, outRef (11968+i.val)%2≠0 → outRef (11968+i.val)/2<1790 ∧ newAt (outRef (11968+i.val)/2)=(11968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg188 : ∀ i : Fin 64, outRef (12032+i.val)%2≠0 → outRef (12032+i.val)/2<1790 ∧ newAt (outRef (12032+i.val)/2)=(12032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg189 : ∀ i : Fin 9, outRef (12096+i.val)%2≠0 → outRef (12096+i.val)/2<1790 ∧ newAt (outRef (12096+i.val)/2)=(12096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<12105) : outRef i%2≠0 → outRef i/2<1790 ∧ newAt (outRef i/2)=i := by
  by_cases he0_95 : i<6080
  · by_cases he0_47 : i<3008
    · by_cases he0_23 : i<1472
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
        · by_cases he11_17 : i<1088
          · by_cases he11_14 : i<896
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
          · by_cases he17_20 : i<1280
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
      · by_cases he23_35 : i<2240
        · by_cases he23_29 : i<1856
          · by_cases he23_26 : i<1664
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
          · by_cases he29_32 : i<2048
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
        · by_cases he35_41 : i<2624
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
    · by_cases he47_71 : i<4544
      · by_cases he47_59 : i<3776
        · by_cases he47_53 : i<3392
          · by_cases he47_50 : i<3200
            · by_cases he47_48 : i<3072
              · have h := routePg47 ⟨i-3008,by omega⟩
                rw [show 3008+(i-3008)=i by omega] at h
                exact h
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
              · by_cases he51_52 : i<3328
                · have h := routePg51 ⟨i-3264,by omega⟩
                  rw [show 3264+(i-3264)=i by omega] at h
                  exact h
                · have h := routePg52 ⟨i-3328,by omega⟩
                  rw [show 3328+(i-3328)=i by omega] at h
                  exact h
          · by_cases he53_56 : i<3584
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
            · by_cases he56_57 : i<3648
              · have h := routePg56 ⟨i-3584,by omega⟩
                rw [show 3584+(i-3584)=i by omega] at h
                exact h
              · by_cases he57_58 : i<3712
                · have h := routePg57 ⟨i-3648,by omega⟩
                  rw [show 3648+(i-3648)=i by omega] at h
                  exact h
                · have h := routePg58 ⟨i-3712,by omega⟩
                  rw [show 3712+(i-3712)=i by omega] at h
                  exact h
        · by_cases he59_65 : i<4160
          · by_cases he59_62 : i<3968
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
            · by_cases he62_63 : i<4032
              · have h := routePg62 ⟨i-3968,by omega⟩
                rw [show 3968+(i-3968)=i by omega] at h
                exact h
              · by_cases he63_64 : i<4096
                · have h := routePg63 ⟨i-4032,by omega⟩
                  rw [show 4032+(i-4032)=i by omega] at h
                  exact h
                · have h := routePg64 ⟨i-4096,by omega⟩
                  rw [show 4096+(i-4096)=i by omega] at h
                  exact h
          · by_cases he65_68 : i<4352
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
      · by_cases he71_83 : i<5312
        · by_cases he71_77 : i<4928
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
        · by_cases he83_89 : i<5696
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
          · by_cases he89_92 : i<5888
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
  · by_cases he95_142 : i<9088
    · by_cases he95_118 : i<7552
      · by_cases he95_106 : i<6784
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
        · by_cases he106_112 : i<7168
          · by_cases he106_109 : i<6976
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
          · by_cases he112_115 : i<7360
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
      · by_cases he118_130 : i<8320
        · by_cases he118_124 : i<7936
          · by_cases he118_121 : i<7744
            · by_cases he118_119 : i<7616
              · have h := routePg118 ⟨i-7552,by omega⟩
                rw [show 7552+(i-7552)=i by omega] at h
                exact h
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
          · by_cases he124_127 : i<8128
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
        · by_cases he130_136 : i<8704
          · by_cases he130_133 : i<8512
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
          · by_cases he136_139 : i<8896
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
            · by_cases he139_140 : i<8960
              · have h := routePg139 ⟨i-8896,by omega⟩
                rw [show 8896+(i-8896)=i by omega] at h
                exact h
              · by_cases he140_141 : i<9024
                · have h := routePg140 ⟨i-8960,by omega⟩
                  rw [show 8960+(i-8960)=i by omega] at h
                  exact h
                · have h := routePg141 ⟨i-9024,by omega⟩
                  rw [show 9024+(i-9024)=i by omega] at h
                  exact h
    · by_cases he142_166 : i<10624
      · by_cases he142_154 : i<9856
        · by_cases he142_148 : i<9472
          · by_cases he142_145 : i<9280
            · by_cases he142_143 : i<9152
              · have h := routePg142 ⟨i-9088,by omega⟩
                rw [show 9088+(i-9088)=i by omega] at h
                exact h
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
          · by_cases he148_151 : i<9664
            · by_cases he148_149 : i<9536
              · have h := routePg148 ⟨i-9472,by omega⟩
                rw [show 9472+(i-9472)=i by omega] at h
                exact h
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
        · by_cases he154_160 : i<10240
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
      · by_cases he166_178 : i<11392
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
        · by_cases he178_184 : i<11776
          · by_cases he178_181 : i<11584
            · by_cases he178_179 : i<11456
              · have h := routePg178 ⟨i-11392,by omega⟩
                rw [show 11392+(i-11392)=i by omega] at h
                exact h
              · by_cases he179_180 : i<11520
                · have h := routePg179 ⟨i-11456,by omega⟩
                  rw [show 11456+(i-11456)=i by omega] at h
                  exact h
                · have h := routePg180 ⟨i-11520,by omega⟩
                  rw [show 11520+(i-11520)=i by omega] at h
                  exact h
            · by_cases he181_182 : i<11648
              · have h := routePg181 ⟨i-11584,by omega⟩
                rw [show 11584+(i-11584)=i by omega] at h
                exact h
              · by_cases he182_183 : i<11712
                · have h := routePg182 ⟨i-11648,by omega⟩
                  rw [show 11648+(i-11648)=i by omega] at h
                  exact h
                · have h := routePg183 ⟨i-11712,by omega⟩
                  rw [show 11712+(i-11712)=i by omega] at h
                  exact h
          · by_cases he184_187 : i<11968
            · by_cases he184_185 : i<11840
              · have h := routePg184 ⟨i-11776,by omega⟩
                rw [show 11776+(i-11776)=i by omega] at h
                exact h
              · by_cases he185_186 : i<11904
                · have h := routePg185 ⟨i-11840,by omega⟩
                  rw [show 11840+(i-11840)=i by omega] at h
                  exact h
                · have h := routePg186 ⟨i-11904,by omega⟩
                  rw [show 11904+(i-11904)=i by omega] at h
                  exact h
            · by_cases he187_188 : i<12032
              · have h := routePg187 ⟨i-11968,by omega⟩
                rw [show 11968+(i-11968)=i by omega] at h
                exact h
              · by_cases he188_189 : i<12096
                · have h := routePg188 ⟨i-12032,by omega⟩
                  rw [show 12032+(i-12032)=i by omega] at h
                  exact h
                · have h := routePg189 ⟨i-12096,by omega⟩
                  rw [show 12096+(i-12096)=i by omega] at h
                  exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<12105 → wantedMask (newAt (0+i.val))=get4 s24 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<12105 → wantedMask (newAt (64+i.val))=get4 s24 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<12105 → wantedMask (newAt (128+i.val))=get4 s24 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<12105 → wantedMask (newAt (192+i.val))=get4 s24 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<12105 → wantedMask (newAt (256+i.val))=get4 s24 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<12105 → wantedMask (newAt (320+i.val))=get4 s24 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<12105 → wantedMask (newAt (384+i.val))=get4 s24 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<12105 → wantedMask (newAt (448+i.val))=get4 s24 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<12105 → wantedMask (newAt (512+i.val))=get4 s24 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<12105 → wantedMask (newAt (576+i.val))=get4 s24 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<12105 → wantedMask (newAt (640+i.val))=get4 s24 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<12105 → wantedMask (newAt (704+i.val))=get4 s24 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<12105 → wantedMask (newAt (768+i.val))=get4 s24 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<12105 → wantedMask (newAt (832+i.val))=get4 s24 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<12105 → wantedMask (newAt (896+i.val))=get4 s24 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<12105 → wantedMask (newAt (960+i.val))=get4 s24 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<12105 → wantedMask (newAt (1024+i.val))=get4 s24 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<12105 → wantedMask (newAt (1088+i.val))=get4 s24 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<12105 → wantedMask (newAt (1152+i.val))=get4 s24 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<12105 → wantedMask (newAt (1216+i.val))=get4 s24 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<12105 → wantedMask (newAt (1280+i.val))=get4 s24 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<12105 → wantedMask (newAt (1344+i.val))=get4 s24 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<12105 → wantedMask (newAt (1408+i.val))=get4 s24 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<12105 → wantedMask (newAt (1472+i.val))=get4 s24 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<12105 → wantedMask (newAt (1536+i.val))=get4 s24 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<12105 → wantedMask (newAt (1600+i.val))=get4 s24 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<12105 → wantedMask (newAt (1664+i.val))=get4 s24 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 62, newAt (1728+i.val)<12105 → wantedMask (newAt (1728+i.val))=get4 s24 (1728+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1790) : newAt i<12105 → wantedMask (newAt i)=get4 s24 i := by
  by_cases he0_14 : i<896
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
  · by_cases he14_21 : i<1344
    · by_cases he14_17 : i<1088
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
    · by_cases he21_24 : i<1536
      · by_cases he21_22 : i<1408
        · have h := newPg21 ⟨i-1344,by omega⟩
          rw [show 1344+(i-1344)=i by omega] at h
          exact h
        · by_cases he22_23 : i<1472
          · have h := newPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
          · have h := newPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
      · by_cases he24_26 : i<1664
        · by_cases he24_25 : i<1600
          · have h := newPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
          · have h := newPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
        · by_cases he26_27 : i<1728
          · have h := newPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
          · have h := newPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
