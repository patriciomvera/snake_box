import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
  let v : Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then 0xbd45580c042f90bd923548842890a402d708382100934641092c24a092063c18ec24748801d5075057506c457706bc1ae15d01ad06b057315c81ab15281c7099c1ce0cd41a6069032e0cb41a1068023f08f42d80b442d008e023608cc23208c400507fc1f507d0194064c191064018f else (if page < 2 then 0x318cc5f0964c5d00041c106fc1be3054c1306f0c0f4a1127a48a52794969228188895218a06264964559157855d15f055122cc4832b4d268495d238489430d22e030e0c60312495924a48908a30abc2ac095c2560954252259122325041d907708ac06e08ce06d81b522b924848d9222 else 0x27989e0323cc8d32312ae4a852974a4528649f125d494123e48acd0a2004809201c80320087e31fa07e0337c7ea336c7e735d0cde362869a1bfc6f832206fd32186fc35c8c8518706181868d54312528c0f9447611e0c7f11e8475310c47731e4c784a1525c48a83233080c65097425c)) else (if page < 4 then 0x3c80f1f4b052be4ae52b14a6928a498522f2fdcbf52fd12bd4ae12a44a7d27f2f78bdd2f712bb2f28bcc35dcbcb2f40d793904d5f2da4b762ddcb612d8cd5b3568b663574e2b2c392b64a8928749f525e48b0d102adcab32ac8a0e2a64a942a58cef2a5caa233c4cec2a80cee38f92b4 else (if page < 5 then 0x1ee47ba1f407bf1ef47bb1b486d91b58f9f406904d4150f823e04f803dfd04f4138f7e1804602181c60318146044054f5115b102d3cccf323cc50264094f2f405c42c10b442e10d043010bcf493f10fbb3ee8fa33e78f9b3e68f6e3db0f6b3da4f683d9c21b3d2cf583d40f4d3d30f21 else 0x3ed4ccd33e4d083404d05341cd0431c917e45f4c3d30b4c2c30ccc2b3d08c2a3d0115a2fe4bbd2f0cbc02efcbbe4394b502d5cb542d44b5240c4b042c0111f2980a69298ca6143c09d027349cc25849604390f8a3e250e33e210e13e1d0e024c493524d08c54328f3b4308f3843050b8))) else (if page < 9 then (if page < 7 then 0x3c1cef83bdcef6450514045111d8451d1db4810eda3b5ced644c112f44c51fb449ce953a28e8b395910c442910b3928e4743dd0ff38b90db436917c436517947d4ddf3778ddd472cd9641ed07941e91a746891a5361106941b906841b5067464cd60411104345d90464108d133fa516c else (if page < 8 then 0x1070417104043c10183ff0fcc3d80f383b20de4367053d1593038f143c3cf003b94ede3b0ceba3a7ce5d3938e4238d8def3680d8f35e8d6a3578c963144c022facbd12df8b672b20aa327bc970236889b20547eb1c0064c1874583155c53911fc3420b8826008281c33c34f0b3c28f08 else 0x2e64b452d00b362c78adb2b60a48290ca3d28dca2c2864a0527f09f126d89ce26a89a226689872600976249c92224508f523c48eb237c6c21ac86ad1a5068f1a1066d17d85f217b45e818185e217705d417245c316e85b116a858b10a8426108040e10504030f903d20f1c3940dac422)) else (if page < 10 then 0x381ccb632d4cab32e4c992eecbb72ec4b9f2e98b962cd4ae92b98a502930a3428e8a2828249c7270c9ae26cc9a625f897a24bc91739d48882204cb0327884b21088ec1eb87aa1e5c79a1e3476b1cfc5fe17e85eb178059a3b1852539c0e6b3998ed03814db234ccbb32eb4ba92e80bbc else (if page < 11 then 0x3570d5634d8d2734942e10b80c8a0b7c2de31842080818c140530d3004bcc8b3204c4d3120c42210483612b0258093023908dc23406ec1b206c01a2065c195064818e06cc198023d2f84bdd2f54bd12f03ba8eca39bce6a39e0e6539d0e6e3abcea93810dd13730dc436c4db739d8d32 else 0x45e117245ad0aa429d0a6429500c400d0024004f833ddcf6d3da8f663cd8f343cb4f253c890063e18f7b3cdcf2e3ca0ad63a8c96c25bc96e38fcc29235cc27388c8b63804dff223088522108833824e0037f864b1920d751924d731608c2630905803554c23354cd28349851335e0512)))) else (if page < 18 then (if page < 15 then (if page < 13 then 0x27289c947c0bd647c83b842d11c03e5d049448120c482d20a43a90e848010ce47d90be47bd1ed42910b342c920342c51fa47dd0b047b91ec47a905d461d1d6416d1d440d903540791ba3ffd01240451da40411c8471100f46e51b73eb4fac3ead190314cf623d851774574f1c4659191 else (if page < 14 then 0x3dc0ff34288ffd1168b4e071031f1f90366401c7cb3ad4c472d78ab9396ca7731107c72288e293ec4f0110dd00e3c690131f2477946acafa3cfd0a33f30cfd45410ec0d0502242684393d9508a37651523fec804202002630941c909a0e9706a0fbf3ee0fbd44cc03e2fc11f133b4cdd else 0x3340cd131d4bc62c1c9d637f0d224bbc02700cd19a334cc3a1de8d4811f0ff61f043133ef919c466cfe740ed0843c74f19376c1ea0b2c2ca45a8f171800ff1014046a0bb02fc33f8fcb2fd8bc100fc44a3ec828e00f004c075c85e00e46d832dcce347cc89d353115301c4ffc0110053)) else (if page < 16 then 0x3a64df03870df438e8df33884e2220c88313b3cecb3c38efe4bed2fa37f52f93528d513484d23352cd524bd8c3631012f231052f34bb8b5a2f112ed2a052ec27d4a834bac93a4ba893c27512e94b9d2e64b940253b912e44b892e14b2d2c84b1d2c44b08eeb3b6cde837a4d703480c97 else (if page < 17 then 0x335cc391d3422f0870e1b121c06e003400c123c01318d063318c863118ac62d159c5620b102c30b082c70aec1e4077c221088c18b06201890614d193460c053158bd32dbcabd35f4d873618e4b202ce59396832c16446dd1b7c60b18340230d10345126c4403980e613988ea13a88e98 else 0x251494024f894237acedc3bfcbc737b0e9b11c044b11b044711784724205139423913444d511b1f642ad1ff4a6a3a18e9629fc7f31b80fb63c147fe295826309c40340bdc065201831137e0df93490a6e0a80d4d3a0ce851208e7d387871902387060be90b546fd1dc35b0df137587e6))) else (if page < 21 then (if page < 19 then 0x447514a2f20b603b747de37b5096447914d45611e54799207479d2082c34b0b2c249db1bc0b0a1850b081854b5c1f7061618386101848a872a20a8b1f6ca85418d0653f510614415076378d06241c8fd744ad107484121144f51e841dd2091fdc9dd275c46e27709ea2768613251046d else (if page < 20 then 0x3f48fae3f6c7e942147bc0bfd1214100b031bb06f11bccbea2df10d74489128410520f3f68fdc2b08ac12b1cfdf43550f11b886e62040811204881443b4fdd44111032d747dd30008132b0cb752f9472a449506444710f243cd06640e503a3f4cfd6423508f3a70dea3a6907541d1090 else 0x3e5910146a4bd83a1c06709fc778444cfbc45bcef543b82701c447b42ab8052420cab6425c83401710ad320c0480bf8f941fc827b0a00efc0ad82e90ab870b114512600f47051820041276474e0c642e8240c7cf364cc011f442e407402eb3fb0feb296447d1f207ca402c7c23c3118b)) else (if page < 22 then 0x1be8d1f467c70f10d48db2aa030437d87d7426405b426cf181f304421c209751f1444100e026b0138629295ca920ac080500d438809d07c31f107cd11483c133c8bd900dcdb42fb0bf21ebc28f01cce821c0d1dd0ae46e501d806832411083fdd08029e0b0137dcc7d294d04b09bc2b7 else (if page < 23 then 0x2e8830533d4d800fbc81b42b07023d8c28329bcd7e37ec38001a405e117d06a390c02b1160eee1f58fcd3b48466083445b11744641c58ed13c0c05609b071439dcfcf3f38e7f010881c2f24e7a33cc9de3f842f833a87fb0c2430810c846011a42f233f00401f602a10fc06e84280302 else 0x4bf07b106702690988049115c46211643000c1c27841bcc871c04277115876e265c737067428433807ee11702790c182730ae1004)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then 0x3ad430d41645fe060cff60eb47e4406cfdd15381ab2ab496936150613dd8b430c381a83fcc1c518bcace0704f833acd349365406f1f94a93018483601dc1c706741ea1fcc1d90005104202905701a447301286370b8819c21082653da90953ab000515b40623abceaa07481dd07181dc else (if page < 2 then 0x3e207fa06e8d982a681db41609f32bbcc5f4d250522de50561164b25454430f4d245b231ec1de4d241c41c613494130e9f125c1ae0721349208844d1fc83132bc07e006d87f620f0d8d0c601da3f60d413e9407806b0258124d09402588b124b8f82180406b4d24eb02858d2c065d349 else 0x31807022054c6e48e0d994d2534901a13494d253490a293494d24f2c4d253494d253493d693494d24c6916b13494d24c8331a93494d253494d253494d2534934053494d253494d253494d253494d253494d25349203cc674d253494d253493ce53494d253494d253494d253494d25349)) else (if page < 4 then 0x4d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d25349347c3f84d253494d253494d253494d2435d4d2425738453494d250164d240430ca93494d253490c7c62834293494d253494d24ac14d248a22050b8d210c47f205862a2cb9349 else (if page < 5 then 0x4d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d2461f4d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d25349 else 0x1f513494d253494d253494d253494d253494d253494d253494d253494d253492b2d3494d253494d253494d243ae4d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d25349))) else (if page < 9 then (if page < 7 then 0x4d253494d253494d253494d253494d253494d253494d253494d253494d253494d244584d253494d253494d253494d253494d253494d253494d2406a4d253494d253494d253494d253494d253494d253494d253494d2534942f13494d253494d253494d253494d253494d253494d25349 else (if page < 8 then 0x4d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253490a493494d25349 else 0x4d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d25349)) else (if page < 10 then 0x4d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d25349 else (if page < 11 then 0x4d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d25349 else 0x4d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d25349)))) else (if page < 18 then (if page < 15 then (if page < 13 then 0x4d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d25349 else (if page < 14 then 0x4d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d25349 else 0x4d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d25349)) else (if page < 16 then 0x4d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d25349 else (if page < 17 then 0x4d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d25349 else 0x4d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d25349))) else (if page < 21 then (if page < 19 then 0x4d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d25349 else (if page < 20 then 0x4d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d25349 else 0x4d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d25349)) else (if page < 22 then 0x4d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d25349 else (if page < 23 then 0x4d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d25349 else 0x4d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d253494d25349)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then (0x23c09e02f008003e01a00b003a3c09e02f00f804001f00d005a3c09e02f00f804001f00d003a3c09e02f00f804001f00b003a3c09e02f00f803e01a00b003a3a1198e84463809c01e008003a01a00a00323809c02e00f004001d00d0032e807403600d8d026807401e00e006c02400a8d02680b403a00e006c02400ab603b00d802ed80ec03e01bb601f00d802fb00f806c017d807403600bb601f00e806fb00f8074037f00e806c01719088c6013005801c008003201600446013005801c00800320140045901c806402f5c06e017003d701b807c02f5c03e017003ee01f00b801eb80dc032017ae01900b801f700c805c00f5c03e01900bee01f00c805fe01900b801f500e806402b1004801400400110070030011100480140060020008803801910048014006002000880380113c05e01f007cf017803c00f3c03e00f003cf00f804401f7807c02200f9e011007801fe011007801e7804401e00bf804401e00b9a02d00e8036680b402200d9a01d0088036680b401a00b9a01d006802e6804401a00bb402200d005f402200d005c20110048014006001200600249014806401324032011004d2019008802648064012007a4032009003c9008802400f48044012007c8044012007,0xe4a0de60d820d1e0cba0c560c400c2a0bc60b620b340ad00a6c0a3e0a1009e209b50988095a092d090108eb0887082307f507c70799076b073e071006e206b50687065a062e0601059d053904d504a70479044b041d03f003c203960368033c030e02e002b202840256022801fb01cf016b013d010f00e200b400870059002c0000) else (if page < 2 then (0x6b02d813c097ac0b604d025cf026812c017ac09e04d025db02781340978e057023801f3813c08e007ae04f023801f1c0ce049023e3815c0920479e049023801eb813c092047a084be8212da084467612d9d847e761119d02e807c03c01d80c805401a9d02e80f403e01e00ec06402a9d02e80f403e01e00ec06401a9d02e80f403e01e00ec05401a9b847e6c0b601f00e006e032013005a6c0b603b00f8070037019005a6c0b603b00f8070037013005b901b80cc02fc80d4066015e406a033012cc816407201b00d00660220097603701a80ce5e12997847e5e1199784465c0ae01f00c005e02a013003a5c0ae03700f806002f015009a5c0ae03700c005e02a013003a5c0ae03700f806002f015003a5c0ae03700f806002f013003a5a11f9684765a1119602b00d803c01800b40540249602b00d803c01800b405400c9602b00d803c01800b404800cd603b015802f580bc05600bec05e02b005de02d015802fb01780b405729088f103480c40532805400e006002901300900112805401a00700300148098011c80a404e025dc05e027003e701b80a404fb80a404e007bc052027003ea02d01480963e11d8f84663e111,0xd930d650d370d090cdb0cad0c7e0c500c220bf30bc40b960b680b520b3c0b260b100afa0ae40a800a1c09b80954093e08da0876081207e507b8078b072706fa06e406ce06b806a2063e05da0576051204ae04980482046c040803a40340031202e402b7028a025d0247021901b50151012400f700c9009c006f0042002c00160000) else (0x1f40da04d016f1036813405bf40e206d026fd03681ac09bc40da06b026d8429f610a0d8426f6109ad8425f61096d8423f6108ed8423361088d801c008003081780b80580285801c006102f01700b00500105801c008003081780b80580105801c008003081780b80500105801c008003081780b00500105801c008003081700b00500107f02f813c03ffc0be05b00fdf02d813c03ffc0be05b027ff030817c03f840be057027e102f816c03ffc0c205f02de102f816c09f0207d0308176b80dc03e01740b40540260073e81840ba01dc205d0268077e81840ba04dfa05d02d8077e81740b604dc205d02d8077e81840ba05bc205d02d8137c81840b2019c20590248067081640ae019f206102c815f081640ae049a884cea00d0030014409c04c024004308144092011c20510268047881840a204dc205102780468813c092011c205102781268813c09a011e205102781370814409e04da784be9e11fa784469c06e02f014009e04a023003b3c0de04f023e781bc09e04bd604f025802ed813c09600b,0xc190beb0bbd0b8f0b610b330b1d0b070af10adb0ac50aaf0a990a830a6d0a5709f3098f092b08c7086307ff07d107a307750747071906eb06bd068f0661063205ce05a005720544051604e804ba048c045e0430040203d403a60378036202fe02d002a202740246021801ea01bc018e0160014a0134011e00ba008b005c002e0000))) else (if page < 4 then (0xa9048822410f32091044821efe17dbf85c6fe161bf853efe137bf84befe11fbf8446fc0fe04001fc0f407602f00fafc0fe04001fc0f406e02f00fafc0fe04001fc0ec06e02f00fafa171be8586fa141be84eefa12dbe03f010007d03d01d00b803cbe03f010007d03d01b00b803cbe03f010007d03a01b00b803cbd85bfd81ac0b603bfe07b02d80eff81ec0d605bfa07b02d80eff81f40f603bfe07d03d816ff81f40f606bbc03e010007903b01d00d0058bc03e010007903a01a00b0038f206902c80e7c81d40b2039ee06702b80dff81dc0ae037fe077033815fc81dc0ce057fe07903b80dff81e40ee057fe07903b819fe81e40ea035b88586e2141b884bee212db8847ee2111b803c010007103701b00d0050b803c010007103701b00a0030b803c010007103701a00a0030b803c010007103601a00a0030b703b80fc06f035019809c02efe06f02780bf7819c09e02fde06b02780bff81bc0d604fe206f02780bff81c40de02ffe071037813f881bc0ce04fe206f03580bf881bc0d604ffe07103781aeda15d,0xc480c190bea0bd40bbe0ba80b920b7c0b660b500b3a0ad60a720a0e09f809e209cc09b609a0093c08d80874085e0830080207d407a60778074a071c06b80654062605f805ca059c056e0540051204e404b604880472045c04460430041a040403a0033c02d80274021001e201b401860158012a00fc00ce00a00072004400160000) else (if page < 5 then (0x17c0a004f826812c08e00f6f028013e09a04b023803dbc0be050027c13409600f6f02f814009f04d023803dbc0be050027c12c08e00f6f02f813e09a04b023803d780a004e826812808c00e6e02f014009d04d0250039b80bc050027413408c00e6e827412a08ddd04e826c12b4209f04e826f6c17609f04ded827c13608bbb04f826c117b609d04d822eec13a09b045ed827c13a09bbb04f82741373e09d04d822ee014009904b0250110018d8050026412c0940440063601700a004c8258128018d805c026412c0940440063601700a004c8258110018d805c02801320940440062e413209704acc825c12a089d605b027812e092043005b5c16e09f04beb827c12e087b704f825c10fae09904b821f5c13e09904bdb827c1320979f04c825c10f6a09d04c8256c01400910470230110010d0050024411c08c0440043401600910470230110010d0058028012208e0460043401600a00488238110010d0058028012208c0440042c412208d044e782bc13e08fcf057824411f9e09f048823f3415a09d046e682b412208dcd04e824411b5a09d04882373415a08d045e6827411a08bad04e82341179a091046822eb412208d045ce824411a08bca055026811c08c045802a84132091044e482a4132089c90548244113920990488226a4132091044e48244112087,0xf410eeb0e950e3f0de90d930d3d0ce70c910c3b0c0c0bdd0bae0b7f0b500b210af20ac30a940a650a3609e0098a093408de08880832080307d4077e074f072006f106c2069306640635060605b0055a050404ae0458040203d303a403750346031702e802b9028a025b022c01fd01ce019f0170011a00eb00bc008d005e002f0000) else (0x3b81bc0d0067832818c08eee06f034019e0ca047013bbc19e08f027f7837c19e04fdf067831c09fbe0cf065813f7c1a20cf027e8833c19604fec06e034019a0ca0460133ac19e0cd065ed833c19a0cbe806c03401920c604401239c18e087023eb831c10e047e706b831c08f9e0c7043811f9c19e0c7043e4831c10e047cf064831c10fae0cf064831ff817e0ba05b02b813c03ebe05e02ec1640aa04d00ebe817c0bc05d82c815403afa05f02f01760b204d00ebe817c0bc05d82a813403afa05e02ec1640aa04d00ebec1760b3055df02e016e0b2053025806dec0be05c02dc1640a601b7b02f81700b7059025806dec0b805b82c814c09601b7b02f816e0b2053025806d7e0b7053825fd01780b805a82c8148034f405e02e016a0b204a00d2ec16e0b5059f702c015e0aa053023805ddc0be05802bc15408e0177702f81600af053023805ddc0be05782a814c08e0177883b41620adec05e02c015a0aa05200b3b01780b005682a811802cec05e02c015a0a404600b3a81740ae05602ac14402aea05d02b81560a204500abac1760af055dd82bc15608beb05682ac117d60bb05682aeec15a0ab045f582bc15a0abaf05682ac117760af05682afa01600a90530290110028e805c02c01520a604400a3a01700b00548290110028e605b02a014e0a2043009b9c16e0af053db82bc14e087e705782a414f5e0a9053821edc15e0a9053da82b41520a5,0x10520ffc0fa60f770f480f190eea0ebb0e8c0e360e070dd80d820d530d240cf50cc60c970c680c390c0a0bb40b5e0b080ab20a5c0a0609d70981092b08d5087f082907fa07a4074e071f06c90673061d05c70598054204ec0496044003ea03bb038c035d032e02ff02d002a10272021c01c60170011a00eb00bc008d005e002f0000)))) else (if page < 9 then (if page < 7 then (0x8003fc1ec0ee06f02f80fd0007e83e81e80dc05e01f2000fd07d03b01b80bc03e4001fa0f4076037017807cff07d836c177fa0fb06d82eff41f60eb05dfe83ec1d60dbff07e83ec177fe0fd07d836ffc1fa0fb075c001f20f607a03a01b00788003e41ec0f406c02e00f10007c83d81d00d805c01e3fc1ee0e705bfc83dc1ce0b7ff07c83dc16ffe0f907b839ff41f20f505ac001e20ee07603a01a0070f107703b01d00d005801c2000f107703a01a00b00387f03c01de0ea07302b80ddfe0ef06782bfbc1d60cf057f883bc19e0affc07803b41d40e406601b3f01da0ea072033015806cfd076833415bfa0ed07582b7e01d20e60720320150068f90748324153e20e906482a7e41e20e9064f4839c1920a9f1074839c193f20f1074839e000e106f03701a00a00304001c20de06c03401400608003841b80d806802800c10107083741b3fc0e006f83681ac09e02f7f837c19e09fdf06d833c13fc20df067827ffc1c20df067f0837c1ae0cfe106f836c19ff80e006e83681a80cc02e7e837419a09dfd070837413bc20dd0668277f41ba0db04eee836c19a09dfd06e836c19bc00d906b035019009802c7c8364192099e106c8324133f20e106c8327e41b20d704cec835c192099f007003441980c80480143c41a20cf048f0834419e0c9,0xf000ea90e520dfb0da40d750d460d170ce80cb90c8a0c5b0c040bad0b560b270af80ac90a9a0a6b0a1409be0967091108e208b30884082e07d807a9077a072406f506c6069706680639060a05b3055c050504d5047f0450042103f203c303940365030f02e002b102820253022401f5019f01700141011200e300b4005e002f0000) else (if page < 8 then (0x3e012609003c00424c12007300878024c12007000872824c120010930480194021c009304801800212609002a8042d812609001b0042b81260900170042a012609001400427012609000e00426012609000c0043f81e007e03800178e0c6e3811a02081ff03ffe81f7ec0f7f2079f703bfa81d7c40e3de06fed036f581afa40d3c2061df02fee81776c0b7b2059d702be68137240937e03fbd01edd80eee40736e037b1018d780beb405b5602ba7013d1808e840433e01f9d00ecd806e640332e0179500ac9804e440231e00f8d006c5802e240130e0078003fc1f40f607703780fd0007f83e81ec0ee05f01fa000ff07d03d81bc0be03f4001fe0fa077037817c07e,0x81207d607a7076b073c070d06d106a20666062a05ee05b20576053a0524050e04f804e304ce04b904a4048f047a04650450043b0426041103fc03e703d203bd03a80393037e03690354033f032a0315030002eb02d602c102ac02970282026d02580243022e0219020401ef01da01c501b0019b01860171015c010500ae00570000) else (0x2e812606501d7e02d812607c01b7c02d812607801b7802d812607001b5b024c0aa036ba05a024c074034b605a024c06c034fc057024c0f802ef8057024c0f002eae04981cc05de00ae04981c005d5c09303280bab81260550175d02b812603a0175b02b81260360175a02b812603401756024c0e602ce5056024c0595809303280b38015809303000b2b01260550165d02b012603a0165b02b01260360165702b012602e0167e02a012607c0147c02a012607801454024c0ca028b6054024c06c028b4054024c068028ae054024c05c028ac054024c058028fc04e024c0f801cf004e024c0e001c9c04981940397409c04980e80396c09c04980d80395c09c04980b80395009c04980a0039f809804981f0031f009804981e0031300930398063c013009303800639413009300c4c024c0ca018e004c024c0c00189804981540317409804980e80316c09804980d80315c09804980b80315809804980b00315009804980a0031380980498070031fc0f304801f8021f80f304801f0021f00f304801e0021fc0f004801f80e0010f307802400e0010f307002400c0010f305d0240074010f3057024005c010f30560240058010f304f024003c010f304c0240030010fc04982400f8010,0xe4a0e1b0ddf0da30d670d380cfc0cc00c840c480c190bdd0bae0b7f0b430b070acb0a9c0a6d0a3e0a0209d30997095b091f08e308a70878083c080007c40788074c071006e106a50669062d05f105b50579054a050e04df04b004740445040903cd03910355031902dd02a10265022901e001a40168012c00f000b40078003c0000))) else (if page < 10 then (0x1e00d50380197f81e00ce03f01c009de00ce03981c009de00ce038019409de00d506701c009de00ce038015409dfc0f305d01f8075f80f305d01f0075f00f305d01e0075fc0f005d01f80e003af307802e80e003af307002e80c003afe07802d80fc07001b7f03c016807e03800d3cc1c00b403000d3f81e60ae03f00bbf01e60ae03e00bbf81e00ae03f01c005de60f005701c005de60e0057018005de60ba05700e805dfc0f305601f8059f80f305601f0059fc0f005601f80e002cf307802b00e002cf307002b00c002cf305a02b006802cf305702b005c02cfe07982a00fc028fe07802a00fc0700147f03c014607e0387f03c00fc070011f283800c0023ce051819409d9c0a302a813b9415802c011d702b005c02c011d702a014602e0147f03cc13c07e00f7e03cc13c07c00f7f03c013c07e038007bcc1e009e038007bcc1c009e030007bcc17409e01d007bcc15809e016007bf81e609803f0063f01e609803e0063cc1e00980380063cc1c00980300063cc13c09800f0063f01f009303e01e3f81e007e038004ff01e009303e01c3e01e009303c01c3c01260730387c0394126078f004981c00cbe00e004981c00c1e00930380157f017409303e00ebe017409303c00eae812607301d7802e812607001d7282e812603a,0xed90eaa0e610e250de90dad0d710d350cf90cbd0c740c380bfc0bb30b6a0b2e0af20ab60a6d0a3109f509b9097d094108f808bc08800844080807cc07830747070b06dc06ad067e064f061305d7059b055f051604da049e0462042603ea03ae0372033602fa02be02820246020a01db01ac017d0141011200d6009a006b002f0000) else (if page < 11 then (0x39815ed815f98156d8156b81576813401b7409a00dda05d026d102680366812c01bb409a04bb2049004c90238026c812408f9400b940ab3400b9409b5409b9409354093340935808e7011ec0272c05600bac03600b9600d005d600d005ec01a00b8e027003c700b801e700b801ee00f003c7004801e7004801ee009003f802400f1801ec00fc00bc58e07c08ddfb10d63ac0d3b978c97fc0fc07981f80f9f80f807981f00f1fc0fc07801f80f8070fe07c03c00fc0780387f03cc1e007e0387f03c00fc0730387e03cc1e007c0387c03cc1e00780387e03940f8073f807281e00e7fc0f003f01c00cbfc0f307001f80c1f80f307001f00c1f00f307001e00c1fc0f007001f80e0060f307803800e0060fe07803540fc070fe07801f80e0055,0x8f608e208ce08ba08a6089208710850082f080e07ed07cc07ab078a076907550741072d0719070506f106dd06c906b606a3069106700650062f060f05f005cf05ae058e056f054e052e050f04f104de04cd04bd04a5048d0475045d0445040903cd0384033b02ff02c30287024b021c01ed01b10175013900fd00b40078003c0000) else (0x1ca0c9d5064e68326cc147560a3a7051d2828ecc1273609397049ca824eac13608bab047822eac11a08b9b046822e3c11a08bc704b821e9c12e087c7047821e9c11208797044821e8c1274608b93045d1821e4c10f16087e6033ea073d604b015fb03580af781ac057ec0de06bee067023e9033809f4819c08fbc0d2067ca025da065d2065e6023d6023ce023ca023e6065d6065ce065f605b00ddb025806fd817c0b7740b601bf605d02df702b805fb815c08f7c0ae047b205700bf702c815ec815c08f7c0b2057ba055b2055b6013e605bae013,0x6a1068c06770662064d06380623060e05f905e405cf05ba0598057605540532051004ee04cc04aa048804660451043c0427041203fd03e803d403c0039f037e035d033c031b02fa02d902b802a40290027c026802540240022c0218020401f001cf01ae018d016c014b012a010900e800c700a6008500640050003c002800140000))))) else (if page < 18 then (if page < 15 then (if page < 13 then (0x5f807282f016008b0167282f01600ad04580b34e19cc1cb7c07e02000fa07a038816c09a03ce80717075039b3c17c0b0056028c05c02c00857e051ff03e01ee0f2073035bb01600ad0550290119f40be05d82c815409af3059fd83cfdc1e7ea0f3fb07582afb41d60abfb07683afa41ce0a7f7074839f9414bea0e5ed072f903a81cc0e405179828fac147e60ebe7051f9839fac1cfca0a3f3072f583979c1cbf60db04dfd836c197f60df06dee836c137f60dd06def835c12fb20d704bea8257741abe40da06b0350125e6093db049f9836f5c127e60d7db06bea824f6c1abae0d5ed06682377419a08dd10668237b41a20cdea06d033019608a025748324113b20c9044f48364193b20c9063f3035819c0c8063821b9419baa0cd,0x8db088f0846082107b0077e071b070306ba06710628061305fe05e905d405b20590056e054c052a0515050004eb04af049a04850470045b04460431041c040703f203dd03bb0399037703550333031102ef02da02c502890274025f024a02350220020b01f601e101cc01aa01880166014400fb00d900b700950073002a00150000) else (if page < 14 then (0xf206f035017c0b7050027c12408e045f9037c1a80cf04f824bc81e20ef072033c145fe0f206f835019e09288014009e04d01800b404001f008ff839c17c0b805b824c06d9c093003cb815c06702380f806002f0076c5049817c09e01fb8050024c12008800c0042f81700b7053024f3c17c0a0049807b62824c0e7c40a2049bf03f810007f037015c09e03e01bdc010007103701940615c09303f81c40dfb1015c09301771c09e0499e049807afa0f805402000f207403401240700300148093f81bc0cf00078839019e0be05802bc12608efe04981fa000e1068033c1920b00500244118010f1077839019e093e605702a014e0a20436ee362824f3c17c0a004f824c03da20cf050027c12604f00f71c1ce0cffc07202f016a0a404980d39c19e0be05802bc10ffe0f2077839019e0a2df067823e000ff079833c17c04f8003fc1fa0eb06f033c17de00ed07503901980acde04f007fb02f81700b7059025bc81de0e406782bc1459e0cd058028013a0910470043ac19a0bc05802b411808b8003841bc0d80680282000e106f036c1a00cd0500183fc1e60ee06f02fbc81d40e606d0358144092b002000c205e02c01400416004001840bc05c0280082aa002800c004ce057023c4012004f018008002200c0044400a0030010004401c00cf007281c23009802c00e004001f00c804400fca0cf057824811fca0cf049024411fca0cf04f824811f0007c83941b00b89702b80e406e03200f807603701800bc0440120070012fc0fe04001fc0f407602780fb6203978e067027f1c0ae04f,0x11f01173112a10e1109810270fd10faf0f4b0f0c0eb60e7a0e3e0e190df80d870d3d0d010ccf0cac0c8a0bf20bd10b600b3e0ac00a840a3b0a1609cd0977095408fe08b5086c084a080007a90760073f06f606ad064a05f405aa0546050a04b4045d040603d403b3034f02f802d60265022901ed01b1017400c2005e004600230000) else (0x3581a6c19c04ed3a0ce02769a06601332402e8075880168034bf00ac01671637683900c9b10d360d402a672324d54043001800955011400a00271819dc602769a0260122000f2070837c19e0a0027807b6283f81e407e03201680ada680a204f008c001f20f207203841bc0dd0678280125e40d606a033c17c0bb050027c11c01e9701b807c030017809801d9e0af051024811fe20e406a034419fc80e106a034419fc80d4068833c1230007203841ae0d406782801330007203841bc0dc06a033c141b60cf065832010d4409f04e826c10d0007203841bc0dc06a033c140060c805402601120860046602b013808d0450033301580900468228019c80d406603228812408a0435c02801320930440062000f207203841ba0d40678320140099049554027807c01e004b0038010006102f017009e020008fe02000fa074030814009a03c01800b40400110074f02000c205e02b814007c02000f806401d0207be0cf065031809fa20cf047df810007f039817807de60be05e02ec13403aaa814e03701780ae050027807c0360170070012c008003e81840bc04f0100074023bc0be050027c12c08eac04e01b00b803c01800b405402000e806801955022009002800c005a029010004401c004aa804f008803c0091802b80e006a02000e80640113403a00f0070035011d5408802400a00300100074032011007001362027012601cf004981c009dbb812606102f813f9f03a81cd550047bb8d8a05a02b4001fe0fa077037817d55025c06e02780f807603001780b4009e40e106f835019e092aa812e05701b807c03001780b405200e00255402780bc01e004,0x12ca12981273124e1229120411df11ad117b1163113110ff10e910d310ae104a0ff10fbf0f410ec40e6d0e310df50db90d7d0d190cb50c790c3d0bcc0b830b3a0af10ac20a930a4a09bf0980090f086b07e107950773072906e0064605d5058c04f50468042903c5037b02ee02bc028d024e0229021101df0195011500cc003f0000))) else (if page < 16 then (0xe860f003870307503981c806a0330193a11c5c1d40e6035019ba11c0c1d40e403501939f03a80d5d08e060e607201980c9d00e2e0e603373e073019ae916a4144022ba05a7051008bb483f81f007e03c76907e03e00f8078ed60fe03f76b07e01f3b51d0fb41d07a01c0c1c8064e7c717d8a0da06b01680adbb8d8a0d602b6b106d03500b4054ddc6b106a01537703681ac05a02b6ec06b015b761b1739833019004c02469c3398320091a70cbfa68190048d34673c94623c900b601b64a31082e8075920c43888bf20ae0176222fde2205a02b806802ec400ae0176202fcdfa2e882a00517e8ba77e0150028bf45d105600b2fc1746e816a6d41606d315febf022810c00a00300126b83e80f535895f2b890f2b090bba0d374c192e94323c885f77d0b4fb483f81f807e03e76b07c01e3811bb41c0060dde0e00306ec06d016b5883581a805602a6c406a03380a804e,0xa800a5b0a0209b6096a094508f908c708a20870083e07ff07c0079b0776075e0746071406fc06bd068b064c061a05db05b6059e055f052d051504f004d804c0049b04690451041f040703c803a3038b03590341031c02ea02d202ba02a2028a023e0219020101e901d101ba01a3018c0175015e011f00fa00c800a3007e003f0000) else (if page < 17 then (0xde051027e9c3398130091dc0de05f02c015e0a004f823805c01eb604b00f8070032013c09804b01e00c005a00c005ed833c15409f046022c015d08e2e0a3035019b901a80cc06402d01580a80220097203501980c80540260120044004e406a03301900440120050018009c80b405602a008802400a00300123607202d01580a80128d808802400a0030012fe0da03d01780b805b025006afa0da03d01780b805b025006ae20da03d01780b805b025006ac20da03d01780b805b025006a220da03d01780b805b025006a3e0da03d01780b805b025006ac20d603b01780b0057023005a3e0d603b01780b0057023005ae20cc03601700a004d0250032c20cc03601700a004d02500329e0cc03601700a004d0250032fe0cc03601700a004d0250032220cc03601700a004d0250032c20c803401600a00490230022320c803401600a004902300222208a02500a803400e006002e3e08a02500a803400e006002ec2086023009802c00e004001e52086023009802c00e004001e5e086023009802c00e004001e22086023009802c00e004001e24102c1a005088c4090680142050f7c1940c6025011a040f7c19404af7873e0be05e00f8079cf0dd4170038dd06960b001848622383781b805e02e48622483700b921088e0dc02e4ae24283b00d9920bec1400209ac4ad07701ba5783b80dd69023801d6a013809800e0062d415fc13801cb4c09c00e5a82bf8260031698130018b00092045021802400a0030012c015541240900090042bf024812001200857e2aa82480255f8aaa09000876a39f83c81e007203874107903c00e4070ed00f207801c80e1da8e820f203974307901cbb51d041e0070,0x1340131f12ed127011cb1175113610c710580fe90f7a0f300ee60e820e1e0dba0d560cf20c8e0c2a0bc60b620afe0a9a0a3609d2096e090a08a6084207de077a071606b20680064e060205d005850554052304d704a504730441041003de03b903950356032402ff02cd02a8024201f601b701850153010700c80089005700320000) else (0x3c80e4053880bc053880b4053c40620298103c8186040fa0798103f81f7e80f40770207d030c081f40e3880bc0230807402384042011840320118403e011e2031008c0017c0bc05c02c01410105cdc8286f41737e0b9b9058e1010807eb00d805c028013409403c01800b405400cb001f40c205c02d814009e020ee05d82bc15a08e0177883b81d80e106782c00e1d041e00d503878833c17c0af055029805de007103601840bc05c028013c05e0208f02780bc05b02780bc04001f00ee78288124091047ff83e81e20de06782f80fd6004001840b805b028013c041dc0be05782b411c08b0174400a0029010004401c00cc900bf05781780b8022010007401c00caa806e02f014005e02000f804401c00c0025d008f02780bc022010006802c00eba01c7051024810c0670090012c007103081780b80500104b807602f016809801dc0c1e40ea07303900c9d08e060ea07303900c9ac41e6054c400ee06782f81600aa051024805ddac22210007903c41c80d406782c0144070028013409401d0066ec02d015a000f107583901a80cf06682c00e10007883b81d80e406a033c160070ba055504f00780250007e83c81e20e406a033c1600a203874038b81a80cd74013c02200f69a2aa071c09e004c900fe07e83701b60cf06501f80b403a011007a3c05e01f008003e01600774038b828f771b141b40d68003f41f40e506e5e80fc07c03d81c80d405ae8470307201a80cc0648003f41e40e407083781a00a0049018376017c09e01f,0x114e112d110d10ed10cc10aa108810661045102310010fe10fc10fa00f800f600f3f0ef50edf0eca0eb50ea00e8b0e6a0de00d7c0d330cdd0cab0c550bd80b670b2b0ad50a710a1b09c4094408b7084407de0787073d06f106a50680060d053f051a04a9043803f9037b0349031702d8023e01e701c20190015300fc00b000320000)))) else (if page < 21 then (if page < 19 then (0x5f82c6fc17bfc07e03bfe03f01bc081fc0f3fc07e01f8103f8186020a18082c6020bd8082fe020f1070c041f20e18083e41e30107e8386020fd078df01f808003e81e80f206c01afd01e80d7c80e406be80d405be80d403be80ec06bc80d4033c80dc06bc80dc033e4072037fc06e01ff203900cc201d00cc201f00ce10108067f01b80bff01d80bff80fc05ff80bc03fc406202fbd0568276f417609da104e82468413e09dbf05d82befc17609fe106f03601a00b103070828413bc20a104ff08284123fe0bf05bff82fc15f0107f83e6020ff07eff82fc1770107f8387fc17e09f8083fc1e34004000f80780380180083e80f405b880bc05b880b4023e80ec05b7007802000fa071037014005bc406202de4052019e406e029c4052011,0x8ef08da08c508a4088308610840081e080807f207dc07c607a30780075d073a071706b30692067106510631061105f105d105b105900570054f052f050f04ee04ce04ae048d046d044c042a040803e603c403a203800337031502f302d102af028d026a02470225020201e001bd016601450125010500e500810060004000200000) else (if page < 20 then (0xad04e824c123a00ad04e824411ddc0cf05f02bc154091bf01fc0ec06e030817803ffe0e407083701a80cf05070833c13e09a04b023803d0005e01f00f0070030010007c03400eb905b82d6e416e099d505180d3d0168077d01d8077e80f403b0203d8101cdc82dc153f20b905afc82e416ff20b904cc041fa0f9b10548246c415a091f4063c80c604063e20b1048f882c4153e20b1056c201f00ee101080771010f2021f404302021b105782b6c415e091bf05b82bfc41620affc076037fc07601f8101ffe021fc063f80e7f01ef4033c17c0bd05180b805001efd05e82d6f416a09dbd058de82d415b7a0bb056fe82f413b4209d04cd0827c13342099048d0827c123620a1bd050c081fc0e302071030c081e40e37e0b704fdf82bc13f7e0a1,0x90008d10895084c07f5079f074906cc06aa0688066606460626060505f005db05b90597057505530530050e04ec04d904c604b1048f046d044b042b040a03f703e403d103bc039a037803560334031402f402df02cc02b902a602930230020e01ec01d701b501930171014f012d010b00e900d400bf009d007b0059003700150000) else (0x1780b005682a814808c8003f41f40f407882b6000ff07d03d81e20e1067df01f80e503981840b803c80039419e0b00385f808003f81e40ac051028012004f018008803a00488013c09a02f010004401900079038419e093048813c03d0007c83c41dc0e406a033c1920b0cf051027c12408fe3833c1930007e83d01d80db05e01f2000f1075835019e0b0056da60b004782380e005c0280138061028013c09a03e01e007c03a00e0065d0079036c1a80cf05f028011c08b011007bc81a80cf05f028013e09a049023803d7007801e40e206e03381400615f812604f017803c0090007203841ae0d40678324141d042e010007903c01d60de06782f80e406e03401400610007903c41c80d406783241600a905169c2d383940455f81200100026d03581a80a3d502b0136c00248114086027804802200f00247813c05e017808003e01a00778833c1400910470233c00e206c03081700b605002780bc041840bc05c028013c05e02a013008002200c88014009e02f0100044019fa0fa07a03b01b807cf004001c40dc06c02e014009a04a01800323c07f02d813c03e01d008803bf81c40a004f02680f006002d01500338b03901a80a103201800a802200f4001fc0f2050013c06002d00e8046000fd07c83b01b80b5c9011e07e836c12405e02b80f804402000f807402400e00262006d833c1440a004d00b804401ed806482a414009904a0062aa04b823c06e02f00c005e02000f80380097003f81c40dc05002680c005be20de06782bc14009f04700b803d2e03f81b806002f015003a3c07f027807c03401100769c08003c41dc0e406a034019807002600a3781760a004f826812c01ebf03f80fe07a03b01b80bd9201740b601fef033c15e0a004f826803d1002800a4040019008803a2005002780a403e0110044400a002d00e804401d0007083781b80cf048c001c20de06c033c123e40ee07202f815e0a9051024811c02eb803c010007f03881b009e011cf057828013e09300f6782e413e09300f58824ebc12609100f7f83e81ec0ee06f01fa020ff06e83681a80cc,0x17cd1784173a16e3168c164f15a8155114ed147c1440141d13c6136f128711fa117d111910cd10690fb50f370f050ed30ea40e820e0f0dab0d620ce50c5c0c050bbc0b320ace0a5209df096e0924086307f0079a070d06a9063905e2058b04fe04a80451041f03c90372031b02d10287023d01c0015c011300d700c20093004a0000))) else (if page < 22 then (0x58010006102f01700a001dd620d402d01580a9de0d1067dd0072836c1a80cf05f028011c089011007b901a80cf058028814009204882300218881e40e406782f81500a2047022c05c02c0147030b803f81e00e404001c40d8064028013c0611e04f017807602000f807401dc0c1e40f007201c00c9e007103601840b805002780bc04001f8003c81e20e406a033c1920ad0515f8072035019e0c9051028012402c01100400090007903c41d00e406a033c1600a2d605b026012e0920437282f814009300f72035019e0c90568288140092048804324035c19e0a205000e804401ec445d107702ec11c02e0164041e40d4067828813e09a049007b901c20d4067832415a0a20500248122010aa8110038814009e02000880300091004801c40a00200088038019600124090027807c02400f0027f02000fe07a03701780b805b02500f8035dc0be05d82c015e08e04580bafc0fe04001fc0f405e02780bfb01980ba05182700f803a0160032c007f03881840b805b0280082bf0440114086038814008e02000f804401800480033c12606002780e803c010b8044010007f03b81c80e206a028013c09a022010004802200ccf05d824c12201eff067824c12201eff067828012601e8003f81e40d403f81c80c804f0168074023fc0f3068033c1920a205002480fc02c00871707f03a81cc071037813ef80fc03e81e80e206c02e00f2aa04400a004f018008002200c0024001c20dc067827c0e0060e0617e07f03a81cc0e404001e40c805b02780fafc0fe04001fc0f206702f00fa000e106b034019e0c9051027c134092043007a700d605c028013409402d010007403400ce847172aa05f829c0fe07982000fe05e02d814009e04a0178012000f1076034019e0af038648079826807402c011007bf41e60ec06e7f01fc0f407103701b00bc05c028013409400cb001fc0c204f026808003b7e0afc0e5057822c0e20310025f808003f81e40b1057828809e02200e8013b597e02000f4076036c0e206d026c001e20e506782be000f207383901c20db06a033c18c0af051024bf81e40f007203841bc0d006783301460a0cf057828c14202ec4010107a02c8128034e060f2072028c0c9d042fc17007f03f01e40f004001fc0e406702f014009b0007f83b81d40de06d82bc14c0a2047022805dfe0eb05d82c815e09a9e02f017007602000f807401c00c8003881b80d605c027813406000c,0x1b931b3c1afd1adb1a4e19d11937189d183917ed177016ff166515f415ab156f14f2148c143313c2133812c5126111fb1171110e10aa103a0fd60f3c0ed80e0c0dd00d940d580ccd0c430bea0b860b130abc0a2209be0926089c07ce0777071e06ef06580601059b050e049b045e03c6033c030002b4027501c1012900e000700000) else (if page < 23 then (0x3fc1fa0f005e024c0e003a8f01780b603b010007c01dd00e2e07f037813f801b40d4066028013a0930460172fc0fe05d02b8126090040016c09e010e406b033c0b4056026808a020e4070835019e0cc051c041e40e406b033c144056026808804201eda05d02781360920455840d805c02781340600200088033c81c80cf05f02c015e0ad051024805d7c07e02000fa0730360173b51c0c1e40e40325d008003901c20d4067832417c0a004e824411c02200f0042bf04001e40e9070834019e0c905800840095f81e20e1068033c1920a20490040009fc0e206c02d015809e04d011007c0230007903901c20db06a033c13b0007903c41c80de06d835019e0cc058028811c06cafc12e08f02480dc030017808003e00e00500240099e08003881b00bc056027813405e022010007c023d041f80f204981f33c10007103601780ac050027813409402f011008003fc80d4067832415e0a204e82481230007e83e41d00d805a81e3f81c40c204f02680bc040011bf011e088040014409d04901780a004f02680c0058022010007c02401100571030813c09a02f010007c0237e0b4c0cf04e824c0e206102e013c09a02000f80473c0e206102e013c09a02d0100046e803fc1e40d606a033c14409d011007ba083e0146078e820fe05181fae9028814209d0110078020004c4011008003c41a00cf06481400400110070032e803c81b60d406782f81440a004e824804401ee7e0fe07903c00fc0708003fc1c80d606a033c1920a204e8248123c80d406783241600a204e8248123d041e00a303857e08f02480bc03e01d80dc04001f0070012700ac04d0115f81fc08003f81b80bc05b01dc001ca0cf04881c3a11c5c1d40e603881bc09f7003f81c409e04d016c001c80e106b835019e0c9048f4238183900e206c03201780a004f025011806002000f805801dd08e060e403881bc0c804fb001c40c205b02781340417107f02000fe06e02f016c04001f0075841fc08003f81b80bc05b010007c01da00cf058027c1220880085c41fc08003f81b80b604f00f80477785801c008002d813c09a020008d840fe07102781340400110074001fe0f3067827c09f5f82c209e04901b80bc030017808003e00e0025800e206102e014009e02000fe781c40d806102e013c09a030010007c019e20e1068033c1920a2049024409e0109c02b013404401d8003fc1ec0f2072037819e0be0514f01e80c205c02d814009e04a010007c03400e,0x1c0a1bb41b5d1b1e1aae1a3019da198318f818af183e17c1176a172b166a15dd155d14e1147d13d81331128d124e119d112d10d610740f7f0f1d0e760e060d860d540d220cbc0c220b880b3c0ab10a410a0f0982095308ef08b20859080f07ab06dd0684062d05af053104db046a03f70393034902af024b01c10144010800970000) else (0x71731104001e60ea07303901c20da06b03501a00cf06603241440a004e82480b805b027813404402000f0046000e106b034019e0c9051027c13a092045807a200fe04001fc0f405e028013c05e020008803800ff808003e81e80d805c028013409402000880380190007f03f01e60f107203841ac0d4067828010007f03801780b805b02680880400110070033a098882000fe07983841a00cf064828813a07002e016c09402200f004401e004ba410007f83cc1c80e106a033c14409d02e016c09a02200f00477699282000f307203801ac0d406782740b604d01100800239281f40b2051027412407103701840b805b027813404402000f8047d01780b805b02500f804001f00d003b8b85841fc0f307802000e005b027808003e00ec9416107d02c814409d049016c09e04d011008003e0110064001fa0f30760276000f307002740ba05b026ff03cc1c009d03881b80d805b028013c09a030016008003d7481e60e005102780e205b027813404402000f0044019da4ba416107f03f01e60dc051027411808003601780b805b027813405802201000780236107e03cc13a09b03f81780b805b025007afc0fe07e03cc15c0ac04001fc0bc05b02780b3b485841fc0fc079837013a08c03f01780b805b02500b003d2e08801fc0a004f017808002200e003ff03cc1c00ae04001f80b805b028013c0400110067f03cc1c005f02d813fc81c80d6067815809a02201071708083c81ba0d404982340b604f026808003e011fe04001fc0e205b028013c04001f00880338b83f81e40f0070024c10007002e016c0a004f010007c01dfc0fc04e824c0e205e02e016c09e04d0080033f80fe07d03881b80bc05c02d814009a04a0067e838413a093,0x13cb126e11d61131108d0f660e640d960cd50bfa0b7e0ae40a2309e6098f08d1081d0701067605de051d049f03fb03b2034f02a8021e015d00c6002f0000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1502 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<4860 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank) i else 0x80000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100080452045192000000000520040000000000001800a0000000000540020000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<4861 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<4861 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<4861 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<4861 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<4861 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<4861 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<4861 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<4861 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<4861 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<4861 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<4861 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<4861 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<4861 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<4861 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<4861 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<4861 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<4861 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<4861 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<4861 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<4861 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<4861 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<4861 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<4861 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 30, refAt (1472+i.val)<4861 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1502) : refAt i<4861 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_12 : i<768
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
      · by_cases he9_10 : i<640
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
  · by_cases he12_18 : i<1152
    · by_cases he12_15 : i<960
      · by_cases he12_13 : i<832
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
    · by_cases he18_21 : i<1344
      · by_cases he18_19 : i<1216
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<4861, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1502) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<4861, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1502
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1cf83fd8073e032201cf80e7807a2061709710185c25ac061703e10185c18a4061703c30185c24540617091d0185c12b4061705050185c145c06170a6d0185c0cac061701450185c22f4061702790185c0e740617025b0185c2184061701cd027540abe149e02af81de80abe0e7e02af853580abe0ece02af808a80abe171a02af832480abe0fa202af82ae80abe0ee602af832680abe0cee02af83f080abe16ea02af82ad80abe0f0602af829380abe0f9202af829280abe0f8602af859680abe175a02af81e480abe125202af83a980abe177602af818d80abe061602af81e280abe0ae602af82b880abe026e02af84fb80abe0e9a02af819880abe0f1a02af83f280abe05f202af830480abe070e02af840080abe06b202af81aa80abe055e03488185c2cb406170b8d0185c293c061707d10185c156c061707830185c149c061707c90185c149406170b750185c2eb40617031b0185c0ef40617073f0185c29ac061707670185c1f0c0617055d0185c1dcc06170bbb0185c00b4061701510185c1d4c061701150185c19240617064d0185c19dc061707e10185c0cf4061703d30185c23840617030b0290c2adc0a4304d70290c15d40a43001f0290c005c0a4303690290c23b40a43052103dfc2c6c033d04d780168135e022a04d781c98135e01ee04d781de8135e15aa04d784278135e02f604d783c680e1e13160b888185c2384061703d30185c2cb40617031b0185c29ac061707670185c00b4061701510185c24a4061701150185c19a4061706670185c03dc061703df0185c0c94061706b90185c1aa4061703870185c246c061709210185c0c2c09af03d1026bc1efc09af0575026bc217409af08ed026bc067c09af0b53026bc069409af0b7d026b4217609be085d83f482176130e0b5683dfc0e4c0f7f03bd03dfc2b540f7f008103dfc213c0f7f0b7d03dfc05ec09e1033d818d80cf6077a033d839f80cf614d6033d83b380cf60f86033d85dd80cf6005a033d80a880cf60ea6033d808a80cf60cd6033d831480cf60cd2033d81e180cf614a2033d807b80cf60b0a033d82af80cf6177a033d819e81efe0aea07bf800f81efe002e07bf81b481efe0a4207bf84ba81efe039207bf847981efe175207bf81ce81efe00ca07bf82d081efe0fda07bf83d181efe101e07bf83b581efe0d3a07bf842e81efe0f7e085f82678217e09d6085f849b8217e053602cc842ec2b3410bb01ed05db41efe0cd607bf833481efe0f7e085d849b8217610ba085f826b8217e053602cc842ec272410bb05cb042ec192410bb0629042ec1d5c10bb034d042ec0a5c10bb08bb042ec0d5410bb02b7042ec26dc10bb033f042ec0e9c051907bf832681efe069207bf8552813220b43066b02d0c19a40b4307c302d0c1ee40b4307a902d0c1eac0b4307b302d0c24dc0b4307bf02d0c0b340b4303a902d0c0a540b4307bb02d0c065c0b4308eb02d0c02cc0b4301f1056641486002e0521800f814860cd605218326814860c9205218314814860cd2052181e18148614a2052182c2814860ab6052182ae814860abe052183f38148609aa052183f181486126e05218454814860a5605218445814860ee2052183e2814860ede052183de814860f66052183d4814860fda052183d181486101e052183b5814860b420521829082176039a085d82798217604be085d814d80b320a4301510290c03dc0a4303c30290c217c0a4105a18335816860cd205a181ce8168600ca05a1827981686053602cc8290c005c0a43001f0290c00b40a4301510290c04540a4300f70290c0f0c0a4305850290c2ea40a43085d0290c26ac16950369801680da602a20369808a80da60c920369832680da60cee036983f080da60cd60369831480da60cd2036981e180da614a20369807b80da60b0a036982ad80da60aba036982af80da60f1a036983f280da609a6036984ba80da60fc60369849b80da611520369829580da61116036983b880da60f8a036983b780da60f7a036983d980da60f52036983f680da60f460369840780da60ed60369834e80da606d2052185d481486073a052180328148609e20521814d80b3206d3002d01b4c054406d3064d01b4c192406d305a101b4c073c06d30a2501b4c1fec06d3010d01b4c03cc06d306d5008440cf6077a033d839f80cf614d6033d83b380cf601ee033d801680cf6177a033d818d80cf602a2033d849480cf6022a033d832480cf60c9a033d833b80cf60fc2033d833580cf60cd2033d819e80da606d2052183ff814860a36052184ba81486039205218479814861752052185da81486073a052180328148602fe052180bc8148609d605218267814860ff60521849a81486059a0521836a81486052a052180f48148609b6052180f68290a06d3064901b4c193406d3067701b4c1f8406d303bd01b4c1cfc06d30a6b01b4c1d9c06d3015101b4c00b406d3033d01b4c1d4c06d300f701b4c0f0c06d3058501b4c0da40a4308f305d940da6077a0369839f80da614d6036983b380da6005a0369808a80da60c9a0369832480da60c520369852880da60ab6036982ae80da60abe036983f380da60fc60369845480da60a560369844580da60ee2036983e280da60ede036983de80da60f660369859d80da60f520369842780da60fda036981e780da602f2036983d180da6154a036983fd80da6101e0369827080da6032a08b4819ec1994067b0667019ec0ef4067b073f019ec145c067b078d019ec2ecc067b0977019ec1484067b030b019ec0cf406d1031b833280c6e0cd2031b81ee80c6e06360bbf84cc80df2177b015105dec24a4177b066905dec199c177b09f705dec1ae4177b0a7b05dec0c6c177b03b905dec246c177b051705dec13ac177b006505dec073417510bbb849482eee0cca0bbb833482eee17760bbd81e282ef6026e0bbd83a682ef6064e0bbd825882ef61332037c85ddc1d4c1777092905ddc19341777064905ddc18a4177703c305ddc2944177703bd05ddc1cfc17770a6b05ddc2eec0ecd) (ReplayFast.packedGroup 3 0x349848080d2611fe0349814480d2611e20349850e8244a067b0b8f019ec0454067b0629019ec03dc067b039f019ec142c067b04b1019ec1e34067b08bd019ec29b4067b0163019ec2e64067b0a73019ec09bc067b027f019ec09e4067b04df019ec0be4067b02b3019ec0ad4067b05dd019ec17940e7901cf85c78073e07c201cf808a8073e0c9a01cf83248073e0c5201cf81e18073e14a201cf82c28073e0ab601cf82ae8073e0abe01cf84b08073e13b201cf82828073e0ffe01cf828d8073e0a2a01cf845e8073e115201cf80b18073e03ee01cf82958073e111601cf83b88073e0f8a01cf83b78073e0f7a01cf83d98073e0f5201cf83f68073e0f4601cf84078073e156601cf84d58073e155a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x349825980d260a1a0349828d80d261722034983f180d2614da0349845e80d260eaa034984b280d26075a034981a680d261152034980b980d2610aa034983f580d2605660349829580d26079e034980bf80d261116034981ab80d2609aa034985ca80d260ee20349819f80d26042a0349846680d260f8a0349826380d260e7a0349827980d260ede) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x34984b580d2612de034984b880d2612da0349807b80d26022a0349818580d26063e0349819e80d26171e0349832680d260c920349831480d260ab6034982ae80d260fce) (ReplayFast.packedGroup 0 0xd26077a0349839f80d2614d6034983b380d2607860349852880d2607c2))))))
def a0 : List (Nat × Nat) := [(231,0xe2e10107f03f41e60e407003581a807002e016c09e04d011008002200c), (343,0x100072035819e0560268088040011), (389,0x4041fe0f3070033c14409d03801700b6050027812804001e), (397,0x10007e83cc1c209d), (414,0x1da41fc0fc07983801b80cf05f02f01600a2050027410007c02e016c09e04d010007802200c), (420,0x1da42020fc07983901c00d606a033c13a07e03801700b604d010007802200c), (436,0x1c5c1fc0fc07983901ac0d404e81f00b805b0278134058022010007c02200a), (451,0x1fc07f038816c0a004f010007c02200c), (619,0x3b483f81f807102e016c09e04d010007c02200c), (720,0x32517441fc0f304e826810007f03d017809e03e01d00b002200e)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6b8169801ae073a006b814a801ae149604da8012c0ef4004b073f0012c29ac004b07670012c0454004b064d0012c1924004b055d0012c1dcc004b00250035c0f1400d705710035c04dc00d701310035c142c00d709610035c247400d70aa10035c141400d70ab70035c1ad400d708e10035c0eac173d002581de800960e7e00258535800960ece0025808a800960c9a0025832480096078600258528800960aba002583b9800960f72002583d78009600d6002584708009602ea0025855b80096004a033d82ba80cf6003e0b9e8012c0ef4004b073f0012c29ac004b07670012c1574004b07730012c1934004b06490012c2adc004b08e10012c0f4c004b096d0012c25c4004b096f0012c25ac004b03e10012c0454004b06770012c1f84004b03c30012c2944004b00f70012c2e74004b0a3f0012c05ec004b0025019ec2764067b031f019e4009607c200258470800960aba002583b9800960c9a0025832480096156e002585408009607a60025808a800960b0a002582c1800960abe002581a48009606ae002580e88009606b2002582748009609de0025858e80096035a002585888009614be00258012812a60052086e81acc25b406b3096b01acc096c0e51035782ae80d5e0ee60357808a80d5e11c20357832680d5e0c920357855b80d5e1502035781a480d5e171e0357831480d5e07860357852880d5e0b0a035782c180d5e0ab6035782af80d5e098e0357856b80d5e101e035783d180d5e0fda035783d480d5e0f66035783de80d5e0ede035783e280d5e0ee20357844580d5e1626035780fb80d5e035a035785618287a0693064d01a4c192406930ab701a4c0f4c0693067701a4c1f84069307e701a4c1434069307eb01a4c1f8c06930b1d01a4c1fec069301ad052f405d611c2017581e9805d612da017584b8805d612d6017581f0805d6077a0175839f805d614d6017583b3805d6022a01758326805d60786017583dc805d60f5e017581cf805d614020175848e805d602ea034981c780d260aea0349800f80d2604de034981a580d26073a0349818580d260692035781ab80d66039a035981ac812a6095604a9812d813a206b303d301acc2c7406b30a4701acc06b406b3019f01acc0f4406b306a501acc1aec06b3032b01acc225406b30add025440d5e07a60357807b80d5e07860357843080d5e10c60357858e80d5e033e0357825580d5e07a20357819581a92069303df01a4c25b40693096f01a4c19340693066901a4c199c069303c701a4c051406930a0301a4c12ac069304cd01a4c0d440693025901a4c096c069302ab01a4c0ea40549030b81e980c2e0c9a030b832480c2e0a16030b83f280c2e163a030b83f180c2e035a030b85938067a02eb03df00bac238402eb03d300bac045402eb066900bac199c02eb00f700bac2e7402eb032b00bac280c02eb03d100bac0d4402eb0a3f00bac05ec02eb050b00bac137c02eb0b1d00bac058c1485006b84b6801ae12e2006b84b5801ae07c2006b81de801ae0e7e006b8535801ae0ece006b808a801ae0c92006b82ae801ae0ee6006b8326801ae0cee006b83f0801ae0786006b8528801ae01ee006b83dc801ae0f5e006b81cf801ae0616006b85c7801ae00d6017581c7805d60aea0175800f805d6002e017580ba80d2612c2034984b280d26063e034985cd80d2604de0349845e80d26073a034983c480d2609560349828680d260a160349828480d2604b6034980e480d2609d20349843380d2612f60aae80bac0ef402eb073f00bac29ac02eb076700bac2e3c02eb064d00bac192402eb062900bac0f0c02eb0a5100bac03dc02eb058500bac156c02eb055d00bac157c02eb04ad00bac141402eb07ff00bac146c02eb04cf00bac29b402eb08bd00bac22a402eb01f700bac05d40693052b01a4c222c0693077101a4c1f140693076f01a4c1ef4069307b301a4c1ea4069307ed01a4c1e8c0693080f01a4c1dac06930aa701a4c0964069304db01a4c09e4069302f9045d401ae077a006b839f801ae14d6006b83b3801ae01ee006b81e1801ae14a2006b808a801ae0616006b85c7801ae12da006b84b8801ae12de006b84b5801ae07c2006b81c9801ae0c92006b82ae801ae0ee6006b8326801ae0cee006b83f0801ae039e006b818f801ae067a006b81a4801ae0392006b803580d5e176a035781e780d5e02fe035780bc80d5e06ae0359828280d660ffe0359845e80d660ff6035980b180d6603ee0359836a80d66006e035984d5807a206af066901abc1e7c06af079d01abc1e6c06af082d01abc0ef406af073f01abc29ac06af076701abc03dc06af011501abc0c2c06af0b8f01abc25b406af08dd01abc25c406af096f01abc25ac06af03e101abc0e4c06af064d01abc18a406af03c301abc161406af055d01abc1d5406af096501abc20f406af04c701abc29cc06af003701abc22e406af035901abc274406af09d301abc26ac06af03570264c0e34099308950264c1cf40993060f0264c29b4099302db0264c20840993078f0264c209c099307950264c1e5c099308330264c20d4099308370264c20e40993083b0264c041c0993082b0264c20bc099307990264c0be4104904c785c78131e0c9a04c783248131e02c604c780f68131e117a04c783c48131e0a1204c783fe8131e0daa04c780d88287a06b30a6b01acc1d9c06b3011501acc18a406b3039f01acc157c06b30a7301acc22e406b3035701acc1fb406b3089501acc1e8c06b30a6d01acc203c06b3076b01acc096406b3026f01acc09e406b305e501acc085406b302f901acc0ad40991035783dc80d5e0f52035783d880d5e0f760357819f80d5e069a03568035c2e3c00d706290035c0f0c00d70a510035c03dc00d705850035c0e7c00d7055b0035c157c00d706b30035c009400d7071d0035c00a400d7080f0035c21a400d707a30035c1fb400d707a90035c1ecc00d707bd0035c1dbc00d707c50035c1dc400d7088b0035c2c4c00d701f70035c2e6400d708610035c2cac00d5) (ReplayFast.packedGroup 3 0x4d50169c22f405a70b010169c05a405a701cd0169c292c05a704f30169c138405a707570169c0d34119901cf82828073e174e08bc80bac0f0c02eb0a5100bac01ac02eb002d00bac054402eb096d00bac25ac02eb03e100bac045402eb066b00bac18a402eb066900bac03dc02eb0ba500bac073c02eb08bd00bac142c02eb050d00bac25d402eb01c900bac2ea402eb039d00bac019402eb02d10274401ae005a006b80a8801ae0742006b84b6801ae12e2006b84b5801ae07c2006b808a801ae0cd6006b8314801ae0cd2006b81e1801ae073e006b81de801ae122a006b8500801ae0a0a006b8098801ae117a006b80b4801ae174a006b85be801ae071e006b800f801ae09d6006b8137801ae099e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6b839f801ae14d6006b83b3801ae0786006b8528801ae00d601758016805d602a2017584b6805d612e2017581f0805d6022a0175807b805d6073e017580ba8073e071e01cf800f8073e002e01cf80e780b4e12c202d3818f80b4e06d202d3813780b4e073a02d3816980cf612ea033d80e482ea205a701510169c0e8405a706290169c143405a7) (ReplayFast.packedGroup 0 0x1ae077a))))
def a1 : List (Nat × Nat) := [(18,0x37698882020f307203801ac0d406782740b604d011008003c011), (53,0xe2e64a08083cc1c80e006b035019e09d03801700b604d011008003e011), (389,0xe2e0fc079838010007c03881b00b60500278134060020), (428,0x2020f305d827c13a03a)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2db839f80b6e14d602db83b380b6e02a202db85d080b6e0cca02db831480b6e0cce02db81e180b6e14a202db82c280b6e0abe02db859a80b6e0d7202db820680b6e15a602db846b80b6e123602db808880b6e081602db85be80b6e02d202db845e80b6e02be02db847b80b6e078202db81b38104a05a70ba10169c193405a706490169c18a405a703c30169c294405a703bd0169c1cfc05a70a6b0169c1d9c05a7055f0169c2cf405a7002d0169c2e3c05a702d3016dc0c2c05b70113016dc2adc05b702db01a5c1d4406970ae101a5c2d440697033d01a4c262c0693011301a4c0f4c06930b8f01a4c0d2406970b1d01a5c142c069704cd01a5c05ec0697090901a5c07240697091101a5c07941569034980fb80d26035a0349859282e5a067b0a6b019ec1d9c067b0113019ec0f4c067b0629019ec1434067b0ab9019ec1384067b017d046240c2e0c52030b81e180c2e14a2030b81de80c2e0e7e030b853580c2e0ece030b818580cf60222033d820680cf6036205048185c18a4061703c30185c2944061703bd0185c1cfc06170a6b0185c1d9c061702db0185c2b84061701b10185c133c061705050185c146c061705170185c05fc061709110185c233c061709730185c0724061701e300ec40b6e081a02db820b80b6e052a02db820a80b6e119e02db84b980b6e039202db81db80b6e126e02db80f180b6e03b202db80bf8101a05a703bd0169c1cfc05a703c30169c294405a7002d0169c2e8405a7064d0169c18a405a70a6b0169c1d9c05a709990169c2e8c05a702af0169c103405a70111014a40abe0e7e02af857080abe036206b4814ac2e3c052b03c3014ac2944052b055b014ac1574052b055f014ac294c052b0405014ac1034052b0417014ac1e8c052b07ed014ac1ea4052b07b3014ac1ef4052b076f014ac1f14052b0771014ac222c052b052b014ac073c052b0973014ac22f4052b01f7014ac2cac052b040b014ac096c039901cf83268073e0c9201cf80c88073e0daa07fc80e6c102c039b092d0394406c6139a0b328016c18a4005b0a6b0016c1d9c005b0b350016c2c3c0809002585c6800960c92002583e8800960aba002583b9800960c9a0025833b800960fc2002585278009616ea002581e18009614a2002581de800960e7e00258535800960ece0025807b80096165a0025808a80096055e002581f08009612d6002584b78009612da00258012800b60ea6002d84b4800b61232002d84b1800b6030a002d80a8800b6005a01b180c4806c6156e01b180d880736070e01cd826b80736026e052280d8c238403630a4f00d8c0ef40363073f00d8c29ac0363076700d8c00b40363015100d8c04540363064d00d8c03dc0363038f00d8c15d40363001f00d8c2d4c0363034b00d8c067c036301a500d8c2c5403630b7d00d8c1354036304e100d8c13cc036302950155406260cd601898334806260a360189828b8062612ea018980e480626026e018985d480626073a018980328062605a204ea80c2c258c030b091900c2c25a4030b097100c2c25ac030b03e100c2c29ac030b076700c2c0454030b064900c2c1934030b067700c2c1f84030b006b00c2c2384030b0ab700c2c05d4030b057100c2c04dc030b019f00c2c07e403090175848c805d60c9a01758324805d6156e017584b3805d612c6017584b4805d612e2017584b5805d607c20175833b805d60fc20175807b805d602ea018982ba80626033e018980fc8062603ca018980c280626031201b180d880736039201cd80f480736134e067880d8c18a4036303c300d8c12cc03630a6d00d8c0c9c0363027900d8c0e740363025b00d8c218c036301cd02794062607c2018982ce80626029e0189833c806260966018984788062606b204f280c2c18a4030b04b100c2c1e34030b0a6d00c2c0c9c030b014f00c2c09e4030b0b2b00c2c096c09e101758326805d60c920175855b805d60cee017583f0805d60c520175807b805d615020175851f805d602f601758258805d60f1a017583f2805d60fd201758536805d6064e017580a7805d60fc60175813c805d60ff60175812d805d614be017580d8805d609e2017580fc805d612f601e68035c193400d706290035c29ac00d707670035c03dc00d703c30035c0ef400d704ad0035c146c00d705170035c29b400d703270035c053c00d701370035c072400d702790035c0e7400d707490035c096400d7025b0035c219c00d702db0035c183c00d704eb0035c0bfc00d703d1059540096055e002581f080096149e002581de800960e7e00258535800960ece0025808a800960726002585c68009616ea002581e18009614a2002583e8800960aba002583b9800960ab6002583c1800960a4e002583e4800960a4a002583e180096165a00258012801ae005a006b8035805d607a601758470805d602ea018582b9806160ae20185809b8061602620185856a806160616018583c48061603460185848e82bca02eb03d300bac00b402eb015100bac0f8402eb011500bac19ac02eb064d00bac192402eb062900bac19a402eb0b2d00bac05d4030b0ab700c2c2eac030b050d00c2c0e1c030b0b1b00c2c15d41419017580a8805d60742017584b6805d612e2017584b5805d607c20175808a805d60cd601758314805d60cd20175807b805d6078601758596805d6073e01758527805d6077a01758500805d6123a017580ba80616071e018582ba80616003e0185800b8061604de018585a980616073a018580c280626099a0189826c806260eae018981a880626119a0189845d82dba030b08e100c2c00b4030b015100c2c0e84030b011500c2c0e4c030b058500c2c160c030b055d00c2c157c030b0b0b00c2c2eac030b016900c2c058c030b018900c2c0614039f007f00e7c00d4039f05370437405d6005a0175808a805d6072601758335805d60c5201758334805d601ee017581de805d6174a0175856a805d6163a01758427805d602f6050a8035c01ac02eb013700bac04c402eb050b00bac25840a09) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x367820b80d9e15a6036784b980d9e16320b0a81acc24cc15c1034b85d180d2e0c52034b81de80d2e0e7e034b818580d2e06ae034b80d880d2e0696035984b98103206af064d01abc18a406af073f01abc103c06af06b501abc24cc15c1034b84ba80d2e1746034b81e780d2e1332034b81de80d2e0e7e034b853580d2e0ece034b80a880d2e0742034b85d080d2e0cd6034b833280d2e0c52034b833480d2e01ee034b82c280d2e0abe034b853e80d2e0362034b820380d2e1026034b820680d2e15a6034b845e80d2e02d2034b858c80d2e10aa034b85be80d2e00f6034b80cb80d2e0036034b820580d2e073a034b820480d2e0ed6034b815080b32061706290185c105c061701b1028d40b6e077a) (ReplayFast.packedGroup 2 0x1b3c18a406cf03bd01b3c1cfc06cf0a6b01b3c1d9c06cf011101b3c044c06cf040d01b3c06c40a09034b85d180d2e077a034b839f80d2e14d6034b83b380d2e02a2034b85d080d2e0c9a034b832480d2e0c52034b82c280d2e0abe034b81a580d9e07a60367855b80d9e0d6a036781ac80d9e081a))))
def a2 : List (Nat × Nat) := [(18,0x72035819e0560268088040011), (22,0x8003fc1e60e406b035019e0c9051027403c010), (53,0xfe07e03cc1e00e1068033c1920be051028013a080038016c09a01e), (186,0x1c5c2020f3070833c14409d03881700b6050027813406001e), (194,0x71708083cc1c20d0067832414409d02d813403c011), (196,0x1fc0fc07983c017c0bc03801780b604d025008003e00e), (216,0xf1072035019e0c90510274124091), (230,0x3cc17809f04d0240074010), (231,0x1c0c1e60e403f81bc0c804f), (330,0x1fc0f307203801ac0d405e027412005c02d814009e04d011008003c010), (343,0x7683a81c80d406783301440a004e8248122010), (361,0x38b97482000f307203801ac0d406782740b604d011008003c010), (365,0x16002000ff07983901c00d606a033c13a05b026808003e010), (389,0x3f81e60e406a033c1920a204e81f80e0010), (414,0x7f03cc1c00d0067832415c0a205001f80e205e02e0134040010), (420,0x1fc0fc079838015c0ac03f81c40dc05c02d813c09a020), (421,0xe2e58008003f81fa0f307203801a80cf05102740b6050026808003e010), (427,0x3cc1e00ed072035019e0cc05102740e0010), (428,0x1c80d4067832415a0a204e8248122010), (435,0x1e60e4070035019e0a204e814409a010)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3f50166c250c059b03e90166c1bb4059b060b012940a5603120295850380a561132029581fd80a56091a0295858b80a56128602958102810b2031305ed00c4c17ac031303a300c4c239c031308e300c4c2394031306d900c4c109c03130a0900c4c094c0313060b039d4006e0ab6001b85278006e0f06001b82938006e0f92001b82928006e0f86001b83dc8006e0f5e001b85ba8006e0786001b85288006e0fde001b83d28006e077a001b839f8006e14d6001b83b38006e0fa2001b82ae8006e0ee6001b85968006e171a001b83148006e0c92001b83268006e004a001b800d806260312029581f080a5612de029584b480a561232029584b180a5616660295820a80a56082e0295820780a56059a0295809b80a5602f6029580e480a56029e0295808980a56156e029580ba80a5613a6029584d580a56156a029580fd807a203130b2d00c4c293c0313055b00c4c1e0c0313052700c4c1f240313052500c4c1f0c031307d100c4c15740313077300c4c2dd403130b8d00c4c00940313001b00c4c24a40313064d00c4c19240313062900c4c1ee4031307af00c4c0f0c03130a5100c4c1fbc031307a500c4c0ef40313073f00c4c29ac0313076700c4c03dc0313031b00c4c0a540313006b00c4c0544031301890169c0f4c05a701130169c2adc05a702cd0169c2ccc05a70b510169c2b6405a703af0169c0b4c05b70975016dc262c05b702db017fc05ec05ff01c9017fc067c05ff01f900f440b6e022602db826f80b6e09a602db80be82d4a05a701130169c148c05a704e10169c05ec05a708ed05a940b36059a041680c4c0ef40313073f00c4c29ac0313076700c4c05440313075300c4c18a4031300f700c4c0c2c031302cd00c4c2ccc03130b5100c4c2c1c0313097f00c4c267c031304db00c4c00cc031102cd84ba80b3602a202cd833580b360c5202cd833480b3601ee02cd82c280b360abe02cd840980b36082a02cd856980b36026e02cd80e480b3611e602cd85d480b36073a02cd803280b3600c602cd820580b360ed602cd849a80b360e5202cd816680b4e125e02d381d480b4e053602d3820480b4e080e02d380cb80b4e159a02d3848780b4e03e20a268035c193400d706490035c1ebc00d703c30035c294400d707ef0035c1e9400d703bd0035c1cfc00d70a6b0035c1d9c00d7006b0169c2adc05a701130169c1ebc05a703c30169c294405a707ef0169c1e9405a7006b0169c0f4c05a7031b0169c1d4c05a709290169c193405a706490169c18a405a703bd0169c1cfc05a7055b0169c157405a702d3016dc230405b70b33016dc2b6405b7097f016dc2d9405b707a9016dc1eac05b707b3016dc05f405b707bd016dc1dbc05b707c5016dc1dc405b7088b016dc14ac05b708a9016dc1f8c05b707e5016dc1f9c05b70137016dc23b405b701c9016dc244405b70909016dc0794156902d3818d80b4e0c5202d3853580b4e0ece02d3807b80b4e078602d382c280b4e0abe02d3840980b4e082a02d3820b80b4e080a02d3809b80b4e02f602d3847680b4e039202d380a780b4e177202d3854f80b4e0ed602d382a280b4e10ca02d3856880b4e134e01d88035c0c6c00d707530035c24a400d706290035c0f0c00d70a510035c0ef400d7073f0035c29ac00d707670035c0c2c00d702d30035c2ccc00d70b070035c25fc00d705170035c23cc00d502d3853580b4e0ece02d380a780b4e063602d3849480b4e079202d3832680b4e0c5202d3807b80b4e078602d382c280b4e0abe02d381de80b4e102602d3820a80b4e080a02d3820780b4e026e02d380e480b4e11e602d3853680b4e064e02d385dc80b4e066602d3830780b4e0ed602d3830380b4e05fe02d381e880b4e069a02d3820480b4e127a02d3856880b4e073a02d3803380b4e04f202d384be80732052b0b2d014ac2e34052b0a4f014ac156c052b0783014ac149c052b07c9014ac1494052b07c3014ac1f44052b055d014ac1dcc052b0b75014ac0094052b001b014ac0c6c052b0629014ac19a4052b0667014ac0f0c052b0a51014ac0ef4052b073f014ac29ac052b0767014ac03dc052b0b35014ac1ae4052b0a7b014ac00b4052b0415014ac2484052b040f014ac0544052b017b014ac23b4052b0409014ac044c16a5001b83148006e0f72001b83d78006e0786001b85288006e0fde001b83d28006e077a001b839f8006e14d6001b83b38006e01ee001b82c28006e0ab6001b82ae8006e0abe001b81b38006e05a6001b81f08006e12de001b84b68006e1666001b85298006e1026001b82068006e0f46001b80988006e028a001b845e8006e0fda001b83d48006e0f66001b83de8006e0ede001b83e28006e0ee2001b84458006e0a56001b800d80a56082e0295814a80b6e039e02db856982c620037096d000dc25c40037096f000dc25ac00370629000dc0e7c0037055f000dc0ef400370915000dc28040037091d000dc103c00370415000dc05ec00370855000dc23140037038f000dc10240037026f000dc1d5c00370351000dc0ad4003706a5000dc17a40037032b000dc2dbc0037076b000dc006c15b902d381e180b4e14a202d381b380b4e0c9a02d3832480b4e0c5202d383f780b4e0f4a02d381de80b4e0e7e02d3853580b4e0ece02d3807b80b4e0abe02d385d080b4e05a602db80a880b6e05b6033d81a580cf60952033d855b80cf6067a034981b480d2616a2034981ac80d22067b0629019ec0ef4067b073f019ec105c067b0933019ec1d44067b0b51019e412a6077a04a9839f812a614d604a983b3812a602a204a981b3812a60c5204a9807b812a60abe04a98185812a606d204a98599812a616a204a980d8812a612fe04a984cf812a609b604a980198062206d3015101b4c0e8406d3066b01b4c18a406d3066901b4c161406d3081301b4c103406d30ad301b4c105406d3097301b4c072406d308cf01b4c2c0406d301f701b4c0e7406d3006501b4c018c06d30acd01b4c102c06d3076b01b4c102406d3093501b4c0a840599) (ReplayFast.packedGroup 3 0x18b014ac234c052b0945014ac1e24052b03f5014ac109c052b07df014ac1d44052b09ff014ac0814052b0255014ac1164052b022b014ac1cec052b0609014ac0e3c052b08d9014ac2b9c052b0271014ac2024052b03c5014ac044c052b0b1f014ac05f4147d018b81de8062e0e7e018b80c48062e140e018b82f58062e0bde018b84e18062e137a018b81d18062e14d6018b83b38062e073e018b836c8062e0dd2018b855e8062e1412018b83628062e12fa018b83688062e04e6018b81388062e071e018b81e28062e063e018b814a8062e07a6018b80898062e031602d3851f80b4e02fa02d3816680b4e13fe02d3858b80b4e08b202d3810280b4e1286041c8166c17b4059b05eb0166c0e8c059b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x18b839f8062e14d6018b83b38062e01ee018b82c18062e0fa2018b85968062e0312018b80c580a5611ba029585b880a56059a0295846980a56128a0295821380a56040a073a80c5c0ef40317073f00c5c062403170a0700c5c17b4031705eb00c5c17bc0317080300c5c270c031709bd00c5c0e8c03170a6b00c5c1d9c0317039f00c5c15740317) (ReplayFast.packedGroup 0 0x18b85278062e16ea018b81e18062e0c56018b800d8062e0746018b85288062e077a))))
def a3 : List (Nat × Nat) := [(13,0x3901ac0cf02b0134044020), (53,0x38b97e82000fe07983901c20d606a033c13a05b026808803c010), (196,0x1c00cf064824c042011), (197,0x7903901c00d6067815809a022), (358,0x3801920b80498240042010)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3bd00fac1cfc03eb03c300fac294403eb002d00fac0c2c03eb0a6b00fac1d9c03eb0b8f00fac2e8403eb036700fac193403eb064900fac18a403eb09c300fac26fc03eb09bd00fac26b403eb03a300fac03dc03eb058500fac156c03eb055d00fac157c03eb075500fac06c403eb0a5300fac204c03eb040d00fac101403eb07a300fac250c03eb0a6d00fac1fb403eb040300fac1ea403eb07b300fac1ef403eb076f00fac1f1403eb077100fac222c03eb052b00fac22a403eb01cf00fac1f8c03eb024b00fac1f9403eb01c900fac07a403eb01f100fac07d405a701fb0169c076405a703cf0169c05e405a70aa50169c1ff405a704090169c1c0405a706f100844092e01ee024b82028092e04b6024b83328092e0cd2024b81cf8092e0abe024b81de8092e1332024b85d18092e14fa024b81e78092e080e024b80e68092e1656024b80f88092e10a2024b83838092e071e024b82048092e04e6024b84c18092e136a024b846f8092e0496027e812dc0e7404b7025b0169c2b4405a701d1020540a560c9a0295832480a560c52029584e180a561382029584df80a56137a029584d680a560746029581e180a5614a2029582c280a56077a0295839f80a5614d6029583b380a560aba029583b980a560ab6029582af80a56022a0295847380a5611ca029583c380a560f120295825580a56093e0295844580a5614da029583b880a560f8a029583b780a560f7a029583d980a560f52029583f680a560f460295840780a560e3a0295841080a560f1e029583c880a560f260295814a80b4e12d602d384b780b4e11ba02d384b680b4e106202d3841980b4e106a02d3816d80b4e0a0a02d3817f80b4e078e02d3817980b4e05ee02d3817c80b4e05ea02d3819580b4e0e5e02d3828680b4e156e02d3841d80b4e104602d3819780b4e0a1202d384ec80b4e0a1602d3809b80b4e02f602d3818f80b4e05a603498414820aa065f01150197c1574065f0aaf0197c07e4065f0a0d0197c297c065f017703fe40bfe04ee02ff813c80bfe04720748816dc25b405b7064d016dc192405b700f7016dc0f0c05b7039f016dc157405b703bd016dc245405b70961016dc259405b70b8f016dc143405b7050b016dc142405b701cf016dc04dc05b701c9016dc2abc05b7031f016dc2b4405b701fb016dc0e7405b701db016dc09c405b701af016dc08dc09c5029582af80a56077a0295839f80a5614d6029583b380a560e3a0295825580a560aba029585d080a56161e029585c780a560a1a029580e780a56052a02db81e980b6e05a602db85d180b6e0a1602db80e480b6e02f602db855a80b6e03ca0a0c8169c0f4c05a701150169c193405a700f70169c157c05a703bd0169c0f3c05a706b50169c28fc05a70a0d0169c0eac05a700170169c07e405a7076b0169c2cac05a70259055140a560aba029581de80a560e7e0295853580a560ece0295828680a56039e029585c780a5617420295832680a560c920295845480a56022a0295807b80a560ffe029583aa80a56052a02d3828580b4e039202d380f480b4e03e202d380fa80b4e03f602d3808480b4e03b202d381e780b4e02f202d3855280b4e0ffa02d3837881362052b055d014ac1434052b01cf014ac0454052b064d014ac1924052b0665014ac19a4052b03bd014ac2e8c052b0a7d014ac0f3c052b04cd014ac007c052b0851014ac214c052b08d1014ac07a4052b01e7014ac0424052b05c3014ac16f40ff9018b800d8062e0746018b82ad8062e149e018b83c18062e0a4e018b83e48062e0a4a018b83e18062e0f72018b83d78062e16ea018b81e18062e14a2018b83f78062e077a018b839f8062e14d6018b83b38062e165a018b81cf8062e0c56018b82f78062e0bd6018b82f68062e0316029585c080a56052a02d3816980b6e02a202db84a280b6e05b602ff846e80bfe12da02ff84b480bfe123202ff813980bfe04e202ff81c780bfe078a02ff819780bfe170a02ff8129810b205b70b81016dc1d4c05b70a07016dc17b405b705eb016dc270c05b709bd016dc0e8c05b703bd016dc1cfc05b70a6b016dc1d9c05b700f7016dc157c05b702db017fc27fc05ff06cf017fc0e3c05ff02ff01a4c0cf406930ae701a4c09540693043301a4c10b40693013705c240956040a0255818680952067b03a3019ec1824067b060d019ec2d8c067b0255040c40bfe0ea602ff81de80bfe0e7e02ff850380bfe0d9e02ff81c780bfe079202ff853580bfe0ece02ff84fb80bfe064a02ff81e280bfe066602ff830580bfe0c1202ff818680bfe045a02ff857380bfe085a02ff820e80bfe044a02ff808980bfe02fa02ff820f80bfe031e0a3e816dc2e0405b70753016dc0f2405b70a07016dc17b405b705eb016dc17bc05b703bd016dc1cfc05b70a6b016dc1d9c05b7039f016dc100405b703e9016dc04dc05b7030d016dc0ccc05b70253016dc095405b70325016dc236405b7060d016dc09cc05b70ae7016dc0e3c05b70b8501fd40b4e052a02d380c580b4e079202d3852780b4e16ea02d381e180b4e0c5602d382f680b4e0bde02d3800d80b4e138602d384de80b4e135a02d381d180b4e14a202d382c280b4e0b0602d381de80b4e0e7e02d3853580b4e0ece02d382ae80b4e0abe02d385b880b4e0db202d383b180b4e14e202d3837480b4e157a02d3856280b4e141602d384fa80b4e144202d384c280b4e0da202d381f780b4e072202d385bb80b4e07e202d380cb80b4e03e20688814ac2cb4052b0a4f014ac2dd4052b03c3014ac18ac052b018b014ac2e04052b0753014ac0f24052b0a07014ac17ac052b05ef014ac006c052b03a3014ac2944052b03bd014ac1cfc052b0a6b014ac1d9c052b00f7014ac0e7c052b0115014ac238c052b08e5014ac2dc4052b06d9014ac1d8c052b06e9014ac2af4052b0a0b014ac1d34052b0333014ac25f4052b06d1014ac0f14052b0609014ac0c34052b0273014ac053c052b0ae7014ac10cc052b041f014ac10b4052b038f014ac065c1705) (ReplayFast.packedGroup 3 0x1c9016dc05ec05b70ab5016dc0794033d02d381e980b4e0c5202d384e180b4e137a02d381d180b4e077a02d3839f80b4e0a1a02d3820b80b4e0a4602d384a180b4e0ea202d3846080b4e02f602d3825280b4e147e02d3810280b4e071e02328125c0f4c0497064d0125c18a4049709990125c2e8c049703cf0125c0abc0497019f0125c1014049704170125c096c049701f90125c2cac039901f581de807d60e7e01f58535807d60ece01f581e1807d614a201f58016807d6171e01f585d0807d60c5201f584df807d6137a01f58185807d603ea024b81ab8092e081e024b84008092e1746024b85a88092e06b2024b83f28092e09b6024b82678092e0392024b85668092e02fe024b80fd8076203eb))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1f584df807d6137a01f584d6807d6074601f581de807d60e7e01f58535807d60ece01f5807b807d6174201f58016807d6171e01f580fa8092e156e024b812580bd605a602f5816d80bd6082a02f5828580bd60ea202f5846080bd606b202f584a180bd609a602f5825180bd6145602f580be80bd6040a02f5842b80bd6071e0232816dc0f4c05b7) (ReplayFast.packedGroup 0 0x1f581e1807d614a201f581b3807d60c9201f58326807d60cee01f58314807d61386))))
def a4 : List (Nat × Nat) := [(197,0x3c81c80d6067815809a022), (250,0x38b96002000f307203801ac0d406782740b604d011008403c010), (298,0x70832414009904b0250122018), (301,0x3f81e609f04e826c12008003f81b80bc05c02d812807c010), (330,0xdda0f307203801ac0d406782740b604d011008403c011), (361,0xfe07e03cc1c80e006a033c14407e03881b80b80500268128042010), (365,0x7e02000fe07d03881b80b805b0280134078030), (383,0xde05f028814009f04e826411c01e), (414,0xb5010007903a41c20d0067832416009604a0084030004)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2d83d4800b6112a002d8498800b60c86002d8322800b61686002d8320800b60c7e002d82ff800b60aba002d81de800b60fb6002d83b0800b60c4e002d812e800b60652002d8346800b61672002d850d800b604fa002d8518800b612fe002d853b800b607a6002d85a6800b6031a002d8182800b60ece002d81a9800b607ca002d817e800b60bbe074a800dc156c00370a4f000dc1e0c00370527000dc1f2400370525000dc1f0c003707b9000dc1ebc003707d1000dc2cb40037055d000dc0ef40037073f000dc1dcc00370a6b000dc1d9c00370b75000dc0f0c00370a51000dc1fbc003707a5000dc006c005b03a30016c26b4005b09bd0016c26fc005b09c30016c062c005b06290016c1924005b064d0016c0584005b002d0033c238c00cf09450033c019c00d7096f0035c25a400d709190035c258c00d70b330035c105400d704170035c103c00d701370035c044c00d70ab7016d4019e0ea6006783268019e0c92006781e18019e14a2006781de8019e0e7e006785358019e0ece0067807b8019e063600678033801ae00d60151808980546156e015180ba80546026e0151816d8054202eb031b00bac1d4c02eb03c900bac18a402eb041500bac128c02eb08c100bac2ccc02eb020500bac0c3402eb08d500bac08cc02eb024d00bac09b4066101518535805460ece015180898054607a60151831480546082e0151829180546094a015184608054602f60151810280546147e015181c7808ca00d7031b0035c1d4c00d706290035c0f0c00d70a510035c0ef400d7073f0035c29ac00d707670035c054400d70b070035c01ac02eb0137020a405460ea6015181e4805460c5201518207805460942015184608054616660151810280546061a0151846a805460466015181268054604da03308035c0ef400d7073f0035c0f0c00d70a510035c019c00d7030b0035c0c6c00d70a6b0035c1d9c00d701510035c1d4c00d703c90035c18a400d700f70035c156c00d7055d0035c157c00d70b610035c2c1c00d707a30035c206400d704150035c1fb400d7030d0035c072400d707a90035c0ccc00d707b30035c0be400d707bd0035c1dbc00d707c50035c1dc400d7088b0035c14ac00d701cf0035c2b4400d701e90035c0e7400d700650035c07ec00d7040b0035c076400d709350035c1ca400d703cf0035c25fc1195006783a98019e0792006783148019e166a006781928019e08060067818680cca005b06290016c270c005b03c30016c2944005b03bd0016c1cfc005b0a6b0016c1d9c005b07c30016c1ee4005b00670016c00b400d7096f0035c25a400d709630035c2ccc00d7040f0035c105400d701130035c04dc02e9002d81e1800b614a2002d81de800b60e7e002d8016801aa00cf07530033c192400cf064d0033c19dc00cf09c30033c26fc00cf09bd0033c26b400cf03a30033c0f0c00cf0a510033c0ef400cf073f0033c29ac00cf07670033c1f0c00cf07b90033c1ebc00cf01150033c239400cf01850033c0c6c00cf01db0033c07d400cf006700bfc2adc02ff017f010ac04dc05b5017f81e4805fe0962017f8251805fe064e017f818680cca00cf031b0033c0f2400cf006700bfc0f1402ff013700bfc2ac40961006781de8019e0e7e006783a98019e029e006783e18019e0f72006783d78019e0786006785288019e03b6006785358019e0ece0067807b8019e0abe006785d88019a029f03c900a7c12b4029f04a100a7c0c9c029f030d01994019e077a0067839f8019e0ea6006783e18019e0f72006783d78019e0786006785288019e03b6006780fa8019e0c52006785358019e0ece006782ad8019e0aba006780338053e032e014f80e78053e0a56014f84458053e0ee2014f83e28053e0ede014f83de8053e0f66014f83da8053e0f52014f83ab8053e112a014f8193828a200cf0a6b0033c1d9c00cf01f50033c053c00cf031b0033c0f2400cf006700bfc0c3402ff033300bfc0c9c02ff02f900bfc12c402ff01c900bfc07a402ff01fb00bfc076402ff03cf00bfc05fc042b08cb010ac2724094d006785358019e0ece006780a78019e06360067808a8019e0c52006783e18019e0f72006783d78019e0fde0067807b8019e0b0a006782af8019e077a0067824e8019e09460067840c8019e102e006785dc8019e0392006784078019e0fda006783b58019e15a2006780f48019e002e006781ce8019e00ce021584288085602fe05a080fac0f2403eb04b300fac129403eb032700fac0c34066501db84fb8076e078a0bae80b0c193402c3064900b0c18a402c309c300b0c26fc02c309bd00b0c0e8c02c303c300b0c294402c303bd00b0c1cfc02c30a6b00b0c1d9c02c300f700b0c157402c3016100edc238c03b708d300edc0d9c03b7040d00edc1e2403b70b3300edc2d4403b701b100edc0abc03b708a900edc25fc03b7096f00edc136403b7050500edc2e8c03b707e300edc1ae403b70ba100edc063c03b702d300edc0b6c0fc901618314805861386016184df80586137a016184d6805860746016181e18058614a2016181de805860e7e01618535805860ece0161807b805860aba016183b980586073e016182ad805860aaa016182af80586052a016181b38058603ea016184b58058612de016184b68058616660161852980586081a01618202805860f460161809880586028a016184a18058614da016183f68058608060161817f805860f52016181798058605ee01618195805860f660161820b805860f7a016183b7805860f8a016183b88058611160161829580586039e0161812d8058604fe016180e6805860472016180e88058616560161839e8058603ee016180fc8058603f6016180b08076e078201db80ed80856081e021580ce80856164a021581e580856080e0215817480856042a02498124809ca03b7096d00edc0e7c03b703bd00edc258403b7096500edc0c7c03b7041500edc104c03b7026f00edc09c403b701d900edc076c049701af0125c0854049702370125c05fc0995) (ReplayFast.packedGroup 3 0x3ab0033c026c054d002d82ad800b6149e002d83c1800b60a4e002d800d800b60cf6002d83b7800b60f7a002d83d9800b60f52002d844a800b60d0a002d83ec800b60f0e002d8322800b60c86002d8596800b60726002d8033800b60fb6002d8016801ae0c4e006b812e82b6a00cf09310033c196400cf06550033c191400cf06430033c190400cf063f0033c0ef400cf03c30033c04c400cf06a30033c2de400cf05d10033c281c00cf0ae30033c282c00cf038f0033c1d0400cf097d0033c24b400cf03ab0033c0ab400cf03a90152400b60036002d8342800b60fb2002d83c3800b6023e002d81c9800b6165a002d82ad800b6149e002d83c1800b60a4e002d833d800b60ede002d83de800b60f66))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6b83b0801ae0c4e006b812e801ae0652006b859c801ae1436006b8518801ae04fa006b84bf801ae12fa006b8496801ae1272006b83bc801ae00ce006b839e801ae0bbe006b82eb801ae07ca006b811a801ae0ece006b81c7801ae0436006b83ba801ae1216006b804d828ea00cf06450033c190400cf038d0033c083c00cf067f0033c21dc00cf) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x6b83d9801ae0f52006b844a801ae14aa006b83d1801ae0abe006b8529801ae0446006b8596801ae1262006b8321801ae0c8a006b85a1801ae0d0a006b82ae801ae0fb6) (ReplayFast.packedGroup 0 0x6b82ad801ae149e006b83c1801ae0a4e006b800d801ae0cf6006b83b7801ae0f7a))))))
def a5 : List (Nat × Nat) := [(13,0x1c80d6067815809a022), (22,0xe006b033c0ac04d011008003c011), (51,0xbf00e506d833c1780ba05802b813e09d048822c07602f), (53,0x1ac0cf03881680ac050026808803c010), (167,0x4001e60f0070834019e0c905001c003c018)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2b83b3800ae07ca002b81f1800ae05c2002b83a5800ae0e7a002b833f800ae003e002b8488800ae026e002b80d1800ae15aa002b81c8800ae00560147817e8051e06a207b4804dc25b4013708dd004dc0f840137063f004dc190401370677004dc1ef401370685004dc196401370657004dc190c0137055d004dc245401370961004dc259401370761004dc044c0137014d004dc25d40137013b004dc1a7c013701f7004dc078c0137072b004dc200c01370805004dc1e2c01370aad004dc1fec01370179004dc071c0137095f004dc07ac013701d9004dc1ddc013701b5004dc23c4013702bd004dc1f04013702b903bc401ae0036006b8342801ae0fb2006b83c3801ae023e006b8016801ae0ab6006b8527801ae0f06006b8293801ae0cf6006b83b7801ae0f7a006b83d9801ae14aa006b83d1801ae0cb2006b832a801ae0c8a006b8321801ae0c82006b831f801ae165a006b82af801ae077a006b80358026e0786009b80988026e0292009b83518026e0b9a009b82e88026e140e009b853b8026e115e009b85a38026e02c6009b83b38026e07c6009b85638026e071e009b800f8026e16f2009b83ba8026e131a02a88035c006c00d706850035c1f6400d707870035c047c00d7002d0035c18fc00d706410035c14ac00d7052d0035c19dc00d7055b0035c293c00d707830035c149c00d7067b0035c1dbc00d707bd0035c1ecc00d70a550035c1e8c00d706590035c195c00d706550035c190c00d70b2d0035c157400d707db0035c189c00d701610035c0f7400d7013b0035c23bc00d7006b004dc23840137017b004dc054401370761004dc1be40137009b00a3c2634028f098f00a3c051c02eb0b4500bac2c2402eb077500bac0e3c0551014783138051e0bfe014783b38051e028e017581f2805d607c60175817081d2a02a3014d00a8c25d402a30151034f401ae0036006b853b801ae131e006a80b0c195c02c3065500b0c044c02c3099905344054607a60151833b8054603ee015180d6805460e560151840180546100a0151854b80546033e0151836a80546030607fa804dc189c0137063f004dc190401370677004dc190c013706f9004dc026c02a3011300a8c04ec02a3063f00a8c190402a3067700a8c026c02a3011300a8c05ec02a308e100a8c1ecc02a3065900a8c195402a3015100b0c2d1402c30b0900b0c2d2402c3077500b0c0e3c02c307b500b0c24dc02c309bb0154405460c7e01518320805460cee0151804d805460226015180bd80546023e015181c980546077a015182ff8054607a60151818280546131201518470805460c4e01518322805460abe015183b38054607ca015181f18054605c2015183a5805460e7a015181c680546028e015184bf80546133e015180a88058607a2016181a880586033e016183da80586034a016180d1805860352016180158058616b2003480a8c098402a3039f00a8c0bf402a3070900a8c178402a3063501374051e0c8a014783b38051e07ca014781f18051e05c20147839e8051e0c7e014783208051e0cee014780898051e0f66014780a380546076e01518488819fa028f063f00a3c1904028f067700a3c044c028f017b00a3c0f7c028f011f00a3c0e4c028f03bd00a3c17fc028f03d300a3c0c14028f098900a3c2384028f064300a3c04dc028f01ab00a3c06b4028f01e500a3c055c028f0b6900a3c0764028f01d700a3c2014028f03db00a3c051c02a3091300a8c0ee402a3093b00a8c0e0402a3035103da4051e0782014781d98051e037e0147834581e2a026f0645009bc1d9c026f03e5009bc0f8c026f02e1009bc1cf4026f063f009bc1904026f0677009bc044c026f017b009bc2624026f08e1009bc0f4c026f011f009bc1ecc026f0659009bc1954026f0643009bc066c026f019f009bc16e4026f03d1009bc0bf4026f0391009bc1a44026f05e7009bc1784026f07b5009bc19bc026f0187009bc1dd4026f07fb009bc1ccc026f05c704014044e0c86011383f28044e0a260804804dc0c5c0137036d0444401ae0036006b8342801ae0fb2006b83c3801ae023e006b81c9801ae005a006b831f801ae0c82006b8295801ae0a5a006b833b801ae0ab6006b8527801ae0f06006b8293801ae0cf6006b83b7801ae0f7a006b83d9801ae0cae006b832a801ae0c86006b82ae801ae0d2a006b853b801ae152a006b81d7801ae12fe006b84cf801ae1392006b84e5801ae0f6a006b83ba801ae0f5a006b849d801ae0056006b800f801ae006e006b805d801ae01ba006b80b1801ae03da006b80358026e0ec2009b80a68026e12e6009b834f8026e0e56009b81e28026e0276009b84028026e06f207e48035c156c00d70a4f0035c1e0c00d705270035c006c00d7067b0035c1dbc00d707bd0035c1ecc00d707750035c1a1400d707db0035c189c00d706430035c2cb400d7039f0035c157c00d703bd0035c0f7c00d706f90035c22fc00d703db0035c18d400d7063d0035c0ddc00d7026f0035c1de400d707410035c242c00d7009b0035c22b400d7038d0035c035400d700d90035c022400d7054f0035c172410d9002d800d800b60d0a002d83ec800b60f0e002d82ad800b6149e002d83c1800b60a4e002d833d800b60ede002d83de800b60f66002d83d4800b614aa002d83d1800b60c86002d8596800b60abe002d844a800b61262002d8016801ae14a6006b8111801ae00d60113834a8044e1652011381818044e139a011384b58044e045a011383748044e15f2062a8035c156c00d70a4f0035c1e0c00d705270035c006c00d70a550035c1e8c00d7055f0035c294c00d70b2d0035c19ec00d7076f0035c1ef400d707b30035c1ea400d708950035c24c400d706430035c191400d70b430035c18fc00d706410035c1a1400d707d90035c14ac00d7052d0035c19dc00d7011d0035c262400d7006b0089c160c022703c30089c04c4022708050089c1a8c022707e70089c282c02270ac10089c1b7c022701470089c2b24022704810089c07dc1655) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x2b83c3800ae023e002b81c9800ae005a002b831f800ae0c82002b8295800ae0a5a002b833b800ae0ab6002b8527800ae0f06002b8293800ae0cf6002b83b7800ae0f7a002b832b800ae0caa002b8322800ae0c86002b82ff800ae165a002b81cf800ae0aba002b81de800ae0fb6002b8313800ae0136002b834a800ae060a002b8470800ae0056014781e28051e0ae20147809d8051e02260147848e8051e1482014783b08051e07b60147831d8051e0c720147831e8051e029a014784ba8051e16be014781378051e0ece014781f28051e07c6014781708051e0e7a014782f08051e05fa014781e88051e033e014780fc807a2005706950015c2384005703e10015c047c0057063f0015c1904005706770015c1a14005706570015c1954005706430015c293c0057055d0015c00ac028f076100a3c0534028f097500a3c1a7c028f01f700a3c06b4028f072b00a3c200c028f080500a3c04dc028f011300a3c2a24028f017b00a3c1fec028f018300cf404de07c2013781ee804de062e013784ec804de1482013783c5804de07b601378556804de03d2013780c181fea005708e10015c189c0057096d0015c25bc0057063f0015c1904005706770015c1ecc005706590015c1954005706430015c2474005706f90015c044c0057017b0015c00ac026f0b45009bc2c24026f0775009bc0e3c0551002b831f800ae0c82002b833b800ae0226002b8313800ae023e002b81c9800ae0f66002b8322800ae0bfe) (ReplayFast.packedGroup 0 0xae00d6002b84b6800ae12e2002b81f0800ae0036002b8342800ae0fb2))))
def a6 : List (Nat × Nat) := [(21,0xe006b033c0b40560268088040011), (22,0x70035819e056026808804001e), (53,0x100070035819e0560268088040011), (77,0x38b99202020f107281840b4056028013404001f), (137,0x3a083f01ca07c), (155,0x76b3a11c5c2fc10107f03f41e80ec07503981b609d03f81c40bc03e), (168,0x1c5cbf010007a03c81d80ea073036c10007f03881840b805002680c004001f), (176,0xe82100072836c13a07c)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2b8015801ae14a6006b8499801ae00d6009b81f08026e12da009b804d8031e0b0600c781e18031e026200c780a48031e100a00c783518031e0bde00c782f58031e0be200c784ff8031e04e200c785468031e08ba00c785008031e063e00c784ac8031e0fce00c784b08031e13b200c784ba8031e0d2a00c782488031e023a00c7805b8031e115e00c784ad8031e02e60912804dc1e8c0137006b004dc25b4013703e1004dc157c01370a53004dc24cc01370685004dc1f6401370787004dc18fc01370641004dc14ac0137052d004dc19dc0137055b004dc293c01370783004dc149c0137067b004dc1dbc013707bd004dc1ecc01370657004dc195401370645004dc190c0137039f004dc1574013707db004dc189c0137009b0063c1a54018f00c7006cc0f1401b3013b006cc044c01b3091d006cc290401b30761006cc0f6c01b3063d006cc053401b30975006cc09bc01b3020f006cc086c01b3073d006cc1dd401b30091006cc1d9c01b30ab7006cc2c9401b301f900f44031e0caa00c7832c8031e0f7a00c783d98031e0f4600c782af8031e14a600c783138031e013600c7834a8031e016e00c7808e8031e07c200c7831f8031e0c8200c7833b8031e0d0a00c7832b8031e0c8600c782ae8031e018e00d983b080366029a00d984ba803660d3e00d980fb80366035a00d9839580366100600d9840280366026e00d9808980366151200d980bd803660ff600d980c18067a018f06550063c1964018f07bd0063c1ecc018f07a30063c157c018f0a530063c1a54018f00b70063c0474018f06270063c25b4018f096f0063c25ac018f03e10063c18fc018f06410063c19dc018f06450063c190c018f091d0063c247c018f01130063c05ec018f00c7006cc1cf401b30091006cc1d9c01b30b0b006cc06b401b301e3006cc067c01b30b69006cc200c164d00c7831f8031e0c8200c7833b8031e022600c7832a8031e0cb200c783de8031e0f6600c7834a8031e016e00c783138031e0d1e00c784998031e0c8600c781cf8031e041e00c781308031e0cfe00c781178031e04e600c784888031e15f600c7806380366033600d980cf8036601fa00d982db803660c7e00d98320803660cee00d98089803660c8600d9806c8051e02ae014780f18051e16d2014780ec8051e1006014782df81fea01fb07bd007ec26c401fb093b007ec1de401fb0acf03da403660c7e00d98320803660cee00d98089803660c8600d9806c803f614f200fd8288803f603c200fd80e08244a01b30677006cc200c01b30805006cc1fec01b3078b006cc16fc01b301c1006cc2ad401b301e104894031e035a00c780f28031e02ae00c785b48031e03ae00c784028031e0f1600c780d78031e025e00c783bb8031e046e0816804dc1a3c01370933004dc191401370a49004dc026c018f020f0063c0444018f073d0063c02440ecd006b82af801ae14a6006b8499801ae0d0a006b83ec801ae0f0e006b82ad801ae149e006b83c1801ae0a4e006b833d801ae0ede006b83de801ae0f66006b8295801ae0a5a006b832c801ae0caa006b8322801ae0c86006b8320801ae0c7e006b81de801ae1652006b81e9801ae023a006b84c4801ae016e006b80358031e0b0600c781e18031e026200c780a48031e100600c783518031e16f200c7834f8031e13fe00c781c78031e035a00c7822e8031e02fa00c7842a8031e033600c780cf8031e01fa00c782db81fea00d706550035c196400d7055b0035c293c00d707830035c149c00d7067b0035c1dbc00d707bd0035c1ecc00d7055f0035c294c00d70b290035c02dc00d709890035c047400d7063f0035c190400d706850035c1f6400d7052b0035c14b400d706770035c195c00d706430035c157400d707db0035c058400d7013b0035c05ec00d701510035c01ac0ec100b781d7802de120e00b783ba802de126e00b7810d80aa200d7063f0035c190400d706770035c058400d703dd0035c294c00d706270035c1a3c00d70b290035c262400d703d30035c1ef400d707b30035c190c00d706f90035c01ac016f0091005bc1d9c016f0b0b005bc2bb4016f01ad005bc078c016f07b5005bc2da4016f09b9005bc2484016f0351005bc0acc016f0803005bc0a14016f0b27005bc1eb4016f08f900cf4024607ca0091817080f8a00d706270035c294c00d70b290035c1ef400d707b30035c191400d7073d0035c01ac012309390048c2a6c0f69006b8313801ae0d1e006b8322801ae0e7a006b8130801ae071a006b82ff801ae0e96006b8107801ae041a006b81d4801ae07ba006b8594801ae1266006b83de801ae0f66006b803580246076e009184be80246133e0091849a80246126e009184d080246045e009183bc802460eea009183bb8024615f6009184d8802460e12009181ed80246156a009180f08024603be009180ee8024612260091806c80246018e00a88035c189c00d7068f0035c191400d7073d0035c098400d7038d0035c17fc00d7074b0035c083c00d7020d0035c0ea400d703df0035c2ca400d703d30035c24cc00d707b30035c0e7c00d7026f0035c18d400d7006b0048c25fc012309d50048c275c012309b90048c0e04012307750048c1eb4012307b50048c0f44012309110048c24ec0123019f0048c06ac012301a90048c069c012309130048c02dc012300910054401ae0752006b8322801ae0c82006b8117801ae0cfe006b857d801ae0756006b8384801ae1236006b849080a9a0057002d0015c006c005706850015c1f64005707870015c14ac0057052d0015c156c00570a4f0015c1e0c005705270015c2954005707a30015c1914005706430015c19040057063f0015c2cb40057039f0015c157c005703bd0015c047c0057006b0015c0f84005709710015c25b40057002b00a3c0f0c028f013100a3c0524028f06a300a3c2de4028f069f00a3c17bc028f05cd00a3c1744028f05eb00a3c0e3c028f016300a3c09c4028f0b8b00a3c0c7c028f076700a3c2584028f03e300a3c2b1c0d29) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x9b83d48026e0f4e009b80638026e130a009b804d80476126200d984c2803660d8e00d9813c8036604f600d9853680366047600d9840c819ca018f08950063c226c0e19009b83de8026e0f66009b83d48026e0f4e009b83e08026e0e92009b82fa8026e0ce6009b82fc8026e0592009b811d820620023038b0008c159c0021006b82c2801ae0b0208a08016c193c005b064b0387400ae0036002b831f800ae0c82002b8342800ae0fb2002b8295800ae0a5a002b833b800ae0ab6002b8527800ae0f06002b8293800ae0cf6002b83b7800ae0f7a002b83d9800ae14aa002b83d1800ae0cb2002b832b800ae0caa002b8322800ae0c86002b8596800ae073e002b82af800ae077a002b83c3800ae005a) (ReplayFast.packedGroup 2 0x11d81d2804760ca2011d8327804760c96011d8322804760d06011d834080476165a011d843e804760a4e011d829480476023a013782bc804de0ac201378385804de1516052a808ec2bf4023b07d5008ec160c023b052b008ec200c023b052d008ec22ac023b05a503fd4026e0f7a009b83e08026e0f66))))
def a7 : List (Nat × Nat) := [(8,0x42008e02800c002400c004), (21,0x3801ac0cf02b0134044020), (22,0xe7c0a3), (53,0xdd8013), (72,0x71c19e087), (77,0xc900de06782e013a08601b0078030012), (91,0x17e01d80a404e82440e2031), (99,0x2e8027803c012), (108,0x5a806f033c16e0a004f826803c018), (126,0x32403b817c0b0047022c07e01f), (142,0x19cc38e0d4051827009e048)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x98d007cc263c01f30927007cc03e4023f0811008fc204c023f07a3008fc1c340fd900f98313803e60e7a00f982af803e60b0200f9808f803e6101e00f98386803e60eda00f983f6803e6103600f9807c805be0ece016f81f2805be01ea03e2807cc007401f3055f007cc1db401f30001007cc15dc01f3061b007cc1f1401f30771007cc1f3c01f3039b007cc157401f30625007cc15fc01f30803007cc045401f3071d007cc03c401f30039007cc20fc01f30057007cc042c01f30163007cc068c01f301a1007cc1e2401f30787007cc1f5401f30527007cc19ec01f3016f007cc0f4c01f308e1007cc2c7c01f3017b007cc03e402ef017700cfc0424033f019f00d2c162c034b09e3002a405ee0fbe017b8401805ee110a017b83fc805ee0b760a5880b7c189402df055d00b7c2d9c02df03bd00b7c186c02df0aef00b7c228c02df056b05ad4047e0f4e011f82bb8047e0c36011f83e28047e0ee2011f83e78047e0aba011f81de8047e0c4a011f82bf8047e1006011f83d18047e103a011f83f68047e003a011f82a98047e0aa2011f82d58047e0b5a011f80c88047e027a011f808f805be0342016f80d2805be0ece016f80a5805be148a016f80d4805be0ee6016f8442805be112e016f8295805be100a016f83ea805be0a4e016f83e4805be0a4a016f83e1805be02de017b8404805ee0df6017b85ad805ee079e089c80b7c04f402df01a900b7c06b402df016f00bdc058c02f7011f00bdc007402f7062500bdc0f4c02f7098900bdc2b5402f708e100bdc2d1402f706b300bdc067402f7069900bdc2db402f703cb00bdc0e2c02f7000b00bdc0f3c02f7017b00d5c2bd4035707e500d5c0a440357028f00d5c29a40357028300d5c0f54035704b700d5c0a04035707b700d5c255c03570953038c406a614ee01a985a2806a60cfa04b880d2c16b4034b05ab00d2c1554034b03bd00d2c1b0c034b0a6b00d2c1f2c034b073f00d2c149c034b064100d2c1f54034b07fb00d2c14b40a5501a1809e80686025601a180c28068602be01a183b3806860b2603e280c8c16b4032305ab00c8c1e24032304bf04424061e0652018780108061e00de018783d28061e0742018781cd8061e0aba018782af8061e077a018782c08061e0c4e018783128061e0c360187830f8061e0c8a018782fa8061e0ce6018782e98061e0c96018782fc8061e15160187839f8061e0ee60187840e8061e14d6018784468061e128e018783b38061e012e018784098061e003a018785268061e022a018780b38061e02c6018780c28061e0f12018780c3806460602019184938064616e60191831a806460eba0191813c8064604f6019181998064605f601918572806460c120191838480646076201918548806460ce2019181e98064606aa0191846a80b1a02cf0a6b00b3c1d9c02cf05f300b3c17dc02cf05f500b3c290c02cf08b900b3c00e402cf0ad500b3c1a5c02cf038b00b3c2cc402cf03af00b3c231c02cf04b500b3c0cfc0525009783b58025e0a62076c8037c0e8400df02230037c264404f1002183d2800860652002181d0800860736002182ae800860abe002181de800860c4a002182bf800861006002182c0800860c4e0021830d800860c3e002181ce8008604ca0021831e800860c6e00218133800860e7a00218322800860bea00218339800860c9600218327800860bf200218545800860e7e002183b980086103a0021853580086111a002184a3800860ece0021840280086030e002180958008602960021808880086027a002180c2800860042006f800c801be0ed6006f840a801be01e2006f8022801be10b6006f81eb801be008e006f83fd801be01f2006f80378025e071e0097800e8025e1026009781118025e1322009783a88025e0e46009781178025e15ca0097846a80b1a00df01670037c0ef400df0aa90037c01bc012f0855004bc279c012f09e9004bc0f3c1595001980b380066077a0019800c8025e01f6009780378025e10aa009784f38025e13d2009784f58025e079e0aca8023c0f5c008f01b70023c06e4008f0b410023c2cfc008f091f01c140086030a002180a5800860256002184a380086008e002180108025e10ea0097834d8025e037a085a8010c06b4004301f70010c04f4004301110010c052c0043088d0010c17cc004305f70010c193c0043064b0010c0ef4004300f90010c0634004303df0010c22fc00430b310010c2624004301770010c2c9c004308550010c23140043019f0010c06840043038f0010c0084012f001d004bc0ebc012f009700c8c0f2c0323067500c8c269414fd018d83f38063612e6018d84bc80636032206e280c3c1914030f073f00c3c1e24030f030100c3c249c030f0b73019a4051e028e0187843e8061e0a4e018782948061e0fb6018782bc8061e0f06018783008061e0bfa07cc80a3c293c028f0b2d00a3c18ac028f05ab00a3c190c028f064d00a3406160792018584a1806160256018580a58061602220185809e8057a030709ed0528405fe0aee017f82be805fe10fa017f8293805fe0fae017f8300805fe0bfa07cc80bec051402fb013500af405e60c02017983b4805e60f96017983e6805e60efa017983408293a02eb076900bac15dc02eb068100bac229c0efd014780a3805d60af2017582ad805d60fb60175843e805d60a52052680abc1da402af03e500abc17fc02af063f0302405460f9601518293805460faa0151857e805460a56015182c1805460a5a01518401805460fea01518301805460c82015183e6805460ff6015182d682cb20293076900a4c0f94029303e300a4c0b8c029303bf00a4c18840293061900a4c1f140293055900a4c155c029306db00a4c03bc0293077f00a4c1df4029307d500a4c2bf40293067b00a4c14ac0293058300a4c200c0fe9014783e28051e0ee2014783c18051e0fb2014782938051e0a560147843e8051e0aba014785968051e0b5a07fc809bc1944026f0645009bc1dfc026f04bd009bc12ec026f0a8b009bc14ac0fa9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x76480c7c262402f5018784048061e02ee018783c48061e02f6018784b98061e166e018782878061e0fba077280bdc056402f701730489405de0a5a017783ef805de0b46017782d28225a02df073700b7c25d402df09f900b7c07bc00f1011f80888047e0abe011f83808047e031e011f84628047e0ad60108807cc0f5c01f3057f007cc06e401f301b3007cc1fcc01f30365007cc1e2c100900f581f2803d601ea03e28010c0ca4004303a10010c15dc0043061b0010c1f14004307710010c1f3c0043039b0010c1604004306270010c18940043061f0010c1e9c004307a50010c008401f3006f007cc061c01f30a6d007cc2b6c01f30275007cc09e401f30399007cc2b9401f308db007cc0e8c01f3) (ReplayFast.packedGroup 2 0xd4c1e8c035303a300d4c273c035308eb00d4c1cc40353081100d4c264c102d01a5826180696131e01a584c080696129601a5849d8069601fa01a582738069609ba01a5839e80696051202b280d1c0f64034701c500d1c070c0347059700d1c26a400f1019f80888067e022e))))
def a8 : List (Nat × Nat) := [(12,0xb082e814609c02e014009e04d010007403400b), (16,0x19ccba00db06782f813e09c043015c09a019), (35,0x3a083e81bc0be05181dc0ce057), (55,0x1bc0cf05f027c134091), (75,0x2aa022810c004), (122,0x71c0ae007), (124,0xe2e10007903a01cc0d805c01fc0ee057), (143,0x2aa05381e007103081780b804f026811805e020), (155,0x69b06a033814604e), (163,0x33983981b40d604e02480ac048), (164,0x339835c19c049), (168,0x19cc1e40e606a032013806603201580a8048), (171,0x72835819c086), (179,0x3a0844019e0c905f028c120050010004401c00c), (183,0x2aa02780fe07603701840bc04f010007c02c004), (186,0x34d83cc19c057), (187,0x1d00e060e4), (188,0x67306a8338190048), (189,0x38010006102f01600a003e01e00e0060020), (190,0x16007001840b6058028013c04001d), (191,0x67306d015c098048), (193,0x6d0358146034), (194,0x5800c2057027813403a019), (195,0x37683f81e40f007203800e407002f01600a003e01e00e0060020), (198,0x3b585f81fc06b030815c09e037), (199,0x3800e206102f01600a003e01e00e0060020), (200,0xe846ed07001900c0023), (207,0x34d01840a204f), (208,0x16007001840ae050026808003a019), (209,0x17808f027810007903a01a00bc05802b808003e00e), (210,0x19201fc0f0077028412408e03f01c007e01f), (212,0xb4c0a104f02480c205e02b814007c031017807c02400e)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa381dc8028e12d600a382c08028e0da200a382618028e098200a383de8028e0f6600a383d48028e0fda00a383d18028e101e00a381df8028e0c5600a381f38028e0ed600a3834e8028e0b9600a381328028e01ea00a380478028e009e00a383b38028e035600a383af8028e01e200a3805d8028e108200a385598028e000a00a384738028e0f8e00a382838028e0ea60aaa8046c238c011b05810046c1b44011b04c30046c1304011b05770046c140c011b06950046c143c011b051b0046c15fc011b07e70046c202c011b07dd0046c1dcc011b07cf0046c1dc4011b07c50046c1dbc011b07bd0046c1ecc011b07a90046c1fb4011b07a30046c203c011b03e70046c14c4011b076d0046c0244011b07670046c1d7c011b008d0051c0184014704ed0051c24bc014704dd0051c06541169008d82bb802360a06008d834a802360a1e008d828d802360afe008d83f3802361016008d83ee802360ee6008d83e7802360ee2008d81f3802360b02008d8368802360986008d8260802360f8a008d83b7802360f7a008d83d9802360f52008d83f6802360f46008d8407802360a62008d83b6802360122008d83b3802360ebe008d8471802360742008d84bf802360772008d803b8023600f6008d845a8023609ba008d80468028e0eae00a383578028e136e00a38051803ee098a00fb83e0803ee050a00fb8026803ee056e00fb81d4803ea020b03a10082c1604020b038f0082c1524020b01bd0082c1d7c020b08e30082c005c020b007b0082c1d94020b010d0082c03a40211007781f3801de0b0200778368801de098600778260801de0aee00778281801de0d2a00778287801de0a36007782bf801de0fce00778405801de0fba007783b9801de0f9e007783b8801de0f8a007783b7801de0f7a007783d9801de0f52007783f6801de0f4600778407801de0a62007783b6801de0122007783b3801de071a007781d0801de12fe007784b5801de077e00778315801de07a200778082801de020e007780ca801de09ba00778046801de0eae007784db801de014600778262801de0f8200778142801de009a0077815b801de00ee01bf842c806fe075201bf8423806fe071e01bf80de806fe002601bf800b806fe103601bf83b2806fe16ba01bf80938141a037b098100dec25fc037b0af70408403ee021a00fb81f3803ee0b0200fb8368803ee098600fb8260803ee0aee00fb8281803ee0d2a00fb8287803ee0a3600fb82bf803ee0fce00fb8405803ee0fba00fb83b9803ee0f9e00fb83b8803ee0f8a00fb83b7803ee0f7a00fb83d9803ee0f5200fb83f6803ee0f4600fb8407803ee0a6200fb83b6803ee012200fb83b3803ee130200fb84b5803ee077e00fb8315803ee037a00fb8323803ee0fe200fb834d803ee10b200fb8084803ee01f601bf83b2806fe0ef601bf8093806fe0a0e01bf8190806fe0ea606a680dec05a4037b010d00dec0f9c037b058100dec1b44037b04c300dec1304037b057700dec140c037b069500dec143c037b051b00dec15fc037b07e700dec202c037b07dd00dec1dcc037b07cf00dec1dc4037b07c500dec1dbc037b07bd00dec1ecc037b07a900dec1fb4037b07a300dec203c037b053100dec1db4037b009100dec1d9c037b038d00dec0efc037b062b00dec194c037b07f700dec0b7c037b010300dec2a4c037b084700dec0424037b050700dec03a4037b058d00dec234c037b076500dec15cc02bd008d826e802360146008d81f3802360b02008d8368802360986008d8260802360aee008d8281802360d2a008d8287802360a36008d82bf802360fce008d8405802360fba008d83b9802360f9e008d83b8802360f8a008d83b7802360f7a008d83d9802360f52008d83f6802360f46008d8407802360a62008d83b6802360122008d83b3802361306008d825780236136e008d83e080236009a008d84978023609da008d80308023600ee008d80b480236021a008d81c68023612fe008d84b5802360d5e008d83ab80236077e008d8315802361206008d80dc80236074e008d8046806f6056e01bd83f8806f6075201bd8323806f605be01bd83fb806f6152601bd8081806f60a0e01bd8423806f6033e01bd8469806f6037a01bf8084806fe01d201bf82c6806fe0eca01bf82b98057a037b019f00dec05a4037b00df00dec0efc037b010700dec16fc037b085900dec0354037b012700dec2794037b076500dec15cc02b500a381f38028e0b0200a383688028e098600a382608028e0aee00a382818028e0d2a00a382878028e0a3600a382bf8028e0fce00a384058028e0fba00a383b98028e0f9e00a383b88028e0f8a00a383b78028e0f7a00a383d98028e0f5200a383f68028e0f4600a384078028e0a6200a383b68028e012200a383b38028e130600a382578028e136e00a383e08028e009a00a384978028e09da00a380308028e00ee00a380b48028e021a00a3806f8028e12d600a381df8028e0c5600a382c78028e0b2a00a380de8028e0fe200a383238028e05be00a383fb8028e152600a380818028e014601bf8283806fe033e01bf8469806fe02b201bf8084806fe13ca01bf82df80352037303a100dcc01340373006100dcc0334037300d3003b406de0d4e01b78199806de0c0e073e80d9c0654036703e700d9c1c04036703ad00d9c130c036704c100d9c1f140367076f00d9c1ef4036707b300d9c1ea4036707ed00d9c067c036703a300d9c0f240367093100d9c26540367099100d9c206c0367081700d9c10440367012b00d9c23ac0367071700d9c015c036700bb00d9c042c0367016300d9c06840367015900d9c1d94036709af00d9c278c036700e900d9c0034036701ab00d9c02cc0367010900d9c01540367054d00d9c14fc0d3900a1838080286014201b382e2806ce0d3a01b3807880422035b00bf00d6c043c035b007900d6c1c9c00f5019580c980656032a01ad83fb806b60c8e07f080d5c0eb4035700b900d5c02c4035705c100d5c0654035707f700d5c191c0fe1) (ReplayFast.packedGroup 3 0xaff00e0c22dc0383015f00e0c2794038304dd00e0c163403830a6500e0c06540383010900e0c028c0383054d0059406fe130201bf81dc806fe12d601bf8281806fe0a3601bf8368806fe0d2a01bf8283806fe064201bf83a9806fe16ba01bf8441806fe0d4e01bf819a806fe0d5201bf840d806fe0a3e01bf839f806fe0eba01bf8186806fe13ce01bf828e806fe102e01bf847a806fe12920912807dc140c01f7051b007dc1a5401f708e7007dc23a401f70507007dc2d74103500a382578028e130600a3826e8028e11d600a382bb8028e0a0600a3834a8028e0a1e00a3828d8028e0afe00a383f38028e101600a383ee8028e0ee600a383e78028e0ee200a383e28028e0ede00a384c28028e0f82))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x51900e0c1f9c0383080b00e0c1f740383077300e0c1f3c0383077100e0c1f140383076f00e0c1ef4038307b300e0c1ea4038307ed00e0c206c038303c900e0c2604038303b900e0c235c0383049900e0c1b44038307a300e0c203c038303e700e0c17ec03830a6b00e0c1dec0383076700e0c04440383001d00e0c04f40383014b00e0c1c740383) (ReplayFast.packedGroup 0 0xe0c130c038304c100e0c14040383050300e0c1a540383050f00e0c146c0383))))
def a9 : List (Nat × Nat) := [(59,0x1fc0f006782fc0fc07003781780ae03e00f806801c00b), (70,0xfe078033c17e07e03801780ae01f008803801800b), (80,0x155029c06e03581780ae05002780bc056004), (81,0x7f03c019e0bf03f01c00ae01e008803801800a), (125,0xb4c10007f03c01b60cf03f01c0042011), (130,0xd3457e072035019e0bf05102480dc05e02b813c07c01f00d003801a00b), (202,0x39f01bc09e02f), (213,0x39f04b809e03e01800bc04c00e), (214,0x55409782780dc05e02b814009e03e010007c01c004), (217,0xe7c69a2aa03f81e00a104f81f80e006102f015c09e02f), (219,0x2000e407083781b60d4068031c140060), (220,0x5b01d80bc05701f00ec070037013007c01c00b), (222,0xafc0e406a033c17e0a20490230024010), (223,0x2d305001fc0f006d833c17e07e0380180060020), (224,0x2c014e09704782380fe078033c1920bf04e01f80e006102b80c0040011)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x778009801de003a0077834e801de000a07648039c0f9c00e705010039c140c00e706950039c143c00e7051b0039c146400e707e70039c202c00e707dd0039c1dcc00e707cf0039c1dc400e7075f0039c126400e706d10039c130c00e704c10039c1f1400e7076f0039c1ef400e707b30039c1ea400e707ed0039c1e8c00e7080f0039c01b400e70ab30039c0e3c00e7061f0039c1f4400e7071d0039c260400e7097d0039c25ac00e708930039c1da400e7039f0039c2d7400e705070039c052c00e70073003bc12bc00ef025d003bc037400ef026f003bc05b400ef03c5003bc0c5c00ef0735003bc23bc0a3d0073834a801ce0a1e0073828d801ce0a32007383f3801ce1016007383ee801ce0ee60073830f801ce0fa200738281801ce12d6007381f3801ce0a02007383e7801ce0ee20073824c801ce0da200738261801ce0982007383e2801ce0ede007383de801ce0f66007383d4801ce0fda007383d1801ce101e00738449801ce0ed2007385ae801ce0a0e007380a5801ce073e007383af801ce00da00738559801ce071e0073838e801ce1302007384be801ce077200738039801de04de007781ce801de04c2007783b5801de00ee01048039c1a5400e7050f0039c146c00e705190039c1f9c00e7080b0039c1f7400e707730039c187c00e707d10039c140c00e703e70039c140400e707cf0039c1dc400e704990039c1b4400e704c30039c130400e707c50039c1dbc00e707bd0039c1ecc00e707a90039c1fb400e707a30039c203c00e708930039c1da400e70b5d0039c141c00e7014b0039c1d7c00e70ab30039c0f1400e703170039c0c5400e7051f0039c1dec00e708ef0039c1bdc00e700170039c1a7c00e7016905a5401b60d2a006d8287801b60a36006d828c801b60fce006d8405801b60fba006d83b9801b60c3e006d83e8801b607ce006d824c801b60da2006d8261801b60982006d8280801b60a06006d83e7801b60ee2006d83e2801b60ede006d83de801b60f66006d83d4801b60fda006d83d1801b6101e006d838e801b60ebe006d81dc801b612d6006d8449801b60ed2006d8040801b601c6006d805d801b602c6006d8036801ce037e007385ae801ce0296007380398028e014600ed83bd803b601ba00ed8447803b60b2200ed8025803b602be00ed834e803b60ae6008c806ec260401bb03b9006ec0f9c01bb0501006ec140c01bb0695006ec143c01bb051b006ec146401bb07e7006ec202c01bb07dd006ec1dcc01bb07cf006ec1dc401bb0499006ec1b4401bb04c3006ec130401bb07c5006ec1dbc01bb07bd006ec1ecc01bb07a9006ec1fb401bb07a3006ec203c01bb0893006ec1da401bb04af006ec28c401bb0983006ec24b401bb0985006ec065401bb04ed006ec1a240f8100a381dc8028e07ce00a3824c8028e0da200a382618028e098200a382808028e0a0600a3834a8028e0a1e00a3828d8028e0a3200a383f38028e101600a383ee8028e0ee600a383e78028e0ee200a383e28028e0ede00a383de8028e0f6600a383d48028e0fda00a383d18028e101e00a3838e8028e010200a384498028e0ed200a380368028e0c3e00a383e88028e01c600a380df8028e029600a380398028e12d600a385ae8028e073e00a380b18028e021600a380558028e078600a383af8028e130200a384be8028e0bf600a381de8028e062a00a383e38028e024e00a380748028e02b200a380af8028e13ca00a384778028e028200a3828f8028e030200a381378028e071e00a381108028e0c2e00a3810b8028e09a200a381bd8028e0ed600a381b88028e011a00a3843c8028e0fee00a385188028e032601088039c0e7400e7025d0039c01ec095d006d8261801b60982006d8280801b60a06006d834a801b60a1e006d828d801b60a32006d83f3801b61016006d83ee801b60ee6006d83e7801b60ee2006d83e2801b60ede006d83de801b60f66006d83d4801b60fda006d8071801b6037e006d81e4801b602c6006d8085801b601ba006d805d801b600e6006d8040801b60c3e006d83e8801b60786006d81c9801b61302006d84bf801b612fa006d81dc801b612d6006d824c801b60da2006d83d1801b6101e006d81f3801b61036006d80e0801b60e7e006d83e3801b605d6006d8090801b6024e006d806b801b60ece006d80a5801b60e3a006d851b801b614ea006d80af801b602b2006d81e2801b6027e006d84f2801b601da006d828f801b60146006d8309801b60c22006d8519801b600da01c380098070e055601c381bd8070e112201c383b58070e075201c3814d8070e07b600d48076c0e4c01db04c10076c130c01db05010076c140c01db06950076c143c01db051b0076c146401db07e70076c202c01db07dd0076c1dcc01db07cf0076c1dc401db07c50076c1dbc01db07bd0076c1ecc01db07a90076c1fb401db081b0076c0f9c01db09810076c25ac01db061f0076c1f4401db00810076c01cc01db00bb0076c042c01db01630076c038c01db01bf0076c070401db07c70076c035c01db07670076c29d401db073f0076c0bac01db03bd0076c23bc01db051f0076c0c4c01db00a30076c0d1c01db038f01774035e07ca00d7807680f8a014705030051c1a540147050f0051c146c014705190051c1f9c0147080b0051c1f74014707730051c187c014707d10051c0204014700730051c02ec0147010b0051c058c014704c30051c1304014705010051c1f3c014707710051c1f140147076f0051c1ef4014707b30051c1ea4014707ed0051c038c014701bf0051c07040147073f0051c23bc0147051f0051c0c4c014708070051c23dc014707eb0051c0bac0147081b0051c0374014703c30051c0e4c014709810051c25f4014703b90051c25ac014704990051c1b44014707a30051c203c014703e70051c052c0147071d0051c29d401470a330051c0d1c014704af0051c028c01af0891006bc0dec01af0a35006bc24b401af0985006bc017c01af03db006bc139401af07c1006bc030c01ad) (ReplayFast.packedGroup 3 0x7783d4801de0fda007783d1801de101e007781f3801de10360077802d801de00e600778046801de007200778038801de0ed60077834e801de0716007781cb801de0b9600778000801de048e0077812b8205a00e7097f0039c25f400e7038f0039c004c00e7001d0039c1dac00e7077b0039c1aac00e702970039c194c00e70287015b401b607ce006d824c801b60da2006d8261801b60982006d8280801b60a06006d834a801b60a1e006d828d801b60a32006d83f3801b61016006d83ee801b60ee6006d83e7801b60ee2006d83e2801b60ede006d83de801b60f66006d83d4801b60fda006d83d1801b6101e006d838e801b60ebe006d81c9801b600da00738559801ce006a00738039801de1036))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x77828d801de0a32007783f3801de1016007783ee801de0ee6007783e8801de0a0200778281801de0f9e007783b8801de0f8a007783b7801de136e007783e0801de009a0077803c801de010a00778040801de125e00778276801de098600778357801de0da2007783ab801de0726007784c0801de11ae0077824c801de0982007783de801de0f66) (ReplayFast.packedGroup 0 0x77826e801de130600778257801de07720077834a801de0a1e))))
def a10 : List (Nat × Nat) := [(54,0x1fc0f006d82fc0fc07002780c0040011), (57,0x34d15501e40ee07202fc15e0ad054828811c02e00e804401a004), (59,0xfe078035819e0bf05682a413807e03801780a003c017008002200e), (107,0x71c0ae049)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xed8517803b6003e00ed8174803b6052200ed8127803b604d600ed8268803b605e200ed8396803b6057e00ed8143803b6047a00ed8106803b6053602d6806fc126401bf06d1006fc130c01bf04c1006fc140401bf0503006fc1a5401bf050f006fc146c01bf0519006fc1f9c01bf080b006fc1f7401bf0773006fc1f3c01bf0771006fc1f1401bf076f006fc1ef401bf07b3006fc1ea401bf07ed006fc1e8c01bf080f006fc0f9c01bf038d006fc1a7401bf077b006fc1e1401bf0507006fc04c401bf0085006fc01dc01bf0767006fc051401bf08e7006fc03dc01bf081b006fc01cc01bf071d006fc1d7c01bf0393006fc260401bf097f006fc25f401bf0647006fc1fc401bf00f3006fc037401bf0ab3006fc00d401bf038f006fc007c01bf0537006fc134401bf00df0076c0a7c01db026f0076c0aac01db0345018f4037e09a200df83688037e098600df81f38037e093200df828d8037e0a3200df83f38037e101600df82808037e0a0600df834a8037e0a1e00df83ee8037e0ee600df83e78037e0ee200df83e28037e0ede00df83de8037e0f6600df83d48037e010a00df803b8037e0ece00df80a28037e11ce00df82608037e0fda00df83d18037e101e00df838e8037e0ebe00df84bf8037e12fa00df81ce8037e0bd200df812c8037e055600df84598037e068a00df80b48037e119e051e806ec0f9c01bb0499006ec1b4401bb04c3006ec130401bb0501006ec140c01bb0695006ec143c01bb051b006ec146401bb07e7006ec202c01bb07dd006ec1dcc01bb07cf006ec1dc401bb07c5006ec1dbc01bb07bd006ec1ecc01bb07a9006ec1fb401bb07a3006ec203c01bb0085006ec01dc01bb0767006ec1c7401bb075f006ec020401bb010b006ec042401bb0195006ec137401bb092f006ec260c01bb04ed006ec2df4095d00a382618028e098200a382808028e0a0600a3834a8028e0a1e00a3828d8028e0a3200a383f38028e101600a383ee8028e0ee600a383e78028e0ee200a383e28028e0ede00a383de8028e0f6600a383d48028e0fda00a3840d8028e0da200a381f38028e093200a380428028e00ee00a383b38028e028a00a384738028e00e600a383d18028e101e00a3838e8028e0ebe00a381c98028e0eda00a3839e8028e130200a384be8028e077200a382fd8028e042e00a383e38028e000a00a3801a8028e010200a380b18028e014600dd813780376073a00dd812c8037600f604ae8051c1b44014704c30051c0f9c014704990051c146c014705190051c1f9c0147080b0051c1404014705030051c1a540147050f0051c1f74014707730051c1f3c014707710051c1f140147076f0051c1ef4014707b30051c1ea4014700850051c01dc014707670051c0f140147031d0051c233c0a3d008d84c08023612fe008d84be8023612d6008d83e2802360ede008d83de802360f66008d81cf8023614ea008d8582802360ef6008d810c81aaa00ef06c3003bc024400ef08b103f8401ce11d60073826e801ce130600738257801ce125e00738276801ce0d2a00738261801ce07ce0073828d801ce0a0200738281801ce0a1e0073828c801ce0fce00738405801ce0fba007383b9801ce0f9e007383b8801ce093200738368801ce0982007383e2801ce0ede007383de801ce0f66007383d4801ce0fda007383d1801ce101e00738486801ce09a200738480801ce098a00738042801ce0eae00738357801ce00ee0073840d801ce00e6008d84e1802361302008d84b5802360e3a008d8036802361102008d8541802360c56008d83c2802360272008d809a802360a3e008d8283802360646008d83a98220a010b04990042c1b44010b04c30042c1304010b05010042c140c010b06950042c143c010b051b0042c1464010b07e70042c202c010b07dd0042c1dcc010b07cf0042c1dc4010b07c50042c1dbc010b07bd0042c1ecc010b07a90042c1fb4010b07a30042c203c010b03e70042c1da4010b0893027e401de0a0200778281801de0d2a00778287801de0a360077828c801de0fce00778405801de0fba007783b9801de0f9e007783b8801de0f8a007783b7801de0f7a007783d9801de0f520077824c801de07ce00778261801de0da20077803b802160ece008583618021601220085845881fc200ef09c3003bc260400ef096b003bc140c00ef051b003bc1b4400ef0695003bc01b400ef062b003bc01dc010b03c90042c0c8c010b0a5b0042c1d1c010b0319039f401de07ce00778475801de09ba007784c1801de095e00778280801de0a060077834a801de0a1e0077828d801de0a32007783f3801de1016007783ee801de0ee6007783e7801de0ee2007783e2801de0ede007784db801de0f8200778497801de09da007784e1801de0da200778261801de0982007783de801de0f66007783d4801de0fda007783d1801de093200778407801de0e3a007781dc801de110200778597801de02d20077806f801de00da007783c2801de00ca00778486801de09a2007784e9801de139e007784bf801de12fa00778283801de0e6a00778099801de0262007782cc801de0a3e007783bd801de01aa007781a3801de0442007781d480aaa00db03e70036c126400db06d10036c130c00db04c10036c140400db05030036c1a5400db050f0036c146c00db05190036c1f9c00db080b0036c1f7400db07730036c1f3c00db07710036c1f1400db076f0036c1ef400db07b30036c1ea400db07ed0036c1e8c00db080f0036c1c7400db075f0036c25fc00db03b90036c25ac00db08d70036c224c00db07690036c201c00db061f0036c1f4400db006d003bc273c00ef09d1003bc274c00ef08eb003bc243400ef0901003bc137400ef04d1003bc131400ef09b7003bc260c00ef07c1003bc12bc00ef004d003bc220400ef0079003bc034c00ef0169003bc01dc010b0b5d0042c141c010b07310042c1a84010b08170042c163c010b01270042c04a4010b00cd0042c1f1c010b07eb0042c0e9c010b02090042c0d040521) (ReplayFast.packedGroup 3 0x4af0082c260c09b900ed828d803b60d2a00ed8261803b60da200ed81f3803b6093200ed828c803b60fce00ed8405803b60a0200ed8281803b60a1e00ed83ee803b60ee600ed83e7803b60ee200ed83e2803b60ede00ed83de803b60f6600ed83d4803b6010a00ed803b803b60ece00ed8473803b600da00ed81de803b6098200ed83f6803b60f4600ed8407803b60a6200ed83b5803b6079200ed8315803b6077e00ed8596803b6073e00ed806f803b60ca600ed839f803b605b200ed83c2803b601ee00ed82aa803b6028a00ed8039803b60ebe00ed84c0803b612fe00ed81dc803b611ae00ed81c5803b60a7600ed8001803b6000200ed806e803b6098a00ed840b803b6156600ed819d803b6060e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6950082c143c020b07dd0082c1dcc020b07cf0082c1dc4020b07c50082c1dbc020b07bd0082c1ecc020b07a90082c0214020b00770082c1d9c020b08e70082c01b4020b07850082c0514020b00730082c1304020b07ed0082c1e8c020b080f0082c1c74020b03b90082c0204020b00bb0082c0374020b05410082c150c020b088f0082c06ac020b) (ReplayFast.packedGroup 1 0x20b06d10082c130c020b03e70082c1264020b051b0082c1464020b07e70082c202c020b05010082c140c020b))))
def a11 : List (Nat × Nat) := [(54,0xfe078036c17e07e038013c040011), (57,0x7f03c017e07e038013c062011), (59,0x39f174038e0cf0510248024004), (66,0xfe07803380fc070), (70,0xd340fe07903ac17e0a2048022c0ac04f018008803a004), (81,0x3f81e00cd05f82180fc070030816c038011), (110,0x8883f81e00bf03f01c00bc05b0250118040011), (111,0x7f03c01d60e006d033017e08b03f01c0038011), (118,0x7f03c01ba0bf04601f80e00610268044012007), (130,0x2220fe07802fc0fc0700308128022007)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7bd0022c1ecc008b07a90022c1fb4008b073f0022c1dec008b0b330022c081c008b02050022c0804008b081b0022c2cb4008b07ad0022c205c008b076d0022c2414008b012b0022c0614008b0045006ec059400a9008d84bf802360026008d826180236010a008d8368802360932008d8260802360a02008d8281802360d2a008d8287802360a36008d828c802360fce008d8405802360fba008d83b9802360f9e008d83b8802360f8a008d83b7802360f7a008d83d9802360f52008d83f6802360f46008d8408802361182008d83a8802361302008d811680236037a008d84b5802360a0e008d8382802361422008d819a802360c16008d830a81cfa00e707510039c08b400e709430039c271400e708170039c206c00e702050039c1ab40e7d006d83a8801b60792006d8382801b61646006d819a801b60c2a073e8009c26040027096b0009c0214002704c30009c1304002705010009c140c002706950009c143c0027051b0009c1464002707e70009c202c002707dd0009c1dcc002707cf0009c1dc4002707c50009c1dbc002707bd0009c1ecc002707a90009c1fb4002706d10009c004c00db05070036c01b400e708e50039c03ec00e708170039c1d3c0c55006d8368801b61302006d8009801b60a0e006d84b5801b60d2a006d828d801b60a06006d8042801b60ea6006d8382801b61106006d828f801b60e8e006d83ae801b60a3a006d847a801b60986006d81f3801b60932006d828c801b60fce006d8405801b60a02006d8287801b60fba006d83b9801b60f9e006d83b8801b60f8a006d83b7801b60f7a006d83d9801b60f52006d803b801b60ece006d8039801b60982006d83f6801b60f46006d8407801b60e3a006d83af801b60726006d81dc801b600da008d83158023614b6008d83a7802360e7e008d83e380236102e008d818c80236001a008d84a4802361036008d801a8023613ce008d80718244a002706d10009c130c002703e70009c12640027051b0009c1464002707e70009c202c002705010009c140c002706950009c143c002707dd0009c1dcc002707cf0009c1dc4002707c50009c1dbc002707bd0009c1ecc002707a90009c0214002700770009c1d9c002700730009c1304002707ed0009c1e8c0027080f0009c1c740027075f0009c0e4c002703b90009c239c0027006d0009c1e14002701450009c02340027069d0009c004c01bb0765006ec005c01bb0037006ec020401bb00dd006fc12bc01bf00630051403760da200dd82618037607ce00dd824c803760a3600dd828c803760fce00dd8405803760a0200dd8281803760d2a00dd8287803760fba00dd83b9803760f9e00dd83b8803760f8a00dd83b7803760f7a00dd83d9803760f5200dd80428037600ee00dd83b38037611ce00dd8036803760f0a00dd8260803760fda00dd83d180376101e00dd8046803760d3a00dd808080376028a00dd838e80376072600dd8039803760ebe00dd8009803760eca00dd800b80376006e00dd806e8037e020e00df805d8037e0c5600df84c08037e077200df81d08037e130600df84c28037e15be00df826e8037e0d1207c08009c1264002706d10009c130c002704c10009c1404002705030009c1a540027050f0009c146c002705190009c1f9c0027080b0009c1f74002707730009c1f3c002707710009c1f140027076f0009c1ef4002707b30009c1ea4002707ed0009c1e8c0027080f0009c0f9c0027008d0009c1a740027076d0009c0214002700770009c1d9c002708e70009c01b4002707850009c05140027062b0009c0f24002700730009c1c740027075f0009c0e4c002709810009c0ee4002708d70009c037c00270ab30009c00d4002700130076c151401db038b0076c15a401db000d0076c206c01db08170076c08fc01db02570076c093c01db02370076c0c2401db04e50076c147401db08f70076c256c01db06a10076c05ec01db01690076c255401db00a30076c0e8415bd00df83688037e098600df81f38037e093200df828d8037e0a3200df83f38037e101600df82808037e0a0600df834a8037e0a1e00df83ee8037e0ee600df83e78037e0ee200df83e28037e0ede00df83de8037e0f6600df83d48037e010a00df803b8037e0ece00df84738037e00da00df83c28037e098200df83f68037e0f4600df84078037e011a00df834e8037e020200df80a28037e0c5600df81e48037e00e600df838e8037e0ebe00df84c08037e077200df80408037e017600df80b18037e01ba00df80838037e0aca00df80af8037e0b3600df80518037e074200df84c18037e130a00df856f8037e09ba00df834481f020147007b0257402360da2008d82618023607ce008d824c802360a36008d828c802360fce008d8405802360a02008d8281802360d2a008d8287802360fba008d83b9802360f9e008d83b8802360f8a008d83b7802360f7a008d83d9802360f52008d80428023600ee008d83b38023611ce008d8036802360f0a008d80a2802360c56008d81df8023600e6008d8260802360fda008d83d180236101e008d838e802360ebe008d81c9802360a62008d81c4802360ed6008d806f802360eca008d83bd8023601d6008d8002802360146008d801a80236011a00ed806e803b601fe07f6806fc0f9c01bf0499006fc1b4401bf04c3006fc130401bf0501006fc140c01bf0695006fc143c01bf051b006fc146401bf07e7006fc202c01bf07dd006fc1dcc01bf07cf006fc1dc401bf07c5006fc1dbc01bf07bd006fc1ecc01bf07a9006fc1fb401bf07a3006fc203c01bf0531006fc1dac01bf0085006fc01dc01bf0767006fc239c01bf006d006fc1e1401bf0145006fc18ac01bf03bf006fc0f2401bf0073006fc1c7401bf075f006fc0e4c01bf0981006fc25f401bf03b9006fc0ef401bf0b2d006fc03dc01bf0131006fc0e7c01bf00df0076c1fdc01db01050076c2acc01db00350076c0e3c01db00ed0085c09bc0217039d0085c09640217025f0085c12bc021704ed0085c074c1751) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x97d0009c25fc002709810009c004c00a708110029c06f400a708c10029c1d4400a7022d0029c0e3c00a7038b0029c023400a703c90029c067c00a700730029c011400a705fb0029c1ab400a706150029c084c00a7021f0029c185c00a707c70029c206c00a7073d0029c1dac00a704d10029c27ac00a701fd0029c07fc00a708170029c1eb400a7012d0029c241400a70053006ec05f401bb08a1006ec1e1401bb014b006ec056401bb08ef006ec23dc01bb051f006ec1fac01bb037b006ec28d401bb0375006ec139401bb04ed006ec1c6c01bb003b006ec017c01bb007500384014e09320053834a8014e0da2005382618014e0a06005382608014e0a02005382878014e0a360053828c8014e0fce005384058014e0fba005383b98014e0f9e005383b88014e0f8a005383b78014e0f7a005383d98014e0f52005383f68014e0f46005380428014e0026005380de8014e1022005381f38014e101e0053803b8014e0ece005384bf8014e1182005383a88014e1302005381168014e011a005380398014e008a0053810f8014e09a2005381098014e0e7a005380ff8014e0f5a0053847d8014e03fa0053840b8014e120a005382fd8014e0f8e005380968014e0d5a0053840d8014e13d60053830b8014e0c2a005381c58014e0772005384b58014e100e005380b98014e02ca005384898014e00a600dd84778037611ee00dd801d803760a3e00dd83f580376146a04e48022c0e2c008b07c50022c1dbc008b) (ReplayFast.packedGroup 2 0x2706d10009c130c002703e70009c12640027051b0009c1464002707e70009c202c002705010009c140c002706950009c143c002707dd0009c1dcc002707cf0009c1dc4002707c50009c1dbc002707bd0009c1ecc002707a90009c0214002700770009c1d9c002704c10009c1fb4002707a30009c203c002708070009c25ac0027))))
def a12 : List (Nat × Nat) := [(9,0xfe07802fc0fc070), (34,0x34d15501c80d406783301600a204902441120610278088040004), (54,0x4001e40e4070835c1a80cf050024812208d), (57,0x16981c80d406782c01400910470184042010), (81,0x4781fc0f004f01f80e005e01f008003400e)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x983b7800260f7a000983d9800260f52000980428002600ee000983b38002611020009849d800260742000980ca800260982000983f6800260f4600098407800260e02000981d680026074600098492800261266000984c980026161a000982838002610360009840b80026033e000980298002602b2000980be8002602be000984f18002611de00098450800260f0a0009809e8002600760009828f80026035a00098519800260eca0009805980026021a000982b380026001200f78084803de0a9a069c8076c1b4401db04c30076c0f9c01db04990076c146c01db05190076c1f9c01db080b0076c140401db05030076c1a5401db050f0076c1f7401db07730076c1f3c01db07710076c1f1401db076f0076c1ef401db07b30076c1ea401db00850076c01dc01db07670076c130401db07ed0076c1e8c01db080f0076c1c0401db00130076c26ac01db09c30076c0ebc01db09cf0076c274401db08eb0076c243c01db08fd0076c204401db04d10076c131401db08c10076c1d4401db09fd0076c038c01db04af0076c220401db00e90076c08b401db09250076c264c01db05070076c205c01db019f0076c014c02b100e98368803a6098600e981f3803a6093200e9828d803a60a3200e983f3803a6101600e98280803a60a0600e9834a803a60a1e00e983ee803a60ee600e983e7803a60ee200e983e2803a60ede00e983de803a60f6600e983d4803a6010a00e9803b803a60ece00e98009803a6098200e983f6803a60f4600e98408803a601c600e98257803a6110200e983a8803a6118200e984fe803a6101e00e981c5803a603fe00e98101803a60e7a00e983b6803a6102e00e98108803a6007a00e98117803a6111e00e98492803a6010600e98283803a600a600548071c1d4401c708c10071c1bf401c70b170071c264401c700570071c01bc01c705d70071c2bdc01c705e3039e403761102088e802fc05b400bf0163002fc05a400bf0501002fc140c00bf0695002fc143c00bf051b002fc146400bf07e7002fc202c00bf07dd002fc1dcc00bf07cf002fc1dc400bf06d1002fc130c00bf03e7002fc126400bf07c5002fc1dbc00bf07bd002fc1ecc00bf07a9002fc021400bf0077002fc1d9c00bf019f002fc137400bf0195002fc130400bf07ed002fc1e8c00bf080f002fc1c0400bf0013002fc037400bf057d002fc051400bf07d1002fc28b400bf04af002fc1bf400bf0a6d002fc037c00bf0057002fc09d400bf0723002fc017c01c70269040d4037e0e0200df81228037e048600df83e08037e0eda00df84a08037e011e01aa806ec05b401bb0169006ec1b4401bb04c3006ec0f9c01bb0499006ec146c01bb0519006ec1f9c01bb080b006ec140401bb0503006ec1a5401bb050f006ec1f7401bb0773006ec1f3c01bb0771006ec1f1401bb076f006ec1ef401bb07b3006ec1ea401bb0085006ec01dc01bb0767006ec137401bb0195006ec130401bb07ed006ec1e8c01bb080f006ec1c0401bb0013006ec228401bb0785006ec0efc01bb014b006ec28b401bb04af006ec0ca401bb0a6d006ec06cc01bb0a63006ec1d6c01bb0723006ec1cf401bb04ed006ec090401bb093f006ec1a240f81007581d6801d60d5e0a0e8007c0e6c001f000f003ac241400a9005f80098017e0da2005f82618017e07ce005f824c8017e0a36005f828c8017e0fce005f84058017e0a02005f82818017e0d2a005f82878017e0fba005f83b98017e0f9e005f83b88017e0f8a005f83b78017e0f7a005f83d98017e0f52005f80428017e00ee005f83b38017e0982005f83f68017e0f46005f84078017e0822005f802f801d60e3a0075850c801d611d600758262801d609ba007583ab801d60d5e0a0e802bc1bf400af099103914014e0256005380968014e165a0764801dc130c007704c1001dc140400770503001dc1a540077050f001dc146c00770519001dc1f9c0077080b001dc1f7400770773001dc1f3c00770771001dc1f140077076f001dc1ef4007707b3001dc1ea4007707ed001dc205c007706d1001dc0f9c00770499001dc021400770077001dc1d9c0077019f001dc0f2400770013001dc201c0077017d001dc228400770785001dc0efc0077014b001dc061400770159001dc057c00770765001dc0f84007709af001dc273c007709e5001dc23bc007708f7001dc0f14007703bb001dc147c007707eb001dc0c440077003b0029c015400a7071b0029c0e6400a700410029c139400a704af0029c268c00a7035b0029c0ca400a70a6d0029c09d400a7063d01be400ee0a32003b828d800ee100e003b83f5800ee0da2003b8261800ee07ce003b824c800ee0fce003b8405800ee0a02003b8281800ee0d2a003b8287800ee0fba003b83b9800ee0f9e003b83b8800ee0f8a003b83b7800ee0f7a003b83d9800ee0f52003b8042800ee00ee003b83b3800ee1142003b83b2800ee01d2003b81dd800ee0ef6003b83c2800ee0982003b83f6800ee0f46003b8407800ee0106003b802b800ee00ea003b8425800ee0796003b85a7800ee09ca003b801d8014e00be00538029803760c2e00dd8046803760e6e0a328046c0214011b06950046c140c011b07510046c130c011b06d10046c2304011b03930046c004c011b05010046c143c011b051b0046c1464011b07e70046c202c011b07dd0046c1dcc011b07cf0046c1dc4011b07c50046c1dbc011b07bd0046c1ecc011b07a90046c1304011b04af0046c0ca4011b09910046c09dc011b02330046c298c011b05d7039e4017e0da2005f82618017e07ce005f824c8017e0a36005f828c8017e0fce005f84058017e0a02005f82818017e0d2a005f82878017e0fba005f83b98017e0f9e005f83b88017e0f8a005f83b78017e0f7a005f83d98017e0f52005f80428017e00ee005f83b38017e0982005f83f68017e0f46005f84078017e0822005f838e81c5a00a702eb0029c0e7c00a707510029c0bbc00a7038f0029c084c00a700710029c1dac00a7005f0029c01641121) (ReplayFast.packedGroup 4 0x1ef0009007bc021401ef0695007bc140c01ef0751007bc0e4c01ef093b007bc1b4401ef04c3007bc0f9c01ef0499007bc146c01ef0519007bc1f9c01ef080b007bc140401ef050f007bc1f7401ef0773007bc1f3c01ef0771007bc1f1401ef076f007bc1ef401ef07b3007bc1ea401ef0077007bc1d9c01ef0195007bc130401ef07ed007bc1e8c01ef080f007bc1c0401ef03ad007bc08b401ef0233007bc25bc01ef09d5007bc275c01ef04d1007bc1eb401ef0703007bc03dc01f708d3007dc251401f70507007dc205c01f70705007dc284401f70335007dc0c340e7100f7805f803de0da200f78261803de07ce00f7824c803de0a3600f7828c803de0fce00f78405803de0a0200f78281803de0d2a00f78287803de0fba00f783b9803de0f9e00f783b8803de0f8a00f783b7803de0f7a00f783d9803de0f5200f78042803de00ee00f783b3803de110200f7849d803de074200f780ca803de098200f783f6803de0f4600f78407803de0e0200f7806e803de00f600f7807b803ee114200fb83c2803ee009600fb80d6803ee0d3a00fb80cf803ee00b200fb8283803ee16ba081a807bc24ec01ef03a1007bc1c0401ef007b007bc230c01ef0063007bc206c01ef020f03b5400260da2000982618002607ce0009824c800260a360009828c800260fce00098405800260a0200098281800260d2a00098287800260fba000983b9800260f9e000983b8800260f8a))
def a13 : List (Nat × Nat) := [(4,0xfe078028412207e03800c005e01f), (7,0x4600b00490148080032016), (29,0xb003f81e009803f01c00c205801c008003a008), (41,0xd3409c0308164044019), (43,0xf206a033c17c09f04b024812208e), (47,0x2c20fe07802b80fc07003080c0040019), (58,0xf2072033c17c0af054828812408e), (70,0x7f03c01b609104601f80e001e), (110,0x376047809e03e010007c02c00e), (111,0x1cf8c90554097035c13e09702780c005e004), (113,0x3c81c80d406782f81600a204f8248122010), (116,0xfe07802c015a0a904481f80e003e01c008002000e), (118,0x5801fc0f003f01c006202f), (123,0x1fc0f0048823811007e03800c005e01f)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x98280800260a060009834a800260a1e0009828d800260a32000983f3800261016000983ee800260ee6000983e7800260ee200098368800260986000981f3800260932000983e2800260ede000983de800260f66000983d480026010a0009803b800260ece0009804680026124a0009828380026033e00098260800260fda000983d180026101e000984c880026095e0009839b80026110200098499800261036000981d180026001200bd849d802f601da00bd80d4802f602d200bd846182282011b04c30046c0214011b06d10046c2304011b00890046c1a54011b05030046c1d44011b03930046c004c011b03e70046c1264011b051b0046c1464011b07e70046c202c011b05010046c143c011b07dd0046c1dcc011b07cf0046c1dc4011b07c50046c1dbc011b07bd0046c1ecc011b07a90046c01dc011b07670046c1304011b07ed0046c1e8c011b080f0046c08b4011b02330046c25bc011b03af0046c26e4011b09d50046c275c011b038f0046c1374011b07ad0046c1c04011b01950046c03dc011b04af0046c2984011b06fd0046c015c011b05e30046c0e64011b073d0046c08e4011b02430046c0904011b08170046c18ac011b075b0046c1f04011b06370046c2ce4011b04ed0046c2874011b0a130046c206c011b07430046c1a24011b05070046c251c011b05fb0046c02f4011b00530046c003c0f8d008981c980226002600898368802260986008981f38022609320089828d802260a32008983f380226101600898280802260a060089834a802260a1e008983ee802260ee6008983e7802260ee2008983e2802260ede008983de802260f66008983d480226010a0089803b802260ece00898260802260fda008983d180226101e008981c58022601d20089807380226095e00898530802260dfa0089802b8022601c6008981cc802260bae008981d7802261372008984eb8022604520089839e802260eda008983a48022609ba008983d680226011a0089837f8022604c60089838080226011200f18315803c6143a00f180d5803c6108200f181df803c601d600f1859681d9201d3038b0074c004c01d306d10074c130c01d303e70074c126401d3051b0074c146401d307e70074c202c01d305010074c140c01d306950074c143c01d307dd0074c1dcc01d307cf0074c1dc401d307c50074c1dbc01d307bd0074c1ecc01d307a90074c021401d300770074c1d9c01d304c10074c1fb401d307a30074c203c01d303a30074c263c01d309250074c264c01d305070074c011401d305fb0074c03a401e304dd0078c1abc01e300750078c0acc01e305d903a2403a607ce00e98368803a6098600e9824c803a60a3600e9828c803a60fce00e98405803a60a0200e98281803a60d2a00e98287803a60fba00e983b9803a60f9e00e983b8803a60f8a00e983b7803a60f7a00e983d9803a60f5200e98042803a600ee00e983b3803a6098200e983f6803a60f4600e98407803a6132200e98257803a60e6e00e984c7803a6074600e981c9803a6127600e98004803a613a200e98487803a611fa00e98268803a601d204c48073c03ec01cf00f10073c26e401cf00e7026e403c601f600f181c9803c60da200f18261803c607ce00f1824c803c60a3600f1828c803c60fce00f18405803c60a0200f18281803c60d2a00f18287803c60fba00f183b9803c60f9e00f183b8803c60f8a00f183b7803c60f7a00f183d9803c60f5200f18042803c600ee00f183b3803c6110200f18009803c6098200f183f6803c60f4600f18407803c615ee00f1807f803c609ba00f180ca803c6020200f18487803c2020303930080c0214020305010080c140c020306950080c143c0203051b0080c1464020307e70080c202c020307dd0080c1dcc020307cf0080c1dc4020307c50080c1dbc020307bd0080c1ecc020303e70080c1304020304c30080c1b44020304d10080c2ba40203021f039f403c6127600f181c9803c615ee00f181c5803c60e6e00f183e2803c60ede00f183de803c60f6600f183d4803c60fda00f18080803c6071a00f182e5803c6041e00f18109803c60d3a00f1840d803c60e7e00f183bd803c6040e00f18102803c6160a00f183d6803c6102e00f18020803c601e20105838180416011208408080c24ec020303930080c0e840203073d0080c1dac020302010080c02740203073f0080c02cc020306ad0080c02fc0203081b0080c016400f500ff81d6803fe0d5e00ff84fd803fe056600ff82f2803fe0bb2073c8073c1b4401cf04c30073c0f9c01cf04990073c146c01cf05190073c1f9c01cf080b0073c140401cf05030073c1a5401cf050f0073c1f7401cf07730073c1f3c01cf07710073c1f1401cf076f0073c1ef401cf07b30073c1ea401cf00850073c01dc01cf07670073c220401cf093b0073c0e8401cf01950073c130401cf07ed0073c1e8c01cf080f0073c1c0401cf03ad0073c25bc01cf03af0073c275401cf09d70073c134401cf07ad0073c1c0c01cf00bf0073c039c01ff010f007fc037401ff007b007fc03fc0203019f0080c06b4020308a10080c018c0203059f0080c1a74020305410084403fe010a00ff834a803fe0a0600ff83a8803fe098600ff8260803fe0a0200ff8287803fe0a3600ff828c803fe0fce00ff8405803fe0fba00ff83b9803fe0f9e00ff83b8803fe0f8a00ff83b7803fe0f7a00ff83d9803fe0f5200ff83f6803fe0da200ff8283803fe0e0a00ff8508803fe066a00ff8441803fe0c1600ff83ae803fe0a3e00ff839c803fe0a3a00ff8488803fe102e00ff847a803fe12920912807dc0e4c01f70085007dc130c01f704c1007dc140401f70503007dc1a5401f7050f007dc146c01f70519007dc1f9c01f7080b007dc1f7401f70773007dc1f3c01f70771007dc1f1401f7076f007dc1ef401f707b3007dc1ea401f707ed007dc1b4401f708d3007dc251401f709c7007dc141c01f70817007dc206c01f70705007dc081401f7073f007dc1ab401f70319007dc25bc1425) (ReplayFast.packedGroup 4 0x3f8368800fe010a003f8261800fe0eae003f834a800fe0a36003f8357800fe0a02003f8281800fe0a1e003f828c800fe0fce003f8405800fe0fba003f83b9800fe0f9e003f83b8800fe0f8a003f83b7800fe034a003f81f3800fe075a003f8009800fe131e003f85b5800fe09a2003f824c800fe0f7a003f83d9800fe0f52003f803b800fe0ece003f8004800fe0822003f83af800fe121a003f8260800fe0fda003f83d1800fe101e003f838e800fe0746003f803a800fe0f5a003f838f800fe0102003f81d0800fe1102003f803d800fe15e2003f802c800fe09da003f856781daa001300130004c1b44001304c30004c0f9c001304990004c146c001305190004c1f9c0013080b0004c1404001305030004c1a540013050f0004c1f74001307730004c1f3c001307710004c1f140013076f0004c1ef4001307b30004c1ea4001300850004c01dc001307670004c1304001307ed0004c1e8c0013080f0004c0e4c001308c10004c1d44001300890004c0234001303a30004c263c001309910004c2494001309330004c264c001302310004c12bc001305070004c206c001308170004c0e3c001308810004c1cdc001300530004c0024007f04dd001fc1abc007f09fb001fc2dac007f0075001fc0acc007f01a5001fc1794007f07ad001fc1cf4007f076b001fc1d0c007f0289001fc0164007f05fb001fc1f04007f00a3001fc1f1c007f003f005ec020c001d))
def a14 : List (Nat × Nat) := [(4,0xfe07802440fc070), (31,0x7f03c015e0a103f01c003e01d), (127,0x79039019e0be05802bc144092048823811a089)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x130044c002c011306af0044c00ec011300090044c1044011304af0044c238c011307a30044c203c0113071d0044c2204011307570044c01d4011307ad0044c1d7c011309010044c0eb4011300410044c13440113071f0044c0204011308b30044c0e74011300790044c26bc011309a70044c058c011300ab0044c187c01130b5d0044c1f44011305070044c05640113069f0044c04ac011301270044c0f14011308170044c1d94011302710044c007c011305710044c08dc011300a50044c021c09c9005f80048017e0822005f83688017e0986005f82608017e07ce005f828d8017e0a06005f82808017e0d2a005f82878017e0a32005f83f38017e1016005f83ee8017e0ee6005f83e78017e0ee2005f83e28017e0ede005f83de8017e0f66005f80428017e0932005f83d48017e00ee005f83b38017e0026005f80058017e002e005f83578017e0076005f82578017e11c6005f84408017e0732005f83f68017e0f46005f84078017e0e3a005f83ab8017e00ea005f83d68017e0ebe005f84808017e075a005f80208017e09a2005f838f8017e0102005f803c8017e135e005f84598017e02c6005f83158017e0f0a005f83188017e0b36005f834f8017e0a0e005f83a9824aa008309bb05b5400ee0eae003b81d6800ee0f52003b83f6800ee0742003b837e800ee14c2003b8391800ee10f6003b84b7800ee1532003b840d800ee1672003b83a4800ee0486062a800bc002c002f0009000bc1044002f0013000bc1b44002f04c3000bc0f9c002f0499000bc146c002f0519000bc1f9c002f080b000bc1404002f0503000bc1a54002f050f000bc1f74002f0773000bc1f3c002f0771000bc1f14002f076f000bc1ef4002f07b3000bc1ea4002f0085000bc01dc002f0767000bc1304002f07ed000bc1e8c002f080f000bc1374002f08eb000bc00ec002f03a1000bc1bf4002f0a6d000bc2984002f0723000bc005c008300bb0020c0034008308e90020c23940083081b0020c0bfc102d000d838e800360ebe000d855980036001a0034800bc130c002f06d1000bc0214002f003b000bc29b4002f000b000bc004c002f051b000bc140c002f06fd000bc1c8c002f03a1000bc0024002f0411000bc1374002f08eb000bc0f9c002f0499000bc1464002f07e7000bc202c002f0501000bc1a54002f050f000bc1f74002f0773000bc1f3c002f0771000bc1f14002f076f000bc1ef4002f07b3000bc1ea4002f0077000bc1d9c002f0195000bc1304002f07ed000bc1e8c002f080f000bc1c74002f00df000bc18ac002f075b000bc298c002f04ed000bc1dac002f093f000bc027c0165000d8020800360a62000d800b800360eda000d83b2800360472000d80068205a0083076b0020c1a74008302590020c00140083081b0020c00740ec9003b8004800ee0822003b826e800ee11d6003b8368800ee0986003b81f3800ee0932003b828d800ee0a32003b83f3800ee1016003b8280800ee0a06003b834a800ee0a1e003b83ee800ee0ee6003b83e7800ee0ee2003b83e2800ee0ede003b83de800ee0f66003b83d4800ee010a003b803b800ee0ece003b80ca800ee0982003b83f6800ee0f46003b8407800ee0e3a003b83af800ee095e003b8440800ee11c6003b845a800ee1276003b801f800ee017e003b805d800ee00f2003b803d800ee006a003b829b800ee0a8a069c8005c0f9c001704990005c1b44001704c30005c1304001705010005c140c001706950005c143c0017051b0005c1464001707e70005c202c001707dd0005c1dcc001707cf0005c1dc4001707c50005c1dbc001707bd0005c1ecc001707a90005c1fb4001707a30005c203c001700850005c01dc001707670005c0024001704110005c1c740017075f0005c0e8c0017000b001dc137400770195001dc23ac0077003b0020c0e84008308810020c22d40083093b0020c00fc008300bf0020c02ec008300790020c01ec008300350020c14dc00830545034e400fe1276003f838e800fe032a003f845a800fe11d6003f8516800fe0356003f8059800fe0102003f82a3800fe006a003f829c81a7200770009001dc10440077000b001dc1374007708eb001dc0e8c007706d1001dc130c007703e7001dc12640077051b001dc1464007707e7001dc202c00770501001dc140c00770695001dc143c007707dd001dc1dcc007707cf001dc1dc4007707c5001dc1dbc007707bd001dc1ecc007707a9001dc021400770077001dc1d9c0077075f001dc1304007707ed001dc1e8c0077080f001dc12bc00770a39001dc24c400770995001dc249c0077081b001dc205c00770053001dc017c0077017d001dc22840077014b00d94002e131e000b81d18002e07ce000b824c8002e0da2000b82618002e0982000b82808002e0a06000b834a8002e0a1e000b828d8002e0a32000b83f38002e1016000b83ee8002e0ee6000b83e78002e0ee2000b83e28002e0ede000b83de8002e0f66000b83d48002e0fda000b83d18002e101e000b80428002e00ee000b83b38002e0012000b82088002e0e3a000b83af8002e0026000b81d68002e0eae000b85b58002e00ea000b82688002e0f5a000b84868002e0e3e000b80b18002e007e000b82578002e1472000b84988002e132a000b840d8002e102e000b8005800ee120a003b8029800ea007f03e7001fc0214007f051b001fc1b44007f0695001fc0eb4007f04c3001fc004c007f098f001fc2dac007f04d1001fc1264007f0519001fc1f9c007f080b001fc1404007f0503001fc143c007f07dd001fc1dcc007f07cf001fc1dc4007f07c5001fc1dbc007f07bd001fc1ecc007f07a9001fc01dc007f0767001fc0024007f0411001fc1d7c007f090d001fc1304007f07ed001fc1e8c007f080f001fc1c74007f03a3001fc1d5c007f0075001fc1eb4007f071f001fc0204007f06af001fc0e84007f0881001fc0694007f0079001fc01ec007f003f0020c206c008309970020c205c008300410044c00f4011308a10044c018c0d39) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x411002fc1d7c00bf0901002fc130400bf07ed002fc1e8c00bf080f002fc1c7400bf000b002fc1abc00bf003b002fc12bc00bf08e3002fc0eb400bf0041002fc134400bf071f002fc020400bf0881002fc0e6400bf0079002fc017c011b02b30046c03f4011b05dd039e4017e0732005f82818017e0a36005f83688017e0112005f83158017e0c66005e8044c130c011304c10044c1404011305030044c1a540113050f0044c146c011305190044c1f9c0113080b0044c1f74011307730044c1f3c011307710044c1f140113076f0044c1ef4011307b30044c1ea4011307ed0044c0f9c011300170044c1b44011304990044c0214011300770044c1d9c0113096f0044c2a640113081b0044c267c0113) (ReplayFast.packedGroup 2 0xbf03e7002fc140400bf0503002fc1a5400bf050f002fc146c00bf0519002fc1f9c00bf080b002fc1f7400bf0773002fc1f3c00bf0771002fc1f1400bf076f002fc1ef400bf07b3002fc1b4400bf04c3002fc021400bf0013002fc005c00bf0757002fc01d400bf07ad002fc126400bf07a9002fc01dc00bf0767002fc002400bf))))
def a15 : List (Nat × Nat) := [(5,0xfe07802840fc070), (6,0x69a2d3155022009f04d825c12004f0180080022004), (11,0xfe07802b80fc070), (29,0x17e01fc0f2077035019e0be057828814009f049013c044004), (31,0x73e2aa04b815c09002f014009e02f010007c022004), (32,0xf2072033c17c0af056828812402e), (47,0xfe078025c0fc070), (68,0x3f81e00db05881f80e0016)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x51b0005c140c0017080b0005c1f74001707730005c1f3c001707710005c1f140017076f0005c1ef4001707b30005c1ea4001707ed0005c1e8c0017080f0005c0214001700770005c1d9c001700130005c0024001704110005c1d7c0017071d0005c002c002b0017000ac0eb4002b0757000ac1abc002b0075000ac1eb4002b0901000ac00ec002b04af000ac2204002b08e3000ac0104002b04d1000ac1c7c002b00ab000ac058c002b005f000ac0234002b08d5000ac25bc002b099f000ac2a64002b081b000ac0254002b05cb000ac1dac002b00150026c0264009b00610026c018c009b054b0026c13b4009b08a10026c1e14009b0b5d0026c0224009b05070026c0134014705910051c139c0147015f0051c1a84014702890051c0f14014709e50051c23bc014702b10051c0b24014700a70051c147c014702cb0051c0f3c06f5009980048026608220099828d802660da20099834a80266002e009981d68026609860099800980266010a009980208026609a2009981f380266093200998260802660a0200998281802660a1e0099828c802660fce00998405802660fba009983b9802660f9e009983b8802660f8a009983b7802660f7a009983d9802660f52009983f6802660f460099840780266012a009982e5802660ed60099800a802660eae0099803a802660f5a0099803b802660ece009983af8026612020099838e80266001600998357802660076009982578026611c60099838f802660102009984408026600f6009984d8802661296009982768026609ce00998144802660562009981d48026605460099842480266020607f6804ac130c012b04c1004ac1404012b0503004ac1a54012b050f004ac146c012b0519004ac1f9c012b080b004ac1f74012b0773004ac1f3c012b0771004ac1f14012b076f004ac1ef4012b07b3004ac1ea4012b07ed004ac0f9c012b008d004ac005c012b06d1004ac1264012b0085004ac01dc012b0767004ac25bc012b0a99004ac206c012b099f004ac004c012b0757004ac01d4012b07ad004ac0024012b0411004ac1d7c012b0901004ac1e8c012b080f004ac1c74012b000b004ac1abc012b003b004ac12bc012b08e3004ac0eb4012b0041004ac1344012b071f004ac0264012b0081004ac2204012b073d004ac1db4012b0003004ac028c012b08b3004ac01ec012b0049004ac14fc012b09a9004ac26c4012b04e7004ac0254017704ed005dc021c0177025f005dc0a84017704e5005dc0ae405a900a380048028e082200a382808028e0a0600a3834a8028e0a1e00a3828d8028e0a3200a383f38028e101600a383ee8028e0ee600a383e78028e0ee200a383e28028e0ede00a383de8028e0f6600a383688028e098600a380428028e002600a3800b8028e0eae00a3803a8028e0f5a00a381f38028e093200a382608028e0f5200a383f68028e0f4600a384078028e0eda00a380018028e0e7a00a380468028e133e00a3803b8028e0ece00a383af8028e120200a3838e8028e001600a383578028e007600a382578028e11c600a381d68028e008200a382688028e0e3e00a380408028e110200a381ce8028e013e00a382768028e054200a381588028e059e00a381d38028e014600bb803c802ee107e00bb84a5802ee01e600bb8273802ee051607f08051c1a540147050f0051c146c014705190051c1f9c0147080b0051c1f74014707730051c0f9c014704990051c1b44014704c30051c1304014705010051c140c014707cf0051c1dc4014707c50051c1dbc014707bd0051c1ecc014707a90051c1fb4014707a30051c203c014700850051c01dc014707670051c0024014704110051c1c74014700130051c002c014700170051c1abc0147003b0051c12bc014708810051c238c014707570051c01d4014707ad0051c1d7c014709010051c0eb4014700410051c13440147071f0051c02040147009f0051c13b40147008d0051c25bc014701630051c00f4014700490051c012c014708170051c139c014707d10051c22840147074f0051c0a2c0147059b0051c141c014706530051c233c01470373028f4027e1362009f80328027e111e009f802582282011b03e70046c1404011b05030046c1a54011b050f0046c146c011b05190046c1f9c011b080b0046c1f74011b07730046c1f3c011b07710046c1f14011b076f0046c1ef4011b07b30046c1b44011b04c30046c0214011b00130046c005c011b07570046c01d4011b07ad0046c1264011b07a90046c01dc011b07670046c0024011b04110046c1d7c011b09010046c1304011b07ed0046c1e8c011b080f0046c1c74011b000b0046c1abc011b003b0046c12bc011b08e30046c0eb4011b00410046c1344011b071f0046c0204011b08810046c0234013f088f004fc028c013f009f005dc1cf40177076d005dc2b3c0177004b005dc13b40177006504504027e07ce009f824c8027e0da2009f82618027e0982009f82808027e0a06009f834a8027e0a1e009f828d8027e0a32009f83f38027e1016009f83ee8027e0ee6009f83e78027e0ee2009f83e28027e0ede009f83de8027e0f66009f83d48027e0fda009f83d18027e101e009f80428027e00ee009f83b38027e0012009f82088027e0e3a009f80098027e002e009f83ab8027e00ea009f83d68027e0ebe009f84808027e0016009f83578027e0076009f82578027e11c6009f81d68027e0082009f82688027e0e3e009f80408027e1102009f80468027e0146009f84528027e0b96009f835f8027e0ed6009f83298027e00c2009f8151813b2011b00170046c0214011b06d10046c130c011b07570046c1a54011b051b0046c1abc011b03ad0046c004c011b02b30046c1304011b03e70046c140c011b05010046c143c011b05190046c1f9c011b080b0046c1f74011b07730046c1f3c011b07710046c1f14011b076f0046c1ef4011b07b30046c1264011b07a90046c01dc011b07670046c002c011b003b0046c12bc011b094b0046c03f4011b04e70046c0a240e79) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x8582d3802160ac20085827f802161012008583b88021602ee0085829581f6200c707d10031c191c00c706950031c1dcc00c700630042c23240fe5007782d4801de0ac6007782d3801de0ac2086c8031c1f4400c7064d0031c191c00c706950031c2bbc00c707730031c14ac00c707f30031c1f6400c708090031c15ec0ee1006181cf809c200bf0017002fc0eb400bf05cf002fc173400bf05cb002fc1be400bf0a8703154013607ca004d817380f8a002f05cf000bc1734002f0757000bc176c002f03e503b4400560762001581da800560cce00158335800560e520015846c80b1a001706950005c1b44001707e70005c130c001704c10005c143c001703e70005c1464001704990005c14040017) (ReplayFast.packedGroup 2 0x113064d0044c191c011306950044c0f94011303e30044c0244011302dd0044c0b94011300850044c13d4011304fb0044c13e4011304f70044c1e04011308090044c2bbc011307cf0044c14ac011307730044c1f640113069b03f9402160c9a0085834a802160d020085836d802160d06008583e38021600c6))))
def a16 : List (Nat × Nat) := [(5,0x7f03c00fc070), (10,0x1e60be05d82dc14c09a), (11,0x2bc11e087), (38,0x71c1ce087), (47,0x4001fe0f207703a81ac0d406782bc14c087), (48,0x1b80bc0500274134094), (49,0x34d83c01d60d603801980c8056), (59,0xca05a02b0048014006), (66,0x71c1e00eb06b03200e004f), (68,0x1c707803ac10e070), (79,0x6ec08f017807602000f806c01c007)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1000ec000c003b0535000ec0014003b06f3000ec14cc003b0393000ec281c003b0629000ec1754003b061d000ec189c003b0623000ec10ac003b042f000ec10a4003b0817000ec1094003b041b000ec200c003b07ed000ec03a4003b07a9000ec1084003b07b3000ec1ef4003b076f000ec1f14003b00ed000ec1dc4003b03bd000ec0454003b001b000ec1b24003b073f000ec15f4003b052b000ec295c003b07d7000ec2bbc003b0527000ec2384003b07c9000ec1494003b07c3000ec1ee4003b07af000ec1fbc003b00a5000ec2b54003b001d0054c15b4015305750054c207c015309310054c1b64015306ef0590402960d9200a581d180296130200a582f6802960bde00a580408029602c600a5803e802960db200a5803880296044e00a584fa80296126200a58368802960f0e00a5854e8106200fb094b003ec1bbc111d007182f6801c60bde0071836c801c6044e00718195809d200b706ef0447400de0a76003781f1800de0ece0037829b800de00020037829c800de00060037829a800de000a003781c5800de0de600378299800de072600378314800de0baa0037830e800de0c4e00378311800de016a0037839d800de11c600378215800de08520037840b800de084a0037820d800de0fda00378074800de0f5200378210800de0f66003784a5800de0f7a003783b7800de0f8a00378076800de0ee2003781de800de022a0037800d800de0d9200378377800de0e7e003782be800de0a5600378447800de0fae00378040800de01a600378293800de0f9200378292800de0f86003783dc800de0f5e003783f7800de003e0037801b8016e15aa005b84e88016e121a005b85778016e019a005b820e8016e15d6005b80dd8016e122a06d0800fc17ac003f05ef000fc0e3c003f001d000fc007c00b7081f002dc107400b709370139400d607260035834c800d6006a005b82b78016e023200ec802cc02fc00b30081002cc0e4c00b300b3002cc02e400b3087f002cc14e40069002782e88009e0c4e002782e68009e0c460027802e8009e00b2002783ed8009e009607a08011c1744004705cd0011c008c004f002703d0401460baa005181e6801460c520051837380146100600518301801460d920051829580146110a005182d4801460ac2005181de801460ab200518076801460ede005183de801460f66005183d4801460fda005182da801460b66005182d8801460bf6005183238014601e6005181a780146075a005181e98014605da00518503801460c3a00518313801460b9a00518311801460726005183a880146140a005181128014607420051817e80146078e005180288016e0da2005b81968016e1316005b84ba8016e0792005b84928016e017a005b81168016e0d5a005b81c78016e043e005b821e8016e0eea005b84e38016e13d6005b80528016e015e005b80728016e01c2005b80568016e034e005b84898016e0336005b80918016e024a005b802d801c613f60071815b801c6136e007181d3801c60f8200718146801c6129e007181018205a00b7043d002dc271c00b703a1002dc16a400b70395002dc17c400b703a9002dc0a8c00b7047f002dc016c00e3007d0038c036c00e300710054c032c015300c90062401460bf6005183238014601e600518176801460c3a00518301801460ea2005181a780146044a0051817e80146078e0051850280146079a00518314801460dce00518401801460d920051829580146110a005182b080146077a005182ac8014601da005183b7801460f7a005183d9801460b6a005182d980146075a005182f8801460bde005181ef8014612420051854280146064a005184fd8014608fe005183c38014607520051814c801460cc2005184d88014611a6005184c4801460eea00518485801460152005180578014601ca005180708014602d6005180d380146122600518370801460332005180ea8014600a200d581c780356043a00d5821e8035600b600d583908035601aa00fb809a803ee027e08868028c281400a308d30028c26c400a303a10028c17ec00a306470028c03cc00a3061d0028c180c00a307510028c0e4c00a302ed0028c0ef400a302ef0028c02f400a303c50028c24cc00a309930028c057400a3043d0028c10a400a30051007dc016c00f900ef81f1803be07ca00ef8314803be0baa00ef82fd803be0c8e00ef8079803be0c0600ef835e803be077a00ef830e803be120e00ef849c803be01ee00ef8490803be13f600ef814c803be08ae00ef83ba803be08be00ef822d803be0f6600ef8401803be0f7a00ef83b7803be0f8a00ef8076803be0ee200ef8077803ee0d9200fb83fa814aa01ef03e3007bc0f9401ef03bd007bc180c01ef0629007bc1ed401ef06dd007bc119c01ef046d007bc11a401ef07bd007bc1b2401ef0803007bc1dbc01ef052b007bc03b401ef00ef03fa403ce0b9a00f38311803ce0ed200f3830280f9201e3099b0078c0a74055500ed830e803b60c4e00ed8311803b610fa00ed80bf803b60f0605268058c262c016303df0058c0f4c0163061d0058c189c016306230058c1f6c016307830058c054c01630b2b0058c149c016301f90058c21f4016306e500ce400ce07be003380aa800ce006600b180f3802c603e200b08074c278401d302830074c26dc0dd500e7830e8039e0f8200e7823b8039e0ede00e783b881f1201bf0921006fc0f7c01bf03ad006fc0e1401bf037f006fc198c01bf06bb015a402f6140e00bd830e802f6044a00bd83a8808ba01770a07005dc1874017708e3005dc271c017703eb005dc0894017707510117402d6141606d88055c0e84015706ef0055c26c400f500a784dc8029e044a00a781c98029e075a00a782fa8029e0bee00a785478029e056e00a7857d808ba013b07b5004ec0274016900a381c781d020133062f004cc18b401330935003040256079a00958326802560b56009582d780256101208968046c153c011b05cd0046c172c011b07a30046c206c011b080f0046c01640ed5) (ReplayFast.packedGroup 3 0x15e805cc1b64017308b3005cc01e40173059b005cc26bc0d3d00b38299802ce0a5e00b38314802ce0baa00b381fb802ce07f200b381f9802ce07fa00b38438802ce079a06528057c161c015f04210057c1f04015f012d0057c04ac015f076f0057c2cb401d900ad8094802b6025604308054c14bc015305d10054c14c40153076b0054c14cc015305d50054c0444015301170054c046c015300ed0054c20340153076f0054c1e8c015307bd0054c1fb4015307b303d440296074600a584b880296140e00a58314802960baa00a5830e8029602be00a580ac80296028600a584c48029614ee00a580bb8029616aa00a5844c82022003b03a3000ec25c4003b053b000ec0f8c003b0767000ec14dc003b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3c90062c1bcc018b06230062c00ac018b00bf0062c18a4018b05eb0062c1754018b061d0062c189c018b05ef0062c1d94018b00ed0062c1dc4018b076f0062c1f6c018b07bd0062c1ecc018b07a90062c02e4018b03a10062c24c4018b0b430062c1ba4018b06d10062c25f4018b09730062c0184018b03c500ad402fe079200bf82c4802fe0b0e) (ReplayFast.packedGroup 0 0x62c14cc018b))))
def a17 : List (Nat × Nat) := [(14,0x2bc1420980498044012007), (15,0x2d40280130093026806002200d), (17,0xafc09300f804401e004), (19,0x36295f812601f00e806c02e004), (25,0x2b810007f03b01b809e03e01800bc04c01f), (26,0xce6110049815009e030010004401c008), (27,0x2e015e0a00498044012007), (40,0xd8a0eb06682bc126091038819809c030), (44,0x47c15c04f01f00c005e02a010004401c007), (45,0x6c508f024c09e03e010007c02c00e), (56,0x1fe0cf05f02bc12601e), (62,0x6c508f024c09e037010007c02c00e), (70,0xb4c09c043807c036004), (74,0x71707803ac0e0023), (76,0xd505d828013a09a), (78,0x62009702b80dc030016809801c00b), (81,0xcc056024011a08a), (82,0x1c0c2c00e0067828412607203081780b0050), (83,0xcf057828c12208c), (84,0x24c12006102a014409e007), (85,0x6c508f024c09e03b010007c03400e), (86,0x1f009804981840b2057), (87,0x5b0270130093030816406c022), (88,0x6c5339824c0fe07103701a00ac05402600ec06001f), (89,0x73024c1200660260120020007), (90,0xcf057828012601e), (92,0x5d00b0047813c09303081780b6050011008002c00e), (93,0xe406782bc14009c049823004201f), (94,0x72033c15e0a00498244118010), (95,0x2c006102f01540a0020), (98,0x16008f027412606102f01580a0048010005801c007), (111,0x8003fc1ec0ee075833c1600af), (115,0x36202d8126036), (116,0x5b82bc152093), (118,0x6730498150098048), (119,0xe383fc1d60cd04982440e2031), (120,0x3b01d60bb05802b411802c), (121,0x730338190093), (123,0x38e0e606682b812602e)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7a30067c1c4c019f019f0067c1c44019f00d50067c14bc019f06d10067c072c019f00cf006dc034401b707b5006dc297401b70197006dc023c01b70acd006dc07c401b70759006dc22b401b708fd006dc1dd401b707ad006dc267401b702810360403460db200d183898034601aa00d18379803460a6600d1850280346016a00d181fd80346074600d184ca80346126200d1800e80346085a00d1821f8034600a600d183928034602ca00d184a780152019f06d10067c1c44019f00d50067c0f24019f06270067c188c019f08d30067c00bc019f088f0067c05a4019f01ef0067c056c019f01590067c1a1c019f01330067c163c0fa500c384d98030e076200c3830e8030e091600c383138030e0c4600c382478030e0c5200c383798030e140e00c3853b8030e15de00c382958030e111600c383b88030e0e2600c383888030e092600c384048030e01aa00c382ea8030e12a200c380618033e01ca00cf83688033e009e00cf80688033e08d600cf83578033e01b600cf84698033e005e00cf84478033e01a600cf80f78033e019e010380dd8040e0fa2010383e98040e0ee6010385bd82caa01b70951006dc26cc01b70713006dc067c01b700d5006dc1bcc01b70533006dc0f2401b706d9006dc089c01b70983006dc02d401b700db0081c0e8c020709950081c24c4020701710081c0564020700530216403460da200d184d980346076200d18313803460c4600d180cb80346011e00d180688040e03e6010383718040e165607d28027c1b44009f09b30027c1874009f048b0027c189c009f06230027c123c009f06290027c2bbc009f052b0027c222c009f07710027c1f14009f076f0027c1ef4009f07130027c067c009f07110027c124c009f08090027c0354009f06f30027c14cc009f052f0027c0e54009f05ed0027c17ac009f053d0027c0124009f00430027c013c020706d90081c10b4020707d10081c1f4c02070a090081c2654020707730081c0744020702530081c02d402070b7b0081c0f04020707b50081c07a4020701f10081c07dc020706890081c270c0d4100e583798039601ca010380248040e00860103836c8040e157a010384ca810b201cb07130072c123c01cb06290072c1bcc01cb0a070072c29dc01cb0aef0072c14ac01cb07110072c187401cb048b0072c189c01cb06230072c222c01cb07710072c1f1401cb076f0072c1ef401cb09b30072c254401cb00c30072c0394020705d50081c1af4020703b10081c0404020700db0081c033c020706bb0081c0f5c16050101830e80406091601018313804060c4601018247804060c520101837980406140e0101853b8040615de01018295804061116010183b8804060f8a010183b7804060f7a010183d9804060f5201018389804060e220101806a804060a66010182ea8040601a6010180b88040601f60101836c8040616860101855f80406157a0101806580406087e010181fd804060746010183928125a01f708d3007dc00bc111d00e581d8803960de600e584c080396124200e5855e803960f6a00e5846980396005e00e5802480396011e00e584478039601a600d0806ac1bcc01ab0a07006ac18a401ab05d5006ac187401ab0627006ac188c01ab03e1006ac26bc01ab09bd006ac278c01ab0973006ac262401ab08f7006ac23bc01ab06d1006ac29dc01ab00c9006ac1af401ab007f006ac123c01ab0aef006ac1c4c01ab048b006ac125c01ab052b006ac222c01ab0711006ac1dc401ab07c5006ac1dbc01ab07bd006ac032c01ab06d9006ac00bc01ab00e1006ac035401cb097d0072c248401cb09230072c2dfc01cb07b50072c039c01cb008f0072c012401cb00c30072c223c01cb00d30068403560c3a00d58379803560c5200d582ea803560da200d585038035614ee00d5835e8035600fe00d58245803560c4e00d5831180356091e00d58577803560a5600d58445803560ee200d583e2803560ede00d583de8035601c200d5838980356019600d5836c80356005e00d5806a80396160600e581c2803960d7600e581b58039606de00e5832980396090600e58072803ee009200fb806d803ee01a6088e8072c11e401cb09dd037a4036e076200db806d80396018600d08070c17c401c305eb0070c1ddc01c309a30070c277c01c3035b015d4036e140e00db81d38036e011e00db8159811aa01ab06f3006ac18a401ab05d5006ac281c01ab0a77006ac1af401ab007f006ac1c4c01ab00cb006ac1b6401ab002f006ac189c01ab0623006ac123c01ab0aef006ac14ac01ab088b006ac0f5c01ab035d006ac0d7c01ab0653006ac039c01ab06b7006ac012401ab06bb006ac223c01ab00d3006ac033401ab03a7006ac023c01ab02b302354032e0c5200cb82ea8032e122e00cb81958032e160600cb835b8032e06ba06528041c0e6c0107002f0041c00f40107088f0041c020c00a9007f8503801fe14ee007f830e801fe14de007f803f81cfa01930a070064c29dc019306290064c17540193061d0064c126c01930899024a403160c5200c582ea80316140e00c5853b803160d7a00c582f8803160bda00c582f5803160c3a00c584ed8031604a600c58187803160e7e00c5803f8031608f200c584918031606be02c4803fc281c00ff0a77003fc18a400ff05d5003fc187400ff0755003fc0d5400ff089f003fc0cdc0ca500798503801e614ee00798314801e60baa0079830e801e6085a0079844c810ca00d306f30034c01a400f3069f003cc26bc00f30973003cc223c00f306d1003cc1b6400f30931055e401a6018a0069805f801a6073e00698298801a60792006981ca801a60bde00698064801a61262006984cb801a60db20069803c801a600fe006984d7801a61362006982cd801a602b2006980348032e025a00cb8217821aa019303c50064c0e7c019306f30064c14c4019303950064c17ac019305ef0064c01840193097d0064c24d4019306e90064c0e84019300790064c01fc019309b10064c166c019300690064c121410d5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x8d30068c00bc01a3088f0068c05a401a3015b0068c056401a301330068c04ec01a307d30068c049c0ec9008f81d88023e0c3a008f82458023e0c4e008f83118023e091e008f83148023e0de6008f85038023e14ee008f85778023e0a56008f84458023e0ee2008f83e28023e0ede008f83de8023e0e26008f83888023e0baa008f836c8023e157a008f80688023e122e008f81958023e132a008f83da8023e1606008f82168023e011e00db81eb8036e129e00cc8067c125c019f061d0067c122c019f06270067c188c019f048f0067c18a4019f0aef0067c14ac019f088b0067c1dc4019f07c50067c1dbc019f07bd0067c1ddc019f09b30067c1754019f05330067c1ecc019f07a90067c1fb4019f) (ReplayFast.packedGroup 2 0x11f061d0047c122c011f06270047c188c011f048f0047c18a4011f06f30047c281c011f0a770047c2bbc011f052b0047c222c011f07710047c1f14011f076f0047c1ef4011f00c30047c0384011f04970047c26cc011f07130047c067c011f07110047c0354011f03c90047c033c011f01010047c023c01a3))))
def a18 : List (Nat × Nat) := [(39,0x1fc0f0072024c0e006101d80dc02e007), (52,0xb0047813a09303081780ac050010005801c007), (60,0x40019e09804981f00e0018), (63,0x4001f20f1077033c126070), (65,0xbc05802780f807002000f8064010007), (71,0x2000f9078024c0e006101d80dc02c007), (98,0x2000ff07c833c14009904981c006c018), (100,0x4001f00cf04981f00f0070), (101,0x8003fc1fa0f9072033c13e093), (106,0x4982040c2007), (112,0x62007e83e4126034), (125,0x8f01840bc04f01f007c02c007)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5d81d08017615e2005c8062c0f24018b04890062c108c018b04650062c11d4018b04870062c1154018b095d0062c24ec018b012f0062c243c02f5007b830e801ee0c4e007b81e280c7a00bb03a1002ec189c00bb0623002ec10ec00bb0419002ec1c5400bb09b1002ec2df400bb073103ed4012e07be004b81d88012e140e004b853b8012e0d9a004b830e8012e113a004b83148012e0be2004b82f68012e0baa004b82e68012e0592004b837a8012e0ca6004b844f8012e0cbe004b839f8012e0702004b852b8012e0d76004b836981b2a008703b10021c18a4008705f10021c17b4008705d50021c188c008706d90021c2824008709850021c0b24008706b10021c1974008706530021c19c40087065f0021c0f7c0087032b01c0400f60746003d8469800f60dd2003d84c281b62000b06f30002c281c000b0a770002c0014007b06cd003f400160de6000580218001608f200058002800f60746003d8469800f60dd2003d84c281b62000b00430002c11e4000b00290002c2774000b07130002c1874000b048b0002c189c000b06230002c123c000b06290002c1bcc000b0a070002c29dc000b0aef0002c14ac000b088b0002c1dc4000b019f0002c1c44000b00d50002c0f24000b00c30002c05a4000b0005001ec1c54007b0039001ec1b64007b0985001ec24c40dd100398368800e6091e00398314800e615de00398295800e60e2600398313800e60c46003981d0800e6005e003984ba800e6111e0039803d800e60096003983e8800e60fa6003983b9800e60b360b868014c2774005305f10014c17b4005309230014c0d7c0d610005837980016140e0005853b8001600860005823c8001613ba000580618001602da000580b18001602d20005830e80016091600058313800160c4600058247800160c5200058577800160a5600058445800160ee2000583e2800160ede000583de800160f660005838980016033e00058388800160be2000582f680016000a00298014800e6007a0039801c8017601f6005d8368801760772005d81af81ac2005309dd0014c1c4c005306f30014c17c4005305ed0014c1b64005309850014c1ba4005306b10014c26440053035f0014c0fec005306d10014c00a400bb0a19002ec2e4c00bb07ad002ec03a408d50005837980016140e0005853b8001600860005823c8001613ba000580618001602d20005838980016091e000583148001615de00058295800160e220005821680016000a005d8062801760da2005d801c801760db2005d84c281ba200730627001cc188c007303a1001cc00bc00730975001cc223c0073007b001cc012c0073005d03e9400160e260005830e80016091600058313800160c4600058247800160c5200058577800160a5600058445800160ee200058216800160e22000580cf8001608f2000584ee800160186000580b48001602c60005801c80016061e000583e38001601d60005806d8001603ee00058249800160a66000581ca800160be2000582f6800160baa000582e6800161302000584ca80016132600058164800160d620005836c8001607f6000581d38001607ae000581b08001606be0005801780016000a00e58329803960da200e5842280396109a00e581e680396147a00e584fc80396009600e582db821ca0073042d001cc27740073061d001cc122c00730627001cc188c0073048f001cc18a400730aef001cc14ac0073088b001cc1dc4007307c5001cc1dbc007307bd001cc1ecc00730713001cc281c007305f1001cc17b4007305eb001cc1754007305ef001cc094400730253001cc0e2c0073020b001cc26040073098d001cc2654007303fb001cc1ac4007306d9001cc00a4007300390072c0d8401cb0af10072c285401cb038f0072c194c01cb04830072c0b4401cb07750072c197c01e100db84ee8036e018600db80b18036e02d200db830e8036e091600db83138036e0c4600db82478036e0c5200db85778036e0a5600db84458036e0ee200db83e28036e0ede00db83de8036e0f6600db83898036e033e00db83888036e140e00db82f88036e0bda00db82f58036e0baa00db82f78036e078200db80688036e085a00db80478036e04a200db81298036e132600db821f8036e071600db84c08036e131a00db84ca8036e07f600db83588036e0db200db80148036e007200db81b08036e15e200db850a8036e071e00db83298036e090600db81688036e0eea00db832f803c201a306f30068c14cc01a306290068c188c01a3012b0068c04b401a3018b03b24030e0e2600c3830e8030e091600c383138030e0c4600c382478030e0c5200c385778030e0a5600c384458030e0ee200c380cf8030e0e2200c3806a8030e0de600c382998030e079200c380ad8030e02b200c381e08030e019e00c3838a8030e011e00c380958030e025a00c380c581d92011f05ed0047c17ac011f042d0047c265c04a5004383898010e0c3a004382458010e0c4e004383118010e091e004383148010e0de6004385038010e14ee004385778010e0a56004384458010e0ee2004380cf8010e0e220043806a8010e0792004382f68010e0bd6004380478010e0906004380218030e00aa00c384698030e005e00c384a58030e111e00c380b48030e02b600c380ac8030e078200c3806180346085a00d180678034613b600d1812980346132e07148067c189c019f06230067c04d4019f013d0067c1f4c019f012703b24030e11a600c381d08030e01aa00c383798030e0a6600c383148030e0c4600c383988030e025a00c380c581d9200ab0043002ac1c4c00ab019f002ac035400ab06f3002ac14cc00ab06d9002ac2b0400ab092d002ac0fec00ab06e9002ac239c00ab0995002ac24c400ab042d002ac014c00ab094f002ac000400ab00550061c05940d41004383798010e0092004380218030e0db200c382168030e125a00c384ca81ba2011f06f30047c281c011f0a770047c023c018700490061c010c0187004f0061c1b6401870abd0061c26540859) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xdb81d98036e07be00db85038036e14ee00db80028036e0d9a00db830e8036e0eaa00db81aa8036e113a00db80218036e007a00db81e58036e0baa00db83148036e113200db81e48036e0be200db82f58036e0bde00db83298036e068600db844f8036e14ce00db83308036e0cbe00db81dd8036e14d600db83068036e070200db83368036e0ece00db81e38036e0d7600db80178036e0da600db803d8036e00c200db80628036e023600db81168036e07e600a88062c0354018b06f30062c14cc018b03c90062c18a4018b061d0062c189c018b06230062c031401b7005d006dc05a401b700bf006dc056c01b70159006dc02b401b7018b006dc1d9401b70771006dc1f6c01b70135006dc04cc0881) (ReplayFast.packedGroup 2 0xe581d8803960be200e582f6803960cba00e5832d80b0201b703b1006dc1bcc01b7061d006dc281c01b70a77006dc1d5401b706cd006dc0d5401b705f1006dc17b401b700db0072c0d8c01cb065d01604036e0de600db80258036e13c200db84f88036e13de00db846d8036e11b2))))
def a19 : List (Nat × Nat) := [(2,0x2000f904981c00c2007), (20,0x7f83e416e093), (28,0x11e07f03c01c80e004982000e005e028008003e007), (30,0xcf05b824c0c2021), (33,0x2000f807703b41d20e406782dc12601e), (37,0x10007f83c419e0be05c02dc126070), (42,0xd340f005d824c0e006102f00dc03c007), (46,0x11e05d027013009304001840bc05001d808003e00e), (61,0xfc0700374198093), (71,0x3c01b00b804e824c0e0018), (97,0x16007803901700930380184040007), (98,0x3f01f00e405d02d015c0ac04e026012606102f0140090038010007c01c007), (103,0x1bb8d3409303081740b201d), (104,0x1a681c80930308164032007), (109,0x10007f83c417c0b704981c00c2007), (114,0xe907382f816e093)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x9383148024e0c3a009382258024e08860093821a8024e157603ec8018c03540063005d0003c001c006309030018c25340899000781dc8001e01aa00078003800c6088600318227800c6089a0031821a800c6088e00318222800c612b20031809f800c6035e003184e2800c6121e003180eb800c603c209128003c0ee4000f00d50003c022c000f00650003c000c000f00930003c001c0063008702374001e0182000784c08001e0772000783798001e0b9a000780188001e0eb2000780838001e032e000784218001e0da20007802482af2000709810001c235c00070a070001c0e2c000700030003c001c01b7073b006dc08ac07d1008782388021e086e008782308021e12ba0087809f8021e138a008780d78021e1226008780f08075a00cb08fd0032c23ec08a1005d823b801760f82005d823e8017608f6005d8229801760872005d82248017608e6005d8231801760ede005d84ae80176035e005d809f80176121e005d80438017611fe005d8076801760dae01d68000c1bcc0003061d0000c281c00030a770000c1d54000306cd0000c0d54000300050000c18a4000305f10000c17b4000305d50000c0ec400030001002ec235c00bb09b7002ec248c00bb005d0032c1cfc00cb089f0032c194c00cb065d0032c196c0585005d81d880176140e005d8314801760be2005d82f6801760baa005d830e801760b9a005d83118017614ae005d819c801760d96005d833880b0a000306f30000c281c00030a770000c0014000306cd0000c1874000307550000c0d540003089d0000c010c0003003d0000c0ec4000306290000c17c4000305ed0000c1754000305cd0000c188c000300db0000c1b440003014d0000c25d4000300e50000c194c000306710000c227c000306610000c0b14000302c10000c1cfc000303b30000c27bc000309e10000c1b2c00030a6b0000c27ec000307670000c000400bb03ed002ec0ffc00bb03e9002ec04bc00bb00070041400060de60001801e80006140e0001853b80006000a00018366800060c3a000183aa8000606aa0001844e8000600860001806d800060da2000180a68000612ea000182f8800060762000182f6800060c46000183148000601ca0001833880006058a000181d98000613de000182ea800060ca6000183308000613c2000182e6800060582000183658000613f60001844f800060e7e00018535800060ece00018000801760152005d8369801760722005d82f58017611b2005d82f78017611b6005d81e4801761132005d803d8017600c2005d81dd8017613e2005d832f801760cda005d806a801760a66005d83138017600ba00658056801960316006583c1801960eca00658076801960a4e006583b8801960ede00658511801960fb6006583de801960ef2006584808019600ca00eb83bb803ae12aa09f2802ec035400bb06a1002ec05a400bb0165002ec017401d706930211400060b0e000181f980006084a000180008020a0153011b0054c0fcc0151) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x2f0001c1b44000703b90001c01240007088f0001c0204000700d30001c07bc0007072b0001c024c0007008b0001c000c01830a170060c0334018301b501ff4024e0da2) (ReplayFast.packedGroup 0 0x2f855d80fc20007))))
def a20 : List (Nat × Nat) := [(0,0x4001e20b704981c00c2007), (1,0x10007f03e01a00bf05b02b015009c049824011808002f014009e03801b808003e007), (3,0xfc07c034017e0b405702b015009c04982300d8068030813c06e007), (23,0x2000fe079035016c09304801fc0e406402780d805a01d), (24,0x1f80f806802fc16c0b405702b015009c04982300d8068030813c098007), (46,0x3f01f00b605a02b81580a804e024c10006c0340184098036), (50,0xae056024c062029), (67,0xfc05a02b813809304001e40d806101f00e006002e), (73,0x2000fe05602a013809304801c809e028), (84,0x126090030814409e007)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

theorem allReplay {f : Nat → Bool} (h : Good4 f s0) : Good4 f s21 := by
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
  exact h21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1504 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1504 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1504 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1504 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1504 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1504 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1504 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1504 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1504 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1504 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1504 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1504 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1504 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1504 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1504 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1504 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1504 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1504 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1504 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1504 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1504 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1504 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1504 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1504 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1504 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1504 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1504 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1504 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1504 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1504 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1504 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1504 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1504 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1504 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1504 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1504 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1504 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1504 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1504 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1504 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1504 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1504 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1504 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1504 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1504 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1504 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1504 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1504 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1504 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1504 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1504 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1504 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1504 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1504 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1504 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1504 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1504 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1504 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1504 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1504 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1504 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1504 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1504 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1504 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1504 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1504 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1504 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1504 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1504 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1504 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1504 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1504 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1504 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1504 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1504 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1504 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1504 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 9, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1504 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<4937) : outRef i%2≠0 → outRef i/2<1504 ∧ newAt (outRef i/2)=i := by
  by_cases he0_39 : i<2496
  · by_cases he0_19 : i<1216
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
      · by_cases he9_14 : i<896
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
            · by_cases he12_13 : i<832
              · have h := routePg12 ⟨i-768,by omega⟩
                rw [show 768+(i-768)=i by omega] at h
                exact h
              · have h := routePg13 ⟨i-832,by omega⟩
                rw [show 832+(i-832)=i by omega] at h
                exact h
        · by_cases he14_16 : i<1024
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
    · by_cases he19_29 : i<1856
      · by_cases he19_24 : i<1536
        · by_cases he19_21 : i<1344
          · by_cases he19_20 : i<1280
            · have h := routePg19 ⟨i-1216,by omega⟩
              rw [show 1216+(i-1216)=i by omega] at h
              exact h
            · have h := routePg20 ⟨i-1280,by omega⟩
              rw [show 1280+(i-1280)=i by omega] at h
              exact h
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
            · by_cases he27_28 : i<1792
              · have h := routePg27 ⟨i-1728,by omega⟩
                rw [show 1728+(i-1728)=i by omega] at h
                exact h
              · have h := routePg28 ⟨i-1792,by omega⟩
                rw [show 1792+(i-1792)=i by omega] at h
                exact h
      · by_cases he29_34 : i<2176
        · by_cases he29_31 : i<1984
          · by_cases he29_30 : i<1920
            · have h := routePg29 ⟨i-1856,by omega⟩
              rw [show 1856+(i-1856)=i by omega] at h
              exact h
            · have h := routePg30 ⟨i-1920,by omega⟩
              rw [show 1920+(i-1920)=i by omega] at h
              exact h
          · by_cases he31_32 : i<2048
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
        · by_cases he34_36 : i<2304
          · by_cases he34_35 : i<2240
            · have h := routePg34 ⟨i-2176,by omega⟩
              rw [show 2176+(i-2176)=i by omega] at h
              exact h
            · have h := routePg35 ⟨i-2240,by omega⟩
              rw [show 2240+(i-2240)=i by omega] at h
              exact h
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
  · by_cases he39_58 : i<3712
    · by_cases he39_48 : i<3072
      · by_cases he39_43 : i<2752
        · by_cases he39_41 : i<2624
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
            · have h := routePg42 ⟨i-2688,by omega⟩
              rw [show 2688+(i-2688)=i by omega] at h
              exact h
        · by_cases he43_45 : i<2880
          · by_cases he43_44 : i<2816
            · have h := routePg43 ⟨i-2752,by omega⟩
              rw [show 2752+(i-2752)=i by omega] at h
              exact h
            · have h := routePg44 ⟨i-2816,by omega⟩
              rw [show 2816+(i-2816)=i by omega] at h
              exact h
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
      · by_cases he48_53 : i<3392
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
            · by_cases he51_52 : i<3328
              · have h := routePg51 ⟨i-3264,by omega⟩
                rw [show 3264+(i-3264)=i by omega] at h
                exact h
              · have h := routePg52 ⟨i-3328,by omega⟩
                rw [show 3328+(i-3328)=i by omega] at h
                exact h
        · by_cases he53_55 : i<3520
          · by_cases he53_54 : i<3456
            · have h := routePg53 ⟨i-3392,by omega⟩
              rw [show 3392+(i-3392)=i by omega] at h
              exact h
            · have h := routePg54 ⟨i-3456,by omega⟩
              rw [show 3456+(i-3456)=i by omega] at h
              exact h
          · by_cases he55_56 : i<3584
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
    · by_cases he58_68 : i<4352
      · by_cases he58_63 : i<4032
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
      · by_cases he68_73 : i<4672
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
            · by_cases he76_77 : i<4928
              · have h := routePg76 ⟨i-4864,by omega⟩
                rw [show 4864+(i-4864)=i by omega] at h
                exact h
              · have h := routePg77 ⟨i-4928,by omega⟩
                rw [show 4928+(i-4928)=i by omega] at h
                exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<4937 → wantedMask (newAt (0+i.val))=get4 s21 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<4937 → wantedMask (newAt (64+i.val))=get4 s21 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<4937 → wantedMask (newAt (128+i.val))=get4 s21 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<4937 → wantedMask (newAt (192+i.val))=get4 s21 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<4937 → wantedMask (newAt (256+i.val))=get4 s21 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<4937 → wantedMask (newAt (320+i.val))=get4 s21 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<4937 → wantedMask (newAt (384+i.val))=get4 s21 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<4937 → wantedMask (newAt (448+i.val))=get4 s21 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<4937 → wantedMask (newAt (512+i.val))=get4 s21 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<4937 → wantedMask (newAt (576+i.val))=get4 s21 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<4937 → wantedMask (newAt (640+i.val))=get4 s21 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<4937 → wantedMask (newAt (704+i.val))=get4 s21 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<4937 → wantedMask (newAt (768+i.val))=get4 s21 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<4937 → wantedMask (newAt (832+i.val))=get4 s21 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<4937 → wantedMask (newAt (896+i.val))=get4 s21 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<4937 → wantedMask (newAt (960+i.val))=get4 s21 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<4937 → wantedMask (newAt (1024+i.val))=get4 s21 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<4937 → wantedMask (newAt (1088+i.val))=get4 s21 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<4937 → wantedMask (newAt (1152+i.val))=get4 s21 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<4937 → wantedMask (newAt (1216+i.val))=get4 s21 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<4937 → wantedMask (newAt (1280+i.val))=get4 s21 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<4937 → wantedMask (newAt (1344+i.val))=get4 s21 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<4937 → wantedMask (newAt (1408+i.val))=get4 s21 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 32, newAt (1472+i.val)<4937 → wantedMask (newAt (1472+i.val))=get4 s21 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1504) : newAt i<4937 → wantedMask (newAt i)=get4 s21 i := by
  by_cases he0_12 : i<768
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
      · by_cases he9_10 : i<640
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
  · by_cases he12_18 : i<1152
    · by_cases he12_15 : i<960
      · by_cases he12_13 : i<832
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
    · by_cases he18_21 : i<1344
      · by_cases he18_19 : i<1216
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

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
