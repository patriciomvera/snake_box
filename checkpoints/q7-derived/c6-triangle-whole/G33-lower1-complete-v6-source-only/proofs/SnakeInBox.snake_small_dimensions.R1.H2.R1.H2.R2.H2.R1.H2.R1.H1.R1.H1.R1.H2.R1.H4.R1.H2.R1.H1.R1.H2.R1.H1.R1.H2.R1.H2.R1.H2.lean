import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
  let v : Nat := (if page < 7 then (if page < 3 then (if page < 1 then 0x22010e8435909a1d302110850213435509907841c006fc7f61f881431d607570cac4f30c945c80c984f00ca45c7434d097082020d082d0b742581d607603fb07641da143c1b614401b505643fa05e442604d41d2055815508bc22d08b012c04ac12a06a81a907a81a1067819d048411f else (if page < 2 then 0x19186341a706992de06a31a6cb7d2ddcad90b5833b0ce43382dc8b812b10ac30900b71053112d43686a71adc9361ad49fc1ad89fd29bc9171a5c9181a509ea1a54a5c1a5891617348871724885296c5cc221912c436450214184f81f944f513d89e61f90989104c93e0cc48830cb432e else 0x4684d292fd0a172860a632990ca147351b94589137438d0a82f9c9f627d0c8b470d1b8458513643d50e2429cb9f24c092d24b092b2ea091a246c9232480b832e18c9e46d0b1620a8890223cc9c1fb07ea321075045b105d44cd0f2437d0c24290b9e1aa86b01aac6b82e9d1972cd4633)) else (if page < 5 then (if page < 4 then 0x3a48e363ae4e373a40ec538e0eb71a3c6861a0c5bc16fc5091430eaa3a8cea213984e93a04e780c6431a0c6c31c387c225389ce1d3870a8b2a30a8f2a34a902a4ca8e2a44a942a551d2473d1bb44e50e529f4a7b29e8a833064c1b47411ce46e916344e10e442a4c0329aca69472d1b5 else 0x2a80aa82a70aa12a90a9d2a88aa52a9ceca3ce4ec73d60ec83dacec93af4f2d3ae8f2b3da4ebc3cb0a59295ca563ab0e943a18e8825fc98224e8f4838f8f0a38e8f2938f0f083cd8e3d3c24f27244090a24189053ca087721e08793c647f01fc47f33c78f1a3c5c7d51f607523c00e39) else (if page < 6 then 0x3518d39404cf704034f6f3dc500c403d03d400cd063d70f5e3fecffd40c0f55338ccde3380cdf3cf4f3f3d04f423cd0f333cc90383264f143c4902a3160c563154c083014ec43b0cec24020bf53a78e9c3fd8e473918e453f38b6a2e3cb8e2e60f973edcad83b48a9e2a8ca9a2a98a9b else 0x15c04e012ac48a0fc83ed0f843bb0dd83640b8d1d33f30b703e38ab13e08a88354cd5034f8d2b3430cff3398cad3260c5d3070c102ea8a8729d4a6528189f2264094324e492422448021d986b91a905d4148c43a0cf82440410f843e14f883e18f893e2cf873e28f8c3e34d4c3528d47))) else (if page < 10 then (if page < 8 then 0x4c7d31e1a451f34c6d31a17191ed4c5d31647911e34c4c34547813114c411d70074d2c34fccf83330c793124c423140c2c2f38bc92f10bd22ef4bb42cc0a4d291ca312878a12268499425d895323288bf21b085420e079d1cb470d19dc655193464218b462218385e216cc5ad1664589 else (if page < 9 then 0x492134b4d28b18490934949052404d18add4d0133f4cf933d48bd33c4ced22d4ce933929692264ce133748913364cd49e5488d3344ccd2214cc933126212164cc132f485132e4cb4911484d32c484932b484532a4ca487f48313284c9d20a4c99325480520047fd1fe4c886bc47dd1f6 else 0x4db4ce74a0936c4dad2804da936933952764da136749d13664d94c9a49c536449bd362320926e49b1360317926b4d7d35e49a535d4d70c5c497935b497535a49713594d60bf64961357495d35649593554d50bd949552544d4d2534d493512eb124d4d4134f492d34e2db524a4d35249)) else (if page < 12 then (if page < 11 then 0x3598d6435b8d693594d6333c4801327c7ff32747622b38acd3220acc320cca41aecca03228c872ff04152f08bb02eb8c022f943440f34bff0f30be20f2cbc12ebcbad006cbb92c98b202b90ade06b01a3049411e041437b06f41b404f413401e4040353d37234f53714a34d224a19284 else 0x2e14b7940851d424b8bd52e707352dd88884088a5e34a8ff33fa4c5a3fc898d4a512934a3d2870014fea31fcbd63bb09f33fa0df947593454d113424d04f4f3c94f2440ecfbb40e50373c1cf0540acee140f102f40b101f3ad90093a38f9d3a30ff73944ff835e0d7735d0d7335bcd6a) else (if page < 13 then 0x1a985c22df8b89069c91f1a7401c21d0020007c01e35d41b321c8d3121cc81016ec5ba35f01d43600d7d16e41a60818d7f3b80ede2e2810c3f48e343e0c216225c69835240d33de8f793d1ce4b3b74f75241cfde3b58f7b0904684358800721e90484069024074c20c351400d409d025 else 0x1373080cd6b086c5173df43320808d682a5ca9235e833d35c4d7035e433c35d800000687d4209c9262dbcd7e2dd4d7b3200e4a393800e0040cd91d70e483b7ccd83370cda393cd4d350c32804a40192d3c1a8399c218398cb6e39906ba4110a7633845ca2dfcc89))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 7 then (if page < 3 then (if page < 1 then 0x4d5858a4d593564d593564d59356075c2054d593564d593564d580102f913564d593564d593564d5935624fc5d44d58d84354d3564d593564d593564d593564d5832b4d593561ae08834d58336083c32e4d593561b201334d58c182f8c8960044be22d049422f94bd8073c0001428be1 else (if page < 2 then 0x3d0d356084031d4d593564d58d982e2d3564d593564d593564d58d89361cb954d593564d593564d593564d593564d593564d593564d593564d593564d593560ced3561a953564d593564d58bb34d593564d582064d586aa4d593564d593564d593564d5935635f02124d593564d59356 else 0x362d3564d5935622153564d593564d593564d593564d593564d593564d593564d593561ff93564d593564d593564d593564d593564d593564d593564d585c520313564d593564d593564d593564d593564d593562fb031e4d593564d593564d593564d593564d581a64d593564d59356)) else (if page < 5 then (if page < 4 then 0x4d593564d593564d593564d593564d593564d593564d5935636393564d593564d593564d593562e353564d5935636213564d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d59356226d3564d593564d593564d593564d593564d593564d59356 else 0x4d593564d593564d593564d58b864d593564d5935649605ce4d593564d593564d593564d593564d5874634512184d59356171d3562e30d951a253564d593564d593564d593564d593564d593560c713564d593564d591fc4d593564d593561a20beb4d593564d593564d58d974d59356) else (if page < 6 then 0x48c93564d593564d593564d593564d593564d5922f4d593564d593564d593564d593564d58d8a488921f2fa91f049ed35649893564d593564d593564d593564d593564d5924d4d593564d593564d593564d593564d593564d593564d593564d593564d58cf903513564d593564815356 else 0x2ec09414d592994d0128d4a0527649a46ad4d5928e415d3564d593564d593564d593564d593564d5920d4d593564d593564d592174d593564d5921e488522e48c523a4d593564d5935649653564d593564d592564d593564d593564d593564d593564d593564d58b604d5935648ed356))) else (if page < 10 then (if page < 8 then 0x4d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d58b803514b92170c01b4d58a882e4d3561b293563fc92754d5935649a13563251255498d00647bd2022fa4ffd49390372e1c745 else (if page < 9 then 0x4d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d59356 else 0x4d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d59356)) else (if page < 12 then (if page < 11 then 0x4d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d59356 else 0x4d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d59356) else (if page < 13 then 0x4d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d59356 else 0x13564d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d593564d59356))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 7 then (if page < 3 then (if page < 1 then (0x2080c405e02d97847e5e11d9784465c0ae03700f806002f015009a5c0ae03700c005e02a013003a5c0ae03700f806002f015003a5c0ae03700f806002f013003a5a11d968446580ac03600f006002d0150033b01680ac017780b405600bec05e02d015f103480c40539c05e027003e701b80a404f9c05e029013e102080840238408202100cc101080640238408202100ec101080740230404201d00cc1010807c0230404201f00ec7c23b1f088c7813c03e010007c03401600747813c05e01f008003e01a00747813c05e01f008003e0160074742331d088c700b803c010007403401400647013805c010007403401400647013805c01e008003a01a00a47013805c01e007403401400647013805c01e008003a0140064201f00e806fb00e806c017d807c03a01bf807403600b8c02600b002000c80580280088c02600b0038010006402c014e4032017004ee01f00c805fe01900b801e2009002800c004001100700322009002800c004001100700222009002800c00400110060022780bc02200f9e01f008803ef00f804401f3c02200f003de011007801fe011007801ef008803c017f008803c0176807402200db403a00d005da011006802fa011006802e48044012007c8044012007,0xe5a0e2c0e160e000dea0d860d220cbe0c5a0c440c2e0bca0b9d0b700b430b150ae70ab90a8b0a5d0a2f0a0109d309a509770949091b090508ef088b082707c307ad0797073306cf066b060705a305760549051c04f0048c042803fb03ce03a2033e02da02760248021a01ed01bf019201660139010d00e000b30086005a002c0000) else (if page < 2 then (0x15e06f01f80c005f02d015803d5e06f01f80be05a02b013803dfc0be04f00fdf02b813c03ffc0be057027ff030817c03f840be04f00fff030817c09f840be057027d401a0070030014409c04c0245401a00600288138098048008710308144023c40a204f008e1028813c023c40c2051027e781bc0be04fcf02f813c08fbc0be04f023e7814409e00fcf02f814409f8e067023801e8212fa084768008002080f8078038018008304102041010e08204082031c102080f40438204101e80e70408203f010e0810407e039c102080fc07bfc07e03b017ff02080fc03ffc08203f017c101f80bc03ffc08203f01bc101f80dc03ffc08203f01dc101f80ec03f0407e03b017fd02080f403bf408203d016c101e80b403b0407a035016fd02080f40770407a03b00ec101e80ec05b3b097cec23b3a05d00f807803b01900a80353a05d01e807c03c01d80a8035e408203900cf902080e40530407202900cc101c80d4033e408203901bc101c80dc0530407203701af501c80d402bd80dc06a033e204101880478810406202d820310168046080c405e011,0xca50c410bdd0baf0b810b530b250af70ac90a9b0a3709d309a509770949091b08ec08bd088f08600831080207ec07d607720743071406e506b606870658062905fb05cd059f05710543051504e704b9048b045d042f040103d303a5037703490333031d02b90255022701f901cb019d016f0141011300e500b8008a005c002e0000) else (0x2f61538103f81f40f77a07d01f80f807b03901a80b57a07d01f00f607203501680757a07d01f80f60720350168075fc0f606b01dff03e81ec077fc0fa07b035de42e3790b0de428379097de423b79088de01f008003c81d80e806802c5e01f008003c81d80e805801c5e01f008003c81d00d005801c7f03c81dc0cf710b3dc42c3710a0dc425f7108fdc423b71088dc01e008003881b80d80680285c01e008003881b80d80680185c01e008003881b80d80500185c01e008003881b80d00500185c01e008003881b00d00500187103681a40a3bc0ce04f017ef035813c05ffc0e206f017f1037819c05fc40de067027f103781ac09ffc0e206f035db42bf6c07601f00e006d03501900996c07601f00da06a0320130059f40e206d016fd03681ac05bf40e206d035f903881a4053c40d2067014f103781a40cf6607301d80dc068033811804d630a2d8c20761097d8423f6108ed8423361088d801c008003081780b80580285801c006102f01700b00500105801c008003081780b80580105801c008003081700b00500106102f81440430206102f8146be151af03780fc06002f81680ac04eaf03780c005f02d015809c01e,0xd920d7c0d4d0ce90c850c210bf30bc50b970b810b6b0b550b3f0b290b130aaf0a4b09e709b909a3098d09770961094b0935091f08bb085707f3078f072b06fd06cf06a106730645061705e905bb05a5054104dd04af04810453042503f703c90365034f03390323030d02f702e102cb02670203019f013b010d00de00c800640000))) else (if page < 5 then (if page < 4 then (0xe10608284133820a104c8247841820a104ee0828413a091c10508274133c20c1050827f0414209f048e0828413e09dde05f028013e09a04b007b7817c0a004f826811c01ede05f028013e096047007af014009d04d025011801cdc05e028013a0940460072e813c09c04d824811401ada05d0278136092045006b6c17609f04ded827c13a09bbb04f8274137700a004c825812808800c6c02e014009904a0220031ae0b704f825edc13e09904bd8028012208e0460220021a00a004882381180880086802c012208e0460220021a00b0050024411808800868833c12208fae04f024011e08a043003b3c15e09f047e782bc12208fcf04f824411f020710308106040f2061020c081e40e20418103e81840830207d0388106040fa079020c081fc0c20418103f81c40830207f03c8106040fe07d020dfc2fb7f0b8dfc2c37f097dfc23b7e07f02000fe07a03b01b807d7e07f02000fe07a037017807d7e07f02000fe076037017807dfc0f605f01fff03d81dc0bf0207f03d817efa179be85c6fa161be8506fa12fbe8476fa111be03f010007d03d01d00d805cbe03f010007d03d01d00b803cbe03f010007d03a01b00b803cbd85b6f615f,0xdc00d910d620d330d040cd50ca60c770c480bf20b9c0b460af00a9a0a4409ee09bf09900961090b08b508860857080107ab075506ff06d0067a064b061c05ed05be058f05600531050204d304a4047504460417040103eb03d503bf03a9034502e1027d024f022101f201dc01c601b0019a0184016e015800f40090002c00160000) else (0x6082e416204180830417a041c105e8284083820bd05881070417a0b9020e082fc142041c105f82c4083820bf05c81070417e0bd020ff830417e09fff06082fc15f820bf057827ffc1820bf05be082fc16e09fff06082fc177820bf05d827ff41820bd04efe830417a0adc105e82b413b820bd05a82b7f41820bd05de082f417609dc105e82ec15bf40be05e02ec1640aa01d7d02f81780bb0590268075f40be05e02ec15409a01d5e82ec15609bc105c82a4133ee0b7053825fdc16e0b304bde02e016a0b20520250069e80bc05c02d414809401a7902d81680b30510248065010788304163e20c10588247c41820b1054e082c4152091f106082c415b820b10568247041620ad054f883041620afc105882bc123820b105782a7041620af056f702f81600af055029805ddc0be05802bc15408e0177702f81600af053023805ddc0be05782a814c08e0176082f41620adbc05802b41540a404600b3b01780ad055029011802cec05e02c015a0a404600b2f41760ad055dd02b81580ab0510228055d40ae05602ac14408a0157502e815c0ab0510228055d60bb05782afac1760ad055f582bc15a0abb805802a414c0a404400a3a01700b00548290110028e605b02a014e0a2043009b9c16e0af053f08304142091,0xea70e780e480e190dea0dbb0d8c0d5d0d2e0cff0cd00ca10c720c430c140be50bb60b870b580b290afa0acb0a9c0a6d0a1709c1096b093c090d08de08af0859080307ad077d074e071f06f006c1069206630634060505d605a7055104fb04a5044f042003ca0374031e02ef0299024301ed01be018f0160010a00b4005e002f0000)) else (if page < 6 then (0x7f83e81ec0ee06f02f80fd0007e83e81d80dc05e01f3f41f60ed06eff83ec1b60bbff07d83ac1b7fa0fb06d82eff41f60eb05dfe83ec1d60dbff07e83ec1b7fe0fd07d83afe41ee0e906cfc03dc1e40e606b02d80edfe0f706b82dffc1ee0e705bff83dc1ce0d7ff07c83dc1affe0f907b839ff41f20f505ac001e20ee07603a01a0070f107703b01d00d005801c2000f107703b01a00b00384001e20ee0740340160070ff077833c15ffe0ef07382bffc1de0eb057ff83c41de0affd07883b415bfa0ed07582b7c41da0eb056fe83c41da0ebfa07703b01d60ca05501abe41e20e9054f883a41ce0a9f907883a41cf0007083781b80d80500182000e106f03701a00a00304001c20de06c0340140060fc07003741b40d40660173f01ba0da06a033013805cfd070837413bfa0dd06d8277841ba0db04efe83841ba0dbfa06f03701b60ca04d016be41c20d904cf083641ae099f907083641afe20e10688247c41a20cf048f0834419e091f1070834419fdc0de068033c19408e02777833c11e04fd1067823c09fbe0d1067813f7c1a20cf063f5836c19e0cbe706b831c08f0006082f81780b80580282020c10508106020c10588107041620a1020c041820b9020e082e4142041,0xe3b0de50d8e0d5f0d300d010cd20ca30c740c450c160be70b910b620b330b040ad50aa60a770a2009ca0973091c08ed08be088f08600831080207d307a4074e071f06f006c1066a061305bc0566051004e104b20483045403fe03cf03a003710342031302e402b5025f0230020101d201a30174014500ee00be008e005f002f0000) else (0x17409c04280e8039fc09804281f80313008502a8062d013008501a0063f810a07e009fe02140f8013f004281c00277408501d004e7810a01e009ce0214038013900428154021c60e073c19dcf02771c18dc7023704181c1020404103fe07ffd03efd81efdc0efe6073f1038f681b7a40d3c2061df02fee8177440a37e03fbd01edd80eee40736e037b501ad980cec40635e02fad016d580ae9c04f420219f00fce80766c0372e01791008c7803e1400b0107883841830107c83841830107c83c41830107e83841830107e83c41830107e83e41830107f83841830107f83c41830107f83e41830107f83f41830007f83e81ec0ee06f01fa000ff07d03d81bc0be03f4001fe0f6077037817c07e,0x861082507e907ba077e074f072006f106c2069306640635061f060905f305dd05c705b1059b05850570055b05460531051c050704f204dd04c804b3049e04890474045f044a04350420040b03f603e103cc03b703a2038d03780363034e03390324030f02fa02e502b502850255022501f501c5019501650135010500ae00570000)))) else (if page < 10 then (if page < 8 then (0x16e8b4f6e0b4b0f027803d698b2221db4c593b4859187013801cb2457d10cd922bfd902bed7e2b4884ebe159c4275f0ad30902480255a0aa6211ad0555acc553a54205810108004fe07e02140fc07cfe07982140fdfc08503f01cff81e008503f01c3f810a07e032ff038010a07e0307e038010a07c03079838010a060f007002140e0060fe04281f80abf808503e0157e010a07802af982140abe008503801578010a06002ae702140aa04efe05d02140fc03afc05d02140f803af005d02140e003ae005d02140c003aba04281540756c08502a80dae816c08501d00dbf816808503f00d2d010a05501a7002b810a0600175702140aa02efe05602140fc02cf005602140e002cac04281540595008502a80a3f810a07e011c28154047fc09e04281f803d3c085032807b8013c085030007a7810a05500f5d027810a03a00f5b027810a03600f57027810a02e00f4f021404601efe04e02140fc01cfc04e02140f801cf004e02140e001ce004e02140c001c,0xb8d0b750b5d0b390b140afc0ae40ac00a9b0a830a6b0a460a210a0909e509c009a8099009780954091808e908ba087e084f081307d707a8076c073d070e06df06bd068e065f063005f405b8057c0540051104e204a6046a043b03ff03d003940358032902fa02cb02a9026d023e020201d30197015b011f00f000b40078003c0000) else (if page < 9 then (0x69a34289374d1a1f4c1a164c06601334519d4493a28cefa20ce6249d0c671124e84338c900c8024660326e5e325e5c324e5a323e4c31b88ef2618e72518df2418cc477920c6b918c671d02e80758e0c46237c70625c6c623c6861f11be34310e3230fc6c0b601b62430788d712184711183f10182c46b880c1b878c171a02d0069840bf622fc205fdc1c5fbc185f7117e0c2fce0a2fbc5c0ae0175fc2f388b6fe17a6fd179445b7e8bcf7e0bc622dbf05e5bec5e38b015802cbd05d3114de82eade62e9de42e788a6f21746f1173eea16fc447748b7a223ba05bb111dce2dc888ee716ee22051008ade169c43f6e8b4a21f,0x78b0766074e0736071206ed06d506b0068b0673064f0637061f060705ef05ca05b2059a0575055d0545052104fc04e404cc04a7048f04770453042e041603fe03d903c103a90385036003480330030b02f302db02b70292027a0255023d0218020001e801c4019f0187016f014a0132011a00f500d000ab0086006e004a00250000) else (0x7663a9ce40f20397563a089c7ab1d0faa1d07a91cf44e3d48e7fd40e7b3803c00e1d08e5a26be8472fe8072de7c729135f3e395f3c394cd40ea03572e38c899f961c67951c544cfca0e2b3303980cdc60e06265e286ff132f14380cc80e40327043778987821bc7811bbf801bac4c3c00ddbbf8dd73003800c1bc0db625bde06ddddc6d912deee36deec36b896f761b67751b5e5a06d016b6e1b1c4afb70d93b68d8a257db46c7db06c312bed8362ed6361cac0d602b6c83598957631ac44abb18d67b10d5e255d886b1d846af9501a8054d6469d127eb234feb034eeae34c893f571a6e4e067013b4f1a2449ba78d17a70d0e24d,0x7a3078b07670742072a071206ed06d506bd06990674065c0644061f060705ef05cb05a6058e05690551052d050804e304cb04a70482046a0452042d041503fd03d903b4039c0377035f033a0322030a02e602c102a90284026c0247022f021701f301ce01a90191016c0154013c011800f300db00c3009e00860062003d00250000))) else (if page < 12 then (if page < 11 then (0x11a08589042d182164c10b1608587042fb039fb03580afd81bc0d7b40d602bf606d035e7023809fb819c08fbc0ce047ee06f033e9033811f781a40cfd606bb101c80d4066032008b981af9819f5819fd817c0b75402bd40ab740ab640abb605bd702bd480e405a02b01500256c027cc0b75c027cc0af54027cc0ab6c0ab5c0ab4403201500980480026502ae5026d5026d5024cd024ec01e00bac01a00b9c012007f004801e1400b1804e3005cc0171801e60078c00b3002cfc0fe03f7923bfcf80fc03e77e3b5f7c3b389e67807c01e3b51d544e7d98ea2273,0x6c906b4069f068a06750660064b0637061605f505d405b3059205710550052f050e04ed04d8048e047a046604520431041d040903f503e103cc03b7036d035903450331031d030902f502e102cd0283026f025b02470233021f020001e001c001a2018d017a0167015501420130011d010b00e700cf00ab0093006e004a00250000) else (0x71c0ce04fe3815c09f7381cbca0e069c33885c01e00cc06402000fa07903881b80a00309684ac055e807150e003a81cc04fe807150750398047a70ce20e5038814409f7007802000fa071037014008202dd34671072df01f808003f81f40e805c02080ef9683c81d407f03e81ef4d19c41abc58ce22570720353820e106f03601a00b10304b425606ade01f008003e81e40ec05802080d7c989ffbf89f7b589e7ab89ce04022009002800c004d8467106a69a33881974d19c40ab5f81477807c02000f207602a80e3f01f00f507903901a9d80b005682a814808ce7071b3b19873a197f39197738196fcc167f60eb055f783ac157f60ef075f683ac197f60ed075f783b41d7ee0e7053f4839c14fee0e9073f903a81cc0e40517983afcc1cfd60e7f3072fd836c137f60dd06dfb835c12fee0d7063ec835c12fee0d906bf903681ac0d40496d835f9410baa085cd042e482169410b2a085,0xabb0a980a750a5d0a4709a0097c093008f108a50834080f079e0752072d06ee06970673060205ea05d205ba05a205580533050e04e904d1047a043103e803d203ba03a2038a0372035d033b031902f702d502b30291026f024d022b01ef01da01c501b0019b017901570135011300f100cf0093007e00690054003f002a00150000)) else (if page < 13 then (0x28007f038810407c03c01c00a4041b10b2209c0498073771b0c12606102f813e6a13301c40de04fbc05002080f806002d00f806802200e005cd4266037813c05fbb8d8609302f813c03f26833810a04f0024580fd07583041600850165ce0428013960ce04280136c19c08500267306b033810b1708401820a0042813c01e00bc105e02ec15e0ad04280b33889cc4ca0fc06b033810a07cfd07883041780ad04280b2e00bc05802b414008504001c40dc05502780c00590e036c1780a004280736c1780a004e82140395f010b8209e04e02040bc05c020808003e01d00d0038019acc10ba70ce6085ba059104e0214039a70ba05912a98924142085006802ec20c104f02700bc05c020808003e01d00d005001db18d12085ff07903bc1c80cf0514001fe0ee07203781ae0be05d828a6a13301fc0de04fb9c005e3835c19fbe0cf047c041fe0dd06d03501980c19702b80dc06b02080f805e02d0077f83c81dc0e406f030417c0bb05b82bc14407e02080e806c02ebf01fc0ec06e030817808201f8003fc1e60de05f01fadc83681ac05a02b0016000ff07e83ac1bc0cf05f4001fe0eb06f036c19e0be8003c41dc0e806802c3c81740b40598288125e40ef072033c15e0a28003f41f40f407602f22e07702f81600a604700bb781b1c4ca1c7079033e000e106f03601a00a0ff07983b81bc0bebe04f007f0833c1820be04f825811c01eaa4084aa800a00300122c07582f01600a404600b25a12b03cf82839359839620050018008002200e00640017808203e01e00e006002000f806801d3f03e81dc0e106f030417c07e9702b80e406e03200f807603701800bc04401200700139f1c541d40e6d880e5,0x135a12e912aa125e122011971159110d10cf1077105210220ff30fc10f5c0f060ea00e4a0da50d5a0d110cf90c550c3d0c180bd90b660ac10a9c0a5309e209a4098c0969094708f0087f07b40750070606ba0663060c05c20579053004e6048e044203f803bc039b0338032002ee02960272025a024201eb016100fc004a00180000) else (0x7f03f01e00ba04f027012008504001fc0d805c027810407800e8f02780fe04f020807c0340110075d027813809b042c001f80fa07903c01dc0de06d034017c0ba05a02bc14e0a004f027012008503601a809e03c0077f02e813808503f007c0370007f83e81dc0de05f5c01e008003f81c40d804f0208047f81e00ba05a02bc14e08504001f80bc04101e007c03401100771c15e0ad055024010bfc0fc0780214102041fe07e0214102071020f001e4085f305782b4154085008fe82c015a0aa042fe830415e0ad0550217f01e00ed0750217c415e0ad0550214023e60ce042c8021402155025c06e02780f807603001780b40091403dc1ce0b004280a22c08083fc1e00c105802b410a0410164f826a0b804001fe0fb06f036c19e0be03881b80a00410186f0363899449c0f2027675042e9e3398330190071028813ea90217a11c640d40668003ec1ee0f207883841bc0d40678280125e40e106f835019e092aa812e05701b807c03001780b405200e00255402780bc01e0049c02000fd07c83c81e20ee07203401600a20384d42660b803c0100071037014006002b013f9037c1a80cf04f824bc81e20ef072033c1453804001e40e4068033c1600ad05482880e13804001d60d006782c015a0709c02000fb07b83c81dc0e406802c0144070ff079037c1a80cf0497041fe0fa07b03b81bc07eff07d03b81ce0de06082dc0fd10028013c09a030016808003e0118802400a0030014808002200e003ef035883500d4066032015009804801100133883c012607002774238c84b815c06602780f806002f007002f63824e5c0ae033811c07c030017803ae714ac12727039c09d5f0127b68d8a69c34d99c44aa1c70b1035819e0cb0390190096022e0a0f2de06c50bf024c10007f03d01b809e03e9c02000ee0760340160070f004001f40f407103701ac0b805002080c003bbc0d8a093030817c09ffc0de067,0x15d315081497145b132712d112871216114b110110b8106f104c10030fc70f7e0f420ef90ed70eb50e350dea0d6b0cab0c5f0c470bee0bd60ba40b190ad00a430a04096b08df0896084d07c1075c06d00687063005cd055c04eb045e041f0392037a031602f102cd02b501f401dc015c0104006d00210000)))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<891 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<4979 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank) i else 0x5001000000000000040000005001002180001000100080021000000000004000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<4980 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<4980 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<4980 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<4980 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<4980 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<4980 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<4980 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<4980 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<4980 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<4980 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<4980 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<4980 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<4980 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 59, refAt (832+i.val)<4980 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<891) : refAt i<4980 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<4980, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<891) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<4980, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<891
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d382678074e0d7e01d3824c8074e09aa01d38264808420397022700e5c0d7c0397030700e5c0d740397027d00e5c0c2c0397028900e5c0a1c0397035b00e5c03740397061b00e5c16240397058700e5c16040397057f00e5c0364039700f900e5c01b4039700fb00e5c19640397063b00f3403ee070600fb81c2803ee06fe00fb82f6803ee016200fb80aa801ca00db032f0036c02ac00db000b0036c028400db006d007dc01e401f7006b007dc01cc01f700b1007dc0ed401f7012d01db403e60afe00f982be803e60da200f980e6803e6039601d28079c089c01e7035f0079c0d7401e700dd0079c186c01e706c50079c16fc01e704690079c117c01e704510079c110c01e704350079c109401e704170079c195c01e703ed0079c0fd401e7058b0079c183c01e704cb0079c162401e7057f0079c15f401e7057b0079c147c01e703410079c09cc01e7026f0079c09d401e7026b0079c099c01e702630079c09b401e7038d0079c0e2c01e7036f0079c0fec01e7038f0079c0e4401e703890079c0e5401e704010079c124c01e704050079c102c01e7040d0079c104c01e704030079c108401e704270079c0fe401e704310079c04dc01e7043f0079c055c01e7044d0079c01fc01e7045b0079c181401e704670079c01e401e705bd0079c194401e7048d0079c127401e704a90079c047c01e704bf0079c151c01e700ef0079c12c401e706670079c0e4c01e7065b0079c036401e700a10079c1b4401e7029d00e640286063e00a180298028600160020804ec089c013b035f004ec0d74013b00dd004ec186c013b0553004ec0d1c013b0355004ec147c013b066d004ec1044013b041f004ec10bc013b043d004ec112c013b058b004ec183c013b04cb004ec1624013b0585004ec03ec013b00f9004ec03cc013b011f004ec1924013b009d0050c124c0143052b0050c0f1c014303bd0050c11b40143030d0050c11cc014300470050c16f4014304670050c116c0143045d0050c11340143044f0050c10fc014304310050c10cc014304210050c108c014304130044402760b16009d8307802760996009d82a98027601f2009d808f8027601e6009d807d80276044e009d81af8027606ba009d806e802760c36009d81a38027606aa009d82b980276040a009d8244802760a3e009d8336802760822009d820f80276085e009d821e802760896009d824e80276091a009d8328802760b7a009d82338027608b6009d822e80276089a009d822780276087e009d8218802760866009d8210802760846009d8209802760932009d8108802760992009d8266802760982009d814680276061a009d80238022604d6008981318022608ae008981378022604e60089821680226004a0089803f80226026e01568023c162c008f05890023c15ec008f05790023c147c008f06eb0023c0c0c008f06330023c191c008f03670023c19a4008f05c30023c163c008f059501b140096017600258193800960b06002582c0800960afa002581398009604de002581388009604ea002581338009604c6002582248009608ae0025809c80096026e0025805280096005e002580268009600e60025803e8009601420025802380096013a0025819080096004a0089819a802260112024380ed8090e048603788150c0b340543026b037540a360b16028d81eb80a360a1e028d81e880a3609fa028d82ed80a36099e028d828680a3609aa028d828480a3609ba028d828180a3609ee04e88113c147c044f03690113c17e4044f03610113c037c0cd5021182528084609720211825580846097602118250808460b1a04b08102c147c040b066d0102c1044040b041f0102c10bc040b043d0102c112c040b04590102c1194040b05bb0102c11bc040b05870102c1614040b047d0102c11fc040b04710102c11e4040b052902364078e0b1201e382bc8078e0a3e01e381b38078e0cd201e382e18078e0b1e01e381b08078e051a036280abc160c02af057f00abc15ec02af057700abc184c02af041d00abc084404390139832b804e607da013982c0804e60afe013982bc804e60aee01398327804e60cb2013980f4804e6064601e2809bc160c026f057f009bc0cb4026f0065009bc08740839011f825e8047e0952011f82578047e097e011f82508047e0b1a04b0808ec1b44023b057f008ec15f4023b02a1008ec0804039900e1836f8038606be00e182c5803860af600e18135803860dd600e1816880386059e05a4806ec038401bb00dd008ec0d9c023b036102e1402de010e00b7804180e82016700b3005bc02dc0759004982bd801260aea004981958081200330589000cc161c00330579000cc16640033058f000cc0ad400330591030f4000e0da2000380278000e00320003828f8000e078e000381ea8000e06ee000381cd8000e0772000381e98000e07a2000381d18000e0166000380438000e01ce000380138000e02920003809b8000e0272000380708000e0ab6000380228000e0cee0003808e8000e023e000380248000e0ba6000383508000e003e00038001814ca004f06d10013c013c004f05810013c15f4004f014f0013c054c004f01570013c007c004f00470013c0344004f00270113c0c84044f01db01be4022e0662008b83688022e0b06008b82bf8022e065e008b836a8022e0dba008b836f8022e06ba008b81af8022e0452008b836c8022e0b8a008b810e8022e069a008b836b8022e067e008b81298022e04b2008b812d8022e04fa008b813d8022e04de008b82ae8022e0b5a008b82d78022e0b62008b81128022e044e008b818e8022e0dca008b82e18022e06ca008b81b38022e052a008b831e8022e038e008b83758022e0dc6008b83778022e0a92008b83788022e0552008b81a28022e0dea008b81dc8022e07b2008b81cb8022e0756008b81c38022e07a6008b83768022e0166008b80278022e010e008b80738022e0dce008b80708022e0292008b80a88022e02ae008b80ca8022e0072008b80688022e01160184837ac1b8c0de9) (ReplayFast.packedGroup 3 0x26780f080e4a01ff0347007fc03fc04cf005b0133c151404cf054b0133c153404cf03bf0133c0f1404cf010b0133c05640bd9024381b78090e06ea024381b98090e03ba024382f68090e06da024380a7802820397022700e5c0d7c0397035500e5c0d1c0397035900e5c15cc0397055300e5c0274039700f300e5c011c0397030d00e5c074c039701cb0121c15c4048700650121c0dc4048703b10121c0ecc048701770121c03bc0487017f02a24074e040a01d382448074e0b1601d382c48074e0b0e01d382bd8074e0a3e01d381b38074e0da601d383388074e03c601d382e18074e09fa01d3823c8074e0b4a01d382fe8074e0bfe01d382ea8074e0a5a01d382978074e0aba01d3827c8074e0926))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x26782b98099e0aa60267804e8099e01e6026780238099e050e026781448099e03a60267807c8099e061a026781838099e04fa026781858099e06b60267806c8099e01ba0267830d8099e0b12026782bc8099e065a026782b88099e049a026781288099e02ee026782dc8099e02fe026780c08099e04860267807f8099e0a8e026780778099e0b1e) (ReplayFast.packedGroup 0 0x99e067a026781138099e06ba026781af8099e06aa026781a38099e06b2))))
def a0 : List (Nat × Nat) := [(1,0x1fc0f006782e81700ac050027812008504001f80d804f02080f003e01a), (12,0x4001f80fb07b83c81bc0dd068028010a05c), (18,0x174047423611603fc1820bf05702140dc04101800bc03e00e), (19,0x17107f02e014009e048021410007e028010407c03c018007c03400e), (35,0x4001fe0fa06f02f810a07e), (36,0xe605b02a014e085), (54,0x3f01e00ba05702140dc05002080c005e02d015007402200e), (68,0x5d011d08d845c22c07f830417e085037010403e00e), (69,0xaf05682a8120085), (78,0x8503d817c09e01f), (80,0x880140082030016807402200e), (89,0x1740b6042810407e01f), (91,0x1e00ac0428104062011), (110,0x1bc0be04f), (112,0x4001fe0fa079037815e085), (121,0x7f82fc10a07202f816809e01e), (124,0xcf058028010a010), (125,0x7e03c01740ae04e021410006e028010406002f01680a803800e), (127,0x5782a40fc078038010a08003f01c80dc05f02d01580a00410168078024011), (142,0x1e20e106082c010a010), (143,0x3781b1c0b4056), (155,0x8b01780b004280ec05e02b), (156,0x17401780ba050027810a01c), (171,0x11602f01740b0057021405802a), (229,0x1fe0ba05702140f605f02780c005e02d), (233,0xce04281c80b404f), (241,0x79039c19c085), (258,0xd34085), (264,0x3771b140b4056), (275,0xe002140be04f), (289,0x3f01e00bb04d821410006e028010406002d00f004c02200e), (307,0xff05d82140f605f02780c005a02b), (326,0x70307f02140fc072), (336,0x4001fe0fa07883781820af)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5182a5801460b12005182bc801460642005180eb8014603aa005182c78014606f60051832d8014600a200288113c0f04044f06df0113c0d74044f05810113c15f4044f00910113c0264044f03af0113c0dec044f01d500ed403fe078600ff81e0803fe0dbe00ff81af803fe03ea00ff82bc803fe0a7600ff81f2803fe08b600ff8226803fe087e00ff8218803fe084200ff8209803fe0af600ff81cc803fe080a00ff8205803fe07fe00ff81fb803fe07de00ff81f5803fe07c200ff81ae803fe0a9e00ff82a5803fe0a3e00ff8336803fe082200ff820f803fe086600ff8217803fe087a00ff8227803fe089600ff822e803fe0b0600ff82be803fe01f200ff8041803fe01fe022781138091604ee024581228091e0b92024780b18091e012e024781a58091e040e039c8122c0f04048b06df0122c0d74048b00830122c0d7c048b054f0122c1534048b045b0122c1134048b043f0122c10c4048b04210122c104c048b051f0122c19b4048b04110122c107c048b042f0122c10f4048b044b0122c1174048b06570122c0fb4048b01650122c065c048b00a10122c193c048b02550122c097c048b04570122c17a40789022781e08089e0dbe022781ae8089e0106022781e18089e06be022780fa8089e0a9e022782a68089e0a960227822d8089e089a0227821f8089e0862022782108089e08260227828f8089e0cda022782088089e083e022782178089e087a022782258089e08ba0227832b8089e07da022782c08089e0afe022781458089e0676022780b08089e02ca022780cb8089e0142022783278089e03d2022780f38089e0562022780ee8089e078a022782f48115a01ff0269007fc098401ff0265007fc10b401ff0457007fc112401ff06cf007fc024401ff016900b0403de078200f7836f803de06be00f781ae803de0a9e00f782a6803de0a9600f7828f803de0cda00f78208803de087e00f78218803de084600f7820f803de085e00f78220803de0b1600f782c4803de0b0600f782bf803de050e00f7813e803de050600f7818b803de063200f78189803de078600f782e3803de077e00f781e2803de02fe00f782f3803de087600f78309803de015200f782ee803de025a00f780cb8061201e302050078c122401e3051f0078c19b401e304110078c107c01e3042f0078c10f401e3044b0078c116401e304650078c16ec01e305890078c161c01e305850078c125c01e304990078c123401e304930078c14ac01e3052d0078c11b401e304790078c120408e100ef8102803be091200ef82c5803be0c1e00ef82c4803be01de00f1807b803c601e200ff81de803fe098200ff8249803fe099a00ff81088126201df02050077c122401df05890077c0f1c01df028d0077c0f3c01df04930077c132401df00ef007fc0844093100f382b9803ce0aa600f380e9803ce013a00f38113803ce06be00f381ae803ce068e00f381aa803ce0a3e00f38336803ce082200f382c5803ce0c1e00f381ac803ce01e600ff8023803fe050e00ff8144803fe061a00ff8184803fe048600ff8120803fe0b7a00ff8233803fe08b600ff8226803fe087e00ff8218803fe084600ff80bb803fe01fe024581698091605fe0245830e808fa048704cb0121c12a40487011f0121c12e4048700ef0121c133409810241832880906091a024182c4809060b0a024183248090608e60241823680906093a024182958124a047f0353011fc0cc4047f051f011fc19b4047f0411011fc107c047f0431011fc10cc047f0421011fc104c047f0213011fc071c047f0623011fc07ac047f05ab011fc165c047f024701744084e0cae021381f68084e07ea021382bd8084e07f6021381c48084e080202138205810120397061d00e5c0cc40397035900e5c0d7c0397035d00e5c162c0397057b00e5c15e40397033500e5c18a40397023f00e5c0cf403970339031b405fe0b06017f82c0805fe066e0240807fc089c01ff035f007fc0d5401ff0347007fc0d6401ff0573007fc154c01ff009d007fc03cc01ff0047007fc0c3401ff051f007fc19b401ff0411007fc107c01ff058b007fc183c01ff04cb007fc162401ff00ff00bfc10b402ff03a700bfc0e9402ff043300bfc03bc02ff049300bfc10fc02ff011f00bfc127402ff044d00bfc123402ff045b00bfc194402ff05bd0233403fe044e00ff81ae803fe06be00ff81aa803fe068e00ff81ac803fe0ae600ff82a9803fe013a00ff8079803fe008e00ff8143803fe051200ff80e9803fe01f200ff8040803fa02ef035f00bbc0c2c02ef035d00bbc0a1c02ef06cb020e403fe044e00ff81ae803fe06be00ff81aa803fe068e00ff81ac803fe0ae600ff82a9803fe013a00ff8079803fe008e00ff8143803fe051200ff80e9803fe01f200ff8184803fe061a00ff8183803fe050600ff813e803fe061600ff81ad803fe01b200ff806e803fe0c3600ff82c5803fe0b1200ff82c1803fe0b0200ff82bd803fe0af200ff82bb803fe065e00ff80e5803fe067a00ff8133803fe04e200ff8122803fe048600ff807f805de02ee017f82ae805fe0426017f8128805fe0b72017f819a805fe0b8e017f8323805fe0b4a017f8351805fe047e017f819b8090201ff017f007fc060401fd0245819e80916065e024581138091606ba024581af8091606aa024581a38091606b2024582b9809160aa60245804e8091601e60245802380916050e024581448091603a60245807c8091606120245818680916060e0245813e809160616024581ad8091601b20245806e809160b16024582bd809160aee0245812780916049a024582dc80916042602458323809160aba024582cf8091605fe024580bb8091606a6024580bf8091603020245807f8091606de024580f780916048a02cd82cb80ba204e302270138c0d7404e300dd0138c186c04e305890138c160404e3057f0138c15e404e305470138c03bc04e303930138c0f2404e303cd0138c0f2c04e305ed0138c163c04e3014f0138c078404e300a10138c07a40701) (ReplayFast.packedGroup 3 0x3ed00b4c05d402d3056b00b4c0ec402d306e900b4c077402d3014f00b4c02840c9d00ff81e0803fe0dbe00ff81af803fe03ea00ff82bc803fe0a7600ff81f2803fe08b600ff8226803fe087e00ff8218803fe084200ff8209803fe0af600ff81cc803fe080a00ff8205803fe07fe00ff81fb803fe07de00ff81f5803fe07c200ff81ae803fe0a9e00ff82a5803fe0a3e00ff8336803fe082200ff820f803fe086600ff81e1803fe01fe01698199805a604fe01698113805a602c2016980b48091602de0245803080916045e0245811580916077e024581ce80916024e01468030c10b400c300730030c18e400c300710030c019c00c306bf0030c01840c29005181e0801460dbe005181ae801460aa2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5f82768017e0b12005f82bc8017e045e005f80e38017e0456005f81168017e077e005f830c8017e03da005f81ce8017e0da2005f80b48017e09c2005f835f8017e0b3e005f80928017e028e005f80a78017e02b6005f80508017e0242005f832d8017e00be022782c78089e03ae03ae80b4c0efc02d303c100b4c1b7c02d3035d00b4c195c02d3) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x5f81998017e0426005f80fa8017e0cae005f81f68017e0af6005f81cc8017e080a005f82058017e07fe005f81fc8017e0ae6005f827e8017e0baa005f827c8017e09ba) (ReplayFast.packedGroup 0 0x5f81e08017e0dbe005f81af8017e06ba005f81398017e04f2))))))
def a1 : List (Nat × Nat) := [(40,0x43811805e02dc14009f04b82140aa038), (47,0x38c97401c20de06782c415e08504001fc0f607603701540a004f02300b403c00e), (48,0x74238c955045c12e05701b808203e01800b401c004), (119,0x3f81c0085039017c0b404f), (120,0xd88085), (121,0xff04281ec0be04f), (123,0xe5a620080838410a08003f81ec0ec055), (127,0x1d08e3264808003e01c20cf04f821410007f03b01b80aa05002780f805a00e), (187,0x4581c108083fc10a02c), (191,0xf405e02e016a085), (229,0x1c107f83b81bc0be05a02cc15e085), (265,0x2e8027810a01e), (287,0x60c07c03dc1e40ee06f033c17c0b0057828010a01e), (288,0x1b18ce6085), (289,0xe086c7070017c0b404f)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x63f007bc163c01ef0569007bc158401ef0565007bc169401ef0657007bc0fb401ef03f9007bc1b7c01ef035f007bc0d7401ef0551007bc153401ef0423007bc10cc01ef045d007bc133401ef0347007bc0d5401ef0583007bc15fc01ef041d007bc03dc0243012100adc0f1402b700f300adc184c02b7033300adc08a402b7028500adc0a1c02b7027300adc10b402b7022700adc196c02b7062d00adc003c02b7032500adc02bc02b7005300adc001402b7028d00adc00d402b7019d00adc01ec0d290121820e8048607820121836f8048606be012181ae8048604ba012183378048601fe0121832f80486050a0121826080486077e012180748089a01ef041d007bc0f0401ef06df007bc0d7c01ef035d007bc160c01ef057f007bc048401ef04c1007bc03dc02b7025d00adc19bc02b702c900adc197c02b7033300adc08a402b7028500adc086c02b703bf00adc10b402b7022700adc0cb402b701c100adc051c02b7000f00adc055400e900f7820e803de078200f7836f803de06be00f781ae803de0b0600f782bf803de078a00f78079803de0c2600f7811a803de050a00f68090c1074024305730090c0f04024304fd0090c17540243058b0090c14c4024304cf0090c1354024304dd0090c13a4024304fb0090c1b7c0243035f0090c0d74024303550090c160c0243057f0090c037c024300ff0090c0f14024300f70090c03cc024302850309403fe06ae00ff812e803fe062600ff8164803fe055602fc807bc0f0401ef06df007bc0d7c01ef041d007bc089c01ef035d007bc0efc01ef0087007bc160c01ef057f007bc0f1401ef00f3007bc184c01ef065b007bc08a401ef0287007bc09cc01ef0053007bc001401ef042d007bc18b401ef06e1007bc051c01ef014f007bc003c0c1500f382b9803ce04a600f3813e803ce04de00f3822b803ce0c5a00f380b980a3201bf06df006fc0d7c01bf058b006fc15ec01bf034f006fc0c6401bf06af006fc0a6c01bf0235006fc0b1c0d0d005f82b98017e0782005f827e8017e0baa005f82a98017e01e2005f81088017e0992005f82c58017e0a62005f82678017e09aa005f826e8017e09d2005f827d8017e0dbe005f81af8017e0c1e005f82658017e023e005f81208017e0b7a005f82338017e08b6005f82268017e087e005f82188017e0842005f82098017e0a3e005f83368017e0822005f82118017e068e005f82bd8017e0c36005f806e8017e013a005f80e98017e01e6005f81098017e01be005f806c8017e01de005f81468017e03ea005f80cd8017e033a005f80cc8017e01ee005f802f803fe083a00ff8113803fe01fe012181a7804860d5e0121814d80486046a01218343804860d5601218165804860bce03c4807fc0c7c01ff051f007fc19b401ff0411007fc10c401ff0423007fc107401ff0573007fc0f0401ff04fd007fc175401ff04f9007fc137401ff06df007fc0d7c01ff035d007fc107c01ff0433007fc160c01ff057f007fc0efc01ff00ff0090c0f14024301730090c05c4024305e70090c0ec4024306bf0090c167c0243020d0090c094c0243008b0090c08740243021b0090c10b4024302310090c0d340243039d0090c1ba4024301250090c01740243015b0090403fe077e00ff81e0803fe0dbe00ff81ae803fe010e00ff828f803fe0cda00ff8208803fe086200ff8211803fe083a00ff82bc803fe0a7600ff81f2803fe084200ff8209803fe0af600ff81cc803fe080a00ff8205803fe07fe00ff81fb803fe07de00ff81f5803fe07c200ff81af803fe083e00ff8219803fe04ba00ff8123803fe01fe02088113c1b44044f0233007c40826083a020981e0808260dbe020981af8082606ba020982c5808260b06020982be808260af60209828f80826063e020980298082600420209800f80826000a0209830a808260d3e0209800080826073a020981bd80826046202098124808260cde020981048089e040e022782d48169201ff03bf007fc0f0401ff06df007fc0d7c01ff0583007fc15fc01ff0079007fc053c01ff0149007fc197401ff034d007fc08a401ff021b007fc10b401ff032d00394017e08b6005f82268017e09ba005f807b8017e0782005f836f8017e06be005f821f8017e0862005f82108017e0826005f81098017e03ea005f82b98017e09fa005f82ea8017e09d2005f827d8017e09f2005f81ae8017e0aa2005f82a68017e01fe005f802f8089e01f2022780418089e044e024d812280936048e024d8192809360156024d80508093600a6024d800580936007e00348123c195c048f03ed0123c1604048f057f0123c193c048f025f0123c0ac403cd024581df8091607820245836f8091606ba024582a7809160a9a024581e280916015a024582f680916025a024580ca80612044f03c10113c1b7c044f035d0113c03e4044f00830113c153c044f054d0113c162c044f057b0113c0d3c044f06af0113c0a6c044f062b0113c0b5c044f061f0113c1ad4044f02c10113c0d34044f02a70113c0f14044f039d0113c0dec044f00ad0113c0254044f00570113c0614044f019100684017e0782005f836f8017e06be005f82188017e0842005f82098017e0426005f80fa8017e0af2005f829d8017e07ca005f82bd8017e0732005f82028017e0816005f81ff8017e07ee005f81f78017e07d6005f81f08017e0cae005f81f68017e07f2005f82b98017e09fa005f82ea8017e09f2005f81ae8017e0a3e005f83368017e0822005f820f8017e0866005f82c48017e0666005f813c8017e00be022780308089e00f2022780aa8089e02d20227814d8089e04760227830f8089e0da2022781518089e01420227832d8163a02d303c100b4c1b7c02d3035f00b4c0d7402d3027900b4c0ccc02d3057300b4c13f402d305d500b4c13e402d3035500b4c195c02d303ed00b4c0efc02d305ed00b4c052402d3014700b4c0f1402d3034d00b4c15ac02d302fd00b4c1afc02d302b100b4c049402d3064f00b4c0e7402d300a100b4c08dc0da1) (ReplayFast.packedGroup 3 0x4cb007bc154c01ef011f007bc090401ef05bd007bc119c01ef045b007bc113401ef043f007bc10c401ef0421007bc104c01ef057b007bc0e6401ef0405007bc102c01ef03ff007bc0fdc01ef03ef007bc0fac01ef03e1007bc03c401ef0211007bc132401ef0531007bc133c01ef04d5007bc15cc01ef03c1007bc13f401ef05d5007bc13e401ef04eb007bc137c01ef0653007bc161c01ef052d007bc11e401ef066d007bc104401ef041f007bc10bc01ef043d007bc112c01ef0459007bc119401ef05bb007bc161401ef052b007bc11b401ef0471007bc120401ef0491007bc017c01ef0691007bc135c01ef0365007bc170c01ef0361007bc0d8c01ef00d7007bc185401ef0589007bc121c01ef))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x121803d80486031a012180c280486025a01218277804860d5e012181178048605320121818e8018201ef051f007bc15e401ef053b007bc0f9401ef058b007bc183c01ef) (ReplayFast.packedGroup 0 0x1218199804860dbe012181ae80486015a012181af804860b16012182bd804860a3e))))
def a2 : List (Nat × Nat) := [(47,0x10a07b02f81580aa04f), (111,0x13803c81e20eb070833c15a085), (121,0x70311d03ac1bc0db067830417a0ad04281f40f6041), (123,0x10a07b02f81580aa02c), (127,0x3f41f40eb070836c1820ad), (144,0xe847192aa09c045c11d07e03c81bc0d0067832816208504001f40e806e02e013807c02d), (180,0x38c97402e011008003c01c20b104282000f606e02a814005a00e), (260,0x2aa08b02200fd04281540a0030016007402200e), (275,0x19e0c1056828010a010), (290,0x7e03c010a08003701540a002d), (291,0x17401fa0e1060828010a01c)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x32b823d80c8608de030982dd80c2608ca0309822c80c0e089602ff821e80ba6085e02d3820f80b460822024d812680b4605a202d3812880b4e07c202d3820380b4e07fe02d381fb80b4e07de03ea8126c0b44049b051d0126c093407c902d1814580b46081202d1820380b4607fe02d181fb80b4607de02d182e581012059f05350167c14dc059f02c1008f40b360a7e02cd82a180b360582011e8165c17ec059704110165c107c0597042f0165c10f40597044b0165c1164059704650165c17ac0b7502c7825e80b06099602778307809de0b3a068a8138c09dc04e3027102ef40ac604e202b1813b817d2051703fd0141c0fd404cb03ed010ec087404cb03e90132c0f9c04cb03e10132c09940507068f01f2409de093602778254809de0c1a02778307809de099604be8138c126c04e3060d0138c183c04e304cb0138c12f4095d026783068099e0c1e026782658099e097a026782568127a049b024d0133c1a4c07b9024d81268099e0c8203da8132c145404cb05190132c14440c290251828b809460a360251828981852049f053d0127c1504049f03510127c1a2c049f04cb008f409360a3e066c810ec0f7c021306c1030b403b601ee00ed81e0803b60dbe00ed81ae803b6078a00ed8056803b60a3e00ed82bc803b60a7600ed81f2803b60b1600ed8307803b6099600ed82a9803b6023e00ed8120803b60b7a00ed8233803b608b600ed8226803b6087e00ed8218803b6084200ed8209803b60af600ed81cc803b6080a00ed8205803b607fe00ed81fb803b607de00ed81f5803b607c200ed8078803b6042200ed8264803b60a6200ed8267803b609aa00ed82b9803b609fa00ed82ea803b609f200ed8275803b609be00ed8329803b60b0e00ed8296803b608f200ed8336803b6082200ed820f803b6085e00ed821e803b6089600ed822c803b608ca00ed82dd803b60b0a00ed8295803b608da00ed8238803b6090200ed8248803b600be00ed8348803b609ae00ed81b2803b60b8600ed81b0803b606c600ed806b803b60c2a00ed82c4803b6090e00ed831f803b60b1e00ed82b0803b60aca00ed832b803b607da00ed81fc803b606be00ed82a8803b60a9e00ed82a6803b6068600ed80768042603360109808280426050a010980848087602fa065a80cdc02b40337034f00cdc02140337012d00cdc052c0337019500c24041607820105836f8041606ba010581e280416015a0105828f804160af20105829d8041607ca010582c5804160c1e0105826580416023e01058120804160b7a010582338041608b60105822680416087e0105821880416084201058209804160af6010581cc80416080a010582058041607fe010581fb8041607de010581f58041607c20105807880416042201058264804160a62010582678041609aa0105827e804160baa0105827c8041609d60105826f804160ca6010582c3804160a5a0105823c804160cda0105820880416083e0105821780416087a010582258041608b201058232804160b76010582c2804160a56010582368041608e201058240804160922010583488041609ae010581b2804160b86010581b08041606c60105806b804160c2a010582c480416090e0105831f804160b1e010582b3804160ac2010582d28041609ba010582748041609f60105832b8041607da010581fc8041607ea010582008041606be010582a8804160a9a0105826680416068e0105827780416020a019b80c68066e032e019b80ad8066e062a019b80be8066e0c9e019b832d8066e04ea019b80fd8066e03e2019b83168066e0982019b81fd8066e01ea028c80bec0c9402fb000900bec03ac0069015b82a78056e0a96015b80b180f0a020b057b0082c162c020b03c10082c194c020b05870082c14b4020b04790082c147c020b066d0082c1044020b041f0082c10bc020b043d0082c112c020b04590082c1194020b05bb0082c1614020b052b0082c11b4020b04710082c1204020b04910082c121c020b04ef0082c1abc020b03430082c1b7c020b035d0082c0f14020b00ad0082c1624020b05790082c0d94020b05c30082c18fc020b058f0082c195c020b03ed0082c183c020b04cb0082c047c020b02410082c16f4020b04670082c116c020b044d0082c10fc020b04310082c1084020b04130082c0e64020b04050082c102c020b03ff0082c0fe4020b035f0082c1544020b054f0082c1534020b01850082c0484020b034d0082c059c020b06870082c0a24020b065b0082c0c94020b00090082c03ac006900ed81a1803b60aa600ed81a3803b6037200ed80be803b6020e00ed8081803b6020a00ec8090c0f04024306df0090c0d74024303c50090c02b40243035f0090c153c0243054d0090c152c0243058b0090c15ec024301850090c0d340243012d0090c13bc024306af0090c0b5c024303150090c058c0785010981e28042601ee010982c5804260af6010981e0804260ca6010982c3804260a5a0109823c804260a3e010983368042608220109820f80426085e0109821e8042608960109822c8042608ca010982dd804260b0a010982958042608da01098238804260902010982488042600be01098348804260b4a01098243804260b12010982bc8042606ca010982e1804260c7e010982c780426051e010981b0804260aa60109807880426042201098264804260a62010982678042609aa010982b98042609fa010982ea8042609f2010982758042609be0109826b804260aca0109829d8042607ca010983078042609960109808f804260482010982de8042608ce0109822d80426089a0109821f80426086201098210804260826010981cc80426080a010982058042607fe010981fb8042607de010981f58042607c20109826e8042609d20109827d804260dbe010981af8042606ba010982a7804260a9a0109821980426068e010981438042604e60109831680426051a010980ce80426033201208075c0d0c01d703470075c013401d700530075c042401d701010075c041401d5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4c501bac0ddc06eb037501bec14c40925037982d080de606f2037d826280df609a2037d82d18180a059703090165c173c059702cb026740de6096a037981b680de6094e037981b780de6096e061081bbc0dbc06ef04b701bbc12d406ef036d01bbc129c0bbd037581b980dd609a60375826880dd6098a0375825a80dd6094a037583008133a06e704c301b8c12cc06df04a301b6c0c2406db05d101b6c125406db048902f240da606ce03698127813f206cf04a901b3c0b0406cf04bf01b3c0b1c06cf04af030840b360d2e02cd816680f9206a3041901a2c10a4067b0437019dc111406730453019bc1184066b046b019ac1704066b04750158c120c04e3048f0133c09c404cf02b10133c099c0925) (ReplayFast.packedGroup 2 0x1bec13fc06fb04f301bec0dcc06fb04e701bec0de406fb0559027040de606fa0379828080de609fe0379827980de606f204fc81bec13c406eb04e301b9c1364059704d10165c1314059704b50165c1294059703730165c134c059702cb01bac122406eb049901bac134406eb))))
def a3 : List (Nat × Nat) := [(117,0xbe05a02b014409c04c024010404201d), (118,0x7e02f010a07b02f81580aa051), (130,0x1f80bc0580214100072038017c0b405602a814409c02d), (132,0x552), (144,0x2700be05e01f80d006782c010a08003b01a00aa02d), (173,0x5e01f008504001d80d0055), (190,0x4700be05c02d01580a204e026012008203c016807402800b), (205,0x1f808003e81d00e206e034017008202d), (270,0x57c), (294,0x5ce), (295,0xd8e073), (296,0xaa8023), (306,0x590), (307,0x6b3), (312,0x69f), (315,0x705), (321,0x5a4), (325,0x5b8), (344,0x68b), (352,0x6f1), (355,0x6dd), (357,0x714), (358,0xd8e212), (359,0xd8e055), (360,0x5e2), (361,0x5f6), (372,0x60a), (383,0x61e), (385,0x632), (388,0x670), (400,0x684), (405,0x698), (410,0x64d), (411,0x639), (412,0x625), (413,0x611), (414,0x5fd), (418,0x5e9), (424,0x5d5), (435,0xd8e0f3), (436,0xd8e272), (438,0x6c2), (439,0x6d6), (440,0x6ea), (441,0x728), (442,0x73c), (443,0xdd80d5), (444,0xecc072), (446,0xecc0ea)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x27701dec0b04077b016501dec09ec077b026f01dec09f4077b00f901dec18b4077b000701dec143c077b017301dec115c077b025501dec0fcc077b0053001a4059607820165829c8059609fa016582ea8059609f201658275805960b160165829880596099e0165829b8059601e20165829a805960422016582648059609aa0165826f805960b0e016582968059608f2016582c2805960a560165823680596070e016582408059604ce016583488059609ae016581b2805960b86016581b0805960ad2016582b2805960b12016582bc8059607760165831f805960b1e0165818d805960a76016581f2805960af6016581cc80596080a01658167805960482016582de8059608ce0165822d80596089a0165821f80596086201658210805960826016582058059607fe016581fb8059607de016581f58059607c2016581b18059601ae0165830a805960dbe016581ae80596015a016581ab80596048a0165813b80596071a016580b280ef6065203bd807c80ef600a6065a80b2c0eec02cb03c100b2c14e402cb04fd00b2c175402cb04f900b2c13ac02cb058b00b2c14c402cb04cf00b2c14dc02cb00f100b2c14d402cb021100b2c132402cb04d500b2c137c02cb058700b2c14b402cb047900b2c161402cb052b00b2c11b402cb038700b2c120402cb026700b2c1a4402cb04d700b2c0d9402cb05c300b2c0d8402cb056700b2c158402cb035700b2c159402cb024500b2c15a402cb058900b2c15e402cb063f00b2c163c02cb031b00b2c14ec02cb03e500b2c15ec02cb039900b2c101402cb02cf00b2c090402cb05bd00b2c119c02cb045b00b2c113402cb043f00b2c10c402cb042100b2c104c02cb040b00b2c0ffc02cb03f700b2c0fbc02cb03eb00b2c0f8402cb036300b2c035c02cb061500b2c1b7c02cb035d00b2c02b402cb027700b2c0b0402cb038d00b2c0a0c02cb035f00b2c153402cb055100b2c0594077b003d01dec0dac077b00f901dec07cc077b01f901dec0fec077b03f301dec00b40071003d818d800f60af2003d829d800f607ca003d82bd800f60732003d8202800f6059e003d8120800f60b7a003d8233800f608b6003d8226800f6087e003d8218800f60842003d8209800f60816003d81ff800f607ee003d81f7800f607d6003d81f0800f60782003d829c800f609fa003d82ea800f609f2003d8275800f60b16003d8298800f6099e003d829b800f601e2003d829a800f60422003d8264800f609aa003d826f800f60b0e003d8296800f608f2003d82c2800f60a56003d8236800f6070e003d8240800f604ce003d8348800f609ae003d81b2800f60b86003d81b0800f606c6003d806b800f60c2a003d836f800f606ba003d8003800f60106003d801e8182a02cb03c100b2c14e402cb04fd00b2c175402cb058b00b2c14c402cb04cf00b2c14dc02cb00f100b2c14d402cb021100b2c132402cb04d500b2c137402cb04e900b2c13ec02cb03a100b2c152c02cb054d00b2c044c02cb016501dec062c077b012101dec0a6c077b010b0260400f60636003d82bc800f60a76003d81f2800f60af6003d81cc800f6080a003d8167800f60482003d82de800f608ce003d822d800f6089a003d821f800f60862003d8210800f60826003d8205800f607fe003d81fb800f607de003d81f5800f607c2003d81e0800f60a72003d827e800f60baa003d827c800f609d6003d82c5800f60a62003d8267800f60a6e003d8078800f60a6a003d8108800f60992003d826a800f609be003d82c3800f60a5a003d823c800f60b0a003d8295800f608da003d81c3800f60902003d8133800f60d22003d826b800f606ca003d82e1800f606c2003d81b1800f601ae003d830a800f60b12003d81dd800f60c7e003d82c7800f6071a003d8141800f60dbe003d81af800f60a9a003d82a8800f6001a003d8293800f607f6003d801e80ef607e603bd80f88196a058303c10160c14e4058304fd0160c17540583058b0160c14c4058304cf0160c14dc058300f10160c14d4058302110160c1324058304d50160c1374058304e90160c13ec058306df0160c0d74058303a10160c152c0583054d0160c045c058301670160c0634058301210160c0a6c0583029f0160c13040583036b0160c016c0215027782bd809de073202778202809de059e02778120809de0b7a02778233809de08b602778226809de087e02778218809de084202778209809de0816027781ff809de071a027781e0809de0dbe027781af809de06ba027782a6809de0aa202778199809de045e02778142809de04760277813c809de074a027781b5809de0cb602778033809de001e02778003809de064a02778029809de00ea0277803d800d20487027701214047e0582011e81dcc0b040d8d0271813881b0a04cb067d013240db60ce6036c8184c1a6c061103b7833080c22076b02c1034140ece0c9e026481d8c0b040d3903ad816081a220757067b01b64042604ca0109832680422074f068d018440e8e058206208145c18c40515033b819d810e2066f0337022a40dc6098e0370819ec0cf4085503a1813b8133206f3050701bc40dbe096e036e81cdc0b04097d0339819c8111a068b0345020d40e5e0b9e0308819ac0cd408c5032b824580caa04cf0267024840e5604e2048481c9c129c06d902c78163812ba072305e5018440d4606a2040e8190c11fc06410375827a80dd2043b03f1010e40e3e07c6010881c6c0fe404c90283820080a0a0607045d018140936082a024c817fc113c05fd02d3821980b4a05d30441017440e2e0b9a030881c4c178c061102b18158811da070f0471018440b46084602d08165c136c05950373827380dca070b0603016540e0e0bde030881c0c17c40595037f82f980b2a06fb05f7018440dde06ee037d825a80df6094a049881bbc0df406ef0377024940df6096a037d81b680df6094e037d81b780df6096e05f481bcc13fc06f304f301bcc139406f302cb01bcc136c06f3037d01bcc167c06f3037901bfc155c09ad) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x2d5805680b560a7202d5827e80b560b1602d5829880b56099e02d5829b80b5601e202d5829a80b56042202d5826480b5609aa02d5826e80b5609d202d5827b80b560a0602d5828480b560a1a02d582ed80b560bae02d582ea80b5609f602d581af80b56074202d582bd80b5606b602d580d780b56036e02d580dc80b56037602d5828780b560a0a02d5827780b56098202d5832380b560dd602d5813b80b56053602d5818280b5604ea02d5816a80efe05d602b681dec14d4077b00f701dec0f04077b06df01dec0d74077b00ad01dec0d5c077b031b01dec15e4077b053b01dec0f94077b057b01dec0e64077b040501dec0b3c077b024101dec16f4077b046701dec116c077b044d01dec10fc077b043101dec1084077b041301dec102c077b03ff01dec0fdc077b03ef01dec0fac077b03e101dec14e4077b04fd01dec1754077b04f901dec13ac077b058b01dec14c4077b04cf01dec14dc077b00f101dec0844077b04c901dec1354077b04df01dec161c077b052d01dec11e4077b058501dec14ac077b046d01dec0e1c077b048101dec099c077b005f01dec1a44077b04d701dec0d94077b05c301dec0d84077b036301dec035c077b061501dec1624077b03bb01dec18fc077b058f01dec1594077b056901dec1584077b056701dec1694077b034701dec0e34077b04dd01dec13a4077b04f701dec140c077b050901dec1434077b05db01dec0c0c077b035f01dec1534077b055101dec0914077b) (ReplayFast.packedGroup 0 0xb56078202d5836f80b5606ba))))
def a4 : List (Nat × Nat) := [(30,0x4702200bc04281540a004e01e00b4040011), (132,0x1a70ba0249050821401a00b), (143,0x1b1c0b4056), (178,0x5e021410007d02a814009c02d), (270,0xb24219), (289,0x6c7070017c0b404f), (294,0xbc8229), (306,0x362027012601c), (307,0xd3a24f), (312,0xce60cc06401c40a204f), (315,0x1e20db05882140dc05501e00b404c00b), (321,0xb7421f), (325,0xda06b01680ac005), (344,0xcea249), (352,0x8e83f01e20cf058021410007603401540a002d), (355,0xd8e257), (357,0xe54267), (360,0xbf022d), (361,0xc1822f), (362,0x7d03781b60cf04282040fa06e02a80b404c00b), (372,0xc40235), (383,0xc68237), (385,0xc9023b), (388,0x78024c0e004e), (400,0xd3424d), (405,0xd5c24f), (410,0xc6e23b), (411,0xc46237), (412,0xc1e235), (413,0xbf622f), (414,0xbce22d), (418,0xba6229), (424,0xb7e223), (438,0x6ee049817c09e01f), (439,0xdd825b), (440,0xe00261), (441,0xe7c26b), (442,0xea4271), (443,0xdd86af), (444,0xef8279), (446,0x34e05c01e00cc06402000fa07903881b80a0030), (447,0x7400e003a81cc04f), (448,0x3a003a81cc023), (449,0x69c07281c40a204f), (450,0x1cf81d40e6), (451,0xd0c249), (452,0x38b095c1c80d4), (453,0xd34055), (454,0xb4c21d), (455,0xad0211), (456,0xd340d5), (457,0xdb0257), (458,0xd1224d), (459,0xd34065), (461,0xdb625b), (464,0xdde261), (465,0x6c7132871c1e40cf), (467,0xdb46c534e1a6c4aa1c70b1035819e0cb0390190096022), (469,0x6ee04981840be04f), (470,0x6c50bf024c10007f03d01b809e03e), (472,0xd620d403501980c80540260120044004), (473,0x2e8027010a01c), (474,0x6c504981840be04f), (475,0x9cc4ca0fc06b033810a07c), (476,0x6c713289381e404e), (478,0x21410007d03d817c0aa050)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3650033c170c00cf03610033c0d8c00cf00d70033c185400cf05890033c0eec00cf063f0033c163c00cf05650033c15a400cf05610033c159c00cf05a50033c03dc00cf03470033c0d5400cf038d0033c0a0c00cf050d0033c176c00cf04fb0033c1b7c00cf035f0033c0d7400cf03a10033c153400cf05510033c160400cf057d0033c019c00eb0333003ac0a1400eb0273003ac09e400eb027f003ac0a1c00eb062d003ac196c00eb050f003ac02ac00eb00eb003ac067400eb0277003ac05f400eb04ef003ac034c00eb0151003ac059c00eb00d1003ac052c00eb015b003ac0d3400eb0625003ac0bf400eb02dd003ac0aac00eb03a9003ac130400eb008d003ac024c00eb00f5003ac0ebc00eb037b003ac076c00eb01d501fd4019e0686006781e08019e0a720067827e8019e0b16006782988019e099e0067829b8019e01e20067829a8019e0422006782648019e09aa0067826e8019e09d20067827b8019e0a06006782848019e0bb2006780768019e0a16006782c48019e0af20067802f8019e0776006781b28019e0b860067831f8019e0b1e006782bd8019e0b0e006782968019e08f2006782c28019e0a56006782368019e070e006782408019e04ce006783488019e0b4a0067807b8019e0baa0067827d8019e0dbe006781ae8019e05aa006782778019e03ca006780558019e0782006782c48019e0af20067829a8019e00be006781dd8019e06ca006782e18019e0c7e006782c78019e0a720067827e8019e0b16006782988019e099e0067829b8019e01e2006781088019e09920067826a8019e09ba006782748019e09ee006782818019e0a12006782ec8019e01da006782858019e0baa0067827d8019e0af6006782c38019e0a5a0067823c8019e0b0a006782958019e08da006781c38019e0902006781338019e0d22006782d28019e06860067816a8019e09de006780f28019e01ee0067836f8019e06ba006780428019e06360067829d8019e07ca006781cc8019e080a006781678019e0482006782de8019e08ce0067822d8019e089a0067821f8019e0862006782108019e0826006782058019e07fe006781fb8019e07de006781f58019e07c20067827c8019e09d60067826f8019e09ae006781b08019e06c60067806b8019e0c2a006782b28019e0ad2006782b08019e0ace006781aa8019e0a1a006782ed8019e06be006782a68019e0aa2006780be8019e00f6006780a88019e02ce006780a58019e02b6006781a68019e061e0067803a8019e0c4e006783238019e074a006782878019e00ce021580ce801da03cb057b00f2c0e6403cb040500f2c0b3c03cb024100f2c16f403cb046700f2c116c03cb044d00f2c10fc03cb043100f2c108403cb041300f2c102c03cb03ff00f2c0e3403cb03c100f2c1b7c03cb035f00f2c14dc03cb00f100f2c14d403cb021100f2c0e8403cb03f300f2c097c03cb065b00f2c07e403cb01fb00f2c0dac03cb00e90260401d6068e007581a1801d60776007582c5801d60af6007581e0801d60b0e00758296801d608f2007582c2801d60a5600758236801d6070e00758240801d604ce00758348801d60b4a007582c4801d60af2007581b2801d60b860075831f801d60b1e00758147801d605320075818e801d60dbe007581ae801d60a720075827e801d60baa00758298801d6099e0075829b801d601e20075829a801d6042200758264801d609aa0075826e801d609d20075827d801d609ee00758281801d60a12007582ec801d60a160075816a801d609de00758042801d606360075829d801d607ca007581cc801d6080a00758167801d60482007582de801d608ce0075822d801d6089a0075821f801d6086200758210801d6082600758205801d607fe007581fb801d607de007581f5801d607c20075827c801d609d60075826f801d609ae007581b0801d606c60075806b801d60c2a007582b2801d60ad2007582aa801d6065e007581c6801d60742007582a6801d60aa200758161801d6065a007580f2801d605fa00758155801d6055e00758260801d607e600758074801d602fa007581b5801d600f6007580e2801d600ea03a480f2c0cb403cb057b00f2c0e6403cb040500f2c0b3c03cb024100f2c16f403cb046700f2c116c03cb044d00f2c10fc03cb043100f2c108403cb041300f2c102c03cb03ff00f2c0e3403cb030300f2c0f0403cb06df00f2c0d7c03cb035d00f2c14dc03cb00f100f2c14d403cb021100f2c0e8403cb057900f2c15dc03cb025700f2c09ec03cb025f00f2c115c03cb021500f2c03e403cb03f300f2c00c403cb01c700f2c03a403cb01e501dec1304077b02ab015440b560dbe02d581af80b560af602d582c580b56069e02d5835780b56058a02d5818880b5a01db031b0076c15e401db053b0076c0f9401db057b0076c0e6401db04050076c0b3c01db02410076c16f401db04670076c116c01db044d0076c10fc01db04310076c108401db04130076c102c01db03ff0076c0fdc01db03ef0076c0fac01db03e10076c0f0401db05390076c13f401db05d50076c13e401db04eb0076c162c01db05310076c133c01db05370076c03c401db05350076c084401db04c90076c135401db04df0076c161c01db052d0076c11e401db05850076c14ac01db046d0076c0e1c01db04810076c099c01db005f0076c1a4401db04d70076c0d9401db05c30076c0d8401db03630076c035c01db06150076c162401db03bb0076c18fc01db058f0076c159401db05690076c158401db05a50076c03dc01db03470076c0d5401db038d0076c137401db04e90076c13dc01db05030076c142401db050d0076c176c01db04fb0076c0c0c01db06df0076c0d7c01db035d0076c153c01db054d0076c154401db03570076c02b401db02d50076c066c01db03bd0076c13bc01db03430076c03b4077f06af01dfc09dc077f026f01dfc09f4077f062d01dfc0b5c077f050f01dfc0d34077f017301dfc0614077f045701dfc0634077f025501dfc05f407e5) (ReplayFast.packedGroup 3 0x7580cc801d6020e007580bd801d6030201028033c0f0400cf05390033c13f400cf058b0033c14c400cf04cf0033c14dc00cf00f10033c14d400cf02110033c132400cf04d50033c137400cf04e90033c13dc00cf05030033c142400cf05d90033c03b400cf050b0033c0c6c00cf05790033c14ec00cf03e50033c15ec00cf03990033c101400cf02cf0033c090400cf05bd0033c119c00cf045b0033c113400cf043f0033c10c400cf04210033c104c00cf040b0033c0ffc00cf03f70033c0fbc00cf03eb0033c0f8400cf05d50033c13e400cf04eb0033c137c00cf05870033c14b400cf04790033c161400cf052b0033c11b400cf03870033c120400cf02670033c017c00cf06910033c135c00cf))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6781e08019e0a720067827e8019e0baa0067827c8019e09d6006782c58019e0a62006782678019e0a6e006780788019e0a6a006781088019e09920067826a8019e09be006782c38019e0a5a0067823c8019e0b0a006782958019e08da006781c38019e0902006781338019e00be006783488019e09ae006782aa8019e068e006781aa8019e00ce) (ReplayFast.packedGroup 0 0x19e01da))))
def a5 : List (Nat × Nat) := [(51,0x8503d817c0aa051), (118,0x8503e81ec0be055), (242,0x3f41b608503881540a201c), (362,0x7e83c81e20eb068033c160085)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4f81f78013e07d6004f81f08013e0782004f829c8013e09fa004f82ea8013e09f2004f82758013e0b16004f82988013e099e004f829b8013e01e2004f829a8013e0422004f82648013e09aa004f826f8013e0b0e004f82968013e08f2004f82c28013e0a56004f82368013e070e004f82408013e04ce004f83488013e09ae004f81b28013e0b86004f81b08013e06c6004f806b8013e0c2a004f82c48013e0776004f831f8013e0b1e004f82b28013e0ad2004f82b08013e068e004f81c68013e09ba004f82748013e09f6004f836f8013e06be004f81ae8013e0a9a004f82a88013e009e00fd8199803f604f200fd832d803f6064a00fd8004803f6015600fd813b803f609de00fd80a3803f602a200fd801a803f6006e00fd802a803f600660100801dc0f04007706df001dc0d7c0077035d001dc0a240075004f81dd8013e0782004f836f8013e06ba004f807c8013e0106004e801dc0f0400770539001dc13f40077058b001dc14c4007704cf001dc14dc007700f1001dc14d400770211001dc1324007704d5001dc1374007704e9001dc13dc00770503001dc1424007705d9001dc142c0077057b001dc161c0077052d001dc11e400770585001dc14ac0077046d001dc0e1c00770481001dc099c00770691001dc1694007703bb001dc162400770579001dc0d94007705c3001dc18fc0077058f001dc0a3c0077031b001dc14ec007703e5001dc0e6400770405001dc0b3c00770241001dc16f400770467001dc116c0077044d001dc10fc00770431001dc108400770413001dc102c007703ff001dc0fdc007703ef001dc0fac007703e1001dc1754007704f9001dc13ac007704df001dc135c00770361001dc0d8c007700d7001dc185400770565001dc158400770347001dc0e3400770283001dc13ec007706df001dc0d7c0077035d001dc0e840077054b001dc153400770551001dc0ca40077027b001dc00ec01fb04c1007ec042c01fb00f5007ec044c01fb0117007ec0fec01fb01f3007ec07c401fb036b007ec0fcc01fb00ab001e400ee0652003b8155800ee03f6003b8154800ee05fa003b81f9800ee0646003b81a6800ee058a003b8004800ee007600fd8277803f602a2014c8027c0c6c009f05790027c14ec009f03e50027c15ec009f03990027c1014009f02cf0027c0904009f05bd0027c119c009f045b0027c1134009f043f0027c10c4009f04210027c104c009f040b0027c0ffc009f03f70027c0fbc009f03eb0027c0f84009f03c10027c14e4009f04fd0027c1754009f04f90027c13ac009f058b0027c14c4009f04cf0027c14dc009f00f10027c14d4009f02110027c1324009f04d50027c137c009f05870027c14b4009f04790027c1614009f052b0027c11b4009f03870027c1204009f02670027c1a44009f04d70027c0d94009f05c30027c0d84009f03630027c035c009f06150027c1624009f03bb0027c18fc009f058f0027c0e34009f02830027c1b7c009f035f0027c0d74009f03a10027c152c009f054d0027c1544009f00f90027c0c7c009f00070027c03f4009f01030027c013c020f000d0083c03d4020f00210083c1304020f003f0083c091c020f03250083c02ac0069010381a38040e07f6010380808040e06920103802d8040e0216010380898040e022e010383058040e063a010382938040e03da010380ef8040e007603f2807ec001c01fb057b007ec0e6401fb0405007ec0b3c01fb0241007ec16f401fb0467007ec116c01fb044d007ec10fc01fb0431007ec108401fb0413007ec102c01fb03ff007ec0e3401fb0283007ec0f0401fb06df007ec0d7c01fb035d007ec153401fb0551007ec09bc01fb065b007ec0c9401fb00ab007ec014c01fb0035007ec00fc01fb00a1007ec003c01fb000d007ec0e9401fb026901fd403ae078200eb829c803ae09fa00eb82c5803ae0a6200eb8267803ae0a6e00eb8078803ae0a6a00eb8108803ae099200eb826a803ae09ba00eb8274803ae09ee00eb8281803ae0a1200eb82ec803ae01da00eb8285803ae063600eb82bc803ae0a7600eb81f2803ae0af600eb81cc803ae080a00eb8167803ae048200eb82de803ae08ce00eb822d803ae089a00eb821f803ae086200eb8210803ae082600eb8205803ae07fe00eb81fb803ae07de00eb81f5803ae07c200eb82ea803ae09f200eb8275803ae09be00eb82c3803ae0a5a00eb823c803ae0b0a00eb8295803ae08da00eb81c3803ae090200eb8133803ae00be00eb8348803ae09ae00eb81b2803ae0b8600eb81b0803ae06c600eb806b803ae0c2a00eb82b2803ae0aaa00eb81dd803ae01ee00eb81a3803ae06aa00eb8286803ae0bb600eb8168803ae05fe00eb8181803ae0dbe00eb81af803ae06ba00eb8287803ae02f600eb8183803ae0c8e00eb8070803ae0dd600eb80c0803ae074a00eb8139803ae04ea00eb807e803ae00fe00eb807c803ae001a0024803ac0f0400eb0539003ac13f400eb058b003ac14c400eb04cf003ac14dc00eb00f1003ac14d400eb0211003ac132400eb04d5003ac137400eb04e9003ac13dc00eb0503003ac142400eb05d9003ac03b400eb050b003ac0c6c00eb0579003ac14ec00eb03e5003ac15ec00eb0399003ac101400eb02cf003ac090400eb05bd003ac119c00eb045b003ac113400eb043f003ac10c400eb0421003ac104c00eb040b003ac0ffc00eb03f7003ac0fbc00eb03eb003ac0f8400eb05d5003ac13e400eb04eb003ac137c00eb0587003ac14b400eb0479003ac161400eb052b003ac11b400eb0387003ac120400eb0267003ac017c00eb0691003ac135c00eb0365003ac170c00eb0361003ac0d8c00eb00d7003ac185400eb0565003ac155400eb05a5003ac0eec00eb0347003ac0d5400eb050d003ac176c00eb02d1003ac0bfc00eb0303003ac1b7c00eb035f003ac0d7400eb035b003ac066400eb00cd003ac143c00eb017b003ac18bc00eb00e1003ac060400eb0273003ac09d400eb03a5003ac03f400eb00f9003ac00340049) (ReplayFast.packedGroup 4 0x31827c800c609d60031826f800c60dbe003181af800c606ba003182a6800c60aa20031818d800c60b120031802f800c601ee003181b2800c6077600318348800c60b860031826b800c606c6003181b0800c60c7e003182aa800c601ae003182b0800c60ad2003182b2800c60b1e0031830a800c601da00318285800c600ce0031803a800c601d60031801d800c6009e003180c0800c60266003180bc800c600d200318051800c60062006b807c801ae000e006b8041801ae00d600fd8037803f607e600fd812f8196a00df03250037c014c0069006b8197801ae0a5a006b8298801ae00de006b80a8801ae00d600fd81a6803f6026200fd81a78051a006303c10018c1b7c0063035d0018c028c0063057b0018c0e64006304050018c0b3c006302410018c16f4006304670018c116c0063044d0018c10fc006304310018c1084006304130018c102c006303ff0018c0e34006305390018c13f4006305d50018c162c006305310018c133c006305370018c03c4006305350018c0844006304c90018c1354006304dd0018c13a4006304fb0018c0d7c0063054d0018c1544006303330018c09e4006302770018c196c006304ef0018c0c94006300090018c00c401fb0147007ec0544006d004f818d8013e0af2004f829d8013e07ca004f82bd8013e0732004f82028013e059e004f81208013e0b7a004f82338013e08b6004f82268013e087e004f82188013e0842004f82098013e0816004f81ff8013e07ee))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3181f7800c607d6003181f0800c6071a003181e0800c60a720031827e800c60b1600318298800c6099e0031829b800c601e20031829a800c6042200318264800c609aa0031826e800c609d20031827b800c60a0600318284800c60bb2003182c3800c60a5a0031823c800c60b0a00318295800c608da003181c3800c6090200318133800c60baa) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x3182bd800c6073200318202800c6059e00318120800c60b7a00318233800c608b600318226800c6087e00318218800c6084200318209800c60816003181ff800c607ee) (ReplayFast.packedGroup 0 0x3181aa800c60af20031829d800c607ca))))))
def a6 : List (Nat × Nat) := [(24,0x4281ec0be055), (29,0x3e814208504001fc0f805f02a814009c02d), (55,0x8e017008203c00e805002200c)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3d801e80326022e00c980548032603f602468054c04440981006b81aa801ae00be006b81e0801ae0a72006b827e801ae0b16006b8298801ae099e006b829b801ae01e2006b829a801ae0422006b8264801ae09aa006b826e801ae09d2006b827b801ae0a06006b8284801ae0a1a006b82ed801ae0baa006b827c801ae09da006b8275801ae09be006b836f801ae06be006b82bc801ae0b12006b82b7801ae0d7e006b82b2801ae0ac6006b82af801ae0d02006b81b0801ae02b6006b8287801ae0b86006b8187801ae0d4e006b81b2801ae01c2006b833a80e92007b0031001ec02a4007b03c1001ec1b7c007b035f001ec15ec007b0399001ec1014007b02cf001ec0904007b05bd001ec119c007b045b001ec1134007b043f001ec10c4007b0421001ec104c007b040b001ec0ffc007b038d001ec0fcc007b025f001ec017c007b0539001ec13f4007b05d5001ec162c007b0531001ec133c007b0537001ec03c4007b0535001ec0844007b04c9001ec1354007b04dd001ec13a4007b04fb001ec13e4007b04ed001ec13ac007b04df001ec15e4007b0589001ec00f400d7036b0035c019c00d701f90035c08ec00d7065b0035c13bc00d7058f0035c18fc00d705c30035c01ac0193067901b2401ae0a6e006b8078801ae0a6a006b8108801ae0742006b8167801ae0482006b82de801ae08ce006b822d801ae089a006b821f801ae0862006b8210801ae0826006b81e0801ae0dbe006b81af801ae0af6006b81cc801ae080a006b8205801ae07fe006b81c6801ae07e6006b8018801ae0152006b801e801ae06d6006b80fc801ae048e006b8260801ae0a9a006b82a5801ae0222006b80ac801ae00ce006b811b801ae073a006b829c801ae09fa006b82ea801ae0b16006b8298801ae099e006b8264801ae09aa006b826e801ae09d2006b827d801ae0476006b8277801ae09f2006b803580326024a00c9835f803260ad601488054c0f04015306df0054c0d7c0153057b0054c0e64015304050054c0b3c015302410054c16f4015304670054c116c0153044d0054c10fc015304310054c1084015304130054c102c015303ff0054c0e34015303f30054c097c0153005f0054c15e40153053b0054c0f94015303f70054c0fbc015303eb0054c0e3c015302830054c0b4c015303030054c0d74015305370054c03c4015305350054c0844015303a10054c152c0153054d0054c16040153057f0054c1624015300a30054c032c015300c30054c115c015300750054c196c015302470054c07a40153058f0054c1304015301110054c0c8c015301dd0054c18fc015301190054c0fec015305c30054c01140153066501b2401d60af6007581cc801d6080a00758167801d60482007582de801d608ce0075822d801d6089a0075821f801d6086200758210801d6082600758205801d60506007581e0801d60dbe007581af801d606ba0075829b801d601e20075829a801d60422007581d0801d60a96007582a6801d6050a007580fc801d603f6007580f8801d600ce00758260801d60222007581fd801d6000e00758089801d6001a00208035c0f0400d706df0035c0d7c00d7057b0035c0e6400d704050035c0b3c00d702410035c16f400d704670035c116c00d7044d0035c10fc00d704310035c108400d704130035c102c00d703ff0035c0e3400d703f30035c097c00d705390035c13f400d7058b0035c14c400d704cf0035c14dc00d700f10035c14d400d702110035c132400d704d50035c137400d704e90035c13dc00d705030035c175c00d703030035c0d7400d703a10035c153c00d7054b0035c153400d700690035c001c00d7003d0035c028c00d700c90035c02a400d700cb0035c115c00d703a90035c01ac00eb0281003ac07ec00eb017f003ac130400eb0111003ac0b7400eb016d003ac057c0a09006b818f801ae0782006b836f801ae06be006b82bd801ae0732006b8202801ae059e006b8120801ae0b7a006b8233801ae08b6006b8226801ae087e006b8218801ae0842006b8209801ae0816006b81ff801ae071a006b81f9801ae04be006b8141801ae0a6e006b8078801ae0a6a006b8108801ae0742006b82a5801ae0a9a006b82c0801ae0afe006b8123801ae03d2006b8260801ae0222006b80ee801ae0226006b81fd801ae001a00208034c15ec00d303990034c101400d302cf0034c090400d305bd0034c119c00d3045b0034c113400d3043f0034c10c400d304210034c104c00d3040b0034c0ffc00d3038d0034c0fcc00d303c10034c14e400d304fd0034c175400d3058b0034c14c400d304cf0034c14dc00d300f10034c14d400d302110034c132400d304d50034c137400d304e90034c13ec00d306df0034c0d7c00d303a10034c152c00d3054d0034c0dac00d300670034c07e400d3023b0034c091c00d3004f0034c130400d301590088400f6000e003c8033c017c00cf03c10033c1b7c00cf035f0033c0dac00cf01f9007c4017e0a72005f829b8017e03a603ba8027c051c09dd003d82bd800f60732003d8202800f6059e003d8120800f60b7a003d8233800f608b6003d8226800f6087e003d8218800f60842003d8209800f60816003d81ff800f6071a003d81f9800f60506003d81e0800f60dbe003d81af800f60a6e003d8078800f60a6a003d8108800f60742003d82a5800f60a9a003d818f800f6007a004f81948013e03f6004f80f88013e0982004f80888013e07f6004f80898013e001a0020801ec0c7c007b03c1001ec1b7c007b035f001ec15ec007b0399001ec1014007b02cf001ec0904007b05bd001ec119c007b045b001ec1134007b043f001ec10c4007b0421001ec104c007b040b001ec0ffc007b038d001ec0fcc007b025f001ec15e4007b053b001ec0f94007b03f7001ec0fbc007b03eb001ec0e3c007b02d3001ec0d74007b0537001ec03c4007b0535001ec0844007b03a1001ec152c007b054d001ec091c007b04c1001ec0444007b005b001ec044c007b0021001ec19940079) (ReplayFast.packedGroup 3 0xeb82e1803ae09ae00eb82d2803ae06c200eb831f803ae0ac200eb82b4803ae0b1e00eb8027803ae04ee00eb814d80b520193057b0064c0e64019304050064c0b3c019302410064c16f4019304670064c116c0193044d0064c10fc019304310064c1084019304130064c102c019302830064c0f04019306df0064c0d7c0193035d0064c0804019301f50064c0dac019303fb0064c00340141003d8018800f60af6003d81cc800f6080a003d8167800f60482003d82de800f608ce003d822d800f6089a003d821f800f60862003d8210800f60826003d8205800f607fe003d81c6800f60782003d836f800f606be003d829b800f601e2003d829a800f60422003d81d0800f60a96003d82a6800f607e6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xeb829c803ae09fa00eb82ea803ae0b1600eb8298803ae099e00eb829b803ae01e200eb829a803ae042200eb8264803ae09aa00eb826e803ae09d200eb827d803ae0b0e00eb8296803ae08f200eb82c2803ae0a5600eb8236803ae070e00eb8240803ae04ce00eb827c803ae09d600eb826f803ae0af600eb82bc803ae0b1200eb81b2803ae0d22) (ReplayFast.packedGroup 0 0xeb802f803ae0782))))
def a7 : List (Nat × Nat) := [(30,0x1fa08504001ec0aa05001800b403800b), (39,0x13805c01e008003701a00a0030), (47,0x33810a055), (51,0xb004e82140aa010), (52,0x3f410a08003701a00bc05502800c0038010), (53,0x5e01fa08504001ec0de055), (58,0x28413a08504001780aa05001800b404000b), (84,0x13005801c008002f01700b0050), (100,0x2200e105082140aa05001800b403a00b), (117,0x17007e838410a08003701540a004e01e00c005a00b)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4dd0014c13a4005304f70014c140c005305090014c17640053050b0014c02b40053005f0014c1754005304fb0014c0d7c005303a10014c153c0053054b0014c15340053057b0014c03e4005302890014c0804005300a90014c064c005301850014c0d340053012d0014c13bc005306af0014c0a7c05ad0015802f8005607820015829c8005609fa001582ea800560b160015829880056099e0015829b8005601e20015829a800560422001582648005609aa0015826e8005609d20015827d800560dbe001581ae800560afe001582be8005606660015803f8005601060015804280056074a001581b58005609de001580e280056053e01ce8004c00c4001305790004c14ec001303e50004c15ec001303990004c1014001302cf0004c0904001305bd0004c119c0013045b0004c11340013043f0004c10c4001304210004c104c0013040b0004c0ffc001303f70004c0fbc001303eb0004c0f84001303c10004c1b7c0013035f0004c0d74001305370004c03c4001305350004c0844001303a10004c152c0013054d0004c0c6c00130009000ac1854002b00150014c02ac005300290015c00fc005701170015c02a40057001d0015c0dac00570201001b40076063e001d80058007600a6001d8050800760a42001c800ac00c4002b057b000ac0e64002b0405000ac0b3c002b0241000ac16f4002b0467000ac116c002b044d000ac10fc002b0431000ac1084002b0413000ac102c002b03ff000ac0e34002b03c1000ac14e4002b04fd000ac1754002b058b000ac14c4002b04cf000ac14dc002b00f1000ac14d4002b0211000ac1324002b04d5000ac1374002b04e9000ac13ec002b04f9000ac1b7c002b035f000ac0e84002b054b000ac1534002b0579000ac1624002b03f3000ac097c002b0011000ac091c002b065b000ac1304002b00a9000ac163c002b0113000ac05b4002b0159000ac01ac002b0001000ac0dac002b0067000ac01a4002b023b000ac08dc002b04ef000ac0e74002b0149000ac0494002b056b035f4000600be0001831f800060b86000181b28000607820001836f8000606be000181ae800060b02000182be80006063e0001802d80006002a0001834f80006003e000181ce800060002002b81bd800ae0492002b80ec800ae0b2601da8008c15ec002303990008c1014002302cf0008c0904002305bd0008c119c0023045b0008c11340023043f0008c10c4002304210008c104c0023040b0008c0a0c002303c10008c1b7c0023035f0008c0d74002305370008c03c4002305350008c0844002303a10008c152c0023054d0008c0ca4002302850008c07e4002301fb0008c07c4002301f70008c019c002300a90008c0fec0023037b0008c044c002300110015c0004003d0029818d800a60af20029829d800a607ca002982bd800a6073200298202800a6059e00298120800a60b7a00298233800a608b600298226800a6087e00298218800a6084200298209800a60816002981ff800a607ee002981f7800a607d6002981f0800a600120029830a800a6006200298141800a607820029836f800a606be002981ae800a60a6e00298078800a60a6a00298108800a60742002982a5800a60a9a002982a8800a601560029801a800a606d60029801b800a603e6002980fe800a6065200298100800a607f6002981bd800a6015200298011800a602320029808a800a60052002b8015800f6018a003d82908010a006f036b001bc00c4006f005f001bc0f04006f0539001bc13f4006f05d5001bc162c006f0531001bc133c006f0537001bc03c4006f0535001bc0844006f04c9001bc1354006f04dd001bc13a4006f04fb001bc13e4006f06df001bc0d7c006f03a1001bc152c006f054d001bc03e4006f023b001bc08dc006f0033001bc13bc006f039d001bc02a4006f016d001bc0564006f006b001bc051c006f0149001bc0494006f056b035f400d6015600358005801ba006703c10019c15e4006705890019c017c006706bb0019c1b7c0067035f0019c0c4c006703490019c15ec006703990019c1014006702cf0019c0904006705bd0019c119c0067045b0019c11340067043f0019c10c4006704210019c104c0067040b0019c0a0c006705390019c13f40067058b0019c14c4006704cf0019c14dc006700f10019c14d4006702110019c1324006704d50019c1374006704e90019c13dc006705030019c175c006705d50019c13ec0067035d0019c153c0067054b0019c15fc0067057d0019c0dac0067029d0019c08ec0067022d0019c08dc006702b70019c0ae4006701d10019c13bc006703a50019c0e74006702ab0019c070c0067058f0019c0fec006702a30019c0134006700bb0019c1414006700970019c049c006700d10019c05ac02bd0009802f800260af6000981cc80026080a00098167800260482000982de8002608ce0009822d80026089a0009821f8002608620009821080026082600098205800260506000981e0800260dbe000981af8002606ba0009829b8002601e20009829a800260422000981d0800260a9a000982a8800260af2000982c480026007a0009819280026001200338055800ce019200338037800ce006a0033801b800ce06d600338194800ce00aa00338019803b6064600ed807c803b6098200ed81fd803b604e600ed835d803b6038601ec8064c0f04019306df0064c0d740193003d0064c02ac019300310064c017c019305790064c14ec019303e50064c15ec019303990064c1014019302cf0064c0904019305bd0064c119c0193045b0064c11340193043f0064c10c4019304210064c104c0193040b0064c0ffc019303f70064c0fbc019303eb0064c0e3c019302d30064c162c019305310064c133c019305370064c03c4019305350064c0844019304c90064c13540193035f0064c0e840193054b0064c15340193003f0064c045c019301510064c059c019300a90064c01ac019303130064c032401db00eb0076c199401db00a10076c0dac01db00f90076c08ec02d1) (ReplayFast.packedGroup 4 0x50d001bc176c006f02d3001bc1754006f04f9001bc13b4006f0303001bc13ac006f04df001bc1b7c006f035f001bc0d74006f03a1001bc152c006f054d001bc0c6c006f0581001bc15fc006f0589001bc0a14006f0273001bc09e4006f0165001bc00ac006f06af001bc08bc006f0239001bc0e94006f039d001bc006c006f0675001bc00dc007b06bb001ec181c007b0173001ec02f4007b0457001ec0184007b007d001ec01e4007b00a1001ec0fcc007b01e9001ec0774007b0323001ec1bcc07f50037818f800de098200378054800de00b600378089800de0d3e00378305800de000e06148015c0f04005705390015c13f4005705d50015c162c005705310015c133c005705370015c03c4005705350015c0844005704c90015c1354005704dd0015c13a4005704fb0015c13e4005704ed0015c13ac005704df0015c13bc005706790122400a607820029829c800a609fa002982c5800a60a6200298267800a60a6e00298078800a60a6a00298108800a609920029826a800a609ba00298274800a609ee00298281800a60a12002982ec800a60a16002982ea800a609f60029827c800a609da00298275800a609be0029836f800a606be002981ae800a606d600298014800ae04f2002b811d800ae02ca002b8277800ae0cf202448014c0dac005303c10014c1b7c0053035d0014c14e4005304fd0014c162c005305310014c133c005305370014c03c4005305350014c0844005304c90014c13540053))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4e9001bc13dc006f0503001bc1424006f05d9001bc142c006f0355001bc017c006f0579001bc14ec006f03e5001bc15ec006f0399001bc1014006f02cf001bc0904006f05bd001bc119c006f045b001bc1134006f043f001bc10c4006f0421001bc104c006f040b001bc0ffc006f03f7001bc0fbc006f03eb001bc0f84006f038d001bc0a0c006f) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x15001bc0024006f0029001bc0f04006f0539001bc13f4006f058b001bc14c4006f04cf001bc14dc006f00f1001bc14d4006f0211001bc1324006f04d5001bc1374006f) (ReplayFast.packedGroup 0 0x1bc00c4006f))))))
def a8 : List (Nat × Nat) := [(0,0x2200d705002140c205502800c0022007), (4,0x7e821410007b02a814006002d), (8,0xa104e821410005e02a8140060007), (10,0x42815406202d), (14,0x8801400820300168074022007), (20,0x7e021410005e02a814005a010), (21,0x7e03c010a08002a814009e02d), (25,0x3f41c20b1050021410005501e00c003a010), (26,0x4700b80410168074028011), (27,0x2c410a08003d81540a002d)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9001bc0d6c006f00cf001bc0044006f050b001bc00dc00d306bb0034c00a400d304ef0034c06cc00d3050f0034c011c00d300e10034c098c00d302730034c09d400d3026d0034c0e9400d304570034c03e400d302470034c0fec00d303250034c002c00d3002f0034c005c0ca9003781e0800de0dbe003781af800de06ba00378004800de019e003781ad800de0062003781aa800de00be0037829c800de09fa003782c5800de0a6200378267800de0a6e00378078800de0a6a00378108800de09920037826a800de09ba00378274800de09ee00378281800de0a1200378286800de0bb600378167800de0482003782de800de08ce0037822d800de089a0037821f800de086200378210800de0826003781d0800de0a96003782a6800de0aa2003782bc800de0b1200378260800de036a00378087800de0a1e0037808b800de0d4e00378023800de04de00378131800de04e60037813a800de04da0037807c800de006a01388014c15ec0053058b0014c0f040053005f0014c1abc005305390014c13f4005305310014c133c005305370014c03c4005305350014c0844005304c90014c1354005304dd0014c13a4005304f70014c140c005305090014c1764005300110014c142c0053035b0014c1434005305db0014c175c005306df0014c0d7c0053035d0014c15e4005305890014c0d24005306bb0014c0a6c00530029001bc0a14006f0273001bc1784006f02b9001bc181c006f02ab001bc06c4006f058f001bc0a8c0a090029802f800a60536002981e0800a60af2002982c4800a60d76002982bd800a60b1600298357800a6069e0029829c800a609fa00298298800a6099e0029829b800a601e20029829a800a6042200298264800a609aa0029826e800a609d20029827b800a60a0600298284800a60bb200298008800a60a16002981ad800a60a1a002982ed800a60bae002982ea800a609f60029836f800a606ba0029816a800a60d6a00298315800a60b4a00298282800a60b4e002980d8800a6060a050e8008c0d6c0023005f0008c0f04002305390008c13f40023058b0008c14c4002304cf0008c14dc002300f10008c14d4002302110008c1324002304d50008c1374002304e90008c13dc002305030008c14240023050d0008c176c002305d70008c1754002304fb0008c1b7c0023035f0008c0d74002303a10008c15ec002305790008c1624002301af0008c06dc002301b90008c06ec0023050f0008c1414002304ef0008c1304002306470008c1a9c002300470008c1a940023029b0008c09cc002302750008c187c002302eb031540026002a000980188002606aa0009802f800260af6000981cc80026080a00098167800260482000982de8002608ce0009822d80026089a0009821f80026086200098210800260826000982058002607fe000981c68002607820009829c8002609fa000982c5800260a6200098267800260a6e00098078800260a6a000981088002609920009826a8002609ba000982748002609ee00098281800260a1200098286800260bb6000982ec800260baa0009827d800260606000982c3800260a5a0009823c800260b0a000982958002608da000981c3800260902000981338002609f2000982758002609be0009836f8002606be000981ae800260742000982a7800260a96000982a6800260aa200098004800460a160011801480046006e00118008801a606ca00698348801a602ca006982e1801a609ae006981b1801a606c2006982b3801a60ac2006982b2801a6048a00698357801a6007a00698160801a601520069801a801a602da006980c9801a607e600698090801a60522007e8008c00dc002300310008c0054002300090008c00a4002303c10008c1b7c0023035d0008c14e4002304fd0008c162c002305310008c133c002305370008c03c4002305350008c0844002304c90008c1354002304dd0008c13a4002304f70008c140c002305090008c17640023050b0008c02b4002303550008c017c002305790008c14ec002303e50008c15ec002303990008c1014002302cf0008c0904002305bd0008c119c0023045b0008c11340023043f0008c10c4002304210008c104c0023040b0008c0ffc002303f70008c0fbc002303eb0008c0f840023038d0008c1434002305db0008c175c002303030008c1754002304f90008c0d7c002303a10008c153c0023054b0008c1534002305510008c0c6c0023002b0008c1abc0023003d0008c1304002300a90008c016c002301170008c05b4002301930008c00d4002301850008c0fcc0023034d0008c04ac002306bf0008c01a4002302930008c01fc0023007d0008c01d400230011030a401fe04de007f813e801fe04aa007f822b801fe0bd2007f83758143a00fb057b003ec0e6400fb0405003ec0b3c00fb0241003ec16f400fb0467003ec116c00fb044d003ec10fc00fb0431003ec108400fb0413003ec102c00fb03ff003ec0e3400fb03f3003ec153400fb0581003ec15fc00fb0589003ec161c00fb065b003ec0ad403cd006981a7801a605ae0069816c801a606160069818a801a6069600698287801a60a0a006980ae8058a007b057b001ec162c007b03c1001ec017c007b06af001ec0d3c007b06df001ec0d74007b0539001ec13f4007b0531001ec133c007b0537001ec03c4007b0535001ec0844007b04c9001ec1354007b04dd001ec13a4007b04f7001ec140c007b0509001ec1764007b050b001ec02b4007b0399001ec1014007b02cf001ec0904007b05bd001ec119c007b045b001ec1134007b043f001ec10c4007b0421001ec104c007b040b001ec0ffc007b038d001ec175c007b035f001ec153c007b054b001ec1534007b0551001ec15e4007b0589001ec0d24007b06bb001ec0a6c007b0319001ec18ac007b02d7001ec0d2c007b034d001ec0614007b018d001ec065c007b0035001ec0fcc007b01fb001ec0adc007b02b9001ec0ab4007b058f001ec0a8c007b02a5001ec1414007b037b001ec026402bd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x3782bc800de0b12003780e0800de0366003780de800de098200378287800de0a0a0037835d800de0c8e00378023800de0d4a0037813a800de05c20037815c800de0556058e8004c00c4001303550004c017c0013057b0004c0e64001304050004c0b3c001302410004c16f4001304670004c116c0013044d0004c10fc001304310004c1084001304130004c102c001302830004c0f04001305390004c13f40013058b0004c14c4001304cf0004c14dc001300f10004c14d4001302110004c1324001304d50004c1374001304e90004c13dc001305030004c14240013050d0004c176c001305d90004c1754001304fb0004c0c0c001306df0004c0d7c0013035d0004c1534001305790004c16240013) (ReplayFast.packedGroup 2 0x3781e0800de0a720037827e800de0b1600378298800de099e0037829b800de01e20037829a800de042200378264800de09aa0037826e800de09d20037827b800de0a0600378284800de0bb200378008800de0a16003781ad800de00be00378286800de0bb6003782eb800de0dbe003781af800de06ba003781d0800de0af6))))
def a9 : List (Nat × Nat) := [(4,0x8503d81540a002d), (8,0xfa04282040fa055), (20,0x1f40f10708214102055), (27,0x1f40d004282040e2055), (30,0xfc0788384160085040015405a011), (62,0x3f01c00bc05002140aa01c)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1b002bc014c00af00570033c196c00cf037b0033c0a940b1d001b80218006e0782001b836f8006e06ba001b805e8006e06aa001b80048006e0686001b801b8006e002a001b82a68006e0aa2001b800d8019e01560067801a8019e01a600d08021c0f04008705390021c13f40087058b0021c14c4008704cf0021c14dc008700f10021c14d4008702110021c1324008704d50021c1374008704e90021c13dc008705030021c175c008706df0021c0d74008700950021c025c0087037b0021c0a9c0a09001b81e08006e0dbe001b81ae8006e017a001b81aa8006e0012001b81a18006e006e001b800a8006e0062001b802f8006e0af6001b81cc8006e080a001b81678006e0482001b82de8006e08ce001b822d8006e089a001b821f8006e0862001b82108006e0826001b82058006e07fe001b81c68006e0506001b829c8006e09fa001b82c58006e0a62001b82678006e0a6e001b80788006e0a6a001b81088006e0992001b826a8006e09ba001b82748006e09ee001b82818006e0a12001b82ec8006e0bae001b81818006e06be001b82c08006e0afe001b82bc8006e0b12001b81f98006e048e001b832d8006e03d2001b82858006e0b1e001b81918006e015a001b80b98006e0c7e001b81518006e08ae001b82e18006e0a0a001b80ee8006e06ca001b804b8006e07f6001b800d81822004703550011c0024004703430011c00dc004700150011c00c40047005f0011c15ec004703990011c1014004702cf0011c0904004705bd0011c119c0047045b0011c11340047043f0011c10c4004704210011c104c0047040b0011c0a0c004703c10011c14e4004704fd0011c162c004705310011c133c004705370011c03c4004705350011c0844004704c90011c1354004704dd0011c13a4004704f70011c140c004705090011c1434004705db0011c161c0047052d0011c11e4004705850011c14ac0047046d0011c0e1c004704810011c099c004705d50011c13e4004704eb0011c137c004706df0011c0d7c0047035d0011c0e840047054b0011c1534004705790011c1624004704c10011c019c004700230021c010c00eb023b003ac08bc00eb06a7003ac1ac400eb036b003ac0e9400eb050f003ac0fec00eb00e5003ac016c00eb00bd003ac005c00eb0365003ac1a4400eb010d003ac170c00eb04d7003ac046c00eb069501b04019e0a6e006780788019e0a6a006781088019e0742006782608019e00be006781e08019e0dbe006781af8019e06ba006782a58019e0a9a006782a88019e06220067811e8019e04fa006781448019e00fa0067807c8019e00a60067801a8019e022e010c8021c14dc008700f10021c14d4008702110021c0e84008704c10021c0d54008700090021c0d0c008700370021c00c4008705870021c14b4008704790021c16140087052b0021c11b4008703870021c1204008702670021c0f04008705390021c13f4008705d50021c13e4008704eb0021c162c008705310021c133c008704c90021c1354008704df0021c1b7c0087035f0021c0d740087054b0021c1534008700690021c0d64008700230021c08ec0087022f0021c0dac008703a50021c03940087005b0021c02f4008703650021c1a440087010d0021c170c008704d70021c06a4008703610021c1a040087056700cf4008e0a6e002380788008e0a6a002381088008e0742002382608008e0af6002382c58008e07820023802f8008e0d5e002381a18008e0af20023829d8008e07ca002381cc8008e080a002381678008e0482002382de8008e08ce0023822d8008e089a0023821f8008e0862002382108008e0826002382058008e07fe002381fb8008e07de002381f58008e07c2002381c68008e05060023836f8008e06be002381ae8008e0a96002382a68008e0aa20023818d8008e0afe002382be8008e0c56002381a58008e00ea002381b58008e039a002380e78008e00ce002381948008e03e6002380fe8008e063a002380e28008e07e6002380868008e07f6002381bd8008e074a0023808c8008e0176002380218008e0c9600238011801fe005a0614803ac14dc00eb00f1003ac14d400eb0211003ac0e8400eb04c1003ac0d0c00eb005f003ac0f0400eb0539003ac13f400eb05d5003ac162c00eb0531003ac133c00eb04c9003ac135400eb04dd003ac13a400eb04fb003ac161c00eb052d003ac11e400eb0585003ac14ac00eb046d003ac0e1c00eb0481003ac099c00eb04f9003ac13ac00eb04df003ac1b7c00eb035d003ac152c00eb054d003ac15ec00eb00e5003ac016c00eb0365003ac1a4400eb010d003ac170c00eb04d7003ac169400eb016d003ac064c00eb0361003ac0b5400eb05670090401a60a6e00698078801a60a6a00698108801a6074200698260801a60062006981aa801a600be006982bd801a6073200698202801a6059e00698120801a60b7a00698233801a608b600698226801a6087e00698218801a6084200698209801a6081600698141801a607820069829c801a609fa006982c5801a60a6200698267801a609920069826a801a609ba00698274801a609ee00698281801a60a1200698286801a60bb600698181801a60dbe006981af801a606ba006982a5801a60a9a006982a8801a60a1e00698150801a6008e006981d2801a604de00698131801a604e60069813a801a604da0069822b801a601f2006981fd801a602720069802d801a6005e0069800b801a6064a0069832580432006f005f001bc0f04006f0539001bc13f4006f058b001bc14c4006f04cf001bc14dc006f00f1001bc14d4006f0211001bc1324006f04d5001bc1374006f04e9001bc13dc006f0503001bc1424006f050d001bc176c006f05d9001bc175c006f05d5001bc13ec006f06df001bc0d7c006f035d001bc0e84006f057b001bc15e4006f0589001bc0d6c006f0011001bc142c006f00370034c13bc00d306af0034c00a400d304c10034c06d400d301bf0034c143c00d305050034c1a9c00d300470034c09cc0d69) (ReplayFast.packedGroup 4 0x1b81aa8006e0012001b81a18006e006e001b802f8006e0af6001b81cc8006e080a001b81678006e0482001b82de8006e08ce001b822d8006e089a001b821f8006e0862001b82108006e0826001b82058006e07fe001b81c68006e0782001b829c8006e09fa001b82c58006e0a62001b82678006e0a6e001b80788006e0a6a001b81088006e0992001b826a8006e09ba001b82748006e09ee001b82818006e0bae001b82ea8006e09f6001b836f8006e06be001b81ae8006e0a9e001b82a58006e0a9a001b82a88006e069e001b83578006e0046001b818c8006e00360057808e8015e0c560057801e8015e06960057835a8015e05aa005782828015e0b4a0057815f8015e073a0057804b8015e02be005780b38015e006a005781f98015e03f60246800dc0f0400370579000dc16240037005f000dc008c003706bb000dc0d240037057b000dc162c003706af000dc002400370343000dc0d5400370399000dc1014003702cf000dc0904003705bd000dc119c0037045b000dc11340037043f000dc10c400370421000dc104c0037040b000dc0ffc0037038d000dc14e4003704fd000dc14c4003704cf000dc14dc003700f1000dc14d400370211000dc1324003704d5000dc1374003704e9000dc13dc00370503000dc14240037050d000dc176c003706df000dc0d7c0037035d000dc0a1400370273000dc09e40037023b000dc08e4003705e1000dc08bc00370607000dc0dac0037039d000dc0e940037))
def a10 : List (Nat × Nat) := [(13,0xf104281ec0aa02d), (27,0xfa0680214102055), (33,0x1c20d90428154072029), (52,0x10007883801bc08504001f80f6055)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4810006c099c001b06df0006c0d7c001b035d0006c160c001b057f0006c15ec001b05790006c1624001b03290006c09ec001b02810006c0a14001b02890006c0864001b06130006c0d34001b04e10006c1694001b056f0006c1a44001b000d000dc13bc0037065f000dc142c003701bb000dc05c40037050f000dc1a9c00d1000d829b8003601e2000d829a800360422000d81d0800360982000d81e0800360dbe000d81ae800360a96000d82a6800360b06000d82be80036069e000d80e08003601c6000d80868003602b2000d80a6800360292000d81a58003600c6000d810380e72001300310004c0d540013005f0004c15e40013053b0004c0f940013057b0004c0e64001304050004c0b3c001302410004c16f4001304670004c116c0013044d0004c10fc001304310004c1084001304130004c102c001303ff0004c0fdc001303ef0004c0fac001303e10004c0e34001302830004c0f04001305390004c13f4001305d50004c162c001305310004c133c001305370004c03c4001305350004c0844001304c90004c1354001304dd0004c13a4001304fb0004c161c0013052d0004c11e4001305850004c14ac0013046d0004c0e1c001304810004c099c001304f90004c13ac001304df0004c1b7c0013035f0004c0d74001303a10004c152c0013054d0004c15440013031b0004c1624001300090006c0d0c001b00370006c006c001b04ef0006c0034005b04c10016c03a4005b00e30016c0dac005b03650016c1a44005b05c30016c135c005b05a50016c0d8c005b03610016c18fc005b05670016c1594005b00d70016c163c005b06150016c015c005b03290016c07e4005b01f30016c0434005b03f30016c0fec005b01170016c02ac005b002d001c4015e06d60057800a8015e00be005782bc8015e0a76005781f28015e0af6005781cc8015e080a005781678015e0482005782de8015e08ce0057822d8015e089a0057821f8015e0862005782108015e0826005782058015e07fe005781fb8015e07de005781f58015e07c2005781418015e07820057829c8015e09fa005782c58015e0a62005782678015e0a6e005780788015e0a6a005781088015e09920057826a8015e09ba005782748015e09ee005782818015e0a12005782868015e0bb60057836f8015e06be005781ae8015e0636005782bf8015e0afa0057807c8015e03a2005781398015e050e005781168015e046e0057818e8015e0c7a005780e18015e0c5a005781d28015e073a005781fd8015e0a1e0057805e8015e0d72005780d3818d2001b03c10006c14e4001b04fd0006c1754001b058b0006c14c4001b04cf0006c14dc001b00f10006c14d4001b02110006c1324001b04d50006c1374001b04e90006c13ec001b001b0006c13bc001b03550006c0024001b03430006c00dc001b00150006c00c4001b005f0006c15e4001b053b0006c0f94001b057b0006c0e64001b04050006c0b3c001b02410006c16f4001b04670006c116c001b044d0006c10fc001b04310006c1084001b04130006c102c001b03ff0006c0fdc001b03ef0006c0fac001b03e10006c0a0c001b04f70006c140c001b05090006c1434001b05db0006c1764001b04f90006c13b4001b04eb0006c137c001b06df0006c0d7c001b035d0006c153c001b054d0006c0c6c001b057f0006c15f4001b05890006c0d24001b06bb0006c003400af0285002bc09cc00af0287002bc178400af02b9002bc012c00af0679002bc039c00af00db002bc0dac00af01d1002bc08b400af0237002bc070c00af0297002bc0e9400af039d002bc0fec00af0607002bc02f400af06b9002bc010c00af00d5002bc063c00af004d002bc091c00af050b002bc02b400af012d00c2401360156004d8026819fa0097005f0025c0f04009705390025c13f40097058b0025c14c4009704cf0025c14dc009700f10025c14d4009702110025c1324009704d50025c1374009704e90025c13dc009705030025c1424009705d90025c161c0097052d0025c11e4009705850025c14ac0097046d0025c0e1c009704810025c099c009705d50025c13e4009704eb0025c137c009706df0025c0d740097054f0025c1534009705790025c1624009703650025c1a44009705c30025c135c009703610025c18fc009705610025c15940097058f0025c0aac0097019b0285400360782000d82bc800360b12000d802f800360d76000d81a1800360a76000d81f2800360af6000d81cc80036080a000d8167800360482000d82de8003608ce000d822d80036089a000d821f800360862000d8210800360826000d82058003607fe000d81fb8003607de000d81f58003607c2000d81c6800360506000d829c8003609fa000d82c5800360a62000d8267800360a6e000d8078800360a6a000d8108800360992000d826a8003609ba000d82748003609ee000d8281800360a12000d8286800360bb6000d82ec800360b0e000d82968003608f2000d82c2800360a56000d823680036070e000d82408003604ce000d82ea8003609f2000d82758003609be000d836f8003606be000d81ae800360a9e000d82a6800360aa2000d818d8003600ae000d80738003606ca000d8348800360b86000d826b800360b4a000d81b18003606c2000d831f800360ace000d82b0800360aca000d806b800360b1e000d830a80036001a004b80118012e006a004b80f28012e0336050a8006c0ca4001b02750006c0a24001b01fb0006c07d4001b062d0006c0fcc001b03fb0006c143c001b00350006c02fc001b000d0025c00b40097004b00224015e07820057836f8015e06be005782bf8015e0afa005781b58015e040201cc8011c0f04004705790011c16240047005f0011c1aec004703490011c14e4004704fd0011c17540047058b0011c14c4004704cf0011c14dc004700f10011c14d4004702110011c1324004704d50011c1374004704e90011c13ec004706df0011c0d7c004701670011c06340047015b0011c0484004703170011c0aac0571) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x57836f8015e06ba005781af8015e00be005780048015e073e005780068015e044e0057802d8015e00620057829c8015e09fa005782c58015e0a62005782678015e09920057826a8015e09ba005782748015e09ee005782818015e0a12005782868015e0bb6005782ec8015e059e005781208015e0b7a005782338015e0606005782a78015e0a96005782a68015e0b06005782bf8015e0af2005782c48015e046a005780168015e0a16005780dd8015e021a005780c98015e0036005781a68015e0b8a0057810c8015e042e0057813e8015e08ae005782f48015e0a1e00578353801a2005b025d032f4006e0782001b829c8006e09fa001b82c58006e0a62001b82678006e0a6e001b80788006e0a6a001b81088006e0992001b826a8006e09ba001b82748006e09ee001b82818006e0a12001b82ec8006e0dbe001b81ae8006e0a9e001b82a68006e0a16001b80c28006e067e001b8057801f2001b05370006c03c4001b05350006c0844001b03a10006c1304001b00090006c0e7c001b00310006c017c001b03c10006c14e4001b04fd0006c162c001b05310006c133c001b04c90006c1354001b04dd0006c13a4001b04f70006c140c001b05090006c1434001b05db0006c1764001b02cf0006c0904001b05bd0006c119c001b045b0006c1134001b043f0006c10c4001b02d10006c1754001b04fb0006c13e4001b04ed0006c161c001b052d0006c11e4001b05850006c14ac001b046d0006c0e1c001b) (ReplayFast.packedGroup 0 0x15e0a6e005780788015e0a6a005781088015e0742005782608015e0782))))
def a11 : List (Nat × Nat) := [(4,0x4281ec0aa02d), (6,0xe005082140f6055), (13,0xbe03f01c00a004282000d8055), (17,0x8e83841b60d0058028010a08003b01a00aa02d), (22,0x1fa0f106082b410a02c), (37,0x70837410a080038815409c02d), (38,0x28007f038810407c03801680a403e01d), (43,0xf107002140f6055)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x77822b801de02ea050e803ac0f0400eb0579003ac162400eb005f003ac003400eb06bb003ac0d5400eb053b003ac0f9400eb057b003ac0e6400eb0405003ac0b3c00eb0241003ac16f400eb0467003ac116c00eb044d003ac10fc00eb0431003ac108400eb0413003ac102c00eb03ff003ac0fdc00eb03ef003ac0fac00eb03e1003ac14e400eb04fd003ac162c00eb0531003ac133c00eb0537003ac03c400eb0535003ac084400eb04c9003ac135400eb04dd003ac13a400eb04f7003ac140c00eb0509003ac143400eb05db003ac1b7c00eb035d003ac0c6c00eb0331003ac1adc00eb0073003ac0d0400eb00bd003ac011c0a1d00698006801a60012006981cf801a60af20069829d801a607ca006982bd801a6073200698202801a6059e00698120801a60b7a00698233801a608b600698226801a6087e00698218801a6084200698209801a60816006981ff801a607ee006981f7801a607d6006981f0801a605a2006981e0801a60dbe006981af801a606ba0069818d801a6045200698119801a6050a006981d2801a606d600698123801a6041200698007801a6002606148033c002400cf039f0033c0d5400cf03c10033c14e400cf04fd0033c162c00cf05310033c133c00cf05370033c03c400cf05350033c084400cf04c90033c135400cf04dd0033c13a400cf04f70033c140c00cf05090033c176400cf02cf0033c090400cf05bd0033c119c00cf045b0033c113400cf043f0033c10c400cf02d10033c175400cf04f90033c13b400cf06df0033c0d7c00cf052d0033c160c00cf057f0033c0d3400cf056b0033c1afc00cf04e10033c018c00cf050b0033c04bc00cf025d0033c19bc00cf006b0033c060c00cf021b0033c08a400cf02310033c05e400cf017b0033c0cb400cf03a50033c0e7400cf00c10033c017400ed006381e08018e0a720063827e8018e0baa0063827c8018e0b16006382988018e099e0063829b8018e01e20063829a8018e0422006382648018e09aa0063826e8018e09da006382b58018e09c2006381a68018e0af2006382c48018e00be006380068018e0d76006380048018e073e006381aa8018e09d20063827b8018e0a06006382848018e0a1a006382ed8018e059e006381208018e0b7a006382338018e06060063836f8018e06be006381ae8018e0b06006382bf8018e00c60067810c8019e0436006781398019e041a006782da8019e08ae006780b98181a00c703c10031c14e400c704fd0031c175400c704f90031c162c00c705310031c133c00c705370031c03c400c705350031c084400c704c90031c135400c704dd0031c13b400c7056b0031c138400c7034d0031c15e400c705890031c017c00c7000d0031c1aec00c700090031c0e7c00c703550031c13a400c704f70031c140c00c705090031c143400c705db0031c0b3c00c702410031c16f400c704670031c0c0c00c706df0031c0d7c00c7035d0031c160c00c7057f0031c094c00c7021f0031c09bc00c704570031c171400c701730031c16d40c0d005781e08015e0a720057827e8015e0baa005782c58015e0a62005782678015e0a6e005780788015e0a6a005781088015e09920057826a8015e09ba005782748015e09f6005782778015e0af2005782c48015e00be005780068015e0d76005780048015e073e005781aa8015e09ee005782818015e0a12005782868015e0bb6005782ec8015e059e005781208015e0b7a005782338015e08b6005782268015e087e005782188015e05a20057827c8015e09da005781818015e0dbe005781af8015e06ba005782c18015e0afe0057802b8018e069a006382b58018e0d7e006382708018e00ce006382e28018e0432006383378018e042e006382da8018e04de006382858018e08ae006380b98181a00af0149002bc051400af056f002bc048c0d7d000d800480036073e000d80188003600be000d81e0800360a72000d827e800360baa000d82c5800360a62000d8267800360a6e000d8078800360a6a000d8108800360992000d826a8003609ba000d82748003609f6000d836f8003606be000d81ae800360742000d82a5800360a9a000d826080036001a005781138015e00b60057802b8018e09de006380e08018e01d2006380438018e021a006380b68018e02b2006380c98018e00c60069800d801a600d601488031c14dc00c700f10031c14d400c702110031c0e8400c704c10031c0f0400c706df0031c0d7400c7035f0031c017c00c700090031c0e7c00c7000d0031c089c00c7005b0031c153400c700310031c152c00c705390031c13f400c705d50031c162c00c705310031c133c00c704c90031c135400c704dd0031c13a400c704fb0031c015c00c704ef0031c070400c7010d0031c056400c700870031c03a400c702cf0031c090400c705bd0031c119c00c7045b0031c113400c7043f0031c10c400c702d10031c13e400c704ed0031c160c00c7057f0031c0d3400c7056b0031c1afc00c704e10031c019c00c702190031c19bc00c5006781e08019e0a720067827e8019e0baa006782c58019e0a62006782678019e0a6e006780788019e0a6a006781088019e09920067826a8019e09ba006782748019e09f6006782778019e0dbe006781af8019e0452006781188019e074a006781ce8019e0276006780928051a00c703c10031c14e400c704fd0031c162c00c705310031c133c00c705370031c03c400c705350031c084400c704c90031c135400c704dd0031c13a400c704f70031c140c00c705090031c176400c7050b0031c0e8400c704c10031c1b7c00c7035d0031c0d7c00c7005f0031c002400c7039f0031c003400c702270031c016c00c7054d0031c00c400c7054b0031c175400c704fb0031c015c00c704ef0031c070400c7010d0031c064c00c703550031c143400c705db0031c0b3c00c702410031c16f400c704670031c0c0c00c7054f0031c15e400c705890031c094c00c7026f0031c09f400c704570031c17a400c7050f0031c1a9c008d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x43f0022c10c4008b04210022c104c008b040b0022c0ffc008b038d0022c0a0c008b03c10022c14e4008b04fd0022c162c008b05310022c133c008b05370022c03c4008b05350022c0844008b04c90022c1354008b04dd0022c13a4008b04f70022c140c008b05090022c1764008b03030022c1b7c008b035f0022c0d74008b054f0022c1534008b05810022c15fc008b00570022c054c008b014f0022c0554008b016f0022c0654008b00670022c01a4008b050b0022c0614008b033f0022c029c008b00cb0022c02bc008b00c30022c115c008b03f30022c198c008b01fb0022c0e94008b02270022c07a4008b03230022c0774008b03fb0022c005c0089006981e0801a60af2006982c4801a600be00698006801a60d7600698004801a6073e006981aa801a60a720069827e801a60b1600698298801a6099e0069829b801a601e20069829a801a6042200698264801a609aa0069826e801a609d20069827b801a60a0600698284801a60a1a006982ed801a6059e00698120801a60b7a00698233801a608b600698226801a6087e00698218801a605a2006982ea801a609f200698276801a60606006982c3801a60a5a0069823c801a60b0a00698295801a608da006981c3801a6090200698133801a60dbe006981af801a60b06006982bf801a60af60069812e801a6062600698035801a600d200758309801d60db600758270801d60b4a00758196801d60d220075803a801de074a00778331801de01c2) (ReplayFast.packedGroup 1 0x63000d0018c00240063039f0018c00c4008b005f0022c15ec008b03990022c1014008b02cf0022c0904008b05bd0022c119c008b045b0022c1134008b))))
def a12 : List (Nat × Nat) := [(6,0x7002140f6055), (24,0x3c010a08003d81540a0030), (49,0x8503e81ec0da055)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5790012c1624004b005f0012c1aec004b00090012c15ec004b03990012c1014004b02cf0012c0904004b05bd0012c119c004b045b0012c1134004b043f0012c10c4004b04210012c104c004b040b0012c0a0c004b05390012c13f4004b058b0012c14c4004b04cf0012c14dc004b00f10012c14d4004b02110012c1324004b04d50012c1374004b04e90012c13dc004b05030012c1424004b050d0012c176c004b02d10012c0c0c004b035d0012c1534004b05510012c143c004b00470012c0384004b03410012c098c004b02730012c09d4004b026d0012c0e94004b04570012c19bc004b02470012c03e4004b03fb0012c0194004b00a30012c00d4004b002f0012c027c0135001781e08005e0dbe001781af8005e0626001782bc8005e0b120017802f8005e0d76001782bd8005e0732001782028005e059e001781208005e0b7a001782338005e08b6001782268005e087e001782188005e0842001782098005e0816001781418005e0a720017827e8005e0b16001782988005e099e0017829b8005e01e20017829a8005e0422001782648005e09aa0017826e8005e09d20017827b8005e0a06001782848005e0a1a001782ed8005e05a2001782eb8005e0baa0017827d8005e05fe001781818005e09f2001782758005e09be001781ae8005e019a001780188005e006e001780148005e053a001782778005e06d6001780d98005e037a001782878005e0a0a001783238005e008e001780708005e0d4a001781368005e074a0017816f8005e07f60017826b8005e002e0025809d80092006303c10018c1b7c0063035f0018c0c4c006305790018c16240063005f0018c1aec006303490018c14e4006304fd0018c162c006305310018c133c006305370018c03c4006305350018c0844006304c90018c1354006304dd0018c13a4006304f70018c140c006305090018c1434006305db0018c175c006305d50018c13ec0063035d0018c15ec006300310022c1694008b02f10022c0bb4008b05af0022c16cc008b058f0022c143c008b01b10022c06cc008b05050022c13bc008b02a30022c0a6c008b05e1016b400c607820031836f800c606be003181ae800c6019a00318189800c60af2003182c4800c600be0031835d800c606920031829c800c609fa003182c5800c60a6200318267800c60a6e00318078800c60a6a00318108800c609920031826a800c609ba00318274800c609ee00318281800c60bae003182ea800c609f6003182bd800c6001a003180d8800c6036600318282800c609de00318357800c605360031815e800c60d6a0031816d800c6050a0031817d80ae2001b03c10006c14e4001b04fd0006c1754001b04f90006c162c001b05310006c133c001b05370006c03c4001b05350006c0844001b04c90006c1354001b04dd0006c13b4001b059f0006c1384001b05870006c14b4001b04790006c1614001b052b0006c11b4001b03870006c1204001b02670006c1a44001b005f0006c15e4001b053b0006c0f94001b057b0006c0e64001b04050006c0b3c001b02410006c16f4001b04670006c116c001b044d0006c10fc001b04310006c1084001b04130006c102c001b03ff0006c0fdc001b03ef0006c0fac001b03e10006c0a0c001b04e90006c13dc001b05030006c1424001b050d0006c176c001b02d10006c0bfc001b03030006c1b7c001b035f0006c0d74001b031b0006c1624001b050f0006c191c001b02ef0006c163c001b02e30006c0c04001b026b0006c09b4001b03a50006c0fec001b013f0006c1adc00490009802f8002607820009829c8002609fa000982c5800260a6200098267800260a6e00098078800260a6a000981088002609920009826a8002609ba000982748002609ee00098281800260a1200098286800260bb6000982ec80026059e00098120800260b7a000982338002608b60009822680026087e000982188002605a2000982eb800260baa0009827d800260dbe000981af8002606ba000982bd800260af2000982c48002606aa0009800480036001a0031835d800c6008a00318277800c60062005780dc8015e0366005780de8015e06b6005782858015e0a1e005782828015e0c8e005780238015e0d4a005781398015e05be0057833781692008b03c10022c15e4008b05890022c017c008b000d0022c1aec008b00090022c0e7c008b03550022c14e4008b04fd0022c162c008b05310022c133c008b05370022c03c4008b05350022c0844008b04c90022c1354008b04dd0022c13a4008b04f70022c140c008b05090022c1434008b05db0022c1764008b05d50022c13ec008b04f90022c13b4008b06df0022c0d7c008b057b0022c037c008b02350022c1abc008b029b0022c00b4008b03190022c1384008b05a50022c18ac008b050b0022c05c4008b05a70022c0c140a1d00318022800c60782003182bc800c60b120031802f800c6001a0031835d800c60012003181cf800c606aa003182bd800c6073200318202800c6059e00318120800c60b7a00318233800c608b600318226800c6087e00318218800c6084200318209800c60816003181ff800c6071a0031829c800c609fa003182c5800c60a6200318267800c60a6e00318078800c60a6a00318108800c609920031826a800c609ba00318274800c609ee00318281800c60a12003182ec800c605a2003182ea800c609f600318181800c60b0e00318296800c608f2003182c2800c60a5600318236800c6070e00318240800c604ce0031827c800c609d60031826f800c60dbe003181af800c606ba003182a7800c60a9a003182c1800c60afe00318277800c6010e003180188015e01ce005781b28015e0d22005782e18015e09ae005782d28015e06c20057831f8015e0ac2005782b28015e0b1e0057807f8015e0a16005780318015e01e6005780a58015e0c26005780ca8015e050a005780c28015e015e065a8022c0034008b00090022c0e7c008b005f0022c0f04008b06df0022c0d7c008b036b0022c0804044d) (ReplayFast.packedGroup 3 0x3ef001bc0fac006f03e1001bc0b44006f02d3001bc1374006f04e9001bc13ec006f035f001bc1534006f0551001bc0c6c006f0583001bc15fc006f0589001bc0204006f0013001bc00c4006f039f001bc0974006f002d001bc0b24006f00ff001bc13bc006f021b001bc163c006f032d001bc18fc006f0073001bc170c006f0079001bc0d94006f00e70104400c600c20031803d800d20053057b0014c0e64005304050014c0b3c005302410014c16f4005304670014c116c0053044d0014c10fc005304310014c1084005304130014c102c005303ff0014c0e34005303c10014c1b7c0053035f0014c0fcc005301fb01234004e001e0013800981852004b03c10012c1b7c004b035f0012c0c4c004b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4eb001bc14c4006f04cf001bc14dc006f00f1001bc14d4006f0211001bc1324006f04d5001bc137c006f04d7001bc1a04006f0029001bc017c006f0579001bc14ec006f03e5001bc0e64006f0405001bc0b3c006f0241001bc16f4006f0467001bc116c006f044d001bc10fc006f0431001bc1084006f0413001bc102c006f03ff001bc0fdc006f) (ReplayFast.packedGroup 1 0x1bc162c006f057b001bc0f04006f05a5001bc0094006f06df001bc0d74006f00bd001bc0cc4006f0539001bc13f4006f05d5001bc13e4006f))))
def a13 : List (Nat × Nat) := [(4,0x2140f6055), (6,0x10007e83ec1ce0de04281f80aa030), (9,0x554017804401e004), (11,0xfd0708214102055), (18,0x3f41f40eb07082140fc055), (20,0xfd07082140aa01c), (24,0x3a11c64aa822e05701b80b804101f00c005a01d00a004401c004), (27,0x7e83e81cc0e1042815405e011)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x370020c03840083050f0020c0104008b057b0022c0e64008b04050022c0b3c008b02410022c16f4008b04670022c116c008b044d0022c10fc008b04310022c1084008b04130022c102c008b03ff0022c0e34008b02830022c0c0c008b03410022c02d4008b00c50022c02e4008b00bf0022c115c008b03af0022c0fec008b02570022c07d4008b01c70022c014403d5003782bc800de0a76003781f2800de0af6003781cc800de080a00378167800de0482003782de800de08ce0037822d800de089a0037821f800de086200378210800de082600378205800de07fe003781fb800de07de003781f5800de07c2003781e0800de0a720037827e800de0b1600378298800de099e0037829b800de01e20037829a800de042200378264800de09aa0037826e800de09d20037827b800de0a0600378284800de0a1a003782ed800de0baa0037827c800de09da00378275800de09be0037836f800de06ba0037818d800de074a00378009800de0cea0037831c800de06820037805e800de008e050e8012c15e4004b053b0012c0f94004b057b0012c0e64004b04050012c0b3c004b02410012c16f4004b04670012c116c004b044d0012c10fc004b04310012c1084004b04130012c102c004b03ff0012c0fdc004b03ef0012c0fac004b03e10012c0f04004b05390012c13f4004b058b0012c14c4004b04cf0012c14dc004b00f10012c14d4004b02110012c1324004b04d50012c1374004b04e90012c13dc004b05030012c1424004b050d0012c176c004b02d10012c1754004b04fb0012c13e4004b04ed0012c13ac004b04df0012c1b7c004b035f0012c0d74004b031b0012c160c004b057f0012c0e7c004b025d0012c00b4004b04ef0012c021c004b00e70012c19e4004b0025001bc0e94006f0013001bc0824006f0079001bc053c006f0149001bc0d34006f056d001bc0864006f0073001bc09cc006f00bd001bc011c0a1d002581e0800960a720025827e800960baa0025827c800960b160025829880096099e0025829b8009601e20025829a800960422002582648009609aa0025826e8009609da002582758009609be002582748009609f60025836f8009606be002581cf80096005a00258277800960cf2002580738009606ba002580438009604ba00258004800960af20025829d8009607ca002582bd8009607320025820280096059e00258120800960b7a002582338009608b60025822680096087e0025821880096084200258209800960816002581ff8009607ee002581f78009607d6002581f08009609ee00258281800960a1200258286800960bb600258168800960606002582c1800960afe0025807080096045200258331800960a1e0025810c8009608ae002581a680096016a002580a480096029e002580d58009604120025830d80682004700330011c0b3c004702410011c16f4004704670011c116c0047044d0011c10fc004704310011c0b44004703c10011c14e4004704fd0011c1754004704f90011c13ac0047058b0011c14c4004704cf0011c14dc004700f10011c14d4004702110011c1324004704d50011c137c004706df0011c0d7c0047057b0011c135c004705a50011c0094004700370011c0e940047000b0011c0e7c0047022903374002e0d02000b81e08002e0dbe000b81ae8002e0066000b80148002e00a6000b800b8002e0af6000b81cc8002e080a000b81678002e0482000b82de8002e08ce000b822d8002e089a000b821f8002e0862000b82108002e0826000b82058002e0506000b829c8002e09fa000b82c58002e0a62000b82678002e0a6e000b80788002e0a6a000b81088002e0992000b826a8002e09ba000b82748002e09ee000b82818002e0bae000b81af8002e0a9a000b82a88002e002a000b80558002e006a000b80698002e00160023813d8008e0502002380fa8008e03fe002381fd8008e06f60023805f8008e01a2002380498008e0132002381d48008e0a0a0023816e805fa001705510005c1534001703c10005c1b7c0017035d0005c00a4001700330005c00d40017003f0005c002c004700150011c0c7c004700530011c15e40047053b0011c0f940047057b0011c0e64004704050011c0b3c004702410011c16f4004704670011c116c0047044d0011c10fc004704310011c1084004704130011c102c004703ff0011c0fdc004703ef0011c0fac0047038f0011c0f84004702d30011c0d7c0047031b0011c0114004700230025c012c00af0021002bc007400af0665030a4012e00be004b81e08012e0a72004b827e8012e0baa004b82c58012e0a62004b82678012e0a6e004b80788012e0a6a004b81088012e0992004b826a8012e09ba004b82748012e09f6004b81a18012e01ce004b816a813ba004705510011c1534004703c10011c1b7c0047035d0011c00a4004700330011c00d4004701510011c02ac004700150011c005c0047005f0011c15e40047053b0011c0f940047057b0011c0e64004704050011c0b3c004702410011c16f4004704670011c116c0047044d0011c10fc004704310011c1084004704130011c102c004703ff0011c0fdc004703ef0011c0fac004703e10011c0c6c004705890011c0d94004705c30011c0d8c004703610011c18fc004705670011c1584004700d70011c163c004706150011c008c009703430075401160aa2004582a68011607820045836f8011606ba004580148011600660045801a8011602a20045800a80116002e004581af801160626004582bc801160b120045802f801160d76004581a4801160a720045827e801160baa004582c5801160a6200458267801160a6e00458078801160a6a004581088011609920045826a8011609ba004582748011609f6004581178011604560045827780116073a0045809280116009e004581a18011601ce0045802580ae2006700290019c005c0067005f0019c0f04006706df0019c0d7c0067035d0019c0dac006702010019c03e4006702270019c0ccc0067039f0019c02ac0065) (ReplayFast.packedGroup 3 0x37801a800de007e0037803d800de034a0037801b8010601c200418287801060c86004180208011603420045806c801160c3600a08020c0f04008305390020c13f40083058b0020c14c4008304cf0020c14dc008300f10020c14d4008302110020c1324008304d50020c1374008304e90020c13dc008305030020c14240083050d0020c176c008305790020c16240083005f0020c1aec008306df0020c0d7c008303130020c00cc008305870020c14b4008304790020c16140083052b0020c11b4008303870020c1204008302670020c008c008306910020c1754008304f90020c13b40083059f0020c1384008300170020c00a4008300250020c15440083054d0020c0d74008300350020c01ec0083))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2382648008e09aa0023826e8008e09d20023827b8008e0a06002382848008e0a1a002382ed8008e0baa0023827c8008e09da002382c38008e0a5a0023823c8008e0b0a002382958008e08da002381c38008e0902002381338008e09d60023826f8008e06ba002382a68008e0aa200238011800960b3e002583488009609c200258012800de002a) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x2381af8008e0626002382bc8008e0b120023802f8008e0d76002380048008e0a720023827e8008e0b16002382988008e099e0023829b8008e01e20023829a8008e0422) (ReplayFast.packedGroup 0 0x8e0066002380148008e002e002381e08008e0dbe))))))
def a14 : List (Nat × Nat) := [(5,0xfd075838415e08503f819c0aa02d), (17,0xfd07d038410a055), (25,0xfd07082140aa010)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x45b000bc1134002f043f000bc10c4002f0421000bc104c002f040b000bc0ffc002f038d000bc0a0c002f02d1000bc1754002f04f9000bc13b4002f0303000bc161c002f052d000bc11e4002f0585000bc14ac002f046d000bc0e1c002f0481000bc099c002f035f000bc153c002f054d000bc1544002f0583000bc15fc002f0329000bc09ec002f0285000bc07ec002f01f5000bc0fcc002f03fb000bc02bc002f0187000bc0634002f0035000bc00e4002f0613000bc00bc002f04e1000bc1694002f0457000bc1554002f0691000bc0f04002f0539000bc13f4002f058b000bc14c4002f04cf000bc14dc002f00f1000bc14d4002f0211000bc1324002f04d5000bc1374002f04e9000bc13dc002f0503000bc1424002f05d9000bc142c002f06df000bc0d74002f01af000bc1534002f054f000bc0024002f00af000bc061c002f018d000bc017c002f0579000bc14ec002f03e5000bc15ec002f0399000bc1014002f02cf000bc0904002f05bd000bc119c002f045b000bc1134002f043f000bc10c4002f0421000bc104c002f040b000bc0ffc002f03f7000bc0fbc002f03eb000bc0f84002f05d5000bc13e4002f035f000bc1544002f031b000bc00d4002f039f000bc094c002f0663000bc0e94002f0081000bc02f4002f0013000bc0c7c002f04dd000bc13b4002f04eb000bc137c002f0643000bc06bc002f0359000bc014c002f00af000bc061c002f018b000bc063c002f01ad000bc01c4002f0699000bc0684002f0615000bc0364002f0523000f4002e0782000b82bc8002e0b12000b802f8002e0d76000b829d8002e07ca000b82bd8002e0732000b82028002e059e000b81208002e0b7a000b82338002e08b6000b82268002e087e000b82188002e0842000b82098002e0816000b81ff8002e07ee000b81f78002e07d6000b81f08002e05a2000b81698002e0a72000b827e8002e0baa000b82c58002e0a62000b82678002e0a6e000b80788002e0a6a000b81088002e0992000b826a8002e09ba000b82748002e09f6000b827c8002e09da000b82c38002e0a5a000b823c8002e0b0a000b82958002e08da000b81c38002e0902000b81338002e09d6000b826f8002e0dbe000b81af8002e06ba000b82a68002e0aa2000b818d8002e0626000b800b8002e0052000b80198002e0046000b8005800c6074a00318040800c6002600318006800c6017a0031801b800c60d2200318321800c60062003f81cf800fe005a003f8277800fe01ce003f8104800fe00f2003f80a7800fe00e2003f8359801ca006f03a5001bc0f04006f06df001bc0d74006f00bd001bc0c6c006f0579001bc14ec006f03e5001bc15ec006f0399001bc1014006f02cf001bc0904006f05bd001bc119c006f045b001bc1134006f043f001bc10c4006f0421001bc104c006f040b001bc0ffc006f03f7001bc0fbc006f03eb001bc0f84006f0013001bc0204006f02d3001bc14e4006f04fd001bc1754006f04f9001bc13ac006f058b001bc14c4006f04cf001bc14dc006f00f1001bc14d4006f0211001bc1324006f04d5001bc137c006f035f001bc1534006f0551001bc160c006f057f001bc135c006f05a5001bc1a04006f05af001bc16dc006f0031001bc0e7c006f025d010d400360782000d829c8003609fa000d82c5800360a62000d8267800360a6e000d8078800360a6a000d8108800360992000d826a8003609ba000d82748003609ee000d8281800360a12000d8286800360bb6000d82bd800360a1e000d8006800de05da05a48005c008c001703c10005c1b7c0017035f0005c0c4c001705790005c16240017005f0005c1aec001705390005c13f40017058b0005c14c4001704cf0005c14dc001700f10005c14d4001702110005c1324001704d50005c1374001704e90005c13dc001705030005c14240017050d0005c176c0017057b0005c189c0017000b001bc143c006f02ed001bc0bbc006f026b001bc1694006f058f001bc0b8c0601000b80118002e0782000b82bc8002e0b12000b802f8002e0d76000b82bd8002e0732000b82028002e059e000b81208002e0b7a000b82338002e08b6000b82268002e087e000b82188002e0842000b82098002e0816000b81418002e0606000b836f8002e06be000b81ae8002e0016003781a0800de016a0037805c800de017e0037822b800de075e003781fd800de05ea003780fa800de038e003782c7800de03ae01ea8005c0d64001700330005c0c7c001700290005c005c001700090005c15e40017053b0005c0f940017057b0005c0e64001704050005c0b3c001702410005c16f4001704670005c116c0017044d0005c10fc001704310005c1084001704130005c102c001703ff0005c0fdc001703ef0005c0fac001703e10005c0b44001703c10005c14e4001704fd0005c17540017058b0005c14c4001704cf0005c14dc001700f10005c14d4001702110005c1324001704d50005c1374001704e90005c13ec001704f90005c13b4001705870005c14b4001704790005c16140017052b0005c11b4001703870005c1204001702670005c1b7c0017035f0005c0d74001705830005c15fc0017000b001bc0e7c006f025d001bc00b4006f008b001bc08a4006f04ef001bc082c006f0219001bc021c006f04e1001bc1694006f034d001bc04d4006f0691001bc039c006f06e9001bc053c006f01ab001bc0824006f061b00d04002e0066000b80148002e002e000b80048002e00be000b81e08002e0a72000b827e8002e0baa000b827c8002e0b16000b82988002e099e000b829b8002e01e2000b829a8002e0422000b82648002e09aa000b826e8002e09da000b82c38002e0a5a000b823c8002e0b0a000b82958002e08da000b81c38002e0902000b81338002e09d6000b826f8002e0dbe000b81ae8002e0a9a000b82a88002e0af6000b800a8002e006a000b801f8002e034a000b80128002e0d22000b826b8002e001605a48012c0d64004b06430012c0684004b00d90012c186c0141) (ReplayFast.packedGroup 3 0x1f82188007e05a2001f82eb8007e0baa001f827d8007e0dbe001f81af8007e0a9e001f82a58007e0a9a001f82c18007e0afe001f82bd8007e0c26001f810c8007e0b4a001f81a68007e0dae001f80c48007e069e001f83578007e0536001f818c8007e0c56001f80cb8007e0d5a001f815b8007e0696001f815e8007e073a001f82828007e0086015e800bc0f04002f06df000bc0d74002f0539000bc13f4002f058b000bc14c4002f04cf000bc14dc002f00f1000bc14d4002f0211000bc1324002f04d5000bc1374002f04e9000bc13dc002f0503000bc1424002f05d9000bc002c002f050b000bc06bc002f0009000bc15ec002f0399000bc1014002f02cf000bc0904002f05bd000bc119c002f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1f829c8007e09fa001f82c58007e0a62001f82678007e0a6e001f80788007e0a6a001f81088007e0992001f826a8007e09ba001f82748007e09ee001f82818007e0a12001f82ec8007e0016001f82858007e0af2001f82c48007e00be001f835d8007e0692001f80048007e059e001f81208007e0b7a001f82338007e08b6001f82268007e087e) (ReplayFast.packedGroup 0 0x1f81cf8007e0782))))
def a15 : List (Nat × Nat) := [(5,0x7e838410a055), (6,0x8003f41f60de04281f80aa030), (11,0x1c20a104281fc0aa011), (15,0x7082f01600a004282000aa02c), (18,0x9a84cc17e088033c10007f03d013c08203e01800b403a011)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x31835d800c606ba00318139800c6060200318023800c604f200318142800c6001600318167800c60482003182de800c608ce0031822d800c6089a0031821f800c6086200318210800c60826003182a6800c60b0e003182cc800c60b1e00318159800c60c7e00318322800c60b2e00318192800c60b860031809c800c606ca00318193800c6052a01ea8017c017c005f03c10017c15ec005f058b0017c14e4005f04fd0017c14c4005f04cf0017c14dc005f00f10017c14d4005f02110017c1324005f04d50017c1374005f04e90017c13dc005f05030017c1424005f050d0017c176c005f00170017c143c005f06470017c1b7c005f035f0017c0c34005f05790017c1624005f06bb0017c0d74005f02730017c0c04005f00470017c0a14005f000b0017c0d24005f054d0017c00640571002381e08008e0dbe002381af8008e0a720023827e8008e0b16002382988008e099e0023829b8008e01e20023829a8008e0422002382648008e09aa0023826e8008e09d20023827b8008e0a06002382848008e0a1a002382ed8008e002e002382878008e061a0023802f8008e0af6002383238008e0016002382bc8008e0b120023835d8008e0692002381ae8008e0a9a002381b58008e04020023814e8008e01f20023815c8008e04e6002380238008e00320300800bc0f04002f0539000bc13f4002f058b000bc14c4002f04cf000bc14dc002f00f1000bc14d4002f0211000bc1324002f04d5000bc1374002f04e9000bc13dc002f0503000bc1424002f05d9000bc002c002f050b000bc0024002f005f000bc15e4002f053b000bc0f94002f057b000bc0e64002f0405000bc0b3c002f0241000bc16f4002f0467000bc116c002f044d000bc10fc002f0431000bc1084002f0413000bc102c002f03ff000bc0fdc002f03ef000bc0fac002f03e1000bc0b4c002f05d5000bc13ec002f04f9000bc1b7c002f035f000bc0d74002f054f000bc1534002f031b000bc15fc002f057d000bc06bc002f00170011c0dac004702010011c0a74004700f90011c089c004701d10011c0ccc0047023b0011c08b40047039f0011c0c74004704ef0011c0e94004700ad0011c02f40047013d0011c061c0047018f00304005e07820017836f8005e06ba0017829c8005e09fa001782c58005e0a62001782678005e0a6e001780788005e0a6a001781088005e09920017826a8005e09ba001782748005e09ee001782818005e0a12001782ec8005e0016001782858005e035e001780048005e0af20017829d8005e07ca001782bd8005e0732001782028005e059e001781208005e0b7a001782338005e08b6001782268005e087e001782188005e0842001782098005e0816001781ff8005e07ee001781f78005e07d6001781f08005e0baa0017827d8005e09f2001782768005e0606001782c38005e0a5a0017823c8005e0b0a001782958005e08da001781c38005e0902001781338005e09d60017826f8005e06be001782a78005e0a9a0017818d8005e0b06001782bf8005e002e00238011800be0666002f813c800be005e003181cf800c6045200318118800c6046a003181d2800c6073a00318277800c600260031805e800c6027a00318018800ce0312003382f4800ce069a00338094800ce08ae0033810d800ce041a04e08018c063c006301950018c01cc006300710018c1acc0063005d0018c039c00630691026b400be0782002f836f800be06be002f81ae800be04f2002f8199800be0a72002f827e800be0b16002f8298800be099e002f829b800be01e2002f829a800be0422002f8264800be09aa002f826e800be09d2002f827b800be0a06002f8284800be0bb2002f8285800be035e002f8004800be00be002f82bc800be0a76002f81f2800be0af6002f81cc800be080a002f8167800be0482002f82de800be08ce002f822d800be089a002f821f800be0862002f8210800be0826002f8205800be07fe002f81fb800be07de002f81f5800be07c2002f81c6800be0baa002f827d800be09f2002f8276800be09d6002f826f800be0a9e002f82a6800be0aa2002f818d800be0b12002f8056800be030e002f80c7800be031a002f80ca800be006a002f832d800be0b1e002f831f800be0b86002f81b2800be0c86002f8014800be09de002f8117800be0472002f81d2800be073a002f8009800be017a06b88014c06bc0053034f0014c04b40dd1002381e08008e0dbe002381ae8008e0a720023827e8008e0b16002382988008e099e0023829b8008e01e20023829a8008e0422002382648008e09aa0023826e8008e09d20023827b8008e0a06002382848008e0bb2002380058008e0a16002380d78008e0012002382ea8008e09f6002382c38008e0a5a0023823c8008e0b0a002382958008e08da002381c38008e0902002381338008e09f2002382758008e09be002382a78008e0a9a00238011800a6007a00298056800a609de002980c3800a6025a002980ca800a60dd2002981b2800a60d22002982e1800a609ae002981b0800a60d02002982b08066a004700170011c0f04004706df0011c0d74004705390011c13f40047058b0011c14c4004704cf0011c14dc004700f10011c14d4004702110011c1324004704d50011c1374004704e90011c13dc004705030011c1424004705d90011c002c0047050b0011c06bc004705790011c16240047005f0011c1aec004700090011c15ec004703990011c1014004702cf0011c0904004705bd0011c119c0047045b0011c11340047043f0011c10c4004704210011c104c0047040b0011c0ffc0047038d0011c0a0c004703030011c0d7c0047054f0011c1534004705510011c0e7c0047001f0011c0cfc0047026f0011c094c004702590011c096c004701870011c115c004703a90011c0fcc004701910011c0634004700b50011c014c004700390011c0c8c0047002f0011c0fec004701ef0011c07b4004701c70011c0e94004700810011c0344004700930011c02340047037b0011c0754075d) (ReplayFast.packedGroup 3 0x5870017c14b4005f04790017c1614005f052b0017c11b4005f03870017c1204005f02670017c13ac005f04df0017c0d74005f054d0017c0ccc005f02850017c09cc005f02790017c011c005f03010017c1af4005f04ef0017c06e4005f002f0018c0d0c006300310019c0aec006705910019c163c0067062d0019c196c006704e10019c1694006706850019c19e40d2100318017800c600be003181e0800c60af6003182c5800c60a720031827e800c60a6200318267800c60a6e00318078800c60a6a00318108800c609920031826a800c609ba00318274800c609ee00318281800c60a1200318286800c60bb60031800b800c60a1e00318323800c60dbe003181af800c6061a003182bc800c60b12))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x50f0017c0c34005f005f0017c15ec005f06470017c1764005f000b0017c142c005f05790017c1624005f06bb0017c0d24005f00090017c0e64005f04050017c0b3c005f02410017c16f4005f04670017c116c005f044d0017c10fc005f04310017c1084005f04130017c102c005f03ff0017c0e34005f05d50017c13ec005f04f90017c13b4005f) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x5310017c133c005f05370017c03c4005f05350017c0844005f04c90017c1354005f04dd0017c13a4005f04f70017c140c005f05090017c1434005f05db0017c005c005f) (ReplayFast.packedGroup 0 0x5f03c10017c1b7c005f035f0017c14e4005f04fd0017c162c005f))))))
def a16 : List (Nat × Nat) := [(11,0x7082140fe055), (17,0x7082140aa010), (20,0xb801fc0fa071027810405a011), (23,0x7082c410a055)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x118023800460602001181a9800460022001782d28005e05da001783098005e0c5a001782858005e015a001782c78005e030e001781738005e05c2001780cb8005e075e001782828005e012205c88008c0d4c002300090008c0b3c002302410008c16f4002304670008c116c0023044d0008c10fc002304310008c10840023024d0008c0f04002305390008c13f40023058b0008c14c4002304cf0008c14dc002300f10008c14d4002302110008c1324002304d50008c1374002304e90008c13dc002305030008c1424002305d90008c175c002303030008c1b7c0023035d0008c153c0023054b0008c1534002305790008c1624002306cd0008c0b94002302df0008c0b8c002303af0008c14140023058f0008c023c002302ef0008c0be4002301610008c142c002304570008c065c002300a700c34002e0012000b802f8002e0af6000b81cc8002e080a000b81678002e0482000b82de8002e08ce000b822d8002e089a000b821f8002e0862000b82108002e0826000b82058002e07fe000b81c68002e0782000b829c8002e09fa000b82c58002e0a62000b82678002e0a6e000b80788002e0a6a000b81088002e0992000b826a8002e09ba000b82748002e09ee000b82818002e0a12000b82868002e0bb6000b82ec8002e05a2000b82ea8002e09f6000b836f8002e06be000b81ae8002e0a9e000b82a68002e0aa2000b82c18002e0afe000b82bc8002e0b12000b835d8002e00160011828580046002e00118287800460c8e0011818680046004600118017800460022001f813d8007e04ea001f80fd8007e008e001f81808007e07e6001f80198007e0d52001f80578007e069e001f80dc8007e030e001f80c68007e006a001f81cf8007e0c26001f836b80862002300230008c0c7c002303c10008c1b7c0023035f0008c14e4002304fd0008c162c002305310008c133c002305370008c03c4002305350008c0844002304c90008c1354002304dd0008c13a4002304f70008c140c002305090008c1434002305db0008c005c0023050f0008c0c340023005f0008c15ec002306470008c15e4002305890008c1aec002305870008c14b4002304790008c16140023052b0008c11b4002303870008c1204002302670008c15dc002305750008c00dc00230011000fc007c007b0365001ec1a44007b05c3001ec1694007b063f001ec163c007b028f001ec18b4007b0299001ec09ac007b026d001ec0c740391001181a48004607820011836f8004606be0011829c8004609fa001182c5800460a6200118267800460a6e00118078800460a6a001181088004609920011826a8004609ba001182748004609ee00118281800460a1200118286800460bb60011800b800460a1e00118186800460af2001182c48004600be0011835d80046006e0011815c80046056e001182ec80046001600118285800460bae001181ae800460022003d80db800f60b32003d8282800f60546058e800fc00dc003f002f000fc008c003f03c1000fc1b7c003f035f000fc14e4003f04fd000fc162c003f0531000fc133c003f0537000fc03c4003f0535000fc0844003f04c9000fc1354003f04dd000fc13a4003f04f7000fc140c003f0509000fc1434003f05db000fc005c003f050f000fc0c34003f005f000fc15ec003f0647000fc002c003f0579000fc1624003f06bb000fc1754003f04fb000fc0d74003f003f000fc0d3c003f062b000fc00f4003f039f000fc007c008306ab0020c09bc008305a50020c169c0601003f81a4800fe0782003f836f800fe06be003f829c800fe09fa003f82c5800fe0a62003f8267800fe0a6e003f8078800fe0a6a003f8108800fe0992003f826a800fe09ba003f8274800fe09ee003f8281800fe0a12003f8286800fe0bb6003f800b800fe0a1e003f8186800fe0af2003f82c4800fe00be003f835d800fe006e003f815c800fe005e003f8011800fe0016003f82ea800fe09f6003f827c800fe09da003f8275800fe09be003f81ae800fe0a9a003f82c3800fe09de003f8043800fe0cf2003f8073800fe0062003f8122800fe073e003f800f800fe04de003f812d800fe0c5a02b2801bc00bc006f0023001bc0f04006f06df001bc0d7c006f0539001bc13f4006f058b001bc14c4006f04cf001bc14dc006f00f1001bc14d4006f0211001bc1324006f04d5001bc1374006f04e9001bc13dc006f0503001bc1424006f050d001bc176c006f0017001bc143c006f030d001bc017c006f057b001bc191c006f05d9001bc002c006f050b001bc15e4006f0589001bc1aec006f05d5001bc13ec006f04f9001bc13ac006f04df001bc0d74006f0343001bc0a6c006f04ef001bc06e4006f0087001bc00c4006f059f001bc135c006f0033001bc181c006f00e1001bc09bc006f03a5001bc007c006f0165001bc0504048900338005800ce06860033802f800ce053600338011800ce07820033836f800ce06ba0033829c800ce09fa003382ea800ce0b1600338298800ce099e0033829b800ce01e20033829a800ce042200338264800ce09aa0033826e800ce09d20033827d800ce09de00338043800ce00620033827b800ce0a0600338284800ce0bb200338285800ce037200338017800ce0a1a003382ed800ce002e00338287800ce0b06003382bf800ce0af2003382c4800ce0b5e003382db800ce05ee003382e2800ce0b1e003381cf800ce0c7e00338015800ce06ca05c28018c0f04006306df0018c0d74006305390018c13f40063058b0018c14c4006304cf0018c14dc006300f10018c14d4006302110018c1324006304d50018c1374006304e90018c13dc006305030018c1424006305d90018c142c006305d50018c13ec006304ef0018c06e4006300090018c13e4006304ed0018c161c0063052d0018c11e4006305850018c14ac0063046d0018c0e1c006304810018c099c006304eb0018c137c0063054f0018c15340063057b0018c1384006305a50018c04a4006306910018c0624006306790018c06540291) (ReplayFast.packedGroup 3 0x40b000bc0a0c002f054f000bc152c002f054d000bc0d5c002f00ad000bc061c002f0193000bc0434002f010b000bc03bc002f00f5000bc0414002f03fb000bc03a4002f01f301b54004607820011836f8004606ba001181af800460512001181428004604ea0011813d8004600120011802f800460a720011827e800460b160011829880046099e0011829b8004601e20011829a800460422001182648004609aa0011826e8004609d20011827b800460a0600118284800460bb200118167800460482001182de8004608ce0011822d80046089a0011821f80046086200118168800460bae001182a7800460a9a001182c1800460afe001182bd800460af2001182c48004606b200118323800460d4e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4dd000bc13a4002f04f7000bc140c002f0509000bc1434002f05db000bc0044002f050f000bc1b7c002f035f000bc0d74002f0285000bc09ec002f0329000bc0e84002f000b000bc1304002f0009000bc15ec002f0399000bc1014002f02cf000bc0904002f05bd000bc119c002f045b000bc1134002f043f000bc10c4002f0421000bc104c002f) (ReplayFast.packedGroup 1 0x2f03c1000bc14e4002f04fd000bc162c002f0531000bc133c002f0537000bc03c4002f0535000bc0844002f04c9000bc1354002f))))
def a17 : List (Nat × Nat) := [(5,0x38410a055), (8,0xff0508214100055), (11,0x14208504001f40aa02d), (24,0x3f01e00ea04281540a0030)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2382ed8008e0a1e002382ea8008e09f2002382758008e09be0023800b8008e09ae002383408008e0af6002382d28008e00220023800f8008e0742002380058008e0982002380048008e00be002381cc8008e080a002381678008e0482002382de8008e08ce0023822d8008e089a0023821f8008e0862002382108008e0826002382058008e07fe002381c68008e05060023836f8008e06be002381ae8008e0a96002382a68008e0af2002382c48008e021a002380178008e022a002381a08008e018a0023805c8008e017a0023805f8008e075e002381d28008e07f6002383138008e038e002383588008e0046003380f5800ce04f20050800fc14dc003f00f1000fc14d4003f0211000fc0e84003f000b000fc1304003f005f000fc15ec003f0399000fc1014003f02cf000fc0904003f05bd000fc119c003f045b000fc1134003f043f000fc10c4003f0421000fc104c003f040b000fc0ffc003f038d000fc0f04003f06df000fc0d7c003f035d000fc1604003f057d000fc15e4003f0589000fc016c003f0055000fc0164003f00f9000fc0fcc003f037b000fc09e4003f027f000fc1964003f01d9000fc076c003f059302c74005e07820017829c8005e09fa001782c58005e0a62001782678005e0a6e001780788005e0a6a001781088005e09920017826a8005e09ba001782748005e09ee001782818005e0a12001782868005e0bb6001782878005e0022001781d08005e0016001782608005e00120017802f8005e0baa0017827d8005e09f2001782768005e0b0e001782968005e08f2001782c28005e0a56001782368005e070e001782408005e04ce001782758005e09be0017836f8005e06be001781ae8005e0a96001782a68005e0d22001783218005e01de0017800b8007e005e001f80d08007e00b6001f80d48007e06d6001f807c8007e0152001f811d8007e01c604ee800bc0044002f0537000bc03c4002f0535000bc0844002f03a1000bc002c002f04c1000bc017c002f057b000bc0e64002f0405000bc0b3c002f0241000bc16f4002f0467000bc116c002f044d000bc10fc002f0431000bc1084002f0413000bc102c002f03ff000bc0e34002f0283000bc0c0c002f03c1000bc1b7c002f035f000bc0d74002f054b000bc1534002f0579000bc1624002f058b000bc0d04002f00b5000bc0314002f00b9000bc02f4002f00c7000bc02fc002f0457000bc0ebc002f03a5000bc0434002f03fb000bc080c002f0627000bc071c002f0115000bc1ac4002f01ed000bc07ac002f0221000bc092c00a10011829b8004601e20011829a800460422001181d0800460016001182608004600120011802f800460af6001181cc80046080a00118167800460482001182de8004608ce0011822d80046089a0011821f8004608620011821080046082600118205800460506001181e0800460a720011827e800460b160011829880046099e001182648004609aa0011826e8004609d20011827b800460a0600118284800460a1a001182ed800460baa0011827c8004609da001182c3800460a5a0011823c800460b0a001182958004608da001181c3800460902001181338004609d60011826f800460dbe001181af8004606ba001182a5800460a9a001181948004604ea00118142800460022001782878005e002e001f82d28007e0d22001f83218007e01de001f80178007e0172001f805e8007e017e001f81d78007e074a001f81fd8007e0406001f83138007e038e0222800bc0f04002f0539000bc13f4002f058b000bc14c4002f04cf000bc14dc002f00f1000bc14d4002f0211000bc1324002f04d5000bc1374002f04e9000bc13dc002f0503000bc1424002f050d000bc176c002f0011000bc143c002f06df000bc0d7c002f035d000bc0a14002f0275000bc0ca4002f03a1000bc002c002f04c1000bc0024002f005f000bc1754002f04f9000bc13ac002f04df000bc152c002f054d000bc15ec002f059f000bc135c002f0681000bc005c003f002f000fc02f4003f0023000fc189c07490017800f8005e07820017829c8005e09fa001782c58005e0a62001782678005e0a6e001780788005e0a6a001781088005e09920017826a8005e09ba001782748005e09ee001782818005e0a12001782ec8005e0dbe001781af8005e06ba001781428005e04f6001781678005e0482001782de8005e08ce0017822d8005e089a0017821f8005e0862001781688005e0afe001782c18005e0c260017800b800ce0a1600338286800ce0bb600338008800ce0a1e003381d0800ce001600338260800ce00be003382bd800ce073200338202800ce084200338209800ce081600338141800ce0baa0033827d800ce01de0033807a800ce0076003381fd800ce0686003380f9800ce05aa003381b5800ce01d204ee8017c0434005f01a900d04008e00be002382bd8008e0732002382028008e059e002381208008e0b7a002382338008e08b6002382268008e087e002382188008e0842002382098008e0816002381418008e0606002381e08008e0dbe002381ae8008e016a0023805e8008e017e0023822b8008e074a002381fd8008e041e002380e380892003f03c1000fc14e4003f04fd000fc162c003f0531000fc133c003f0537000fc03c4003f0535000fc0844003f04c9000fc1354003f04dd000fc13a4003f04f7000fc140c003f0509000fc1764003f06df000fc0d7c003f035d000fc0a14003f027b000fc0b3c003f0241000fc16f4003f0467000fc116c003f044d000fc10fc003f0431000fc0b44003f057f000fc160c003f0613000fc005c003f050b000fc1434003f05db000fc0044003f050f000fc1754003f04f9000fc13ac003f04df000fc167c003f04d7000fc1a04003f0329000fc0e84003f000b000fc1304003f0009000fc017c003f0303000fc152c003f054d000fc15e4003f0589000fc0bc4003f02f3000fc163c003f0457000fc18fc003f00b5000fc170c003f0365000fc03bc003f01a1000fc06a40219) (ReplayFast.packedGroup 4 0x509000bc1434002f05db000bc0b44002f0303000bc1754002f04f9000bc13ac002f04df000bc1b7c002f035f000bc0d74002f052b000bc14b4002f054b000bc1534002f0551000bc0c6c002f0583000bc15fc002f0589000bc143c002f00170011c135c004705a50011c1a04004700230019c0d1c006700ef0019c03d4006703650019c0fec006705c30019c0d8c006703610019c18fc006705670019c035c0067058f0019c18540067028f0019c00cc006f01a3001bc069c006f01a5001bc06a4006f010b001bc0d0c006f0037001dc00e40077003b001ec07b4007b026f001ec09cc007b0261001ec196c007b0613001ec115c007b00a500be400ee074a003b802f800ee0782003b836f800ee06ba003b818e800ee0386003b834a800ee0102036a801cc0c8c007301e1001cc077c00730457001cc0fcc007300a5001c400de00be003781e0800de0af6003782c5800de0c4e003780e380a620067057b0019c0e64006704050019c0b3c006702410019c16f4006704670019c116c0067044d0019c10fc006704310019c1084006704130019c102c006702830019c0fec0067005f0019c0c0c006703c10019c1b7c0067035d0019c0d04006700b50019c02f4006704570019c0e94006701e10019c071c03d9002381e08008e0a720023827e8008e0b16002382988008e099e0023829b8008e01e20023829a8008e0422002382648008e09aa0023826e8008e09d20023827b8008e0a06002382848008e0a1a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x399000bc1014002f02cf000bc0904002f05bd000bc119c002f045b000bc1134002f043f000bc10c4002f0421000bc104c002f040b000bc0ffc002f03f7000bc0fbc002f03eb000bc0f84002f038d000bc0a0c002f03c1000bc14e4002f04fd000bc162c002f0531000bc133c002f04c9000bc1354002f04dd000bc13a4002f04f7000bc140c002f) (ReplayFast.packedGroup 1 0xbc0044002f001f000bc14dc002f00f1000bc14d4002f0211000bc0e84002f000b000bc1304002f0009000bc017c002f0579000bc14ec002f03e5000bc15ec002f))))
def a18 : List (Nat × Nat) := [(8,0x508214100055), (11,0x7f0214100055), (15,0x5002140aa021), (23,0x7f038010007f03d01b80c205e02e016007c020), (28,0x47421c08e036c13e09b02e0104040014)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x43f0007c10c4001f04210007c104c001f040b0007c0ffc001f03f70007c0fbc001f03eb0007c0f84001f03c10007c14e4001f04fd0007c162c001f05310007c133c001f05370007c03c4001f05350007c0844001f04c90007c1354001f04dd0007c13a4001f04f70007c140c001f05090007c1764001f02d10007c1754001f04fb0007c161c001f052d0007c11e4001f05850007c14ac001f046d0007c0e1c001f04810007c099c001f04f90007c13ac001f04df0007c1b7c001f035f0007c0d74001f054f0007c1534001f031b0007c0d94001f06910007c170c001f04d70007c1694001f03630007c0d84001f02f70007c1584001f05650007c035c001f06150007c001c001f000500bb4001e0af6000781cc8001e080a000781678001e0482000782de8001e08ce0007822d8001e089a0007821f8001e0862000782108001e0826000782058001e0506000780008001e07f6000782bc8001e0b120007802f8001e07820007800b8001e0d4e000781ac8001e0022000781688001e05a60007817f8001e06060007836f8001e06be000781ae8001e008e000780708001e04e6000780448001e074a00078007803e2000b030b0002c0c1c000b04ef0002c066c0a15000182bc800060b120001802f8000607820001800b800060d4e0001829c8000609fa000182c5800060a6200018267800060a6e00018078800060a6a000181088000609920001826a8000609ba000182748000609ee00018281800060a12000182ec80006059e00018120800060b7a000182338000608b60001822680006087e000182188000605a2000182ea8000609f6000182c3800060a5a0001823c800060b0a000182958000608da000181c3800060902000181338000609f2000182758000609be0001836f8000606be000181ae800060a9e000182a6800060af600018136800060002000582c780016000a000781b28001e0d22000782e18001e09ae000782d28001e06c2000783168001e0ac2000782b28001e0616000780bb8001e060e000782778001e0336050a8002c0f04000b05890002c15e4000b00010002c163c000b005f0002c008c000b01c70002c0e94000b06df0002c0d74000b01c30002c0dac000b00810002c0c74000b00170002c0d7c000b026d0002c0044000b001f0002c14dc000b00f10002c14d4000b02110002c0e84000b000b0002c1304000b053b0002c0f94000b057b0002c0e64000b04050002c0b3c000b02410002c16f4000b04670002c116c000b044d0002c10fc000b04310002c1084000b04130002c102c000b03ff0002c0fdc000b03ef0002c0fac000b03e10002c0e34000b02d30002c14e4000b04fd0002c1754000b04f90002c162c000b05310002c133c000b04c90002c1354000b04dd0002c13b4000b03030002c13ac000b04df0002c152c000b054d0002c1544000b031b0002c0a54000b06750002c0394000b010b0002c046c000b01170002c0564000b00050003c0184000f00350003c02c4000f03f30003c196c000f0255022b400160af2000582c48001600be000581e0800160d4e000582bd800160b16000583238001606b20005829c8001609fa0005829880016099e0005829b8001601e20005829a800160422000582648001609aa0005826e8001609d20005827b800160a0600058284800160bb200058167800160482000582de8001608ce0005822d80016089a0005821f80016086200058168800160baa0005827d8001609f200058276800160dbe000581af8001606ba000581cf8001602ee000580238001606020005831680016001a000583648001600620005811a81aa20003005f0000c008c000301c70000c0e94000303c10000c1b7c0003035d0000c070c0003036b0000c02040003031d0000c00440003001f0000c14dc000300f10000c14d4000302110000c0e840003000b0000c1304000305790000c14ec000303e50000c15ec000303990000c1014000302cf0000c0904000305bd0000c119c0003045b0000c11340003043f0000c10c4000304210000c104c0003040b0000c0ffc000303f70000c0fbc000303eb0000c0f840003038d0000c14e4000304fd0000c1754000304f90000c162c000305310000c133c000304c90000c1354000304dd0000c13b4000303030000c13ac000304df0000c0d7c0003054b0000c15340003031b0000c16040003057f0000c18fc000305c30000c0d94000306750000c03940003010b0000c044c0003011b0000c0084000300010002c1854000b00050003c001c006705250019c0fcc0067039f0019c01cc0067025b0019c07a4006701dd0019c02c408ad0023800b8008e07820023836f8008e06be002381368008e064e002382bc8008e0b120023802f8008e0d4e002382bd8008e0b16002383238008e06b2002380088008e0a6e002380788008e0a6a002381088008e0742002380058008e0982002381678008e0482002382de8008e08ce0023822d8008e089a0023821f8008e0862002381688008e0a720023827e8008e0baa002382988008e099e002382648008e09aa0023826e8008e09d20023827d8008e03da002380f58008e0046003382c7800ce0c7e003382cb800ce0b8600338180800ce06ca00338185800ce02ee00338183800ce09de00338071800aa004700170011c0f04004706df0011c0d7c0047026d0011c15e4004705890011c017c004706a70011c0d64004700110011c007c004700090011c15ec004703990011c1014004702cf0011c0904004705bd0011c119c0047045b0011c11340047043f0011c10c4004704210011c104c0047040b0011c0ffc0047038d0011c14e4004704fd0011c162c004705310011c133c004705370011c03c4004705350011c0844004704c90011c1354004704dd0011c13a4004704f70011c140c004705090011c1764004703030011c0d740047054f0011c1534004705510011c0784004701df0011c166c004700390011c115c004703f30011c011c0047018d0011c0294004703070011c061c0a15) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5826e8001609d20005827b800160a0600058284800160bb2000582ea8001609f60005836f8001606be000581ae800160a9e0005818580016060e000580028006e09de001b80158006e0286001a8007c005c001f05790007c14ec001f03e50007c15ec001f03990007c1014001f02cf0007c0904001f05bd0007c119c001f045b0007c1134001f) (ReplayFast.packedGroup 0 0x16099e000582648001609aa))))
def a19 : List (Nat × Nat) := [(0,0x4f8214100055), (2,0x6ef13985f02020ff07903901c00a004282000dc06402e015409e02d), (3,0x4001f408504001b80aa00b), (7,0xdb04282000aa04e)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

theorem allReplay {f : Nat → Bool} (h : Good4 f s0) : Good4 f s20 := by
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
  exact h20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<891 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<891 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<891 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<891 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<891 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<891 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<891 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<891 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<891 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<891 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<891 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<891 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<891 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<891 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<891 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<891 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<891 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<891 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<891 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<891 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<891 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<891 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<891 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<891 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<891 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<891 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<891 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<891 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<891 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<891 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<891 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<891 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<891 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<891 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<891 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<891 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<891 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<891 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<891 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<891 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<891 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<891 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<891 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<891 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<891 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<891 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<891 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<891 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<891 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<891 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<891 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<891 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<891 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<891 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<891 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<891 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<891 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<891 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<891 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<891 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<891 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<891 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<891 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<891 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<891 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<891 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<891 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<891 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<891 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<891 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<891 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<891 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<891 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<891 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<891 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<891 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<891 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 22, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<891 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<4950) : outRef i%2≠0 → outRef i/2<891 ∧ newAt (outRef i/2)=i := by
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
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<4950 → wantedMask (newAt (0+i.val))=get4 s20 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<4950 → wantedMask (newAt (64+i.val))=get4 s20 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<4950 → wantedMask (newAt (128+i.val))=get4 s20 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<4950 → wantedMask (newAt (192+i.val))=get4 s20 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<4950 → wantedMask (newAt (256+i.val))=get4 s20 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<4950 → wantedMask (newAt (320+i.val))=get4 s20 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<4950 → wantedMask (newAt (384+i.val))=get4 s20 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<4950 → wantedMask (newAt (448+i.val))=get4 s20 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<4950 → wantedMask (newAt (512+i.val))=get4 s20 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<4950 → wantedMask (newAt (576+i.val))=get4 s20 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<4950 → wantedMask (newAt (640+i.val))=get4 s20 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<4950 → wantedMask (newAt (704+i.val))=get4 s20 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<4950 → wantedMask (newAt (768+i.val))=get4 s20 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 59, newAt (832+i.val)<4950 → wantedMask (newAt (832+i.val))=get4 s20 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<891) : newAt i<4950 → wantedMask (newAt i)=get4 s20 i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
